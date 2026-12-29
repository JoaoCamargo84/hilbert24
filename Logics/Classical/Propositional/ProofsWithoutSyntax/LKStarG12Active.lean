import ProofsWithoutSyntax.LKStarG12Double
import ProofsWithoutSyntax.LKStarAgreementRepair

/-!
# Constraints at a maximal early run

If the early linking misses the literal, every host in the late
projection makes a second copy of that early linking, even if the
opposite projection is occupied too. Thus a one-sided late cut is
impossible in either orientation.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Outer

open PWS.LKStar.Formula Hughes Hughes.Linking
open Perm (Addr ASeq)

variable {Γ Δ Ω : ASeq} {A B : Formula} {c i j : Addr} {x : ℕ} {s q : Bool}
  {X Y : Linking Γ} {Ξ : ASeq} {U : Linking Δ} {V : Linking Ω}

lemma Uses.sub (g : Mend.Sub X U) (a : Uses X c q) : Uses U c q := by
  obtain ⟨e,_,_,l⟩ := g
  obtain ⟨u,k⟩ := a
  exact ⟨(e u.1,u.2),by rw [l u]; exact k⟩

lemma Uses.other (h : Γ c = some (conj A B)) (l : X.Lifts Set.univ) (a : Uses X c q) :
    Uses X c (!q) := by
  obtain ⟨u,r,p,k⟩ := a
  have at_ : X.loc u = (c,q :: p) := Prod.ext r k
  have z := X.leaf u
  rw [at_] at z
  obtain ⟨F,d,t⟩ := z
  cases Option.some.inj (h.symm.trans d)
  have sp : Spot (cond q B A) p (Graph.litLabel X.name u) := by cases q <;> exact t
  obtain ⟨w,_,sw⟩ := spot_exists (cond (!q) B A)
  have a : (raw Γ).Adj (X.loc u) (c,(!q)::w) := by
    rw [at_]
    exact (raw_at (l:=(c,q::p)) h).mpr ⟨rfl,cross_between sp sw⟩
  obtain ⟨v,_,e,n⟩ := l (u:=u) trivial a
  have r' := (X.hom e).1.symm.trans r
  refine ⟨v,(side_or h (X.leaf v) r' q).resolve_left ?_⟩
  rintro ⟨_,p',k'⟩
  have at' : X.loc v = (c,q :: p') := Prod.ext r' k'
  have z' := X.leaf v
  rw [at'] at z' n
  obtain ⟨F',d',t'⟩ := z'
  cases Option.some.inj (h.symm.trans d')
  exact n ((raw_at (l:=(c,q::p')) h).mpr ⟨rfl,cross_between (a:=Graph.litLabel X.name v) (by cases q <;> exact t') sw⟩)

lemma untouched (h : Γ c = some (conj A B)) (m : ∀ u, (X.loc u).1 ≠ c) (b : Bool) :
    (X.project h b).Iso X := by
  let e : (X.project h b).ι ≃ X.ι :=
    { toFun := Subtype.val
      invFun := fun i => ⟨i,fun d a => m (i,d) a.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨e,fun _ _ => Iff.rfl,fun u => (strip_off (m (u.1.val,u.2))).symm⟩

lemma skip_literal (h : Γ c = some (conj (lit x s) (lit x (!s))))
    (m : ∀ u, (X.loc u).1 ≠ c) (b : Bool) : (X.literal h b).Iso X := by
  have no (q : Bool) : ¬ Uses X c q := fun ⟨u,d⟩ => m u d.1
  cases b
  · exact (vacant facing_first (project_misses h (no false))).trans (untouched h m false)
  · exact (vacant facing_second (project_misses h (no true))).trans (untouched h m true)

/-- Copy the part that misses the port into both the base and one host's copy. -/
lemma insert_extra (g : Mend.Sub X U) (d : Mend.Sub X V)
    (f : Facing Δ Ω Ξ c c x s) (m : ∀ u, (X.loc u).1 ≠ c) (k : U.hits c s) :
    Two X X (U.insert V f) := by
  obtain ⟨e,i,a,l⟩ := g
  obtain ⟨b,j,w,o⟩ := d
  have off (v : Token X.ι) : (V.loc (b v.1,v.2)).1 ≠ c := by rw [o v]; exact m v
  have loose (v : X.ι) : e v ∉ U.hits c s := by
    change (U.loc (e v,s)).1 ≠ c
    rw [l (v,s)]
    exact m _
  refine ⟨Sum.elim (fun _ => false) (fun _ => true),
    ⟨fun v => .inl ⟨e v,loose v⟩,fun _ => rfl,fun _ _ h =>
      i (congrArg Subtype.val (Sum.inl.inj h)),a,l⟩,
    fun v => .inr (k,b v),fun _ => rfl,fun _ _ h => j (congrArg Prod.snd (Sum.inr.inj h)),?_,?_⟩
  · intro u v
    change X.C.Adj u v ↔ (sheet U V (U.hits c s)).Adj
      (origin V (U.hits c s) c (copy k (b u.1,u.2))) (origin V (U.hits c s) c (copy k (b v.1,v.2)))
    rw [origin_kept _ (off u),origin_kept _ (off v)]
    exact ⟨fun h => ⟨rfl,(w u v).mp h⟩,fun h => (w u v).mpr h.2⟩
  · intro u
    change Sum.elim U.loc (fun v : U.hits c s × Token V.ι => V.loc v.2)
      (origin V (U.hits c s) c (copy k (b u.1,u.2))) = _
    rw [origin_kept _ (off u)]
    exact o u

lemma extra (g : Mend.Sub X Y) (h : Γ c = some (conj (lit x s) (lit x (!s))))
    (m : ∀ u, (X.loc u).1 ≠ c) (q : Bool)
    (a : ∃ u, ((Y.project h q).loc u).1 = c) :
    Two X X (Y.literal h q) := by
  have sub (b : Bool) : Mend.Sub X (Y.project h b) :=
    (Mend.Sub.of_iso (untouched h m b).symm).trans (g.project h b)
  obtain ⟨v,k⟩ := a
  cases q
  · exact insert_extra (sub false) (sub true) facing_first m
      ⟨v.1,(Y.project h false).hits_complete facing_first.first v k⟩
  · exact insert_extra (sub true) (sub false) facing_second m
      ⟨v.1,(Y.project h true).hits_complete facing_second.first v k⟩

variable {r t u v : State} {n : ℕ}

/-- Even when both late projections are occupied an early run missing
the literal leaves room for a second copy. -/
theorem silent_step (g : Mend.Sub X Y)
    (h : Γ c = some (conj (lit x s) (lit x (!s))))
    (m : ∀ z, (X.loc z).1 ≠ c) (q : Bool)
    (a : ∃ z, ((Y.project h q).loc z).1 = c)
    {K : Finset Addr} (k : c ∈ K) (hi : Ceiling ⟨Γ,K,Y⟩ n)
    (step : Cut ⟨Γ,K,X⟩ c u) (r : Run u v) (f : Final v) : 2 * count v.X ≤ n := by
  obtain ⟨Θ,J,V⟩ := u
  cases step with
  | orAnd A B _ o | andOr A B _ o =>
    change Γ c = _ at o
    rw [h] at o
    cases o
  | literal y d b hl out cuts iso =>
    change Γ c = _ at hl
    cases Option.some.inj (h.symm.trans hl)
    have e : V.Iso X := iso.symm.trans (skip_literal h m b)
    obtain ⟨p,w,z⟩ := extra g h m q a
    let t := after ⟨Γ,K,Y⟩ h q
    have sr : Reduce ⟨Γ,K,Y⟩ t := ⟨c,k,after_cut _ _ q⟩
    have pair : Pair ⟨Θ,J,V⟩ ⟨Θ,J,V⟩ t :=
      ⟨out,out,cuts,cuts,p,w.pre e,z.pre e⟩
    exact doubling pair r f (hi.reduce (.single sr))

/-- In a tight positive maximum both late sides occur or neither occurs.
The early continuation may collect garbage at arbitrary times. -/
theorem balanced (g : Mend.Sub X Y)
    (h : Γ c = some (conj (lit x s) (lit x (!s)))) (l : X.Lifts Set.univ)
    {K : Finset Addr} (k : c ∈ K) (hi : Ceiling ⟨Γ,K,Y⟩ (count v.X))
    (step : Cut ⟨Γ,K,X⟩ c u) (r : Run u v) (f : Final v) (pos : 0 < count v.X)
    (b : Bool) (p : Uses Y c b) : Uses Y c (!b) := by
  by_contra n
  have m (z : Token X.ι) : (X.loc z).1 ≠ c := by
    intro d
    apply n
    apply Uses.sub g
    rcases side_or h (X.leaf z) d b with a|a
    · exact Uses.other h l ⟨z,a⟩
    · exact ⟨z,a⟩
  obtain ⟨z,d,_⟩ := p
  let w : (Y.project h b).ι := ⟨z.1,fun t j => n ⟨(z.1,t),j⟩⟩
  have a : ((Y.project h b).loc (w,z.2)).1 = c := (strip_root _ _).trans d
  have := silent_step g h m b ⟨(w,z.2),a⟩ k hi step r f
  omega

end PWS.LKStar.G12.Outer
