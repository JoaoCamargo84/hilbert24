import ProofsWithoutSyntax.LKStarG12Pump

/-!
# Changing the host at a one-sided literal cut

The step with the empty side as host has exactly the guest projection.
The opposite step contains this projection in its base and in a copy
indexed by any host. Their two sets of couples are disjoint.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Outer

open PWS.LKStar.Formula Hughes Hughes.Linking
open Perm (Addr ASeq)

variable {Γ Δ Ω : ASeq} {A B : Formula} {c i j : Addr} {x y : ℕ} {s b q : Bool}
  {X : Linking Γ} {Y : Linking Δ}

lemma vacant (f : Facing Γ Δ Ω i j x s) (n : ∀ u, (X.loc u).1 ≠ i) :
    (X.insert Y f).Iso X := by
  have no (k : X.ι) : k ∉ X.hits i s := n (k,s)
  let e : Slots X Y (X.hits i s) ≃ X.ι :=
    { toFun := Sum.elim Subtype.val (fun v => v.1.val)
      invFun := fun k => .inl ⟨k,no k⟩
      left_inv := by
        rintro (k|⟨k,w⟩)
        · rfl
        · exact (no k.val k.property).elim
      right_inv := fun k => rfl }
  refine ⟨e,?_,?_⟩
  · rintro ⟨u|⟨u,v⟩,d⟩ ⟨w|⟨w,z⟩,a⟩
    · exact Iff.rfl
    · exact (no w.val w.property).elim
    · exact (no u.val u.property).elim
    · exact (no u.val u.property).elim
  · rintro ⟨u|⟨u,v⟩,d⟩
    · rfl
    · exact (no u.val u.property).elim

lemma copy_inside (f : Facing Γ Δ Ω i j x s) (n : ∀ u, (Y.loc u).1 ≠ j)
    (k : X.hits i s) :
    Tagged Y (X.insert Y f) (Sum.elim (fun _ => false) (fun _ => true)) true := by
  refine ⟨fun v => Sum.inr (k,v),fun _ => rfl,
    fun _ _ h => congrArg Prod.snd (Sum.inr.inj h),?_,?_⟩
  · intro u v
    change Y.C.Adj u v ↔ (sheet X Y (X.hits i s)).Adj
      (origin Y (X.hits i s) j (copy k u)) (origin Y (X.hits i s) j (copy k v))
    rw [origin_kept _ (n u),origin_kept _ (n v)]
    exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
  · intro u
    change Sum.elim X.loc (fun v : X.hits i s × Token Y.ι => Y.loc v.2)
      (origin Y (X.hits i s) j (copy k u)) = Y.loc u
    rw [origin_kept _ (n u)]
    rfl

def Uses (X : Linking Γ) (c : Addr) (q : Bool) : Prop := ∃ u, Under c q (X.loc u)

lemma project_misses (h : Γ c = some (conj A B)) (n : ¬ Uses X c q)
    (u : Token (X.project h q).ι) : ((X.project h q).loc u).1 ≠ c := by
  change (strip c (X.loc (u.1.val,u.2))).1 ≠ c
  rw [strip_root]
  intro e
  exact (side_or h (X.leaf _) e q).elim (fun d => n ⟨_,d⟩) (u.1.property u.2)

lemma project_hits (h : Γ c = some (conj A B))
    (p : Uses X c q) (n : ¬ Uses X c (!q))
    (k : Function.update Γ c (some (cond q B A)) c = some (lit x s)) :
    ((X.project h q).hits c s).Nonempty := by
  obtain ⟨⟨i,d⟩,a,_⟩ := p
  let j : (X.project h q).ι := ⟨i,fun t e => n ⟨(i,t),e⟩⟩
  refine ⟨j,(X.project h q).hits_complete k (j,d) ?_⟩
  exact (strip_root _ _).trans a

lemma two_projections (h : Γ c = some (conj A B)) (p : Uses X c q)
    (n : ¬ Uses X c (!q)) {Ω : ASeq}
    (f : Facing (Function.update Γ c (some (cond q B A)))
      (Function.update Γ c (some (cond (!q) B A))) Ω c c x s)
    (g : Facing (Function.update Γ c (some (cond (!q) B A)))
      (Function.update Γ c (some (cond q B A))) Ω c c y b) :
    Two ((X.project h (!q)).insert (X.project h q) g)
      ((X.project h (!q)).insert (X.project h q) g)
      ((X.project h q).insert (X.project h (!q)) f) := by
  let L := X.project h q
  let R := X.project h (!q)
  have miss : ∀ u, (R.loc u).1 ≠ c := project_misses h n
  have e : (R.insert L g).Iso R := vacant g miss
  obtain ⟨a,ha⟩ := project_hits h p n f.first
  refine ⟨_,?_,(copy_inside f miss ⟨a,ha⟩).pre e⟩
  refine Tagged.pre ?_ e
  let lift : R.ι → L.ι := fun v => ⟨v.val,fun t b => n ⟨(v.val,t),b⟩⟩
  have loose (v : R.ι) : lift v ∉ L.hits c s := miss (v,s)
  refine ⟨fun v => Sum.inl ⟨lift v,loose v⟩,fun _ => rfl,?_,fun _ _ => Iff.rfl,fun _ => rfl⟩
  intro v w z
  have eq : lift v = lift w := congrArg Subtype.val (Sum.inl.inj z)
  exact Subtype.ext (congrArg (fun j : L.ι => j.val) eq)

theorem one_sided (h : Γ c = some (conj (lit x s) (lit x (!s))))
    (p : Uses X c q) (n : ¬ Uses X c (!q)) :
    Two (X.literal h (!q)) (X.literal h (!q)) (X.literal h q) := by
  cases q
  · exact two_projections h p n facing_first facing_second
  · exact two_projections h p n facing_second facing_first

variable {r t u : State} {m : ℕ}

def after (r : State) (h : r.Γ c = some (conj (lit x s) (lit x (!s)))) (q : Bool) : State :=
  ⟨_,r.cuts.erase c,r.X.literal h q⟩

lemma after_cut (r : State) (h : r.Γ c = some (conj (lit x s) (lit x (!s)))) (q : Bool) :
    Cut r c (after r h q) := .literal x s q h rfl rfl (.refl _)

/-- At a one-sided cut the empty host cannot realize the positive maximum. -/
theorem empty_host (h : r.Γ c = some (conj (lit x s) (lit x (!s)))) (k : c ∈ r.cuts)
    (p : Uses r.X c q) (n : ¬ Uses r.X c (!q)) (a : Run (after r h (!q)) u) (f : Final u)
    (z : Ceiling r m) : 2 * count u.X ≤ m :=
  doubling (r:=after r h (!q)) (t:=after r h q) ⟨rfl,rfl,rfl,rfl,one_sided h p n⟩ a f
    (z.reduce (.single ⟨c,k,after_cut r h q⟩))

end PWS.LKStar.G12.Outer
