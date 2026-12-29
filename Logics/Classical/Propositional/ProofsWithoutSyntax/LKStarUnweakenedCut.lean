import ProofsWithoutSyntax.LKStarUnweakenedImage
import ProofsWithoutSyntax.LKStarUnweakenedCalculate
import ProofsWithoutSyntax.LKStarHughesFew

/-!
# A cut of proofs without weakening

Every result of G8b of two unweakened proofs is unweakened, for every cut formula and for any
number of Mix rules. If the inputs are Mix-free then so is every result.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Unweakened

open PWS.LKStar.Formula Graph Image
open Perm (Addr ASeq NetAt Val)
open Compound (Frame Reduce Target)
open Atomic (StrongAt Allowed)

variable {ι κ μ : Type} {Γ Δ Ω : ASeq} {i j z : Addr} {A : Formula} {a : ℕ} {s : Bool}
  {X : Annals Γ} {Y : Annals Δ} {Z : Annals Ω}

/-! ## A literal cut formula -/

lemma whole_grow (f : ι → Expansion μ) {A : Formula} (t : Tree ι A) :
    Whole A (Atomic.grow f A t) ↔ Whole A t := by
  induction A with
  | lit => exact Iff.rfl
  | conj A B i j =>
    change (∀ w ∈ Multiset.map _ t.terms,_) ↔ _
    rw [Multiset.forall_mem_map_iff]
    exact forall₂_congr fun w _ => and_congr (i w.1) (j w.2)
  | disj A B i j =>
    cases t with
    | left | right => exact Iff.rfl
    | both s u => exact and_congr (i s) (j u)

lemma whole_glue {A : Formula} {s t : Tree μ A} (h : Whole A s) (k : Whole A t) :
    Whole A (Atomic.glue A s t) := by
  induction A with
  | lit => trivial
  | conj A B => exact fun w m => (Multiset.mem_add.mp m).elim (h w) (k w)
  | disj A B i j =>
    cases s <;> cases t <;> first | exact h.elim | exact k.elim | exact ⟨i h.1 k.1,j h.2 k.2⟩

lemma whole_combine {I : Type} {f : I → Tree μ A} (h : ∀ i, Whole A (f i)) :
    ∀ l : List I, l ≠ [] → ∃ t, Atomic.combineTrees A f l = some t ∧ Whole A t
  | [],n => (n rfl).elim
  | i :: l,_ => by
    refine ⟨_,rfl,?_⟩
    cases e : Atomic.combineTrees A f l with
    | none => exact h i
    | some t =>
      have n : l ≠ [] := fun n => by subst n; cases e
      obtain ⟨u,b,w⟩ := whole_combine h l n
      obtain rfl := Option.some.inj (e.symm.trans b)
      exact whole_glue (h i) w

/-- The test on a graph whose vertices are named, read on a decoding into trees. -/
theorem decoded {G : SimpleGraph (Token ι)} {h : Token ι → Weak.Site Γ} {N : NetAt ι}
    (d : Decodes G h N) : (∀ z A, Γ z = some A → Plain G A (row h z)) ↔
      ∀ z, Γ z ≠ none → ∃ v, N z = some v ∧ WholeV v := by
  constructor
  · intro k z m
    obtain ⟨A,e⟩ := Option.ne_none_iff_exists'.mp m
    have p := k z A e
    obtain ⟨u,n⟩ := p.nonempty
    obtain ⟨a,c⟩ := Option.ne_none_iff_exists'.mp ((d.live z).mpr ⟨u,hit_row.mp n⟩)
    obtain rfl : A = a.1 := Option.some.inj (e.symm.trans (d.type c))
    have r := d.exactAt c
    rw [← r.eq] at p
    exact ⟨a,c,(plain_extract r.piece).mp p⟩
  · intro k z A e
    obtain ⟨a,c,w⟩ := k z (by rw [e]; exact Option.some_ne_none _)
    obtain rfl : A = a.1 := Option.some.inj (e.symm.trans (d.type c))
    have r := d.exactAt c
    rw [← r.eq]
    exact (plain_extract r.piece).mpr w

lemma signed (d : Signing X ι) : Unweakened X ↔ ∀ z A, Γ z = some A → Plain d.C A (row d.tips z) :=
  forall₃_congr fun _ _ _ => ⟨fun h => h.map d.e.symm (by
    intro x y
    obtain ⟨u,rfl⟩ := d.e.surjective x
    obtain ⟨v,rfl⟩ := d.e.surjective y
    simp [Signing.C]) (by
    intro x s
    obtain ⟨u,rfl⟩ := d.e.surjective x
    simp [row,Signing.tips]),fun h => h.map d.e (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)⟩

theorem compose_unweakened {L R : Atomic.Port} (h : Atomic.Frame L R Ω) (ok : Allowed L R)
    (jx : JoinOK L.X) (jy : JoinOK R.X) (ux : Unweakened L.X) (uy : Unweakened R.X) :
    Unweakened (Atomic.compose h ok) := by
  obtain ⟨N,l⟩ := L.d.decode jx
  obtain ⟨M,r⟩ := R.d.decode jy
  have hN := (decoded l).mp ((signed L.d).mp ux)
  have hM := (decoded r).mp ((signed R.d).mp uy)
  have ne : (Finset.univ : Finset {i // L.used i}).toList ≠ [] := by
    obtain ⟨x,m⟩ := ux.covers L.x (by rw [L.lit]; exact Option.some_ne_none _)
    let i := L.fibre.symm ⟨x,m⟩
    intro e
    have := Finset.mem_toList.mpr (Finset.mem_univ i)
    rw [e] at this
    cases this
  refine (decoded (Atomic.substitute_decodes h ok l r)).mpr fun z m => ?_
  rcases h.cover m with ⟨n,k⟩|⟨n,k⟩
  · obtain ⟨v,e,w⟩ := hN z k
    refine ⟨⟨v.1,Atomic.grow (Atomic.allocate ok l r).replace v.1 v.2⟩,?_,
      (whole_grow _ v.2).mpr w⟩
    simp only [Atomic.substitute,ite_eq_right n,e,Option.map_some,Option.some_or]
  · obtain ⟨v,e,w⟩ := hM z k
    obtain ⟨t,b,c⟩ := whole_combine (fun i => (whole_grow (Atomic.fresh (D:=L.used) i) v.2).mpr w)
      _ ne
    refine ⟨⟨v.1,t⟩,?_,c⟩
    simp only [Atomic.substitute,ite_eq_right n,Atomic.off_context l (h.swap.apart n k),
      Option.map_none,Option.none_or,e,Option.bind_some,Atomic.copied,b,Option.map_some]

/-! ## The number of Mix rules -/

lemma strong_of_gain {zs : List Addr} {l : Compound.Rows} (v : Compound.View X zs l)
    (t : Perm.Incomp Γ) (e : Enumerates Γ zs) (s : Compound.Sound l) (c : Covers X)
    (g : Hughes.gain l = 2) : StrongAt X 0 := by
  obtain ⟨u,p,m,i⟩ := (strong_image_mixes_iff t X 0).mpr ⟨c,v.join t e s,by
    rw [v.card e.1 s,v.joins t e s]
    unfold Hughes.gain at g
    omega⟩
  exact ⟨u,p,m,i⟩

/-! ## Every cut formula -/

/-- Every result of a cut of unweakened proofs is unweakened. Mix is allowed. -/
theorem reduce (f : Frame Γ Δ Ω i j A) (tx : Perm.Incomp Γ) (ty : Perm.Incomp Δ)
    (tz : Perm.Incomp Ω) (jx : JoinOK X) (jy : JoinOK Y) (ux : Unweakened X) (uy : Unweakened Y)
    (r : Reduce f X Y Z) : Unweakened Z := by
  have large (r : Compound.Large Compound.graphs i j X Y Z) : Unweakened Z := by
    obtain ⟨zs,ws,x,l,y,m,p,q,e,d,u,s,v,t,k,w⟩ := r
    have g : y.ty = x.ty.dual := by rw [(f.tail e u.1).1,(f.swap.tail d v.1).1]
    have so := (Compound.graph_safe k g s t).2.2
    rw [Compound.graph_forest] at k
    have fx := (view_unweakened u tx e s).mp ux
    have fy := (view_unweakened v ty d t).mp uy
    obtain ⟨L,M⟩ := Hughes.loyal_calculate k g (fx _ (List.mem_cons_self ..))
      (fy _ (List.mem_cons_self ..)) s t
    exact (view_unweakened w tz (f.enumerates e d) so).mpr fun x n =>
      (List.mem_append.mp n).elim
        (L.filled (fun x m => fx x (List.mem_cons_of_mem _ m)) x)
        (M.filled (fun x m => fy x (List.mem_cons_of_mem _ m)) x)
  cases A with
  | lit a s =>
    rcases r with ⟨k,e⟩|⟨k,e⟩
    · exact unweakened_of_iso e (compose_unweakened _ k jx jy ux uy)
    · exact unweakened_of_iso e (compose_unweakened _ k jy jx uy ux)
  | conj | disj => exact large r

/-- Without Mix in the inputs there is none in any result. -/
theorem reduce_mixfree (f : Frame Γ Δ Ω i j A) (tz : Perm.Incomp Ω)
    (px : StrongAt X 0) (py : StrongAt Y 0) (ux : Unweakened X) (uy : Unweakened Y)
    (r : Reduce f X Y Z) : StrongAt Z 0 ∧ Unweakened Z := by
  have tx : Perm.Incomp Γ := by obtain ⟨_,h,_⟩ := px; exact h.2.2
  have ty : Perm.Incomp Δ := by obtain ⟨_,h,_⟩ := py; exact h.2.2
  have z := reduce f tx ty tz px.data.2.1 py.data.2.1 ux uy r
  refine ⟨?_,z⟩
  have large (r : Compound.Large Compound.graphs i j X Y Z) : StrongAt Z 0 := by
    obtain ⟨zs,ws,x,l,y,m,p,q,e,d,u,s,v,t,k,w⟩ := r
    have g : y.ty = x.ty.dual := by rw [(f.tail e u.1).1,(f.swap.tail d v.1).1]
    have so := (Compound.graph_safe k g s t).2.2
    rw [Compound.graph_forest] at k
    have fx := (view_unweakened u tx e s).mp ux
    have fy := (view_unweakened v ty d t).mp uy
    exact strong_of_gain w tz (f.enumerates e d) so z.covers
      (Hughes.full_calculate k g (fx _ (List.mem_cons_self ..)) (fy _ (List.mem_cons_self ..)) s t
        (Hughes.view_gain u tx e s px) (Hughes.view_gain v ty d t py)).2.2
  have back {Z₁ : Annals Ω} (e : Z₁.toData.Iso Z.toData) (h : StrongAt Z₁ 0) : StrongAt Z 0 := by
    obtain ⟨t,p,m,i⟩ := h
    exact ⟨t,p,m,iso_trans (iso_symm e) i⟩
  cases A with
  | lit a s =>
    rcases r with ⟨k,e⟩|⟨k,e⟩
    · exact back e (Atomic.compose_strong_free _ k tz px py)
    · exact back e (Atomic.compose_strong_free _ k tz py px)
  | conj | disj => exact large r

/-- The number of links is determined by the conjunctions of the result. -/
theorem reduce_links (f : Frame Γ Δ Ω i j A) (tz : Perm.Incomp Ω)
    (px : StrongAt X 0) (py : StrongAt Y 0) (ux : Unweakened X) (uy : Unweakened Y)
    (r : Reduce f X Y Z) : Nat.card Z.W = 2 * (1 + joins Z) :=
  (reduce_mixfree f tz px py ux uy r).1.data.2.2

/-- The same for derivations: a cut of derivations without default rules has a derivation
without default rules, for every result. -/
theorem reduce_derivation (f : Frame Γ Δ Ω i j A) (tx : Perm.Incomp Γ) (ty : Perm.Incomp Δ)
    (tz : Perm.Incomp Ω) (jx : JoinOK X) (jy : JoinOK Y) (ux : Unweakened X) (uy : Unweakened Y)
    (r : Reduce f X Y Z) : ∃ (t : Perm.PT) (h : Perm.Proves t Ω), NoDefault t ∧
      Z.toData.Iso (strongProof h).toData :=
  (unweakened_iff tz Z).mp ⟨r.sound tz jx jy,reduce f tx ty tz jx jy ux uy r⟩

end PWS.LKStar.Unweakened
