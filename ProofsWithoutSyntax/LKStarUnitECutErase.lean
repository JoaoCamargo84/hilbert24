import ProofsWithoutSyntax.LKStarUnitECutFresh

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Atomic

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula
open PWS.LKStar.Units.Image Graph
open PWS.LKStar.Units.Structural.Perm (Addr ASeq NetAt Val)
open PWS.LKStar.Units.Structural.Image (FiniteRoots)

open Decodes (readRoot)
open PWS.LKStar.Image (hit Test localJoins localJoins_map localJoins_empty Represents)
open PWS.LKStar.Atomic (pull Copies Tracks)

variable {L R L' R' : Port} {Ω : ASeq}

/-! ## Erasing an arbitrary opposite premise

No image or decoding assumption on R is necessary when L is unhit.
All retained roots keep their paths. -/

variable {N : NetAt L.ι} {z : Addr}

lemma unhit_allowed (n : ¬ Nonempty L.Hit) (R : Port) : Allowed L R :=
  fun e => (n e).elim

lemma unhit_off (n : ¬ Nonempty L.Hit) (u : L.T) : ¬ L.atRoot u :=
  fun e => Port.missing n _ (Port.used_of e)

lemma unhit_mult (n : ¬ Nonempty L.Hit) : L.mult = 0 :=
  @Nat.card_of_isEmpty _ (not_nonempty_iff.mp n)

def dropEnds (L R : Port) (n : ¬ Nonempty L.Hit) : Ends L R ≃ L.T :=
  (dropEmpty L R n).prodCongr (Equiv.refl _)

lemma unhit_proj (n : ¬ Nonempty L.Hit) (u : Ends L R) :
    proj L R u = Sum.inl (dropEnds L R n u) := by
  rcases u with ⟨i|q,b⟩
  · rfl
  · exact (n ⟨q.1⟩).elim

lemma unhit_adj (n : ¬ Nonempty L.Hit) (u v : Ends L R) :
    (graphOf L R).Adj u v ↔ L.g.Adj (dropEnds L R n u) (dropEnds L R n v) := by
  rw [adj_def,unhit_proj n,unhit_proj n]
  rfl

lemma unhit_row (h : Frame L R Ω) (ok : Allowed L R) (n : ¬ Nonempty L.Hit)
    (u : Ends L R) (z : Addr) (p : Path) :
    (signOut h ok).rows z u p ↔ L.rows z (dropEnds L R n u) p :=
  h.rows_left ok (unhit_proj n u)

theorem erasure_card (h : Frame L R Ω) (ok : Allowed L R) (n : ¬ Nonempty L.Hit) :
    Nat.card (compose h ok).W = Nat.card L.X.W := by
  simpa [unhit_mult n] using compose_card h ok

theorem erasure_pairs (h : Frame L R Ω) (ok : Allowed L R) (n : ¬ Nonempty L.Hit) :
    pairs (compose h ok) = pairs L.X := by
  simpa [unhit_mult n] using compose_pairs h ok

theorem erasure_singles (h : Frame L R Ω) (ok : Allowed L R) (n : ¬ Nonempty L.Hit) :
    singles (compose h ok) = singles L.X := by
  simpa [unhit_mult n] using compose_singles h ok

theorem erasure_joins (h : Frame L R Ω) (ok : Allowed L R) (n : ¬ Nonempty L.Hit) :
    joins (compose h ok) = joins L.X := by
  rw [part_sum L,(signOut h ok).joins_eq,signOut_C]
  apply finsum_congr
  intro z
  by_cases b : z ≠ L.x ∧ L.Γ z ≠ none
  · unfold part
    rw [h.left b.1 b.2]
    cases L.Γ z with
    | none => rfl
    | some A =>
      exact localJoins_map (A:=shape A) (G:=graphOf L R) (H:=L.g)
        (P:=(signOut h ok).rows z) (F:=L.rows z) (dropEnds L R n)
        (unhit_adj n) (fun u p => unhit_row h ok n u z p)
  rw [part_none (fun a c => b ⟨a,c⟩)]
  cases Ω z with
  | none => rfl
  | some A =>
    apply localJoins_empty (G:=graphOf L R) (A:=shape A) (P:=(signOut h ok).rows z)
    rintro u ⟨p,m⟩
    have a := (unhit_row h ok n u z p).mp m
    refine b ⟨?_,row_live ⟨_,a⟩⟩
    rintro rfl
    exact unhit_off n _ (Port.atRoot_iff.mpr ⟨_,a⟩)

lemma erased_empty (h : Frame L R Ω) (ok : Allowed L R) (n : ¬ Nonempty L.Hit)
    (a : ¬ (z ≠ L.x ∧ L.Γ z ≠ none)) (u : Ends L R) : u ∉ hit ((signOut h ok).rows z) := by
  rintro ⟨p,b⟩
  have eq := (unhit_row h ok n u z p).mp b
  refine a ⟨?_,row_live ⟨_,eq⟩⟩
  rintro rfl
  exact unhit_off n _ (Port.atRoot_iff.mpr ⟨_,eq⟩)

theorem erasure_joinOK (h : Frame L R Ω) (ok : Allowed L R) (n : ¬ Nonempty L.Hit) :
    JoinOK (compose h ok) ↔ JoinOK L.X := by
  rw [(signOut h ok).joinOK_iff,signOut_C,L.d.joinOK_iff]
  constructor
  · intro t z A m
    by_cases e : z = L.x
    · subst z
      cases Option.some.inj (L.lit.symm.trans m)
      trivial
    exact (t _ _ ((h.left e (by simp [m])).trans m)).map (dropEnds L R n) (unhit_adj n)
      (fun u p => unhit_row h ok n u z p)
  · intro t z A m
    by_cases a : z ≠ L.x ∧ L.Γ z ≠ none
    · have e := t _ _ ((h.left a.1 a.2).symm.trans m)
      let f := dropEnds L R n
      apply e.map f.symm
      · intro u v
        rw [unhit_adj n]
        simp [f]
      · intro u p
        rw [unhit_row h ok n]
        simp [f]
    exact Test.empty (erased_empty h ok n a)

theorem erasure_unitOK (h : Frame L R Ω) (ok : Allowed L R) (n : ¬ Nonempty L.Hit) :
    UnitOK (compose h ok) ↔ UnitOK L.X := by
  rw [(signOut h ok).unitOK_iff,signOut_C,L.d.unitOK_iff]
  constructor
  · intro t z A m
    by_cases e : z = L.x
    · subst z
      cases Option.some.inj (L.lit.symm.trans m)
      trivial
    exact (t _ _ ((h.left e (by simp [m])).trans m)).map (dropEnds L R n) (unhit_adj n)
      (fun u p => unhit_row h ok n u z p)
  · intro t z A m
    by_cases a : z ≠ L.x ∧ L.Γ z ≠ none
    · have e := t _ _ ((h.left a.1 a.2).symm.trans m)
      let f := dropEnds L R n
      apply e.map f.symm
      · intro u v
        rw [unhit_adj n]
        simp [f]
      · intro u p
        rw [unhit_row h ok n]
        simp [f]
    exact UnitsOK.empty (erased_empty h ok n a)

theorem erasure_wide (h : Frame L R Ω) (ok : Allowed L R) (n : ¬ Nonempty L.Hit)
    (hi : Perm.Incomp Ω) (hf : FiniteRoots Ω) (a : WideImage L.X) :
    WideImage (compose h ok) :=
  (wide_iff hi hf _).mpr ((erasure_joinOK h ok n).mpr a.join)

theorem erasure_weak (h : Frame L R Ω) (ok : Allowed L R) (n : ¬ Nonempty L.Hit)
    (hi : Perm.Incomp Ω) (hf : FiniteRoots Ω) (a : WeakImage L.X) :
    WeakImage (compose h ok) :=
  (weak_iff hi hf _).mpr ⟨(erasure_joinOK h ok n).mpr a.join,(erasure_unitOK h ok n).mpr a.unit⟩

theorem erasure_full (h : Frame L R Ω) (ok : Allowed L R) (n : ¬ Nonempty L.Hit)
    (hi : Perm.Incomp Ω) (hf : FiniteRoots Ω) (a : FullImage L.X) :
    FullImage (compose h ok) :=
  (full_iff hi hf _).mpr ((erasure_joinOK h ok n).mpr a.join)

theorem erasure_full_free (h : Frame L R Ω) (ok : Allowed L R) (n : ¬ Nonempty L.Hit)
    (hi : Perm.Incomp Ω) (hf : FiniteRoots Ω) (a : FullFree L.X) :
    FullFree (compose h ok) := by
  refine (fullFree_iff hi hf _).mpr ⟨(erasure_joinOK h ok n).mpr a.data.1,?_⟩
  rw [erasure_pairs h ok n,erasure_singles h ok n]
  exact a.data.2.imp_left h.left_conj

theorem erasure_weak_free (h : Frame L R Ω) (ok : Allowed L R) (n : ¬ Nonempty L.Hit)
    (hi : Perm.Incomp Ω) (hf : FiniteRoots Ω) (a : WeakFree L.X) :
    WeakFree (compose h ok) := by
  obtain ⟨r,c⟩ := (@Structural.Image.mixfree_iff L.Γ narrow L.X).mp a
  exact (@Structural.Image.mixfree_iff Ω narrow _).mpr ⟨erasure_weak h ok n hi hf r,by
    rw [erasure_pairs h ok n,erasure_singles h ok n]
    exact c.imp_left h.left_conj⟩

/-- A dummy right forest is allowed. Nothing about its shape, labels or
graph is needed to calculate the erasure. -/
theorem empty_allocation (l : Decodes L.Γ L.g L.rows N) (n : ¬ Nonempty L.Hit)
    (M : NetAt R.ι) : Allocation L.used N L.x M R.x where
  exactHit i := ((terms_spec l).2 i).symm
  allowed i m := (Port.missing n i (((terms_spec l).2 i).mp m)).elim

lemma erase_tracks (R : Port) (n : ¬ Nonempty L.Hit) (x : L.T) :
    Tracks (fun i => Expansion.one (keep R.ι (Port.missing n) i)) (leftRel L R) x := by
  refine ⟨by simp [Expansion.one],?_⟩
  rintro ⟨i|q,b⟩
  · simp [leftRel,proj,Expansion.one,keep,Subtype.ext_iff,Prod.ext_iff]
  · exact (n ⟨q.1⟩).elim

theorem erasure_decodes (h : Frame L R Ω) (n : ¬ Nonempty L.Hit)
    (l : Decodes L.Γ L.g L.rows N) (M : NetAt R.ι) :
    Decodes Ω (graphOf L R) (signOut h (unhit_allowed n R)).rows
      (substitute (empty_allocation (R:=R) l n M)) := by
  apply Decodes.of_read
  intro z
  rw [substitute_erases _ (Port.missing n)]
  have off (m : N z = none) : ¬ (hit ((signOut h (unhit_allowed n R)).rows z)).Nonempty := by
    rintro ⟨u,p,a⟩
    exact (l.live z).mpr ⟨_,_,(unhit_row h _ n u z p).mp a⟩ m
  by_cases e : z = L.x
  · have m : N z = none := by
      by_contra k
      obtain ⟨v,s,r⟩ := (l.live z).mp k
      subst z
      exact unhit_off n v (Port.atRoot_iff.mpr ⟨_,r⟩)
    rw [ite_eq_left e]
    exact ⟨by simp,Wide.recover_none (off m)⟩
  rw [ite_eq_right e]
  cases m : N z with
  | none => exact ⟨by simp,Wide.recover_none (off m)⟩
  | some v =>
    have k : L.Γ z ≠ none := by rw [l.type m]; simp
    refine ⟨?_,?_⟩
    · intro a b
      cases Option.some.inj b
      exact (h.left e k).trans (l.type m)
    · rw [h.left_row _ e k,← (l.exactAt m).eq]
      have t := (grows_extract (left_copies h (unhit_allowed n R) e)
        (fun i => Expansion.one (keep R.ι (Port.missing n) i)) v.1 v.2).rep
        (l.exactAt m).piece (fun x _ => erase_tracks R n x)
      rw [grow_rename] at t
      exact t

end PWS.LKStar.Units.Structural.Atomic
