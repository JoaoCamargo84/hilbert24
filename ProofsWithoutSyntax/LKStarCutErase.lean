import ProofsWithoutSyntax.LKStarCutFresh

noncomputable section
open scoped Classical

namespace PWS.LKStar.Atomic

open Image Graph
open Weak (Site target)
open Perm (Addr ASeq)
open Ports (flip)

variable {L R L' R' : Port} {Ω : ASeq}

/-! ## Erasing an arbitrary opposite premise

No image or decoding assumption on R is necessary when L is unhit.
All retained roots keep their paths. -/

open Perm (Val NetAt)
variable {N : NetAt L.ι} {z : Addr}

lemma unhit_allowed (n : ¬ Nonempty L.Hit) (R : Port) : Allowed L R :=
  fun e => (n e).elim

lemma unhit_off (n : ¬ Nonempty L.Hit) (u : L.T) : ¬ L.atRoot u :=
  fun e => Port.missing n _ (Port.used_of e)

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

lemma unhit_row (h : Frame L R Ω) (n : ¬ Nonempty L.Hit) (u : Ends L R) (z : Addr) (p : Path) :
    row h.tip z u p ↔ row L.tip z (dropEnds L R n u) p := by
  rw [row,h.left_tip (unhit_proj n u)]
  rfl

theorem erasure_card (h : Frame L R Ω) (ok : Allowed L R) (n : ¬ Nonempty L.Hit) :
    Nat.card (compose h ok).W = Nat.card L.X.W :=
  Nat.card_congr ((dropEnds L R n).trans L.d.e)

theorem erasure_joins (h : Frame L R Ω) (ok : Allowed L R) (n : ¬ Nonempty L.Hit) :
    joins (compose h ok) = joins L.X := by
  rw [part_sum L]
  apply finsum_congr
  intro z
  by_cases b : z ≠ L.x ∧ L.Γ z ≠ none
  · unfold part
    rw [h.left b.1 b.2]
    cases L.Γ z with
    | none => rfl
    | some A =>
      exact localJoins_map (A:=A) (G:=graphOf L R) (H:=L.g)
        (P:=row h.tip z) (F:=row L.tip z) (dropEnds L R n)
        (unhit_adj n) (fun u p => unhit_row h n u z p)
  rw [part_none (fun a c => b ⟨a,c⟩)]
  cases Ω z with
  | none => rfl
  | some A =>
    apply localJoins_empty (G:=graphOf L R) (A:=A) (P:=row h.tip z)
    rintro u ⟨p,m⟩
    have a := ((unhit_row h n u z p).mp m).1
    subst z
    exact b ⟨unhit_off n _,Option.ne_none_iff_exists'.mpr ⟨_,(L.tip _).live⟩⟩

theorem erasure_joinOK (h : Frame L R Ω) (ok : Allowed L R) (n : ¬ Nonempty L.Hit) :
    JoinOK (compose h ok) ↔ JoinOK L.X := by
  constructor
  · intro t z A m
    by_cases e : z = L.x
    · subst z
      cases Option.some.inj (L.lit.symm.trans m)
      trivial
    have k := (h.left e (by simp [m])).trans m
    have a : Test (graphOf L R) A (row h.tip z) := t _ _ k
    exact a.map ((dropEnds L R n).trans L.d.e) (unhit_adj n)
      (fun u p => unhit_row h n u z p)
  · intro t z A m
    by_cases a : z ≠ L.x ∧ L.Γ z ≠ none
    · have e := L.d.test t ((h.left a.1 a.2).symm.trans m)
      let f := dropEnds L R n
      change Test (graphOf L R) A (row h.tip z)
      apply e.map f.symm
      · intro u v
        rw [unhit_adj n]
        simp [f]
      · intro u p
        rw [unhit_row h n]
        simp [f]
    apply Test.empty
    rintro u ⟨p,b⟩
    have eq := ((unhit_row h n u z p).mp b).1
    subst z
    exact a ⟨unhit_off n _,Option.ne_none_iff_exists'.mpr ⟨_,(L.tip _).live⟩⟩

theorem erasure_weak (h : Frame L R Ω) (ok : Allowed L R) (n : ¬ Nonempty L.Hit)
    (hi : Perm.Incomp Ω) (hf : (rootsOf Ω).Finite) (a : WeakImage L.X) :
    WeakImage (compose h ok) :=
  (weak_image_iff hi hf _).mpr ((erasure_joinOK h ok n).mpr a.join)

theorem erasure_full (h : Frame L R Ω) (ok : Allowed L R) (n : ¬ Nonempty L.Hit)
    (hi : Perm.Incomp Ω) (hf : (rootsOf Ω).Finite) (a : FullImage L.X) :
    FullImage (compose h ok) :=
  (full_image_iff hi hf _).mpr ((erasure_joinOK h ok n).mpr a.weak.join)

theorem erasure_weak_free (h : Frame L R Ω) (ok : Allowed L R) (n : ¬ Nonempty L.Hit)
    (hi : Perm.Incomp Ω) (hf : (rootsOf Ω).Finite) (a : WeakFree L.X) :
    WeakFree (compose h ok) := by
  apply (weak_image_mixfree_iff hi hf _).mpr
  rw [erasure_card h ok n]
  exact ⟨(erasure_joinOK h ok n).mpr a.data.1,a.data.2.imp_left h.left_conj⟩

theorem erasure_full_free (h : Frame L R Ω) (ok : Allowed L R) (n : ¬ Nonempty L.Hit)
    (hi : Perm.Incomp Ω) (hf : (rootsOf Ω).Finite) (a : FullFree L.X) :
    FullFree (compose h ok) :=
  (full_weak_mixfree _).mpr (erasure_weak_free h ok n hi hf ((full_weak_mixfree _).mp a))

/-- A dummy right forest is allowed. Nothing about its shape, labels or
graph is needed to calculate the erasure. -/
theorem empty_allocation (l : Decodes L.g L.tip N) (n : ¬ Nonempty L.Hit) (M : NetAt R.ι) :
    Allocation L.used N L.x M R.x where
  exactHit i := ((terms_spec l).2 i).symm
  allowed i m := (Port.missing n i (((terms_spec l).2 i).mp m)).elim

lemma erase_tracks (R : Port) (n : ¬ Nonempty L.Hit) (x : L.T) :
    Tracks (fun i => Expansion.one (keep R.ι (Port.missing n) i)) (leftRel L R) x := by
  refine ⟨by simp [Expansion.one],?_⟩
  rintro ⟨i|q,b⟩
  · simp [leftRel,proj,Expansion.one,keep,Subtype.ext_iff,Prod.ext_iff]
  · exact (n ⟨q.1⟩).elim

theorem erasure_decodes (h : Frame L R Ω) (n : ¬ Nonempty L.Hit)
    (l : Decodes L.g L.tip N) (M : NetAt R.ι) :
    Decodes (graphOf L R) h.tip (substitute (empty_allocation (R:=R) l n M)) := by
  apply decodes_of_read
  intro z
  rw [substitute_erases _ (Port.missing n)]
  have off (m : N z = none) : ¬ (hit (row h.tip z)).Nonempty := by
    rintro ⟨u,p,a⟩
    exact (l.live z).mpr ⟨_,((unhit_row h n u z p).mp a).1⟩ m
  by_cases e : z = L.x
  · have m : N z = none := by
      by_contra k
      obtain ⟨v,r⟩ := (l.live z).mp k
      exact unhit_off n v (r.trans e)
    rw [ite_eq_left e]
    exact ⟨by simp,recover_none (off m)⟩
  rw [ite_eq_right e]
  cases m : N z with
  | none => exact ⟨by simp,recover_none (off m)⟩
  | some v =>
    have k : L.Γ z ≠ none := by rw [l.type m]; simp
    refine ⟨?_,?_⟩
    · intro a b
      cases Option.some.inj b
      exact (h.left e k).trans (l.type m)
    · rw [h.left_row e k,← (l.exactAt m).eq]
      have t := (grows_extract (left_copies h (unhit_allowed n R) e)
        (fun i => Expansion.one (keep R.ι (Port.missing n) i)) v.1 v.2).rep
        (l.exactAt m).piece (fun x _ => erase_tracks R n x)
      rw [grow_rename] at t
      exact t

end PWS.LKStar.Atomic
