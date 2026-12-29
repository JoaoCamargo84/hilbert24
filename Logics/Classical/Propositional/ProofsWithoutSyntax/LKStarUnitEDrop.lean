import ProofsWithoutSyntax.LKStarUnitETwinTest
import ProofsWithoutSyntax.LKStarUnitECutCounts

/-! G7e. One singleton at a time.

A drop deletes one of two distinct twins. Every sequence of drops ends, and
every normal form is the collapse of the start. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Image

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Perm (Addr ASeq)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open Relation (ReflTransGen)

variable {Γ : ASeq} {X Y Z Z' : Annals Γ}

/-- Z is X without the one vertex x, which has another twin y. -/
def Drop (X Z : Annals Γ) : Prop :=
  ∃ (e : Z.W → X.W) (x y : X.W), Thins X Z e ∧ x ≠ y ∧ Twin X x y ∧
    ∀ w, (∃ u, e u = w) ↔ w ≠ x

abbrev Drops : Annals Γ → Annals Γ → Prop := ReflTransGen Drop

lemma Drop.thin (h : Drop X Z) : Thin X Z :=
  let ⟨e,_,_,t,_⟩ := h
  ⟨e,t⟩

theorem Drop.size (h : Drop X Z) : Nat.card Z.W + 1 = Nat.card X.W := by
  obtain ⟨e,x,_,t,_,_,r⟩ := h
  have a : Nat.card Z.W = Nat.card {w // w ≠ x} :=
    Nat.card_congr (Equiv.ofBijective (fun u => ⟨e u,(r _).mp ⟨u,rfl⟩⟩) ⟨
      fun _ _ k => t.inj (congrArg Subtype.val k),
      fun ⟨w,m⟩ => let ⟨u,k⟩ := (r w).mpr m; ⟨u,Subtype.ext k⟩⟩)
  rw [a,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_subtype_compl]
  have : 0 < Fintype.card X.W := Fintype.card_pos_iff.mpr ⟨x⟩
  simp
  omega

/-- A drop removes one singleton and nothing else. -/
theorem Drop.counts (h : Drop X Z) :
    pairs Z = pairs X ∧ singles Z + 1 = singles X := by
  have p := h.thin.pairs
  have a := h.size
  rw [vertex_count,vertex_count,p] at a
  exact ⟨p,by omega⟩

/-- Remove one chosen vertex which has a twin. -/
theorem drop_vertex {x y : X.W} (n : x ≠ y) (t : Twin X x y) :
    ∃ Z, ∃ e : Z.W → X.W, Thins X Z e ∧ ∀ w, (∃ u, e u = w) ↔ w ≠ x := by
  have r : ∀ w, ∃ v ∈ {v | v ≠ x}, Alike X w v := by
    intro w
    by_cases h : w = x
    · exact ⟨y,Ne.symm n,h ▸ .inr t⟩
    · exact ⟨w,h,.inl rfl⟩
  exact ⟨_,_,keepSome_thins X {v | v ≠ x} r,
    fun w => ⟨fun ⟨u,k⟩ => k ▸ u.property,fun m => ⟨⟨w,m⟩,rfl⟩⟩⟩

theorem drop_exists (h : ¬ Plain X) : ∃ Z, Drop X Z := by
  unfold Plain at h
  push Not at h
  obtain ⟨x,y,t,n⟩ := h
  obtain ⟨Z,e,a,r⟩ := drop_vertex n t
  exact ⟨Z,e,x,y,a,n,t,r⟩

/-- The normal forms are exactly the proofs without distinct twins. -/
theorem drop_normal : (∀ Z, ¬ Drop X Z) ↔ Plain X := by
  constructor
  · intro h
    by_contra n
    obtain ⟨Z,d⟩ := drop_exists n
    exact h Z d
  · rintro p Z ⟨_,x,y,_,n,t,_⟩
    exact n (p x y t)

theorem drop_terminates (Γ : ASeq) : WellFounded (fun Z X : Annals Γ => Drop X Z) := by
  apply Subrelation.wf (h₂ := (measure (fun X : Annals Γ => Nat.card X.W)).wf)
  intro Z X h
  exact Nat.lt_of_succ_le h.size.le

lemma Drops.thin (h : Drops X Z) : Thin X Z := by
  induction h with
  | refl => exact .of_iso (iso_refl _)
  | tail _ d ih => exact ih.trans d.thin

/-- Removing some twins is a sequence of drops, up to the final names. -/
theorem thin_drops : Thin X Z ↔ ∃ Y, Drops X Y ∧ Y.toData.Iso Z.toData := by
  constructor
  · generalize n : Nat.card X.W = k
    induction k using Nat.strong_induction_on generalizing X with
    | ind k ih =>
      rintro ⟨e,t⟩
      by_cases s : Function.Surjective e
      · let i := Equiv.ofBijective e ⟨t.inj,s⟩
        exact ⟨X,.refl,iso_symm ⟨i,t.adj,t.colour,fun u => (t.site u).symm⟩⟩
      · unfold Function.Surjective at s
        push Not at s
        obtain ⟨x,m⟩ := s
        obtain ⟨u,a⟩ := t.reps x
        have ne : x ≠ e u := fun h => m u h.symm
        obtain ⟨Y,f,b,r⟩ := drop_vertex ne (a.resolve_left ne)
        have d : Drop X Y := ⟨f,x,_,b,ne,a.resolve_left ne,r⟩
        choose g hg using fun v => (r (e v)).mpr (m v)
        have th : Thins Y Z g := by
          refine ⟨fun v w h => t.inj ?_,fun v => ?_,fun v w => ?_,fun v w => ?_,fun y => ?_⟩
          · rw [← hg,← hg,h]
          · rw [t.site,b.site,hg]
          · rw [t.adj,b.adj,hg,hg]
          · rw [t.colour,b.colour,hg,hg]
          · obtain ⟨v,k⟩ := t.reps (f y)
            exact ⟨v,(b.alike _ _).mpr (by rw [hg]; exact k)⟩
        obtain ⟨W,h,i⟩ := ih _ (by rw [← n,← d.size]; omega) rfl ⟨g,th⟩
        exact ⟨W,.head d h,i⟩
  · rintro ⟨Y,h,i⟩
    exact h.thin.trans (.of_iso i)

/-- Collapse is the normal form of dropping one vertex at a time. -/
theorem collapse_drops : Collapse X Z ↔
    ∃ Y, Drops X Y ∧ (∀ W, ¬ Drop Y W) ∧ Y.toData.Iso Z.toData := by
  constructor
  · rintro ⟨t,p⟩
    obtain ⟨Y,h,i⟩ := thin_drops.mp t
    exact ⟨Y,h,drop_normal.mpr (p.map (iso_symm i)),i⟩
  · rintro ⟨Y,h,n,i⟩
    exact ⟨thin_drops.mpr ⟨Y,h,i⟩,(drop_normal.mp n).map i⟩

/-- All maximal sequences agree up to isomorphism over the target. -/
theorem drops_confluent (h : Drops X Z) (p : ∀ W, ¬ Drop Z W) (k : Drops X Z')
    (q : ∀ W, ¬ Drop Z' W) : Z.toData.Iso Z'.toData :=
  Collapse.unique ⟨h.thin,drop_normal.mp p⟩ ⟨k.thin,drop_normal.mp q⟩

/-- The exact number of drops in every maximal sequence. -/
theorem Drops.length {n : ℕ} {f : ℕ → Annals Γ} (h : ∀ k < n, Drop (f k) (f (k+1))) :
    singles (f n) + n = singles (f 0) ∧ pairs (f n) = pairs (f 0) := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨a,b⟩ := ih (fun k m => h k (Nat.lt_succ_of_lt m))
    obtain ⟨c,d⟩ := (h n (Nat.lt_succ_self n)).counts
    exact ⟨by omega,c.trans b⟩

end PWS.LKStar.Units.Image
