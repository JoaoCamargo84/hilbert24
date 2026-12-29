import ProofsWithoutSyntax.LKStarDerivationUnitBase

/-! # The cuts of a derivation and their names

A cut is named by the premises taken at the binary rules between the
root and the cut. A tensor, a Mix and a cut count as binary rules. Two
equal formulas, or two equal subderivations, at different places have
different names. A cut is ready when no other cut stands above it. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Derivation

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula
open PWS.LKStar.Units.Structural.Gentzen
open PWS.LKStar.Gentzen (Shuffle)

/-- The name of a cut. The root comes first. -/
abbrev Place := List Bool

variable {A B : Formula} {L M K : Seq} {p q r s : Code} {π ρ : Place} {n : ℕ} {b : Bool}

/-- The cuts with their formulas. -/
def tags (p : Code) : List (Place × Formula) := (sites p).map fun s => (s.path,s.formula)
def places (p : Code) : List Place := (sites p).map Site.path

/-- Go one premise further from the root. -/
def under (b : Bool) : Place × Formula → Place × Formula := Prod.map (b :: ·) id

lemma tags_places (p : Code) : (tags p).map Prod.fst = places p := by
  simp [tags,places,Function.comp_def]

@[simp] lemma tags_one : tags .one = [] := rfl
@[simp] lemma tags_ax (a : ℕ) : tags (.ax a) = [] := rfl
@[simp] lemma tags_ex (s : Shuffle) : tags (.ex s p) = tags p := rfl
@[simp] lemma tags_wk : tags (.wk A p) = tags p := rfl
@[simp] lemma tags_par : tags (.par p) = tags p := rfl
@[simp] lemma tags_ctr : tags (.ctr p) = tags p := rfl
@[simp] lemma tags_mix : tags (.mix n p q) =
    (tags p).map (under false) ++ (tags q).map (under true) := by
  simp [tags,sites,Site.under,under,Function.comp_def]
@[simp] lemma tags_tensor : tags (.tensor n p q) =
    (tags p).map (under false) ++ (tags q).map (under true) := by
  simp [tags,sites,Site.under,under,Function.comp_def]
@[simp] lemma tags_cut : tags (.cut A p q) =
    ([],A) :: ((tags p).map (under false) ++ (tags q).map (under true)) := by
  simp [tags,sites,Site.under,under,Function.comp_def]

@[simp] lemma places_one : places .one = [] := rfl
@[simp] lemma places_ax (a : ℕ) : places (.ax a) = [] := rfl
@[simp] lemma places_ex (s : Shuffle) : places (.ex s p) = places p := rfl
@[simp] lemma places_wk : places (.wk A p) = places p := rfl
@[simp] lemma places_par : places (.par p) = places p := rfl
@[simp] lemma places_ctr : places (.ctr p) = places p := rfl
@[simp] lemma places_mix : places (.mix n p q) =
    (places p).map (false :: ·) ++ (places q).map (true :: ·) := by
  simp [places,sites,Site.under,Function.comp_def]
@[simp] lemma places_tensor : places (.tensor n p q) =
    (places p).map (false :: ·) ++ (places q).map (true :: ·) := by
  simp [places,sites,Site.under,Function.comp_def]
@[simp] lemma places_cut : places (.cut A p q) =
    [] :: ((places p).map (false :: ·) ++ (places q).map (true :: ·)) := by
  simp [places,sites,Site.under,Function.comp_def]

/-- There are as many names as cuts, and no name is used twice. -/
theorem places_length (p : Code) : (places p).length = p.cuts := by
  rw [places,List.length_map,sites_length]

theorem places_nodup (p : Code) : (places p).Nodup := sites_nodup p

lemma places_nil : places p = [] ↔ p.cuts = 0 := by
  rw [← places_length,List.length_eq_zero_iff]

lemma Judges.places (h : Free p L) : places p = [] := places_nil.mpr h.zero

lemma places_free (h : LK p L) : places p = [] ↔ Free p L :=
  places_nil.trans h.free_iff.symm

/-! ## Ready cuts -/

/-- The cut π is present and no other cut stands above it. -/
def Ready (π : Place) (p : Code) : Prop :=
  π ∈ places p ∧ ∀ ρ ∈ places p, π <+: ρ → ρ = π

lemma ready_nil (e : places p = []) : ¬ Ready π p := fun h => by
  have m := h.1
  rw [e] at m
  cases m

/-- Two lists of names under the two premises of a binary rule. -/
lemma fork_mem {l m : List Place} :
    (π ∈ l.map (false :: ·) ++ m.map (true :: ·)) ↔
      (∃ ρ ∈ l, false::ρ = π) ∨ ∃ ρ ∈ m, true::ρ = π := by
  simp only [List.mem_append,List.mem_map]

lemma ready_left {l m : List Place} :
    ((false::π ∈ l.map (false :: ·) ++ m.map (true :: ·)) ∧
      ∀ ρ ∈ l.map (false :: ·) ++ m.map (true :: ·), false::π <+: ρ → ρ = false::π) ↔
    π ∈ l ∧ ∀ ρ ∈ l, π <+: ρ → ρ = π := by
  simp only [fork_mem,List.cons.injEq,true_and,exists_eq_right,reduceCtorEq,false_and,
    and_false,exists_false,or_false]
  refine and_congr_right fun _ => ⟨fun h ρ m a => ?_,?_⟩
  · exact (List.cons.inj (h _ (.inl ⟨ρ,m,rfl⟩) (List.cons_prefix_cons.mpr ⟨rfl,a⟩))).2
  · rintro h _ (⟨ρ,m,rfl⟩|⟨ρ,m,rfl⟩) a
    · rw [h ρ m (List.cons_prefix_cons.mp a).2]
    · cases (List.cons_prefix_cons.mp a).1

lemma ready_right {l m : List Place} :
    ((true::π ∈ l.map (false :: ·) ++ m.map (true :: ·)) ∧
      ∀ ρ ∈ l.map (false :: ·) ++ m.map (true :: ·), true::π <+: ρ → ρ = true::π) ↔
    π ∈ m ∧ ∀ ρ ∈ m, π <+: ρ → ρ = π := by
  simp only [fork_mem,List.cons.injEq,true_and,exists_eq_right,reduceCtorEq,false_and,
    and_false,exists_false,false_or]
  refine and_congr_right fun _ => ⟨fun h ρ m a => ?_,?_⟩
  · exact (List.cons.inj (h _ (.inr ⟨ρ,m,rfl⟩) (List.cons_prefix_cons.mpr ⟨rfl,a⟩))).2
  · rintro h _ (⟨ρ,m,rfl⟩|⟨ρ,m,rfl⟩) a
    · cases (List.cons_prefix_cons.mp a).1
    · rw [h ρ m (List.cons_prefix_cons.mp a).2]

@[simp] lemma ready_mixL : Ready (false::π) (.mix n p q) ↔ Ready π p := by
  rw [Ready,places_mix]; exact ready_left
@[simp] lemma ready_mixR : Ready (true::π) (.mix n p q) ↔ Ready π q := by
  rw [Ready,places_mix]; exact ready_right
@[simp] lemma ready_tensorL : Ready (false::π) (.tensor n p q) ↔ Ready π p := by
  rw [Ready,places_tensor]; exact ready_left
@[simp] lemma ready_tensorR : Ready (true::π) (.tensor n p q) ↔ Ready π q := by
  rw [Ready,places_tensor]; exact ready_right

@[simp] lemma ready_cutL : Ready (false::π) (.cut A p q) ↔ Ready π p := by
  rw [Ready,places_cut,List.mem_cons,List.forall_mem_cons]
  have e : ¬ (false::π <+: ([] : Place)) := by simp
  simp only [e,false_imp_iff,true_and,reduceCtorEq,false_or]
  exact ready_left
@[simp] lemma ready_cutR : Ready (true::π) (.cut A p q) ↔ Ready π q := by
  rw [Ready,places_cut,List.mem_cons,List.forall_mem_cons]
  have e : ¬ (true::π <+: ([] : Place)) := by simp
  simp only [e,false_imp_iff,true_and,reduceCtorEq,false_or]
  exact ready_right

/-- The cut at the root is ready exactly when both premises are cut-free. -/
@[simp] lemma ready_here : Ready [] (.cut A p q) ↔ places p = [] ∧ places q = [] := by
  rw [Ready,places_cut]
  constructor
  · rintro ⟨_,h⟩
    constructor <;> apply List.eq_nil_iff_forall_not_mem.mpr <;> intro ρ m
    · cases h (false::ρ) (List.mem_cons_of_mem _ (fork_mem.mpr (.inl ⟨ρ,m,rfl⟩)))
        (List.nil_prefix)
    · cases h (true::ρ) (List.mem_cons_of_mem _ (fork_mem.mpr (.inr ⟨ρ,m,rfl⟩)))
        (List.nil_prefix)
  · rintro ⟨a,b⟩
    simp [a,b]

@[simp] lemma ready_ex (s : Shuffle) : Ready π (.ex s p) ↔ Ready π p := Iff.rfl
@[simp] lemma ready_wk : Ready π (.wk A p) ↔ Ready π p := Iff.rfl
@[simp] lemma ready_par : Ready π (.par p) ↔ Ready π p := Iff.rfl
@[simp] lemma ready_ctr : Ready π (.ctr p) ↔ Ready π p := Iff.rfl

lemma le_top {l : List ℕ} {k : ℕ} (h : k ∈ l) : k ≤ l.foldr max 0 := by
  induction l with
  | nil => cases h
  | cons b l i =>
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.le_max_left ..
    · exact (i h).trans (Nat.le_max_right ..)

/-- Some cut is ready as long as a cut remains. In fact a ready cut
stands above every cut. -/
theorem ready_above (m : ρ ∈ places p) : ∃ π, ρ <+: π ∧ Ready π p := by
  generalize t : ((places p).map List.length).foldr max 0 = d
  obtain ⟨k,e⟩ : ∃ k, k + ρ.length = d :=
    ⟨_,Nat.sub_add_cancel (t ▸ le_top (List.mem_map_of_mem m))⟩
  induction k using Nat.strong_induction_on generalizing ρ with
  | ind k i =>
    by_cases h : ∀ τ ∈ places p, ρ <+: τ → τ = ρ
    · exact ⟨ρ,List.prefix_refl _,m,h⟩
    simp only [not_forall] at h
    obtain ⟨τ,m',a,b⟩ := h
    have lt : ρ.length < τ.length :=
      lt_of_le_of_ne a.length_le fun e => b (a.eq_of_length e).symm
    have le : τ.length ≤ d := t ▸ le_top (List.mem_map_of_mem m')
    obtain ⟨π,c,g⟩ := i (d - τ.length) (by omega) m' (Nat.sub_add_cancel le)
    exact ⟨π,a.trans c,g⟩

theorem some_ready (h : p.cuts ≠ 0) : ∃ π, Ready π p := by
  obtain ⟨ρ,m⟩ := List.exists_mem_of_ne_nil _ (mt places_nil.mp h)
  obtain ⟨π,_,r⟩ := ready_above m
  exact ⟨π,r⟩

/-- Two different ready cuts are independent. Neither stands above the
other. -/
theorem Ready.apart (h : Ready π p) (g : Ready ρ p) (n : π ≠ ρ) :
    ¬ π <+: ρ ∧ ¬ ρ <+: π :=
  ⟨fun a => n (h.2 _ g.1 a).symm,fun a => n (g.2 _ h.1 a)⟩

end PWS.LKStar.Units.Structural.Derivation
