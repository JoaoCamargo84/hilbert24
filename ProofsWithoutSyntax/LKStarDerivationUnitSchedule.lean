import ProofsWithoutSyntax.LKStarDerivationUnitAct

/-! # Schedules of derivations with units

A schedule names the original cuts in the order of their phases. The
schedules of a derivation are exactly the linear extensions of the order
in which an inner cut comes before every cut below it. Every initial
part of such an order can be completed, whatever results were chosen. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Derivation

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula
open PWS.LKStar.Units.Structural.Gentzen
open PWS.LKStar.Gentzen (Shuffle)

variable {A B : Formula} {L M K : Seq} {p q r s : Code} {π ρ : Place} {σ τ S : List Place}
  {w : Bool}

/-- One completed phase for each entry of the list. -/
inductive Program (w : Bool) : Code → List Place → Code → Prop
  | nil {p : Code} : Program w p [] p
  | cons {p q r : Code} {π : Place} {σ : List Place} :
      Act w π p q → Program w q σ r → Program w p (π::σ) r

lemma Program.append (h : Program w p σ q) (g : Program w q τ r) : Program w p (σ ++ τ) r := by
  induction h with
  | nil => exact g
  | cons a _ i => exact .cons a (i g)

lemma Program.split (h : Program w p (σ ++ τ) r) : ∃ q, Program w p σ q ∧ Program w q τ r := by
  induction σ generalizing p with
  | nil => exact ⟨p,.nil,h⟩
  | cons π σ i =>
    cases h with
    | cons a h => obtain ⟨q,b,c⟩ := i h; exact ⟨q,.cons a b,c⟩

theorem Program.typed (h : Program w p σ q) (t : LK p L) : LK q L := by
  induction h with
  | nil => exact t
  | cons a _ i => exact i (a.typed t)

theorem Program.walk (h : Program w p σ q) (t : LK p L) : Passage w L p q := by
  induction h with
  | nil => exact .refl
  | cons a _ i => exact (a.progress t).passage.trans (i (a.typed t))

/-- A run of LK*W that starts in LK*W stays there. -/
theorem Program.slim (h : Program true p σ q) (t : Slim True p L) : Slim True q L := by
  generalize e : true = w at h
  induction h with
  | nil => exact t
  | cons a _ i => subst e; exact i (a.slim t)

/-- A nonempty run contains a directed cut reduction. -/
theorem Program.progress (h : Program w p σ q) (t : LK p L) (n : σ ≠ []) :
    Directed w L p q := by
  cases h with
  | nil => exact absurd rfl n
  | cons a h =>
    obtain ⟨u,v,x,y,z⟩ := a.progress t
    exact ⟨u,v,x,y,z.trans (h.walk (a.typed t))⟩

/-- Completed phases are counted by original cuts. -/
theorem Program.places (h : Program w p σ q) : places q = (places p).filter fun ρ => ρ ∉ σ := by
  induction h with
  | nil => simp
  | cons a _ i =>
    rw [i,a.places,List.filter_filter]
    apply List.filter_congr
    intro ρ _
    simp [Bool.and_comm]

/-! ## Linear extensions -/

/-- Every cut of S once, and no cut before a cut that stands above it. -/
structure Legal (S σ : List Place) : Prop where
  all : σ.Perm S
  order : σ.Pairwise fun a b => ¬ a <+: b

lemma before_or {α : Type} {a b : α} {l : List α} (ha : a ∈ l) (hb : b ∈ l) (n : a ≠ b) :
    [a,b].Sublist l ∨ [b,a].Sublist l := by
  induction l with
  | nil => cases ha
  | cons c l i =>
    rcases List.mem_cons.mp ha with e|x
    · subst e
      exact .inl ((List.singleton_sublist.mpr
        ((List.mem_cons.mp hb).resolve_left (Ne.symm n))).cons_cons _)
    · rcases List.mem_cons.mp hb with e|y
      · subst e
        exact .inr ((List.singleton_sublist.mpr x).cons_cons _)
      · exact (i x y).imp (·.cons _) (·.cons _)

lemma not_both {α : Type} {a b : α} {l : List α} (d : l.Nodup) (s : [a,b].Sublist l)
    (t : [b,a].Sublist l) : False := by
  induction l with
  | nil => cases s
  | cons c l i =>
    obtain ⟨e,d⟩ := List.nodup_cons.mp d
    cases s with
    | cons _ s =>
      cases t with
      | cons _ t => exact i d s t
      | cons_cons _ t => exact e (s.subset (by simp))
    | cons_cons _ s =>
      cases t with
      | cons _ t => exact e (t.subset (by simp))
      | cons_cons _ t => exact e (s.subset (by simp))

/-- The definition as an order condition on pairs of cuts. The inner cut
of a comparable pair occurs before the outer one. -/
theorem legal_iff_extension (n : S.Nodup) : Legal S σ ↔ σ.Perm S ∧
    ∀ outer ∈ S, ∀ inner ∈ S, outer <+: inner → outer ≠ inner → [inner,outer].Sublist σ := by
  constructor
  · rintro ⟨a,b⟩
    refine ⟨a,fun x hx y hy h k => ?_⟩
    rcases before_or (a.mem_iff.mpr hx) (a.mem_iff.mpr hy) k with s|s
    · exact absurd h (List.pairwise_iff_forall_sublist.mp b s)
    · exact s
  · rintro ⟨a,b⟩
    refine ⟨a,List.pairwise_iff_forall_sublist.mpr fun {x y} s h => ?_⟩
    have d : σ.Nodup := a.nodup_iff.mpr n
    have k : x ≠ y := List.pairwise_iff_forall_sublist.mp d s
    exact not_both d s
      (b x (a.mem_iff.mp (s.subset (by simp))) y (a.mem_iff.mp (s.subset (by simp))) h k)

theorem legal_cons (n : S.Nodup) : Legal S (π::σ) ↔
    (π ∈ S ∧ ∀ ρ ∈ S, π <+: ρ → ρ = π) ∧ Legal (S.filter fun ρ => ρ ≠ π) σ := by
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨b,c⟩ := List.pairwise_cons.mp b
    have d := (List.nodup_cons.mp (a.nodup_iff.mpr n)).1
    refine ⟨⟨a.mem_iff.mp (by simp),fun ρ m h => ?_⟩,?_,c⟩
    · exact (List.mem_cons.mp (a.mem_iff.mpr m)).resolve_right fun m => b ρ m h
    · have e := a.filter fun ρ => decide (ρ ≠ π)
      rw [List.filter_cons_of_neg (by simp)] at e
      rwa [List.filter_eq_self.mpr] at e
      intro ρ m
      exact decide_eq_true fun h => d (h ▸ m)
  · rintro ⟨⟨m,h⟩,a,b⟩
    have e : S.Perm (π :: S.filter fun ρ => ρ ≠ π) := by
      have k := List.perm_cons_erase m
      rw [n.erase_eq_filter] at k
      exact k.trans (.of_eq (congrArg _ (List.filter_congr fun ρ _ => Bool.eq_iff_iff.mpr (by simp))))
    refine ⟨(a.cons π).trans e.symm,List.pairwise_cons.mpr ⟨fun ρ k c => ?_,b⟩⟩
    have k := List.mem_filter.mp (a.mem_iff.mp k)
    exact of_decide_eq_true k.2 (h ρ k.1 c)

lemma legal_nil : Legal S [] ↔ S = [] :=
  ⟨fun h => h.all.symm.eq_nil,fun h => ⟨h ▸ .refl _,.nil⟩⟩

/-- The first cut of a schedule is ready, and the rest is a schedule of
what remains. The chosen result of the phase does not matter. -/
theorem legal_step (h : Act w π p q) : Legal (Derivation.places p) (π::σ) ↔
    Legal (Derivation.places q) σ := by
  rw [legal_cons (places_nodup p),h.places]
  exact and_iff_right h.ready

/-! ## The schedules of a derivation -/

/-- A run that ends without cuts used a linear extension. -/
theorem Program.legal (h : Program w p σ q) (z : q.cuts = 0) :
    Legal (Derivation.places p) σ := by
  induction h with
  | nil => exact legal_nil.mpr (places_nil.mpr z)
  | cons a _ i => exact (legal_step a).mpr (i z)

/-- Every linear extension is the schedule of a run. -/
theorem Legal.program (h : Legal (Derivation.places p) σ) (t : LK p L) :
    ∃ q, Program w p σ q ∧ Free q L := by
  induction σ generalizing p with
  | nil => exact ⟨p,.nil,(places_free t).mp (legal_nil.mp h)⟩
  | cons π σ i =>
    obtain ⟨q,a⟩ := Ready.act ((legal_cons (places_nodup p)).mp h).1 t
    obtain ⟨r,b,c⟩ := i ((legal_step a).mp h) (a.typed t)
    exact ⟨r,.cons a b,c⟩

theorem schedules (t : LK p L) :
    (∃ q, Program w p σ q ∧ Free q L) ↔ Legal (Derivation.places p) σ :=
  ⟨fun ⟨_,a,b⟩ => a.legal b.zero,fun h => h.program t⟩

lemma some_program (t : LK p L) : ∃ σ q, Program w p σ q ∧ Free q L := by
  obtain ⟨n,e⟩ : ∃ n, n = p.cuts := ⟨_,rfl⟩
  induction n using Nat.strong_induction_on generalizing p with
  | ind n i =>
    by_cases z : p.cuts = 0
    · exact ⟨[],p,.nil,t.free_iff.mpr z⟩
    obtain ⟨π,h⟩ := some_ready z
    obtain ⟨q,a⟩ := h.act (w:=w) t
    have lt : q.cuts < p.cuts := by
      rw [← places_length,← places_length,a.places]
      exact List.length_filter_lt_length_iff_exists.mpr ⟨π,h.1,by simp⟩
    obtain ⟨σ,r,b,c⟩ := i q.cuts (e ▸ lt) (a.typed t) rfl
    exact ⟨π::σ,r,.cons a b,c⟩

/-- Any derivation has a schedule. -/
theorem some_legal (t : LK p L) : ∃ σ, Legal (Derivation.places p) σ := by
  obtain ⟨σ,q,a,b⟩ := some_program (w:=false) t
  exact ⟨σ,a.legal b.zero⟩

/-- The incomplete runs use exactly the initial parts of the linear
extensions. No choice of results leads to a dead end. -/
theorem partial_schedules (t : LK p L) :
    (∃ q, Program w p σ q) ↔ ∃ τ, Legal (Derivation.places p) (σ ++ τ) := by
  constructor
  · rintro ⟨q,h⟩
    obtain ⟨τ,r,a,b⟩ := some_program (h.typed t)
    exact ⟨τ,(h.append a).legal b.zero⟩
  · rintro ⟨τ,h⟩
    obtain ⟨r,a,_⟩ := h.program t
    obtain ⟨q,b,_⟩ := a.split
    exact ⟨q,b⟩

theorem Program.extend (h : Program w p σ q) (t : LK p L) :
    ∃ τ r, Program w q τ r ∧ Free r L ∧ Legal (Derivation.places p) (σ ++ τ) := by
  obtain ⟨τ,r,a,b⟩ := some_program (h.typed t)
  exact ⟨τ,r,a,b,(h.append a).legal b.zero⟩

/-- The number of phases of a complete run is the number of original
cuts. Cuts that a phase creates and removes are not counted. -/
theorem Program.count (h : Program w p σ q) : q.cuts + σ.length = p.cuts := by
  induction h with
  | nil => rfl
  | @cons p q _ π _ a _ i =>
    have k : (Derivation.places q).length + 1 = (Derivation.places p).length := by
      have e := (List.perm_cons_erase a.ready.1).length_eq
      rw [(places_nodup p).erase_eq_filter] at e
      rw [a.places,e,List.length_cons]
      exact congrArg (· + 1) (congrArg List.length
        (List.filter_congr fun ρ _ => Bool.eq_iff_iff.mpr (by simp)))
    rw [places_length,places_length] at k
    rw [List.length_cons]
    omega

/-- There is no infinite sequence of completed phases, whatever is chosen
in each of them. -/
theorem termination (w : Bool) : WellFounded fun q p : Code => ∃ π, Act w π p q :=
  (measure Code.cuts).wf.mono fun _ _ ⟨_,h⟩ => by
    have k := (Program.cons h .nil).count
    show Code.cuts _ < Code.cuts _
    rw [← k]; simp

/-- A derivation in which no phase is possible is cut-free. -/
theorem stuck_free (t : LK p L) (h : ∀ π q, ¬ Act w π p q) : Free p L := by
  refine t.free_iff.mpr ?_
  by_contra z
  obtain ⟨π,k⟩ := some_ready z
  obtain ⟨q,a⟩ := k.act t
  exact h π q a

/-- Every run of phases that cannot be continued ends with a cut-free
derivation, and its cuts form a legal schedule. -/
theorem maximal_phases (t : LK p L) (h : Program w p σ q) (k : ∀ π r, ¬ Act w π q r) :
    Free q L ∧ Legal (Derivation.places p) σ := by
  have f := stuck_free (h.typed t) k
  exact ⟨f,(schedules t).mp ⟨q,h,f⟩⟩

/-- Normalization. The path starts at the given derivation. It contains
a directed cut reduction as soon as the derivation has a cut. A cut-free
derivation is not changed. -/
theorem normalization (t : LK p L) : ∃ q, Free q L ∧ Passage w L p q ∧
    (p.cuts ≠ 0 → Directed w L p q) ∧ (p.cuts = 0 → q = p) := by
  obtain ⟨σ,q,h,f⟩ := some_program t
  refine ⟨q,f,h.walk t,fun n => h.progress t fun e => ?_,fun z => ?_⟩
  · subst e; cases h; exact n f.zero
  · cases h with
    | nil => rfl
    | cons a => exact absurd a.ready (ready_nil (places_nil.mpr z))

/-- **Normalization in LK*W.** From a derivation of LK*W the runs with
merges end in LK*W. -/
theorem slim_normalization (t : Slim True p L) : ∃ q, Slim False q L ∧ Passage true L p q ∧
    (p.cuts ≠ 0 → Directed true L p q) ∧ (p.cuts = 0 → q = p) := by
  obtain ⟨σ,q,h,f⟩ := some_program (w:=true) t.judges
  refine ⟨q,(h.slim t).free f,h.walk t.judges,fun n => h.progress t.judges fun e => ?_,fun z => ?_⟩
  · subst e; cases h; exact n f.zero
  · cases h with
    | nil => rfl
    | cons a => exact absurd a.ready (ready_nil (places_nil.mpr z))

end PWS.LKStar.Units.Structural.Derivation
