import ProofsWithoutSyntax.LKStarG11UnitFamily

/-! # G11-b: the answer for the raw family of the full calculus with units

The fixed moves are `LocalMove`: rotations, expansions, D and O1–O4. A path goes through mark-free
proofs of the same sequent, for `mf = true` through Mix-free ones.

* `raw_answer`: the redundant schemes of `rawFamily` are the two units of Mix and the two removals
  of a dead conjunction, in both readings. The other eight are needed.
* `slim_presents`, `slim_irredundant`: nine schemes present, and each of them is needed. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Syn

open PWS.LKStar.Units PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm PWS.LKStar.Units.Structural.Weak.Full
open PWS.LKStar.Units.Structural.Weak.Full.Val

variable {𝓜 𝓝 : List RawScheme} {mf : Bool}

/-! ## The names are distinct -/

def shape : OT → ℕ
  | .mix .star _ => 1
  | .mix _ _ => 2
  | .and _ (.wk _ _ .star) (.wk ..) => 3
  | .and _ (.wk ..) (.wk ..) => 4
  | _ => 0

/-- The schemes that a presenting family can lose. -/
def RN.Extra : RN → Prop
  | .unit _ | .wipe _ => True
  | _ => False

def RN.code : RN → ℕ
  | .unit true => 1
  | .unit false => 2
  | .wipe true => 3
  | .wipe false => 4
  | _ => 0

lemma shape_code (n : RN) (π : n.raw.Param) : shape (n.raw.lhs π) = n.code := by
  rcases n with s | ⟨s,β⟩ | s | s | s <;> cases s <;> rfl

lemma raw_ne {a b : RN} (h : a.Extra) (n : a ≠ b) : a.raw ≠ b.raw := by
  intro e
  have inh : a.raw.Param := ⟨mk [] [] [],by
    rcases a with s | ⟨s,β⟩ | s | s | s
    · exact h.elim
    · exact h.elim
    · cases s <;> exact fun _ k => nomatch k
    · cases s <;> exact fun _ k => nomatch k
    · exact h.elim⟩
  have k : ∃ π, shape (a.raw.lhs π) = a.code := ⟨inh,shape_code a inh⟩
  rw [e] at k
  obtain ⟨π,k⟩ := k
  rw [shape_code] at k
  rcases a with s | ⟨s,β⟩ | s | s | s
  · exact h
  · exact h
  rotate_left 2
  · exact h
  all_goals
    rcases b with t | ⟨t,γ⟩ | t | t | t <;> cases s <;> cases t <;> simp_all [RN.code]

/-! ## Families without the redundant schemes -/

/-- The scheme `n`, the two exchanges and the six deletions. -/
def slimNames (n : RN) : List RN :=
  [n,.exch true,.exch false,.del true true,.del true false,.del false true,.del false false,
    .one true,.one false]
def slim (n : RN) : List RawScheme := (slimNames n).map RN.raw

theorem slim_length (n : RN) : (slim n).length = 9 := rfl

lemma slim_subset (n : RN) : slim n ⊆ rawFamily := by
  intro S m
  obtain ⟨k,-,rfl⟩ := List.mem_map.mp m
  exact raw_mem k

lemma mem_slim (n k : RN) (h : k = n ∨ ¬ k.Extra) : k.raw ∈ slim n := by
  refine List.mem_map_of_mem (f := RN.raw) ?_
  rcases h with rfl | h
  · exact .head _
  rcases k with s | ⟨s,β⟩ | s | s | s
  · cases s <;> simp [slimNames]
  · cases s <;> cases β <;> simp [slimNames]
  · exact (h trivial).elim
  · exact (h trivial).elim
  · cases s <;> simp [slimNames]

lemma slim_out {n k : RN} (h : k.Extra) (e : k ≠ n) : k.raw ∉ slim n := by
  intro m
  obtain ⟨j,m,f⟩ := List.mem_map.mp m
  refine raw_ne h ?_ f.symm
  rintro rfl
  rcases List.mem_cons.mp m with rfl | m
  · exact e rfl
  · rcases k with s | ⟨s,β⟩ | s | s | s
    · exact h
    · exact h
    rotate_left 2
    · exact h
    all_goals simp at m

lemma wipe_walk {s : Bool} {p q : FPT} (m : (RN.wipe s).raw.Step p q) (k : p.MarkFree)
    (w : ∀ {C : Context} {x : Addr} {A B : Formula} {t : FPT}, C.MarkFree → t.MarkFree →
      FGood (C.plug (Raw.dead s x A .star (.wk (Raw.live s :: x) B t))) →
      Walk mf 𝓝 (C.plug (Raw.dead s x A .star (.wk (Raw.live s :: x) B t)))
        (C.plug (.wk x (Raw.conjOf s A B) t))) : Walk mf 𝓝 p q := by
  obtain ⟨V,θ,C,f,rfl,rfl,g,-,-⟩ := m
  have kC := (markFree_plug.mp k).1
  cases s
  · exact w (C := C) (x := V.1.addr 0) (A := V.1.form 0) (B := V.1.form 1) (t := θ 0) kC
      (f 0 (by decide)).1 g
  · exact w (C := C) (x := V.1.addr 0) (A := V.1.form 0) (B := V.1.form 1) (t := θ 0) kC
      (f 0 (by decide)).1 g

lemma unit_mixes {s : Bool} {p q : FPT} (m : (RN.unit s).raw.Step p q) : fMixes p ≠ 0 := by
  obtain ⟨V,θ,C,f,rfl,-⟩ := m
  have un (C : Context) {t : FPT} (h : fMixes t ≠ 0) : fMixes (C.plug t) ≠ 0 := by
    induction C <;> simp_all [Context.plug,fMixes]
  refine un C ?_
  cases s <;> simp [RN.raw,RN.schema,Schema.toRaw,r_unitL,r_unitR,Frame.toOT,OT.rawFill,fMixes]

/-- **Nine schemes present the Mix-free proofs.** Either removal will do. -/
theorem slim_free (s : Bool) : RawPresents true (slim (.wipe s)) := by
  refine presents_of (family_presents true) (slim_subset _) fun S l p q m k z => ?_
  obtain ⟨n,rfl⟩ := name_of l
  by_cases h : n = .wipe s ∨ ¬ n.Extra
  · exact .rel _ _ ⟨.inl ⟨_,mem_slim _ _ h,m⟩,fun e => (z e).1.trans (z e).2.symm⟩
  rcases n with t | ⟨t,β⟩ | t | t | t
  · exact (h (.inr id)).elim
  · exact (h (.inr id)).elim
  · exact (unit_mixes m (z rfl).1).elim
  · exact wipe_walk m k fun kC kt g => wipe_either s t (mem_slim _ _ (.inl rfl)) kt kC g
  · exact (h (.inr id)).elim

/-- **Nine schemes present all proofs with Mix.** Either unit will do. -/
theorem slim_wide (s : Bool) : RawPresents false (slim (.unit s)) := by
  refine presents_of (family_presents false) (slim_subset _) fun S l p q m k z => ?_
  obtain ⟨n,rfl⟩ := name_of l
  by_cases e : n = .unit s ∨ ¬ n.Extra
  · exact .rel _ _ ⟨.inl ⟨_,mem_slim _ _ e,m⟩,fun e => nomatch e⟩
  rcases n with t | ⟨t,β⟩ | t | t | t
  · exact (e (.inr id)).elim
  · exact (e (.inr id)).elim
  · obtain ⟨V,θ,C,f,rfl,rfl,g,-,-⟩ := m
    have kk := markFree_plug.mp k
    cases t
    · exact (Fwd.any_unit s false (mem_slim _ _ (.inl rfl)) (Context.good g) kk.2).2.2.2 C kk.1 g
    · exact (Fwd.any_unit s true (mem_slim _ _ (.inl rfl)) (Context.good g) kk.2).2.2.2 C kk.1 g
  · refine wipe_walk m k fun {C x A B u} kC kt g => ?_
    have kd : (Raw.dead t x A .star (.wk (Raw.live t :: x) B u)).MarkFree := by
      cases t
      exacts [⟨kt,trivial⟩,⟨trivial,kt⟩]
    exact (Fwd.wide_wipe s t (mem_slim _ _ (.inl rfl)) (Context.good g) kd).2.2.2 C kC g
  · exact (e (.inr id)).elim

/-- A larger sound family presents too. -/
theorem RawPresents.mono (P : RawPresents mf 𝓜) (a : 𝓜 ⊆ 𝓝) (b : 𝓝 ⊆ rawFamily) :
    RawPresents mf 𝓝 := presents_of P b fun S l _ _ m _ z =>
  .rel _ _ ⟨.inl ⟨S,a l,m⟩,fun e => (z e).1.trans (z e).2.symm⟩

/-- `slimOf` names one presenting family of nine for each reading. -/
def slimOf (mf s : Bool) : RN := if mf then .wipe s else .unit s

theorem slim_presents (mf s : Bool) : RawPresents mf (slim (slimOf mf s)) := by
  cases mf
  exacts [slim_wide s,slim_free s]

/-- **No scheme of the family of nine can be deleted.** -/
theorem slim_irredundant (mf s : Bool) :
    ∀ S ∈ slim (slimOf mf s), RawNeeded mf (slim (slimOf mf s)) S := by
  intro S m
  obtain ⟨n,k,rfl⟩ := List.mem_map.mp m
  clear m
  have m := k
  rcases List.mem_cons.mp m with rfl | m
  · intro 𝓝 sub no
    have out {k : RN} (h : k.Extra) : k.raw ∉ 𝓝 := fun l => by
      by_cases e : k = slimOf mf s
      · subst e; exact no l
      · exact slim_out h e (sub l)
    exact raw_star_or (fun _ l => slim_subset _ (sub l)) (fun _ => out trivial)
      (fun _ => out trivial) mf
  · refine PWS.LKStar.Syn.Needed.mono ?_ (slim_subset _)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [raw_exch_needed _ _,raw_exch_needed _ _,raw_del_needed _ _ _,raw_del_needed _ _ _,
      raw_del_needed _ _ _,raw_del_needed _ _ _,raw_one_needed _ _,raw_one_needed _ _]

/-- **The answer for the twelve schemes `rawFamily`**, with and without Mix. -/
theorem raw_answer (mf : Bool) (n : RN) :
    (n.Extra → RawRedundant mf rawFamily n.raw) ∧ (¬ n.Extra → RawNeeded mf rawFamily n.raw) := by
  constructor
  · intro h
    obtain ⟨s,e⟩ : ∃ s, n ≠ slimOf mf s := by
      by_cases e : n = slimOf mf true
      · exact ⟨false,by rw [e]; cases mf <;> simp [slimOf]⟩
      · exact ⟨true,e⟩
    exact ⟨_,slim_subset _,slim_out h e,slim_presents mf s⟩
  · intro h
    rcases n with s | ⟨s,β⟩ | s | s | s
    · exact raw_exch_needed _ _
    · exact raw_del_needed _ _ _
    · exact (h trivial).elim
    · exact (h trivial).elim
    · exact raw_one_needed _ _

end PWS.LKStar.Units.Structural.Syn
