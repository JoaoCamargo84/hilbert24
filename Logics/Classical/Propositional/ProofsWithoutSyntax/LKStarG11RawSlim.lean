import ProofsWithoutSyntax.LKStarG11RawFamily

/-! # G11-b: the answer for the raw families of the full calculus without units

The fixed moves are `GenMove`: rotations, expansions, D and O1–O5. A path goes through mark-free
proofs of the same sequent, for `mf = true` through Mix-free ones.

* `raw_answer`: the redundant schemes of `mixlessRaw` are the two units of Mix and the two removals
  of a dead conjunction, in both readings. The other six are needed.
* `family_answer`: the same for the eight schemes `rawFamily` with Mix.
* `slim_presents`, `slim_irredundant`: seven schemes present, and each of them is needed. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Syn

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm PWS.LKStar.Weak.Full
open PWS.LKStar.Weak.Full.Val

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
  rcases n with s | ⟨s,β⟩ | s | s <;> cases s <;> rfl

lemma raw_ne {a b : RN} (h : a.Extra) (n : a ≠ b) : a.raw ≠ b.raw := by
  intro e
  have inh : a.raw.Param := ⟨mk [] [] [],by
    rcases a with s | ⟨s,β⟩ | s | s
    · exact h.elim
    · exact h.elim
    · cases s <;> exact fun _ k => nomatch k
    · cases s <;> exact fun _ k => nomatch k⟩
  have k : ∃ π, shape (a.raw.lhs π) = a.code := ⟨inh,shape_code a inh⟩
  rw [e] at k
  obtain ⟨π,k⟩ := k
  rw [shape_code] at k
  rcases a with s | ⟨s,β⟩ | s | s
  · exact h
  · exact h
  all_goals
    rcases b with t | ⟨t,γ⟩ | t | t <;> cases s <;> cases t <;> simp_all [RN.code]

/-! ## Families without the redundant schemes -/

/-- The scheme `n`, the two exchanges and the four deletions. -/
def slimNames (n : RN) : List RN :=
  [n,.exch true,.exch false,.del true true,.del true false,.del false true,.del false false]
def slim (n : RN) : List RawScheme := (slimNames n).map RN.raw

theorem slim_length (n : RN) : (slim n).length = 7 := rfl

lemma slim_subset (n : RN) : slim n ⊆ mixlessRaw := by
  intro S m
  obtain ⟨k,-,rfl⟩ := List.mem_map.mp m
  exact mem_mixlessRaw k

lemma slim_family (s : Bool) : slim (.unit s) ⊆ rawFamily := by
  rw [rawFamily_eq]
  cases s <;> simp [slim,slimNames]

lemma mem_slim (n k : RN) (h : k = n ∨ ¬ k.Extra) : k.raw ∈ slim n := by
  refine List.mem_map_of_mem (f := RN.raw) ?_
  rcases h with rfl | h
  · exact .head _
  rcases k with s | ⟨s,β⟩ | s | s
  · cases s <;> simp [slimNames]
  · cases s <;> cases β <;> simp [slimNames]
  · exact (h trivial).elim
  · exact (h trivial).elim

lemma slim_out {n k : RN} (h : k.Extra) (e : k ≠ n) : k.raw ∉ slim n := by
  intro m
  obtain ⟨j,m,f⟩ := List.mem_map.mp m
  refine raw_ne h ?_ f.symm
  rintro rfl
  rcases List.mem_cons.mp m with rfl | m
  · exact e rfl
  · rcases k with s | ⟨s,β⟩ | s | s
    · exact h
    · exact h
    all_goals simp at m

lemma wipe_walk {s : Bool} {p q : FPT} (m : (RN.wipe s).raw.Step p q) (k : p.MarkFree)
    (w : ∀ {C : Context} {x : Addr} {A B : Formula} {t : FPT}, C.MarkFree → t.MarkFree →
      FGood (C.plug (Raw.dead s x A .star (.wk (Raw.live s :: x) B t))) →
      Walk mf 𝓝 (C.plug (Raw.dead s x A .star (.wk (Raw.live s :: x) B t)))
        (C.plug (.wk x (Raw.conjOf s A B) t))) : Walk mf 𝓝 p q := by
  obtain ⟨V,θ,C,f,rfl,rfl,g,-,-⟩ := m
  have kC := (Context.markFree_plug.mp k).1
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

/-- **Seven schemes present the Mix-free proofs.** Either removal will do. -/
theorem slim_free (s : Bool) : RawPresents true (slim (.wipe s)) := by
  refine presents_of free_presents (slim_subset _) fun S l p q m k z => ?_
  obtain ⟨n,rfl⟩ := name_of l
  by_cases h : n = .wipe s ∨ ¬ n.Extra
  · exact .rel _ _ ⟨.inl ⟨_,mem_slim _ _ h,m⟩,fun e => (z e).1.trans (z e).2.symm⟩
  rcases n with t | ⟨t,β⟩ | t | t
  · exact (h (.inr id)).elim
  · exact (h (.inr id)).elim
  · exact (unit_mixes m (z rfl).1).elim
  · exact wipe_walk m k fun kC kt g => wipe_either s t (mem_slim _ _ (.inl rfl)) kt kC g

/-- **Seven schemes present all proofs with Mix.** Either unit will do. -/
theorem slim_wide (s : Bool) : RawPresents false (slim (.unit s)) := by
  refine presents_of wide_presents (slim_subset _) fun S l p q m k z => ?_
  rw [rawFamily_eq] at l
  have go {n : RN} (h : n = .unit s ∨ ¬ n.Extra ∨ ∃ t, n = .unit t) (m : n.raw.Step p q) :
      Walk false (slim (.unit s)) p q := by
    by_cases e : n = .unit s ∨ ¬ n.Extra
    · exact .rel _ _ ⟨.inl ⟨_,mem_slim _ _ e,m⟩,fun e => nomatch e⟩
    obtain ⟨t,rfl⟩ : ∃ t, n = .unit t := by tauto
    obtain ⟨V,θ,C,f,rfl,rfl,g,-,-⟩ := m
    have kk := Context.markFree_plug.mp k
    cases t
    · exact (Fwd.any_unit s false (mem_slim _ _ (.inl rfl)) (Context.good g) kk.2).2.2.2 C kk.1 g
    · exact (Fwd.any_unit s true (mem_slim _ _ (.inl rfl)) (Context.good g) kk.2).2.2.2 C kk.1 g
  simp only [List.mem_cons,List.not_mem_nil,or_false] at l
  rcases l with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact go (by simp [RN.Extra]) m

/-- A larger sound family presents too. -/
theorem RawPresents.mono (P : RawPresents mf 𝓜) (a : 𝓜 ⊆ 𝓝) (b : 𝓝 ⊆ mixlessRaw) :
    RawPresents mf 𝓝 := presents_of P b fun S l _ _ m _ z =>
  .rel _ _ ⟨.inl ⟨S,a l,m⟩,fun e => (z e).1.trans (z e).2.symm⟩

/-- `slimOf` names one presenting family of seven for each reading. -/
def slimOf (mf s : Bool) : RN := if mf then .wipe s else .unit s

theorem slim_presents (mf s : Bool) : RawPresents mf (slim (slimOf mf s)) := by
  cases mf
  exacts [slim_wide s,slim_free s]

/-- **No scheme of the family of seven can be deleted.** -/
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
  · refine Needed.mono ?_ (slim_subset _)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [raw_exch_needed _ _,raw_exch_needed _ _,raw_del_needed _ _ _,raw_del_needed _ _ _,
      raw_del_needed _ _ _,raw_del_needed _ _ _]

/-- **The answer for the ten schemes `mixlessRaw`**, with and without Mix. -/
theorem raw_answer (mf : Bool) (n : RN) :
    (n.Extra → RawRedundant mf mixlessRaw n.raw) ∧ (¬ n.Extra → RawNeeded mf mixlessRaw n.raw) := by
  constructor
  · intro h
    obtain ⟨s,e⟩ : ∃ s, n ≠ slimOf mf s := by
      by_cases e : n = slimOf mf true
      · exact ⟨false,by rw [e]; cases mf <;> simp [slimOf]⟩
      · exact ⟨true,e⟩
    exact ⟨_,slim_subset _,slim_out h e,slim_presents mf s⟩
  · intro h
    rcases n with s | ⟨s,β⟩ | s | s
    · exact raw_exch_needed _ _
    · exact raw_del_needed _ _ _
    · exact (h trivial).elim
    · exact (h trivial).elim

/-- **The answer for the eight schemes `rawFamily`** with Mix. -/
theorem family_answer : (∀ s, RawRedundant false rawFamily (RN.raw (.unit s))) ∧
    (∀ s, RawNeeded false rawFamily (RN.raw (.exch s))) ∧
    ∀ s β, RawNeeded false rawFamily (RN.raw (.del s β)) := by
  have sub : rawFamily ⊆ mixlessRaw := by
    intro S m; exact .tail _ (.tail _ m)
  exact ⟨fun s => ⟨_,slim_family (!s),slim_out trivial (by cases s <;> simp),slim_wide _⟩,
    fun s => (raw_exch_needed _ _).mono sub,fun s β => (raw_del_needed _ _ _).mono sub⟩

end PWS.LKStar.Syn
