import ProofsWithoutSyntax.LKStarG9RawCanon
import ProofsWithoutSyntax.LKStarG9Family

/-! # G9c, part 6: raw schemes and the finite presentation

`RawScheme` changes one clause of `Scheme`: a hole copy on the right side is the hole's
derivation with all stored addresses replaced by a map `f`, injective on the addresses
that occur. The map is part of the instance; it does not depend on the filling. Whether
the two sides are good is tested on the instance in `RawScheme.Step`, as the goal asks.

* `Scheme.toRaw`, `toRaw_step`: every transport scheme of Theorem N_DE is a raw scheme,
  with the same applications.
* `Syn.Schema.toRaw`: a mark-free syntactic schema gives a raw scheme.
* `rawFamily`: eight schemas with at most five rules on each side. The first two exchange
  two address variables under decidable side conditions.
* `raw_presentation`: with `GenMove` they present equality of combinatorial proofs on the
  ordinary full proofs of every sequent.
* `theoremNDE_raw_false`: the separation of `theoremNDE_finite` fails for raw schemes, on
  the same proofs `piY s` and for all `s` at once.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Full

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm

variable {p q t u : FPT} {x y z a b : Addr} {A B : Formula} {Γ : ASeq}

/-- Fill the holes, replacing every address stored in a moved copy. -/
def OT.rawFill (θ : ℕ → FPT) : OT → FPT
  | .hole i none => θ i
  | .hole i (some f) => (θ i).readdress f
  | .ax p q n => .ax p q n
  | .ident p q A => .ident p q A
  | .un r x t => .un r x (t.rawFill θ)
  | .and x t u => .and x (t.rawFill θ) (u.rawFill θ)
  | .mix t u => .mix (t.rawFill θ) (u.rawFill θ)
  | .wk x A t => .wk x A (t.rawFill θ)
  | .star => .star

/-- A sound scheme with raw readdressing. The fields are those of `Scheme`, except
`raw_map`. -/
structure RawScheme where
  Param : Type
  size : ℕ
  lhs : Param → OT
  rhs : Param → OT
  ctxVar : Param → ℕ → Prop
  explicit : Param → ℕ → ℕ
  Fills : Param → (ℕ → FPT) → Prop
  lhs_inPlace : ∀ π, (lhs π).InPlace
  lhs_rules : ∀ π, (lhs π).rules ≤ size
  rhs_rules : ∀ π, (rhs π).rules ≤ size
  explicit_le : ∀ π i, explicit π i ≤ size
  rhs_idx : ∀ π, ∀ i ∈ (rhs π).idx, i ∈ (lhs π).idx
  linear : ∀ π, ∀ i ∈ (lhs π).idx, ctxVar π i → i ∈ (rhs π).idx
  width_fill : ∀ π θ, Fills π θ → ∀ i ∈ (lhs π).idx, ¬ ctxVar π i → (θ i).width ≤ explicit π i
  /-- The substitution is injective on the addresses that occur in the hole. -/
  raw_map : ∀ π θ, Fills π θ → ∀ i f, (i, some f) ∈ (rhs π).holes →
    Set.InjOn f {w | (θ i).Occurs w}
  sound : ∀ π θ (C : Context), C.MarkFree → Fills π θ →
    FGood (C.plug ((lhs π).rawFill θ)) → FGood (C.plug ((rhs π).rawFill θ)) →
    (C.plug ((lhs π).rawFill θ)).concl = (C.plug ((rhs π).rawFill θ)).concl →
    Iso (C.plug ((lhs π).rawFill θ)) (C.plug ((rhs π).rawFill θ))

/-- An application: both instantiated sides are good and prove the same sequent. -/
def RawScheme.Step (S : RawScheme) (σ σ' : FPT) : Prop :=
  ∃ (π : S.Param) (θ : ℕ → FPT) (C : Context), S.Fills π θ ∧
    σ = C.plug ((S.lhs π).rawFill θ) ∧ σ' = C.plug ((S.rhs π).rawFill θ) ∧
    FGood σ ∧ FGood σ' ∧ σ.concl = σ'.concl

def RawSchemeMove (𝓜 : List RawScheme) (σ σ' : FPT) : Prop :=
  (∃ S ∈ 𝓜, S.Step σ σ') ∨ GenMove σ σ'

theorem RawScheme.Step.iso {S : RawScheme} {σ σ' : FPT} (m : S.Step σ σ') (k : σ.MarkFree) :
    Iso σ σ' := by
  obtain ⟨π, θ, C, f, rfl, rfl, g, g', c⟩ := m
  exact S.sound π θ C (Context.markFree_plug.mp k).1 f g g' c

/-! ## Transport embeds -/

/-- Replace the root map at each hole by the address map of its transport. -/
def OT.toRaw (Δ : ℕ → ASeq) : OT → OT
  | .hole i f => .hole i (f.map (stem (Δ i)))
  | .ax p q n => .ax p q n
  | .ident p q A => .ident p q A
  | .un r x t => .un r x (t.toRaw Δ)
  | .and x t u => .and x (t.toRaw Δ) (u.toRaw Δ)
  | .mix t u => .mix (t.toRaw Δ) (u.toRaw Δ)
  | .wk x A t => .wk x A (t.toRaw Δ)
  | .star => .star

lemma OT.toRaw_rules (Δ : ℕ → ASeq) (t : OT) : (t.toRaw Δ).rules = t.rules := by
  induction t <;> simp_all [OT.toRaw, OT.rules]

lemma OT.toRaw_holes (Δ : ℕ → ASeq) (t : OT) :
    (t.toRaw Δ).holes = t.holes.map fun h => (h.1, h.2.map (stem (Δ h.1))) := by
  induction t <;> simp_all [OT.toRaw, OT.holes]

lemma OT.toRaw_idx (Δ : ℕ → ASeq) (t : OT) : (t.toRaw Δ).idx = t.idx := by
  simp only [OT.idx, OT.toRaw_holes, List.map_map]; rfl

lemma OT.toRaw_fill {Δ : ℕ → ASeq} {θ : ℕ → FPT} : ∀ (t : OT),
    (∀ i ∈ t.idx, (θ i).concl = Δ i) → (t.toRaw Δ).rawFill θ = t.fill θ
  | .hole i none, _ => rfl
  | .hole i (some f), h => by
    simp only [OT.toRaw, Option.map_some, OT.rawFill, OT.fill, transport,
      h i (by simp [OT.idx, OT.holes])]
  | .ax .., _ | .ident .., _ | .star, _ => rfl
  | .un r x t, h | .wk x r t, h => by
    simp only [OT.toRaw, OT.rawFill, OT.fill, OT.toRaw_fill t h]
  | .and x t u, h | .mix t u, h => by
    simp only [OT.idx, OT.holes, List.map_append, List.mem_append] at h
    simp only [OT.toRaw, OT.rawFill, OT.fill, OT.toRaw_fill t fun i m => h i (.inl m),
      OT.toRaw_fill u fun i m => h i (.inr m)]

/-- Transport moves the occurring addresses injectively. -/
theorem stem_injOn (h : FGood t) {f : Addr → Addr} (k : TMap t.concl f) :
    Set.InjOn (stem t.concl f) {w | t.Occurs w} := by
  intro w hw w' hw' e
  obtain ⟨z, hz, l, rfl⟩ := FPT.exists_root h.1 hw
  obtain ⟨z', hz', l', rfl⟩ := FPT.exists_root h.1 hw'
  rw [stem_app h.2 f hz, stem_app h.2 f hz'] at e
  have zz : z = z' := by
    rcases List.suffix_or_suffix_of_suffix (List.suffix_append l (f z))
      (e ▸ List.suffix_append l' (f z')) with a | a
    · exact k z z' hz hz' a
    · exact (k z' z hz' hz a).symm
  subst zz
  rw [List.append_cancel_right e]

/-- **Every transport scheme is a raw scheme.** The instance records the sequents of the
holes, and the substitution is computed from them. -/
def Scheme.toRaw (S : Scheme) : RawScheme where
  Param := S.Param × (ℕ → ASeq)
  size := S.size
  lhs π := (S.lhs π.1).toRaw π.2
  rhs π := (S.rhs π.1).toRaw π.2
  ctxVar π := S.ctxVar π.1
  explicit π := S.explicit π.1
  Fills π θ := S.Fills π.1 θ ∧ ∀ i ∈ (S.lhs π.1).idx, FGood (θ i) ∧ (θ i).concl = π.2 i
  lhs_inPlace π := by
    refine ⟨by rw [OT.toRaw_idx]; exact (S.lhs_inPlace π.1).1, fun h m => ?_⟩
    rw [OT.toRaw_holes] at m
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp m
    change k.2.map _ = none
    rw [(S.lhs_inPlace π.1).2 k ‹_›]; rfl
  lhs_rules π := by rw [OT.toRaw_rules]; exact S.lhs_rules π.1
  rhs_rules π := by rw [OT.toRaw_rules]; exact S.rhs_rules π.1
  explicit_le π := S.explicit_le π.1
  rhs_idx π := by rw [OT.toRaw_idx, OT.toRaw_idx]; exact S.rhs_idx π.1
  linear π := by rw [OT.toRaw_idx, OT.toRaw_idx]; exact S.linear π.1
  width_fill π θ f := by rw [OT.toRaw_idx]; exact S.width_fill π.1 θ f.1
  raw_map π θ fl i f m := by
    rw [OT.toRaw_holes] at m
    obtain ⟨⟨j, g⟩, m', e⟩ := List.mem_map.mp m
    cases g with
    | none => simp at e
    | some g =>
      simp only [Option.map_some, Prod.mk.injEq, Option.some.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      obtain ⟨gd, c⟩ := fl.2 j (S.rhs_idx π.1 j (List.mem_map.mpr ⟨(j, some g), m', rfl⟩))
      rw [← c]
      exact stem_injOn gd (S.transport_map π.1 θ fl.1 j g m')
  sound π θ C mC fl := by
    rw [OT.toRaw_fill _ fun i m => (fl.2 i m).2,
      OT.toRaw_fill _ fun i m => (fl.2 i (S.rhs_idx π.1 i m)).2]
    exact S.sound π.1 θ C mC fl.1

/-- The embedding keeps the applications to mark-free proofs. -/
theorem Scheme.toRaw_step (S : Scheme) (k : p.MarkFree) : S.toRaw.Step p q ↔ S.Step p q := by
  constructor
  · rintro ⟨π, θ, C, fl, rfl, rfl, h⟩
    refine ⟨π.1, θ, C, fl.1, ?_, ?_, h⟩
    · exact congrArg C.plug (OT.toRaw_fill _ fun i m => (fl.2 i m).2)
    · exact congrArg C.plug (OT.toRaw_fill _ fun i m => (fl.2 i (S.rhs_idx π.1 i m)).2)
  · rintro ⟨π, θ, C, fl, rfl, rfl, g, g', c⟩
    have hd : ∀ i ∈ (S.lhs π).idx, FGood (θ i) := fun i m =>
      (OT.InPlace.good (S.lhs_inPlace π) (Context.good g) (Context.markFree_plug.mp k).2 m).1
    refine ⟨(π, fun i => (θ i).concl), θ, C, ⟨fl, fun i m => ⟨hd i m, rfl⟩⟩, ?_, ?_, g, g', c⟩
    · exact congrArg C.plug (OT.toRaw_fill _ fun _ _ => rfl).symm
    · exact congrArg C.plug (OT.toRaw_fill _ fun _ _ => rfl).symm

end PWS.LKStar.Weak.Full

/-! ## Raw schemes from syntax -/

namespace PWS.LKStar.Syn

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm PWS.LKStar.Weak.Full

/-- The value of a mark-free frame as an open full derivation. -/
def Frame.toOT (V : Val) : Frame → OT
  | .hole i [] => .hole i none
  | .hole i (c :: l) => .hole i (some (subst V (c :: l)))
  | .ax a b n => .ax (a.at V) (b.at V) (V.name n)
  | .star => .star
  | .un r a t => .un (r.at V) (a.at V) (t.toOT V)
  | .and a t u => .and (a.at V) (t.toOT V) (u.toOT V)
  | .mix t u => .mix (t.toOT V) (u.toOT V)
  | .wk a A t => .wk (a.at V) (A.at V) (t.toOT V)
  | .mark _ t => t.toOT V

lemma toOT_idx (V : Val) (t : Frame) : (t.toOT V).idx = t.uses := by
  induction t with
  | hole i l => cases l <;> rfl
  | ax | star => rfl
  | un _ _ _ ih | wk _ _ _ ih | mark _ _ ih => exact ih
  | and _ _ _ i j | mix _ _ i j =>
    simp only [OT.idx, Frame.uses, Frame.toOT, OT.holes, Frame.holes, List.map_append] at *
    rw [i, j]

lemma toOT_rules (V : Val) (t : Frame) : (t.toOT V).rules ≤ t.size := by
  induction t with
  | hole i l => cases l <;> exact le_rfl
  | ax | star => exact le_rfl
  | un _ _ _ ih | wk _ _ _ ih => exact Nat.succ_le_succ ih
  | mark _ _ ih => exact ih.trans (Nat.le_succ _)
  | and _ _ _ i j | mix _ _ i j => exact Nat.succ_le_succ (Nat.add_le_add i j)

lemma toOT_holes (V : Val) (t : Frame) : ∀ h ∈ (t.toOT V).holes,
    ∃ l, (h.1, l) ∈ t.holes ∧ h.2 = if l = [] then none else some (subst V l) := by
  induction t with
  | hole i l =>
    cases l <;> intro h m <;> obtain rfl := List.mem_singleton.mp m
    · exact ⟨[], List.mem_singleton.mpr rfl, rfl⟩
    · exact ⟨_, List.mem_singleton.mpr rfl, by simp⟩
  | ax | star => intro _ m; cases m
  | un _ _ _ ih | wk _ _ _ ih | mark _ _ ih => exact ih
  | and _ _ _ i j | mix _ _ i j =>
    intro h m
    rcases List.mem_append.mp m with m | m
    · obtain ⟨l, a, b⟩ := i h m; exact ⟨l, List.mem_append.mpr (.inl a), b⟩
    · obtain ⟨l, a, b⟩ := j h m; exact ⟨l, List.mem_append.mpr (.inr a), b⟩

/-- Ordinary raw schemas. The left side uses each hole once, in place, the right side
keeps each hole that has a context variable, no side has marks, and every substitution is
injective on all addresses whenever the side conditions hold. -/
structure Schema.Raw (S : Schema) : Prop where
  nodup : S.lhs.uses.Nodup
  place : ∀ h ∈ S.lhs.holes, h.2 = []
  uses : ∀ i ∈ S.rhs.uses, i ∈ S.lhs.uses
  keep : ∀ i ∈ S.lhs.uses, (S.holes i).ctx = true → i ∈ S.rhs.uses
  markFree : S.lhs.MarkFree ∧ S.rhs.MarkFree
  injective : ∀ V, (∀ c ∈ S.conds, c.Holds V) → ∀ h ∈ S.rhs.holes,
    Function.Injective (subst V h.2)

/-- The holes prove their sequents without marks. -/
def Schema.Fits (S : Schema) (V : Val) (θ : ℕ → FPT) : Prop :=
  ∀ i ∈ S.lhs.uses, (θ i).MarkFree ∧ (S.holes i).Fits V (θ i).concl

def Schema.RawSound (S : Schema) : Prop :=
  ∀ V θ, (∀ c ∈ S.conds, c.Holds V) → S.Fits V θ →
    FGood ((S.lhs.toOT V).rawFill θ) → FGood ((S.rhs.toOT V).rawFill θ) →
    ((S.lhs.toOT V).rawFill θ).concl = ((S.rhs.toOT V).rawFill θ).concl →
    Weak.Full.Iso ((S.lhs.toOT V).rawFill θ) ((S.rhs.toOT V).rawFill θ)

lemma fits_width {V : Val} {H : HoleSeq} {t : FPT} (h : H.Fits V t.concl) (c : H.ctx = false) :
    t.width ≤ H.explicit.length := by
  have sub : (candidates t).filter (fun z => t.concl z ≠ none) ⊆
      (H.explicit.map fun e => e.1.at V).toFinset := by
    intro z m
    obtain ⟨e, me, rfl⟩ := h.2 c z (Finset.mem_filter.mp m).2
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, me, rfl⟩)
  exact (Finset.card_le_card sub).trans ((List.toFinset_card_le _).trans (by simp))

/-- A bounded sound raw schema as a raw scheme. -/
def Schema.toRaw (S : Schema) (n : ℕ) (b : S.Bounded n) (r : S.Raw) (snd : S.RawSound) :
    RawScheme where
  Param := {V : Val // ∀ c ∈ S.conds, c.Holds V}
  size := n
  lhs V := S.lhs.toOT V.1
  rhs V := S.rhs.toOT V.1
  ctxVar _ i := (S.holes i).ctx = true
  explicit _ i := (S.holes i).explicit.length
  Fills V θ := S.Fits V.1 θ
  lhs_inPlace V := by
    refine ⟨by rw [toOT_idx]; exact r.nodup, fun h m => ?_⟩
    obtain ⟨l, a, e⟩ := toOT_holes V.1 _ h m
    rw [e, ite_eq_left (r.place _ a)]
  lhs_rules V := (toOT_rules _ _).trans b.1
  rhs_rules V := (toOT_rules _ _).trans b.2.1
  explicit_le _ i := b.2.2 i
  rhs_idx V := by rw [toOT_idx, toOT_idx]; exact r.uses
  linear V := by rw [toOT_idx, toOT_idx]; exact r.keep
  width_fill V θ f i m k := by
    rw [toOT_idx] at m
    exact fits_width (f i m).2 (by simpa using k)
  raw_map V θ _ i f m := by
    obtain ⟨l, a, e⟩ := toOT_holes V.1 _ _ m
    by_cases k : l = []
    · rw [ite_eq_left k] at e; cases e
    · rw [ite_eq_right k] at e
      obtain rfl := Option.some.inj e
      exact (r.injective V.1 V.2 _ a).injOn
  sound V θ C _ f g g' c := by
    have ga := Context.good g
    have gb := Context.good g'
    have cc := plug_concl_cancel C g.1 g'.1 c
    exact (snd V.1 θ V.2 f ga gb cc).context C cc g g'

/-! ## The family -/

/-- The exchange of the address variables 1 and 2. The conditions place them above the
live conjuncts of the two copies. -/
def r_exchT : Schema :=
  ⟨.un .ctr (v 0) (.and (c 2 0) (.wk ⟨[0, 2], 0⟩ (.var 0) (.hole 0 []))
      (.and (c 3 0) (.wk ⟨[0, 3], 0⟩ (.var 0) (.hole 1 [])) (.hole 2 []))),
    .un .ctr (v 0) (.and (c 2 0) (.wk ⟨[0, 2], 0⟩ (.var 0) (.hole 0 []))
      (.and (c 3 0) (.wk ⟨[0, 3], 0⟩ (.var 0) (.hole 1 []))
        (.hole 2 [.point (v 1) (v 2), .point (v 2) (v 1)]))),
    [.above ⟨[1, 2], 0⟩ (v 1), .above ⟨[1, 3], 0⟩ (v 2)],
    withOcc 2 ⟨[1, 2], 0⟩⟩
def r_exchF : Schema :=
  ⟨.un .ctr (v 0) (.and (c 2 0) (.and (c 3 0) (.hole 2 [])
      (.wk ⟨[1, 3], 0⟩ (.var 0) (.hole 1 []))) (.wk ⟨[1, 2], 0⟩ (.var 0) (.hole 0 []))),
    .un .ctr (v 0) (.and (c 2 0) (.and (c 3 0)
      (.hole 2 [.point (v 1) (v 2), .point (v 2) (v 1)])
      (.wk ⟨[1, 3], 0⟩ (.var 0) (.hole 1 []))) (.wk ⟨[1, 2], 0⟩ (.var 0) (.hole 0 []))),
    [.above ⟨[0, 2], 0⟩ (v 1), .above ⟨[0, 3], 0⟩ (v 2)],
    withOcc 2 ⟨[0, 2], 0⟩⟩
/-- The deletion of a dead conjunct whose only other occurrence is a literal. -/
def r_delT (β : Bool) : Schema :=
  ⟨.and (v 0) (.wk (c 0 0) (.var 0) .star) (.hole 0 []),
    .wk (v 0) (.conj (.var 0) (.var 1)) (.wk (v 1) (.lit 0 β) .star), [],
    fun _ => ⟨[(c 1 0, .var 1), (v 1, .lit 0 β)], false⟩⟩
def r_delF (β : Bool) : Schema :=
  ⟨.and (v 0) (.hole 0 []) (.wk (c 1 0) (.var 0) .star),
    .wk (v 0) (.conj (.var 1) (.var 0)) (.wk (v 1) (.lit 0 β) .star), [],
    fun _ => ⟨[(c 0 0, .var 1), (v 1, .lit 0 β)], false⟩⟩
def r_unitL : Schema := ⟨.mix .star (.hole 0 []), .hole 0 [], [], free⟩
def r_unitR : Schema := ⟨.mix (.hole 0 []) .star, .hole 0 [], [], free⟩

def rawSchemas : List Schema :=
  [r_exchT, r_exchF, r_delT true, r_delT false, r_delF true, r_delF false, r_unitL, r_unitR]

lemma subst_swap (V : Val) : subst V [.point (v 1) (v 2), .point (v 2) (v 1)] =
    Raw.swap (V.addr 1) (V.addr 2) := rfl

theorem rawSchemas_raw : ∀ S ∈ rawSchemas, S.Raw := by
  have inj : ∀ (V : Val), Function.Injective (subst V []) := fun _ _ _ e => e
  have injS : ∀ (V : Val),
      Function.Injective (subst V [.point (v 1) (v 2), .point (v 2) (v 1)]) := fun V => by
    rw [subst_swap]; exact Raw.swap_injective _ _
  simp only [rawSchemas, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ k => nomatch k⟩ <;>
    (refine ⟨by decide, by decide, by decide, ?_, ?_, ?_⟩
     · intro i m k
       first
         | exact m
         | exact absurd k (by simp [r_delT, r_delF])
         | (simp [r_exchT, r_exchF, Frame.uses, Frame.holes] at m ⊢; omega)
     · simp [r_exchT, r_exchF, r_delT, r_delF, r_unitL, r_unitR, Frame.MarkFree]
     · intro V _ h m
       simp only [r_exchT, r_exchF, r_delT, r_delF, r_unitL, r_unitR, Frame.holes,
         List.append_assoc, List.cons_append, List.nil_append, List.mem_cons,
         List.not_mem_nil, or_false] at m
       try (rcases m with rfl | rfl | rfl)
       all_goals first | exact inj V | exact injS V)

theorem rawSchemas_bounded : ∀ S ∈ rawSchemas, S.Bounded 5 := by
  simp only [rawSchemas, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ k => nomatch k⟩ <;>
    (refine ⟨by decide, by decide, fun i => ?_⟩
     simp only [r_exchT, r_exchF, r_delT, r_delF, r_unitL, r_unitR]
     first | exact Nat.zero_le _ | (split <;> simp) | simp)

/-- Every legal application is one of the four sound patterns. -/
theorem rawSchemas_root : ∀ S ∈ rawSchemas, ∀ V θ, (∀ c ∈ S.conds, c.Holds V) → S.Fits V θ →
    Raw.RawRoot ((S.lhs.toOT V).rawFill θ) ((S.rhs.toOT V).rawFill θ) ∧
      ((S.lhs.toOT V).rawFill θ).MarkFree ∧ ((S.rhs.toOT V).rawFill θ).MarkFree := by
  have two {V : Val} {θ : ℕ → FPT} {β : Bool} {a : ATm}
      (f : (⟨[(a, .var 1), (v 1, .lit 0 β)], false⟩ : HoleSeq).Fits V (θ 0).concl) :
      (∀ w, (θ 0).concl w ≠ none → w = a.at V ∨ w = V.addr 1) ∧
        (θ 0).concl (V.addr 1) = some (.lit (V.name 0) β) ∧
        (θ 0).concl (a.at V) = some (V.form 1) := by
    refine ⟨fun w k => ?_, f.1 _ (.tail _ (.head _)), f.1 _ (.head _)⟩
    obtain ⟨e, m, rfl⟩ := f.2 rfl w k
    rcases List.mem_cons.mp m with rfl | m
    · exact .inl rfl
    · obtain rfl := List.mem_singleton.mp m; exact .inr rfl
  simp only [rawSchemas, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ k => nomatch k⟩ <;> intro V θ hc f
  · have m0 := (f 0 (by decide)).1
    have m1 := (f 1 (by decide)).1
    have m2 := f 2 (by decide)
    refine ⟨Raw.RawRoot.exch (s := true) ?_ (hc _ (.head _)) (hc _ (.tail _ (.head _))),
      ⟨m0, m1, m2.1⟩, m0, m1, (markFree_readdress _ _).mpr m2.1⟩
    exact fun k => nomatch k.symm.trans (m2.2.1 _ (.head _))
  · have m0 := (f 0 (by decide)).1
    have m1 := (f 1 (by decide)).1
    have m2 := f 2 (by decide)
    refine ⟨Raw.RawRoot.exch (s := false) ?_ (hc _ (.head _)) (hc _ (.tail _ (.head _))),
      ⟨⟨m2.1, m1⟩, m0⟩, ⟨(markFree_readdress _ _).mpr m2.1, m1⟩, m0⟩
    exact fun k => nomatch k.symm.trans (m2.2.1 _ (.head _))
  · obtain ⟨m, g⟩ := f 0 (by decide)
    obtain ⟨h₁, h₂, h₃⟩ := two g
    exact ⟨Raw.RawRoot.excise (s := true) h₁ h₂ h₃, ⟨trivial, m⟩, trivial⟩
  · obtain ⟨m, g⟩ := f 0 (by decide)
    obtain ⟨h₁, h₂, h₃⟩ := two g
    exact ⟨Raw.RawRoot.excise (s := true) h₁ h₂ h₃, ⟨trivial, m⟩, trivial⟩
  · obtain ⟨m, g⟩ := f 0 (by decide)
    obtain ⟨h₁, h₂, h₃⟩ := two g
    exact ⟨Raw.RawRoot.excise (s := false) h₁ h₂ h₃, ⟨m, trivial⟩, trivial⟩
  · obtain ⟨m, g⟩ := f 0 (by decide)
    obtain ⟨h₁, h₂, h₃⟩ := two g
    exact ⟨Raw.RawRoot.excise (s := false) h₁ h₂ h₃, ⟨m, trivial⟩, trivial⟩
  · exact ⟨.m5L, ⟨trivial, (f 0 (by decide)).1⟩, (f 0 (by decide)).1⟩
  · exact ⟨.m5R, ⟨(f 0 (by decide)).1, trivial⟩, (f 0 (by decide)).1⟩

theorem rawSchemas_sound : ∀ S ∈ rawSchemas, S.RawSound := by
  intro S k V θ hc f g g' c
  obtain ⟨m, a, b⟩ := rawSchemas_root S k V θ hc f
  exact m.sound g g' a b c

/-- **The raw family**, as raw schemes of size five. -/
def rawFamily : List RawScheme :=
  rawSchemas.attach.map fun S => S.1.toRaw 5 (rawSchemas_bounded _ S.2) (rawSchemas_raw _ S.2)
    (rawSchemas_sound _ S.2)

lemma mem_rawFamily {S : Schema} (m : S ∈ rawSchemas) :
    S.toRaw 5 (rawSchemas_bounded _ m) (rawSchemas_raw _ m) (rawSchemas_sound _ m) ∈ rawFamily :=
  List.mem_map.mpr ⟨⟨S, m⟩, List.mem_attach _ _, rfl⟩

theorem rawFamily_size : ∀ S ∈ rawFamily, S.size ≤ 5 := by
  intro S m
  obtain ⟨_, -, rfl⟩ := List.mem_map.mp m
  exact le_rfl

/-- Every raw move is an application of the family. -/
theorem raw_application {p q : FPT} (m : Raw.RawMove p q) (gp : FGood p) :
    RawSchemeMove rawFamily p q := by
  have go {S : Schema} (k : S ∈ rawSchemas) (V : Val) (θ : ℕ → FPT)
      (hc : ∀ c ∈ S.conds, c.Holds V) (f : S.Fits V θ) {C : Context} {p q : FPT}
      (hp : p = (S.lhs.toOT V).rawFill θ) (hq : q = (S.rhs.toOT V).rawFill θ)
      (g : FGood p) (g' : FGood q) (c : p.concl = q.concl) (gc : FGood (C.plug p)) :
      RawSchemeMove rawFamily (C.plug p) (C.plug q) := by
    subst hp hq
    exact .inl ⟨_, mem_rawFamily k, ⟨V, hc⟩, θ, C, f, rfl, rfl, gc,
      (plug_good C c (iff_of_true g.1 g'.1)).mp gc, plug_concl C c⟩
  have two {V : Val} {h : FPT} {β : Bool} {a : ATm}
      (h₁ : ∀ w, h.concl w ≠ none → w = a.at V ∨ w = V.addr 1)
      (h₂ : h.concl (V.addr 1) = some (.lit (V.name 0) β))
      (h₃ : h.concl (a.at V) = some (V.form 1)) :
      (⟨[(a, .var 1), (v 1, .lit 0 β)], false⟩ : HoleSeq).Fits V h.concl := by
    refine ⟨fun e m => ?_, fun _ z k => ?_⟩
    · rcases List.mem_cons.mp m with rfl | m
      · exact h₃
      · obtain rfl := List.mem_singleton.mp m; exact h₂
    · rcases h₁ z k with rfl | rfl
      · exact ⟨_, .head _, rfl⟩
      · exact ⟨_, .tail _ (.head _), rfl⟩
  cases m with
  | gen m => exact .inr m
  | root C m kC kp kq g g' c =>
    cases m with
    | @exch s x a b A ρ ρ' h l ha hb =>
      obtain ⟨B, hB⟩ := Option.ne_none_iff_exists'.mp l
      have conds {l₁ l₂ : ATm} (e₁ : l₁.at (mk [x, a, b] [A, B, B] []) = Raw.live s :: 2 :: x)
          (e₂ : l₂.at (mk [x, a, b] [A, B, B] []) = Raw.live s :: 3 :: x) :
          ∀ c ∈ [Cond.above l₁ (v 1), Cond.above l₂ (v 2)],
            c.Holds (mk [x, a, b] [A, B, B] []) := by
        intro c m
        rcases List.mem_cons.mp m with rfl | m
        · change l₁.at _ <:+ a; rw [e₁]; exact ha
        · obtain rfl := List.mem_singleton.mp m
          change l₂.at _ <:+ b; rw [e₂]; exact hb
      have fits {l₁ : ATm} (e₁ : l₁.at (mk [x, a, b] [A, B, B] []) = Raw.live s :: 2 :: x)
          (k₀ : ρ.MarkFree) (k₁ : ρ'.MarkFree) (k₂ : h.MarkFree) (i : ℕ) (m : i < 3) :
          ([ρ, ρ', h].getD i .star).MarkFree ∧
            (withOcc 2 l₁ i).Fits (mk [x, a, b] [A, B, B] []) ([ρ, ρ', h].getD i .star).concl := by
        refine ⟨?_, fits_occ fun e => ?_⟩
        · rcases i with _ | _ | _ | i
          · exact k₀
          · exact k₁
          · exact k₂
          · omega
        · subst e; rw [e₁]; exact hB
      cases s
      · exact go (S := r_exchF) (by simp [rawSchemas]) (mk [x, a, b] [A, B, B] [])
          (fun i => [ρ, ρ', h].getD i .star) (conds rfl rfl)
          (fun i m => fits rfl kp.2 kp.1.2 kp.1.1 i (by
            simp [r_exchF, Frame.uses, Frame.holes] at m; omega)) rfl rfl g g' c gp
      · exact go (S := r_exchT) (by simp [rawSchemas]) (mk [x, a, b] [A, B, B] [])
          (fun i => [ρ, ρ', h].getD i .star) (conds rfl rfl)
          (fun i m => fits rfl kp.1 kp.2.1 kp.2.2 i (by
            simp [r_exchT, Frame.uses, Frame.holes] at m; omega)) rfl rfl g g' c gp
    | @excise s y z A B n β h h₁ h₂ h₃ =>
      cases s
      · exact go (S := r_delF β) (by cases β <;> simp [rawSchemas]) (mk [y, z] [A, B] [n])
          (fun _ => h) (fun _ k => nomatch k) (fun i _ => ⟨kp.1, two h₁ h₂ h₃⟩) rfl rfl g g' c gp
      · exact go (S := r_delT β) (by cases β <;> simp [rawSchemas]) (mk [y, z] [A, B] [n])
          (fun _ => h) (fun _ k => nomatch k) (fun i _ => ⟨kp.2, two h₁ h₂ h₃⟩) rfl rfl g g' c gp
    | m5L =>
      exact go (S := r_unitL) (by simp [rawSchemas]) (mk [] [] []) (fun _ => _)
        (fun _ k => nomatch k) (fun _ _ => ⟨kp.2, fits_free⟩) rfl rfl g g' c gp
    | m5R =>
      exact go (S := r_unitR) (by simp [rawSchemas]) (mk [] [] []) (fun _ => _)
        (fun _ k => nomatch k) (fun _ _ => ⟨kp.1, fits_free⟩) rfl rfl g g' c gp

/-- Change the edges of a path. An edge may be read in the other direction. -/
lemma path_mono {α : Type} {ok : α → Prop} {e e' : α → α → Prop} {p q : α}
    (f : ∀ a b, ok a → ok b → e a b → e' a b ∨ e' b a) (k : MixFree.PathIn ok e p q) :
    MixFree.PathIn ok e' p q := by
  obtain ⟨ha, hb, k⟩ := k
  refine ⟨ha, hb, ?_⟩
  suffices ∀ x y : Subtype ok, Relation.EqvGen (fun a b : Subtype ok => e a.val b.val) x y →
      Relation.EqvGen (fun a b : Subtype ok => e' a.val b.val) x y from this _ _ k
  intro x y k
  induction k with
  | rel a b m =>
    exact (f _ _ a.2 b.2 m).elim (fun h => .rel _ _ h) fun h => .symm _ _ (.rel _ _ h)
  | refl => exact .refl _
  | symm _ _ _ i => exact .symm _ _ i
  | trans _ _ _ _ _ i j => exact .trans _ _ _ i j

/-- Moves of any raw family are sound on paths through mark-free proofs. -/
theorem raw_path_iso {𝓜 : List RawScheme} {Γ : ASeq} {p q : FPT}
    (e : MixFree.PathIn (Raw.RawVertex Γ) (RawSchemeMove 𝓜) p q) : Weak.Full.Iso p q := by
  obtain ⟨ha, hb, k⟩ := e
  suffices ∀ x y : Subtype (Raw.RawVertex Γ), Relation.EqvGen
      (fun a b : Subtype (Raw.RawVertex Γ) => RawSchemeMove 𝓜 a.val b.val) x y →
      Weak.Full.Iso x.val y.val from this _ _ k
  intro x y k
  induction k with
  | rel a b m =>
    rcases m with ⟨S, -, m⟩ | m
    · exact m.iso a.2.2
    · exact Raw.GenMove.iso m a.2.1.good b.2.1.good
  | refl => exact Weak.Full.Iso.refl _
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j

/-- **G9c has a positive answer.** Eight raw schemes of size at most five, with the
generators of Theorem N_DE, present equality of combinatorial proofs on the ordinary full
proofs of every sequent. The paths have no marks. -/
theorem raw_presentation :
    (∀ S ∈ rawFamily, S.size ≤ 5) ∧
      ∀ (Γ : ASeq) (p q : FPT), FProves p Γ → FProves q Γ → p.Ordinary → q.Ordinary →
        (HubIso p q ↔
          MixFree.PathIn (fun t => FProves t Γ ∧ t.MarkFree) (RawSchemeMove rawFamily) p q) := by
  refine ⟨rawFamily_size, fun Γ p q hp hq op oq => ⟨fun h => ?_, fun e => ?_⟩⟩
  · exact path_mono (fun a b g _ m => .inl (raw_application m g.1.good))
      ((Raw.raw_complete hp hq op oq).mp h)
  · exact (hubIso_iff_iso hp hq op oq).mpr (raw_path_iso e)

/-- **The separation of `theoremNDE_finite` fails for raw schemes.** One finite family
joins `piY s` to its collected proof for every `s`. -/
theorem theoremNDE_raw_false :
    ∃ 𝓜 : List RawScheme, (∀ S ∈ 𝓜, S.size ≤ 5) ∧ ∀ s,
      MixFree.PathIn (fun σ => FProves σ (SigmaY s) ∧ σ.MarkFree) (RawSchemeMove 𝓜)
        (piY s) (gc (piY s)) :=
  ⟨rawFamily, rawFamily_size, fun s => (raw_presentation.2 _ _ _ (piY_proves s)
    (gc_piY_proves s) (piY_ordinary s) (gc_piY_ordinary s)).mp (piY_hubIso s)⟩

/-- So no family of transport schemes has the applications of `rawFamily`. -/
theorem rawFamily_not_transport (𝓜 : List Scheme) :
    ∃ p q, RawSchemeMove rawFamily p q ∧ p.MarkFree ∧ q.MarkFree ∧
      ¬ (SchemeMove 𝓜 p q ∨ SchemeMove 𝓜 q p) := by
  by_contra H
  push Not at H
  let s := schemeBound 𝓜
  refine (theoremNDE_finite (s := s) 𝓜 (four_le_schemeBound 𝓜)
    fun _ h => size_le_schemeBound h).2 ?_
  exact path_mono (fun a b g g' m => H a b m g.2 g'.2) ((raw_presentation.2 _ _ _ (piY_proves s)
    (gc_piY_proves s) (piY_ordinary s) (gc_piY_ordinary s)).mp (piY_hubIso s))

end PWS.LKStar.Syn
