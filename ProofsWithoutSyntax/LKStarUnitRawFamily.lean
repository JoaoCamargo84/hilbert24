import ProofsWithoutSyntax.LKStarUnitRawCanon
import ProofsWithoutSyntax.LKStarUnitSchema

/-! # A finite family of raw schemes with units

`RawScheme` of `LKStarG9RawSchemes` for the full calculus with ⊤ and ⊥. `rawFamily` has twelve
schemes with at most five rules on each side: the eight of the unit-free family, two that delete a
dead conjunct with no other occurrence, and two that remove a conjunction with one dead and one
weakened premise.

* `raw_presentation`: the family presents equality of combinatorial proofs on the ordinary full
  proofs of every sequent.
* `raw_mixfree_presentation`: the same for Mix-free proofs, with Mix-free paths.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Weak.Full

open PWS.LKStar.Units PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm

variable {p q t u : FPT} {x y z a b : Addr} {A B : Formula} {Γ : ASeq}

/-- On ordinary proofs, isomorphism of the marked semantics gives isomorphism of the hubs. -/
theorem hubIso_of_full (hp : FProves p Γ) (hq : FProves q Γ) (op : p.Ordinary) (oq : q.Ordinary)
    (a : Iso p q) : HubIso p q := by
  obtain ⟨wp, np, -, lp, ep⟩ := normalize hp op
  obtain ⟨wq, nq, -, lq, eq⟩ := normalize hq oq
  have Ep := (normPath_markedEq ep).sound hp.good
  have Eq := (normPath_markedEq eq).sound hq.good
  exact hubIso_of_iso hp hq np nq lp lq (Ep.symm.trans (a.trans Eq))

/-- Fill the holes, replacing every address stored in a moved copy. -/
def OT.rawFill (θ : ℕ → FPT) : OT → FPT
  | .hole i none => θ i
  | .hole i (some f) => (θ i).readdress f
  | .one p => .one p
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

/-- Applications of the schemes of `𝓜` and the generators without O5. -/
def RawSchemeMove (𝓜 : List RawScheme) (σ σ' : FPT) : Prop :=
  (∃ S ∈ 𝓜, S.Step σ σ') ∨ LocalMove σ σ'

theorem RawScheme.Step.iso {S : RawScheme} {σ σ' : FPT} (m : S.Step σ σ') (k : σ.MarkFree) :
    Iso σ σ' := by
  obtain ⟨π, θ, C, f, rfl, rfl, g, g', c⟩ := m
  exact S.sound π θ C (markFree_plug.mp k).1 f g g' c

end PWS.LKStar.Units.Structural.Weak.Full

/-! ## Raw schemes from syntax -/

namespace PWS.LKStar.Units.Structural.Syn

open PWS.LKStar.Units PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm
open PWS.LKStar.Units.Structural.Weak.Full

/-- The value of a mark-free frame as an open full derivation. -/
def Frame.toOT (V : Val) : Frame → OT
  | .hole i [] => .hole i none
  | .hole i (c :: l) => .hole i (some (subst V (c :: l)))
  | .one a => .one (a.at V)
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
  | one | ax | star => rfl
  | un _ _ _ ih | wk _ _ _ ih | mark _ _ ih => exact ih
  | and _ _ _ i j | mix _ _ i j =>
    simp only [OT.idx, Frame.uses, Frame.toOT, OT.holes, Frame.holes, List.map_append] at *
    rw [i, j]

lemma toOT_rules (V : Val) (t : Frame) : (t.toOT V).rules ≤ t.size := by
  induction t with
  | hole i l => cases l <;> exact le_rfl
  | one | ax | star => exact le_rfl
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
  | one | ax | star => intro _ m; cases m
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

abbrev v (i : ℕ) : ATm := ⟨[], i⟩
/-- The input `d` of the address variable `i`. -/
abbrev c (d i : ℕ) : ATm := ⟨[d], i⟩

/-- Holes with a context variable and no explicit occurrence that matters. Occurrences
used by a rule of the frame are present because the instance is well formed. -/
abbrev free : ℕ → HoleSeq := fun _ => ⟨[], true⟩
/-- Hole `i` has the explicit occurrence `a : B` with `B` the variable 2. -/
abbrev withOcc (i : ℕ) (a : ATm) : ℕ → HoleSeq := fun j => ⟨if j = i then [(a, .var 2)] else [], true⟩

def mk (xs : List Addr) (As : List Formula) (ns : List ℕ) : Val :=
  ⟨fun i => xs.getD i [], fun i => As.getD i (.lit 0 false), fun i => ns.getD i 0⟩

lemma fits_free {V : Val} {Γ : ASeq} : HoleSeq.Fits V ⟨[], true⟩ Γ :=
  ⟨fun _ m => (nomatch m), fun k => nomatch k⟩

lemma fits_occ {V : Val} {i j : ℕ} {a : ATm} {Γ : ASeq} (h : j = i → Γ (a.at V) = some (V.form 2)) :
    (withOcc i a j).Fits V Γ := by
  refine ⟨fun e m => ?_, fun k => nomatch k⟩
  simp only [withOcc] at m
  split_ifs at m with q
  · obtain rfl := List.mem_singleton.mp m; exact h q
  · cases m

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

/-- The deletion of a dead conjunct with no other occurrence. -/
def r_oneT : Schema :=
  ⟨.and (v 0) (.wk (c 0 0) (.var 0) .star) (.hole 0 []),
    .wk (v 0) (.conj (.var 0) (.var 1)) .star, [], fun _ => ⟨[(c 1 0, .var 1)], false⟩⟩
def r_oneF : Schema :=
  ⟨.and (v 0) (.hole 0 []) (.wk (c 1 0) (.var 0) .star),
    .wk (v 0) (.conj (.var 1) (.var 0)) .star, [], fun _ => ⟨[(c 0 0, .var 1)], false⟩⟩
/-- A conjunction with one dead and one weakened premise is a weakening. -/
def r_wipeT : Schema :=
  ⟨.and (v 0) (.wk (c 0 0) (.var 0) .star) (.wk (c 1 0) (.var 1) (.hole 0 [])),
    .wk (v 0) (.conj (.var 0) (.var 1)) (.hole 0 []), [], free⟩
def r_wipeF : Schema :=
  ⟨.and (v 0) (.wk (c 0 0) (.var 1) (.hole 0 [])) (.wk (c 1 0) (.var 0) .star),
    .wk (v 0) (.conj (.var 1) (.var 0)) (.hole 0 []), [], free⟩

def rawSchemas : List Schema :=
  [r_exchT, r_exchF, r_delT true, r_delT false, r_delF true, r_delF false, r_unitL, r_unitR,
    r_oneT, r_oneF, r_wipeT, r_wipeF]

lemma subst_swap (V : Val) : subst V [.point (v 1) (v 2), .point (v 2) (v 1)] =
    Raw.swap (V.addr 1) (V.addr 2) := rfl

theorem rawSchemas_raw : ∀ S ∈ rawSchemas, S.Raw := by
  have inj : ∀ (V : Val), Function.Injective (subst V []) := fun _ _ _ e => e
  have injS : ∀ (V : Val),
      Function.Injective (subst V [.point (v 1) (v 2), .point (v 2) (v 1)]) := fun V => by
    rw [subst_swap]; exact Raw.swap_injective _ _
  simp only [rawSchemas, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ k => nomatch k⟩ <;>
    (refine ⟨by decide, by decide, by decide, ?_, ?_, ?_⟩
     · intro i m k
       first
         | exact m
         | exact absurd k (by simp [r_delT, r_delF, r_oneT, r_oneF])
         | (simp [r_exchT, r_exchF, Frame.uses, Frame.holes] at m ⊢; omega)
     · simp [r_exchT, r_exchF, r_delT, r_delF, r_unitL, r_unitR, r_oneT, r_oneF, r_wipeT,
         r_wipeF, Frame.MarkFree]
     · intro V _ h m
       simp only [r_exchT, r_exchF, r_delT, r_delF, r_unitL, r_unitR, r_oneT, r_oneF, r_wipeT, r_wipeF, Frame.holes,
         List.append_assoc, List.cons_append, List.nil_append, List.mem_cons,
         List.not_mem_nil, or_false] at m
       try (rcases m with rfl | rfl | rfl)
       all_goals first | exact inj V | exact injS V)

theorem rawSchemas_bounded : ∀ S ∈ rawSchemas, S.Bounded 5 := by
  simp only [rawSchemas, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ k => nomatch k⟩ <;>
    (refine ⟨by decide, by decide, fun i => ?_⟩
     simp only [r_exchT, r_exchF, r_delT, r_delF, r_unitL, r_unitR, r_oneT, r_oneF, r_wipeT,
       r_wipeF]
     first | exact Nat.zero_le _ | (split <;> simp) | simp)

/-- Every legal application is one of the sound patterns. -/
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
  have alone {V : Val} {θ : ℕ → FPT} {a : ATm}
      (f : (⟨[(a, .var 1)], false⟩ : HoleSeq).Fits V (θ 0).concl) :
      (∀ w, (θ 0).concl w ≠ none → w = a.at V) ∧ (θ 0).concl (a.at V) = some (V.form 1) := by
    refine ⟨fun w k => ?_, f.1 _ (.head _)⟩
    obtain ⟨e, m, rfl⟩ := f.2 rfl w k
    obtain rfl := List.mem_singleton.mp m; rfl
  simp only [rawSchemas, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ k => nomatch k⟩ <;> intro V θ hc f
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
  · obtain ⟨m, g⟩ := f 0 (by decide)
    obtain ⟨h₁, h₂⟩ := alone g
    exact ⟨Raw.RawRoot.single (s := true) h₁ h₂, ⟨trivial, m⟩, trivial⟩
  · obtain ⟨m, g⟩ := f 0 (by decide)
    obtain ⟨h₁, h₂⟩ := alone g
    exact ⟨Raw.RawRoot.single (s := false) h₁ h₂, ⟨m, trivial⟩, trivial⟩
  · exact ⟨Raw.RawRoot.wipe (s := true), ⟨trivial, (f 0 (by decide)).1⟩, (f 0 (by decide)).1⟩
  · exact ⟨Raw.RawRoot.wipe (s := false), ⟨(f 0 (by decide)).1, trivial⟩, (f 0 (by decide)).1⟩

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
    | @single s y A B h h₁ h₂ =>
      have alone {V : Val} {a : ATm} (h₁ : ∀ w, h.concl w ≠ none → w = a.at V)
          (h₂ : h.concl (a.at V) = some (V.form 1)) :
          (⟨[(a, .var 1)], false⟩ : HoleSeq).Fits V h.concl := by
        refine ⟨fun e m => ?_, fun _ z k => ⟨_, .head _, h₁ z k⟩⟩
        obtain rfl := List.mem_singleton.mp m; exact h₂
      cases s
      · exact go (S := r_oneF) (by simp [rawSchemas]) (mk [y] [A, B] []) (fun _ => h)
          (fun _ k => nomatch k) (fun i _ => ⟨kp.1, alone h₁ h₂⟩) rfl rfl g g' c gp
      · exact go (S := r_oneT) (by simp [rawSchemas]) (mk [y] [A, B] []) (fun _ => h)
          (fun _ k => nomatch k) (fun i _ => ⟨kp.2, alone h₁ h₂⟩) rfl rfl g g' c gp
    | @wipe s x A B t =>
      cases s
      · exact go (S := r_wipeF) (by simp [rawSchemas]) (mk [x] [A, B] []) (fun _ => t)
          (fun _ k => nomatch k) (fun _ _ => ⟨kq, fits_free⟩) rfl rfl g g' c gp
      · exact go (S := r_wipeT) (by simp [rawSchemas]) (mk [x] [A, B] []) (fun _ => t)
          (fun _ k => nomatch k) (fun _ _ => ⟨kq, fits_free⟩) rfl rfl g g' c gp
    | m5L =>
      exact go (S := r_unitL) (by simp [rawSchemas]) (mk [] [] []) (fun _ => _)
        (fun _ k => nomatch k) (fun _ _ => ⟨kp.2, fits_free⟩) rfl rfl g g' c gp
    | m5R =>
      exact go (S := r_unitR) (by simp [rawSchemas]) (mk [] [] []) (fun _ => _)
        (fun _ k => nomatch k) (fun _ _ => ⟨kp.1, fits_free⟩) rfl rfl g g' c gp

/-- Change the edges of a path. An edge may be read in the other direction. -/
lemma path_mono {α : Type} {ok : α → Prop} {e e' : α → α → Prop} {p q : α}
    (f : ∀ a b, ok a → ok b → e a b → e' a b ∨ e' b a) (k : PWS.LKStar.MixFree.PathIn ok e p q) :
    PWS.LKStar.MixFree.PathIn ok e' p q := by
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
theorem raw_path_iso {b : Bool} {𝓜 : List RawScheme} {Γ : ASeq} {p q : FPT}
    (e : PWS.LKStar.MixFree.PathIn (Raw.Vertex b Γ) (RawSchemeMove 𝓜) p q) : Weak.Full.Iso p q := by
  obtain ⟨ha, hb, k⟩ := e
  suffices ∀ x y : Subtype (Raw.Vertex b Γ), Relation.EqvGen
      (fun a c : Subtype (Raw.Vertex b Γ) => RawSchemeMove 𝓜 a.val c.val) x y →
      Weak.Full.Iso x.val y.val from this _ _ k
  intro x y k
  induction k with
  | rel a c m =>
    rcases m with ⟨S, -, m⟩ | m
    · exact m.iso a.2.2.1
    · exact m.iso a.2.1.good c.2.1.good
  | refl => exact Weak.Full.Iso.refl _
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j

/-- **Raw address exchange with units.** Twelve raw schemes of size at most five, with the
permutations, the expansions of identities, binary distribution and O1–O4, present equality of
combinatorial proofs on the ordinary full proofs of every sequent. -/
theorem raw_presentation :
    (∀ S ∈ rawFamily, S.size ≤ 5) ∧
      ∀ (Γ : ASeq) (p q : FPT), FProves p Γ → FProves q Γ → p.Ordinary → q.Ordinary →
        (HubIso p q ↔ PWS.LKStar.MixFree.PathIn (fun t => FProves t Γ ∧ t.MarkFree)
          (RawSchemeMove rawFamily) p q) := by
  refine ⟨rawFamily_size, fun Γ p q hp hq op oq => ⟨fun h => ?_, fun e => ?_⟩⟩
  · exact path_mono (fun a b g _ m => .inl (raw_application m g.1.good))
      (PWS.LKStar.MixFree.PathIn.map (Raw.raw_complete false hp hq op oq (fun k => nomatch k)
        (fun k => nomatch k) h) id (fun _ h => ⟨h.1, h.2.1⟩) (fun m => m))
  · exact hubIso_of_full hp hq op oq (raw_path_iso (b := false)
      (PWS.LKStar.MixFree.PathIn.map e id (fun _ h => ⟨h.1, h.2, fun k => nomatch k⟩) (fun m => m)))

/-- **The same without Mix.** The paths between Mix-free proofs have neither marks nor Mix. -/
theorem raw_mixfree_presentation :
    (∀ S ∈ rawFamily, S.size ≤ 5) ∧
      ∀ (Γ : ASeq) (p q : FPT), FProves p Γ → FProves q Γ → p.Ordinary → q.Ordinary →
        fMixes p = 0 → fMixes q = 0 →
        (HubIso p q ↔ PWS.LKStar.MixFree.PathIn
          (fun t => FProves t Γ ∧ t.MarkFree ∧ fMixes t = 0) (RawSchemeMove rawFamily) p q) := by
  refine ⟨rawFamily_size, fun Γ p q hp hq op oq mp mq => ⟨fun h => ?_, fun e => ?_⟩⟩
  · exact path_mono (fun a b g _ m => .inl (raw_application m g.1.good))
      (PWS.LKStar.MixFree.PathIn.map (Raw.raw_complete true hp hq op oq (fun _ => mp)
        (fun _ => mq) h) id (fun _ h => ⟨h.1, h.2.1, h.2.2 rfl⟩) (fun m => m))
  · exact hubIso_of_full hp hq op oq (raw_path_iso (b := true)
      (PWS.LKStar.MixFree.PathIn.map e id (fun _ h => ⟨h.1, h.2.1, fun _ => h.2.2⟩) (fun m => m)))

theorem rawFamily_length : rawFamily.length = 12 := by simp [rawFamily, rawSchemas]

end PWS.LKStar.Units.Structural.Syn
