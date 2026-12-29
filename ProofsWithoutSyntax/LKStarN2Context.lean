import ProofsWithoutSyntax.LKStarN2Redex

/-! # G5n2, milestone 4: case C and Lemma N2

`G5_OBSTRUCTION.md` §4, case C, by induction on the context, as suggested in
`G5N2_GOAL.md`. The auxiliary statement `Trans a b Y` says that

* a witness of `Y` in `a` gives one in `b`, and
* a full clique over the whole formula of a root of `a`, for every positive conjunction
  of literals (`PosConj`, which includes every subformula of `Y` and every literal of it),
  gives one at the same root of `b`.

`Trans` passes through every rule (`trans_un`, `trans_wk`, `trans_mark`, `trans_andL`,
`trans_andR`, `trans_mixL`, `trans_mixR`):

* at a principal `∧`, the clique splits into full cliques on the two conjuncts, which are
  rebuilt by `FullClique.pair` (`idL_and_split`, `idL_and_root`);
* at a contraction, the clique lies in one copy (`hasClq_ctr_split`) and is included again;
* a rule of `∨` type writes a disjunction, which carries no such clique;
* unchanged side branches are carried along; witnesses that combine context and redex
  wires are handled by the second clause, at the level where they are formed.

At the hole, the first clause is cases H and R (`redex_fwd`, `redex_bwd`), the second is
fact (B), Lemma Λ and transfer on live wires (`rootClq_transfer`).

`lemmaN2_by` proves the lemma for any (S3) that yields `Iso` on mark-free trees. It
specializes to `lemmaN2` for `BRep` (stored `HubIso`) and `lemmaN2_iso` for `BRepIso`.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Full

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Graph

variable {ι : Type} {t P Q P' : FPT} {x z : Addr} {A B F F₀ F₁ Y : Formula} {r : URule}
  {c : Path} {s : ℕ}

/-- Conjunctions of positive literals, including single positive literals. -/
def PosConj (F : Formula) : Prop := F.Conjs ∧ F.Pos

lemma PosConj.left (h : PosConj (.conj F₀ F₁)) : PosConj F₀ :=
  ⟨h.1.1, h.2.sub (c := [false]) (Formula.sub_nil F₀)⟩

lemma PosConj.right (h : PosConj (.conj F₀ F₁)) : PosConj F₁ :=
  ⟨h.1.2, h.2.sub (c := [true]) (Formula.sub_nil F₁)⟩

lemma Yform_posConj (s : ℕ) : PosConj (Yform s) := ⟨YTower.Ychain_conjs _ _, Yform_pos s⟩

/-! ## Cliques with the identity labels through binary rules -/

lemma idL_andL (hw : (FPT.and x P Q).WF) (hz : P.concl z ≠ none) (h0 : z ≠ 0 :: x) :
    HasClq (.and x P Q) _root_.id z F c ↔ HasClq P _root_.id z F c :=
  (hasClq_andL_iff hw hz h0).trans (hasClq_iff (Function.injective_id.comp Sum.inl_injective))

lemma idL_andR (hw : (FPT.and x P Q).WF) (hz : Q.concl z ≠ none) (h1 : z ≠ 1 :: x) :
    HasClq (.and x P Q) _root_.id z F c ↔ HasClq Q _root_.id z F c :=
  (hasClq_andR_iff hw hz h1).trans (hasClq_iff (Function.injective_id.comp Sum.inr_injective))

lemma idL_mixL (hw : (FPT.mix P Q).WF) (hz : P.concl z ≠ none) :
    HasClq (.mix P Q) _root_.id z F c ↔ HasClq P _root_.id z F c :=
  (hasClq_mixL_iff hw hz).trans (hasClq_iff (Function.injective_id.comp Sum.inl_injective))

lemma idL_mixR (hw : (FPT.mix P Q).WF) (hz : Q.concl z ≠ none) :
    HasClq (.mix P Q) _root_.id z F c ↔ HasClq Q _root_.id z F c :=
  (hasClq_mixR_iff hw hz).trans (hasClq_iff (Function.injective_id.comp Sum.inr_injective))

lemma idL_and_split (h : FGood (.and x P Q)) (hc : HasClq (.and x P Q) _root_.id x (.conj F₀ F₁) []) :
    HasClq P _root_.id (0 :: x) F₀ [] ∧ HasClq Q _root_.id (1 :: x) F₁ [] := by
  obtain ⟨h₀, h₁⟩ := hasClq_and_split h Function.injective_id hc
  exact ⟨(hasClq_iff (Function.injective_id.comp Sum.inl_injective)).mp h₀,
    (hasClq_iff (Function.injective_id.comp Sum.inr_injective)).mp h₁⟩

lemma idL_and_root (h₀ : HasClq P _root_.id (0 :: x) F₀ []) (h₁ : HasClq Q _root_.id (1 :: x) F₁ []) :
    HasClq (.and x P Q) _root_.id x (.conj F₀ F₁) [] :=
  hasClq_and_root (f := _root_.id) (h₀.rename Sum.inl) (h₁.rename Sum.inr)

/-! ## The transfer statement and its passage through rules -/

/-- What crosses each layer of the context: witnesses of `Y`, and full cliques over the
whole formula of a root for every positive conjunction. -/
def Trans (a b : FPT) (Y : Formula) : Prop :=
  (CarriesClique a Y → CarriesClique b Y) ∧
    ∀ z F, PosConj F → RootClq a z F → RootClq b z F

lemma trans_un (hY : PosConj Y) (hP : FGood (.un r x P)) (hP' : FGood (.un r x P'))
    (e : P.concl = P'.concl) (T : Trans P P' Y) : Trans (.un r x P) (.un r x P') Y := by
  have ec : (FPT.un r x P).concl = (FPT.un r x P').concl := plug_concl (.un r x .hole) e
  have two : ∀ z F, PosConj F → RootClq (.un r x P) z F → RootClq (.un r x P') z F := by
    rintro z F hF ⟨hz, hc⟩
    refine ⟨by rw [← ec]; exact hz, ?_⟩
    by_cases zx : z = x
    · subst zx
      simp only [FPT.concl, unOp, ite_true] at hz
      cases r with
      | or₀ B =>
        obtain ⟨A, -, rfl⟩ := Option.map_eq_some_iff.mp hz
        exact hF.1.elim
      | or₁ A =>
        obtain ⟨B, -, rfl⟩ := Option.map_eq_some_iff.mp hz
        exact hF.1.elim
      | or₂ =>
        simp only [URule.fseq] at hz
        split at hz
        · cases hz; exact hF.1.elim
        · cases hz
      | ctr =>
        obtain ⟨A, a₂, a₃⟩ := fctr_seq_ne_none hP.1.2.1
        rw [fctr_seq_eq a₂ a₃] at hz
        cases hz
        rcases hasClq_ctr_split hP Function.injective_id hc with h | h
        · exact hasClq_ctrL hP'.1 (T.2 _ _ hF ⟨a₂, h⟩).2
        · exact hasClq_ctrR hP'.1 (T.2 _ _ hF ⟨a₃, h⟩).2
    by_cases i : z ∈ r.digits.map (· :: x)
    · exfalso
      simp [FPT.concl, unOp, zx, i] at hz
    · have hz' : P.concl z = some F := by
        simpa only [FPT.concl, unOp_of_ne _ _ zx i] using hz
      exact (hasClq_un_other zx i).mpr (T.2 z F hF ⟨hz', (hasClq_un_other zx i).mp hc⟩).2
  refine ⟨fun h => ?_, two⟩
  rcases cc_un h with ⟨z, hr⟩ | h
  · exact cc_of_full (two z Y hY hr)
  · exact cc_plug (.un r x .hole) (T.1 h)

lemma trans_wk (hY : PosConj Y) (hP : FGood (.wk x A P)) (hP' : FGood (.wk x A P'))
    (e : P.concl = P'.concl) (T : Trans P P' Y) : Trans (.wk x A P) (.wk x A P') Y := by
  have ec : (FPT.wk x A P).concl = (FPT.wk x A P').concl := plug_concl (.wk x A .hole) e
  have two : ∀ z F, PosConj F → RootClq (.wk x A P) z F → RootClq (.wk x A P') z F := by
    rintro z F hF ⟨hz, hc⟩
    refine ⟨by rw [← ec]; exact hz, ?_⟩
    by_cases zx : z = x
    · subst zx; exact absurd hc not_hasClq_wk
    have hz' : P.concl z = some F := by simpa [FPT.concl, addRoot, zx] using hz
    exact (hasClq_wk_iff zx).mpr (T.2 z F hF ⟨hz', (hasClq_wk_iff zx).mp hc⟩).2
  refine ⟨fun h => ?_, two⟩
  rcases cc_wk h with ⟨z, hr⟩ | h
  · exact cc_of_full (two z Y hY hr)
  · exact cc_plug (.wk x A .hole) (T.1 h)

lemma trans_mark (hY : PosConj Y) (T : Trans P P' Y) : Trans (.mark x P) (.mark x P') Y := by
  have two : ∀ z F, PosConj F → RootClq (.mark x P) z F → RootClq (.mark x P') z F :=
    fun z F hF h => T.2 z F hF h
  refine ⟨fun h => ?_, two⟩
  rcases cc_mark h with ⟨z, hr⟩ | h
  · exact cc_of_full (two z Y hY hr)
  · exact cc_plug (.mark x .hole) (T.1 h)

lemma trans_andL (hY : PosConj Y) (hP : FGood (.and x P Q)) (hP' : FGood (.and x P' Q))
    (e : P.concl = P'.concl) (T : Trans P P' Y) : Trans (.and x P Q) (.and x P' Q) Y := by
  have ec : (FPT.and x P Q).concl = (FPT.and x P' Q).concl := plug_concl (.andL x .hole Q) e
  have two : ∀ z F, PosConj F → RootClq (.and x P Q) z F → RootClq (.and x P' Q) z F := by
    rintro z F hF ⟨hz, hc⟩
    refine ⟨by rw [← ec]; exact hz, ?_⟩
    by_cases zx : z = x
    · subst zx
      obtain ⟨F₀, a₀⟩ := Option.ne_none_iff_exists'.mp hP.1.2.2.1
      obtain ⟨F₁, a₁⟩ := Option.ne_none_iff_exists'.mp hP.1.2.2.2.1
      have eF : F = .conj F₀ F₁ := by
        simp [FPT.concl, andSeq, andV, a₀, a₁] at hz; exact hz.symm
      subst eF
      obtain ⟨h₀, h₁⟩ := idL_and_split hP hc
      exact idL_and_root (T.2 _ _ hF.left ⟨a₀, h₀⟩).2 h₁
    by_cases e0 : z = 0 :: x
    · subst e0; simp [FPT.concl, andOp] at hz
    by_cases e1 : z = 1 :: x
    · subst e1; simp [FPT.concl, andOp] at hz
    by_cases pz : P.concl z = none
    · have qz : Q.concl z ≠ none := by
        intro n
        simp only [FPT.concl] at hz
        rw [andOp_of_ne _ _ _ zx e0 e1, pz, n] at hz
        cases hz
      exact (idL_andR hP'.1 qz e1).mpr ((idL_andR hP.1 qz e1).mp hc)
    · have hz' : P.concl z = some F := by rw [← concl_andL hP.1 pz e0]; exact hz
      have r' := T.2 z F hF ⟨hz', (idL_andL hP.1 pz e0).mp hc⟩
      have pz' : P'.concl z ≠ none := by rw [← e]; exact pz
      exact (idL_andL hP'.1 pz' e0).mpr r'.2
  refine ⟨fun h => ?_, two⟩
  rcases cc_and h with ⟨z, hr⟩ | h | h
  · exact cc_of_full (two z Y hY hr)
  · exact cc_plug (.andL x .hole Q) (T.1 h)
  · exact cc_plug (.andR x P' .hole) h

lemma trans_andR (hY : PosConj Y) (hP : FGood (.and x Q P)) (hP' : FGood (.and x Q P'))
    (e : P.concl = P'.concl) (T : Trans P P' Y) : Trans (.and x Q P) (.and x Q P') Y := by
  have ec : (FPT.and x Q P).concl = (FPT.and x Q P').concl := plug_concl (.andR x Q .hole) e
  have two : ∀ z F, PosConj F → RootClq (.and x Q P) z F → RootClq (.and x Q P') z F := by
    rintro z F hF ⟨hz, hc⟩
    refine ⟨by rw [← ec]; exact hz, ?_⟩
    by_cases zx : z = x
    · subst zx
      obtain ⟨F₀, a₀⟩ := Option.ne_none_iff_exists'.mp hP.1.2.2.1
      obtain ⟨F₁, a₁⟩ := Option.ne_none_iff_exists'.mp hP.1.2.2.2.1
      have eF : F = .conj F₀ F₁ := by
        simp [FPT.concl, andSeq, andV, a₀, a₁] at hz; exact hz.symm
      subst eF
      obtain ⟨h₀, h₁⟩ := idL_and_split hP hc
      exact idL_and_root h₀ (T.2 _ _ hF.right ⟨a₁, h₁⟩).2
    by_cases e0 : z = 0 :: x
    · subst e0; simp [FPT.concl, andOp] at hz
    by_cases e1 : z = 1 :: x
    · subst e1; simp [FPT.concl, andOp] at hz
    by_cases qz : Q.concl z = none
    · have pz : P.concl z ≠ none := by
        intro n
        simp only [FPT.concl] at hz
        rw [andOp_of_ne _ _ _ zx e0 e1, qz, n] at hz
        cases hz
      have hz' : P.concl z = some F := by rw [← concl_andR hP.1 pz e1]; exact hz
      have r' := T.2 z F hF ⟨hz', (idL_andR hP.1 pz e1).mp hc⟩
      have pz' : P'.concl z ≠ none := by rw [← e]; exact pz
      exact (idL_andR hP'.1 pz' e1).mpr r'.2
    · exact (idL_andL hP'.1 qz e0).mpr ((idL_andL hP.1 qz e0).mp hc)
  refine ⟨fun h => ?_, two⟩
  rcases cc_and h with ⟨z, hr⟩ | h | h
  · exact cc_of_full (two z Y hY hr)
  · exact cc_plug (.andL x .hole P') h
  · exact cc_plug (.andR x Q .hole) (T.1 h)

lemma trans_mixL (hY : PosConj Y) (hP : FGood (.mix P Q)) (hP' : FGood (.mix P' Q))
    (e : P.concl = P'.concl) (T : Trans P P' Y) : Trans (.mix P Q) (.mix P' Q) Y := by
  have ec : (FPT.mix P Q).concl = (FPT.mix P' Q).concl := plug_concl (.mixL .hole Q) e
  have two : ∀ z F, PosConj F → RootClq (.mix P Q) z F → RootClq (.mix P' Q) z F := by
    rintro z F hF ⟨hz, hc⟩
    refine ⟨by rw [← ec]; exact hz, ?_⟩
    by_cases pz : P.concl z = none
    · have qz : Q.concl z ≠ none := by
        intro n; simp [FPT.concl, mixOp, pz, n] at hz
      exact (idL_mixR hP'.1 qz).mpr ((idL_mixR hP.1 qz).mp hc)
    · have hz' : P.concl z = some F := by rw [← concl_mixL pz]; exact hz
      have r' := T.2 z F hF ⟨hz', (idL_mixL hP.1 pz).mp hc⟩
      have pz' : P'.concl z ≠ none := by rw [← e]; exact pz
      exact (idL_mixL hP'.1 pz').mpr r'.2
  refine ⟨fun h => ?_, two⟩
  rcases cc_mix h with ⟨z, hr⟩ | h | h
  · exact cc_of_full (two z Y hY hr)
  · exact cc_plug (.mixL .hole Q) (T.1 h)
  · exact cc_plug (.mixR P' .hole) h

lemma trans_mixR (hY : PosConj Y) (hP : FGood (.mix Q P)) (hP' : FGood (.mix Q P'))
    (e : P.concl = P'.concl) (T : Trans P P' Y) : Trans (.mix Q P) (.mix Q P') Y := by
  have ec : (FPT.mix Q P).concl = (FPT.mix Q P').concl := plug_concl (.mixR Q .hole) e
  have two : ∀ z F, PosConj F → RootClq (.mix Q P) z F → RootClq (.mix Q P') z F := by
    rintro z F hF ⟨hz, hc⟩
    refine ⟨by rw [← ec]; exact hz, ?_⟩
    by_cases qz : Q.concl z = none
    · have pz : P.concl z ≠ none := by
        intro n; simp [FPT.concl, mixOp, qz, n] at hz
      have hz' : P.concl z = some F := by rw [← concl_mixR hP.1 pz]; exact hz
      have r' := T.2 z F hF ⟨hz', (idL_mixR hP.1 pz).mp hc⟩
      have pz' : P'.concl z ≠ none := by rw [← e]; exact pz
      exact (idL_mixR hP'.1 pz').mpr r'.2
    · exact (idL_mixL hP'.1 qz).mpr ((idL_mixL hP.1 qz).mp hc)
  refine ⟨fun h => ?_, two⟩
  rcases cc_mix h with ⟨z, hr⟩ | h | h
  · exact cc_of_full (two z Y hY hr)
  · exact cc_plug (.mixL .hole P') h
  · exact cc_plug (.mixR Q .hole) (T.1 h)

/-- **Case C.** The transfer statement passes through any context. -/
theorem context_trans (hY : PosConj Y) (C : Context) {a b : FPT} (hca : FGood (C.plug a))
    (hcb : FGood (C.plug b)) (hab : a.concl = b.concl) (T : Trans a b Y) :
    Trans (C.plug a) (C.plug b) Y := by
  induction C with
  | hole => exact T
  | wk x A C ih => exact trans_wk hY hca hcb (plug_concl C hab) (ih hca.wk hcb.wk)
  | un r x C ih => exact trans_un hY hca hcb (plug_concl C hab) (ih hca.un hcb.un)
  | mark x C ih => exact trans_mark hY (ih hca.mark hcb.mark)
  | andL x C q ih =>
    exact trans_andL hY hca hcb (plug_concl C hab) (ih hca.and.1 hcb.and.1)
  | andR x p C ih =>
    exact trans_andR hY hca hcb (plug_concl C hab) (ih hca.and.2 hcb.and.2)
  | mixL C q ih =>
    exact trans_mixL hY hca hcb (plug_concl C hab) (ih hca.mix.1 hcb.mix.1)
  | mixR p C ih =>
    exact trans_mixR hY hca hcb (plug_concl C hab) (ih hca.mix.2 hcb.mix.2)

/-! ## Lemma N2 -/

/-- **Lemma N2 for any (S3) giving `Iso`.** The proof reads the stored (S3) only through
the derived `Iso`, which may be used in either direction. -/
theorem lemmaN2_by {S3 : FPT → FPT → Prop}
    (hS3 : ∀ {a b : FPT}, a.MarkFree → b.MarkFree → S3 a b → Iso a b) {σ σ' : FPT}
    (hs : 2 ≤ s) (st : BRepBy S3 s σ σ' ∨ BRepBy S3 s σ' σ)
    (h : FProves σ (SigmaY s)) (h' : FProves σ' (SigmaY s)) : Clq s σ → Clq s σ' := by
  rcases st with st | st
  · obtain ⟨C, L, R, θ, rfl, rfl, m1, m2, ip, rl, -, s2, -, tr, g1, g2, c, a⟩ := st
    have ma := (Context.markFree_plug.mp m1).2
    have mb := (Context.markFree_plug.mp m2).2
    have iso := hS3 ma mb a
    have ia := inh_of_plug C h
    have ib := inh_of_plug C h'
    refine (context_trans (Yform_posConj s) C h.good h'.good c ⟨?_, ?_⟩).1
    · exact redex_fwd hs ip rl s2 tr g1 g2 ma mb iso ia ib c
    · exact fun z F hF => rootClq_transfer g1 ma mb iso ia c hF.2
  · obtain ⟨C, L, R, θ, rfl, rfl, m1, m2, ip, -, rr, -, s2', tr, g1, g2, c, a⟩ := st
    have mb := (Context.markFree_plug.mp m1).2
    have ma := (Context.markFree_plug.mp m2).2
    have iso := (hS3 mb ma a).symm
    have ia := inh_of_plug C h
    have ib := inh_of_plug C h'
    refine (context_trans (Yform_posConj s) C h.good h'.good c.symm ⟨?_, ?_⟩).1
    · exact redex_bwd hs ip rr s2' tr g2 g1 ma mb iso ia ib c.symm
    · exact fun z F hF => rootClq_transfer g2 ma mb iso ia c.symm hF.2

/-- **Lemma N2.** Every bounded replacement of size `s`, read in either direction, between
derivations of `Σ^Y_s` preserves the invariant. (S3) is the stored `HubIso` of `BRep`. -/
theorem lemmaN2 {σ σ' : FPT} (hs : 2 ≤ s) (st : BRep s σ σ' ∨ BRep s σ' σ)
    (h : FProves σ (SigmaY s)) (h' : FProves σ' (SigmaY s)) :
    Clq s σ → Clq s σ' :=
  lemmaN2_by (fun ma mb a => iso_of_hubIso ma mb a) hs st h h'

/-- Lemma N2 for the comparison relation `BRepIso`, with `Iso` in (S3). -/
theorem lemmaN2_iso {σ σ' : FPT} (hs : 2 ≤ s) (st : BRepIso s σ σ' ∨ BRepIso s σ' σ)
    (h : FProves σ (SigmaY s)) (h' : FProves σ' (SigmaY s)) :
    Clq s σ → Clq s σ' :=
  lemmaN2_by (fun _ _ a => a) hs st h h'

end PWS.LKStar.Weak.Full
