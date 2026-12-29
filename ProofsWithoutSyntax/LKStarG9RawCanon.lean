import ProofsWithoutSyntax.LKStarG9RawCollect
import ProofsWithoutSyntax.LKStarG9LinearCanon

/-! # G9c, part 5: completeness on ordinary full proofs

`RawRoot` has four patterns: the exchange of two addresses under two dead conjunctions,
the deletion of a dead conjunct of width two, and the two units of Mix with `∗`.
`RawMove` puts them in every mark-free context and adds the permitted moves `GenMove` of
Theorem N_DE. `raw_complete`: two ordinary full proofs of one sequent have the same
combinatorial proof exactly when `RawMove` joins them through mark-free proofs.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Full

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm PWS.LKStar.MixFree

variable {p q t u : FPT} {x y z a b : Addr} {A B : Formula} {Γ : ASeq}

namespace Raw

/-- The added patterns. Both sides are required to be good with one conclusion in
`RawMove.root`; the premises here speak only about the explicit occurrences. -/
inductive RawRoot : FPT → FPT → Prop where
  | exch {s : Bool} {x a b : Addr} {A : Formula} {ρ ρ' h : FPT}
      (l : h.concl (live s :: 2 :: x) ≠ none)
      (ha : live s :: 2 :: x <:+ a) (hb : live s :: 3 :: x <:+ b) :
      RawRoot (twin s x A ρ ρ' h) (twin s x A ρ ρ' (h.readdress (swap a b)))
  | excise {s : Bool} {y z : Addr} {A B : Formula} {n : ℕ} {β : Bool} {h : FPT}
      (hc : ∀ w, h.concl w ≠ none → w = live s :: y ∨ w = z)
      (hz : h.concl z = some (.lit n β)) (hB : h.concl (live s :: y) = some B) :
      RawRoot (dead s y A .star h) (.wk y (conjOf s A B) (.wk z (.lit n β) .star))
  | m5L {p : FPT} : RawRoot (.mix .star p) p
  | m5R {p : FPT} : RawRoot (.mix p .star) p

/-- Soundness of the added patterns. -/
theorem RawRoot.sound (m : RawRoot p q) (g : FGood p) (g' : FGood q) (k : p.MarkFree)
    (k' : q.MarkFree) (c : p.concl = q.concl) : Iso p q := by
  cases m with
  | exch l ha hb => exact swap_sound g g' k k' c l ha hb
  | @excise s y z A B n β h hc hz hB =>
    refine excise_sound g ?_ g' c hc hz
    cases s <;> simp [dead, FPT.MarkFree] at k <;> exact k
  | m5L => exact ((Rule.m5L).law g).2.2
  | m5R => exact ((Rule.m5R).law g).2.2

inductive RawMove : FPT → FPT → Prop where
  | root {p q : FPT} (C : Context) : RawRoot p q → C.MarkFree → p.MarkFree → q.MarkFree →
      FGood p → FGood q → p.concl = q.concl → RawMove (C.plug p) (C.plug q)
  | gen {p q : FPT} : GenMove p q → RawMove p q

/-! ## Contexts -/

def comp : Context → Context → Context
  | .hole, D => D
  | .wk x A C, D => .wk x A (comp C D)
  | .un r x C, D => .un r x (comp C D)
  | .andL x C q, D => .andL x (comp C D) q
  | .andR x p C, D => .andR x p (comp C D)
  | .mixL C q, D => .mixL (comp C D) q
  | .mixR p C, D => .mixR p (comp C D)
  | .mark x C, D => .mark x (comp C D)

lemma plug_comp (C D : Context) (t : FPT) : (comp C D).plug t = C.plug (D.plug t) := by
  induction C <;> simp_all [comp, Context.plug]

lemma comp_markFree {C D : Context} : (comp C D).MarkFree ↔ C.MarkFree ∧ D.MarkFree := by
  induction C <;> simp_all [comp, Context.MarkFree] <;> tauto

lemma genMove_ctx (C : Context) (k : C.MarkFree) (m : GenMove p q) :
    GenMove (C.plug p) (C.plug q) := by
  cases m with
  | rot D m kD kl =>
    simp only [← plug_comp]; exact .rot _ m (comp_markFree.mpr ⟨k, kD⟩) kl
  | eConj D g kD =>
    simp only [← plug_comp]; exact .eConj _ g (comp_markFree.mpr ⟨k, kD⟩)
  | eDisj D g kD =>
    simp only [← plug_comp]; exact .eDisj _ g (comp_markFree.mpr ⟨k, kD⟩)
  | d D g kD kρ =>
    simp only [← plug_comp]; exact .d _ g (comp_markFree.mpr ⟨k, kD⟩) kρ
  | garbage D m g kD kl =>
    simp only [← plug_comp]; exact .garbage _ m g (comp_markFree.mpr ⟨k, kD⟩) kl

lemma RawMove.ctx (C : Context) (k : C.MarkFree) (m : RawMove p q) :
    RawMove (C.plug p) (C.plug q) := by
  cases m with
  | root D m kD kp kq g g' c =>
    simp only [← plug_comp]; exact .root _ m (comp_markFree.mpr ⟨k, kD⟩) kp kq g g' c
  | gen m => exact .gen (genMove_ctx C k m)

/-- A generator is `Iso`. -/
lemma GenMove.iso (m : GenMove p q) (g : FGood p) (g' : FGood q) : Iso p q := by
  rcases GenMove.brep m with b | b
  · exact b.iso g
  · exact (b.iso g').symm

lemma RawMove.structural (m : RawMove p q) : (p.WF ↔ q.WF) ∧ p.concl = q.concl := by
  cases m with
  | root C m kC kp kq g g' c => exact ⟨plug_wf C c (iff_of_true g.1 g'.1), plug_concl C c⟩
  | gen m =>
    rcases GenMove.brep m with b | b
    · exact b.structural
    · exact ⟨b.structural.1.symm, b.structural.2.symm⟩

lemma genMove_markFree (m : GenMove p q) : p.MarkFree ∧ q.MarkFree := by
  rcases GenMove.brep m with b | b <;> obtain ⟨C, L, R, θ, -, -, m1, m2, -⟩ := b
  · exact ⟨m1, m2⟩
  · exact ⟨m2, m1⟩

lemma RawMove.markFree (m : RawMove p q) : p.MarkFree ∧ q.MarkFree := by
  cases m with
  | root C m kC kp kq => exact ⟨Context.markFree_plug.mpr ⟨kC, kp⟩, Context.markFree_plug.mpr ⟨kC, kq⟩⟩
  | gen m => exact genMove_markFree m

/-- **Contextual soundness**, in every mark-free context. -/
theorem RawMove.sound (m : RawMove p q) (g : FGood p) (g' : FGood q) : Iso p q := by
  cases m with
  | root C m kC kp kq h h' c => exact (m.sound h h' kp kq c).context C c g g'
  | gen m => exact GenMove.iso m g g'

/-! ## The normalization steps -/

lemma ordinary_context {C : Context} (o : (C.plug p).MarkFree) : C.MarkFree ∧ p.MarkFree :=
  Context.markFree_plug.mp o

/-- A marked step between mark-free derivations is a raw move or trivial. -/
theorem raw_of_step (m : Step p q) : FGood p → p.MarkFree → q.MarkFree → RawMove p q := by
  induction m with
  | localRule m g =>
    intro _ k k'
    have gg {l r : FPT} (m : Garbage l r) (g : FGood l) (k : l.MarkFree) : RawMove l r :=
      .gen (.garbage .hole m g trivial k)
    cases m with
    | o2 b => exact gg (.o2 b) g k
    | ww => exact gg .ww g k
    | wun b => exact gg (.wun b) g k
    | wmixL => exact gg .wmixL g k
    | wmixR => exact gg .wmixR g k
    | wandL b => exact gg (.wandL b) g k
    | wandR b => exact gg (.wandR b) g k
    | o4 => exact gg .o4 g k
    | o3a => exact gg .o3a g k
    | o3b => exact gg .o3b g k
    | o3c => exact gg .o3c g k
    | o3d => exact gg .o3d g k
    | m5L => exact .root .hole .m5L trivial k k' g g.mix.2 ((Rule.m5L).law g).2.1.symm
    | m5R => exact .root .hole .m5R trivial k k' g g.mix.1 ((Rule.m5R).law g).2.1.symm
    | m1R => exact k'.2.elim
    | m1L => exact k'.1.elim
    | eConj => exact .gen (.eConj .hole g trivial)
    | eDisj => exact .gen (.eDisj .hole g trivial)
    | d => exact .gen (.d .hole g trivial k)
    | m2un | m2side | m2wk | m2and | m2mixL | m2mixR | m2andL | m2andR | m2comm | m2idem | m3
      | m4 | m4id => exact k.elim
  | perm m => exact fun _ k _ => .gen (.rot .hole m trivial k)
  | ctx C _ ih =>
    intro g k k'
    exact (ih (Context.good g) (ordinary_context k).2 (ordinary_context k').2).ctx C
      (ordinary_context k).1

/-! ## Lifting -/

lemma ofM_markFree {t : Marked.MPT} : (ofM t).MarkFree ↔ t.MarkFree := by
  induction t <;> simp_all [ofM, FPT.MarkFree, Marked.MPT.MarkFree]

lemma ofM_dead {s : Bool} {ρ h : Marked.MPT} :
    ofM (Marked.Raw.dead s x A ρ h) = dead s x A (ofM ρ) (ofM h) := by
  cases s <;> rfl

lemma lift_ctx : ∀ (C : Marked.Context), C.MarkFree →
    ∃ D : Context, D.MarkFree ∧ ∀ t, ofM (C.plug t) = D.plug (ofM t)
  | .hole, _ => ⟨.hole, trivial, fun _ => rfl⟩
  | .wk x A C, k => by
    obtain ⟨D, kD, e⟩ := lift_ctx C k
    exact ⟨.wk x A D, kD, fun t => by simp only [Marked.Context.plug, ofM, e, Context.plug]⟩
  | .un r x C, k => by
    obtain ⟨D, kD, e⟩ := lift_ctx C k
    exact ⟨.un r x D, kD, fun t => by simp only [Marked.Context.plug, ofM, e, Context.plug]⟩
  | .andL x C q, k => by
    obtain ⟨D, kD, e⟩ := lift_ctx C k.1
    exact ⟨.andL x D (ofM q), ⟨kD, ofM_markFree.mpr k.2⟩, fun t => by
      simp only [Marked.Context.plug, ofM, e, Context.plug]⟩
  | .andR x q C, k => by
    obtain ⟨D, kD, e⟩ := lift_ctx C k.2
    exact ⟨.andR x (ofM q) D, ⟨ofM_markFree.mpr k.1, kD⟩, fun t => by
      simp only [Marked.Context.plug, ofM, e, Context.plug]⟩
  | .mixL C q, k => by
    obtain ⟨D, kD, e⟩ := lift_ctx C k.1
    exact ⟨.mixL D (ofM q), ⟨kD, ofM_markFree.mpr k.2⟩, fun t => by
      simp only [Marked.Context.plug, ofM, e, Context.plug]⟩
  | .mixR q C, k => by
    obtain ⟨D, kD, e⟩ := lift_ctx C k.2
    exact ⟨.mixR (ofM q) D, ⟨ofM_markFree.mpr k.1, kD⟩, fun t => by
      simp only [Marked.Context.plug, ofM, e, Context.plug]⟩

lemma lift_rotation {p q : Marked.MPT} (m : Marked.Rotation p q) :
    Rotation (ofM p) (ofM q) := by
  have g := ofM_good m.sound.1
  cases m with
  | uu i h => exact .uu i g
  | mixL h => exact .mixL g
  | mixR h => exact .mixR g
  | andL i h => exact .andL i g
  | andR i h => exact .andR i g
  | aa00 i l h => exact .aa00 i (by rwa [ofM_concl h.and.1.and.1.1]) g
  | aa01 i l h => exact .aa01 i (by rwa [ofM_concl h.and.1.and.2.1]) g
  | aa10 i l h => exact .aa10 i (by rwa [ofM_concl h.and.2.and.1.1]) g
  | aa11 i l h => exact .aa11 i (by rwa [ofM_concl h.and.2.and.2.1]) g
  | ma00 h => exact .ma00 g
  | ma01 h => exact .ma01 g
  | ma10 h => exact .ma10 g
  | ma11 h => exact .ma11 g
  | mixComm h => exact .mixComm g
  | mixAssoc h => exact .mixAssoc g
  | ctrComm h => simp only [ofM, ofM_readdress] at g ⊢; exact .ctrComm g
  | ctrAssoc h => simp only [ofM, ofM_readdress] at g ⊢; exact .ctrAssoc g

/-- A move of `RStep` between good mark-free derivations is a raw move. -/
theorem lift_step {p q : Marked.MPT} (m : Marked.Raw.RStep p q) : Marked.MGood p →
    p.MarkFree → RawMove (ofM p) (ofM q) := by
  induction m with
  | @base p q m h =>
    intro g k
    have k' : (ofM q).MarkFree := ofM_markFree.mpr
      ((Marked.Raw.RStep.base m h).markFree.mp k)
    have g' := ofM_good g
    have kp := ofM_markFree.mpr k
    have gg {l r : FPT} (m : Garbage l r) (g : FGood l) (k : l.MarkFree) : RawMove l r :=
      .gen (.garbage .hole m g trivial k)
    cases m with
    | o2 b => rw [ofM_readdress]; exact gg (.o2 b) g' kp
    | ww => exact gg .ww g' kp
    | wun b => exact gg (.wun b) g' kp
    | wmixL => exact gg .wmixL g' kp
    | wmixR => exact gg .wmixR g' kp
    | wandL b => exact gg (.wandL b) g' kp
    | wandR b => exact gg (.wandR b) g' kp
    | o4 => exact gg .o4 g' kp
    | o3a => exact gg .o3a g' kp
    | o3b => exact gg .o3b g' kp
    | o3c => exact gg .o3c g' kp
    | o3d => exact gg .o3d g' kp
    | m5L => exact .root .hole .m5L trivial kp k' g' g'.mix.2 ((Rule.m5L).law g').2.1.symm
    | m5R => exact .root .hole .m5R trivial kp k' g' g'.mix.1 ((Rule.m5R).law g').2.1.symm
  | @ext p q m h h' c =>
    intro g k
    have k' : (ofM q).MarkFree := ofM_markFree.mpr
      ((Marked.Raw.RStep.ext m h h' c).markFree.mp k)
    have cc : (ofM p).concl = (ofM q).concl := by rw [ofM_concl h.1, ofM_concl h'.1, c]
    have go {r : FPT} (e : ofM q = r) (m : RawRoot (ofM p) r) : RawMove (ofM p) (ofM q) := by
      subst e
      exact .root .hole m trivial (ofM_markFree.mpr k) k' (ofM_good h) (ofM_good h') cc
    cases m with
    | @exch s x a b A ρ ρ' t l ha hb =>
      have gt := (Marked.Raw.dead_parts (Marked.Raw.dead_parts h.un).1).1
      have R := RawRoot.exch (s := s) (x := x) (a := a) (b := b) (A := A) (ρ := ofM ρ)
        (ρ' := ofM ρ') (h := ofM t) (by rwa [ofM_concl gt.1]) ha hb
      have e₁ : ofM (.un .ctr x (Marked.Raw.dead s (2::x) A ρ (Marked.Raw.dead s (3::x) A ρ' t)))
          = twin s x A (ofM ρ) (ofM ρ') (ofM t) := by simp only [ofM, ofM_dead, twin]
      have e₂ : ofM (.un .ctr x (Marked.Raw.dead s (2::x) A ρ
          (Marked.Raw.dead s (3::x) A ρ' (t.readdress (swap a b)))))
          = twin s x A (ofM ρ) (ofM ρ') ((ofM t).readdress (swap a b)) := by
        simp only [ofM, ofM_dead, twin, ofM_readdress]
      exact go e₂ (by rw [e₁]; exact R)
    | @excise s y z A B n β t o hc hz hB =>
      have gt := (Marked.Raw.dead_parts h).1
      have e := ofM_concl gt.1
      refine go rfl ?_
      rw [ofM_dead]
      exact .excise (by rwa [e]) (by rwa [e]) (by rwa [e])
  | perm m => exact fun _ k => .gen (.rot .hole (lift_rotation m) trivial (ofM_markFree.mpr k))
  | ctx C _ ih =>
    intro g k
    obtain ⟨kC, k'⟩ := Marked.Raw.markFree_plug.mp k
    obtain ⟨D, kD, e⟩ := lift_ctx C kC
    rw [e, e]
    exact (ih (Marked.Context.good g) k').ctx D kD

/-! ## The theorem -/

/-- A vertex allowed on a path: a proof of `Γ` without marks. -/
def RawVertex (Γ : ASeq) (t : FPT) : Prop := FProves t Γ ∧ t.MarkFree

lemma lift_path {p q : Marked.MPT} (e : Marked.Raw.REq p q) :
    Marked.MGood p → p.MarkFree → Relation.EqvGen RawMove (ofM p) (ofM q) := by
  induction e with
  | rel _ _ m => exact fun g k => .rel _ _ (lift_step m g k)
  | refl => exact fun _ _ => .refl _
  | symm _ _ e i =>
    intro g k
    exact .symm _ _ (i (Marked.Raw.REq.good (.symm e) g) ((Marked.Raw.REq.markFree e).mpr k))
  | trans _ _ _ e _ i j =>
    intro g k
    exact .trans _ _ _ (i g k) (j (Marked.Raw.REq.good e g) ((Marked.Raw.REq.markFree e).mp k))

lemma path_of_eqv (e : Relation.EqvGen RawMove p q) (h : RawVertex Γ p) :
    PathIn (RawVertex Γ) RawMove p q := by
  refine PathIn.of_eqvGen e (fun {a b} m => ?_) h
  obtain ⟨w, c⟩ := m.structural
  exact ⟨fun ⟨⟨h₁, h₂, h₃⟩, _⟩ => ⟨⟨w.mp h₁, c.symm.trans h₂, h₃⟩, m.markFree.2⟩,
    fun ⟨⟨h₁, h₂, h₃⟩, _⟩ => ⟨⟨w.mpr h₁, c.trans h₂, h₃⟩, m.markFree.1⟩⟩

lemma walk_raw (hp : FGood p) (e : NWalk p q) : Relation.EqvGen RawMove p q := by
  have aux : ∀ {p q}, NWalk p q → FGood p → Relation.EqvGen RawMove p q := by
    intro p q e
    induction e with
    | rel _ _ m =>
      exact fun g => .rel _ _ (raw_of_step m.1 g m.2.1.markFree m.2.2.1.markFree)
    | refl => exact fun _ => .refl _
    | symm _ _ e i => exact fun g => .symm _ _ (i (NWalk.good (.symm e) g))
    | trans _ _ _ e _ i j => exact fun g => .trans _ _ _ (i g) (j (NWalk.good e g))
  exact aux e hp

lemma path_iso (e : PathIn (RawVertex Γ) RawMove p q) : Iso p q := by
  obtain ⟨_, _, e⟩ := e
  have k : ∀ x y : Subtype (RawVertex Γ),
      Relation.EqvGen (fun a b : Subtype (RawVertex Γ) => RawMove a.val b.val) x y →
      Iso x.val y.val := by
    intro x y e
    induction e with
    | rel a b m => exact m.sound a.2.1.good b.2.1.good
    | refl => exact Iso.refl _
    | symm _ _ _ i => exact i.symm
    | trans _ _ _ _ _ i j => exact i.trans j
  exact k _ _ e

/-- **G9c.** With the exchange of addresses the ordinary full calculus has a local
presentation: two ordinary proofs of `Γ` have the same combinatorial proof exactly when
raw moves join them through mark-free proofs of `Γ`. -/
theorem raw_complete (hp : FProves p Γ) (hq : FProves q Γ) (op : p.Ordinary)
    (oq : q.Ordinary) :
    HubIso p q ↔ PathIn (RawVertex Γ) RawMove p q := by
  constructor
  · intro a
    obtain ⟨wp, np, jp⟩ := normalizeAux p op hp.good
    obtain ⟨wq, nq, jq⟩ := normalizeAux q oq hq.good
    have Wp : WProves wp Γ := ⟨np, by rw [← ofW_concl np]; exact jp.concl.symm.trans hp.2.1, hp.2.2⟩
    have Wq : WProves wq Γ := ⟨nq, by rw [← ofW_concl nq]; exact jq.concl.symm.trans hq.2.1, hq.2.2⟩
    have h : Weak.HubIso wp wq :=
      (hubIso_transfer hp hq Wp.2.1 Wq.2.1 jp.inv.2.2 jq.inv.2.2).mp a
    have r := Marked.Raw.embed_excEq ((theoremB Wp Wq).mp h)
    have m := lift_path r ((Marked.embed_good _).mpr Wp.good)
      (ofM_markFree.mp (ofW_ordinary wp).markFree)
    exact path_of_eqv (((walk_raw hp.good jp).trans _ _ _ m).trans _ _ _
      (.symm _ _ (walk_raw hq.good jq))) ⟨hp, op.markFree⟩
  · exact fun e => (hubIso_iff_iso hp hq op oq).mpr (path_iso e)

theorem annalsIso_iff_raw (hp : FProves p Γ) (hq : FProves q Γ) (op : p.Ordinary)
    (oq : q.Ordinary) :
    (toCombinatorialProof hp op).toData.Iso (toCombinatorialProof hq oq).toData ↔
      PathIn (RawVertex Γ) RawMove p q :=
  (annalsIso_iff_hubIso hp hq op oq).trans (raw_complete hp hq op oq)

end Raw

end PWS.LKStar.Weak.Full
