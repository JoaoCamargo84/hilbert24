import ProofsWithoutSyntax.LKStarFGarbage
import ProofsWithoutSyntax.LKStarFAgree

/-! # Theorem B_F: local canonicity by excision for full unit-free LK

`ExcEqF` is the equivalence generated, in all ordinary full contexts, by

* the 24 rotation families with full holes (`Rotation`);
* E on a compound identity, both connectives;
* binary D;
* `π ≈ gc π`, with `gc` defined from the excision `ε` of full proofs
  (`LKStarFExcise`, `LKStarFCollect`), not through normal forms.

Every generator relates ordinary trees, and its left side is well formed.

For ordinary full proofs `p, q` of the same addressed sequent,
`HubIso p q ↔ ExcEqF p q`, and the same for the fixed-target Annals data.
Completeness composes the normalization path of `p`, the LK*W excision path of
Theorem B between normal forms lifted one move per move, and the reversed
normalization path of `q`. Each O-move on the normalization paths is replaced by
two garbage collections (Proposition G_F). The endpoints are the original trees.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Full

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm PWS.LKStar.MixFree

variable {Γ : ASeq} {p q a b t : FPT}

/-! ## Contexts -/

/-- Composition of contexts. -/
def Context.comp : Context → Context → Context
  | .hole, D => D
  | .wk x A C, D => .wk x A (C.comp D)
  | .un r x C, D => .un r x (C.comp D)
  | .andL x C q, D => .andL x (C.comp D) q
  | .andR x p C, D => .andR x p (C.comp D)
  | .mixL C q, D => .mixL (C.comp D) q
  | .mixR p C, D => .mixR p (C.comp D)
  | .mark x C, D => .mark x (C.comp D)

lemma Context.plug_comp (C D : Context) (t : FPT) : (C.comp D).plug t = C.plug (D.plug t) := by
  induction C <;> simp [Context.comp, Context.plug, *]

lemma Context.ordinary_comp {C D : Context} (hC : C.Ordinary) (hD : D.Ordinary) :
    (C.comp D).Ordinary := by
  induction C <;> simp_all [Context.comp, Context.Ordinary]

lemma Context.ordinary_of_plug {C : Context} (h : (C.plug t).Ordinary) :
    C.Ordinary ∧ t.Ordinary := by
  induction C with
  | hole => exact ⟨trivial, h⟩
  | wk _ _ _ ih | un _ _ _ ih => exact ih h
  | andL _ _ _ ih | mixL _ _ ih => exact ⟨⟨(ih h.1).1, h.2⟩, (ih h.1).2⟩
  | andR _ _ _ ih | mixR _ _ ih => exact ⟨⟨h.1, (ih h.2).1⟩, (ih h.2).2⟩
  | mark => exact h.elim

/-! ## The generators -/

/-- The root generators of `ExcEqF`. -/
inductive ExcRoot : FPT → FPT → Prop where
  | rot {a b : FPT} (m : Rotation a b) (o : a.Ordinary) : ExcRoot a b
  | eConj {p q : Addr} {A B : Formula} (h : FGood (.ident p q (.conj A B))) :
      ExcRoot (.ident p q (.conj A B))
        (.un .or₂ q (.and p (idt (0::p) (0::q) A) (idt (1::p) (1::q) B)))
  | eDisj {p q : Addr} {A B : Formula} (h : FGood (.ident p q (.disj A B))) :
      ExcRoot (.ident p q (.disj A B))
        (.un .or₂ p (.and q (idt (0::p) (0::q) A) (idt (1::p) (1::q) B)))
  | d {x : Addr} {ρ : FPT} (h : FGood (.un .ctr x (.un .or₂ (2::x) (.un .or₂ (3::x) ρ))))
      (o : ρ.Ordinary) :
      ExcRoot (.un .ctr x (.un .or₂ (2::x) (.un .or₂ (3::x) ρ)))
        (.un .or₂ x (.un .ctr (0::x) (.un .ctr (1::x) (ρ.readdress (dMap x)))))
  | gc {t : FPT} (h : FGood t) (o : t.Ordinary) : ExcRoot t (gc t)

/-- A generator in an ordinary context. -/
inductive ExcStep : FPT → FPT → Prop where
  | ctx {a b : FPT} (C : Context) (o : C.Ordinary) (r : ExcRoot a b) :
      ExcStep (C.plug a) (C.plug b)

/-- **Excision equivalence of full proofs.** -/
def ExcEqF : FPT → FPT → Prop := Relation.EqvGen ExcStep

lemma ExcRoot.good (r : ExcRoot a b) : FGood a := by
  cases r with
  | rot m _ => exact m.sound.1
  | eConj h | eDisj h => exact h
  | d h _ => exact h
  | gc h _ => exact h

lemma ExcRoot.law (r : ExcRoot a b) : Law a b := by
  cases r with
  | rot m _ => exact law_rot m
  | eConj _ => exact Rule.eConj.law
  | eDisj _ => exact Rule.eDisj.law
  | d _ _ => exact Rule.d.law
  | gc h o => exact fun _ => ⟨(gc_proves h o).1, (gc_proves h o).2.1, iso_gc h o⟩

lemma ExcRoot.ordinary (r : ExcRoot a b) : a.Ordinary ∧ b.Ordinary := by
  cases r with
  | rot m o => exact ⟨o, m.ordinary o⟩
  | eConj _ | eDisj _ => exact ⟨trivial, idt_ordinary _ _ _, idt_ordinary _ _ _⟩
  | d _ o => exact ⟨o, (ordinary_readdress _ _).mpr o⟩
  | gc _ o => exact ⟨o, gc_ordinary o⟩

lemma ExcStep.structural (s : ExcStep a b) : (a.WF ↔ b.WF) ∧ a.concl = b.concl := by
  obtain ⟨C, _, r⟩ := s
  obtain ⟨w, c, -⟩ := r.law r.good
  exact ⟨plug_wf C c.symm (iff_of_true r.good.1 w), plug_concl C c.symm⟩

lemma ExcStep.ordinary (s : ExcStep a b) : a.Ordinary ∧ b.Ordinary := by
  obtain ⟨C, o, r⟩ := s
  exact ⟨(Context.ordinary_plug o).mpr r.ordinary.1, (Context.ordinary_plug o).mpr r.ordinary.2⟩

lemma ExcStep.iso (s : ExcStep a b) (h : FGood a) : Iso a b := by
  obtain ⟨C, _, r⟩ := s
  exact (r.law.context C h).2.2

lemma ExcStep.ctx' (C : Context) (o : C.Ordinary) (s : ExcStep a b) :
    ExcStep (C.plug a) (C.plug b) := by
  obtain ⟨D, oD, r⟩ := s
  rw [← Context.plug_comp, ← Context.plug_comp]
  exact .ctx _ (Context.ordinary_comp o oD) r

namespace ExcEqF

lemma one (s : ExcStep a b) : ExcEqF a b := .rel _ _ s
lemma root (r : ExcRoot a b) : ExcEqF a b := one (.ctx .hole trivial r)
lemma refl (p : FPT) : ExcEqF p p := Relation.EqvGen.refl _
lemma symm (e : ExcEqF p q) : ExcEqF q p := Relation.EqvGen.symm _ _ e
lemma trans (e : ExcEqF p q) (d : ExcEqF q t) : ExcEqF p t := Relation.EqvGen.trans _ _ _ e d

lemma ctx (C : Context) (o : C.Ordinary) (e : ExcEqF p q) : ExcEqF (C.plug p) (C.plug q) := by
  induction e with
  | rel _ _ s => exact one (s.ctx' C o)
  | refl => exact refl _
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j

lemma structural (e : ExcEqF p q) : (p.WF ↔ q.WF) ∧ p.concl = q.concl := by
  induction e with
  | rel _ _ s => exact s.structural
  | refl => exact ⟨Iff.rfl, rfl⟩
  | symm _ _ _ i => exact ⟨i.1.symm, i.2.symm⟩
  | trans _ _ _ _ _ i j => exact ⟨i.1.trans j.1, i.2.trans j.2⟩

lemma good (e : ExcEqF p q) (h : FGood p) : FGood q :=
  ⟨e.structural.1.mp h.1, by rw [← e.structural.2]; exact h.2⟩

/-- Soundness: excision equivalence preserves the full drawing. -/
theorem sound (e : ExcEqF p q) (h : FGood p) : Iso p q := by
  induction e with
  | rel _ _ s => exact s.iso h
  | refl => exact Iso.refl _
  | symm _ _ e i => exact (i ((ExcEqF.symm e).good h)).symm
  | trans _ _ _ e _ i j => exact (i h).trans (j (ExcEqF.good e h))

lemma gc_self (h : FGood t) (o : t.Ordinary) : ExcEqF t (gc t) := root (.gc h o)

end ExcEqF

/-! ## The O-moves lie in `ExcEqF` -/

lemma Garbage.ordinary (g : Garbage a b) (o : a.Ordinary) : b.Ordinary := by
  cases g <;> simp_all [FPT.Ordinary, ordinary_readdress]

/-- Proposition G_F, read in `ExcEqF`: `l ≈ gc l = gc r ≈ r`. -/
theorem Garbage.excEqF (g : Garbage a b) (h : FGood a) (o : a.Ordinary) : ExcEqF a b := by
  have hb : FGood b := h.build (g.law h).1 (g.law h).2.1
  have e : gc b = gc a := (propositionG g h).symm
  have k := (ExcEqF.gc_self hb (g.ordinary o)).symm
  rw [e] at k
  exact (ExcEqF.gc_self h o).trans k

/-- The O-moves in every ordinary context. -/
theorem Garbage.excEqF_ctx (g : Garbage a b) (C : Context) (oC : C.Ordinary)
    (h : FGood (C.plug a)) (o : a.Ordinary) : ExcEqF (C.plug a) (C.plug b) :=
  (g.excEqF (Context.good h) o).ctx C oC

/-! ## Normalization edges -/

/-- Every full step between ordinary trees lies in `ExcEqF`: rotations, E and D are
generators, and the remaining ordinary rules are O-moves. -/
theorem Step.excEqF (s : Step a b) (h : FGood a) (oa : a.Ordinary) (ob : b.Ordinary) :
    ExcEqF a b := by
  induction s with
  | localRule m hg =>
    cases m with
    | o2 c => exact (Garbage.o2 c).excEqF hg oa
    | ww => exact Garbage.ww.excEqF hg oa
    | wun c => exact (Garbage.wun c).excEqF hg oa
    | wmixL => exact Garbage.wmixL.excEqF hg oa
    | wmixR => exact Garbage.wmixR.excEqF hg oa
    | wandL c => exact (Garbage.wandL c).excEqF hg oa
    | wandR c => exact (Garbage.wandR c).excEqF hg oa
    | o4 => exact Garbage.o4.excEqF hg oa
    | o3a => exact Garbage.o3a.excEqF hg oa
    | o3b => exact Garbage.o3b.excEqF hg oa
    | o3c => exact Garbage.o3c.excEqF hg oa
    | o3d => exact Garbage.o3d.excEqF hg oa
    | eConj => exact ExcEqF.root (.eConj hg)
    | eDisj => exact ExcEqF.root (.eDisj hg)
    | d => exact ExcEqF.root (.d hg oa)
    | _ => simp_all [FPT.Ordinary]
  | perm m => exact ExcEqF.root (.rot m oa)
  | ctx C _ ih =>
    obtain ⟨oC, oa'⟩ := Context.ordinary_of_plug oa
    exact (ih (Context.good h) oa' (Context.ordinary_of_plug ob).2).ctx C oC

/-- The normalization path of Lemma Nm lies in `ExcEqF`. -/
theorem normPath_excEqF {w : WPT} (e : PathIn (NormVertex Γ p) Step p (ofW w)) :
    ExcEqF p (ofW w) := by
  suffices ∀ a b : Subtype (NormVertex Γ p),
      Relation.EqvGen (fun u v : Subtype (NormVertex Γ p) => Step u.val v.val) a b →
      ExcEqF a.val b.val by
    obtain ⟨hx, hy, d⟩ := e
    exact this _ _ d
  intro a b d
  induction d with
  | rel u v s => exact s.excEqF u.2.1.good u.2.2.1 v.2.2.1
  | refl => exact ExcEqF.refl _
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j

/-! ## Lifting LK*W excision equivalence -/

theorem lift_move {w v : WPT} (m : Weak.Move w v) : ExcEqF (ofW w) (ofW v) := by
  induction m with
  | root r => exact ExcEqF.root (.rot (lift_rotation (Marked.embed_rotation r)) (ofW_ordinary _))
  | gc h =>
    rw [← gc_ofW h]
    exact ExcEqF.gc_self (ofW_good h) (ofW_ordinary _)
  | wk _ ih => exact ih.ctx (.wk _ _ .hole) trivial
  | un _ ih => exact ih.ctx (.un _ _ .hole) trivial
  | andL _ ih => exact ih.ctx (.andL _ .hole _) ⟨trivial, ofW_ordinary _⟩
  | andR _ ih => exact ih.ctx (.andR _ _ .hole) ⟨ofW_ordinary _, trivial⟩
  | mixL _ ih => exact ih.ctx (.mixL .hole _) ⟨trivial, ofW_ordinary _⟩
  | mixR _ ih => exact ih.ctx (.mixR _ .hole) ⟨ofW_ordinary _, trivial⟩

theorem lift_excEq {w v : WPT} (e : Weak.ExcEq w v) : ExcEqF (ofW w) (ofW v) := by
  induction e with
  | rel _ _ m => exact lift_move m
  | refl => exact ExcEqF.refl _
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j

/-! ## Theorem B_F -/

/-- **Theorem B_F.** Two ordinary full proofs of `Γ` have isomorphic hubs iff they
are excision equivalent. -/
theorem theoremBF (hp : FProves p Γ) (hq : FProves q Γ) (op : p.Ordinary) (oq : q.Ordinary) :
    HubIso p q ↔ ExcEqF p q := by
  obtain ⟨wp, np, -, lp, ep⟩ := normalize hp op
  obtain ⟨wq, nq, -, lq, eq⟩ := normalize hq oq
  have Ep := normPath_excEqF ep
  have Eq := normPath_excEqF eq
  constructor
  · intro h
    have m := (Weak.theoremB np nq).mp ((hubIso_iff_normal hp hq np nq lp lq).mp h)
    exact Ep.trans ((lift_excEq m).trans Eq.symm)
  · intro m
    have a := (Ep.symm.trans (m.trans Eq)).sound (ofW_good np.good)
    exact hubIso_of_iso hp hq np nq lp lq a

/-- **Theorem B_F, fixed-target Annals version.** -/
theorem annalsIso_iff_excEqF (hp : FProves p Γ) (hq : FProves q Γ)
    (op : p.Ordinary) (oq : q.Ordinary) :
    (toCombinatorialProof hp op).toData.Iso (toCombinatorialProof hq oq).toData ↔
      ExcEqF p q :=
  (annalsIso_iff_hubIso hp hq op oq).trans (theoremBF hp hq op oq)

/-- Excision equivalence and marked equivalence agree on ordinary proofs of `Γ`. -/
theorem excEqF_iff_markedEq (hp : FProves p Γ) (hq : FProves q Γ)
    (op : p.Ordinary) (oq : q.Ordinary) : ExcEqF p q ↔ MarkedEq p q :=
  (theoremBF hp hq op oq).symm.trans (hubIso_iff_markedEq hp hq op oq)

/-- Every ordinary move preserving the lax drawing lies in `ExcEqF`, in particular
each of the four ordered shapes of D in G5_FULL §2. Only binary D is a generator. -/
theorem excEqF_of_laxEq (hp : FProves p Γ) (hq : FProves q Γ)
    (op : p.Ordinary) (oq : q.Ordinary) (l : LaxEq p q) : ExcEqF p q :=
  (theoremBF hp hq op oq).mp (hubIso_of_laxEq hp hq l)

/-- The vertices of an excision path: ordinary proofs of `Γ`. -/
def ExcVertex (Γ : ASeq) (v : FPT) : Prop := FProves v Γ ∧ v.Ordinary

/-- Excision paths through ordinary proofs of `Γ`. -/
def ExcPath (Γ : ASeq) : FPT → FPT → Prop := PathIn (ExcVertex Γ) ExcStep

lemma ExcStep.vertex (s : ExcStep a b) : ExcVertex Γ a ↔ ExcVertex Γ b := by
  obtain ⟨w, c⟩ := s.structural
  unfold ExcVertex FProves
  rw [w, c]
  exact ⟨fun k => ⟨k.1, s.ordinary.2⟩, fun k => ⟨k.1, s.ordinary.1⟩⟩

/-- The same as Theorem B_F, with every vertex an ordinary proof of `Γ`. -/
theorem hubIso_iff_excPath (hp : FProves p Γ) (hq : FProves q Γ)
    (op : p.Ordinary) (oq : q.Ordinary) : HubIso p q ↔ ExcPath Γ p q := by
  rw [theoremBF hp hq op oq]
  constructor
  · intro e
    exact PathIn.of_eqvGen e (fun s => s.vertex) ⟨hp, op⟩
  · intro e
    exact PathIn.forget e

/-- **Lemma G_F.** In every ordinary full context, garbage collection preserves the
combinatorial proof. -/
theorem lemmaG_F (C : Context) (oC : C.Ordinary) (h : FGood (C.plug t)) (o : t.Ordinary) :
    HubIso (C.plug t) (C.plug (gc t)) := by
  have ht := Context.good h
  obtain ⟨w, c, -⟩ := (ExcRoot.gc ht o).law ht
  have hq : FGood (C.plug (gc t)) := (plug_good C c.symm (iff_of_true ht.1 w)).mp h
  have e : (C.plug (gc t)).concl = (C.plug t).concl := plug_concl C c
  refine (theoremBF ⟨h.1, rfl, h.2⟩ ⟨hq.1, e, h.2⟩ ((Context.ordinary_plug oC).mpr o)
    ((Context.ordinary_plug oC).mpr (gc_ordinary o))).mpr ?_
  exact ExcEqF.one (.ctx C oC (.gc ht o))

/-- Lemma G_F for the fixed-target Annals data. -/
theorem lemmaG_F_annals (C : Context) (oC : C.Ordinary) (h : FGood (C.plug t)) (o : t.Ordinary)
    (hp : FProves (C.plug t) Γ) (hq : FProves (C.plug (gc t)) Γ) :
    (toCombinatorialProof hp ((Context.ordinary_plug oC).mpr o)).toData.Iso
      (toCombinatorialProof hq ((Context.ordinary_plug oC).mpr (gc_ordinary o))).toData :=
  (annalsIso_iff_hubIso hp hq _ _).mpr (lemmaG_F C oC h o)

end PWS.LKStar.Weak.Full
