import ProofsWithoutSyntax.LKStarUnitDFAgree

/-! Excision presentation for the full unit calculus. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Weak.Full

open PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm

variable {ι κ : Type} {x y : Addr} {A B C : Formula} {p q : FPT}

/-- Equal conclusions and equal excisions give equal garbage collections. -/
theorem gc_eq_of {l r : FPT} (c : l.concl = r.concl) (e : ε l = ε r) : gc l = gc r := by
  have k : excCore l = excCore r := by simp only [excCore, e]
  unfold gc
  rw [dead_eq c (by rw [k]), c, k]

/-- The weakening conversions actually used by the normalizer. -/
inductive Garbage : FPT → FPT → Prop where
  | wun {x y : Addr} {A : Formula} {r : URule} {p : FPT} (b : y ∉ Inputs r x) :
      Garbage (.un r x (.wk y A p)) (.wk y A (.un r x p))
  | o3a {x : Addr} {A : Formula} {p : FPT} :
      Garbage (.un .or₂ x (.wk (0::x) A p)) (.un (.or₁ A) x p)
  | o3b {x : Addr} {B : Formula} {p : FPT} :
      Garbage (.un .or₂ x (.wk (1::x) B p)) (.un (.or₀ B) x p)
  | o3c {x : Addr} {A B : Formula} {p : FPT} :
      Garbage (.un (.or₀ B) x (.wk (0::x) A p)) (.wk x (.disj A B) p)

theorem Garbage.law {l r : FPT} (g : Garbage l r) : Law l r := by
  cases g with
  | wun b => exact law_wun b
  | o3a => exact law_o3a
  | o3b => exact law_o3b
  | o3c => exact law_o3c

lemma pull_empty (r : URule) (x : Addr) : pull ∅ r x = ∅ := by ext; simp [pull]

lemma Part.rebuild_congr (a : Part ι) (r : URule) (x : Addr) {Γ Γ' : ASeq}
    (h : ∀ z ∈ Inputs r x, Γ z = Γ' z) : a.rebuild r x Γ = a.rebuild r x Γ' := by
  cases r with
  | or₂ =>
    simp only [Part.rebuild, h (0::x) (by simp [Inputs, URule.digits]),
      h (1::x) (by simp [Inputs, URule.digits])]
  | _ => rfl

lemma ε_wun {r : URule} (b : y ∉ Inputs r x) :
    ε (.un r x (.wk y A p)) = ε (.wk y A (.un r x p)) := by
  show ((prune p _root_.id (pull ∅ r x)).rebuild r x (FPT.concl (.wk y A p))).proof =
    ((prune p _root_.id (pull ∅ r x)).rebuild r x p.concl).proof
  rw [Part.rebuild_congr _ r x fun z hz => ?_]
  have : z ≠ y := fun e => b (e ▸ hz)
  simp [FPT.concl, addRoot, this]

lemma ε_o3a (h : FGood (.un .or₂ x (.wk (0::x) A p))) :
    ε (.un .or₂ x (.wk (0::x) A p)) = ε (.un (.or₁ A) x p) := by
  have a0 : (prune p _root_.id ∅).concl (0::x) = none :=
    (prune_result h.un.wk Function.injective_id ∅).absent _ h.1.1.2
  have e : (FPT.wk (0::x) A p).concl (0::x) = some A := by simp [FPT.concl, addRoot]
  simp only [ε, excise, prune, pull_empty, Part.rebuild, e, Option.getD_some]
  erw [a0]
  simp only [↓reduceIte]
  rfl

lemma ε_o3b (h : FGood (.un .or₂ x (.wk (1::x) B p))) :
    ε (.un .or₂ x (.wk (1::x) B p)) = ε (.un (.or₀ B) x p) := by
  have a1 : (prune p _root_.id ∅).concl (1::x) = none :=
    (prune_result h.un.wk Function.injective_id ∅).absent _ h.1.1.2
  have e : (FPT.wk (1::x) B p).concl (1::x) = some B := by simp [FPT.concl, addRoot]
  simp only [ε, excise, prune, pull_empty, Part.rebuild, e, Option.getD_some]
  erw [a1]
  simp only [↓reduceIte]
  rfl

lemma ε_o3c (h : FGood (.un (.or₀ B) x (.wk (0::x) A p))) :
    ε (.un (.or₀ B) x (.wk (0::x) A p)) = ε (.wk x (.disj A B) p) := by
  have a0 : (prune p _root_.id ∅).concl (0::x) = none :=
    (prune_result h.un.wk Function.injective_id ∅).absent _ h.1.1.2
  simp only [ε, excise, prune, pull_empty, Part.rebuild]
  erw [a0]
  simp only [↓reduceIte]
  rfl


theorem Garbage.ε_eq {l r : FPT} (g : Garbage l r) (h : FGood l) : ε l = ε r := by
  cases g with
  | wun b => exact ε_wun b
  | o3a => exact ε_o3a h
  | o3b => exact ε_o3b h
  | o3c => exact ε_o3c h

theorem propositionG {l r : FPT} (g : Garbage l r) (h : FGood l) : gc l = gc r :=
  gc_eq_of (g.law h).2.1.symm (g.ε_eq h)

end PWS.LKStar.Units.Structural.Weak.Full
end

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Weak.Full

open PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm PWS.LKStar.Units.Structural.MixFree
open PWS.LKStar.MixFree (PathIn)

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
  | eTop {p q : Addr} (h : FGood (.ident p q .top)) :
      ExcRoot (.ident p q .top) (.wk q .bot (.one p))
  | eBot {p q : Addr} (h : FGood (.ident p q .bot)) :
      ExcRoot (.ident p q .bot) (.wk p .bot (.one q))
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
  | eTop h | eBot h | eConj h | eDisj h => exact h
  | d h _ => exact h
  | gc h _ => exact h

lemma ExcRoot.law (r : ExcRoot a b) : Law a b := by
  cases r with
  | rot m _ => exact law_rot m
  | eTop _ => exact Rule.eTop.law
  | eBot _ => exact Rule.eBot.law
  | eConj _ => exact Rule.eConj.law
  | eDisj _ => exact Rule.eDisj.law
  | d _ _ => exact Rule.d.law
  | gc h o => exact fun _ => ⟨(gc_proves h o).1, (gc_proves h o).2.1, iso_gc h o⟩

lemma ExcRoot.ordinary (r : ExcRoot a b) : a.Ordinary ∧ b.Ordinary := by
  cases r with
  | rot m o => exact ⟨o, m.ordinary o⟩
  | eTop _ | eBot _ => exact ⟨trivial,trivial⟩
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
  cases g <;> simp_all [FPT.Ordinary]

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

/-- Each normalization step in an ordinary proof factors through
rotations, expansion, distribution and garbage collection. -/
theorem NormStep.excEqF (s : NormStep a b) (oa : a.Ordinary) (ob : b.Ordinary) :
    ExcEqF a b := by
  induction s with
  | localRule m hg =>
    cases m with
    | wun c => exact (Garbage.wun c).excEqF hg oa
    | o3a => exact Garbage.o3a.excEqF hg oa
    | o3b => exact Garbage.o3b.excEqF hg oa
    | o3c => exact Garbage.o3c.excEqF hg oa
    | eTop => exact ExcEqF.root (.eTop hg)
    | eBot => exact ExcEqF.root (.eBot hg)
    | eConj => exact ExcEqF.root (.eConj hg)
    | eDisj => exact ExcEqF.root (.eDisj hg)
    | d => exact ExcEqF.root (.d hg oa)
  | perm m => exact ExcEqF.root (.rot m oa)
  | ctx C _ ih =>
    obtain ⟨oC, oa'⟩ := Context.ordinary_of_plug oa
    exact (ih oa' (Context.ordinary_of_plug ob).2).ctx C oC

theorem NWalk.excEqF (s : NWalk p q) : ExcEqF p q := by
  induction s with
  | rel _ _ e => exact e.1.excEqF e.2.1 e.2.2.1
  | refl => exact ExcEqF.refl _
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j

theorem normalize_exc (hp : FProves p Γ) (op : p.Ordinary) :
    ∃ w, WProves w Γ ∧ LaxEq p (ofW w) ∧ ExcEqF p (ofW w) := by
  obtain ⟨w,hw,j⟩ := normalizeAux p op hp.good
  have c : (ofW w).concl = Γ := j.concl.symm.trans hp.2.1
  exact ⟨w,⟨hw,by rw [← ofW_concl hw,c],hp.2.2⟩,j.inv.2.2,j.excEqF⟩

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
  obtain ⟨wp, np, lp, Ep⟩ := normalize_exc hp op
  obtain ⟨wq, nq, lq, Eq⟩ := normalize_exc hq oq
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

end PWS.LKStar.Units.Structural.Weak.Full
