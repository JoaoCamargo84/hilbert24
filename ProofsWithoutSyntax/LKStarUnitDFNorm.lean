import ProofsWithoutSyntax.LKStarUnitDFMove

/-! # Normalization by local moves

Every ordinary full proof reaches an embedded wide W proof `ofW w` by ordinary
steps E, D, O1, O3 and the 24 rotation families. Every vertex of the path is
ordinary, has the starting Mix count and the starting lax drawing up to a
bijection of all wires (`NEdge`). Contraction of a disjunction is handled
after its premise is normalized: both copies are exposed as binary
introductions (`expose`), D is applied, and the two new contractions on the
disjuncts are normalized by recursion on the formula, the inner one first.
No global normalization or garbage-collection edge is used.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Weak.Full

open PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm PWS.LKStar.Units.Structural.MixFree
open PWS.LKStar.MixFree (PathIn)

variable {Γ : ASeq} {p q t u v a b : FPT} {x y z : Addr} {A B D E F : Formula} {r : URule}

/-! ## Equality of lax drawings up to a bijection of all wires -/

/-- The lax drawings agree up to a bijection of all wires, including dead ones. -/
def LaxEq (p q : FPT) : Prop :=
  ∃ e : p.Wire ≃ q.Wire, ∀ (ι : Type) (f : q.Wire → ι), lax q f = lax p (f ∘ e)

lemma LaxEq.refl (p : FPT) : LaxEq p p := ⟨Equiv.refl _, fun _ _ => rfl⟩

lemma LaxEq.symm (h : LaxEq p q) : LaxEq q p := by
  obtain ⟨e, l⟩ := h
  refine ⟨e.symm, fun ι f => ?_⟩
  rw [l ι (f ∘ e.symm)]
  congr 1
  funext w
  simp

lemma LaxEq.trans (h : LaxEq p q) (k : LaxEq q t) : LaxEq p t := by
  obtain ⟨e, l⟩ := h
  obtain ⟨e', l'⟩ := k
  exact ⟨e.trans e', fun ι f => by rw [l', l]; rfl⟩

lemma PaintEq.laxEq (h : PaintEq p q) (hp : p.WF) (hq : q.WF) : LaxEq p q := by
  obtain ⟨e, l, -⟩ := h
  exact ⟨e, fun ι f => funext fun z => by rw [← snd_paint hq, ← snd_paint hp, l]⟩

lemma LaxEq.ctx (C : Context) (h : LaxEq p q) : LaxEq (C.plug p) (C.plug q) := by
  induction C with
  | hole => exact h
  | wk x A C ih =>
    obtain ⟨e, l⟩ := ih
    exact ⟨e, fun ι f => by
      change (C.plug _).Wire → ι at f
      simp only [Context.plug, lax]; rw [l]; rfl⟩
  | un r x C ih =>
    obtain ⟨e, l⟩ := ih
    exact ⟨e, fun ι f => by
      change (C.plug _).Wire → ι at f
      simp only [Context.plug, lax]; rw [l]; rfl⟩
  | mark x C ih =>
    obtain ⟨e, l⟩ := ih
    exact ⟨e, fun ι f => by
      change (C.plug _).Wire → ι at f
      simp only [Context.plug, lax]; rw [l]; rfl⟩
  | andL x C q ih =>
    obtain ⟨e, l⟩ := ih
    refine ⟨Equiv.sumCongr e (Equiv.refl _), fun ι f => ?_⟩
    change (C.plug _).Wire ⊕ q.Wire → ι at f
    simp only [Context.plug, lax]
    rw [l]
    rfl
  | andR x q C ih =>
    obtain ⟨e, l⟩ := ih
    refine ⟨Equiv.sumCongr (Equiv.refl _) e, fun ι f => ?_⟩
    change q.Wire ⊕ (C.plug _).Wire → ι at f
    simp only [Context.plug, lax]
    rw [l]
    rfl
  | mixL C q ih =>
    obtain ⟨e, l⟩ := ih
    refine ⟨Equiv.sumCongr e (Equiv.refl _), fun ι f => ?_⟩
    change (C.plug _).Wire ⊕ q.Wire → ι at f
    simp only [Context.plug, lax]
    rw [l]
    rfl
  | mixR q C ih =>
    obtain ⟨e, l⟩ := ih
    refine ⟨Equiv.sumCongr (Equiv.refl _) e, fun ι f => ?_⟩
    change q.Wire ⊕ (C.plug _).Wire → ι at f
    simp only [Context.plug, lax]
    rw [l]
    rfl

/-! ## Ordinary contexts and the normalization edges -/

def Context.Ordinary : Context → Prop
  | .hole => True
  | .wk _ _ C | .un _ _ C => C.Ordinary
  | .andL _ C q | .mixL C q => C.Ordinary ∧ q.Ordinary
  | .andR _ p C | .mixR p C => p.Ordinary ∧ C.Ordinary
  | .mark .. => False

lemma Context.ordinary_plug {C : Context} (o : C.Ordinary) :
    (C.plug p).Ordinary ↔ p.Ordinary := by
  induction C with
  | hole => rfl
  | wk _ _ _ ih | un _ _ _ ih => exact ih o
  | andL _ _ _ ih | mixL _ _ ih => simp only [Context.plug, FPT.Ordinary, ih o.1, o.2, and_true]
  | andR _ _ _ ih | mixR _ _ ih => simp only [Context.plug, FPT.Ordinary, ih o.2, o.1, true_and]
  | mark => exact o.elim

@[simp] lemma ordinary_readdress (σ : Addr → Addr) (p : FPT) :
    (p.readdress σ).Ordinary ↔ p.Ordinary := by
  induction p <;> simp [FPT.readdress, FPT.Ordinary, *]

lemma Rotation.ordinary (m : Rotation p q) (o : p.Ordinary) : q.Ordinary := by
  cases m <;> simp_all [FPT.Ordinary, ordinary_readdress]

lemma Rotation.mixes (m : Rotation p q) : fMixes p = fMixes q := by
  cases m <;> simp only [fMixes, fMixes_readdress] <;> omega

/-- Only these redexes are used to normalize an ordinary proof.
The weakening conversions below will factor through direct excision. -/
inductive NormRule : FPT → FPT → Prop where
  | wun {x : Addr} {y : Addr} {A : Formula} {r : URule} {p : FPT} (b : y ∉ Inputs r x) :
      NormRule (.un r x (.wk y A p)) (.wk y A (.un r x p))
  | o3a {x : Addr} {A : Formula} {p : FPT} :
      NormRule (.un .or₂ x (.wk (0::x) A p)) (.un (.or₁ A) x p)
  | o3b {x : Addr} {B : Formula} {p : FPT} :
      NormRule (.un .or₂ x (.wk (1::x) B p)) (.un (.or₀ B) x p)
  | o3c {x : Addr} {A : Formula} {B : Formula} {p : FPT} :
      NormRule (.un (.or₀ B) x (.wk (0::x) A p)) (.wk x (.disj A B) p)
  | eTop {p q : Addr} : NormRule (.ident p q .top) (.wk q .bot (.one p))
  | eBot {p q : Addr} : NormRule (.ident p q .bot) (.wk p .bot (.one q))
  | eConj {p q : Addr} {A B : Formula} :
      NormRule (.ident p q (.conj A B))
        (.un .or₂ q (.and p (idt (0::p) (0::q) A) (idt (1::p) (1::q) B)))
  | eDisj {p q : Addr} {A B : Formula} :
      NormRule (.ident p q (.disj A B))
        (.un .or₂ p (.and q (idt (0::p) (0::q) A) (idt (1::p) (1::q) B)))
  | d {x : Addr} {ρ : FPT} :
      NormRule (.un .ctr x (.un .or₂ (2::x) (.un .or₂ (3::x) ρ)))
        (.un .or₂ x (.un .ctr (0::x) (.un .ctr (1::x) (ρ.readdress (dMap x)))))


lemma NormRule.rule (r : NormRule p q) : Rule p q := by
  cases r with
  | wun b => exact .wun b
  | o3a => exact .o3a
  | o3b => exact .o3b
  | o3c => exact .o3c
  | eTop => exact .eTop
  | eBot => exact .eBot
  | eConj => exact .eConj
  | eDisj => exact .eDisj
  | d => exact .d

inductive NormStep : FPT → FPT → Prop where
  | localRule {a b : FPT} : NormRule a b → FGood a → NormStep a b
  | perm {a b : FPT} : Rotation a b → NormStep a b
  | ctx {a b : FPT} (C : Context) : NormStep a b → NormStep (C.plug a) (C.plug b)

lemma NormStep.step (e : NormStep p q) : Step p q := by
  induction e with
  | localRule r h => exact .localRule r.rule h
  | perm r => exact .perm r
  | ctx C _ i => exact .ctx C i

/-- A normalization edge: an ordinary step with the same Mix count and the same
lax drawing up to a bijection of all wires. -/
def NEdge (a b : FPT) : Prop :=
  NormStep a b ∧ a.Ordinary ∧ b.Ordinary ∧ fMixes a = fMixes b ∧ LaxEq a b

def NWalk : FPT → FPT → Prop := Relation.EqvGen NEdge

namespace NWalk

lemma refl (p : FPT) : NWalk p p := Relation.EqvGen.refl _
lemma symm (e : NWalk p q) : NWalk q p := Relation.EqvGen.symm _ _ e
lemma trans (e : NWalk p q) (d : NWalk q t) : NWalk p t := Relation.EqvGen.trans _ _ _ e d

lemma sound (e : NWalk p q) : MarkedEq p q := by
  induction e with
  | rel _ _ h => exact MarkedEq.one h.1.step
  | refl => exact MarkedEq.refl _
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j

lemma good (e : NWalk p q) (h : FGood p) : FGood q := e.sound.good h
lemma concl (e : NWalk p q) : p.concl = q.concl := e.sound.structural.2

/-- The invariants along a normalization path. -/
lemma inv (e : NWalk p q) : (p.Ordinary ↔ q.Ordinary) ∧ fMixes p = fMixes q ∧ LaxEq p q := by
  induction e with
  | rel _ _ h => exact ⟨iff_of_true h.2.1 h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  | refl => exact ⟨Iff.rfl, rfl, LaxEq.refl _⟩
  | symm _ _ _ i => exact ⟨i.1.symm, i.2.1.symm, i.2.2.symm⟩
  | trans _ _ _ _ _ i j => exact ⟨i.1.trans j.1, i.2.1.trans j.2.1, i.2.2.trans j.2.2⟩

lemma ctx {C : Context} (o : C.Ordinary) (e : NWalk p q) : NWalk (C.plug p) (C.plug q) := by
  induction e with
  | rel a b h =>
    refine .rel _ _ ⟨.ctx C h.1, (C.ordinary_plug o).mpr h.2.1, (C.ordinary_plug o).mpr h.2.2.1,
      ?_, h.2.2.2.2.ctx C⟩
    rw [C.mixes (p := a), C.mixes (p := b), h.2.2.2.1]
  | refl => exact refl _
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j

lemma plaw (m : NormRule p q) (l : PLaw p q) (h : FGood p) (op : p.Ordinary) (oq : q.Ordinary)
    (c : fMixes p = fMixes q) : NWalk p q :=
  .rel _ _ ⟨.localRule m h, op, oq, c, (l h).2.laxEq h.1 (l h).1⟩

lemma rot (m : Rotation p q) (op : p.Ordinary) : NWalk p q :=
  .rel _ _ ⟨.perm m, op, m.ordinary op, m.mixes, m.sound.2.2.laxEq m.sound.1.1 m.sound.2.1⟩

lemma wk (e : NWalk p q) : NWalk (.wk x A p) (.wk x A q) := e.ctx (C := .wk x A .hole) trivial
lemma un (e : NWalk p q) : NWalk (.un r x p) (.un r x q) := e.ctx (C := .un r x .hole) trivial
lemma andL (o : t.Ordinary) (e : NWalk p q) : NWalk (.and x p t) (.and x q t) :=
  e.ctx (C := .andL x .hole t) ⟨trivial, o⟩
lemma andR (o : t.Ordinary) (e : NWalk p q) : NWalk (.and x t p) (.and x t q) :=
  e.ctx (C := .andR x t .hole) ⟨o, trivial⟩
lemma mixL (o : t.Ordinary) (e : NWalk p q) : NWalk (.mix p t) (.mix q t) :=
  e.ctx (C := .mixL .hole t) ⟨trivial, o⟩
lemma mixR (o : t.Ordinary) (e : NWalk p q) : NWalk (.mix t p) (.mix t q) :=
  e.ctx (C := .mixR t .hole) ⟨o, trivial⟩

end NWalk

/-! ## Embedded LK*W proofs -/

@[simp] lemma ofW_ax (p q : Addr) (n : ℕ) : ofW (.ax p q n) = .ax p q n := rfl
@[simp] lemma ofW_un (r : URule) (x : Addr) (w : WPT) : ofW (.un r x w) = .un r x (ofW w) := rfl
@[simp] lemma ofW_and (x : Addr) (w v : WPT) : ofW (.and x w v) = .and x (ofW w) (ofW v) := rfl
@[simp] lemma ofW_mix (w v : WPT) : ofW (.mix w v) = .mix (ofW w) (ofW v) := rfl
@[simp] lemma ofW_wk (x : Addr) (A : Formula) (w : WPT) : ofW (.wk x A w) = .wk x A (ofW w) := rfl

lemma ofW_ordinary (w : WPT) : (ofW w).Ordinary := ofM_embed_ordinary w

lemma ofW_concl {w : WPT} (h : w.WF) : (ofW w).concl = w.concl := by
  rw [ofW, ofM_concl ((Marked.embed_wf w).mpr h), Marked.embed_concl]

lemma ofW_wf {w : WPT} (h : w.WF) : (ofW w).WF := ofM_wf ((Marked.embed_wf w).mpr h)

lemma ofW_good {w : WPT} (h : WGood w) : FGood (ofW w) :=
  ofM_good ((Marked.embed_good w).mpr h)

lemma ofW_readdress (σ : Addr → Addr) (w : WPT) : ofW (w.readdress σ) = (ofW w).readdress σ := by
  rw [ofW, Marked.embed_readdress, ofM_readdress]; rfl

lemma ofW_principals {w : WPT} {y : Addr} (h : w.Principals y) : (ofW w).Principals y := by
  induction w with
  | one | ax => exact h.elim
  | un _ _ _ ih => exact h.imp _root_.id ih
  | and _ _ _ i j => exact h.imp _root_.id (Or.imp i j)
  | mix _ _ i j => exact h.imp i j
  | wk _ _ _ ih => exact ih h

lemma seq_of_fseq {r : URule} {x : Addr} {Γ : ASeq} (h : r.fseq x Γ ≠ none)
    (c : r = .ctr → ∀ F, Γ (2::x) = some F → contractible F = true) : r.seq x Γ ≠ none := by
  cases r with
  | or₀ | or₁ | or₂ => exact h
  | ctr =>
    obtain ⟨F, a, b⟩ := fctr_seq_ne_none h
    rw [ctr_seq_eq a b (c rfl F a)]
    simp

/-! Rebuilding the old well-formedness at a single node. -/

lemma wf_un {w : WPT} (hw : w.WF) (h : (ofW (.un r x w)).WF)
    (c : r = .ctr → ∀ F, w.concl (2::x) = some F → contractible F = true) :
    (WPT.un r x w).WF := by
  obtain ⟨-, s, n⟩ := h
  have k : (ofM (Marked.embed w)).concl = w.concl := ofW_concl hw
  rw [k] at s n
  exact ⟨hw, seq_of_fseq s c, n⟩

lemma wf_wk {w : WPT} (hw : w.WF) (h : (ofW (.wk x A w)).WF) : (WPT.wk x A w).WF := by
  obtain ⟨-, n⟩ := h
  have k : (ofM (Marked.embed w)).concl = w.concl := ofW_concl hw
  rw [k] at n
  exact ⟨hw, n⟩

lemma wf_and {w v : WPT} (hw : w.WF) (hv : v.WF) (h : (ofW (.and x w v)).WF) :
    (WPT.and x w v).WF := by
  obtain ⟨-, -, a, b, c, d, e⟩ := h
  have k : (ofM (Marked.embed w)).concl = w.concl := ofW_concl hw
  have k' : (ofM (Marked.embed v)).concl = v.concl := ofW_concl hv
  rw [k] at a c e
  rw [k'] at b d e
  exact ⟨hw, hv, a, b, c, d, e⟩

lemma wf_mix {w v : WPT} (hw : w.WF) (hv : v.WF) (h : (ofW (.mix w v)).WF) :
    (WPT.mix w v).WF := by
  obtain ⟨-, -, e⟩ := h
  have k : (ofM (Marked.embed w)).concl = w.concl := ofW_concl hw
  have k' : (ofM (Marked.embed v)).concl = v.concl := ofW_concl hv
  rw [k, k'] at e
  exact ⟨hw, hv, e⟩

/-! ## Reverse O1 and O3 edges -/

lemma deeper {x y z : Addr} (e : Indep x y) (a : x <:+ z) : Indep z y := by
  refine ⟨fun h => e.1 (a.trans h), fun h => ?_⟩
  exact (List.suffix_or_suffix_of_suffix a h).elim e.1 e.2

def Apart (x : Addr) (Γ : ASeq) : Prop := ∀ y, Γ y ≠ none → Indep x y

lemma apart_none (a : Apart x Γ) : Γ x = none := by
  by_contra n
  exact (a x n).ne rfl

lemma roots_indep (h : Incomp Γ) (a : Γ x ≠ none) (b : Γ y ≠ none) (n : x ≠ y) :
    Indep x y := ⟨fun e => n (h x y a b e), fun e => n (h y x b a e).symm⟩

lemma FGood.wk_self (_h : FGood (.wk x A p)) : (FPT.wk x A p).concl x ≠ none := by
  simp [FPT.concl, addRoot]

lemma FGood.apart (h : FGood (.wk x A p)) : Apart x p.concl := by
  intro y b
  have n : y ≠ x := by rintro rfl; exact b h.1.2
  exact roots_indep h.2 h.wk_self (by simp [FPT.concl,addRoot,n,b]) n.symm

lemma FGood.build (h : FGood p) (w : q.WF) (e : q.concl = p.concl) : FGood q :=
  ⟨w, e.symm ▸ h.2⟩

lemma fillR (h : FGood (.un (.or₀ B) x p)) (o : p.Ordinary) :
    NWalk (.un (.or₀ B) x p) (.un .or₂ x (.wk (1::x) B p)) := by
  have b := h.child_none h.un_seq 1
  simp [FPT.concl,unOp,URule.digits] at b
  obtain ⟨A,k⟩ := Option.ne_none_iff_exists'.mp
    (URule.finput_ne_none h.1.2.1 (z:=0::x) (by simp [URule.digits]))
  apply NWalk.symm
  refine NWalk.plaw .o3b plaw_o3b (h.build ⟨⟨h.un.1,b⟩,by simp [URule.fseq,FPT.concl,addRoot,k],
    by simp [FPT.concl,addRoot,h.1.2.2]⟩ ?_) o o rfl
  funext y
  by_cases e : y = 1::x
  · simp [FPT.concl,e,b,unOp,URule.digits]
  simp [FPT.concl,addRoot,URule.fseq,unOp,URule.digits,e,k]

lemma fillL (h : FGood (.un (.or₁ A) x p)) (o : p.Ordinary) :
    NWalk (.un (.or₁ A) x p) (.un .or₂ x (.wk (0::x) A p)) := by
  have b := h.child_none h.un_seq 0
  simp [FPT.concl,unOp,URule.digits] at b
  obtain ⟨B,k⟩ := Option.ne_none_iff_exists'.mp
    (URule.finput_ne_none h.1.2.1 (z:=1::x) (by simp [URule.digits]))
  apply NWalk.symm
  refine NWalk.plaw .o3a plaw_o3a (h.build ⟨⟨h.un.1,b⟩,by simp [URule.fseq,FPT.concl,addRoot,k],
    by simp [FPT.concl,addRoot,h.1.2.2]⟩ ?_) o o rfl
  funext y
  by_cases e : y = 0::x
  · simp [FPT.concl,e,b,unOp,URule.digits]
  simp [FPT.concl,addRoot,URule.fseq,unOp,URule.digits,e,k]

lemma fillBoth (h : FGood (.wk x (.disj A B) p)) (o : p.Ordinary) :
    NWalk (.wk x (.disj A B) p) (.un .or₂ x (.wk (1::x) B (.wk (0::x) A p))) := by
  have n := apart_none (fun y m => deeper (h.apart y m) (List.suffix_cons 0 _))
  have w : FGood (.un (.or₀ B) x (.wk (0::x) A p)) := by
    refine h.build ⟨⟨h.wk.1,n⟩,by simp [URule.fseq,FPT.concl,addRoot],
      by simp [FPT.concl,addRoot,h.1.2]⟩ ?_
    funext y
    by_cases e : y = 0::x
    · simp [FPT.concl,e,addRoot,unOp,URule.digits,n]
    simp [FPT.concl,addRoot,URule.fseq,unOp,URule.digits,e]
  exact (NWalk.plaw .o3c plaw_o3c w o o rfl).symm.trans (fillR w o)

lemma intoUn (h : FGood (.wk y A (.un r x p))) (d : Indep y x) (o : p.Ordinary) :
    NWalk (.wk y A (.un r x p)) (.un r x (.wk y A p)) := by
  have n := h.1.2
  simp only [FPT.concl,unOp_of_ne _ _ d.ne (d.not_mem_inputs r)] at n
  have c := r.fseq_congr (x:=x) (Γ:=(FPT.wk y A p).concl) (Γ':=p.concl)
    (fun i _ => by simp [FPT.concl,addRoot,(d.ne_cons i).symm])
  apply NWalk.symm
  refine NWalk.plaw (.wun (d.not_mem_inputs r)) (plaw_wun (d.not_mem_inputs r)) ?_ o o rfl
  refine h.build ⟨⟨h.wk.1.1,n⟩,by rw [c]; exact h.wk.1.2.1,
    by simp [FPT.concl,addRoot,d.ne.symm,h.wk.1.2.2]⟩ ?_
  funext z
  simp only [FPT.concl] at c ⊢
  rw [c]
  by_cases k : z = y
  · subst z; rw [unOp_of_ne _ _ d.ne (d.not_mem_inputs r)]; simp [addRoot]
  simp [addRoot,unOp,k]

/-! ## Exposing a disjunction of an LK*W proof -/

lemma wconcl_live {w : WPT} {y : Addr} {F : Formula} (e : w.concl y = some F) : w.concl y ≠ none := by
  rw [e]; simp

/-- Expose a disjunction of an embedded LK*W proof as its last rule, a binary
introduction, by rotations, inverse O3 and inverse O1. -/
theorem expose {w : WPT} (hw : WGood w) {y : Addr} (e : w.concl y = some (.disj A B)) :
    ∃ v : WPT, v.WF ∧ NWalk (ofW w) (ofW (.un .or₂ y v)) := by
  induction w with
  | one p =>
    simp only [WPT.concl,oneOp] at e
    split at e <;> cases e
  | ax p q n =>
    simp only [WPT.concl, axOp] at e
    split_ifs at e <;> cases e
  | wk z D a ih =>
    have h := ofW_good hw
    by_cases d : y = z
    · subst d
      have : D = .disj A B := by simpa [WPT.concl, addRoot] using e
      subst this
      have k := fillBoth h (ofW_ordinary a)
      have g := k.good h
      exact ⟨.wk (1::y) B (.wk (0::y) A a), wf_wk (wf_wk hw.wk.1 g.un.wk.1) g.un.1, k⟩
    have f : a.concl y = some (.disj A B) := by simpa [WPT.concl, addRoot, d] using e
    obtain ⟨v, wv, j⟩ := ih hw.wk f
    have r : NWalk (ofW (.wk z D a)) (.wk z D (.un .or₂ y (ofW v))) := j.wk
    have g := r.good h
    have l : Indep z y := roots_indep hw.2 (by simp [WPT.concl, addRoot])
      (by simp [WPT.concl, addRoot, d, f]) (Ne.symm d)
    have k := intoUn g l (ofW_ordinary v)
    exact ⟨.wk z D v, wf_wk wv (k.good g).un.1, r.trans k⟩
  | un s z a ih =>
    have h := ofW_good hw
    by_cases d : y = z
    · subst d
      cases s with
      | or₀ D =>
        have k := fillR h (ofW_ordinary a)
        exact ⟨.wk (1::y) D a, wf_wk hw.un.1 (k.good h).un.1, k⟩
      | or₁ D =>
        have k := fillL h (ofW_ordinary a)
        exact ⟨.wk (0::y) D a, wf_wk hw.un.1 (k.good h).un.1, k⟩
      | or₂ => exact ⟨a, hw.un.1, NWalk.refl _⟩
      | ctr =>
        obtain ⟨F, a2, a3, c⟩ := ctr_seq_ne_none hw.1.2.1
        have : F = .disj A B := by
          simp only [WPT.concl, unOp_self, ctr_seq_eq a2 a3 c] at e
          exact Option.some.inj e
        subst this
        cases c
    have l : Indep z y := roots_indep hw.2 (WGood.un_seq hw) (wconcl_live e) (Ne.symm d)
    have f : a.concl y = some (.disj A B) := by
      simpa only [WPT.concl, unOp_of_ne _ _ d (l.symm.not_mem_inputs s)] using e
    obtain ⟨v, wv, j⟩ := ih hw.un f
    have r : NWalk (ofW (.un s z a)) (.un s z (.un .or₂ y (ofW v))) := j.un
    have g := r.good h
    have k := NWalk.rot (.uu l g) (by simp [FPT.Ordinary, ofW_ordinary])
    refine ⟨.un s z v, wf_un wv (k.good g).un.1 ?_, r.trans k⟩
    rintro rfl F hF
    obtain ⟨F', a2, a3, c⟩ := ctr_seq_ne_none hw.1.2.1
    have q := congrFun j.concl (2::z)
    rw [ofW_concl hw.un.1, a2, ofW_un, FPT.concl,
      unOp_of_ne _ _ (l.cons_ne 2) (l.cons_not_mem_inputs 2), ofW_concl wv, hF] at q
    cases Option.some.inj q
    exact c
  | and z a b ia ib =>
    have h := ofW_good hw
    have d : y ≠ z := by
      rintro rfl
      simp only [WPT.concl, andOp_self, andSeq, andV] at e
      split at e <;> cases e
    have l : Indep z y := roots_indep hw.2 (WGood.and_self hw) (wconcl_live e) (Ne.symm d)
    have f : (a.concl y).or (b.concl y) = some (.disj A B) := by
      rw [← e]; simp only [WPT.concl]
      exact (andOp_of_ne _ _ _ d (l.symm.ne_cons 0) (l.symm.ne_cons 1)).symm
    rcases hw.1.2.2.2.2.2.2 y with u | u
    · rw [u, Option.none_or] at f
      obtain ⟨v, wv, j⟩ := ib hw.and.2 f
      have r : NWalk (ofW (.and z a b)) (.and z (ofW a) (.un .or₂ y (ofW v))) :=
        j.andR (ofW_ordinary a)
      have g := r.good h
      have k := NWalk.rot (.andR l g) (by simp [FPT.Ordinary, ofW_ordinary])
      exact ⟨.and z a v, wf_and hw.and.1.1 wv (k.good g).un.1, r.trans k⟩
    · rw [u, Option.or_none] at f
      obtain ⟨v, wv, j⟩ := ia hw.and.1 f
      have r : NWalk (ofW (.and z a b)) (.and z (.un .or₂ y (ofW v)) (ofW b)) :=
        j.andL (ofW_ordinary b)
      have g := r.good h
      have k := NWalk.rot (.andL l g) (by simp [FPT.Ordinary, ofW_ordinary])
      exact ⟨.and z v b, wf_and wv hw.and.2.1 (k.good g).un.1, r.trans k⟩
  | mix a b ia ib =>
    have h := ofW_good hw
    have f : (a.concl y).or (b.concl y) = some (.disj A B) := e
    rcases hw.1.2.2 y with u | u
    · rw [u, Option.none_or] at f
      obtain ⟨v, wv, j⟩ := ib hw.mix.2 f
      have r : NWalk (ofW (.mix a b)) (.mix (ofW a) (.un .or₂ y (ofW v))) :=
        j.mixR (ofW_ordinary a)
      have g := r.good h
      have k := NWalk.rot (.mixR g) (by simp [FPT.Ordinary, ofW_ordinary])
      exact ⟨.mix a v, wf_mix hw.mix.1.1 wv (k.good g).un.1, r.trans k⟩
    · rw [u, Option.or_none] at f
      obtain ⟨v, wv, j⟩ := ia hw.mix.1 f
      have r : NWalk (ofW (.mix a b)) (.mix (.un .or₂ y (ofW v)) (ofW b)) :=
        j.mixL (ofW_ordinary b)
      have g := r.good h
      have k := NWalk.rot (.mixL g) (by simp [FPT.Ordinary, ofW_ordinary])
      exact ⟨.mix v b, wf_mix wv hw.mix.2.1 (k.good g).un.1, r.trans k⟩

/-! ## Contraction of a disjunction -/

lemma wgood_of {w : WPT} (hw : w.WF) (h : FGood (ofW w)) : WGood w :=
  ⟨hw, by rw [← ofW_concl hw]; exact h.2⟩

lemma DRedex.of_formula {x : Addr} {ρ : FPT}
    (h : FGood (.un .ctr x (.un .or₂ (2::x) (.un .or₂ (3::x) ρ))))
    (e : (FPT.un .or₂ (2::x) (.un .or₂ (3::x) ρ)).concl (2::x) = some (.disj A B)) :
    DRedex x ρ A B := by
  obtain ⟨A', B', D⟩ := h.dRedex
  have m (v : Addr) (h1 : v ≠ 3::x) (h2 : v ≠ 0::3::x) (h3 : v ≠ 1::3::x) :
      (FPT.un .or₂ (3::x) ρ).concl v = ρ.concl v :=
    unOp_of_ne _ _ h1 (by simp [URule.digits, h2, h3])
  rw [FPT.concl, unOp_self] at e
  obtain ⟨A₁, B₁, a, b, k⟩ := or2_fseq_some e
  rw [m _ (by simp) (by simp) (by simp), D.c02] at a
  rw [m _ (by simp) (by simp) (by simp), D.c12] at b
  cases Option.some.inj a
  cases Option.some.inj b
  obtain ⟨rfl, rfl⟩ := Formula.disj.inj k
  exact D

/-- Normalize a contraction whose premise is an embedded LK*W proof. For a
disjunction, expose both copies, apply D, and recurse on the two disjuncts,
the inner contraction first. -/
theorem normCtr : ∀ (F : Formula) {x : Addr} {w : WPT}, w.WF → FGood (.un .ctr x (ofW w)) →
    w.concl (2::x) = some F → ∃ w' : WPT, w'.WF ∧ NWalk (.un .ctr x (ofW w)) (ofW w')
  | .top, x, w, hw, hg, e | .bot, x, w, hw, hg, e
  | .lit a b, x, w, hw, hg, e =>
    ⟨.un .ctr x w, wf_un hw hg.1 (fun _ F k => by rw [e] at k; cases k; rfl), NWalk.refl _⟩
  | .conj A B, x, w, hw, hg, e =>
    ⟨.un .ctr x w, wf_un hw hg.1 (fun _ F k => by rw [e] at k; cases k; rfl), NWalk.refl _⟩
  | .disj A B, x, w, hw, hg, e => by
    obtain ⟨F, a2, a3⟩ := fctr_seq_ne_none hg.1.2.1
    rw [ofW_concl hw] at a2 a3
    rw [e] at a2
    cases a2
    obtain ⟨v₁, w₁, j₁⟩ := expose (wgood_of hw hg.un) e
    have J₁ : NWalk (.un .ctr x (ofW w)) (.un .ctr x (.un .or₂ (2::x) (ofW v₁))) := j₁.un
    have g₁ := J₁.good hg
    have c₃ : v₁.concl (3::x) = some (.disj A B) := by
      have q := congrFun j₁.concl (3::x)
      rw [ofW_concl hw, a3, ofW_un, FPT.concl, unOp_of_ne _ _ (by simp) (by simp [URule.digits]),
        ofW_concl w₁] at q
      exact q.symm
    obtain ⟨v₂, w₂, j₂⟩ := expose (wgood_of w₁ g₁.un.un) c₃
    have J₂ : NWalk (.un .ctr x (.un .or₂ (2::x) (ofW v₁)))
        (.un .ctr x (.un .or₂ (2::x) (.un .or₂ (3::x) (ofW v₂)))) := j₂.un.un
    have g₂ := J₂.good g₁
    have e₂ : (FPT.un .or₂ (2::x) (.un .or₂ (3::x) (ofW v₂))).concl (2::x) =
        some (.disj A B) := by
      have q : (FPT.un .or₂ (2::x) (ofW v₁)).concl (2::x) = some (.disj A B) := by
        rw [← ofW_un, ← j₁.concl, ofW_concl hw, e]
      rw [FPT.concl, unOp_self] at q ⊢
      rwa [← ofW_un, ← j₂.concl]
    have D := DRedex.of_formula g₂ e₂
    have K : NWalk (.un .ctr x (.un .or₂ (2::x) (.un .or₂ (3::x) (ofW v₂))))
        (.un .or₂ x (.un .ctr (0::x) (.un .ctr (1::x) ((ofW v₂).readdress (dMap x))))) :=
      NWalk.plaw .d plaw_d g₂ (by simp [FPT.Ordinary, ofW_ordinary])
        (by simp [FPT.Ordinary, ofW_ordinary]) (by simp [fMixes])
    rw [← ofW_readdress] at K
    have g₃ := K.good g₂
    have hσ : ∀ y, v₂.Principals y → ∀ d, dMap x (d :: y) = d :: dMap x y :=
      fun y m d => D.principal y (ofW_principals m) d
    have wρ : (v₂.readdress (dMap x)).WF := (Weak.wf_readdress (dMap x) v₂ hσ).mpr w₂
    have cρ (z : Addr) : (v₂.readdress (dMap x)).concl z = v₂.concl (dMap x z) :=
      Weak.concl_readdress (dMap x) v₂ hσ z
    have s20 : dMap x (2::0::x) = 0::2::x := dMap_swap x [] 2 0 rfl
    have s21 : dMap x (2::1::x) = 1::2::x := dMap_swap x [] 2 1 rfl
    have v12 : v₂.concl (1::2::x) = some B := by rw [← ofW_concl w₂]; exact D.c12
    have v02 : v₂.concl (0::2::x) = some A := by rw [← ofW_concl w₂]; exact D.c02
    obtain ⟨u₁, wu₁, k₁⟩ := normCtr B wρ g₃.un.un (by rw [cρ, s21]; exact v12)
    have K₁ : NWalk (.un .or₂ x (.un .ctr (0::x) (.un .ctr (1::x) (ofW (v₂.readdress (dMap x))))))
        (.un .or₂ x (.un .ctr (0::x) (ofW u₁))) := k₁.un.un
    have g₄ := K₁.good g₃
    have c₀ : u₁.concl (2::0::x) = some A := by
      have q := congrFun k₁.concl (2::0::x)
      rw [FPT.concl, unOp_of_ne _ _ (by simp) (by simp [URule.digits]), ofW_concl wρ, cρ, s20,
        v02, ofW_concl wu₁] at q
      exact q.symm
    obtain ⟨u₂, wu₂, k₂⟩ := normCtr A wu₁ g₄.un c₀
    have K₂ : NWalk (.un .or₂ x (.un .ctr (0::x) (ofW u₁))) (.un .or₂ x (ofW u₂)) := k₂.un
    exact ⟨.un .or₂ x u₂, wf_un wu₂ (K₂.good g₄).1 (fun h => by cases h),
      J₁.trans (J₂.trans (K.trans (K₁.trans K₂)))⟩

/-! ## Compound identities -/

lemma idt_ordinary (p q : Addr) (A : Formula) : (idt p q A).Ordinary := by
  cases A with
  | lit a b => cases b <;> trivial
  | top | bot | conj | disj => trivial

lemma idt_mixes (p q : Addr) (A : Formula) : fMixes (idt p q A) = 0 := by
  cases A with
  | lit a b => cases b <;> rfl
  | top | bot | conj | disj => rfl

/-- Expand just the identity leaves. This contains no disjunction
contraction and no Mix, including when one of the two ports is blank. -/
def eta (p q : Addr) : Formula → WPT
  | .lit a false => .ax p q a
  | .lit a true => .ax q p a
  | .top => .wk q .bot (.one p)
  | .bot => .wk p .bot (.one q)
  | .conj A B => .un .or₂ q (.and p (eta (0::p) (0::q) A) (eta (1::p) (1::q) B))
  | .disj A B => .un .or₂ p (.and q (eta (0::p) (0::q) A) (eta (1::p) (1::q) B))

/-- Normalize an identity by one layer of E per edge. -/
theorem normIdt : ∀ (A : Formula) {p q : Addr}, FGood (idt p q A) →
    (eta p q A).WF ∧ NWalk (idt p q A) (ofW (eta p q A))
  | .lit a false, p, q, h => ⟨h.1, NWalk.refl _⟩
  | .lit a true, p, q, h => ⟨h.1, NWalk.refl _⟩
  | .top, p, q, h => by
    have e : NWalk (.ident p q .top) (.wk q .bot (.one p)) :=
      NWalk.plaw .eTop plaw_eTop h trivial trivial rfl
    exact ⟨by simp [eta,WPT.WF,WPT.concl,oneOp,show q ≠ p from Ne.symm h.1.2],e⟩
  | .bot, p, q, h => by
    have e : NWalk (.ident p q .bot) (.wk p .bot (.one q)) :=
      NWalk.plaw .eBot plaw_eBot h trivial trivial rfl
    exact ⟨by simp [eta,WPT.WF,WPT.concl,oneOp,show p ≠ q from h.1.2],e⟩
  | .conj A B, p, q, h => by
    have E : NWalk (.ident p q (.conj A B))
        (.un .or₂ q (.and p (idt (0::p) (0::q) A) (idt (1::p) (1::q) B))) :=
      NWalk.plaw .eConj plaw_eConj h trivial ⟨idt_ordinary _ _ _, idt_ordinary _ _ _⟩
        (by simp [fMixes, idt_mixes])
    have g := E.good h
    let w₁ := eta (0::p) (0::q) A
    obtain ⟨hw₁, k₁⟩ := normIdt A g.un.and.1
    have K₁ := (k₁.andL (x := p) (idt_ordinary (1::p) (1::q) B)).un (r := .or₂) (x := q)
    have g₁ := K₁.good g
    obtain ⟨hw₂, k₂⟩ := normIdt B g₁.un.and.2
    have K₂ := (k₂.andR (x := p) (ofW_ordinary w₁)).un (r := .or₂) (x := q)
    have g₂ := K₂.good g₁
    exact ⟨wf_un (wf_and hw₁ hw₂ g₂.un.1) g₂.1 (fun h => by cases h),
      E.trans (K₁.trans K₂)⟩
  | .disj A B, p, q, h => by
    have E : NWalk (.ident p q (.disj A B))
        (.un .or₂ p (.and q (idt (0::p) (0::q) A) (idt (1::p) (1::q) B))) :=
      NWalk.plaw .eDisj plaw_eDisj h trivial ⟨idt_ordinary _ _ _, idt_ordinary _ _ _⟩
        (by simp [fMixes, idt_mixes])
    have g := E.good h
    let w₁ := eta (0::p) (0::q) A
    obtain ⟨hw₁, k₁⟩ := normIdt A g.un.and.1
    have K₁ := (k₁.andL (x := q) (idt_ordinary (1::p) (1::q) B)).un (r := .or₂) (x := p)
    have g₁ := K₁.good g
    obtain ⟨hw₂, k₂⟩ := normIdt B g₁.un.and.2
    have K₂ := (k₂.andR (x := q) (ofW_ordinary w₁)).un (r := .or₂) (x := p)
    have g₂ := K₂.good g₁
    exact ⟨wf_un (wf_and hw₁ hw₂ g₂.un.1) g₂.1 (fun h => by cases h),
      E.trans (K₁.trans K₂)⟩

/-! ## Normalization -/

theorem normalizeAux : ∀ (t : FPT), t.Ordinary → FGood t → ∃ w : WPT, w.WF ∧ NWalk t (ofW w)
  | .one p, _, h => ⟨.one p, h.1, NWalk.refl _⟩
  | .ax p q n, _, h => ⟨.ax p q n, h.1, NWalk.refl _⟩
  | .ident p q A, _, h => by
    have c := h.1.1
    cases A with
    | lit => exact c.elim
    | top => exact ⟨_,normIdt .top h⟩
    | bot => exact ⟨_,normIdt .bot h⟩
    | conj A B => exact ⟨_,normIdt (.conj A B) h⟩
    | disj A B => exact ⟨_,normIdt (.disj A B) h⟩
  | .un r x t, o, h => by
    obtain ⟨w, hw, j⟩ := normalizeAux t o h.un
    have J : NWalk (.un r x t) (.un r x (ofW w)) := j.un
    have g := J.good h
    cases r with
    | ctr =>
      obtain ⟨F, a2, -⟩ := fctr_seq_ne_none g.1.2.1
      rw [ofW_concl hw] at a2
      obtain ⟨w', hw', k⟩ := normCtr F hw g a2
      exact ⟨w', hw', J.trans k⟩
    | or₀ B => exact ⟨.un (.or₀ B) x w, wf_un hw g.1 (fun h => by cases h), J⟩
    | or₁ A => exact ⟨.un (.or₁ A) x w, wf_un hw g.1 (fun h => by cases h), J⟩
    | or₂ => exact ⟨.un .or₂ x w, wf_un hw g.1 (fun h => by cases h), J⟩
  | .and x t₁ t₂, o, h => by
    obtain ⟨w₁, hw₁, j₁⟩ := normalizeAux t₁ o.1 h.and.1
    have J₁ : NWalk (.and x t₁ t₂) (.and x (ofW w₁) t₂) := j₁.andL o.2
    have g₁ := J₁.good h
    obtain ⟨w₂, hw₂, j₂⟩ := normalizeAux t₂ o.2 g₁.and.2
    have J₂ : NWalk (.and x (ofW w₁) t₂) (.and x (ofW w₁) (ofW w₂)) := j₂.andR (ofW_ordinary w₁)
    exact ⟨.and x w₁ w₂, wf_and hw₁ hw₂ (J₂.good g₁).1, J₁.trans J₂⟩
  | .mix t₁ t₂, o, h => by
    obtain ⟨w₁, hw₁, j₁⟩ := normalizeAux t₁ o.1 h.mix.1
    have J₁ : NWalk (.mix t₁ t₂) (.mix (ofW w₁) t₂) := j₁.mixL o.2
    have g₁ := J₁.good h
    obtain ⟨w₂, hw₂, j₂⟩ := normalizeAux t₂ o.2 g₁.mix.2
    have J₂ : NWalk (.mix (ofW w₁) t₂) (.mix (ofW w₁) (ofW w₂)) := j₂.mixR (ofW_ordinary w₁)
    exact ⟨.mix w₁ w₂, wf_mix hw₁ hw₂ (J₂.good g₁).1, J₁.trans J₂⟩
  | .wk x A t, o, h => by
    obtain ⟨w, hw, j⟩ := normalizeAux t o h.wk
    have J : NWalk (.wk x A t) (.wk x A (ofW w)) := j.wk
    exact ⟨.wk x A w, wf_wk hw (J.good h).1, J⟩
  | .star, o, _ => o.elim
  | .mark .., o, _ => o.elim

/-- The vertices allowed on a normalization path from `p`. -/
def NormVertex (Γ : ASeq) (p v : FPT) : Prop :=
  FProves v Γ ∧ v.Ordinary ∧ fMixes v = fMixes p ∧ LaxEq p v

/-- **Lemma Nm.** Every ordinary full proof of `Γ` reaches an embedded wide W proof of
`Γ` by single contextual steps. Every vertex of the path is an ordinary proof of `Γ`
with the starting Mix count and the starting lax drawing up to a bijection of all
wires. -/
theorem normalize {p : FPT} (hp : FProves p Γ) (op : p.Ordinary) :
    ∃ w : WPT, WProves w Γ ∧ MixFree.wMixes w = fMixes p ∧ LaxEq p (ofW w) ∧
      PathIn (NormVertex Γ p) Step p (ofW w) := by
  obtain ⟨w, hw, j⟩ := normalizeAux p op hp.good
  have c : (ofW w).concl = Γ := j.concl.symm.trans hp.2.1
  obtain ⟨-, m, l⟩ := j.inv
  have path : PathIn (NormVertex Γ p) NEdge p (ofW w) := by
    refine PathIn.of_eqvGen j (fun {a b} e => ?_) ⟨hp, op, rfl, LaxEq.refl _⟩
    obtain ⟨s, oa, ob, mx, la⟩ := e
    obtain ⟨sw, sc⟩ := s.step.structural
    constructor
    · rintro ⟨⟨w1, c1, i1⟩, -, m1, l1⟩
      exact ⟨⟨sw.mp w1, sc.symm.trans c1, i1⟩, ob, mx.symm.trans m1, l1.trans la⟩
    · rintro ⟨⟨w1, c1, i1⟩, -, m1, l1⟩
      exact ⟨⟨sw.mpr w1, sc.trans c1, i1⟩, oa, mx.trans m1, l1.trans la.symm⟩
  refine ⟨w, ⟨hw, by rw [← ofW_concl hw, c], hp.2.2⟩, (fMixes_ofW w).symm.trans m.symm, l, ?_⟩
  exact path.map _root_.id (fun _ k => k) (fun e => e.1.step)

end PWS.LKStar.Units.Structural.Weak.Full
end
