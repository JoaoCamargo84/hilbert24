import ProofsWithoutSyntax.LKStarUnitDFreeW

/-! Unit-free full LK embeds rule by rule, including compound identity.
The strip through normalization is used only to compare the output proofs. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.FromFree
open PWS.LKStar.Units.UnitFree (formula)
open PWS.LKStar.Units.Image (Annals Site Signing Matches target)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)

variable {ι : Type} {Γ Δ : LKStar.Perm.ASeq} {A B : LKStar.Formula} {x y : Addr}

open PWS.LKStar.Units.Structural.Weak.Full
open Graph

def leaves : (A : LKStar.Formula) → Leaf (formula A) ≃ LKStar.Weak.Full.Leaf A
  | .lit .. => Equiv.refl _
  | .conj A B | .disj A B => Equiv.sumCongr (leaves A) (leaves B)

lemma pos (A : LKStar.Formula) (f : LKStar.Weak.Full.Leaf A → ι) :
    idPos (formula A) (f ∘ leaves A) = LKStar.Weak.Full.idPos A f := by
  induction A with
  | lit => rfl
  | conj A B i j => exact congrArg₂ (fork true) (i (f ∘ Sum.inl)) (j (f ∘ Sum.inr))
  | disj A B i j => exact congrArg₂ (fork false) (i (f ∘ Sum.inl)) (j (f ∘ Sum.inr))

lemma neg (A : LKStar.Formula) (f : LKStar.Weak.Full.Leaf A → ι) :
    idNeg (formula A) (f ∘ leaves A) = LKStar.Weak.Full.idNeg A f := by
  induction A with
  | lit => rfl
  | conj A B i j => exact congrArg₂ (fork false) (i (f ∘ Sum.inl)) (j (f ∘ Sum.inr))
  | disj A B i j => exact congrArg₂ (fork true) (i (f ∘ Sum.inl)) (j (f ∘ Sum.inr))

def full : LKStar.Weak.Full.FPT → Weak.Full.FPT
  | .ax x y a => .ax x y a
  | .un r x p => .un (rule r) x (full p)
  | .wk x A p => .wk x (formula A) (full p)
  | .mix p q => .mix (full p) (full q)
  | .and x p q => .and x (full p) (full q)
  | .star => .star
  | .mark x p => .mark x (full p)
  | .ident x y A => .ident x y (formula A)

def fullWire : (p : LKStar.Weak.Full.FPT) → (full p).Wire ≃ p.Wire
  | .ax .. => Equiv.refl _
  | .un _ _ p | .wk _ _ p => fullWire p
  | .mix p q | .and _ p q => Equiv.sumCongr (fullWire p) (fullWire q)
  | .star => Equiv.refl _
  | .mark _ p => fullWire p
  | .ident _ _ A => leaves A

theorem full_concl (p : LKStar.Weak.Full.FPT) : (full p).concl = seq p.concl := by
  induction p with
  | ax x y a => exact map_ax x y (.lit a false) (.lit a true)
  | un r x p a =>
    simp only [full,Weak.Full.FPT.concl,LKStar.Weak.Full.FPT.concl,a,rule_fseq,map_un]
  | mix p q a b =>
    simp only [full,Weak.Full.FPT.concl,LKStar.Weak.Full.FPT.concl,a,b,map_mix]
  | and x p q a b =>
    simp only [full,Weak.Full.FPT.concl,LKStar.Weak.Full.FPT.concl,a,b,map_and]
  | wk x A p a =>
    simp only [full,Weak.Full.FPT.concl,LKStar.Weak.Full.FPT.concl,a,add]
  | star => rfl
  | mark _ _ i => exact i
  | ident x y A =>
    simp only [full,Weak.Full.FPT.concl,LKStar.Weak.Full.FPT.concl,dual,map_ax]

theorem full_wf (p : LKStar.Weak.Full.FPT) : (full p).WF ↔ p.WF := by
  induction p with
  | ax => rfl
  | star => rfl
  | ident x y A => cases A <;> rfl
  | mark _ _ i => simp [full,Weak.Full.FPT.WF,LKStar.Weak.Full.FPT.WF,i,full_concl,seq]
  | un _ _ _ i =>
    simp only [full,Weak.Full.FPT.WF,LKStar.Weak.Full.FPT.WF,i,full_concl,rule_fseq]
    simp [seq]
  | wk _ _ _ i =>
    simp [full,Weak.Full.FPT.WF,LKStar.Weak.Full.FPT.WF,i,full_concl,seq]
  | mix _ _ i j =>
    simp only [full,Weak.Full.FPT.WF,LKStar.Weak.Full.FPT.WF,i,j,full_concl,disj]
  | and _ _ _ i j =>
    simp only [full,Weak.Full.FPT.WF,LKStar.Weak.Full.FPT.WF,i,j,full_concl,disj]
    simp [seq]

theorem full_proves {p : LKStar.Weak.Full.FPT} (h : LKStar.Weak.Full.FProves p Γ) :
    Weak.Full.FProves (full p) (seq Γ) :=
  ⟨(full_wf _).mpr h.1,(full_concl _).trans (congrArg seq h.2.1),incomp h.2.2⟩

theorem full_lax (p : LKStar.Weak.Full.FPT) (f : p.Wire → ι) :
    Weak.Full.lax (full p) (f ∘ fullWire p) = LKStar.Weak.Full.lax p f := by
  induction p with
  | ax => rfl
  | star => rfl
  | ident x y A => exact congrArg₂ (Perm.axOp x y) (pos A f) (neg A f)
  | mark _ _ i => exact i f
  | wk x A p i => exact congrArg (Weak.addRoot x Graph.empty) (i f)
  | un r x p i =>
    refine (congrArg (fun m => Perm.unOp (rule r) x ((rule r).graph x m) m) (i f)).trans ?_
    cases r <;> rfl
  | mix p q i j => exact congrArg₂ Perm.mixOp (i (f ∘ Sum.inl)) (j (f ∘ Sum.inr))
  | and x p q i j =>
    exact congrArg₂ (fun a b => Perm.andOp x (Perm.andV (Graph.fork true) x a b) a b)
      (i (f ∘ Sum.inl)) (j (f ∘ Sum.inr))

theorem full_mixes (p : LKStar.Weak.Full.FPT) :
    fMixes (full p) = LKStar.Weak.Full.fMixes p := by
  induction p <;> simp [full,fMixes,LKStar.Weak.Full.fMixes, *]

theorem ordinary (p : LKStar.Weak.Full.FPT) : (full p).Ordinary ↔ p.Ordinary := by
  induction p <;> simp [full,FPT.Ordinary,LKStar.Weak.Full.FPT.Ordinary, *]

theorem ofW_eq (p : LKStar.Weak.WPT) :
    full (LKStar.Weak.Full.ofW p) = ofW (weak p) := by
  unfold LKStar.Weak.Full.ofW ofW
  induction p <;> simp [LKStar.Weak.Marked.embed,Weak.Marked.embed,LKStar.Weak.Full.ofM,ofM,
    full,weak, *]

theorem full_lax_eq {p q : LKStar.Weak.Full.FPT} (h : LKStar.Weak.Full.LaxEq p q) :
    LaxEq (full p) (full q) := by
  obtain ⟨e,h⟩ := h
  refine ⟨((fullWire p).trans e).trans (fullWire q).symm,?_⟩
  intro ι f
  let g := f ∘ (fullWire q).symm
  have a : g ∘ fullWire q = f := by ext; simp [g]
  exact (congrArg (lax (full q)) a.symm).trans
    ((full_lax q g).trans ((h ι g).trans (full_lax p (g ∘ e)).symm))

theorem annals_full {p : LKStar.Weak.Full.FPT} (h : LKStar.Weak.Full.FProves p Γ)
    (o : p.Ordinary) :
    (annals (LKStar.Weak.Full.toCombinatorialProof h o)).toData.Iso
      (Weak.Full.toCombinatorialProof (full_proves h) ((ordinary _).mpr o)).toData := by
  obtain ⟨w,a,_,e,_⟩ := LKStar.Weak.Full.normalize h o
  have l := full_lax_eq e
  rw [ofW_eq] at l
  have k := (annals_iso_iff _ _).mpr (LKStar.Weak.Full.toCombinatorialProof_indep h o a e)
  exact iso_trans k (iso_trans (annals_weak a) (iso_symm
    (Weak.Full.toCombinatorialProof_indep (full_proves h) _ (weak_proves a) l)))

end PWS.LKStar.Units.Structural.FromFree
