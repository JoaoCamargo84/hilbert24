import ProofsWithoutSyntax.LKStarUnitDWideImage

/-! The narrow strong calculus is exactly G7 on derivations. The
multiset convention for truth changes no signed record or edge. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Image

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Perm (PT ASeq Addr)
open PWS.LKStar.Units.Structural.Weak (WPT WProves WGood)
open PWS.LKStar.Units.Image (Annals Site target target_here Signing Matches row
  JoinOK UnitOK Covers pairs singles shape UnitsOK)
open PWS.LKStar.Image (hit Test)
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

variable {ι κ : Type} {Γ Δ : ASeq} {X Y : Annals Γ} {t : PT} {p : WPT}
  {z : Addr} {A : Formula} {u v : Token ι} {s : Path}

namespace Narrow

local instance : Policy := narrow

def rule : Units.Perm.URule → Perm.URule
  | .or₀ B => .or₀ B
  | .or₁ A => .or₁ A
  | .or₂ => .or₂
  | .ctr => .ctr

def includePT : Units.Perm.PT → PT
  | .one x => .one x
  | .ax x y n => .ax x y n
  | .un r x t => .un (rule r) x (includePT t)
  | .and x p q => .and x (includePT p) (includePT q)
  | .mix p q => .mix (includePT p) (includePT q)

theorem onto : Function.Surjective includePT := by
  intro t
  induction t with
  | one x => exact ⟨.one x,rfl⟩
  | ax x y n => exact ⟨.ax x y n,rfl⟩
  | un r x t ih =>
    obtain ⟨t,rfl⟩ := ih
    cases r with
    | or₀ b => exact ⟨.un (.or₀ b) x t,rfl⟩
    | or₁ a => exact ⟨.un (.or₁ a) x t,rfl⟩
    | or₂ => exact ⟨.un .or₂ x t,rfl⟩
    | ctr => exact ⟨.un .ctr x t,rfl⟩
  | and x p q l r =>
    obtain ⟨p,rfl⟩ := l
    obtain ⟨q,rfl⟩ := r
    exact ⟨.and x p q,rfl⟩
  | mix p q l r =>
    obtain ⟨p,rfl⟩ := l
    obtain ⟨q,rfl⟩ := r
    exact ⟨.mix p q,rfl⟩

lemma rule_seq (r : Units.Perm.URule) (x : Addr) (Γ : ASeq) :
    (rule r).seq x Γ = r.seq x Γ := by cases r <;> rfl

theorem include_concl (t : Units.Perm.PT) : (includePT t).concl = t.concl := by
  induction t with
  | one | ax => rfl
  | un r x t ih =>
    rw [includePT,Perm.PT.concl,Units.Perm.PT.concl,ih,rule_seq]
    cases r <;> rfl
  | and x p q l r | mix p q l r =>
    rw [includePT,Perm.PT.concl,Units.Perm.PT.concl,l,r]; rfl

theorem include_wf (t : Units.Perm.PT) : (includePT t).WF ↔ t.WF := by
  induction t with
  | one | ax => rfl
  | un r x t ih => simp only [includePT,Perm.PT.WF,Units.Perm.PT.WF,ih,rule_seq,include_concl]
  | and x p q l r | mix p q l r =>
    simp only [includePT,Perm.PT.WF,Units.Perm.PT.WF,l,r,include_concl]
    rfl

theorem include_proves (t : Units.Perm.PT) :
    Perm.Proves (includePT t) Γ ↔ Units.Perm.Proves t Γ := by
  rw [Perm.Proves,Units.Perm.Proves,include_concl,include_wf]
  rfl

def wires : (t : Units.Perm.PT) → (includePT t).Wire ≃ t.Wire
  | .one _ | .ax .. => Equiv.refl _
  | .un _ _ p => wires p
  | .and _ p q | .mix p q => Equiv.sumCongr (wires p) (wires q)

theorem include_direct (t : Units.Perm.PT) (f : t.Wire → ι) :
    Perm.direct (includePT t) (f ∘ wires t) = Units.Perm.direct t f := by
  induction t with
  | one | ax => rfl
  | un r x t ih =>
    refine (congrArg (fun m => Perm.unOp (rule r) x ((rule r).graph x m) m) (ih f)).trans ?_
    cases r <;> rfl
  | mix p q l r =>
    exact congrArg₂ Perm.mixOp (l (f ∘ Sum.inl)) (r (f ∘ Sum.inr))
  | and x p q l r =>
    exact congrArg₂ (fun a b => Perm.andOp x (Perm.andV (fork true) x a b) a b)
      (l (f ∘ Sum.inl)) (r (f ∘ Sum.inr))

theorem include_realizes (t : Units.Perm.PT) :
    Wide.Realizes (includePT t) X ↔ Units.Image.Realizes t X := by
  constructor
  · rintro ⟨ι,d,f,h⟩
    let e := (wires t).symm.trans f
    have k : e ∘ wires t = (f : _ → _) := by ext; simp [e]
    refine ⟨ι,d,e,?_⟩
    rw [← include_direct,k]
    exact h
  rintro ⟨ι,d,f,h⟩
  exact ⟨ι,d,(wires t).trans f,by
    change Matches d (Perm.direct _ (f ∘ wires t))
    rw [include_direct]; exact h⟩

theorem narrow_image_iff (hi : Perm.Incomp Γ) (X : Annals Γ) :
    (∃ t, Perm.Proves t Γ ∧ Wide.Realizes t X) ↔ Covers X ∧ JoinOK X ∧ UnitOK X := by
  rw [← Units.Image.strong_image_iff hi]
  constructor
  · rintro ⟨t,h,r⟩
    obtain ⟨t,rfl⟩ := onto t
    exact ⟨t,(include_proves t).mp h,(include_realizes t).mp r⟩
  rintro ⟨t,h,r⟩
  exact ⟨_,(include_proves t).mpr h,(include_realizes t).mpr r⟩

end Narrow

variable [pol : Policy]

def Criterion (X : Annals Γ) := JoinOK X ∧ (pol.wide = false → UnitOK X)

theorem strong_image_iff (hi : Perm.Incomp Γ) (X : Annals Γ) :
    (∃ t, Perm.Proves t Γ ∧ Wide.Realizes t X) ↔ Covers X ∧ Criterion X := by
  cases pol with
  | mk w =>
    cases w
    · simpa [Criterion,narrow] using Narrow.narrow_image_iff hi X
    · simpa [Criterion,wide] using Wide.strong_image_iff hi X

def FiniteRoots (Γ : ASeq) : Prop := {z | Γ z ≠ none}.Finite

/-- Weakenings inserted above a strong proof do not change its excised core. -/
lemma prune_strong (hw : t.WF) (f : (Weak.strong t).Wire → ι) :
    ∃ j : t.Wire → ι, Weak.prune (Weak.strong t) f ∅ = .tree t j := by
  induction t with
  | one | ax =>
    exact ⟨f,by simp [Weak.strong,Weak.prune]⟩
  | un r x t ih =>
    change (Weak.strong t).Wire → ι at f
    obtain ⟨j,e⟩ := ih hw.1 f
    have a : Weak.pull ∅ r x = ∅ := by ext; simp [Weak.pull]
    have live := fun {d} (m : d ∈ r.digits) =>
      Perm.URule.input_ne_none hw.2.1 (Perm.mem_inputs.mpr ⟨d,m,rfl⟩)
    have b : (Weak.Part.tree t j).rebuild r x (Weak.strong t).concl =
        Weak.Part.tree (.un r x t) j := by
      cases r with
      | or₀ => simp [Weak.Part.rebuild,Weak.Part.concl,live (d := 0) (by simp [Perm.URule.digits]),Weak.Part.unary]
      | or₁ => simp [Weak.Part.rebuild,Weak.Part.concl,live (d := 1) (by simp [Perm.URule.digits]),Weak.Part.unary]
      | or₂ => simp [Weak.Part.rebuild,Weak.Part.concl,live (d := 0) (by simp [Perm.URule.digits]),
          live (d := 1) (by simp [Perm.URule.digits]),Weak.Part.unary]
      | ctr => simp [Weak.Part.rebuild,Weak.Part.concl,live (d := 2) (by simp [Perm.URule.digits]),
          live (d := 3) (by simp [Perm.URule.digits]),Weak.Part.unary]
    refine ⟨j,?_⟩
    change Weak.prune (.un r x (Weak.strong t)) f ∅ = _
    simp only [Weak.prune,a]
    erw [e]
    exact b
  | mix p q ih ik =>
    change (Weak.strong p).Wire ⊕ (Weak.strong q).Wire → ι at f
    obtain ⟨j,e⟩ := ih hw.1 (f ∘ Sum.inl)
    obtain ⟨k,g⟩ := ik hw.2.1 (f ∘ Sum.inr)
    refine ⟨Sum.elim j k,?_⟩
    change Weak.prune (.mix (Weak.strong p) (Weak.strong q)) f ∅ = _
    simp only [Weak.prune]
    erw [e,g]
    rfl
  | and x p q ih ik =>
    change (Weak.strong p).Wire ⊕ (Weak.strong q).Wire → ι at f
    obtain ⟨j,e⟩ := ih hw.1 (f ∘ Sum.inl)
    obtain ⟨k,g⟩ := ik hw.2.1 (f ∘ Sum.inr)
    have c (z : Addr) : Weak.force ∅ z (x ∈ (∅ : Set Addr)) = ∅ := by
      ext; simp [Weak.force]
    refine ⟨Sum.elim j k,?_⟩
    change Weak.prune (.and x (Weak.strong p) (Weak.strong q)) f ∅ = _
    simp only [Weak.prune,c]
    erw [e,g]
    simp only [Weak.Part.concl,hw.2.2.1,hw.2.2.2.1,
      ↓reduceIte,Weak.Part.pair]

lemma core_strong (hw : t.WF) : Weak.core (Weak.strong t) = t := by
  obtain ⟨j,k⟩ := prune_strong hw id
  have e := Weak.ε_core (Weak.strong t)
  rw [Weak.ε,Weak.excise,k,Weak.Part.proof] at e
  exact (Option.some.inj e).symm

lemma core_restore (Γ : ASeq) (l : List Addr) (p : WPT) :
    Weak.core (Weak.restore Γ l p) = Weak.core p := by
  induction l generalizing p with
  | nil => rfl
  | cons z l ih =>
    rw [Weak.restore,ih]
    exact Option.some.inj ((Weak.ε_core _).symm.trans (Weak.ε_core p))

lemma strong_proves (h : Perm.Proves t Γ) : WProves (Weak.strong t) Γ :=
  ⟨(Weak.strong_wf t).mpr h.1,(Weak.strong_concl t).trans h.2.1,h.2.2⟩

lemma restore_core (hi : Perm.Incomp Γ) (hf : FiniteRoots Γ)
    (hw : t.WF) (sub : ∀ z, t.concl z = none ∨ t.concl z = Γ z) :
    ∃ p, WProves p Γ ∧ Weak.core p = t := by
  classical
  let D := {z | Γ z ≠ none ∧ t.concl z = none}
  have fin : D.Finite := hf.subset (fun _ m => m.1)
  let l := fin.toFinset.toList
  have e : ∀ z, z ∈ l ↔ Γ z ≠ none ∧ (Weak.strong t).concl z = none := by
    intro z
    simp [l,D]
  obtain ⟨a,b,_⟩ := Weak.restore_spec l (Finset.nodup_toList _) ((Weak.strong_wf t).mpr hw)
    (by simpa using sub) e id
  exact ⟨_,⟨a,b,hi⟩,(core_restore Γ l _).trans (core_strong hw)⟩


end PWS.LKStar.Units.Structural.Image
