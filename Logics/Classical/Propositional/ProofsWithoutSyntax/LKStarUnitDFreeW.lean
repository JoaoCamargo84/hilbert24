import ProofsWithoutSyntax.LKStarUnitDFreeRules

/-! Preservation of unit-free weakening and its collected Hughes proof. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.FromFree
open PWS.LKStar.Units.UnitFree (formula)
open PWS.LKStar.Units.Image (Annals Site Signing Matches target)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)

variable {ι : Type} {Γ Δ : LKStar.Perm.ASeq} {A B : LKStar.Formula} {x y : Addr}

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

def weak : LKStar.Weak.WPT → Weak.WPT
  | .ax x y a => .ax x y a
  | .un r x p => .un (rule r) x (weak p)
  | .wk x A p => .wk x (formula A) (weak p)
  | .mix p q => .mix (weak p) (weak q)
  | .and x p q => .and x (weak p) (weak q)

def weakWire : (p : LKStar.Weak.WPT) → (weak p).Wire ≃ p.Wire
  | .ax .. => Equiv.refl _
  | .un _ _ p | .wk _ _ p => weakWire p
  | .mix p q | .and _ p q => Equiv.sumCongr (weakWire p) (weakWire q)

theorem weak_concl [Policy] (p : LKStar.Weak.WPT) : (weak p).concl = seq p.concl := by
  induction p with
  | ax x y a => exact map_ax x y (.lit a false) (.lit a true)
  | un r x p a =>
    simp only [weak,Weak.WPT.concl,LKStar.Weak.WPT.concl,a,rule_seq,map_un]
  | mix p q a b =>
    simp only [weak,Weak.WPT.concl,LKStar.Weak.WPT.concl,a,b,map_mix]
  | and x p q a b =>
    simp only [weak,Weak.WPT.concl,LKStar.Weak.WPT.concl,a,b,map_and]
  | wk x A p a =>
    simp only [weak,Weak.WPT.concl,LKStar.Weak.WPT.concl,a,add]

theorem weak_wf [Policy] (p : LKStar.Weak.WPT) : (weak p).WF ↔ p.WF := by
  induction p with
  | ax => rfl
  | un _ _ _ i =>
    simp only [weak,Weak.WPT.WF,LKStar.Weak.WPT.WF,i,weak_concl,rule_seq]
    simp [seq]
  | wk _ _ _ i =>
    simp [weak,Weak.WPT.WF,LKStar.Weak.WPT.WF,i,weak_concl,seq]
  | mix _ _ i j =>
    simp only [weak,Weak.WPT.WF,LKStar.Weak.WPT.WF,i,j,weak_concl,disj]
  | and _ _ _ i j =>
    simp only [weak,Weak.WPT.WF,LKStar.Weak.WPT.WF,i,j,weak_concl,disj]
    simp [seq]

theorem weak_proves [Policy] {p : LKStar.Weak.WPT} (h : LKStar.Weak.WProves p Γ) :
    Weak.WProves (weak p) (seq Γ) :=
  ⟨(weak_wf _).mpr h.1,(weak_concl _).trans (congrArg seq h.2.1),incomp h.2.2⟩

theorem weak_lax (p : LKStar.Weak.WPT) (f : p.Wire → ι) :
    Weak.lax (weak p) (f ∘ weakWire p) = LKStar.Weak.lax p f := by
  induction p with
  | ax => rfl
  | wk x A p i => exact congrArg (Weak.addRoot x Graph.empty) (i f)
  | un r x p i =>
    refine (congrArg (fun m => Perm.unOp (rule r) x ((rule r).graph x m) m) (i f)).trans ?_
    cases r <;> rfl
  | mix p q i j => exact congrArg₂ Perm.mixOp (i (f ∘ Sum.inl)) (j (f ∘ Sum.inr))
  | and x p q i j =>
    exact congrArg₂ (fun a b => Perm.andOp x (Perm.andV (Graph.fork true) x a b) a b)
      (i (f ∘ Sum.inl)) (j (f ∘ Sum.inr))

theorem weak_mixes (p : LKStar.Weak.WPT) :
    MixFree.wMixes (weak p) = LKStar.MixFree.wMixes p := by
  induction p <;> simp [weak,MixFree.wMixes,LKStar.MixFree.wMixes, *]

variable [Policy] {p : LKStar.Weak.WPT}

theorem collected (p : LKStar.Weak.WPT) (f : p.Wire → ι) (S : Set Addr) :
    Weak.collected (weak p) (f ∘ weakWire p) S = LKStar.Weak.collected p f S := by
  rw [Weak.collected,weak_lax,weak_concl,hub]
  rfl

/-- Collection can be labelled in the original name space. -/
lemma gc_names (h : LKStar.Weak.WProves p Γ) :
    ∃ f : (Weak.gc (weak p)).Wire → p.Wire, Function.Injective f ∧
      Weak.lax (Weak.gc (weak p)) f = LKStar.Weak.CP p := by
  let j := id ∘ weakWire p
  have a : Function.Injective j := (weakWire p).injective
  have k := (weak_proves h).good
  obtain ⟨u,e⟩ := Weak.core_labels (weak p) j
  have r := Weak.prune_result k a ∅
  rw [e] at r
  refine ⟨u ∘ Weak.gcWire _,r.ok.2.comp (Weak.gcWire _).injective,?_⟩
  rw [(Weak.gc_spec k u).2]
  exact (r.pad k a).symm.trans (collected p id ∅)

theorem annals_weak (h : LKStar.Weak.WProves p Γ) :
    (annals (LKStar.Weak.toCombinatorialProof h)).toData.Iso
      (Weak.toCombinatorialProof (weak_proves h)).toData := by
  obtain ⟨f,i,m⟩ := gc_names h
  obtain ⟨l,_,d⟩ := LKStar.Weak.corollaryA'' h.good
  let j := weakWire (LKStar.Weak.gc p)
  have a := Weak.iso_of_lax (weak_proves h).gc.good (weak_proves h.gc).good i
    (l.injective.comp j.injective) (m.trans (d.trans (weak_lax _ l).symm))
  obtain ⟨e,b⟩ := Weak.iso_lax_eq a
  have c : Weak.lax (Weak.gc (weak p)) (e.trans j) = LKStar.Weak.Ilax (LKStar.Weak.gc p) := by
    refine Eq.trans ?_ (weak_lax _ id)
    funext z
    exact (Weak.lax_comp _ e j z).trans ((congrArg (fun g => (g z).map (Graph.rename j))
      b).trans (Weak.lax_comp _ id j z).symm)
  obtain ⟨s,v⟩ := signed h.gc (LKStar.Weak.closed_gc h.good)
  obtain ⟨t,w⟩ := Image.matched_trace (weak_proves h).gc (Weak.closed_gc (weak_proves h).good)
    (e.trans j)
  rw [c] at w
  exact Image.same_drawing v w

end PWS.LKStar.Units.Structural.FromFree
