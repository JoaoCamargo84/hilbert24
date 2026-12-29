import ProofsWithoutSyntax.LKStarG6MFBalance

noncomputable section
open scoped Classical

namespace PWS.LKStar.Image
open PWS.LKStar.Formula Graph
open Perm (Addr ASeq NetAt Val PT)
open Weak (WPT WProves WGood)

variable {V W ι κ : Type} {Γ : ASeq} {A B : Formula} {x y z : Addr}
  {G : SimpleGraph V} {P Q : V → Path → Prop} {D S : Set V}
  {N : NetAt ι} {t : PT} {p : WPT} {X Y : Annals Γ}

/-! ## The two-vertex condition when the target has no conjunction -/

open Perm (unOp andOp andSeq andV URule)
open Weak (addRoot)

/-- Occurrences count even in unhit branches. -/
def HasTensor : Formula → Prop
  | .lit .. => False
  | .conj .. => True
  | .disj L R => HasTensor L ∨ HasTensor R

def HasConj (Γ : ASeq) : Prop := ∃ x D, Γ x = some D ∧ HasTensor D

lemma HasConj.un {r : URule} (h : HasConj Γ) (a : r.seq x Γ ≠ none)
    (n : Γ x = none) : HasConj (unOp r x (r.seq x Γ) Γ) := by
  obtain ⟨z,A,m,w⟩ := h
  by_cases e : z ∈ r.digits.map (· :: x)
  · have lift {D} (u : r.seq x Γ = some D) (k : HasTensor D) :
        HasConj (unOp r x (r.seq x Γ) Γ) := ⟨x,D,by simp [unOp,u],k⟩
    cases r with
    | or₀ B =>
      simp [URule.digits] at e
      subst z
      exact lift (D := .disj A B) (by simp [URule.seq,m]) (Or.inl w)
    | or₁ B =>
      simp [URule.digits] at e
      subst z
      exact lift (D := .disj B A) (by simp [URule.seq,m]) (Or.inr w)
    | or₂ =>
      obtain ⟨D,l⟩ := Option.ne_none_iff_exists'.mp
        (Perm.URule.input_ne_none a (Perm.mem_inputs.mpr ⟨0,by simp [URule.digits],rfl⟩))
      obtain ⟨E,k⟩ := Option.ne_none_iff_exists'.mp
        (Perm.URule.input_ne_none a (Perm.mem_inputs.mpr ⟨1,by simp [URule.digits],rfl⟩))
      apply lift (D := .disj D E) (by simp [URule.seq,l,k])
      simp [URule.digits] at e
      rcases e with rfl|rfl
      · cases Option.some.inj (l.symm.trans m); exact Or.inl w
      · cases Option.some.inj (k.symm.trans m); exact Or.inr w
    | ctr =>
      obtain ⟨D,l,k,c⟩ := Perm.ctr_seq_ne_none a
      apply lift (D := D) (by simp [URule.seq,l,k,c])
      simp [URule.digits] at e
      rcases e with rfl|rfl
      · cases Option.some.inj (l.symm.trans m); exact w
      · cases Option.some.inj (k.symm.trans m); exact w
  have d : z ≠ x := fun eq => by subst z; rw [n] at m; cases m
  exact ⟨z,A,by simp [unOp,d,e,m],w⟩

lemma HasConj.wk (h : HasConj Γ) (n : Γ x = none) : HasConj (addRoot x A Γ) := by
  obtain ⟨z,D,m,w⟩ := h
  have d : z ≠ x := fun eq => by subst z; rw [n] at m; cases m
  exact ⟨z,D,by simp [addRoot,d,m],w⟩

lemma HasConj.and {q : WPT} (h : (WPT.and x p q).WF) :
    HasConj (WPT.and x p q).concl := by
  obtain ⟨A,a⟩ := Option.ne_none_iff_exists'.mp h.2.2.1
  obtain ⟨B,b⟩ := Option.ne_none_iff_exists'.mp h.2.2.2.1
  exact ⟨x,.conj A B,by simp [WPT.concl,andOp,andSeq,andV,a,b],trivial⟩

/-- The only possible branching rules are Mix and ∧. -/
theorem single_wire (h : p.WF) (n : ¬ HasConj p.concl) (m : MixFree.wMixes p = 0) :
    Nat.card p.Wire = 1 := by
  induction p with
  | ax => exact Nat.card_unique (α := Unit)
  | un _ _ _ ih => exact ih h.1 (fun a => n (a.un h.2.1 h.2.2)) m
  | wk _ _ _ ih => exact ih h.1 (fun a => n (a.wk h.2)) m
  | and => exact (n (.and h)).elim
  | mix => simp [MixFree.wMixes] at m

theorem two_vertices (hp : WProves p Γ) (n : ¬ HasConj Γ) (m : MixFree.wMixes p = 0)
    (i : X.toData.Iso (Weak.toCombinatorialProof hp).toData) : Nat.card X.W = 2 := by
  have one := single_wire hp.1 (fun a => n (hp.2.1 ▸ a)) m
  obtain ⟨j,_,_⟩ := Weak.corollaryA'' hp.good
  have le := Nat.card_le_card_of_injective j j.injective
  have b := weak_balance hp i
  have e : Nat.card X.W = Nat.card (Weak.gc p).Wire * 2 := by
    rw [annals_card i]
    change Nat.card ((Weak.gc p).Wire × Bool) = _
    rw [Nat.card_prod,Nat.card_eq_fintype_card (α := Bool),Fintype.card_bool]
  omega

/-- Two vertices already force a Mix-free collected proof. -/
theorem realize_two (hi : Perm.Incomp Γ) (hf : (rootsOf Γ).Finite)
    (j : JoinOK X) (v : Nat.card X.W = 2) :
    ∃ (p : WPT) (hp : WProves p Γ), MixFree.wMixes p = 0 ∧
      X.toData.Iso (Weak.toCombinatorialProof hp).toData := by
  obtain ⟨p,hp,i⟩ := (weak_image_iff hi hf X).mpr j
  have e := weak_balance hp i
  have m : MixFree.coreMixes p = 0 := by omega
  have a := (Weak.annalsIso_iff_excEq hp hp.gc).mpr (.rel _ _ (.gc hp.good))
  exact ⟨_,hp.gc,(MixFree.wMixes_gc p).trans m,iso_trans i a⟩

/-- Full normalization is used with the very witness preserving Mix. -/
theorem full_weak_mixfree (X : Annals Γ) :
    (∃ (p : Weak.Full.FPT) (hp : Weak.Full.FProves p Γ) (op : p.Ordinary),
       Weak.Full.fMixes p = 0 ∧ X.toData.Iso (Weak.Full.toCombinatorialProof hp op).toData) ↔
    (∃ (p : WPT) (hp : WProves p Γ), MixFree.wMixes p = 0 ∧
       X.toData.Iso (Weak.toCombinatorialProof hp).toData) := by
  constructor
  · rintro ⟨p,h,o,m,i⟩
    obtain ⟨w,hw,u,e,_⟩ := Weak.Full.normalize h o
    exact ⟨w,hw,u.trans m,iso_trans i (Weak.Full.toCombinatorialProof_indep h o hw e)⟩
  · rintro ⟨p,h,m,i⟩
    have hw : Weak.Full.FProves (Weak.Full.ofW p) Γ :=
      ⟨Weak.Full.ofW_wf h.1,(Weak.Full.ofW_concl h.1).trans h.2.1,h.2.2⟩
    exact ⟨_,hw,Weak.Full.ofW_ordinary p,(Weak.Full.fMixes_ofW _).trans m,iso_trans i
      (iso_symm (Weak.Full.toCombinatorialProof_indep hw (Weak.Full.ofW_ordinary _) h
        (Weak.Full.LaxEq.refl _)))⟩

theorem no_conj_weak_iff (hi : Perm.Incomp Γ) (hf : (rootsOf Γ).Finite)
    (n : ¬ HasConj Γ) (X : Annals Γ) :
    (∃ (p : WPT) (hp : WProves p Γ), MixFree.wMixes p = 0 ∧
       X.toData.Iso (Weak.toCombinatorialProof hp).toData) ↔ JoinOK X ∧ Nat.card X.W = 2 := by
  constructor
  · rintro ⟨p,h,m,i⟩
    exact ⟨(weak_image_iff hi hf X).mp ⟨p,h,i⟩,two_vertices h n m i⟩
  · exact fun ⟨j,v⟩ => realize_two hi hf j v

end PWS.LKStar.Image
