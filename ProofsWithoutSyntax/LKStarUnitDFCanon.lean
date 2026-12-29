import ProofsWithoutSyntax.LKStarUnitDFNorm

/-! # Hubs of full proofs and the Annals bridge

`HubIso` compares the hubs of the directly traced lax drawings over the fixed
target, exactly as `Weak.HubIso` does for LK*W. Hubs commute with bijective
renaming of wires, so the normalization of `LKStarUnitDFNorm` transfers hubs.
`toCombinatorialProof` applies `Weak.toCombinatorialProof` to a chosen wide W
normal form. Any other such normal form gives an isomorphic combinatorial
proof over the same target.
-/

noncomputable section
open scoped Classical
open PWS.LKStar.Units.Image (target Site)

namespace PWS.LKStar.Units.Structural.Weak.Full

open PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm PWS.LKStar.Units.Structural.MixFree
open PWS.LKStar.MixFree (PathIn)
open PWS.LKStar.Graph

variable {ι ι' κ κ' : Type} {Γ : ASeq} {N : Drawing ι} {M : Drawing κ} {S : Set Addr}
  {p q : FPT}

/-! ## Renaming wires in a drawing -/

/-- Rename every graph of a drawing. -/
def renameD (j : ι → κ) (N : Drawing ι) : Drawing κ := fun z => (N z).map (Graph.rename j)

lemma rename_comp (g : Graph ι) (j : ι → κ) (k : κ → κ') :
    (g.rename j).rename k = g.rename (k ∘ j) := by
  simp only [Graph.rename, Multiset.map_map]
  rfl

lemma renameD_comp (N : Drawing ι) (j : ι → κ) (k : κ → κ') :
    renameD k (renameD j N) = renameD (k ∘ j) N := by
  funext z
  simp only [renameD, Option.map_map]
  congr 1
  funext g
  exact rename_comp g j k

lemma active_rename {g : Graph ι} (j : ι → κ) : (g.rename j).Active ↔ g.Active := by
  simp only [Active, support, Graph.rename, Multiset.map_map]
  constructor
  · rintro ⟨u, m⟩
    obtain ⟨⟨v, s⟩, a, -⟩ := Multiset.mem_map.mp m
    exact ⟨v, Multiset.mem_map.mpr ⟨(v, s), a, rfl⟩⟩
  · rintro ⟨u, m⟩
    obtain ⟨⟨v, s⟩, a, rfl⟩ := Multiset.mem_map.mp m
    exact ⟨Prod.map j id v, Multiset.mem_map.mpr ⟨(v, s), a, rfl⟩⟩

lemma allowed_rename {j : ι → κ} (hj : Function.Injective j) {L : Set κ} :
    Allowed Γ (renameD j N) S L ↔ Allowed Γ N S (j ⁻¹' L) := by
  constructor
  · intro h z A g a
    have b : Slot Γ (renameD j N) z A (g.rename j) := ⟨a.1, by simp [renameD, a.2]⟩
    obtain ⟨s, t⟩ := h b
    rw [Marked.keep_rename] at s t
    exact ⟨(Marked.skew_rename_iff hj).mp s, fun c => t ((active_rename j).mpr c)⟩
  · intro h z A g a
    obtain ⟨g', e, rfl⟩ := Option.map_eq_some_iff.mp a.2
    obtain ⟨s, t⟩ := h ⟨a.1, e⟩
    rw [Marked.keep_rename]
    exact ⟨(Marked.skew_rename_iff hj).mpr s, fun c => t ((active_rename j).mp c)⟩

lemma hub_rename (e : ι ≃ κ) : Hub Γ (renameD e N) S = e '' Hub Γ N S := by
  apply Set.Subset.antisymm
  · rintro i ⟨L, a, m⟩
    have b := (allowed_rename e.injective).mp a
    refine ⟨e.symm i, b.subset_hub ?_, e.apply_symm_apply i⟩
    simpa using m
  · have a : Allowed Γ (renameD e N) S (e '' Hub Γ N S) := by
      apply (allowed_rename e.injective).mpr
      rw [Set.preimage_image_eq _ e.injective]
      exact hub_allowed _ _ _
    exact a.subset_hub

lemma cut_rename {j : ι → κ} (hj : Function.Injective j) (K : Set ι) :
    cut (renameD j N) (j '' K) = renameD j (cut N K) := by
  funext z
  simp only [cut, renameD, Option.map_map]
  congr 1
  funext g
  simp only [Function.comp_apply, Marked.keep_rename, Set.preimage_image_eq _ hj]

/-- Isomorphism of the hubs of two drawings over the same target. -/
def DIso (Γ : ASeq) (N : Drawing ι) (M : Drawing κ) : Prop :=
  ∃ j : ι → κ, Set.BijOn j (Hub Γ N ∅) (Hub Γ M ∅) ∧
    ∀ z, (cut N (Hub Γ N ∅) z).map (Graph.rename j) = cut M (Hub Γ M ∅) z

lemma DIso.renameL (e : ι ≃ ι') : DIso Γ (renameD e N) M ↔ DIso Γ N M := by
  simp only [DIso, hub_rename, cut_rename e.injective]
  constructor
  · rintro ⟨j, b, d⟩
    refine ⟨j ∘ e, b.comp (e.injective.injOn.bijOn_image), fun z => ?_⟩
    rw [← d z]
    simp only [renameD, Option.map_map]
    congr 1
    funext g
    exact (rename_comp g e j).symm
  · rintro ⟨j, b, d⟩
    refine ⟨j ∘ e.symm, ?_, fun z => ?_⟩
    · have k : Set.BijOn e.symm (e '' Hub Γ N ∅) (Hub Γ N ∅) := by
        refine ⟨?_, e.symm.injective.injOn, ?_⟩
        · rintro _ ⟨i, m, rfl⟩; simpa using m
        · intro i m; exact ⟨e i, ⟨i, m, rfl⟩, by simp⟩
      exact b.comp k
    rw [← d z]
    simp only [renameD, Option.map_map]
    congr 1
    funext g
    rw [Function.comp_apply, rename_comp]
    congr 1
    funext i
    simp

lemma DIso.renameR (e : κ ≃ κ') : DIso Γ N (renameD e M) ↔ DIso Γ N M := by
  simp only [DIso, hub_rename, cut_rename e.injective]
  constructor
  · rintro ⟨j, b, d⟩
    refine ⟨e.symm ∘ j, ?_, fun z => ?_⟩
    · have k : Set.BijOn e.symm (e '' Hub Γ M ∅) (Hub Γ M ∅) := by
        refine ⟨?_, e.symm.injective.injOn, ?_⟩
        · rintro _ ⟨i, m, rfl⟩; simpa using m
        · intro i m; exact ⟨e i, ⟨i, m, rfl⟩, by simp⟩
      exact k.comp b
    have c := congrArg (Option.map (Graph.rename e.symm)) (d z)
    simp only [renameD, Option.map_map] at c
    have id1 : (Graph.rename e.symm ∘ Graph.rename e) = (_root_.id : Graph κ → Graph κ) := by
      funext g; rw [Function.comp_apply, rename_comp]; simp [Graph.rename]
    rw [id1, Option.map_id, id_eq] at c
    rw [← c]
    congr 1
    funext g
    exact (rename_comp g j e.symm).symm
  · rintro ⟨j, b, d⟩
    refine ⟨e ∘ j, (e.injective.injOn.bijOn_image).comp b, fun z => ?_⟩
    simp only [renameD]
    rw [← d z, Option.map_map]
    congr 1
    funext g
    exact (rename_comp g j e).symm

/-! ## Hubs of full proofs -/

/-- The surviving wires: Hughes's hub of the direct lax drawing. -/
abbrev LiveWires (t : FPT) := Hub t.concl (Ilax t) ∅

/-- The combinatorial proof of a full proof, over its whole addressed conclusion. -/
def CP (t : FPT) := cut (Ilax t) (LiveWires t)

/-- Isomorphism of the hubs: a bijection of the surviving wires carrying one
labelled drawing to the other over the same addresses. -/
def HubIso (p q : FPT) : Prop :=
  ∃ j : p.Wire → q.Wire, Set.BijOn j (LiveWires p) (LiveWires q) ∧
    ∀ z, (CP p z).map (Graph.rename j) = CP q z

lemma rename_id (g : Graph ι) : g.rename _root_.id = g := by
  simp [Graph.rename, Prod.map]

lemma HubIso.refl (p : FPT) : HubIso p p :=
  ⟨_root_.id, Set.bijOn_id _, fun z => by
    cases CP p z <;> simp [rename_id]⟩

lemma hubIso_iff_dIso (c : q.concl = p.concl) :
    HubIso p q ↔ DIso p.concl (Ilax p) (Ilax q) := by
  unfold HubIso DIso CP LiveWires
  rw [c]

lemma weak_hubIso_iff_dIso {w v : WPT} (c : v.concl = w.concl) :
    Weak.HubIso w v ↔ DIso w.concl (Weak.Ilax w) (Weak.Ilax v) := by
  unfold Weak.HubIso DIso Weak.CP Weak.LiveWires
  rw [c]

lemma LaxEq.ilax (h : LaxEq p q) : ∃ e : p.Wire ≃ q.Wire, Ilax q = renameD e (Ilax p) := by
  obtain ⟨e, l⟩ := h
  exact ⟨e, by funext z; rw [Ilax, l]; exact lax_comp p _root_.id e z⟩

/-- Wires of an embedded LK*W proof. -/
def ofWWire (w : WPT) : (ofW w).Wire ≃ w.Wire := (ofMWire (Marked.embed w)).trans (Marked.embWire w)

lemma ofW_lax (w : WPT) (j : w.Wire → ι) : lax (ofW w) (j ∘ ofWWire w) = Weak.lax w j := by
  have a := ofM_lax (Marked.embed w) (j ∘ Marked.embWire w)
  rw [Marked.embed_lax] at a
  exact a

lemma ofW_ilax (w : WPT) : Weak.Ilax w = renameD (ofWWire w) (Ilax (ofW w)) := by
  funext z
  rw [Weak.Ilax, ← ofW_lax w _root_.id]
  exact lax_comp (ofW w) _root_.id (ofWWire w) z

/-- Hubs transfer along normalization. -/
theorem hubIso_transfer {wp wq : WPT} (hp : FProves p Γ) (hq : FProves q Γ)
    (cp : wp.concl = Γ) (cq : wq.concl = Γ) (lp : LaxEq p (ofW wp)) (lq : LaxEq q (ofW wq)) :
    HubIso p q ↔ Weak.HubIso wp wq := by
  obtain ⟨e, de⟩ := lp.ilax
  obtain ⟨k, dk⟩ := lq.ilax
  rw [hubIso_iff_dIso (hq.2.1.trans hp.2.1.symm), weak_hubIso_iff_dIso (cq.trans cp.symm),
    ofW_ilax, ofW_ilax, de, dk, renameD_comp, renameD_comp, hp.2.1, cp]
  have l := DIso.renameL (Γ := Γ) (N := Ilax p) (M := renameD (⇑(ofWWire wq) ∘ ⇑k) (Ilax q))
    (e.trans (ofWWire wp))
  have r := DIso.renameR (Γ := Γ) (N := Ilax p) (M := Ilax q) (k.trans (ofWWire wq))
  exact (r.symm.trans l.symm)

/-! ## The Annals bridge -/

lemma normalize_exists (hp : FProves p Γ) (op : p.Ordinary) :
    ∃ w : WPT, WProves w Γ ∧ LaxEq p (ofW w) := by
  obtain ⟨w, a, -, l, -⟩ := normalize hp op
  exact ⟨w, a, l⟩

/-- A chosen LK*W normal form of an ordinary full proof. -/
def normalForm (hp : FProves p Γ) (op : p.Ordinary) : WPT :=
  Classical.choose (normalize_exists hp op)

lemma normalForm_spec (hp : FProves p Γ) (op : p.Ordinary) :
    WProves (normalForm hp op) Γ ∧ LaxEq p (ofW (normalForm hp op)) :=
  Classical.choose_spec (normalize_exists hp op)

/-- Hughes's combinatorial proof of an ordinary full proof of `Γ`, over the fixed
target of the entire addressed sequent, built on a normal form. -/
def toCombinatorialProof (hp : FProves p Γ) (op : p.Ordinary) :
    PWS.CombinatorialProof (target Γ) Site.label :=
  Weak.toCombinatorialProof (normalForm_spec hp op).1

/-- The full hub isomorphism is the LK*W one on any normal forms. -/
theorem hubIso_iff_normal {wp wq : WPT} (hp : FProves p Γ) (hq : FProves q Γ)
    (np : WProves wp Γ) (nq : WProves wq Γ) (lp : LaxEq p (ofW wp)) (lq : LaxEq q (ofW wq)) :
    HubIso p q ↔ Weak.HubIso wp wq :=
  hubIso_transfer hp hq np.2.1 nq.2.1 lp lq

/-- Independence of the witness: any normal form gives an isomorphic combinatorial
proof over the same target. -/
theorem toCombinatorialProof_indep {w : WPT} (hp : FProves p Γ) (op : p.Ordinary)
    (hw : WProves w Γ) (l : LaxEq p (ofW w)) :
    (toCombinatorialProof hp op).toData.Iso (Weak.toCombinatorialProof hw).toData := by
  obtain ⟨n, ln⟩ := normalForm_spec hp op
  exact (Weak.annalsIso_iff_hubIso n hw).mpr ((hubIso_iff_normal hp hp n hw ln l).mp (HubIso.refl p))

/-- **The Annals bridge for the full syntax.** -/
theorem annalsIso_iff_hubIso (hp : FProves p Γ) (hq : FProves q Γ)
    (op : p.Ordinary) (oq : q.Ordinary) :
    (toCombinatorialProof hp op).toData.Iso (toCombinatorialProof hq oq).toData ↔ HubIso p q := by
  obtain ⟨np, lp⟩ := normalForm_spec hp op
  obtain ⟨nq, lq⟩ := normalForm_spec hq oq
  exact (Weak.annalsIso_iff_hubIso np nq).trans (hubIso_iff_normal hp hq np nq lp lq).symm

end PWS.LKStar.Units.Structural.Weak.Full
end

/-! Local canonicity with unrestricted identity and contraction. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Weak.Full

open PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm PWS.LKStar.Units.Structural.MixFree
open PWS.LKStar.MixFree (PathIn)

variable {Γ : ASeq} {p q : FPT}

lemma normPath_markedEq {w : WPT}
    (e : PathIn (NormVertex Γ p) Step p (ofW w)) : MarkedEq p (ofW w) := PathIn.forget e

/-- From marked equivalence of the normal forms to hub isomorphism. -/
lemma hubIso_of_iso {wp wq : WPT} (hp : FProves p Γ) (hq : FProves q Γ)
    (np : WProves wp Γ) (nq : WProves wq Γ) (lp : LaxEq p (ofW wp)) (lq : LaxEq q (ofW wq))
    (a : Iso (ofW wp) (ofW wq)) : HubIso p q := by
  have b := (iso_ofM ((Marked.embed_wf wp).mpr np.1) ((Marked.embed_wf wq).mpr nq.1)).mp a
  exact (hubIso_iff_normal hp hq np nq lp lq).mpr (b.ordinary np.good nq.good)

/-- **Theorem C‡_F.** Two ordinary full proofs of `Γ` have isomorphic hubs iff
they are related by single contextual marked steps. -/
theorem hubIso_iff_markedEq (hp : FProves p Γ) (hq : FProves q Γ)
    (op : p.Ordinary) (oq : q.Ordinary) : HubIso p q ↔ MarkedEq p q := by
  obtain ⟨wp, np, -, lp, ep⟩ := normalize hp op
  obtain ⟨wq, nq, -, lq, eq⟩ := normalize hq oq
  have Ep := normPath_markedEq ep
  have Eq := normPath_markedEq eq
  constructor
  · intro h
    have m := (Marked.theoremC np nq).mp ((hubIso_iff_normal hp hq np nq lp lq).mp h)
    exact Ep.trans ((lift_steps m).trans Eq.symm)
  · intro m
    have a := (Ep.symm.trans (m.trans Eq)).sound (Ep.good hp.good)
    exact hubIso_of_iso hp hq np nq lp lq a

/-- The same with every vertex a proof of `Γ`. -/
theorem hubIso_iff_fPath (hp : FProves p Γ) (hq : FProves q Γ)
    (op : p.Ordinary) (oq : q.Ordinary) : HubIso p q ↔ FPath Γ p q :=
  (hubIso_iff_markedEq hp hq op oq).trans ⟨fun m => m.path hp, FPath.sound⟩

/-- **Fixed-target Annals version with Mix.** -/
theorem annalsIso_iff_markedEq (hp : FProves p Γ) (hq : FProves q Γ)
    (op : p.Ordinary) (oq : q.Ordinary) :
    (toCombinatorialProof hp op).toData.Iso (toCombinatorialProof hq oq).toData ↔
      MarkedEq p q :=
  (annalsIso_iff_hubIso hp hq op oq).trans (hubIso_iff_markedEq hp hq op oq)

theorem annalsIso_iff_fPath (hp : FProves p Γ) (hq : FProves q Γ)
    (op : p.Ordinary) (oq : q.Ordinary) :
    (toCombinatorialProof hp op).toData.Iso (toCombinatorialProof hq oq).toData ↔
      FPath Γ p q :=
  (annalsIso_iff_hubIso hp hq op oq).trans (hubIso_iff_fPath hp hq op oq)


lemma DIso.refl {ι : Type} (N : Drawing ι) : DIso Γ N N :=
  ⟨_root_.id, Set.bijOn_id _, fun z => by cases cut N (Hub Γ N ∅) z <;> simp [rename_id]⟩

/-- Equal lax drawings, up to a bijection of wires, give isomorphic hubs. -/
theorem hubIso_of_laxEq (hp : FProves p Γ) (hq : FProves q Γ) (l : LaxEq p q) : HubIso p q := by
  obtain ⟨e, d⟩ := l.ilax
  rw [hubIso_iff_dIso (hq.2.1.trans hp.2.1.symm), d]
  exact (DIso.renameR e).mpr (DIso.refl _)

/-- Every ordinary move preserving the lax drawing is derivable, in particular each
of the four ordered shapes of D in G5_FULL §2 between ordinary proofs. Only the binary
instance of D is a primitive. -/
theorem markedEq_of_laxEq (hp : FProves p Γ) (hq : FProves q Γ)
    (op : p.Ordinary) (oq : q.Ordinary) (l : LaxEq p q) : MarkedEq p q :=
  (hubIso_iff_markedEq hp hq op oq).mp (hubIso_of_laxEq hp hq l)

end PWS.LKStar.Units.Structural.Weak.Full
end
