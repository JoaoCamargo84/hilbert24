import ProofsWithoutSyntax.LKStarG6Decode

namespace PWS.LKStar.Image

open PWS.LKStar.Formula Graph
open Perm (Addr ASeq NetAt Val PT)
open Weak (Site FG Edge Record)

variable {V W ι : Type} {Γ : ASeq} {A : Formula} {z : Addr}
  {G : SimpleGraph (Token ι)} {N : NetAt ι} {name : ι → ℕ} {a : Val ι}
  {h : Token ι → Site Γ} {u v : Token ι} {s : Path}

open Weak (WPT WProves WGood)
variable {t : PT} {p : WPT} {X Y : Annals Γ}

/-- Weakenings inserted above a strong proof do not change its excised core. -/
lemma prune_strong (hw : t.WF) (f : (Weak.strong t).Wire → ι) :
    ∃ j : t.Wire → ι, Weak.prune (Weak.strong t) f ∅ = .tree t j := by
  induction t with
  | ax x y a =>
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

lemma restore_core (hi : Perm.Incomp Γ) (hf : (rootsOf Γ).Finite)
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

/-- The forest obtained by labelling the strong core with the wires of
the padded proof. -/
noncomputable def coreNet (p : WPT) := Perm.annotate (Weak.core p) (Weak.gcWire p).symm

lemma collected_drawing (hp : WProves p Γ) :
    Weak.Ilax (Weak.gc p) = Weak.pad Γ (Perm.E (coreNet p)) := by
  have m := (Weak.gc_spec hp.good (Weak.gcWire p).symm).2
  rw [hp.2.1,Perm.direct_eq_E (Weak.core_proves hp.good).1] at m
  have e : (Weak.gcWire p).symm ∘ (Weak.gcWire p) = id := by funext x; simp
  rw [e] at m
  exact m

lemma core_types {a : Val (Weak.gc p).Wire} (hp : WProves p Γ) (m : coreNet p z = some a) : Γ z = some a.1 := by
  have e := (Perm.fst_annotate (Weak.core p) (Weak.gcWire p).symm z).symm
  rw [show Perm.annotate _ _ z = _ from m] at e
  rw [← hp.2.1]
  rcases Weak.core_sub hp.good z with l|l
  · simp [l] at e
  · exact l.symm.trans e

end PWS.LKStar.Image
