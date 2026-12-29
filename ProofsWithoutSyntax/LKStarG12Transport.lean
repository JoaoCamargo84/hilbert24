import ProofsWithoutSyntax.LKStarG12Statements
import ProofsWithoutSyntax.LKStarN2MixFree

/-!
# c5.4 · No finite family of transport schemes for Mix-free proofs

The schemes only have to be sound on Mix-free proofs. In an application both redexes are Mix-free
as well, so soundness in the empty context is available and `BRepIso` follows as before.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12

open PWS.LKStar.Formula Perm Weak Weak.Full

variable {ok : FPT → Prop} {p q : FPT}

/-- The class is closed under subproofs and has no marks. -/
structure Hereditary (ok : FPT → Prop) : Prop where
  bare : ∀ {t}, ok t → t.MarkFree
  sub : ∀ (C : Full.Context) {t}, ok (C.plug t) → ok t

theorem SchemeOn.Step.brepIso {S : SchemeOn ok} (H : Hereditary ok) (st : S.Step p q) (m : ok p)
    (m' : ok q) : BRepIso S.size p q := by
  obtain ⟨π,θ,C,fills,rfl,rfl,g,g',c⟩ := st
  have ga : FGood ((S.lhs π).fill θ) := Context.good g
  have gb : FGood ((S.rhs π).fill θ) := Context.good g'
  have mL := (Context.markFree_plug.mp (H.bare m)).2
  have cc := plug_concl_cancel C g.1 g'.1 c
  refine ⟨C,S.lhs π,S.rhs π,θ,rfl,rfl,H.bare m,H.bare m',S.lhs_inPlace π,S.lhs_rules π,
    S.rhs_rules π,?_,S.rhs_idx π,?_,ga,gb,cc,
    S.sound π θ .hole fills (H.sub C m) (H.sub C m') ga gb cc⟩
  · intro i hi
    by_cases cv : S.ctxVar π i
    · exact .inl (S.linear π i hi cv)
    · exact .inr ((S.width_fill π θ fills i hi cv).trans (S.explicit_le π i))
  · intro i f hf
    have hi : i ∈ (S.lhs π).idx := S.rhs_idx π i (List.mem_map.mpr ⟨_,hf,rfl⟩)
    obtain ⟨gi,mi⟩ := OT.InPlace.good (S.lhs_inPlace π) ga mL hi
    exact ⟨gi,mi,S.transport_map π θ fills i f hf⟩

/-- A common bound for the sizes. -/
def sizeBound (𝓜 : List (SchemeOn ok)) : ℕ := 𝓜.foldr (fun S m => max S.size m) 4

lemma four_le (𝓜 : List (SchemeOn ok)) : 4 ≤ sizeBound 𝓜 := by
  induction 𝓜 with
  | nil => exact le_rfl
  | cons S 𝓜 ih => exact ih.trans (le_max_right _ _)

lemma size_le {𝓜 : List (SchemeOn ok)} {S : SchemeOn ok} (h : S ∈ 𝓜) : S.size ≤ sizeBound 𝓜 := by
  induction 𝓜 with
  | nil => cases h
  | cons T 𝓜 ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

/-- Every move between proofs of the class is a bounded replacement in one direction. -/
theorem move_brepIso (H : Hereditary ok) {𝓜 : List (SchemeOn ok)} {s : ℕ} (le : sizeBound 𝓜 ≤ s)
    (m : ok p) (m' : ok q) (st : (∃ S ∈ 𝓜, S.Step p q) ∨ GenMove p q) :
    BRepIso s p q ∨ BRepIso s q p := by
  rcases st with ⟨S,k,st⟩|g
  · exact .inl (BRepBy.mono (st.brepIso H m m') ((size_le k).trans le))
  · have l := (four_le 𝓜).trans le
    exact g.brep.imp (fun b => (b.mono l).toIso) fun b => (b.mono l).toIso

theorem mixless_hereditary : Hereditary Mixless where
  bare h := h.1
  sub C t h := by
    refine ⟨(Context.markFree_plug.mp h.1).2,?_⟩
    have := h.2
    clear h
    induction C with
    | hole => exact this
    | wk _ _ _ ih | mark _ _ ih | un _ _ _ ih => exact ih this
    | andL _ _ _ ih | andR _ _ _ ih | mixL _ _ ih | mixR _ _ ih =>
      simp only [Full.Context.plug,fMixes] at this
      exact ih (by omega)

/-- What all edges keep is the same at the two ends of a path. -/
lemma invariant_path {α : Type} {vertex : α → Prop} {edge : α → α → Prop} {I : α → Prop} {a b : α}
    (h : ∀ {a b}, vertex a → vertex b → edge a b → (I a ↔ I b)) (e : MixFree.PathIn vertex edge a b) :
    I a ↔ I b := by
  obtain ⟨ha,hb,e⟩ := e
  suffices ∀ a b : Subtype vertex, Relation.EqvGen (fun u v : Subtype vertex => edge u.val v.val) a b →
    (I a.val ↔ I b.val) from this _ _ e
  intro a b e
  induction e with
  | rel u v d => exact h u.2 v.2 d
  | refl => exact .rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ i j => exact i.trans j

/-- c5.4. No finite family is complete. -/
theorem c5_transport : Qc5Transport := by
  intro 𝓜
  let s := sizeBound 𝓜
  have two : 2 ≤ s := (by omega : 2 ≤ 4).trans (four_le 𝓜)
  refine ⟨SigmaY s,piY s,Full.gc (piY s),piY_proves s,gc_piY_proves s,piY_ordinary s,
    gc_piY_ordinary s,piY_mixes s,gc_piY_mixes s,piY_hubIso s,fun h => ?_⟩
  refine not_clq_gc two ((invariant_path (I:=Clq s) (fun ha hb e => ?_) h).mp (clq_piY two))
  have st := move_brepIso mixless_hereditary le_rfl ha.2 hb.2 e
  exact ⟨lemmaN2_iso two st ha.1 hb.1,lemmaN2_iso two st.symm hb.1 ha.1⟩

end PWS.LKStar.G12
