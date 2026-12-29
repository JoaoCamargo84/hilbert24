import ProofsWithoutSyntax.LKStarG12Statements
import ProofsWithoutSyntax.LKStarG11RawNeed

/-! # G13 A4 and B1: families of raw schemas

A raw schema is a member of `Syn.Schema`: a pair of finite frames, a finite list of conditions and
the sequents of the holes. `SchemaPresents mf 𝓜` says that the schemas `𝓜` and the fixed moves
`GenMove` present equality on ordinary proofs. For `mf = true` the proofs and all vertices of the
paths are Mix-free. `presents_iff` compares this with `RawPresents` for the raw schemes that the
schemas define. For sound schemas only completeness has to be shown (`schema_presents`). -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Syn

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm PWS.LKStar.Weak.Full
open PWS.LKStar.MixFree (PathIn)

variable {S : Schema} {𝓜 𝓝 : List Schema} {p q : FPT} {mf : Bool}

/-- The value of a side of a schema. -/
abbrev Frame.val (t : Frame) (V : Val) (θ : ℕ → FPT) : FPT := (t.toOT V).rawFill θ

/-- An application of a schema of `𝓜` or a fixed move. -/
def SchemaMove (𝓜 : List Schema) (p q : FPT) : Prop :=
  (∃ S ∈ 𝓜, G12.RawApplies S p q) ∨ GenMove p q

/-- The schemas and the fixed moves present equality of combinatorial proofs. -/
def SchemaPresents (mf : Bool) (𝓜 : List Schema) : Prop :=
  ∀ (Γ : ASeq) (p q : FPT), FProves p Γ → FProves q Γ → p.Ordinary → q.Ordinary →
    (mf = true → fMixes p = 0) → (mf = true → fMixes q = 0) →
    (HubIso p q ↔ PathIn (RawVert mf Γ) (SchemaMove 𝓜) p q)

/-- The applications of the raw scheme of a schema are the applications of the schema. -/
theorem toRaw_step {n : ℕ} {b : S.Bounded n} {r : S.Raw} {s : S.RawSound} :
    (S.toRaw n b r s).Step p q ↔ G12.RawApplies S p q := by
  constructor
  · rintro ⟨V,θ,C,f,rfl,rfl,gp,gq,c⟩
    exact ⟨V.1,θ,C,⟨V.2,f,Context.good gp,Context.good gq,plug_concl_cancel C gp.1 gq.1 c⟩,
      rfl,rfl,gp,gq⟩
  · rintro ⟨V,θ,C,I,rfl,rfl,gp,gq⟩
    exact ⟨⟨V,I.conds⟩,θ,C,I.fits,rfl,rfl,gp,gq,plug_concl C I.concl⟩

/-- A list of raw schemes with the applications of a list of schemas presents if and only if the
schemas do. -/
theorem presents_iff {𝓡 : List RawScheme}
    (h : ∀ p q, (∃ R ∈ 𝓡, R.Step p q) ↔ ∃ S ∈ 𝓜, G12.RawApplies S p q) :
    RawPresents mf 𝓡 ↔ SchemaPresents mf 𝓜 := by
  have e : RawSchemeMove 𝓡 = SchemaMove 𝓜 := by
    funext p q; exact propext (or_congr_left (h p q))
  unfold RawPresents SchemaPresents
  rw [e]

/-- A sound raw schema relates proofs with the same drawing. -/
theorem applies_iso (s : S.RawSound) (h : G12.RawApplies S p q) : Weak.Full.Iso p q := by
  obtain ⟨V,θ,C,I,rfl,rfl,gp,gq⟩ := h
  exact (s V θ I.conds I.fits I.left I.right I.concl).context C I.concl gp gq

/-- Paths of sound schemas and fixed moves keep the drawing. -/
theorem schema_path_iso (h : ∀ S ∈ 𝓜, S.RawSound) {Γ : ASeq}
    (e : PathIn (RawVert mf Γ) (SchemaMove 𝓜) p q) : Weak.Full.Iso p q := by
  obtain ⟨ha,hb,k⟩ := e
  suffices ∀ x y : Subtype (RawVert mf Γ), Relation.EqvGen
      (fun a b : Subtype (RawVert mf Γ) => SchemaMove 𝓜 a.val b.val) x y →
      Weak.Full.Iso x.val y.val from this _ _ k
  intro x y k
  induction k with
  | rel a b m =>
    rcases m with ⟨S,mS,m⟩ | m
    · exact applies_iso (h S mS) m
    · exact Raw.GenMove.iso m a.2.1.good b.2.1.good
  | refl => exact Weak.Full.Iso.refl _
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j

/-- For sound schemas only the paths have to be found. -/
theorem schema_presents (h : ∀ S ∈ 𝓜, S.RawSound)
    (c : ∀ (Γ : ASeq) (p q : FPT), FProves p Γ → FProves q Γ → p.Ordinary → q.Ordinary →
      (mf = true → fMixes p = 0) → (mf = true → fMixes q = 0) → HubIso p q →
      PathIn (RawVert mf Γ) (SchemaMove 𝓜) p q) : SchemaPresents mf 𝓜 :=
  fun Γ p q hp hq op oq mp mq => ⟨c Γ p q hp hq op oq mp mq,fun e =>
    (hubIso_iff_iso hp hq op oq).mpr (schema_path_iso h e)⟩

end PWS.LKStar.Syn
