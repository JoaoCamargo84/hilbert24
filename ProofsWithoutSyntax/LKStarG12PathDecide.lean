import ProofsWithoutSyntax.LKStarG12PathWords
import Mathlib.Data.Fintype.Perm

/-!
# A decision procedure on certified finite ranges
-/

noncomputable section


namespace PWS.LKStar.G12.Fibres

open PWS.LKStar.Formula Hughes Hughes.Linking
open Perm (Addr ASeq)

variable {κ : Type} [DecidableEq κ] {Γ Δ Ω : ASeq} {c : Addr} {A : Formula}
  {T : Table κ} {w v : Word κ} {x y : Strand κ} {S : List κ}
  {K : Finset Addr} {d : Addr} {full : Bool}
  {n m : ℕ}

@[instance_reducible] def languageFinite (T : Table κ) (S : List κ) (all : ∀ i, i ∈ S) (w : Word κ) :
    Fintype (Language T w) :=
  Fintype.ofList ((terms T S w).attach.map fun i =>
      (⟨i.val,(mem_terms all).mp i.property⟩ : Language T w)) (by
    rintro ⟨x,p⟩
    exact List.mem_map.mpr ⟨⟨x,(mem_terms all).mpr p⟩,List.mem_attach _ _,rfl⟩)

lemma same_match (T : Table κ) (w : Word κ) : Match T w w :=
  ⟨Equiv.refl _,fun _ _ => rfl,fun _ _ _ _ => rfl⟩

/-- Equality of words and unequal cardinalities are cheap tests before
trying bijections. Neither shortcut discards an unresolved case. -/
def compare (T : Table κ) (S : List κ) (all : ∀ i, i ∈ S) (w v : Word κ) :
    Decidable (Match T w v) := by
  by_cases h : w = v
  · exact isTrue (h ▸ same_match _ _)
  letI := languageFinite T S all w
  letI := languageFinite T S all v
  by_cases n : Fintype.card (Language T w) = Fintype.card (Language T v)
  · unfold Match
    infer_instance
  · exact isFalse fun ⟨e,_⟩ => n (Fintype.card_congr e)

/-- Enumeration is used only after verifying that both lists are
exhaustive. If an order was truncated, the hypotheses cannot be supplied. -/
def decideSaturation (all : ∀ i, i ∈ S) (h : Clear Ω c)
    (f : Exhausted T S Ω c A false n) (e : Exhausted T S Ω c A true m) :
    Decidable (Saturates T Ω c A) := by
  let L := words T S Ω c A false n
  let R := words T S Ω c A true m
  by_cases same : L = R
  · apply isTrue
    intro w a
    have u : w ∈ R := same ▸ (show w ∈ L from (mem_words all h f).mpr a)
    exact ⟨w,(mem_words all h e).mp u,same_match T w⟩
  letI (w v : Word κ) : Decidable (Match T w v) := compare T S all w v
  letI (w : Word κ) : Decidable (∃ v ∈ R, Match T w v) := by
    by_cases k : w ∈ R
    · exact isTrue ⟨w,k,same_match T w⟩
    · infer_instance
  exact decidable_of_iff (∀ w ∈ L, ∃ v ∈ R, Match T w v)
    (by simp only [Saturates,L,R,mem_words all h f,mem_words all h e])

end PWS.LKStar.G12.Fibres
