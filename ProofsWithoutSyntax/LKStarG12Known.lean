import ProofsWithoutSyntax.LKStarG12Statements
import ProofsWithoutSyntax.LKStarG12Confluent
import ProofsWithoutSyntax.LKStarOpaqueApart
import ProofsWithoutSyntax.LKStarRawMFFamily

/-!
# Verdicts of G12 that follow from earlier results, and c2
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12

open Units.Structural.Derivation in
/-- b3, for full LK and for LK*W. -/
theorem b3 (w : Bool) : Qb3 w := fun _ =>
  ⟨fun _ t => meet_start t,fun _ _ _ _ m e => m.forward e,fun _ _ _ _ m e => m.reflect e,
    fun _ _ m => by cases m with | rest t s => exact ⟨t,s⟩⟩

/-- a7 is false. -/
theorem a7 : ¬ Qa7 := Opaque.Shift.conjecture_false

theorem c5_linear : Qc5Linear :=
  ⟨Syn.mixless,fun S m => ⟨Syn.mixless_linear S m,Syn.mixless_starFree S m⟩,Syn.mixless_free_presents⟩

theorem c5_deletion : Qc5Deletion :=
  let ⟨𝓜,h,p⟩ := c5_linear; ⟨𝓜,fun S m => ⟨(h S m).1.deletion,(h S m).2⟩,p⟩

theorem c5_excision : Qc5Excision :=
  let ⟨𝓜,h,p⟩ := c5_deletion; ⟨𝓜,fun S m => ⟨(h S m).1.excision,(h S m).2⟩,p⟩

theorem c5_raw : Qc5Raw := ⟨Syn.mixlessRaw,Syn.mixless_raw_presentation.2⟩

/-- c2. There is a loop. -/
theorem c2_termination : ¬ Qc2Termination := fun h => h Weak.Full.looping

theorem c2_confluence : Qc2Confluence := fun _ _ _ h a b => Weak.Full.confluent h a b

end PWS.LKStar.G12
