# Checking the mathematics

The Lean files contain the definitions and theorems. Each [topic guide](README.md) gives the mathematical setting, the names of the main results and the modules in which to look for them. The [article index](../../../articles/classical-propositional/sections/b-lean-names.tex) gives the same route from a numbered statement in the paper.

## Reproduce the checks

Run in the repository root with the project toolchain, Lean 4.36.0 and Mathlib 4.36.0. The [toolchain](../../../lean-toolchain), [package configuration](../../../lakefile.toml) and [manifest](../../../lake-manifest.json) pin the versions. The cache command downloads compiled Mathlib dependencies on a new checkout.

```sh
lake exe cache get
lake build
lake env lean scripts/classical_propositional/audit_g12.lean
lake env lean scripts/classical_propositional/audit_g13.lean
lake env lean scripts/classical_propositional/audit_shortest.lean
python -B articles/classical-propositional/check_names.py
python -B scripts/check_docs.py
```

The default target is [Hilbert24](../../../compat/Hilbert24.lean). For this logic alone, use `lake build Logics.Classical.Propositional`. Existing imports of [ProofsWithoutSyntax](../../../Logics/Classical/Propositional/ProofsWithoutSyntax.lean) remain valid. The first audit checks the stated types of the settled results against the [comparison statements](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarG12Statements.lean). The second covers the subsequent results on schemes, cuts and constants. The third covers the length theorems. A successful axiom audit reports only `propext`, `Classical.choice` and `Quot.sound`, or no axioms. A build checks the formal derivations. Interpretation of the definitions and their correspondence with the literature require separate review.

The [article checker](../../../articles/classical-propositional/check_names.py) resolves each distinct declaration printed in Appendix B and checks its axiom dependencies. The [documentation checker](../../../scripts/check_docs.py) checks local links, section targets and tables. Neither checker verifies prose. The [experiment guide](experiments.md) explains the additional Python checks.

### Propositional baseline at 3c36008

The integrated build completed 5,378 jobs. It replayed warnings from existing modules. The three audits above printed 187, 116 and 46 axiom reports respectively. Only the three standard axioms listed above occurred. The article check covered 274 distinct declarations. These counts describe the baseline before the new entry points.

## Find a declaration

Most names in the guides are relative to `PWS.LKStar`. The original graph theorem uses `PWS`, the rotation result for G3p uses `PWS.Converse`, and many results with constants use `PWS.LKStar.Units.Structural`. Each guide specifies any shorter local convention. For example, the proof that the Mix-free family has a complete subfamily of least cardinality 21 can be inspected with this Lean file.

```lean
import ProofsWithoutSyntax
#check PWS.LKStar.Syn.mixless_least
#print PWS.LKStar.G13.Least
#print axioms PWS.LKStar.Syn.mixless_least
```

`Least` fixes the family before it quantifies over subsets. The [open minimization problem](../../../OPEN_QUESTIONS.md#2-how-few-linear-schemes-suffice-if-they-may-be-large) varies the schemes themselves. This is an example where the definition matters as much as the number.

## Source map

Numbers in module names and filenames are stable identifiers used by the code. The table groups them by the mathematics.

| Topic | First modules to read | Targeted checks |
|---|---|---|
| Soundness and completeness | [Basic](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/Basic.lean), [Main](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/Main.lean), [Example](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/Example.lean) | [Hughes’s theorem](hughes-theorem.md) |
| G3p | [Converse](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/Converse.lean) | [Rotations](g3p.md) |
| Unit-free LK\* | [LKStar](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStar.lean), [LKStarAnnals](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarAnnals.lean), [LKStarCanon](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarCanon.lean) | [Witness recovery](proofs/LKSTAR.md) |
| Weakening, marks and full LK | [LKStarWCollect](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarWCollect.lean), [LKStarMCanon](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarMCanon.lean), [LKStarFNorm](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarFNorm.lean) | [Local moves](local-moves.md) |
| Image and cost of recognition | [LKStarG6Image](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarG6Image.lean), [LKStarG6MFEliminate](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarG6MFEliminate.lean) | [Cost](../../../scripts/classical_propositional/audit_g6_cost.lean) |
| Constants | [LKStarUnitDSyntax](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarUnitDSyntax.lean) | [Base](../../../scripts/classical_propositional/audit_g7.lean), [image](../../../scripts/classical_propositional/audit_g7c.lean), [weakening](../../../scripts/classical_propositional/audit_g7d.lean), [cuts](../../../scripts/classical_propositional/audit_g7e.lean) |
| Cut and composition | [LKStarCutIdentity](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarCutIdentity.lean), [LKStarCompoundImage](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarCompoundImage.lean) | [Literal](../../../scripts/classical_propositional/audit_g8a.lean), [compound](../../../scripts/classical_propositional/audit_g8b.lean), [trees](../../../scripts/classical_propositional/audit_g8c.lean), [steps](../../../scripts/classical_propositional/audit_g8d.lean) |
| Reductions and contexts | [Derivations](cut-steps-and-derivations.md) | [Reductions](../../../scripts/classical_propositional/audit_g8e.lean), [alignment](../../../scripts/classical_propositional/audit_g8f.lean), [contexts](../../../scripts/classical_propositional/audit_g8g.lean) |
| Other procedures | [Comparison](hughes-and-mckinley.md) | [Hughes](../../../scripts/classical_propositional/audit_g8h.lean), [subnets](../../../scripts/classical_propositional/audit_g8i.lean), [nets](../../../scripts/classical_propositional/audit_g8j.lean), [criteria](../../../scripts/classical_propositional/audit_g8k.lean), [refinements](../../../scripts/classical_propositional/audit_g11c.lean) |
| Families and bounds | [LKStarG13TinyFamily](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarG13TinyFamily.lean), [LKStarG13SizeLeast](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarG13SizeLeast.lean) | [Schemes](../../../scripts/classical_propositional/audit_g9.lean), [subsets](../../../scripts/classical_propositional/audit_g11.lean) |
| Classification | [Unified theorem](proof-identity.md) | [Main results](../../../scripts/classical_propositional/audit_g10.lean), [extensions](../../../scripts/classical_propositional/audit_g10_open.lean) |
| Criteria, obstructions and refinements | [Pinned statements](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarG12Statements.lean), [open questions](../../../OPEN_QUESTIONS.md) | [Comparison and witnesses](../../../scripts/classical_propositional/audit_g12.lean), [families and extensions](../../../scripts/classical_propositional/audit_g13.lean) |
| Length | [LKStarShortestAnswer](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarShortestAnswer.lean), [LKStarShortestSharp](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarShortestSharp.lean) | [Minima](../../../scripts/classical_propositional/audit_shortest.lean) |

## Reading the audit labels

| Label | Subject | Guide |
|---|---|---|
| G12 a, G13 E1–E4 | Equality, intersection, timing and contraction | [Comparison of procedures](hughes-and-mckinley.md) |
| G12 b, G13 F | Side rules and cuts | [Single steps](cut-steps-and-derivations.md) |
| G12 c, G13 A–D and H | Necessity, size, local rules, direction and transport | [Finite families](finite-families.md) and [local moves](local-moves.md) |
| G12 d | G3p with unused formulas | [G3p](g3p.md) |
| G13 G | Ordered shortcuts | [Local moves](local-moves.md) |
| G13 I | Cuts outside the image, the fragment without weakening and constants | [Arbitrary inputs](cuts-outside-the-image.md) and [units](units.md) |

Two source comments cite former specifications by filename. The formal questions previously listed in `G12_GOAL.md` are specified by [the Lean statements](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarG12Statements.lean). The case C argument mentioned as `G5N2_GOAL.md` in [LKStarN2Context](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarN2Context.lean) is in [the obstruction proof](proofs/G5_OBSTRUCTION.md). The original research records are preserved in Git history.
