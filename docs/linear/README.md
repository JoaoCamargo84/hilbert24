# Linear logic and proof nets

[Logic directory](../logics.md) · [First-order comparison](../classical/first-order/identity.md)

A proof net can identify two derivations even when their rule orders differ. Before comparing two such results, specify the available connectives, units, permission for Mix, type of conclusion and equivalence relation. These folders are literature and planning notes.

## Which fragment?

| Connectives | Propositional | First-order |
|---|---|---|
| Multiplicatives | [MLL](../../Logics/Linear/MLL/README.md) · [with Mix](../../Logics/Linear/MLL/Mix/README.md) · [with units](../../Logics/Linear/MLL/Units/README.md) | [MLL1](../../Logics/Linear/MLL1/README.md) |
| Additives | [ALL and its units](../../Logics/Linear/ALL/README.md) | [ALL1](../../Logics/Linear/ALL1/README.md) |
| Multiplicatives and additives | [MALL](../../Logics/Linear/MALL/README.md) | [MALL1](../../Logics/Linear/MALL1/README.md) |

| Other changes to the language or judgment | Starting point |
|---|---|
| A distinguished intuitionistic conclusion | [IMLL, including the work on units](../../Logics/Linear/IMLL/README.md) |
| Multiplicatives with exponentials | [MELL](../../Logics/Linear/MELL/README.md) |
| Process operators and quantification | [PiL](../../Logics/Linear/PiL/README.md) |

## Two routes into the literature

**Witness choice.** Compare Hughes’s [unification nets](https://arxiv.org/abs/1802.03224) for MLL1 with Heijltjes, Hughes and Straßburger’s [additive nets](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.FSCD.2019.22) for ALL1. In both cases isolate the linking, the equations it imposes and a particular solution. In the additive setting also track the selected branches.

**Rule permutations.** For MALL, distinguish the [linking presentation](https://doi.org/10.1145/1094622.1094629) from [conflict nets](https://doi.org/10.1145/2933575.2934559). Test a permutation that duplicates a subderivation. For the intuitionistic multiplicative case compare [arena nets](https://doi.org/10.1109/LICS.2019.8785827) with the [construction allowing units](https://arxiv.org/abs/2611.24235v1).

For directed connectives see [Pomset logic and BV](../related/README.md#ordered-composition).
