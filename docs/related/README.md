# Related systems

[Logic directory](../logics.md) · [Comparing logics](../../Logics/Comparisons/README.md)

These sources address proof representations outside the central classical development. Their objects can be nets, derivations inside contexts, graphs as judgments or strategies. Each note identifies the comparison to make before sharing a theorem.

## Ordered composition

| Place | What to compare |
|---|---|
| [Pomset logic](../../Logics/Noncommutative/Pomset/README.md) | Correctness of a net with directed structure |
| [BV](../../Logics/Noncommutative/BV/README.md) | Derivability by deep inference with an ordered connective |
| [PiL](../../Logics/Linear/PiL/README.md) | The proof-net treatment of processes and first-order additive choices |

[Nguyễn and Straßburger](https://arxiv.org/abs/2209.07825) separate BV and Pomset logic. Their shared language is a reason to compare the two, and their different provability relations are a reason to keep the directories distinct.

## Graphs as judgments

| Place | Starting point |
|---|---|
| [GS](../../Logics/Graphical/GS/README.md) | Rewriting undirected graphs beyond cographs |
| [MGL](../../Logics/Graphical/MGL/README.md) and [MGL◦](../../Logics/Graphical/MGLMix/README.md) | Graphical multiplicatives without and with Mix |
| [GLK](../../Logics/Graphical/GLK/README.md) | A classical graphical sequent system |
| [GV](../../Logics/Graphical/GV/README.md) and [GVsl](../../Logics/Graphical/GVsl/README.md) | Directed relations for logical time alongside undirected structure |

[Acclavio’s comparison](https://arxiv.org/abs/2305.12975) relates MGL◦ and GS at the level of derivability. [Acclavio, Horne, Mauw and Straßburger](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.FSCD.2022.22) treat the directed extensions. Use a graph as a judgment here. In the [classical proof-identity theorem](../classical/propositional/proof-identity.md), a graph and a map over a conclusion represent a proof.

## Typed calculi

- [Simply typed lambda calculus](../../Logics/Intuitionistic/SimplyTyped/README.md) gives a term comparison for normalization of intuitionistic combinatorial proofs.
- [System F](../../Logics/Intuitionistic/SystemF/README.md) records Hughes’s separate work on polymorphic game semantics. Its quantifiers range over types.

All of these entries are reading and planning notes. No extension to these systems is claimed in Lean.
