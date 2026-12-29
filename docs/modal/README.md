# Modal systems

[Logic directory](../logics.md) · [Comparisons](../../Logics/Comparisons/README.md)

## Classical modal systems

The table gives each of the 28 systems in Figure 1 of Acclavio and Straßburger’s [*On Combinatorial Proofs for Modal Logic*](https://www.lix.polytechnique.fr/~lutz/papers/CPKfinal.pdf) its own directory. Read a row name followed by a column suffix. A dash means the figure has no separately named entry there. KT4 and S4 share one directory.

| Family | Base | 4 | P | P4 | D | D4 | T | T4 |
|---|---|---|---|---|---|---|---|---|
| M | [M](../../Logics/Modal/Classical/M/README.md) | [M4](../../Logics/Modal/Classical/M4/README.md) | [MP](../../Logics/Modal/Classical/MP/README.md) | [MP4](../../Logics/Modal/Classical/MP4/README.md) | [MD](../../Logics/Modal/Classical/MD/README.md) | [MD4](../../Logics/Modal/Classical/MD4/README.md) | [MT](../../Logics/Modal/Classical/MT/README.md) | [MT4](../../Logics/Modal/Classical/MT4/README.md) |
| N | [N](../../Logics/Modal/Classical/N/README.md) | [N4](../../Logics/Modal/Classical/N4/README.md) | [NP](../../Logics/Modal/Classical/NP/README.md) | [NP4](../../Logics/Modal/Classical/NP4/README.md) | [ND](../../Logics/Modal/Classical/ND/README.md) | [ND4](../../Logics/Modal/Classical/ND4/README.md) | [NT](../../Logics/Modal/Classical/NT/README.md) | [NT4](../../Logics/Modal/Classical/NT4/README.md) |
| C | [C](../../Logics/Modal/Classical/C/README.md) | [C4](../../Logics/Modal/Classical/C4/README.md) | — | — | [CD](../../Logics/Modal/Classical/CD/README.md) | [CD4](../../Logics/Modal/Classical/CD4/README.md) | [CT](../../Logics/Modal/Classical/CT/README.md) | [CT4](../../Logics/Modal/Classical/CT4/README.md) |
| K | [K](../../Logics/Modal/Classical/K/README.md) | [K4](../../Logics/Modal/Classical/K4/README.md) | — | — | [KD](../../Logics/Modal/Classical/KD/README.md) | [KD4](../../Logics/Modal/Classical/KD4/README.md) | [KT](../../Logics/Modal/Classical/KT/README.md) | [KT4 (S4)](../../Logics/Modal/Classical/S4/README.md) |

The K row contains the six normal systems in the S4 plane. The other rows cover the non-normal systems in the paper’s S4 tesseract. Start with K and KD in §6, then §7 for T and 4. For the remaining rows use the exact sequent and graph conditions in §8, particularly Figures 13 and 14. The labels are an index. Combining two suffixes can require an interaction rule.

For a proof comparison, keep the end occurrences, directed relations for modalities, modal classes in the source and map to the target. The linked notes propose small checks. They make no claim of Lean formalization.

### S5 through first-order logic

[Classical S5](../../Logics/Modal/Classical/S5/README.md) has its own place outside this table. [Hughes, §9](https://arxiv.org/abs/1906.11236v1) uses a monadic encoding. The graph data for that encoding need a separate comparison with the relation-web approach.

## Constructive modal systems

| System | First test |
|---|---|
| [CK](../../Logics/Modal/Constructive/CK/README.md) | Trace the box and diamond instances of distribution in a modal arena. |
| [CD](../../Logics/Modal/Constructive/CD/README.md) | Identify the additional D step and its effect on the modal partition. |

Acclavio and Straßburger’s [AiML paper](https://matteoacclavio.com/Archive/Papers/AiML2022.pdf) treats a disjunction-free fragment. A [related presentation by Acclavio, Catta and Straßburger](https://arxiv.org/abs/2104.09115) also studies strategies. The constructive and classical uses of the name CD have different source directories.
