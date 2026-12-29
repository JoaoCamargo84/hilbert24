# Logic directory

[Project](../README.md) · [Subject guides](README.md) · [Open questions](../OPEN_QUESTIONS.md)

Hilbert24 begins with Hughes’s combinatorial proofs and follows the development of related proof representations by his collaborators. A source note names the paper, identifies the fragment, and gives a first comparison to try. **Only classical propositional logic has mathematical results in Lean here.** The first-order import tree is preparatory. The other directories contain reading and design notes.

## Combinatorial proofs

| Logic | Where to start | What distinguishes it |
|---|---|---|
| Classical propositional | [Formal development](classical/propositional/README.md) · [Implication and negation](../Logics/Classical/Propositional/ImplicationNegation/README.md) | Graphs over fixed end occurrences. The restricted language is useful for comparing structural rules. |
| Classical first-order | [Foundations](classical/first-order/README.md) · [Monadic fragment](../Logics/Classical/FirstOrder/Monadic/README.md) | Binders, dualizers and forced dependencies. The monadic fragment also gives a route to S5. |
| Intuitionistic propositional | [Arenas and normalization](intuitionistic/README.md) | Directed structure for implication, with a translation to terms. |
| Affine, relevance and entailment | [Structural restrictions](substructural/README.md) | The role of contraction, weakening, mingle and the extra data needed for entailment. |
| Classical modal | [28 systems in the S4 tesseract](modal/README.md#classical-modal-systems) · [S5](../Logics/Modal/Classical/S5/README.md) | Relation webs for the tesseract. Hughes treats S5 through a monadic translation. |
| Constructive modal | [CK and CD](modal/README.md#constructive-modal-systems) | The disjunction-free presentation uses modal arenas. |

## Proof nets and related systems

| Family | Where to start | Comparison |
|---|---|---|
| Linear logic | [Linear fragments](linear/README.md) | Multiplicatives, additives, units, exponentials, Mix, quantifiers and the intuitionistic case |
| Noncommutative and graphical systems | [Pomset logic, BV, PiL and graphs](related/README.md) | Ordered composition, proof nets, deep inference and graphs as judgments |
| Typed calculi | [Simply typed terms and System F](related/README.md#typed-calculi) | Normalization and the separate game-semantics account of polymorphism |

## Follow the papers

| Start with | Follow the construction to |
|---|---|
| Hughes’s [classical combinatorial proofs](https://annals.math.princeton.edu/2006/164-3/p09) | His [first-order, monadic and S5 constructions](https://arxiv.org/abs/1906.11236v1) and the [decomposition results with Straßburger and Wu](https://arxiv.org/abs/2104.13124v1) |
| Heijltjes, Hughes and Straßburger’s [intuitionistic proofs](https://doi.org/10.1109/LICS.2019.8785827) | Their [normalization paper](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.FSCD.2022.19) and Acclavio and Straßburger’s [constructive modal extension](https://matteoacclavio.com/Archive/Papers/AiML2022.pdf) |
| Hughes and van Glabbeek’s [unit-free MALL nets](https://doi.org/10.1145/1094622.1094629) | Hughes and Heijltjes’s [conflict nets](https://doi.org/10.1145/2933575.2934559) and Acclavio and Manara’s [first-order study](https://lipn.univ-paris13.fr/TLLA/2025/abstracts/15-acclavio-manara.pdf) |
| Hughes’s [unification nets](https://arxiv.org/abs/1802.03224) | The [first-order additive case](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.FSCD.2019.22) with Heijltjes and Straßburger |
| Acclavio and Straßburger’s [relevance and entailment comparison](https://www.lix.polytechnique.fr/~lutz/papers/CPrelevant.pdf) | Compare the map conditions with [Ralph and Straßburger’s structural classification](https://doi.org/10.1007/978-3-030-29026-9_15) and the [modal construction](https://www.lix.polytechnique.fr/~lutz/papers/CPKfinal.pdf) |

## Reading the boundaries

The family pages identify the authors of each construction. In particular, a proof net, a graph rewrite system and a game model need different comparisons. The directory includes a few such neighboring systems because they give specific tests of proof identity. It does not attempt to enumerate every subject studied by every coauthor.

A logic may have multiple presentations. For instance, witness nets and unification nets for the same fragment share one directory. A change of calculus or proof object is recorded inside the relevant logic. The [intuitionistic first-order outline](../Logics/Intuitionistic/FirstOrder/README.md) remains a proposed extension of this project. It has no attributed classification here.

[How the directories fit together](shared/architecture.md) · [Verification](shared/verification.md)
