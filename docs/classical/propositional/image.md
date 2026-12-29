# Which combinatorial proofs come from sequent proofs

A combinatorial proof is given as a graph over a fixed sequent. This document says how to decide from the graph
alone whether a sequent proof translates to it, how many Mix rules such a proof needs, and what the test costs.
The sequent has no constants here. [Units](units.md) adds ⊤ and ⊥.

The names are in `PWS.LKStar.Image` unless stated otherwise. The calculi are those of [Sequent calculi](sequent-calculi.md).

## 1. The test

Let X be a combinatorial proof over the sequent Γ. Every vertex of X lies over an occurrence of a literal in Γ.
Equal formulas at different places of Γ stay different occurrences.

* **`Covers X`** Every formula of Γ has a vertex over it. A disjunct inside a formula may be unused.
* **`JoinOK X`**, the *join test*. For each occurrence of A ∧ B in Γ, also inside larger formulas, take the subgraph
  induced by the vertices over it, with isolated vertices. In each connected component K
  * some vertex lies over A and some vertex over B, and
  * every vertex of K over A is adjacent to every vertex of K over B.

An occurrence without vertices has no components and passes. Edges between two vertices on the same side are allowed. They count when
the components are formed, so they cannot connect two different joins without being noticed.

The idea is that each component is the trace of one ∧-rule. Such a rule joins all vertices over A in its left premise to all
vertices over B in its right premise.

`joins X` is the number of components, summed over all occurrences of ∧ in Γ. Write n for the number of vertices of X.

## 2. The theorems

X comes from a proof π if the translation of π is isomorphic to X over Γ. All statements are equivalences.

| X comes from | iff | Theorem |
|---|---|---|
| a proof in LK\* | `Covers X` and `JoinOK X` | `strong_image_iff`, for lists of formulas `list_image_iff` |
| a proof in LK\* with exactly k Mix rules | the same and n = 2(1 + `joins X` + k) | `strong_image_mixes_iff`, `list_image_mixes_iff` |
| a proof in LK\* without Mix | the same with k = 0 | `strong_image_mixfree_iff`, `list_image_mixfree_iff` |
| a proof in LK\*W | `JoinOK X` | `weak_image_iff` |
| a proof in LK | `JoinOK X` | `full_image_iff` |
| a proof in LK\*W or LK without Mix | `JoinOK X`, and Γ contains an ∧ anywhere or n = 2 | `weak_image_mixfree_iff`, `full_image_mixfree_iff` |

So in LK\* the graph determines the number of Mix rules. With weakening Mix is almost redundant. One conjunction in Γ is enough to
avoid it, even if no vertex lies over it.

The statement for full LK reads as follows, where `Weak.target Γ` is the graph of the sequent.

```lean
theorem full_image_iff (hi : Perm.Incomp Γ)
    (hf : Set.Finite {z | Γ z ≠ none})
    (X : PWS.CombinatorialProof (Weak.target Γ) Weak.Site.label) :
    (∃ (p : Full.FPT) (hp : Full.FProves p Γ) (op : p.Ordinary),
      X.toData.Iso (Full.toCombinatorialProof hp op).toData) ↔ JoinOK X
```

`Perm.Incomp Γ` says that the addresses of the formulas do not overlap, and the second hypothesis that Γ is finite. Neither says
anything about provability. The input X is a genuine combinatorial proof. The test does not check
Hughes's conditions on an arbitrary graph.

Both conditions are invariant under isomorphisms over Γ (`joinOK_of_iso`, `covers_of_iso`, `joins_iso`).

## 3. How the proof goes

**From proofs to graphs.** The hub of a proof with weakening is the drawing of its garbage-collected core, which is a proof in LK\*
(`core_decode`, `collected_drawing`). In a proof in LK\* every ∧-rule gives one component (`test_extract`).

**From graphs to nets.** If X passes the test, a raw expansion forest is built from it. At a conjunction it has one witness for each
component. At a disjunction it uses a default exactly on an unhit side. The recursion works because the test survives the
restriction to a component (`Test.keep`). The result has exactly the vertices, edges, colours and leaves of X (`reconstruction`).

**From nets to proofs.** `sequentialize_at` and `sequentialize_all` turn the forest into a proof, from the bottom upwards.

1. Open a root disjunction. If a root has several witnesses, split them into two parts by a contraction.
2. If all roots are literals, the proof consists of axioms and Mix rules.
3. Otherwise every root is a literal or a single witness of a conjunction. Treat each conjunction as a pair of *ports*, one for each
   conjunct, and link two ports of different conjunctions if an axiom link goes from one to the other. The next lemma finds a
   conjunction that can be introduced last, and it tells how the context splits.

> **Matched bridge** (`Ports.matching_split`). Take a nonempty finite set of pairs of ports and a symmetric relation between ports.
> Suppose that no nonempty set of the pairs can be perfectly matched by the relation. Then the ports have a colouring with
> two colours in which related ports have the same colour, and the two ports of each pair have the same colour except for exactly one pair.

This is a form of Kotzig's theorem on graphs with a unique perfect matching. It is proved by induction on the number of pairs. A maximal chain of
pairs either ends at a port without relations or closes to an odd cycle, which is contracted (`Chain.two_ways`,
`Chain.blossom`, `Blossom.expand`). The hypothesis holds because X is nicely coloured (`Raw.free`). A forbidden
matching would choose one link for each matched pair of ports, and the union of these links would induce a perfect matching in X.

The measure for the recursion is the rank of the formula at each token plus one for each token beyond the first at a root.

**Unused formulas.** For LK\*W and LK the unused formulas of Γ are added by weakening (`restore_core`). For LK, `Full.ofW` gives an ordinary proof with the same
combinatorial proof.

## 4. Counting Mix rules

**In LK\*.** Each axiom gives one link. A proof is a tree with the axioms as leaves, so the number of axioms is one more than the number of
rules with two premises. The number of ∧-rules is `joins X`. This gives n = 2(1 + `joins X` + k) (`wire_balance`,
`strong_balance`, `list_balance`). For a proof with weakening the same count holds for its core (`weak_balance`).

**With weakening.** Let Γ contain a conjunction. A Mix rule can be replaced by an ∧-rule on two weakened conjuncts, and the
additional copy of the conjunction is contracted. If the conjunction lies below disjunctions, these are opened first (`open_or_any`,
`eliminate_tensor`, `eliminate_mixes`). The construction works directly in LK\*W and allocates fresh addresses for the copies (`Code.interpret`,
`Code.noMix`). Conversely, without a conjunction in Γ a proof without Mix has a single axiom, so n = 2 (`single_wire`, `two_vertices`).

## 5. The cost of the test

`Cost.joinTest` is one program for all inputs. It decides `JoinOK` in at most 270 s n² steps, where n is the number of vertices and s
the number of occurrences of subformulas in Γ (`Cost.joinTest_cost`). The exact number of steps is s(135n² + 110n + 17) + 8. No
number in the run exceeds s + n (`Cost.joinTest_numbers`). By `Cost.joinTest_decides` the program decides whether X comes from a proof in LK, and
`Cost.joinTest_listed` is the version for lists of formulas.

The program is written in a small language with arrays and loops (`PWS.LKStar.Steps`). The number of rounds of a loop is fixed when it starts. Every
array access, comparison, case distinction, assignment and round takes one step. There is no arithmetic.

The input consists of s, n, the adjacency matrix, the number of the literal below each vertex, and for each occurrence of a subformula its connective, the start
of its right part and its end. `Cost.exists_lists` and `Cost.load_input` show that these hypotheses can be satisfied.

The program does not search for components. For a conjunction A ∧ B it assigns to each vertex over A its last neighbour over B, and to each vertex
over B the vertex that its last neighbour over A got. The conjunction passes iff these neighbours exist, adjacent vertices have the same
value, and vertices on different sides with the same value are adjacent (`Cost.good_iff_cut`).

*Not formalized:* a check that the input is a combinatorial proof, the test for `Covers`, a bound on space, and the cost of the construction of a sequent proof.

## 6. Examples

**Bracketing matters.** Take five positive vertices p₁, p₂, q₁, q₂, r. Join r to the other four, and add the edges p₁–q₁ and p₂–q₂.
Each vertex has an isolated negative partner. This is a combinatorial proof over both of the following sequents, whose
graphs are isomorphic.

| Sequent | Join test | Theorem |
|---|---|---|
| (p ∧ q) ∧ r, p̄, q̄, r̄ | passes, and one Mix rule is needed | `Examples.left_realized`, `Examples.left_full` |
| p ∧ (q ∧ r), p̄, q̄, r̄ | fails, since p₁ and q₂ are connected through r and not adjacent | `Examples.right_fails`, `Examples.right_rejected` |

**Unused parts.** An axiom with an additional unused literal root has no proof in LK\* and has one in LK\*W and LK (`Examples.unused_root_rejected`,
`Examples.unused_root_weak`, `Examples.unused_root_full`). An unused disjunct inside a root that is hit is no obstacle for LK\* (`Examples.unused_disjunct`).

**Mix rules** (`MixExamples`).

| Theorem | Example | Answer |
|---|---|---|
| `four_rejected` | Two axioms side by side, four literal roots | One Mix rule in LK\*. No proof without Mix, also with weakening |
| `five_accepted` | The same with an unused conjunction | Without Mix in LK\*W and LK. LK\* has no proof |
| `hidden_accepted` | All roots hit, the only ∧ under two disjunctions | Two Mix rules in LK\*, none with weakening |
| `contracted_accepted` | Two ∧-rules contracted onto one occurrence | `joins` is 2, and LK\* needs one Mix rule |
| `bad_brackets` | The second bracketing above | No proof at all, although there is an ∧ |

Hughes's ten-vertex proof over p̄ ∧ p̄, q̄, (q ∨ q) ∧ ((p ∧ q) ∨ r) also fails the test. See [Hughes and McKinley](hughes-and-mckinley.md).

## 7. A recognizer in Python

[g6_image.py](../../../scripts/classical_propositional/g6_image.py) implements the test with a component search. It is tested, not verified.

```python
from scripts.classical_propositional.g6_image import recognize, recognize_mix

# p, ¬p, q with one link: q is unused
r = recognize((1, -1, 2), [(0,), (1,)], [])
assert not r.lkstar and r.weak_and_full

# two links over p, ¬p, q, ¬q, without and with an unused conjunction
sites = [(0,), (1,), (2,), (3,)]
a = recognize_mix((1, -1, 2, -2), sites, [])
b = recognize_mix((1, -1, 2, -2, ('&', 3, 4)), sites, [])
assert a.lkstar_mixes == 1 and not a.weak_and_full_mixfree
assert b.lkstar_mixes is None and b.weak_and_full_mixfree
```

A positive integer is a name and a negative one its negation. A compound formula is a triple with the connective `'&'` or `'|'`. A vertex is given by
the index of its root and the path to its literal, with 0 for left and 1 for right. The last argument is the list of edges.

## 8. Modules

| Module | Content |
|---|---|
| [LKStarG6Match](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarG6Match.lean) | The lemma on the matched bridge |
| [LKStarG6List](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarG6List.lean), [Raw](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarG6Raw.lean), [Ports](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarG6Ports.lean), [Seq](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarG6Seq.lean), [Address](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarG6Address.lean) | Sequentialization of raw forests: `Raw`, `split_tensor`, `build_of_raw`, `sequentialize`, `Ready`, `sequentialize_all` |
| [LKStarG6Test](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarG6Test.lean), [Piece](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarG6Piece.lean), [Recover](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarG6Recover.lean), [Sign](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarG6Sign.lean), [Decode](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarG6Decode.lean) | The test and the recovery of the forest: `Test`, `together_iff`, `test_iff_recovers`, `JoinOK`, `Covers`, `reconstruction` |
| [LKStarG6Core](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarG6Core.lean), [Trace](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarG6Trace.lean), [Image](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarG6Image.lean) | The three image theorems for addressed sequents |
| [LKStarG6Slots](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarG6Slots.lean), [Flat](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarG6Flat.lean), [Listed](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarG6Listed.lean) | The version for lists of formulas |
| [LKStarG6Triangle](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarG6Triangle.lean), [Brackets](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarG6Brackets.lean), [Unused](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarG6Unused.lean) | Examples |
| [LKStarG6MFComponents](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarG6MFComponents.lean), [Tensors](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarG6MFTensors.lean), [Mass](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarG6MFMass.lean), [Balance](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarG6MFBalance.lean) | `joins` and the exact count in LK\* |
| [LKStarG6MFLiteral](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarG6MFLiteral.lean), [Codes](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarG6MFCodes.lean), [Eliminate](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarG6MFEliminate.lean), [Examples](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarG6MFExamples.lean) | `HasConj`, elimination of Mix with weakening, examples |
| [LKStarG6Steps](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarG6Steps.lean), [Table](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarG6Table.lean), [Program](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarG6Program.lean), [Cost](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarG6Cost.lean) | The program and its cost |

[audit_g6_cost.lean](../../../scripts/classical_propositional/audit_g6_cost.lean) also runs the program on four examples. The Python checks are described in [Experiments](experiments.md).
