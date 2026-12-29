# Shortest representatives of one combinatorial proof

[Article §§12.2–12.3](../../../articles/classical-propositional/sections/12-open.tex) · [Paper, pp. 27–30](../../../articles/classical-propositional/main.pdf#page=27) · [Axiom audit](../../../scripts/classical_propositional/audit_shortest.lean) · [Python solver](../../../scripts/classical_propositional/shortest.py)

For a fixed finite unit-free target
and a combinatorial proof X over it, Theorem 12.5 gives the exact minimum
in LK\*W and ordinary full LK under either Mix policy. A finite recurrence
on labelled drawings returns the minimum or reports an empty class.
This covers the case in which the collected core uses Mix and the
representative must avoid it. Proposition 12.6 gives a direct formula
on a class where every core Mix costs three extra steps.

## 1. What is minimized

Fix the addressed conclusion Γ and the combinatorial proof X over it.
The isomorphism must preserve the map to individual literal occurrences,
even when there are repeated formulas. Count one for each axiom and each
inference, including a weakening by a formula of any size. Exchange is
implicit. All proofs are ordinary, unit-free and cut-free. Marked
intermediates do not enter the sets of competing lengths.

All names below have the prefix `PWS.LKStar.Shortest.` The definitions
`strongLengths`, `weakLengths` and `fullLengths` give sets of natural
numbers. Their Boolean argument allows Mix when true and forbids it when
false. A proof of `IsLeast` gives both a representative and a lower
bound for every competitor. This avoids assigning a minimum to an empty
class. `Optimal` asserts a common exact minimum in LK\*W and full LK.

| System | Checked result | Declaration |
|---|---|---|
| LK\*, either Mix policy | Every representative has the same length | `strong_constant` |
| LK\*W with Mix | Length of the strong core plus the number of unhit roots | `weak_minimum` |
| LK\*W with Mix, starting from X | A finite sum over the target and a decoding of X gives the minimum | `decoded_minimum`, `forest_minimum`, `finite_minimum` |
| LK\*W without Mix | Exact minimum for every positive or zero core Mix count | `DP.weak_mixfree_minimum` |
| Ordinary full LK, either Mix policy | Exact minimum with compound axioms and contraction on disjunctions | `DP.full_minimum` |
| All four choices in Theorem 12.5 | Exactness including failure of representability | `DP.solve_exact`, `DP.no_representative` |
| Both systems without Mix, under the hypotheses of Proposition 12.6 | Minimum m + 3b | `Shallow.three_per_mix` |

Length counts steps in a representative of one graph. The
[least number of schemes](finite-families.md) measures the size of a
presentation of proof identity. The two minima concern different objects.

## 2. The expansion sum for LK\*W with Mix

Let r be the number of roots of Γ. Take the expansion forest of the
hit roots given by [the join test](image.md). Add the following
contributions throughout the forest, with multiplicities.

| Expansion | Contribution before recursion |
|---|---|
| A literal with t summands | 2(t − 1) |
| A conjunction with t summands | 2(t − 1) + t, then descend into each pair of children |
| A disjunction | One per present child, then descend into those children |
| Unhit root | Zero |

If s is the total, the minimum with Mix is **r − 1 + s**. An unhit root
is included in r. For example, giving the positive endpoint of one link
a path through k left disjuncts adds k, even if the root count stays fixed.

`finite_minimum` takes a finite set D of distinct addresses equal to the
root set, a signing, and any valid decoding N. Its right-hand side is
`D.card + (∑ z ∈ D, slot (N z)) - 1`. The theorem does not require a
derivation as input. `decoded_minimum` proves existence of a decoding
for a finite, incomparable target satisfying `Image.JoinOK`. All valid
decodings give the same number by uniqueness of a least element. These
are mathematical specifications in Lean. No executable decoder or
running-time bound for decoding is claimed.

### Why pruning is optimal

For an ordinary full derivation with a axioms, w weakenings and u
other unary rules, the length is 2a − 1 + w + u and r ≤ 2a + w.
More precisely, length + 1 equals r plus the following total weight.
Charge one for conjunction and one-sided disjunction, two for
two-input disjunction and contraction, and zero otherwise. The
identity includes compound axioms.

In LK\*W pruning never increases this weight, even for an arbitrary set
of requests to discard roots. The same statement holds if Mix is
charged one as well. A conjunction may become a Mix when its side
contexts survive, and a two-input disjunction may become one-sided.
An input surviving a contraction on its own is readdressed. The final
weakenings restore exactly the unhit roots at weight zero. With the
original root count restored this proves both `gc_bound` and
`gc_mix_bound`. Isomorphic hubs give cores related by permutations,
so the length of the collected proof is fixed. `score_proof` identifies
its weight with the expansion sum.

### What forbidding Mix changes

Let J be the sum of component counts over conjunction occurrences,
restricting the source graph to each occurrence before counting. Put
b = |X|/2 − 1 − J, where |X| counts vertices. By the
[balance theorem](image.md#4-counting-mix-rules), b counts Mix rules in the core.

Write m = r − 1 + s. Any Mix-free LK\*W representative has length at least r − 1 + s + b.
The length r − 1 + s is attained without Mix **if and only if b = 0**.
The implication from left to right also handles the case where the
Mix-free class is empty. If b is positive, use the separate Mix-free image
test to decide whether any Mix-free representative exists.

## 3. The general minimum

Take a sequent Γ whose addresses are pairwise incomparable and whose
root set is finite. Let `hi : Incomp Γ`, `hf : (rootsOf Γ).Finite`
and `X : Annals Γ`. The two main equivalences are in
[LKStarShortestAnswer.lean](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarShortestAnswer.lean).

```lean
DP.solve ⟨false, false⟩ X hf = some n ↔ IsLeast (weakLengths false X) n
DP.solve ⟨true, mix⟩ X hf = some n ↔ IsLeast (fullLengths mix X) n
```

In each case `DP.no_representative` gives the equivalence between
`none` and the corresponding empty set. The first Boolean selects
full LK when true. The second allows Mix when true. The input contains
no sequent derivation, witness of minimality or choice of search depth.
`DP.answer_exact` works with any given decoding. `DP.solve_exact`
uses classical choice of a decoding whenever one exists.

### How many rounds are enough

With Mix or when b = 0, the weak minimum m already bounds the answer
from above in either system. Without Mix and with b > 0, the Mix-free
image test requires a conjunction somewhere in the target. Let d be
the smallest number of disjunctions traversed to reach a first
conjunction, allowing unhit parts of the target. Whenever there is a
Mix-free representative,

- in LK\*W the minimum lies between **m + b** and **m + 3b + 2d**,
- in full LK the same upper bound holds. The lower bound m + b
  can fail because a compound identity costs just one.

To see the upper bound, expose the selected conjunction by moving
disjunction rules down the proof. Each level costs at most two extra
inferences, even if the whole formula had been weakened in. Replace
each Mix by a conjunction with two fresh weakenings. Its two inputs
have empty drawings at the new occurrences. Recombine the b new copies
and the original occurrence by b contractions. The proof has the same
strict graph. `eliminate_cost` proves this for any weak input proof.
`mixfree_upper` applies it to the collected proof and `DP.budget_suffices`
handles all rule choices, including full LK.

### The table and why it is exact

1. Begin with the finite set K of pairs of a target address and its
   formula. To form the next premise set, also allow each pair of
   immediate connective inputs and each pair of contraction copies.
   Side occurrences keep their addresses. This is `DP.grow`.
2. The table at zero rounds is empty. At h + 1 rounds, enter legal
   identities and combine states from the h-round table on the enlarged
   set. An identity costs one. A unary or binary rule costs one plus
   the sum of the input costs. For full LK use the expanded drawing
   of a compound identity at the original cost. Allow contraction on
   a disjunction only in full LK.
3. A state records a sequent, a wire count k and a drawing labelled
   by `Fin k`. Keep **all** wires until the final comparison. For each
   identical labelled state keep only its least cost. The table contains
   no proof trees. `DP.table_sound` constructs a proof for every entry.
   `DP.table_covers` proves by induction that every proof of length at
   most h with conclusion entries in K has a state of at most its cost,
   up to a bijective change of wire labels. A round bounds the depth of
   the construction, so entries can cost more than the round number.
4. Use the upper bound as the number of rounds. Restrict to the exact
   addressed conclusion and compare the hub with X, adding empty
   drawings at the unhit roots of the decoding. `DP.matches_iff` proves
   this comparison correct. In full LK, normalization justifies the
   comparison of drawings. It need not preserve the length.

If a representative exists, the upper bound ensures that the table
covers a shortest one. Every retained cost comes from a representative,
so the least matching cost is exactly the minimum. The proof covers
competitors of arbitrary size. The Lean definitions use classical
equality and choice and are a mathematical specification.

### When the upper bound is exact

Suppose Γ consists of literals and T > 0 conjunctions of two literals.
No disjunction can occur in a proof. Therefore every axiom is literal
and every surviving wire requires its own axiom. At least J + b + 1
axioms force at least J + b binary rules, all conjunctions without Mix.
At least J + b − T contractions are needed to finish with T conjunction
roots. Thus `Shallow.layer_lower` gives a lower bound
**r − 1 + 3(J + b) − 2T** even in full LK. For b > 0 and s + 2T = 3J
it equals m + 3b. Since d = 0, `Shallow.three_per_mix` gives the common
minimum. For example, one live conjunction p ∧ q with its two negative
partners and a separate pair u, ¬u has J = T = b = s = 1. The length
goes from 5 to 8.

## 4. Examples with proofs of optimality

| Fixed graph | Minimum | Theorem |
|---|---|---|
| Figure 4, represented by U of size four and V of size three | 3 in both systems, with either Mix policy | `four_three_optimal` |
| h ≥ 1 independent literal pairs and j additional unused roots | 2h + j − 1 in both systems with Mix | `pairs_optimal` |
| Two pairs and one unused conjunction | 4 with Mix, 5 without, in LK\*W | `five_minima` |
| One link over p, ¬p, Bₖ, positive end at the separate p | 2 in both systems, with either Mix policy | `near_optimal` |
| Same sequent and negative end, positive end inside Bₖ | k + 2 in both systems, with either Mix policy | `far_optimal` |

The pairs construction uses h + 1 in Lean to ensure a positive count,
allows arbitrary repeated atoms and takes a list of arbitrary unused
formulas. In the one-link family B₀ = p and Bᵢ₊₁ = Bᵢ ∨ q.
`placement_gap` proves the two minima and identifies the actual graph
in both cases. `OneLink` gives a bijection from two endpoints, checks
the colour relation, excludes edges and specifies both paths. For k > 0,
`placement_noniso` separates the two strict classes. The Lean proof works
even if p and q name the same atom.

The endpoint argument bounds the path in the original full derivation.
No compound identity can occur under a conjunction-free conclusion,
and each introduction adds at most one to a path. Hub isomorphism
and equality of labelled drawings transfer the surviving path to a
competitor. This step does not assume that normalizing a full derivation
preserves length.

## 5. Independent computation

The [solver](../../../scripts/classical_propositional/shortest.py) follows the same rule costs
and graph comparison. To try the live conjunction example, run this
from the repository root in Python.

```python
from scripts.classical_propositional.shortest import solve

result = solve([('&', 1, 2), -1, -2, 3, -3],
               [((0, 0), (1,)), ((0, 1), (2,)), ((3,), (4,))],
               [(0, 2)], full=False, mix=False)
assert result.length == 8
print(result.proof)
```

The input promise is a genuine Annals proof. Signed nonzero integers
denote literals, and `('&', A, B)` and `('|', A, B)` are the connectives.
A site starts with a zero-based root index followed by the branch path.
Pair i gives the sites of vertices 2i and 2i + 1. Edges use these vertex
indices. The result includes a witness in [lk_weak.py](../../../scripts/classical_propositional/lk_weak.py)
syntax, the weak minimum with Mix, the core Mix count and the ceiling.
An empty class returns `None`.

The Python version requests premise contexts of the specified target
and processes possible lengths in increasing order. It memoizes one
witness per labelled lax drawing at each context and length. Each
recursive request decreases the length, which equals the current
context size minus one plus the remaining excess. The Lean theorem
proves the mathematical recurrence. This Python implementation is
independent and has no formal refinement proof.

The [regression cases](../../../scripts/classical_propositional/check_shortest.py) include these
computed values. Each pair of columns uses the same graph.

| Example | LK\*W with Mix | LK\*W without | LK with Mix | LK without |
|---|---:|---:|---:|---:|
| Two independent literal pairs | 3 | none | 3 | none |
| Add an unused conjunction as a fifth root | 4 | 5 | 4 | 5 |
| Put the unused conjunction in the other disjunct of a hit root | 4 | 6 | 4 | 6 |
| Live conjunction with a separate pair | 5 | 8 | 5 | 8 |
| Three pairs and an unused root (u ∧ u) ∧ u | 6 | 8 | 6 | 8 |
| Identity on p ∨ q | 4 | 4 | 1 | 1 |

The middle three cases with one core Mix cost one, two and three
additional steps respectively. The tests also cover an Annals proof
that fails the join test, both endpoint placements for k = 0 through
4, and two compound identities followed by contraction on a disjunction.
In the latter example the weak expansion sum gives length 10 with Mix.
Full LK costs 4 with Mix and 7 without it.

For a wider check, `small_derivations(4, atoms=(1, 2), extra=(3,))`
supplied 5,618 inputs. Both systems were tested with Mix for each input
and without Mix for every input that used no Mix. All 22,168 returned
witnesses passed checks on the conclusion, length, permitted rules and
strict graph. The weak answers with Mix also agreed with collection.
These bounded tests exercise the implementation only.

## 6. Source files and checks

| Module | Contents |
|---|---|
| [LKStarShortestSize.lean](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarShortestSize.lean) | Root support and the exact accounting identity |
| [LKStarShortestCore.lean](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarShortestCore.lean) | Pruning inequalities, length sets and optimality of collection |
| [LKStarShortestForest.lean](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarShortestForest.lean) | Recursive score, realization and least length from any decoding |
| [LKStarShortestMix.lean](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarShortestMix.lean) | Finite sum, Mix criterion and the sharp five-root example |
| [LKStarShortestDepth.lean](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarShortestDepth.lean) | Path length in ordinary full LK |
| [LKStarShortestExamples.lean](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarShortestExamples.lean) | Root-bound equality and the pair construction |
| [LKStarShortestGap.lean](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarShortestGap.lean) | Arbitrarily large gap on a fixed three-root target for each k |
| [LKStarShortestReserve.lean](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarShortestReserve.lean) | Costs for combining empty conjunction copies and replacing Mix |
| [LKStarShortestUpper.lean](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarShortestUpper.lean) | Exposure under disjunctions and the quantitative upper bound |
| [LKStarShortestRules.lean](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarShortestRules.lean) | Permitted rules and length sets for both calculi |
| [LKStarShortestStock.lean](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarShortestStock.lean) | Finite sets of possible input addresses and formulas |
| [LKStarShortestCell.lean](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarShortestCell.lean) | Drawing states and operations for the rules |
| [LKStarShortestTable.lean](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarShortestTable.lean) | Recurrence, minimum cost per state and soundness |
| [LKStarShortestCover.lean](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarShortestCover.lean) | Coverage up to relabelling with no increase in cost |
| [LKStarShortestTarget.lean](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarShortestTarget.lean) | Comparison to a decoding over the original target |
| [LKStarShortestScan.lean](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarShortestScan.lean) | Round bound and comparison at the last round |
| [LKStarShortestAnswer.lean](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarShortestAnswer.lean) | Exact value and empty-class theorems |
| [LKStarShortestShallow.lean](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarShortestShallow.lean) | Conjunction counts on a single layer of roots |
| [LKStarShortestSharp.lean](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarShortestSharp.lean) | Lower bound and the exact three-step surcharge per Mix |

Reproduce from the repository root with Lean and Mathlib 4.36.0.

```powershell
lake build
lake env lean scripts/classical_propositional/audit_shortest.lean
python -B articles/classical-propositional/check_names.py
python -B scripts/classical_propositional/check_shortest.py
```

The [verification guide](verification.md) gives the expected audit output.
See [open questions](../../../OPEN_QUESTIONS.md#4-further-directions) for
the distinction between the general recurrence and a direct formula.
