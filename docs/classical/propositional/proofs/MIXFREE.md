# Permutations and collection without Mix

In LK\* every permutation preserves the number of Mix rules. In LK\*W
there is a pair of five-node proofs with the same graph that rotations
and whole-subproof collection can connect only by going through Mix.
Here the restriction concerns every proof along the path. The pair does
admit a path using [marked moves](../local-moves.md#5-without-the-mix-rule).

## 1. Which paths count?

Use the addressed proof trees `Perm.PT` and `Weak.WPT`. A tree is **Mix-free** if the
number `m` of occurrences of the Mix constructor anywhere in it is zero. Count each
inference, including an axiom, as one node. Exchange in a list derivation is absorbed in
the addresses by `Perm.erase`.

Fix an addressed sequent `Γ`. A path is the equivalence closure of single contextual steps
on the **subtype** of derivations satisfying the stated restriction and proving `Γ`.
This fixes every intermediate sequent, including its addresses. In particular the closure
is taken after restricting the vertices. A reversed edge has the very same endpoints.

* In LK\*, use [Perm.Step](../../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarPerm.lean), the 24 permutation families, on
  derivations with exactly `k` occurrences of Mix. Write `StarPath Γ k`.
* In LK\*W, use [Weak.Move](../../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarWCanon.lean) on derivations with at
  most `k` occurrences of Mix. Write `WeakPath Γ k`. Its generators are a rotation and
  replacing a good subproof by its garbage collection, under any proof context. The latter
  is a whole-subproof equation. The path has no marks or empty proofs.
  The rotations use each premise once and preserve the side of each logical input.
  In particular there is no exchange of conjunction inputs, even for equal formulas.
  Weakening can enclose a rotation but is absent from the unary rotation rules.
* At `k = 0` both definitions require a Mix-free path. The bound concerns each intermediate
  proof individually. There is no bound on path length, proof size, or inverse moves.

CP isomorphism always fixes the target. In LK\* this is `Perm.CPIso` on the addressed
drawings, or Hughes's data for the original list derivations. In LK\*W it is `Weak.HubIso`,
equivalently isomorphism of the [Annals data](../../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarWAnnals.lean)
over the graph of the **entire** `Γ`, even when excision removes roots.

For example, take `d ∧ d` at `[0]` and two occurrences of `d̄` at `[1]` and `[2]`.
One proof links the left conjunct to `[1]` and the right conjunct to `[2]`.
The other reverses those links. Exchanging the two negative target vertices would
identify the drawings. The fixed target distinguishes the partner of the left conjunct,
as required by the fixed target.

## 2. LK\* preserves the number of Mix rules

**[Theorem 1](../../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarMixFree.lean#L126).** For proofs `t,u` of `Γ` with `m(t) = k`,

```
CP(t) ≅ CP(u)  ↔  EN(t) ≅ EN(u)  ↔  StarPath Γ k t u.
```

No hypothesis on `m(u)` is needed. At zero this answers the question about paths without Mix.

**Proof.** Readdressing preserves the tree of rules. Each root permutation uses each
premise once on each side and has equally many displayed Mix rules on both sides. This
includes contraction associativity and exchange by the readdressing observation. In a
context, the same count is added to either side. Thus each step preserves `m` in both
directions. It also preserves `Proves · Γ` by `Step.proves_iff`. Lift any equivalence
chain starting at `t` to the subtype, using these two invariants at a reversal or a join.
Forgetting the subtype gives the converse. Apply [completeness](../../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarCanon.lean).
For a list derivation, induction on `Perm.toPT` with arbitrary root addresses shows that
erasure preserves the count. The Annals statement follows from `Perm.annalsIso_iff_permEq`.

The completeness proof may use its Mix lemmas internally. The count is an invariant of
the path it produces, so there is no need to repeat the induction on last rules.

## 3. LK\*W and the number of Mix rules needed by collection

Put `r(p) = m(core p)`, where `core` is [excision at the empty forced set](../../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarWPadding.lean).
It is a nonempty LK\* proof. Its conclusion can be smaller than `Γ`.
Padding adds only weakenings, so `m(gc p) = r(p)`.

**[Theorem 2](../../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarWMixFree.lean#L88).** For LK\*W proofs `p,q` of `Γ`,

```
CP(p) ≅ CP(q)  ↔  PermEq (core p) (core q).
```

In particular isomorphism implies `r(p) = r(q)`. If `m(p), m(q), r(p) ≤ k`, then

```
CP(p) ≅ CP(q)  ↔  WeakPath Γ k p q.
```

Taking `k = 0` gives Mix-free canonicity whenever the endpoints are Mix-free and one
core is Mix-free. For larger `k` this gives an upper bound. It can overestimate the
least bound. For example, the empty path from `P` in §4 to itself has bound zero,
although `r(P) = 1`.

**Proof.** The forward core implication is `HubIso.core_perm`. In the other direction
the core path proves equality of the two strong conclusions. Since the original sequents
also agree, `dead_eq` gives the identical list of padding roots. Every intermediate core
`v` proves `(core p).concl` by `Step.proves_iff`. Thus `strong v` is well formed and
has that same conclusion, a subsequent of `Γ`. The sorted list `dead p` contains exactly
the missing roots, without repetitions. By `restore_spec`, the padded proof
`restore Γ (dead p) (strong v)` is well formed and has conclusion `Γ`, whose addresses
are incomparable. Lift each step with `strong_move` under those weakenings. The result
connects `gc p` to `gc q`. Add collection at `p` and reverse collection at `q`. This gives
the converse by soundness of the generators. By Theorem 1 the entire middle path has exactly `r(p)` Mix rules.
Both outer edges meet the stated bound. Conversely any restricted path forgets to
`ExcEq`, so soundness gives isomorphism.

### A failed shortcut tested in Python

Count components on the live **wires**, joining wires when some ends are adjacent.
The count need not equal `r + 1`. Start with the five-node proof `P` below. For a fresh
root `y` put `z = 0::y` and transport its two negative literals to `0::z` and `1::z`.
Join them by disjunction at `z`, then conjoin that formula with the positive end of a
third, fresh axiom at `1::y`. The resulting eight-node proof is Mix-free. Both old
wires are adjacent to the third one. The core still uses one Mix below the disjunction.
The Python check confirms this. This auxiliary example is
outside the Lean claims. Connectivity alone would
give the wrong criterion for when the collected proof is Mix-free.

## 4. A smallest failure for the restricted generators

Take three distinct atoms `d,e,a`, numbered 0, 1, 2. The fixed root addresses are
`[0], [1], [2], [3], [4]` in the order displayed. Put `x = [4]`.

```
Γ₀ = d, d̄, e, ē, a ∧ a
D  = ax_d([0],[1])                  E = ax_e([2],[3])
P  = ∧_x(W[a]_{0::x} D, W[a]_{1::x} E)
Q  = ∧_x(W[a]_{0::x} E, W[a]_{1::x} D)
```

**[Theorem 3](../../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarWMixFree.lean#L607).** These are Mix-free proofs of `Γ₀` with isomorphic Annals data.
There is a path with at most one Mix per proof and no path with zero. Any pair with
the same failure has at least five nodes in **each** endpoint.

**Isomorphism and the upper bound.** The two weakenings have no tokens. Each hub
has the same two wires with the same signed images and no edges. Equivalently the
two cores are `Mix(D,E)` and `Mix(E,D)`. Collection, commutativity under the common
weakening, and reverse collection give the path with bound one.

**Why no Mix-free detour works.** Read the axiom atom names from left to right,
ignoring addresses and unary rules. Call this list the word of a tree. We show that
every Mix-free path from `P` keeps the word `[d,e]`.

1. Every occurrence in a proof of `Γ₀` traces to a subformula of `Γ₀`. In particular
   no disjunction and no negative `a` occurs. Every conjunction has both inputs
   equal to the positive literal `a`. No axiom can have atom `a`. This holds for
   intermediate proofs of any size.
2. In every such subproof, pruning with a forced set meeting the sequent only at
   `a` or `a ∧ a` preserves all axioms in order, removes all roots of those two
   forms, and replaces every conjunction by Mix. For the induction, axioms survive,
   weakening disappears and contraction passes the condition to its two copies.
   Rebuilding a contraction can remove or readdress a copy without changing the word.
   At a conjunction each input disappears even when unforced. Forcing it on the
   second pass is allowed by the same hypothesis. Both subtrees remain nonempty,
   so their join is a genuine Mix. Padding does not affect the word.
3. Consequently a collection edge allowed in a Mix-free path preserves the word
   in either direction. In fact the collected subproof can contain no conjunction
   before collection, since each would have produced a Mix. This argument also
   applies to the larger endpoint of an inverse move, by step 1.
4. A rotation preserves the number of axioms. A rotation between two conjunctions
   needs three nonempty premises and hence at least three axioms, in either direction.
   All rotations mentioning Mix are excluded. Every remaining rotation preserves the
   word, including both contraction readdressings. Contexts concatenate the unchanged
   side words. Starting with two axioms, induction therefore keeps exactly the original
   two-letter word throughout. The word of `Q` is `[e,d]`.

**[Minimality](../../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarWMixFree.lean#L236).** In any good Mix-free input, even with an arbitrary forced set, every
Mix in the pruning result comes from joining two nonempty surviving premises of a
conjunction. Unary rebuilding, readdressing and retaining a live conjunction create no
Mix. Consider the node creating one such join.

* On the side whose conjunct has disappeared, a bare axiom would either retain that
  input or disappear completely. It cannot leave a nonempty remainder missing the input.
* On the opposite side the algorithm forces the input dead. This deletes a bare
  axiom because the input address must be one of its ends.

Each premise therefore has at least two nodes. A Mix in the core costs at least
`1 + 2 + 2 = 5` nodes. If either endpoint is smaller, equality of the core counts and
Theorem 2 at zero give a Mix-free path. This lower bound allows arbitrary formulas,
fresh addresses and arbitrarily large intermediate derivations.

## 5. What this says about other moves

The five-node pair separates the **specified** generators. One could add a sound
equation swapping the two side proofs across a conjunction of two weakenings. Keep
the weakenings on their original sides. On good instances, the two input drawings
are empty at the chosen conjuncts, so no cross edge is created. The other roots
carry exactly their old drawings after swapping the wire tags. Compositionality
preserves this isomorphism in every context. This extra equation would connect the
pair. A separate argument is needed for arbitrary finite schemes.

For an obstruction that applies to entire families of schemes see
[finite families](../finite-families.md). The Lean files are
[LKStarMixFree.lean](../../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarMixFree.lean)
and [LKStarWMixFree.lean](../../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarWMixFree.lean).
The example and its size bound are `Obstruction.five_node_pair` and
`obstruction_size`. The independent checks are in
[check_mixfree.py](../../../../scripts/classical_propositional/check_mixfree.py).
