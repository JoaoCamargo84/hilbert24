# Recovering witnesses and permuting rules in LK\*

For a fixed sequent in unit-free LK\*, the graph, the expansion forest
and the derivation modulo the 24 permutation families determine each
other. This note gives the recovery argument and the equations.
See also [the last-rule proof](G4_PROOF.md) and
[the enumeration of small derivations](../experiments.md#permutations-in-lk).

## What Lean checks

[Logics/Classical/Propositional/ProofsWithoutSyntax/LKStar.lean](../../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStar.lean) is part of the default
build. All names below are in `PWS.LKStar`. The reference is McKinley's
[Canonical proof nets for classical logic](https://arxiv.org/abs/1203.4084v1), Figs. 1 and 8 and §5.1.

- `Deriv Γ` uses an ordered list of formula occurrences. `Swap` specifies an adjacent
  exchange at a particular depth, even for identical formulas. Contraction sees two
  distinct input slots. Its type excludes disjunctions. There are no units, cuts or
  free weakenings.
- `p.Wire` has one inhabitant for each axiom of `p`. A binary rule tags the names
  from each premise with its side. A signed wire is a token. Its mate has the same
  name and opposite sign.
- `I` traces tokens into a tuple of graphs, one per root. A vertex records its token
  and the left/right path in that root. At `∧` only the two principal occurrences
  contribute new cross edges. No edge crosses roots. Its stored orientation is
  fixed by the two paths. `CPIso` acts by renaming wires. The theorem
  [`cpDataIso_iff_cpIso`](../../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarAnnals.lean) proves this is
  exactly isomorphism of the Annals data on the image of `I`.
- `EN` builds a typed forest. A literal has a nonempty multiset of wires, a conjunction
  a nonempty multiset of pairs of trees. A disjunction has a left, right or two-sided
  annotation. `IsExpansionNet` requires derivability with bijectively named wires.
  `NetIso` renames wires once for the entire forest.
- `E` works directly on typed forests. It joins the two subtrees of each individual
  conjunction witness. It adds no edges between witnesses of a sum. The induction
  `direct_eq_extract` compares the two computations for arbitrary axiom labels.
  `I_eq_E_EN` gives equality with the same names, `I_iso_E_EN` gives isomorphism,
  and `E_respects_iso` yields `cpIso_of_netIso`. The lemmas `I_count_token` and
  `EN_count_token` count each signed wire exactly once.

| Checked example | Lean declaration | Test |
|---|---|---|
| Remark 4, pp. 21–22 | `Examples.remark4`, `Examples.remark4_data` | Contract y,z first or x,z first in the three negative occurrences paired with (a ∧ a) ∧ a. The resulting Annals proofs are isomorphic. |
| §5.1.1, pp. 26–27 | `Examples.section511`, `Examples.section511_data` | Both proofs have the same four N-net links. Over the first formula one proof has two disjoint edges, the other four edges. The Annals proofs are non-isomorphic. |
| Example 9, p. 21 | `Examples.peirce_net`, `Examples.peirce` | Check the annotation in (21), then derive the single formula ((¬p ∨ q) ∧ ¬p) ∨ p. |

## Isomorphism in the sense of Annals Definition 4.1

[LKStarAnnals.lean](../../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarAnnals.lean) proves

```lean
theorem cpDataIso_iff_cpIso (p q : Deriv Γ) :
    (toData p).Iso (toData q) ↔ CPIso (I p) (I q)

theorem cpDataIso_iff_netIso (p q : Deriv Γ) :
    (toData p).Iso (toData q) ↔ NetIso (EN p) (EN q)
```

**Part A.** `toFm` translates formulas into the Annals syntax. `seqGraph Γ` is
the disjoint union of their labelled graphs. The target is fixed pointwise,
including the slots of repeated formulas. `PWS.CPData.Iso` quantifies over all
bijections preserving undirected adjacency, the colour relation and the map
to this target. Three facts recover the information used by `CPIso`.

1. `flatten` prefixes each path with its root slot. `I_has_leaf` gives each
   signed token a unique target vertex. The map `leaf` selects that vertex
   by classical choice. The label fixes polarity (`leaf_sign`), so a bijection
   preserving colours over the target acts by a single bijection of axiom
   names on both signs (`wire_of_iso`).
2. Every edge is stored once (`I_edges_nodup`, `I_edge_asymm`). The first bit
   at which the target paths differ determines its orientation (`I_edge_iff`).
   Thus the undirected relation and the map recover the edge multiset.
3. Splitting the flattened graph at the slot prefixes recovers the original
   tuple of graphs. This gives the first equivalence. Composition with
   `cpIso_iff_netIso` gives the second.

**Part B.** `toCombinatorialProof` constructs a `PWS.CombinatorialProof`.
Forgetting its proof fields gives `toData` by reflexivity. The theorem
`annalsIso_iff_netIso` states this equivalence directly for these proofs.

- `proofGraph_nice` proves that the source is a nicely coloured cograph.
  Each principal root forms a portion because no edges leave it. Conjunction
  fuses the two portions, and Mix fuses empty portions. Both cases use
  Hughes's Lemma 5.6 (`fusion_nice_cograph`).
- `proofGraph_skew` proves skew lifting. For a target across a conjunction,
  pick an image in the opposite child. If it is adjacent to the target,
  a skew lift within that child supplies a non-neighbour instead.
  `proofGraph_axiomatic` checks that the two ends of every wire map to dual literals.
- `seqGraph_true` applies `PWS.combinatorial_soundness` to the constructed proof.
  Consequently `sequent_valid` gives a true formula in the sequent under every valuation.

## Witness recovery and injectivity

[LKStarRecovery.lean](../../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarRecovery.lean) proves the equivalence
in `PWS.LKStar.cpIso_iff_netIso`. Its main step is to identify the witnesses
of a contracted conjunction even when several tokens map to the same leaf.

Fix a conjunction A ∧ B and its extracted graph g. Keep only edges from a token
whose leaf path begins on the left to one whose path begins on the right.
`Graph.CrossConnected` is the equivalence closure of this relation. Thus it allows
traversal of an edge in either direction. The components of interest start at
tokens in g.

1. **One witness gives one connected piece.** Every active tree contains a token
   (`extract_nonempty`). A witness contributes all edges between its two nonempty
   sides. Tokens on opposite sides are adjacent and tokens on the same side have
   a common neighbour.
2. **A path cannot change witnesses.** In a sum with no repeated signed wire,
   different summands have disjoint token sets. Every edge has both endpoints
   in the summand that contributed it (`extract_closed`). Membership in a given
   summand is therefore invariant along a path.
3. **The component recovers the whole witness graph.** For any token x of a
   witness, `witness_recovery` identifies its component with the witness's token
   set. Restrict the **original** graph g to that component. This restores the
   leaf paths and the internal edges of both children. `existsUnique_witness`
   gives exactly one such witness for each component.

To compare two sums extracting to g, choose any token of a witness in the first
sum. Its component finds a matching witness in the second sum. Split the paths by
their first bit and remove that bit. The child vertex records determine the cross
product to cancel, and the remaining edges separate by child (`Graph.fork_injective`).
Induction on the two smaller formulas identifies the witness trees. Cancel this
matched pair from the two multisets and continue. No ordering of witnesses is used.

At a disjunction the same path split determines the two children, with an empty
side identifying a default weakening. At a literal the vertex records determine
the multiset of wires. This proves `extract_injective` for individual trees and
`E_injective` for forests whenever the extracted signed wires are distinct.

Finally `E_rename` moves a given wire bijection through extraction, so the same
bijection witnesses net isomorphism by `E_reflects_iso`. The token count from G1
supplies distinctness for every derivation (`EN_nodup`). Together with
`I_eq_E_EN` and `cpIso_of_netIso` this proves both directions of the equivalence.

The exclusion of units matters twice. A tokenless child would defeat the
complete bipartite connectivity argument and could be indistinguishable from
a missing disjunct.

## The 24 permutation families

Take the equivalence generated in all proof contexts by the following moves, on
proofs with the same occurrence routing conventions as the search. Before applying
these equations to `Deriv`, identify presentations that differ only in the sequence
of adjacent exchanges implementing the same routing. In particular, exchanging two
identical formulas can change the routing.

1. **Unary with unary.** For `U,W ∈ {∨₀, ∨₁, ∨, C}`, exchange the consecutive
   inferences at independent occurrences. These include C/C on two different
   occurrences. In the addressed tree neither principal address may be a prefix
   of the other.
2. **Unary with binary.** Commute any of the four unary rules with ∧ or Mix on
   either premise, leaving the other premise intact. The unary rule must act in
   the side context. Its inputs must lie together in the chosen premise when
   moving it upwards.
3. **Binary with binary.** Rotate ∧/∧ or ∧/Mix. Write the lower inference as R,
   its premise i as S, and choose premise j of S. Replace S inside R by its
   premise j, then put the resulting R in slot j of S. Each of the three original
   subproofs occurs once. Preserve the side of every logical input. For R = ∧,
   the premise j must contain R's required conjunct. For R = Mix either premise
   works. Logical principal occurrences must be independent.
4. **Structural equations.** For C on one occurrence include both swapping the
   two copies and regrouping `((x,y),z) ↔ (x,(y,z))`. Update the addresses of
   all descendants of each copy. Include the same two equations independently
   for Mix on its ordered premises.
