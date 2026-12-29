# From formulas to first-order combinatorial proofs

[First-order plan](README.md) · [Language conventions](foundations.md) · [Witness comparison](identity.md)

This page identifies targets in the literature and proposes a Lean decomposition. It records no formal result of this repository.

## Reading the two presentations

Use the versions linked here for the section and theorem numbers. Record the version beside any later change to these references.

| Source | Read for | Keep separate |
|---|---|---|
| D. J. D. Hughes, [*First-order proofs without syntax*](https://arxiv.org/abs/1906.11236v1), §§2–6, 10–11 | Formula graphs, skew bifibrations, first-order nets, the definition of a proof and the validity theorems | A theorem about the existence of a proof and a theorem identifying two derivations have different conclusions. |
| D. J. D. Hughes, L. Straßburger and J.-H. Wu, [*Combinatorial Proofs and Decomposition Theorems for First-order Logic*](https://arxiv.org/abs/2104.13124v1), especially Theorems 16–19 | How a deep-inference derivation can be decomposed and how the graph relates to that decomposition | Theorem 19 specifies systems, renaming and side conditions. Its converse has a restriction involving falsity. A corresponding sequent theorem needs its own translation. |

Start with Hughes’s definitions. Cross-check the precise treatment of names, rectification, constants, scope, maps and source links in the two papers. In particular, keep a map that preserves a given label separate from a comparison that first changes bound names. If two presentations are to be interchangeable, state the translations and prove what they preserve.

## Proposed order of definitions

1. **Formula graph.** Assign vertices to atom and quantifier occurrences. Construct the undirected graph recursively and retain the map back to positions. Track the binding relation separately. Compare the scope recovered from graph modules with syntactic binding on rectified inputs.
2. **Maps.** Spell out label preservation, existential preservation, the skew lifting condition and the fibration on binding edges from Definition 4.1. Check the orientation and uniqueness conditions on tiny graphs. Ordinary graph isomorphism alone does not specify such a map.
3. **Links.** Specify the partial pairing of literals, including the treatment of truth and falsity in Definition 5.1. Make link endpoints occurrences. Equal labels do not determine which occurrences were paired.
4. **Dualizers.** For a rectified linked graph, state the substitutions that make linked atoms dual simultaneously. At first define existence mathematically. A later unification algorithm would need its own correctness proof.
5. **Dependencies and nets.** In Definition 5.2, a dependency between an existential binder and a universal binder is forced across all dualizers. A link or dependency gives a leap. Definition 5.3 requires a dualizer and rules out the specified induced bimatching. Check existence independently to avoid treating an unsatisfiable constraint set as evidence for every dependency.
6. **Proof over a target.** Package the source net and the skew bifibration to the formula graph as in Definition 6.1. Keep proof data separate from an auxiliary certificate used to establish a property. State which data an isomorphism over the target must preserve.

A useful test pair has one system of links that forces the use of a universal variable and a second system with a permissible substitution avoiding it. Exhibit the substitutions and check binder scopes. The appearance of a variable in one chosen term alone cannot certify that its use is forced.

## Validity in both directions

The targets are Hughes’s Theorems 6.2, 6.3 and 6.4. Use the same signatures, validity predicate, treatment of free variables and definition of combinatorial proof in all three statements.

- **Soundness.** From a proof over the formula graph, derive satisfaction in an arbitrary permitted model and assignment. Document the graph operations and binding invariants used in the argument.
- **Completeness.** From validity, obtain a proof over the specified target. Identify the syntactic completeness result used, its formal status and any conversion between representations. Restore the target occurrence map after any preprocessing.
- **Equivalence.** Combine the two implications only after comparing their hypotheses. A theorem for closed, unit-free or rectified inputs must retain that qualifier until the reduction from the full language is proved.

Check the [nullary fragment](../../../Hilbert24/Comparisons/README.md) separately. Agreement about which formulas are valid does not establish that the two notions of proof have the same equivalence classes.
