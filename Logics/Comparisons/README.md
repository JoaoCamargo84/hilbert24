# Comparing logics

[Architecture](../../docs/shared/architecture.md) · [Research questions](../../OPEN_QUESTIONS.md#comparisons-between-logics)

Put a translation that imports two logics here. Keep its hypotheses local to the comparison. No comparison theorem is asserted yet.

## First comparison · the nullary fragment

Begin with the unit-free propositional language used by [LK*](../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStar.lean). Map a literal with name $n$ to a signed predicate $p_n$ of arity zero, retaining polarity. Preserve conjunction, disjunction, the order of the sequent and every occurrence address. The image excludes quantifiers and positive-arity predicates. Quantifier-free formulas such as $P(f(a))$ lie outside this image.

| Level | Forward obligation | Reverse obligation |
|---|---|---|
| Syntax | Embed formulas and lift the map to occurrences | Read back every formula in the stated fragment and show that positions round-trip. |
| Semantics | Extend a Boolean valuation to a nonempty model, for example on a singleton domain | Restrict an interpretation to its nullary predicates and compare satisfaction. |
| Graphs | Exhibit the induced isomorphism on formula graphs | Reconstruct the old proof data under stated restrictions on the source and map. |
| Derivations | Simulate every permitted rule with the same end slots | Check whether a derivation in the larger calculus can be brought back into the fragment. |
| Identity | Translate moves and isomorphisms | Rule out new identifications through permitted intermediate proofs or exhibit a counterexample. |
| Cost | Compute the price of the simulation | Bound the cost of projecting an arbitrary representative back into the old calculus. |

A translation preserving endpoint sequents may permit detours outside the fragment. Restrict intermediate derivations explicitly or prove the required elimination result. A simulation giving an upper bound alone cannot establish equality of minima.

## Later comparisons

Only compare classical and intuitionistic proofs after fixing a concrete translation of sequents and proof objects. Record the treatment of conclusions, polarity and structural rules. First test whether the proposed translation even gives a function on proof classes. Then examine its injectivity and its effect on size.
