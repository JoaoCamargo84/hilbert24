# Finite graphs

The existing [basic definitions](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/Basic.lean) use Mathlib simple graphs. Inspect the disjoint union and join operations before introducing another graph carrier.

A possible shared interface supplies the left and right vertex injections, equations for adjacency within each summand and the rule for cross edges. Test it first on two isolated singleton graphs. Their union and join have the same vertex positions and different adjacency.

Keep the extra directed relation from binders to literal occurrences in the [first-order development](../../../docs/classical/first-order/combinatorial-proofs.md). Its orientation matters for the fibration condition.
