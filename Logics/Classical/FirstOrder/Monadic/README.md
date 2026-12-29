# Monadic predicate logic

[First-order plan](../../../../docs/classical/first-order/README.md) · Literature and planning only

In Hughes’s §8, predicate symbols are unary and there are no function symbols or logical constants. Preserve the distinction between this language and the nullary predicates used to embed propositional formulas.

Start with $\forall x\,P(x)$ and $\forall x\exists y\,(P(x)\lor\neg P(y))$. Draw the binding relation before forgetting names. For closed formulas compare the ordinary first-order graph with the homogeneous presentation using a mograph and a monet. Track the restrictions in Theorem 8.11.

The [S5 translation](../../../Modal/Classical/S5/README.md) uses a single variable name before rectification. Restricting the predicates to arity one alone imposes no such bound on the number of variables.

Source · Hughes, [*First-order proofs without syntax*, §§8–9](https://arxiv.org/abs/1906.11236v1).
