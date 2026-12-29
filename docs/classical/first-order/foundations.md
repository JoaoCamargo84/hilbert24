# Language, binding and semantics

[First-order plan](README.md) · [Syntax entry point](../../../Hilbert24/Classical/FirstOrder/Syntax.lean)

## Proposed scope

Use a single sort and arbitrary finite arities. Allow signatures with no constant symbols. Interpret formulas in nonempty domains. The first calculus has no built-in equality. An ordinary binary predicate named `E` would carry no special axioms. Include logical truth and falsity in the syntax so the restrictions of a later unit-free calculus can be stated explicitly.

A formula may have free parameters. Evaluate it relative to an interpretation and a parameter assignment. For an open formula, validity should quantify over both. Specify the universe of models in the eventual statements and check the completeness argument against that choice.

## Proposed interfaces

| Lean file | Data to represent | First obligation |
|---|---|---|
| [Signature](../../../Hilbert24/Classical/FirstOrder/Syntax/Signature.lean) | Families of function and predicate symbols indexed by arity | Distinguish a nullary function, a nullary predicate and a logical constant. |
| [Term](../../../Hilbert24/Classical/FirstOrder/Syntax/Term.lean) | Free parameters, bound variables in a context of length $n$, applications with the required number of arguments | Weaken a term under a binder without capturing a parameter. |
| [Formula](../../../Hilbert24/Classical/FirstOrder/Syntax/Formula.lean) | Literals with polarity, $\top,\bot,\land,\lor,\forall,\exists$ in negation normal form | Define duality and prove that dualizing twice returns the original formula. |
| [Substitution](../../../Hilbert24/Classical/FirstOrder/Syntax/Substitution.lean) | Renaming, simultaneous substitution and opening | Prove identity, composition and compatibility with duality. |
| [Occurrence](../../../Hilbert24/Classical/FirstOrder/Syntax/Occurrence.lean) | A sequent slot, formula path and, where needed, a term argument path | Identify the owner of a bound occurrence and preserve distinct formula positions under substitution. |

**Representation choice to test.** Try bound indices with separate names for free parameters. Compare this with the corresponding Mathlib representations on the same examples. Prefer an existing type if the required translations preserve occurrence positions and keep substitution proofs manageable. If a separate syntax is justified, state and verify its relation to the semantic language.

Do not conflate three operations. Renaming a printed binder preserves its binding relation. Substitution for a free parameter can change terms. Opening an existential body removes one binder and supplies the term chosen for it. Retain vacuous quantifiers until a specified transformation accounts for their removal.

## First implementation slice

Use a signature with constants $a,b$, a unary function $f$, a unary predicate $P$, a binary predicate $R$ and a nullary predicate $q$. Also test a second signature containing only $q$. These are fixtures for universal definitions.

| Example | Expected observation to verify |
|---|---|
| $P(a)\lor P(a)$ | Two literal addresses with the same label. |
| $\forall x\,R(x,y)$ with the free $y$ replaced by $x$ | A named rendering may use $\forall z\,R(z,x)$. The new $x$ stays free. |
| $\forall x\exists y\,R(x,y)$ | The arguments refer to different binders. Opening the inner binder with $f(x)$ retains the outer reference. |
| $\exists x\,q$ | The binder is vacuous. The quantified formula and $q$ have different syntax. |
| $R(f(a),f(a))$ | The two copies of the same term have distinct paths. |

First build syntax and these occurrence checks. Next prove the substitution laws for arbitrary terms and formulas. Concrete examples should use `decide +kernel` when there is a decision procedure. A finite example cannot establish the general substitution law.

## Semantics

Provide term evaluation and formula satisfaction. Under a binder extend the environment at the new variable. Prove that evaluating a substituted term agrees with evaluating the original term in the induced environment. Lift that result to satisfaction, including both quantifier cases. Record the semantics of polarity and prove that duality complements truth.

For the proposed one-sided sequent convention, specify satisfaction as disjunction across the list, including the empty sequent. Preserve the list when recording positions. A later rule soundness proof must justify the freshness condition for a universal introduction against every undischarged side formula.

**Exit check.** A reader should be able to locate the chosen representation, the semantics of open formulas, the general substitution theorem and an example that fails with capture. Record the theorem names, module paths and axiom reports before starting the [graph translation](combinatorial-proofs.md).
