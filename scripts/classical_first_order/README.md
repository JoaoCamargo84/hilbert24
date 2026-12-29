# First-order experiment design

**Proposed fixtures.** There is no executable first-order checker yet. Agree on the [syntax and semantics](../../docs/classical/first-order/foundations.md) and [witness policy](../../docs/classical/first-order/identity.md) before implementing one.

## Minimal examples

| Input | Test |
|---|---|
| $q,\neg q$ with $q$ nullary | Compare the same end slots with the existing propositional axiom. |
| $P(a),P(a),\neg P(a)$ | Hold the slots fixed. Change which positive occurrence is linked. Check the target map. |
| $\forall x\,R(x,y)$ | Substitute $x$ for the free $y$ and check that the result still contains a free $x$. |
| $\forall x\,P(x)$ and $\forall z\,P(z)$ | Change only the printed binder. Check that the owner of each bound use is unchanged. |
| $\exists x\,(P(x)\lor\neg P(x))$ | Vary the term between $a$, $b$ and $f(a)$. Record witness data separately from the undecorated graph. |
| A proposed link between $P(a)$ and $\neg P(b)$ | Distinct rigid constant symbols cannot be changed by a substitution for existential variables. Exercise rejection of that link. |
| An existential chosen using a local universal parameter | Attempt an exchange that would move the choice outside the parameter’s scope. Check rule legality before graph comparison. |

## First bounded run

Start with one unary predicate, a binary predicate, one nullary predicate, two constants and one unary function. Use at most two binders and terms of depth at most one, counting variables and constants at depth zero. Enumerate the example pairs first. Before a broader enumeration, bound the number of connective occurrences, free parameters, contractions and proof steps as well. Record whether Mix, weakening, units and vacuous quantifiers are permitted.

Keep the input, calculus, end addresses, binder ownership, choices of terms and output map with each witness. For a failed comparison store both derivations and the first failing condition. Record the seed for sampling and the exact exhaustion bounds for enumeration. A finite list of dualizers can disprove a proposed forced dependency by exhibiting one exception. Certifying a dependency requires an argument covering all dualizers.

Translate minimal examples into Lean checks after the definitions exist. Keep the original data and the command needed to reproduce every reported count.
