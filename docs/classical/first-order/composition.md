# Composition and minimum representatives

[First-order plan](README.md) · [Witness comparison](identity.md) · [Propositional length results](../propositional/shortest.md)

These are later stages. Both need a calculus and a fixed equality on proofs. Cut analysis also needs an account of substitution through a derivation.

## Cuts and witness transport

Start with one cut between two cut-free inputs over explicitly selected dual occurrences. Fix the external conclusion and give every surviving occurrence a transport map. Rectify the two sets of local names apart while preserving shared free parameters.

For the principal quantifier case, record the witness term on the existential side and the eigenparameter on the universal side. Specify substitution in the latter derivation, including the renaming needed under deeper binders. Compare the syntactic reduct with a proposed operation on the chosen graph data.

| Case | What to track |
|---|---|
| Atomic cut | External occurrence map and matching of term arguments |
| One quantifier pair | Substitution, capture avoidance and the fate of binding edges |
| Contraction above a cut | Copies of a binder and which choices of terms are shared |
| Weakening above a cut | Disappearing links, discarded witnesses and remaining dependencies |
| Two cuts with a shared parameter | Whether the first reduction affects freshness or admissibility of the second |

First aim for a result about one specified reduction. Define the comparison of sets of results before asking about arbitrary reduction orders. Termination, preservation of the proof conditions, independence of order and compatibility with proof identity are separate claims.

## Length and term size

Choose a fixed realizable graph over a fixed sequent and specify which representations qualify. Record the permitted rules, whether Mix is allowed and whether exchange and renaming cost steps. Specify the equality used when testing the output.

- **Inference count.** Count applications of the charged rules in the derivation tree. Compare with the [propositional convention](../propositional/shortest.md).
- **Term size.** Decide where a witness is charged and whether a term used twice is charged twice. State explicitly whether sharing is allowed.
- **Joint cost.** Consider lexicographic minimization only after specifying the order of the two measures. No claim about one objective follows automatically from another.

Compare the derivations using $a$, $f(a)$ and $f(f(a))$ in the [existential example](identity.md#one-conclusion-two-choices). The displayed rule pattern can stay fixed while term size grows. Whether these derivations compete for a single minimum depends on the witness policy.

An exact formula requires both a representative attaining the stated value and a lower bound covering every permitted competitor. An effective search additionally needs a justified bound or reduction for term choices. A depth limit used in an experiment supplies neither a general formula nor a decision procedure.
