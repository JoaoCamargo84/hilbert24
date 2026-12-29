# Affine, relevant and entailment logics

[Logic directory](../logics.md) · [Open questions](../../OPEN_QUESTIONS.md#comparisons-between-logics)

A proof can ignore an assumption, use it twice or combine two independent branches. Treat these as different permissions. The following cases isolate the role of the structural rules in a proof representation.

| System | First distinction to record | Reference |
|---|---|---|
| [Classical implication and negation](../../Logics/Classical/Propositional/ImplicationNegation/README.md) | Classical reference column in the common language | Acclavio and Straßburger, Figure 1 |
| [Affine](../../Logics/Substructural/Affine/README.md) | Weakening allowed, contraction excluded | Ralph and Straßburger, §7 |
| [Relevance](../../Logics/Substructural/Relevance/README.md) | No weakening, with a connectedness condition | Acclavio and Straßburger, §6 |
| [Relevance with mingle](../../Logics/Substructural/RelevanceMingle/README.md) | Vary the connectedness condition separately | Acclavio and Straßburger, §6 |
| [Entailment](../../Logics/Substructural/Entailment/README.md) | Additional constraints carried by a weighted graph | Acclavio and Straßburger, §§7–9 |

## Scope of the sources

[Acclavio and Straßburger](https://www.lix.polytechnique.fr/~lutz/papers/CPrelevant.pdf) work with implication and negation in the comparison of $CL_{\to}$, $R_{\to}$, $RM_{\to}$ and $E_{\to}$. Do not promote their claims to arbitrary additional connectives.

[Ralph and Straßburger](https://doi.org/10.1007/978-3-030-29026-9_15) also vary the class of graph homomorphisms systematically. Keep the chosen map conditions with each experiment. Their classification of structural systems is a useful way to index variants even when the system has no conventional logic name.

These are reading and design notes. A theorem about the [existing classical image](../classical/propositional/image.md) transfers only after comparing the actual calculus and graph conditions.
