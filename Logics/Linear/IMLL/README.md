# Intuitionistic multiplicative linear logic · IMLL

[Linear fragments](../../../docs/linear/README.md) · Literature and planning only

Keep the output occurrence distinguished. Start with a linear function applied to its argument, $A\multimap B,A\vdash B$. Trace which input is consumed at each step and compare a proof net with its corresponding arena description.

Treat the unit-free arena construction and the construction with a tensor unit separately. For the latter, try $A\otimes 1\vdash A$ and record which data survive independent rule permutations. The classical rewiring problem does not transfer automatically across the single-output restriction.

Sources · Heijltjes, Hughes and Straßburger, [*Intuitionistic proofs without syntax*](https://doi.org/10.1109/LICS.2019.8785827), on arena nets. Acclavio, Heijltjes and Hughes, [*Canonical Proof Nets for Intuitionistic Multiplicative Linear Logic*](https://arxiv.org/abs/2611.24235v1), treats units.
