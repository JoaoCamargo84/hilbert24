# Classical propositional logic · Reading and building the article

[All articles](../README.md) · [Propositional guides](../../docs/classical/propositional/README.md)

[Paper](main.pdf) · [LaTeX source](main.tex) · [Reference review](REFERENCE_REVIEW.md) · [Lean index](sections/b-lean-names.tex) · [Open questions](../../OPEN_QUESTIONS.md)

## Reading guide

The main claim is the bijection in Equation (1), proved in Theorem 6.1.
The graph remembers the conclusion occurrences. Figures 1 and 4 explain
why exchanging rules and eliminating unused material are different
parts of the proof. The first two questions in §1 concern the kernel
and image of this map. The third asks what happens to its classes under cut.

## Reading by topic

| Question | Start here | Details |
|---|---|---|
| How can two procedures make different choices on the same cut? | Figure 8 on p. 20, then Theorem 9.2 on pp. 22–23 | Appendix C on pp. 41–45 derives the ranking and rectangle tests. Both calculations exhibit the same two-link graph for Figure 8. |
| What is the connection with Hilbert’s problem? | §1 and §§12.2–12.3 on pp. 27–30 | Theorem 12.2 gives the minimum in LK\*W with Mix. Theorem 12.5 gives all four minima. Proposition 12.6 proves a sharp cost for removing Mix. |
| What does the literature comparison establish? | §10 on pp. 23–24 | Appendix D on pp. 46–50 separates the counterexamples from the claims they leave intact. The [reference review](REFERENCE_REVIEW.md) gives editions and locators. |
| Which assertions have formal proofs? | §11 and Appendix B on pp. 34–40 | The declaration index includes both directions of the representation results and the check on the shaded subnet in McKinley’s example. |

## Comparing the results of a cut

Theorem 9.2 answers three different questions about one compound
cut. Compare results up to isomorphism over a fixed conclusion. Let E stand
for early collection in Hughes's procedure, L for collection at the end,
H for all permitted interleavings and G for the graph calculation of §8.

| Question | Answer in Lean | Scope |
|---|---|---|
| Do the two calculations give exactly the same classes? | E = G iff `G12.Probes.Exact` (`G12.a3`) | Unit-free LK\* without Mix, including repeated and unused leaves |
| Is there at least one common class? | E ∩ G ≠ ∅ iff `G12.Probes.Intersect` (`G12.a4`) | Same domain |
| Does the set stay the same under arbitrary collection times? | H = E iff `G12.Fibres.Timing` (`G12.a6`) | Finite conclusion, with both inputs meeting the compound cut. Mix and unused context roots are allowed. |

In `twice` the calculations have a common result, yet early collection
has extra results. This is why the first two questions need separate
answers. On the specified sample of 308 small cuts in §9.4, there are
264 agreements, 12 cases of contact without agreement and 32 disjoint
pairs of result sets. Every sample input has a result in L outside E.

**Collection time.** Must H contain a result outside E for every
compound cut in unit-free LK\* without Mix? The third equivalence
reformulates this question for each input. The 308 instances and the
necessary conditions in §12 do not settle the universal claim.
[The timing question](../../OPEN_QUESTIONS.md#1-does-the-time-of-garbage-collection-always-matter) separates proved
lemmas from failed proof attempts and experiments, including the
seven-leaf obstruction to a proposed intermediate step.

## Scope of the results

- The abstract and §1 restrict the exact count of Mix rules to LK\*.
  The join test for LK and the extra coverage condition for LK\* are
  distinguished in Theorem 5.2.
- Section 6.2 checks the restriction on truth vertices separately after
  each component split. The example with two conjunctions can put
  two truth vertices over one occurrence without contracting truth.
- Section 7.2 states the distance restriction on substitutions and side
  conditions together. This matches the `Near` predicate in `G12.c4`.
- Section 9 distinguishes arbitrary interleavings from early and late
  collection. Its input tests allow contraction. The simpler sharing
  tests have a separate single-use hypothesis.
- Section 7.3 distinguishes irredundancy from minimum cardinality.
  Within the four specified linear families the minima are 21, 21, 22
  and 22. In particular, the irredundant choice of 22 from the 43
  unit-free Mix-free schemes is larger than necessary. See
  [finite families](../../docs/classical/propositional/finite-families.md#6-which-schemes-are-needed)
  for the witnesses and [open questions](../../OPEN_QUESTIONS.md#2-how-few-linear-schemes-suffice-if-they-may-be-large)
  for the problem with arbitrary schemes.
- Theorem 12.2 proves that garbage collection gives a shortest unit-free
  LK\*W derivation of a given graph when Mix is allowed. Each axiom
  and each inference costs one. The sum over expansion trees includes
  a charge for each copy at a contraction. The graph test for retaining
  this minimum without Mix is exact.
- In Proposition 12.3 the two one-link graphs over the same three roots
  have minima 2 and k + 2, even in full LK and with either choice about
  Mix.
- Lemma 12.4 constructs a Mix-free proof within a cost determined by
  the graph and target whenever one exists. Theorem 12.5 proves a
  finite recurrence for unit-free LK\*W and full LK with either Mix
  policy. Proposition 12.6 shows that eliminating a core Mix can cost
  three extra steps even with a conjunction at the root.
  The [length guide](../../docs/classical/propositional/shortest.md) gives the
  Lean statements and the [audit](../../scripts/classical_propositional/audit_shortest.lean).
- Appendix B contains 274 distinct declarations. Each name resolves and was
  located in its printed module. Lean reported only `propext`,
  `Classical.choice` and `Quot.sound`. The [comparison audit](../../scripts/classical_propositional/audit_g12.lean)
  separately checks the pinned statements.

## Before submission

Supply the author, affiliation and contact details. The byline is blank.
The source audit identifies the particular versions checked. It does
not replace peer review. An especially useful referee check would be
to reconstruct the two calculations for Figure 8 from Appendix C and
to compare the transcription of the three disputed examples in
Appendix D with the indicated originals.

## Reproduction

Run the following from the project root with
the Lean toolchain and Mathlib specified by the project.

```powershell
lake build
python -B articles/classical-propositional/check_names.py
lake env lean scripts/classical_propositional/audit_shortest.lean
python -B scripts/classical_propositional/check_shortest.py
lake env lean scripts/classical_propositional/audit_g12.lean
lake env lean scripts/classical_propositional/audit_g13.lean
python -B scripts/classical_propositional/check_g12.py
```

The name checker imports the main library, the cost analysis for
recognition and the separation examples. Run it after the build.

To rebuild the PDF, run these commands from the article directory.

```powershell
pdflatex -halt-on-error main.tex
bibtex main
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
```

The reviewed build has 50 pages, 32 bibliography entries and 35 distinct
external link targets. The final LaTeX log has no unresolved references,
citation warnings or overfull boxes. The reference report covers the
32 entries actually cited.
