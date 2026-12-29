# Reference review for the article

Reviewed on 28 December 2026. The comparison in [the paper](main.pdf) is in §10 and Appendix D. The [bibliography](references.bib) records the editions. The numbers below refer to this build.

## Scope

I checked the citations against the supplied papers and external publication records. For the disputed examples I compared the original statements and diagrams with the hypotheses, witnesses and conclusions of the project’s Lean declarations. This is a source audit by the assistant revising the article. External peer review remains outstanding.

There are three different checks here.

- A **source check** identifies a passage, diagram or mathematical statement and compares its scope with the article.
- A **record check** confirms the work and its publication or preprint record. It does not independently verify the arguments in that work.
- The **Lean check** verifies the declarations and their axiom dependencies. The correspondence between a published figure and its formal encoding remains a mathematical reading of the figure.

## Comparisons that affect the claims

### Carbone [3] and the data a preimage must preserve

The [journal article](https://doi.org/10.1016/j.ic.2009.01.007) gives Definition 10 and Theorem 11 on p. 505, Figures 5 and 6 on p. 506 and the map comparison on pp. 507–508. Its first item already describes the different edges. The force of the counterexample to item 2 comes from excluding every possible preimage.

1. **Prescribed graph.** The unprimed vertices over the outer conjunction of Figure 5 fall on sides {5, 3} and {2, 1, 4}. Vertex 4 connects the component, but the edges {5, 1} and {3, 2} are missing. An introduction of that conjunction would require both. The join test rules out an LK preimage even with Mix. See `Hughes.Carbone.Fig5.not_surjective`.
2. **Prescribed links.** Appendix D.2 uses a second graph. Choosing new edges cannot repair its link data. The forced edges give a forbidden matching on links 1 and 4. See `Hughes.Carbone.Links.construction_fails`.
3. **Existence for a formula.** The second argument concerns a given choice of axiom links. It does not refute a bare equivalence between existence of proofs on the two sides of Theorem 11. The recognition algorithm in §5 takes a whole combinatorial proof as input.

### McKinley [25] and three different questions

The [journal record](https://doi.org/10.1016/j.apal.2012.05.007) is *Annals of Pure and Applied Logic* **164** (2013), 702–732. All locators for diagrams, sections and numbered results in this comparison refer to [arXiv:1203.4084v1](https://arxiv.org/pdf/1203.4084v1). The journal pagination is different. The diagram findings are restricted to this preprint.

- **Identity.** Section 5.1.2 on p. 27 gives one implication and suggests its converse. Theorem 4.1 proves both directions for the stated LK\* calculus.
- **Closure.** Section 4.3.2 on p. 16 discusses preservation under Hughes’s procedure. Theorem D.2 separates the full LK and LK\*W images with Mix from their Mix-free versions. The extra requirement that every root be hit in LK\* is essential. The join test alone does not answer the question for LK\* over an unchanged conclusion.
- **Example 15.** The example starts on p. 41. Compare the shaded region on p. 44 with Proposition 58. The wires o, n and m force z. The first drawing on p. 45 has a switching cycle through o₁, m₀, w and v. The five-link drawing at the top of p. 47 is correct in isolation. The formalized reductions cannot reach it from the given inputs. The unique cut-free class instead has six links. The branch choices in this example do not alter the general normalization statements.

The relevant checks in `McKinley.Example15` are `shaded_not_subnet`, `page45_incorrect`, `example15` and `same_result`. The last two distinguish correctness, reachability and uniqueness. The article indexes them separately from the declarations about Propositions 56–59, Lemma 60 and Theorem 61.

### Acclavio and Straßburger [1] and the conjunction exchange

Compare [the authors’ paper, p. 5](https://www.lix.polytechnique.fr/~lutz/papers/tableau-def.pdf#page=5) with the [IJCAR record](https://doi.org/10.1007/978-3-319-94205-6_32). Figure 3 specifies G3p. The explanation of Theorem 3.2 and Remark 3.3 describe the translation. Theorem 3.4 asserts invariance under the permutations of Figure 5.

The last displayed exchange in Figure 5 moves two conjunction rules. The eight-axiom instance in Example D.4 keeps the axiom links, called B-edges in the source. Its **source cograph** has four edges over the first conjunction on one side and two on the other. An isomorphism over the fixed sequent must preserve that number. No axiom is lost by garbage collection. See `PWS.Converse.medial_counterexample`.

The converse is a separate question raised by this project. The source states the forward direction. Theorem D.5 specifies the literal-axiom and relevance conditions for the rotation result. This argument concerns the sequent calculus. It supplies no independent verdict on tableaux or resolution.

### Hughes [17–19] and the comparison with Hilbert

- [Proofs without syntax](https://doi.org/10.4007/annals.2006.164.1065), Theorems 3.1 and 4.1, distinguishes the propositional statement from the graph formulation. Lemma 5.7 on p. 1073 uses the matching bridge theorem. Its original locator is [Kotzig, part II, Theorem 29, p. 153](https://dml.cz/manakin/handle/10338.dmlcz/126754). The earlier citation to the series did not identify the installment.
- [Combinatorial proof invariants](https://doi.org/10.1016/j.entcs.2006.05.036), pp. 40–41, uses a lax translation in the discussion of local commutations. Theorems 6.3–6.4 concern normalization. The permission to postpone collection need not imply equality of result sets. Proposition 7.2 concerns the interaction of collection and translation. The article treats these as distinct questions.
- [The minimal calculus paper](https://arxiv.org/abs/math/0506463v3), Proposition 4 on p. 13, includes both the positive calculus Pp and the minimal calculus Mp. The former has contraction and split conjunction. The latter has blended conjunction. Appendix D.5 names both.
- [Thiele’s historical account](https://doi.org/10.1080/00029890.2003.11919933) and [Straßburger’s essay](https://doi.org/10.1098/rsta.2018.0038) motivate comparison and simplicity. The choice to charge one step per inference in §12.2 is the article’s own. Theorem 12.2 gives the minimum in LK\*W with Mix under this convention. Proposition 12.3 gives the family with minima 2 and k + 2. Theorem 12.5 gives the finite recurrence for LK\*W and full LK. Proposition 12.6 identifies a sharp extra cost for removing Mix. These results are proved in Lean. No claim is made that Hilbert selected this criterion.

## Check of all 32 cited entries

The links identify the editions in the bibliography. Entries with a second version use the locator indicated in the comparison above. The six unused records in the BibTeX database are outside this check.

| No. | Record | Check | Use in this paper |
|---|---|---|---|
| 1 | [From syntactic proofs to combinatorial proofs](https://doi.org/10.1007/978-3-319-94205-6_32) (2018) | Source | G3p rules, the translation and the last permutation in Figure 5, as discussed above. |
| 2 | [Canonical proof nets for intuitionistic multiplicative linear logic](https://arxiv.org/abs/2611.24235v1) (2026) | Source | The abstract specifies the intuitionistic multiplicative fragment with units. Cited as a preprint. |
| 3 | [A new mapping between combinatorial proofs and sequent calculus proofs read out from logical flow graphs](https://doi.org/10.1016/j.ic.2009.01.007) (2010) | Source | Definition 10, Theorem 11, Figures 5 and 6, and the distinct claims on p. 508. |
| 4 | [Complement reducible graphs](https://doi.org/10.1016/0166-218X(81)90013-5) (1981) | Record | Cographs and complement reduction. |
| 5 | [The structure of multiplicatives](https://doi.org/10.1007/BF01622878) (1989) | Record | Multiplicative linear logic and proof structures. |
| 6 | [The Lean 4 theorem prover and programming language](https://doi.org/10.1007/978-3-030-79876-5_37) (2021) | Record | The Lean 4 system paper. The project toolchain supplies the actual version. |
| 7 | [Observational full completeness for multiplicative linear logic in Chu spaces](https://arxiv.org/abs/2612.05047v1) (2026) | Source | The abstract concerns observational full completeness in Chu spaces. Cited as a preprint. |
| 8 | [Identity of proofs based on normalization and generality](https://doi.org/10.2178/bsl/1067620091) (2003) | Record | The identity of proofs and generality. |
| 9 | [Order-enriched categorical models of the classical sequent calculus](https://doi.org/10.1016/j.jpaa.2005.03.016) (2006) | Record | Categorical models of the classical sequent calculus. |
| 10 | [Linear logic](https://doi.org/10.1016/0304-3975(87)90045-4) (1987) | Record | Background on linear logic. |
| 11 | [A new constructive logic: Classic logic](https://doi.org/10.1017/S0960129500001328) (1991) | Record | Classical proof representations. |
| 12 | [Proofs and Types](https://books.google.com/books?vid=ISBN0521371813) (1989) | Record | 1989 Cambridge edition, volume 7 of the series. |
| 13 | [No proof nets for MLL with units: Proof equivalence in MLL is PSPACE-complete](https://doi.org/10.1145/2603088.2603126) (2014) | Record | The complexity statement concerns MLL with units. |
| 14 | [Proof nets for first-order additive linear logic](https://doi.org/10.4230/LIPIcs.FSCD.2019.22) (2019) | Source | Theorem 8 on p. 22:9 gives the witness-net canonicity comparison. |
| 15 | [Intuitionistic proofs without syntax](https://doi.org/10.1109/LICS.2019.8785827) (2019) | Source | Theorem 53 on p. 11 includes excising and local equivalence. |
| 16 | [Normalization without syntax](https://doi.org/10.4230/LIPIcs.FSCD.2022.19) (2022) | Source | The classical discussion on p. 19:17 expresses an expectation. The article proves a result for its own reductions. |
| 17 | [Proofs without syntax](https://doi.org/10.4007/annals.2006.164.1065) (2006) | Source | Theorems 3.1 and 4.1 and the matching argument in Lemma 5.7. |
| 18 | [Towards Hilbert's 24th problem: Combinatorial proof invariants (preliminary version)](https://doi.org/10.1016/j.entcs.2006.05.036) (2006) | Source | Lax invariants, normalization and collection are distinguished above. |
| 19 | [A minimal classical sequent calculus free of structural rules](https://doi.org/10.1016/j.apal.2010.03.001) (2010) · [Preprint](https://arxiv.org/abs/math/0506463v3) | Source | Proposition 4 of the preprint distinguishes Pp and Mp. |
| 20 | [First-order proofs without syntax](https://arxiv.org/abs/1906.11236v1) (2019) | Source | First-order scope of the original preprint. |
| 21 | [Combinatorial proofs and decomposition theorems for first-order logic](https://doi.org/10.1109/LICS52264.2021.9470579) (2021) · [Preprint](https://arxiv.org/abs/2104.13124v1) | Source | First-order combinatorial proofs and decomposition. The arXiv link is versioned. |
| 22 | [On the theory of finite graphs with a linear factor. II](https://dml.cz/manakin/handle/10338.dmlcz/126754) (1959) | Source | Part II, Theorem 29, p. 153. The bridge lies in the unique perfect matching. |
| 23 | [Naming proofs in classical propositional logic](https://doi.org/10.1007/11417170_19) (2005) | Record | Named classical proofs and their representations. |
| 24 | [On the semantics of proofs in classical sequent calculus](https://arxiv.org/abs/2307.16594v1) (2023) | Source | The branch information attached to axiom connections differs from link multiplicities. |
| 25 | [Canonical proof nets for classical logic](https://doi.org/10.1016/j.apal.2012.05.007) (2013) · [Preprint](https://arxiv.org/abs/1203.4084v1) | Source | Version-specific review of §4.3.2, §5.1.2 and Example 15 above. |
| 26 | [Towards a combinatorial proof theory](https://doi.org/10.1007/978-3-030-29026-9_15) (2019) | Source | Deep inference comparison. Added the proceedings volume 11714. |
| 27 | [Proof nets for classical logic](https://doi.org/10.1093/logcom/13.5.777) (2003) | Record | Classical nets. |
| 28 | [Combinatorial flows and their normalisation](https://doi.org/10.4230/LIPIcs.FSCD.2017.31) (2017) | Source | Flows allow cuts and substitutions. The article does not equate the reduction rules. |
| 29 | [The problem of proof identity, and why computer scientists should care about Hilbert's 24th problem](https://doi.org/10.1098/rsta.2018.0038) (2019) | Source | The identity proposal is a choice of equivalence. Its formal consequences are a separate question. |
| 30 | [The Lean mathematical library](https://doi.org/10.1145/3372885.3373824) (2020) | Record | Mathlib paper and CPP proceedings. |
| 31 | [Hilbert's twenty-fourth problem](https://doi.org/10.1080/00029890.2003.11919933) (2003) | Record | Historical source. The working translation of Hilbert’s note was checked in [29]. |
| 32 | [Basic Proof Theory](https://doi.org/10.1017/CBO9781139168717) (2000) | Record | Second edition, 2000. The G3p rule display is also checked directly in [1]. |

## Verification and limits

The review used the following local copies for the disputed claims. The identifiers are the first 16 hexadecimal characters of each PDF’s SHA-256 digest. Copies of the source papers are excluded from the article package.

| Work | File under `papers/` | Identifier |
|---|---|---|
| Acclavio and Straßburger | `acclavio2018.pdf` | `d90d1b657ddc95ac` |
| Carbone | `1-s2.0-S0890540109002375-main.pdf` | `6ba3d75da59f46dc` |
| McKinley | `1203.4084v1.pdf` | `274bd222e059c13b` |
| Hughes, Annals | `annals-v164-n3-p09.pdf` | `0ae414202a7e68dc` |
| Hughes, invariants | `1-s2.0-S1571066106005135-main.pdf` | `e5bbc61bc2296804` |

The [declaration index](sections/b-lean-names.tex) has 274 distinct names, including the family minima in §7.3 and the results of §§12.2–12.3. The check used Lean 4.36.0 with the 19 shortest-representative modules included in the project build. All names were found in their printed modules. Lean reported only `propext`, `Classical.choice` and `Quot.sound`. See the [reading guide](README.md) for reproduction commands.

The review does not establish priority or the absence of later corrections. In particular, keep the preprint version explicit when citing the McKinley diagrams. Before publication a specialist should compare the displayed examples with any alternate edition to which a claim is extended.
