# Combinatorial proofs and Hughes's theorem

This document covers the starting point of the project: the definition of a combinatorial proof and the theorem that exactly the
true propositions have one. The source is

> D. J. D. Hughes, *Proofs without syntax*, Annals of Mathematics **164** (2006), 1065–1076.

"The paper" always means this one. The names are in the namespace `PWS`.

## 1. The definition

A proposition φ is built from variables with ∧, ∨, ⇒, ¬, 1 and 0. Its graph G(φ) has one vertex for each occurrence of a variable or
constant, labelled by a literal or by 1 or 0. Two vertices are joined by an edge if a conjunction separates them, after negations have been pushed
to the leaves. So ∨ puts two graphs side by side, and ∧ adds all edges between them. Graphs of this form are the nonempty **cographs**, the finite graphs without an
induced path on four vertices.

A combinatorial proof of φ is a map h : C → G(φ) with the following properties.

* C is a finite nonempty cograph, and h is a **skew fibration**: h maps edges to edges, and for each vertex v of C and each edge h(v)w of G(φ) there
  is an edge vu of C such that h(u)w is *not* an edge.
* C has a colouring that is **nice**: every class has at most two vertices and no edge, and no nonempty union of two-vertex classes induces a
  perfect matching.
* Every class is **axiomatic**: it is one vertex over 1, or two vertices over dual literals.

Skew lifting has a simple meaning. The edge h(v)w belongs to a conjunction, with h(v) on one side and w on the other. A proof that uses one conjunct must
use the other one too.

**Example (Peirce's law).** For ((p ⇒ q) ⇒ p) ⇒ p the graph has the vertices p̄, q, p̄, p, and the edges join the second p̄ to the first p̄ and to q. A
combinatorial proof has four vertices: one over each p̄, joined by an edge, and two over p. Each vertex over p̄ forms a class with one vertex over p. No vertex lies
over q.

| Paper | Lean | Module |
|---|---|---|
| graph, homomorphism | Mathlib's `SimpleGraph`, `IsHom` | `Basic.lean` |
| union and join of graphs on disjoint vertex sets | `gUnion`, `gJoin` (on `V ⊕ W`) | `Basic.lean` |
| cograph: nonempty, no induced P₄ | `IsCograph` | `Basic.lean` |
| colouring, colour class, nice colouring | `IsColouring` (a `Setoid`), `colourClass`, `IsNice` | `Basic.lean` |
| a set of vertices induces a matching | `InducesMatching` | `Basic.lean` |
| skew fibration, axiomatic class | `IsSkewFibration`, `IsAxiomatic` | `Basic.lean` |
| stable set, clause (maximal stable set) | `IsStable`, `IsClause` | `Basic.lean` |
| atoms with duality: literals, 1 and 0 | `Atom`, `Atom.dual` | `Basic.lean` |
| true clause, true labelled graph | `ClauseTrue`, `GraphTrue` | `Basic.lean` |
| combinatorial proof of a labelled cograph (Definition 4.1) | `CombinatorialProof` | `Basic.lean` |
| propositions, valuations, truth | `Formula`, `Formula.eval`, `Formula.IsTrue` | `Propositions.lean` |
| the graph G(φ) | `Formula.toGraph` | `Propositions.lean` |
| combinatorial proof of a proposition (Definition 3.1) | `Formula.CombinatorialProof` | `Main.lean` |

The Lean code often says "Annals proof" for a combinatorial proof in this sense, to keep it apart from the drawings used inside the proofs.

## 2. The theorems

| Paper | Lean | Module |
|---|---|---|
| Lemma 4.1: φ is true iff G(φ) is true | `Formula.isTrue_iff_graphTrue` | `Propositions.lean` |
| Theorem 5.1, soundness for labelled cographs | `combinatorial_soundness` | `Main.lean` |
| Theorem 5.2, completeness for labelled cographs | `combinatorial_completeness` | `Main.lean` |
| Theorem 4.1, both together | `combinatorial_soundness_and_completeness` | `Main.lean` |
| **Theorem 3.1: φ is true iff it has a combinatorial proof** | `soundness_and_completeness` | `Main.lean` |
| Lemma 5.6: a fusion of two nice cographs is a nice cograph | `fusion_nice_cograph` | `Completeness.lean` |
| Lemma 5.8 | `trueOn_join_iff` | `Completeness.lean` |
| G(φ) is a cograph | `Formula.isCograph_toGraph` | `Propositions.lean` |
| p ∧ ¬p has no combinatorial proof | `and_not_isEmpty_combinatorialProof` | `Main.lean` |

```lean
theorem soundness_and_completeness (φ : Formula ι) :
    φ.IsTrue ↔ Nonempty φ.CombinatorialProof
```

## 3. The proofs, compared with the paper

**Soundness has a new proof.** The paper uses induction on the number of colour classes. Its key step, Lemma 5.7, splits a nice cograph as a fusion, and it relies
on Kotzig's theorem on graphs with a unique perfect matching, which is not in Mathlib. The formalization uses two lemmas instead.

* **(A)** Every clause of a nicely coloured cograph contains a whole colour class (`exists_colourClass_subset_of_isClause`).
* **(B)** If h : C → P is a skew fibration between cographs and K is a clause of P, then h⁻¹(K) is a clause of C (`isClause_preimage`).

Together they give soundness at once. The clause h⁻¹(K) contains an axiomatic class, so K is true. Both lemmas take a minimal counterexample and find an induced path on
four vertices. Lemmas 5.1–5.5 and 5.7 of the paper have no counterparts in the code.

*Proof of (A).* Let S be a clause of C that contains no class. Then every x ∈ S has a partner x\* ∉ S in its class, and x\* has a neighbour in S, because S is maximal.
Choose a smallest nonempty Y ⊆ S such that x\* has a neighbour in Y for each x ∈ Y. By minimality each x ∈ Y is the only neighbour in Y of some z\* with z ∈ Y, and since Y is
finite, every z\* with z ∈ Y has exactly one neighbour g(z) in Y, and g is a bijection. Let U be the union of the classes {x, x\*} with x ∈ Y. If x\*z\* were an edge, then
g(x) – x\* – z\* – g(z) would be an induced path. So the only edges in U are those between z\* and g(z), and U induces a perfect matching. This contradicts niceness.

*Proof of (B).* Since h is a homomorphism, h⁻¹(K) is stable. Suppose that some vertices outside it have no neighbour in it. Call them bad. Write A(x) for the set of neighbours of h(x) in K,
and choose a bad u with |A(u)| minimal. Skew lifting gives neighbours of u with smaller sets A. Let n be one of them with |A(n)| minimal. It is not bad, so it has a neighbour
m ∈ h⁻¹(K). One finds that h(u) and h(m) are adjacent, and lifting this edge at u gives a neighbour n′ of u with A(n′) strictly inside A(n). This contradicts the choice of n. Every step that would fail
gives an induced path in C or in P.

**Completeness follows the paper.** It splits P = (P₁ ∧ P₂) ∨ Q, uses Lemma 5.8, and fuses the two combinatorial proofs with Lemma 5.6. Soundness shows that each of the two proofs reaches its
Pᵢ. The paper uses induction on edges, the formalization uses induction on vertices. The induction runs over induced subgraphs `P[S]` (`IsClauseIn`, `TrueOn`, `IsSkewOn`, `CombProofOn`), so that the vertex type
never changes. For `S = univ` these are the notions of the paper.

**Cographs.** The paper cites the literature for the fact that a cograph with at least two vertices is a union or a join. `Cograph.lean` proves it directly: a graph without induced P₄ or its complement is
disconnected.

**Lemma 4.1** is proved with valuations. A valuation falsifies φ iff it falsifies every label of some clause of G(φ).

**Vertex types.** The vertex type of C lies in `Type`. Every finite type is equivalent to some `Fin n`, so nothing is lost.

## 4. Tests of the definitions

`PeirceTest.lean` (namespace `PWS.PeirceTest`) copies the two drawings of Peirce's law from pp. 1065 and 1066 of the paper into Lean, with the vertices numbered from left to right, and proves the following.

| Test | Lean |
|---|---|
| G(φ), as computed by `Formula.toGraph`, is the drawn labelled graph | `toGraph_peirce_adj`, `toGraph_peirce_label` |
| The drawn h satisfies every condition of Definition 3.1 | `figProof` |
| The image of the white class is p̄ p, as stated on p. 1069 | `image_white_class` |
| Of the 256 maps from the drawn C to G(φ), exactly two are combinatorial proofs: h and its mirror image | `figC_proofs`, `figC_proofs_peirce` |
| Candidates that violate exactly one condition are rejected: no skew lifting, a class that is not axiomatic, C not a cograph, a colouring that is not nice | `nearMiss_noEdge`, `nearMiss_discrete`, `nearMiss_path`, `nearMiss_xnor` |
| The colouring condition cannot fail alone, because niceness implies it | `isColouring_of_isNice` |
| The drawn C is a fusion of two coloured graphs, but no union and no join (p. 1072) | `figC_eq_fusion`, `fusedC_nice_cograph`, `figC_not_union_not_join` |
| The clauses of G(φ) are {p̄, q, p} and {p̄, p}, and both are true | `figG_isClause_iff`, `figG_graphTrue` |
| The obvious candidate for p ∧ ¬p fails only skew lifting (p. 1069) | `nearMiss_contradiction` |

Niceness cannot fail alone for Peirce's law. That test uses (p ∧ q) ∨ (¬p ∧ ¬q), which is not from the paper. The graph conditions are checked by `decide`, which evaluates them in the kernel.
`Example.lean` proves the same combinatorial proof of Peirce's law without evaluation (`peirceProof`).

## 5. From here on

The rest of the project fixes a sequent and compares combinatorial proofs over it. Two of them are *isomorphic over the sequent* if a bijection between their vertices preserves edges, non-edges and classes and commutes
with the two maps (`PWS.CPData.Iso`). An isomorphism renames vertices. It never moves the sequent. [Sequent calculi](sequent-calculi.md) describes how sequent proofs translate to combinatorial proofs.

## 6. Modules

| Module | Contents |
|---|---|
| `Basic.lean` | Graphs, cographs, colourings, skew fibrations, combinatorial proofs |
| `Clauses.lean`, `Propositions.lean` | Clauses, propositions, G(φ), Lemma 4.1 |
| `Cograph.lean` | Decomposition of cographs |
| `Soundness.lean`, `Completeness.lean`, `Main.lean` | The proofs and the final statements |
| `Example.lean`, `PeirceTest.lean` | Peirce's law and the tests |
