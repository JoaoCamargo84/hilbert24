# Sequent calculi and their combinatorial proofs

This document defines the three calculi of the project and the combinatorial proof of a sequent proof. It also explains how both are represented in Lean, so
that the statements in the other documents can be read in the code. Formulas have no constants here. [Units](units.md) adds ⊤ and ⊥.

Names are relative to `PWS.LKStar`.

## 1. Formulas and sequents

A *literal* is a name p or its negation p̄. Formulas are built from literals with ∧ and ∨. Negation is defined for all formulas by De Morgan's laws, and A → B is Ā ∨ B.

A *sequent* is a finite family of formulas, read as their disjunction. Different occurrences of a formula stay different. In p, p̄, p the first and the third formula are equal, but a link between the first two is not the
same as a link between the last two. This matters everywhere below: a comparison of two proofs never exchanges equal formulas of the conclusion.

## 2. The calculi

The rules are written with implicit exchange. The rules ∧ and Mix split the context. The rules ∨₀ and ∨₁ introduce one disjunct without a proof.

```
             Γ, A          Γ, B          Γ, A, B
 ax ─────    ∨₀ ─────────  ∨₁ ─────────  ∨ ─────────
    A, Ā     Γ, A ∨ B      Γ, A ∨ B      Γ, A ∨ B

    Γ, A    Δ, B           Γ    Δ        Γ, A, A          Γ
 ∧ ──────────────    Mix ─────────    C ─────────    W ──────
    Γ, Δ, A ∧ B            Γ, Δ          Γ, A          Γ, A
```

| Calculus | Axioms on | Contraction on | Weakening | Lean |
|---|---|---|---|---|
| **LK\*** (McKinley) | literals | literals and conjunctions | none | `Deriv`, `Perm.PT` |
| **LK\*W** | literals | literals and conjunctions | all formulas | `Weak.WPT` |
| **LK** | all formulas | all formulas | all formulas | `Weak.Full.FPT` |

All three contain the Mix rule. We say so when it is excluded. The cut rule is not included. [Cut elimination](cut-elimination.md) adds it.

LK\* proves every valid *formula* but not every valid *sequent*, since it cannot introduce a formula that plays no role. For example p, p̄, q has no proof in LK\*. LK\*W and LK prove every valid sequent, also without Mix.
[Proof identity](proof-identity.md) has the theorems.

## 3. The combinatorial proof of a proof

**The drawing.** The drawing of a cut-free proof π of Γ is a graph with links and a map from its vertices to the literals of Γ. It is defined by recursion.

* An axiom on a literal gives one link without an edge. An axiom on a compound formula A gives one vertex over each literal of A and of Ā, the edges of the graphs of both formulas, and a link for each literal of A.
* An ∧-rule on A ∧ B puts the drawings of its premises side by side and adds an edge between every vertex over A and every vertex over B.
* A Mix rule puts the two drawings side by side.
* The rules for ∨ and weakening add nothing.
* Contraction keeps the graph. The vertices over the two copies of A now lie over the same formula.

**The hub.** The drawing need not be a combinatorial proof if weakening is used. The first of the following proofs shows this.

```
 U:   d, d̄                             V:   d, d̄
     ───────── W                           ───────────── W
     d, d̄, c        b, b̄                   d, d̄, b̄
    ──────────────────────── ∧             ──────────────── W
       d, d̄, c ∧ b, b̄                      d, d̄, c ∧ b, b̄
```

In the drawing of U the vertex over b must lift the edge to c, but no vertex lies over c. The remedy is due to Hughes (*Towards Hilbert's 24th problem*, 2006). Remove the links that fail skew lifting, and repeat. In U the link on b is removed, and what remains is the
drawing of V.

Call a set of links *closed* if in the induced subgraph every vertex satisfies the lifting condition. The union of two closed sets is closed. So there is a largest closed set, and the subgraph that it induces is the **hub** of the drawing.

> **Theorem.** The hub of the drawing of a cut-free proof of Γ in LK is a combinatorial proof of Γ. For a proof in LK\* it is the whole drawing.

This is *the* combinatorial proof of π. In particular the hub is never empty.

| Statement | LK\* | LK\*W | LK |
|---|---|---|---|
| Drawing | `I`, `Perm.I` | `Weak.Ilax` | `Weak.Full.Ilax` |
| Hub | the drawing itself | `Weak.CP`, with `Weak.Hub` the set of links | `Weak.Full.CP` |
| Combinatorial proof in the sense of Hughes | `toCombinatorialProof` | `Weak.toCombinatorialProof` | `Weak.Full.toCombinatorialProof` |
| The source is a nicely coloured cograph | `proofGraph_nice` | `Weak.source_nice` | through the normal form, §5 |
| Skew lifting | `proofGraph_skew` | `Weak.source_skew` | |
| The hub is not empty | `extract_nonempty` | `Weak.hub_nonempty` | |
| Every provable sequent is valid | `sequent_valid` | `Weak.sequent_valid` | |

At an ∧-rule the two drawings are fused, so Hughes's Lemma 5.6 on fusions of nice cographs gives niceness. At a Mix rule nothing is joined, which is a fusion along empty sets. For skew lifting across a conjunction one takes a vertex in the other conjunct. If it is
adjacent to the required literal, a lift inside that conjunct gives a vertex that is not.

**Isomorphism.** Two combinatorial proofs of Γ are isomorphic if a bijection between their vertices preserves edges, non-edges and links and commutes with the maps to the literals of Γ (`PWS.CPData.Iso`). In the drawings of sequent proofs it is enough to rename the links: a link has one vertex over
a positive and one over a negative literal, so a renaming of the links determines the bijection. `CPIso` and `Weak.HubIso` compare drawings in this way, and `cpDataIso_iff_cpIso`, `Weak.annalsIso_iff_hubIso` and `Weak.Full.annalsIso_iff_hubIso` prove that both
notions agree.

## 4. Expansion nets

McKinley (*Canonical proof nets for classical logic*, 2013) represents a proof in LK\* by a forest with one tree for each formula of the sequent. A literal carries a multiset of links, a conjunction a multiset of pairs of trees, its *witnesses*, and a disjunction two trees, or one tree and a
default for the side that ∨₀ or ∨₁ introduced. The two translations of a proof, to a net (`EN`) and to a graph (`I`), are independent recursions. A map `E` from nets to graphs relates them: `I_eq_E_EN`.

McKinley conjectures (§5.1.2 of the paper) that nets and combinatorial proofs identify the same proofs. This is true for formulas without constants.

> **Theorem** (`cpDataIso_iff_netIso`). Two proofs of the same sequent in LK\* have isomorphic combinatorial proofs iff they have isomorphic expansion nets.

The proof recovers the net from the graph (`witness_recovery`, `existsUnique_witness`, `extract_injective`). Fix a conjunction A ∧ B and keep only the edges between vertices over A and vertices over B. Each witness gives one connected component, since both of its sides are nonempty and all edges between them are
present. No path leads from one witness to another. So the components are the witnesses, and the subgraph induced by a component determines the two trees by induction. With constants both facts can fail, because a side can be empty.

Three examples of the paper are checked in Lean.

| Example | Lean | Result |
|---|---|---|
| Remark 4: two orders of contracting three occurrences | `Examples.remark4` | Isomorphic nets and isomorphic graphs |
| §5.1.1: two proofs with the same four links | `Examples.section511` | The graphs over one conjunction have two and four edges. Neither nets nor graphs are isomorphic |
| Example 9: Peirce's law | `Examples.peirce_net`, `Examples.peirce` | The net of the paper, and a proof of the single formula |

## 5. From LK to LK\*W

Full LK allows axioms and contractions on all formulas. It does not give more combinatorial proofs.

> **Theorem** (`Weak.Full.normalize`). Every proof in LK is connected by local moves to a proof in LK\*W. All proofs on the way prove the same sequent, have the same number of Mix rules and the same drawing.

The moves are the expansion of an axiom on A ∧ B or A ∨ B into axioms on A and B, and the replacement of a contraction on A ∨ B by contractions on A and B, together with permutations. [Local moves](local-moves.md) describes them. `Weak.Full.toCombinatorialProof` is defined through a chosen normal form, and
`Weak.Full.toCombinatorialProof_indep` proves that any other normal form gives an isomorphic result. The hub can also be computed directly from the drawing of the proof in LK (`Weak.Full.CP`), and `Weak.Full.annalsIso_iff_hubIso` proves that this gives the same comparison.

## 6. Representation in Lean

**Two forms of LK\*.** `Deriv Γ` is the type of derivations of a list Γ of formulas, with explicit exchanges (`Swap`). All other calculi use trees with *addresses* and no exchange. `Perm.erase` translates the first form to the second, and `Perm.EN_erase` and `Perm.I_erase` prove that it keeps the
net and the drawing. An exchange of two equal formulas is visible in the addresses.

**Addresses.** An address (`Perm.Addr`) is a list of numbers with the *last* digit first. The formulas of a list have the addresses `[0]`, `[1]`, and so on. The children of x are

| Address | Meaning |
|---|---|
| `0::x`, `1::x` | the two inputs of the ∧- or ∨-rule at x |
| `2::x`, `3::x` | the two copies of the contraction at x |

A sequent is a partial map from addresses to formulas (`Perm.ASeq`). No address of a sequent lies above another one (`Perm.Incomp`). Many theorems have this as a hypothesis. It says nothing about provability.

**Proof trees.** A proof tree records the address of each rule: `ax p q a`, `un r x t` for the rules on one premise, `and x l r`, `mix l r`, and with weakening `wk x A t`. The four rules with one premise are `or₀ B`, `or₁ A`, `or₂` and `ctr` (`Perm.URule`).

| Type | Contents | "t proves Γ" | Embedding |
|---|---|---|---|
| `Perm.PT` | LK\* | `Perm.Proves t Γ` | |
| `Weak.WPT` | LK\*W | `Weak.WProves t Γ` | `Weak.strong` from `Perm.PT` |
| `Weak.Marked.MPT` | LK\*W with marks | `Weak.Marked.MProves t Γ` | `Weak.Marked.embed` from `Weak.WPT` |
| `Weak.Full.FPT` | LK with marks | `Weak.Full.FProves t Γ` | `Weak.Full.ofW` from `Weak.WPT`, `Weak.Full.ofM` from `Weak.Marked.MPT` |

The last two types have two more constructors, a mark and an empty proof. They are used only in the middle of paths of [local moves](local-moves.md#4-marks). A proof without them is called *ordinary* (`FPT.Ordinary`), and theorems about LK have this as a hypothesis. In LK
an axiom on a compound formula is a separate constructor `ident p q A`, so that an axiom on a literal has only one form. `Weak.Full.idt` covers both.

**The fixed sequent.** The graph of an addressed sequent is `Weak.target Γ`. Its vertices (`Weak.Site`) are pairs of an address and a leaf of the formula there. So two equal formulas have different vertices. `Weak.Site.label` gives the literal.

**How to read a statement.** A typical theorem looks like this.

```lean
theorem annalsIso_iff_markedEq (hp : FProves p Γ) (hq : FProves q Γ)
    (op : p.Ordinary) (oq : q.Ordinary) :
    (toCombinatorialProof hp op).toData.Iso (toCombinatorialProof hq oq).toData ↔ MarkedEq p q
```

It says: two proofs of Γ in LK have isomorphic combinatorial proofs over Γ iff they are related by the marked moves. "Annals" in a name refers to Hughes's definition in the Annals of Mathematics, and `HubIso` to the comparison of the hubs by renaming links.

**Counting Mix rules.** `MixFree.wMixes` and `Weak.Full.fMixes` count the Mix rules of a tree.

## 7. Modules

| Module | Contents |
|---|---|
| `LKStar.lean` | Formulas, `Deriv`, both translations of LK\*, the examples of §4 |
| `LKStarAnnals.lean` | The combinatorial proof of a proof in LK\*, in the sense of `PWS.CombinatorialProof` |
| `LKStarRecovery.lean` | Recovery of the net from the graph |
| `LKStarPerm.lean` | Addresses, `Perm.PT`, `Perm.erase` |
| `LKStarW.lean`, `LKStarWSlots.lean`, `LKStarWFusion.lean` | LK\*W, its drawing, niceness, the fixed sequent |
| `LKStarWHub.lean`, `LKStarWHubIso.lean`, `LKStarWAnnals.lean` | The hub and the combinatorial proof |
| `LKStarM.lean` | Marks and the empty proof |
| `LKStarF.lean`, `LKStarFSem.lean`, `LKStarFNorm.lean`, `LKStarFHub.lean` | LK, its drawing, the reduction to LK\*W, the combinatorial proof |
