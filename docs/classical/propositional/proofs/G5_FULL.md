# Contraction on disjunctions and compound axioms

Proof on paper. [G5_PROOF.md](G5_PROOF.md) and [G5_LOCAL.md](G5_LOCAL.md) treat **LK\*W**: unit-free LK\* plus weakening, with Mix, contraction only on literals and conjunctions, and atomic axioms. This document adds the two remaining features of Acclavio–Straßburger's LK (Fig. 2):

- **D**: contraction on any formula, in particular on disjunctions;
- **E**: identity axioms `⊢ A, Ā` on any formula.

The definitions of `G5_PROOF.md` §1 and the moves of `G5_LOCAL.md` §1 are used unchanged. The Lean names are listed in §8. The Lean proof uses only the binary shape of D and derives the others.

## 0. Results

1. **Two new local moves**, both ordinary and both leaving `Ilax` unchanged:
   - **D**, which distributes a contraction on `A∨B` over the two `∨`-rules that build its
     copies;
   - **E**, the η-expansion of a compound axiom.
2. **Normalisation (Lemma Nm).** Every derivation of the extended calculus reaches an LK\*W
   derivation with the same `Ilax`, using E, D, O1, O2 and the 24 families.
3. **The theorems for LK\*W extend.** Garbage commutation (Theorem A), local canonicity
   with global garbage collection (Theorem B), and local canonicity with markers
   (Theorem C‡) all hold for the extended calculus (Theorems A_F, B_F, C‡_F). This covers
   Acclavio–Straßburger's LK with Mix.
   - The generators are D and E, together with those of LK\*W.
   - O1 and O2 are also needed. For Theorem B_F they follow from garbage collection
     (Proposition G_F, `G5_OBSTRUCTION.md` §6); for Theorem C‡_F they are listed.
4. **The obstruction.** No finite set of sound ordinary local moves
   presents garbage collection in LK\*W^DE either (Theorem N_DE of `G5_OBSTRUCTION.md`, §6).
5. **Without Mix.** The theorem with marks also holds for proofs without Mix, and for proofs
   without Mix that use only the binary rule for `∨` (§7).

## 1. The calculus LK\*W^DE

LK\*W^DE has the rules of LK\*W, changed in two ways:

- **`C_x`** may contract any formula: from `Γ, A@2::x, A@3::x` to `Γ, A@x`.
- **`ax_A(p, q)`** proves `A@p, Ā@q` for any formula `A`. For a literal it is the old `ax`.

Acclavio–Straßburger's LK with Mix is the fragment without `∨₀` and `∨₁`. Their `∨` is our
`∨`, and their rules otherwise coincide with ours once addresses are assigned. `∨₀` and `∨₁`
are definable there by O3: `∨₀[B]_x ρ ⇌ ∨_x(W[B]_{1::x} ρ)`.

**Translation.**

- *Contraction* is translated as before: the two copies are merged leaf by leaf. This never
  depended on the shape of the formula.
- *A compound axiom* is translated by its η-expansion: `Ilax(ax_A(p,q)) := Ilax(η_A(p,q))`,
  where

  ```
  η_ℓ(p,q)     := ax(p,q)                                           (ℓ a literal)
  η_{A∧B}(p,q) := ∨_q( ∧_p( η_A(0::p, 0::q), η_B(1::p, 1::q) ) )
  η_{A∨B}(p,q) := ∨_p( ∧_q( η_A(0::p, 0::q), η_B(1::p, 1::q) ) )
  ```

  This is the identity combinatorial proof on `A`, the standard reading of an identity
  axiom. Every couple of `Ilax(ax_A(p,q))` has one token over `p` and one over `q`.

## 2. The moves D and E

**D. Distributing a contraction over a disjunction.** Let `C_x` contract `A∨B`. For each
copy `c ∈ {2, 3}`, let `R_c` be a rule of `∨` type at `c::x`, with set of input digits
`I_c ⊆ {0, 1}`: `{0,1}` for `∨`, `{0}` for `∨₀`, `{1}` for `∨₁`. Then

```
C_x( R₂( R₃ ρ ) )  ⇌  R_x( C_{d::x} for each d ∈ I₂ ∩ I₃ ( ρ⟨κ⟩ ) )
```

- `R_x` is the rule of `∨` type at `x` with input set `I₂ ∪ I₃`. When an input is missing,
  its disjunct is the default.
- `κ` readdresses `ρ`:
  - `u ++ (d::c::x) ↦ u ++ (c::d::x)` when `d ∈ I₂ ∩ I₃` (the copy `c` of disjunct `d`
    becomes copy `c` of the new contraction at `d::x`);
  - `u ++ (d::c::x) ↦ u ++ (d::x)` when `d` is in only one of `I₂`, `I₃` (no contraction is
    needed);
  - every other address is fixed.

  `κ` is injective on the addresses of `ρ`, by the decomposition argument of
  `G5_LOCAL.md` §1.1. Every address of `ρ` is `u ++ z` for a unique conclusion address `z`,
  and the conclusion addresses not below `x` are incomparable with `x`.

The four shapes, up to symmetry, are:

| Copies | Right-hand side |
|---|---|
| `∨`, `∨` | `∨_x(C_{0::x} C_{1::x} ρ⟨κ⟩)` |
| `∨₀`, `∨` | `∨_x(C_{0::x} ρ⟨κ⟩)`, where `B` comes from copy 3 only |
| `∨₀`, `∨₁` | `∨_x(ρ⟨κ⟩)`, with no contraction left |
| `∨₀`, `∨₀` | `∨₀_x(C_{0::x} ρ⟨κ⟩)` |

A copy introduced by a weakening is handled by O2, which is now allowed for any formula.

**E. η-expanding a compound axiom.**

```
ax_{A∧B}(p,q) ⇌ ∨_q( ∧_p( ax_A(0::p, 0::q), ax_B(1::p, 1::q) ) )
ax_{A∨B}(p,q) ⇌ ∨_p( ∧_q( ax_A(0::p, 0::q), ax_B(1::p, 1::q) ) )
```

**Proposition S_F (soundness).** D and E leave `Ilax` unchanged up to a bijection of wires.
By compositionality, and by Lemma G‡ of `G5_LOCAL.md` when marks are present, both are
sound in every context.

*Proof.*

- **D.** A leaf of `A∨B` at `x` has a path `(d, u)` with `d ∈ {0,1}`.
  - Left side: a token of copy `c` over the leaf `(d, u)` of `c::x` is sent to `(d, u)` by
    `C_x`.
  - Right side: it is sent to `u` at `d::x`, by `C_{d::x}` or directly, and then to `(d, u)`
    at `x` by `R_x`.
  - Neither `C` nor a rule of `∨` type adds edges.
- **E.** `Ilax` of the left side is defined as that of its η-expansion, which is the right
  side with each axiom expanded in turn. Use compositionality. ∎

## 3. Garbage commutation and the marked moves extend

**Theorem A_F.** Theorem A of `G5_PROOF.md` holds for LK\*W^DE. Only two cases need
comment; the others are word for word the same.

- **`C` on any formula.** The proof in `G5_PROOF.md` §2 compares, for each copy, the
  adjacency of leaf paths before and after merging. It never used the shape of the formula.
  `ε_S` readdresses the surviving copy exactly as before.
- **`ax_A(p,q)`.**
  - If `S` meets `{p, q}`, every couple has a token over `S`, so the hub is empty and
    `ε_S = none`.
  - Otherwise `Ilax(ax_A)` is the translation of an LK\* derivation, which has no garbage.
    So the hub is everything, and `ε_S` keeps the axiom.

In the same way, Lemma G (`G5_PROOF.md` §2.5), Lemma G‡ and Proposition S
(`G5_LOCAL.md` §3) extend:

- M2(b) for `C` applies to any formula;
- M4 applies to compound axioms, since every couple passes through `p` and through `q`;
- O2 applies to any formula.

**Theorem L_F.** Theorem L of `G5_LOCAL.md` holds for LK\*W^DE: `π ⟶* gc(π)` by O1–O4 and
M1–M5. The proof of Lemma R is unchanged; its axiom case uses M4 for compound axioms.
In Lean it is `theoremL_F`, with garbage collection defined from excision on full proofs, in the
direction of the rules.

## 4. Normalisation

**Lemma Nm.** Every LK\*W^DE derivation `π` can be transformed into an LK\*W derivation `π̂`
using E, D, O1, O2 and the 24 families, with `Ilax(π̂) = Ilax(π)` up to a bijection of
wires.

*Proof.*

1. **Compound axioms.** Apply E while compound axioms remain. Each step replaces an axiom on
   `A∘B` by axioms on `A` and on `B`. The multiset of the sizes of the formulas of compound
   axioms decreases, so this terminates.
2. **Contractions on disjunctions.** While a contraction on a disjunction remains, choose one
   such contraction `C_x` on `A∨B` with no other contraction on a disjunction above it.
   - Each copy at `c::x` was introduced by one of:
     - a rule of `∨` type at `c::x`;
     - a weakening at `c::x`.

     It was not introduced by an axiom, since after step 1 all axioms are atomic. It was not
     introduced by a contraction, since `C_x` was chosen topmost.
   - No rule between that introduction and `C_x` acts on `c::x`. So the 24 families (for a
     rule of `∨` type) or O1 (for a weakening) move the introduction down to directly above
     `C_x`. The families commute a unary rule with any rule below it that does not act on
     its address.
   - If a copy is weakened, apply O2. Otherwise apply D.
   - Either way, the contraction on `A∨B` is replaced by at most two contractions, on `A`
     and on `B`. The multiset of the sizes of contracted disjunctions decreases, so this
     terminates.

Every move used leaves `Ilax` unchanged (Proposition S of `G5_LOCAL.md`, and Proposition
S_F). ∎

## 5. Local canonicity for full LK with Mix

**Theorem B_F.** For LK\*W^DE
derivations `π`, `π′` of the same sequent, the following are equivalent:

- `CP(π) ≅ CP(π′)`;
- `π` and `π′` are related by the equivalence `≈_F` generated, in all contexts of
  LK\*W^DE, by:
  1. the 24 families, as schemes. Their redexes never need contraction on a disjunction,
     though their contexts may contain one;
  2. D;
  3. E;
  4. garbage collection `π ≈ gc(π)` on LK\*W^DE derivations, with `ε` as in Theorem A_F.

*Proof.*

- **(⇐)** D and E are sound (Proposition S_F). Garbage collection is sound by Theorem A_F
  and Lemma G, as in `G5_PROOF.md` §3.
- **(⇒)** By Lemma Nm, `π ⟶* π̂` and `π′ ⟶* π̂′`, with the same `Ilax` and hence the same
  `CP`.
  - Lemma Nm uses O1 and O2 (on any formula), which are not generators. They lie in `≈_F`
    by Proposition G_F (`G5_OBSTRUCTION.md` §6): each instance satisfies `gc(l) = gc(r)`,
    so `C[l] ≈ C[gc l] = C[gc r] ≈ C[r]`.
  - Its family steps are ordinary family instances: the chosen contraction is topmost, so
    no contraction on a disjunction lies inside the redex.
  - Then `CP(π̂) ≅ CP(π̂′)`, and Theorem B of `G5_PROOF.md` gives `π̂ ≈ₑ π̂′`. Its
    generators are instances of 1 and 4. ∎

D and E cannot be dropped. Their two sides are different derivations even when nothing is
garbage, so garbage collection does not produce them.

**Theorem C‡_F (with markers).** For LK\*W^DE derivations `π`, `π′` of the same
sequent, the following are equivalent:

- `CP(π) ≅ CP(π′)`;
- `π` and `π′` are connected, through marked derivations, by:
  - the 24 families;
  - D and E;
  - O1–O4, with **O2 extended to any formula**;
  - M1–M5, with **M2(b) extended to contraction on any formula** and **M4 extended to
    compound axioms**.

*Proof.* As for Theorem B_F, using Theorem C‡ of `G5_LOCAL.md` in place of Theorem B.
Lemma Nm uses only listed moves. The extended O2, M2(b) and M4 are sound: the proof of
Proposition S never used the shape of the contracted formula, and every couple of `ax_A`
passes through `p` and through `q`. ∎

**Corollary (Acclavio–Straßburger's LK with Mix).** Let `π`, `π′` be two such derivations
of the same sequent. They have isomorphic combinatorial proofs (Hughes's hub of the token
tracing) iff they are connected as in Theorem B_F or C‡_F. The canonical form can be
written in their rules, by expanding defaults with O3: `∨₀[B]_x ρ ⇌ ∨_x(W[B]_{1::x} ρ)`.

Intermediate steps may leave their rule set: they may use `∨₀`, `∨₁`, marks and `∗`.

*Caveat.* Here "combinatorial proof" means `Hub(Ilax π)`, as in `G5_PROOF.md` §1.3. A
translation that handles weakening by McKinley's coarse excision (drop the whole other
premise) gives a different object in general; the example at the top of `G5_PROOF.md`
shows this. The corollary is about Hughes's hub.

## 6. The obstruction (Theorem N) for the extensions

**With compound axioms: Theorem N holds verbatim.** A derivation of `Σ_n` (`G5_LOCAL.md`
§5.2) contains only atomic axioms.

- An axiom `ax_A(p,q)` produces occurrences of `A` and `Ā`. By (Φ1), these trace to
  positions of `Σ_n` carrying those formulas.
- The only complementary pairs among the subformulas of `Σ_n` are `d, d̄` and `b_i, b̄_i`.
  `Σ_n` has no subformula `Z̄_j`, and no complement of `e` or of `e ∧ Z₁`.

So every derivation in a chain from `π_n`, including each `r(θ)` used in Lemma N1, is a
derivation of the old kind as far as (Φ1)–(Φ5) are concerned, and the proof applies
unchanged.

**With contraction on disjunctions: Theorem N_DE** (`G5_OBSTRUCTION.md`).

- **Why the proof of Theorem N does not carry over.** It breaks at the origin fact (Φ5). Once disjunctions can be
  contracted, the tokens of one occurrence of a disjunction can come from several copies.
- **The fix.** Use a different family `π^Y_s`: a pure conjunction `Y` of `s` atoms, below
  `s` disjunctions, below the killing conjunction. The invariant is an occurrence of `Y`
  carrying a full **clique** of tokens.
- **Why the clique works.** Edges are created only by `∧`. Contraction and the `∨` rules
  never join separate copies. So a full clique comes from a single occurrence of `Y`
  (Lemma O, which replaces (Φ5)). Away from the killing conjunction the clique is live
  (Lemma Λ).
- **What the theorem covers.** Theorem N_DE holds for any finite set of sound ordinary
  schemes, together with the 24 families, D and E. Contexts, reverse moves, bounded
  deletion or duplication of holes, readdressing by transport, `∗`, contraction on any
  formula and compound axioms are all handled. Readdressing must be transport: raw address
  substitutions inside holes break the key lemma (`G5_OBSTRUCTION.md` §11).
- **Corollary.** It holds for Acclavio–Straßburger's LK with Mix.

Markers remain the way out: Theorem C‡_F.

## 7. Without Mix

Garbage collection can turn a dead conjunction into a Mix of two surviving premises. For permutations and garbage collection, even two proofs with five rules can require a detour through Mix. Two local equations with the empty proof repair this for LK\*W, see [local-moves.md](../local-moves.md#5-without-the-mix-rule).

The extension to full LK normalises both proofs as in §4, which keeps the number of Mix rules and the drawing at every step, applies the theorem for LK\*W without Mix to the normal forms, and reverses the second normalisation. For the presentation with only binary disjunction, the default rules are
translated using O3. Every translated move is a finite path of moves with binary disjunctions, with one more scheme that collapses a binary disjunction of two weakened inputs.

## 8. Lean

Names are in `PWS.LKStar.Weak.Full`.

| Statement | Lean | Module |
|---|---|---|
| Soundness of D (binary) and E | `law_d`, `law_eConj`, `law_eDisj` | `LKStarFDE` |
| All nine ordered shapes of D, in marked contexts | `PWS.LKStar.G12.c6`, `PWS.LKStar.G13.g1` | `LKStarG12Mixed`, `LKStarG13Shortcut` |
| Theorem A_F, Lemma G_F | `theoremA`, `lemmaG_F` | `LKStarFCollect`, `LKStarFExcEq` |
| Lemma Nm | `normalize` | `LKStarFNorm` |
| Theorem B_F | `theoremBF`, `annalsIso_iff_excEqF` | `LKStarFExcEq` |
| Theorem L_F | `theoremL_F`, `theoremL_F_path` | `LKStarFLGc` |
| Theorem C‡_F | `hubIso_iff_markedEq`, `annalsIso_iff_markedEq` | `LKStarFCanon` |
| Theorem C‡_F without Mix, with binary `∨` | `hubIso_iff_mfPath`, `hubIso_iff_bPath` | `LKStarFCanon`, `LKStarFBin` |
