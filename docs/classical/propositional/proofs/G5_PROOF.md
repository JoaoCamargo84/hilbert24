# Local canonicity for LK with weakening

Proof on paper for LK\*W: unit-free LK\* with Mix, extended by weakening.

- §1 fixes the definitions. The other documents in this folder and the Python model use them.
- §2 proves **Theorem A**: garbage collection commutes with the translation (Hughes 2006, Prop. 7.2, sketched there), and **Lemma G**, its version in contexts.
- §3 proves **Theorem B**: two derivations have isomorphic combinatorial proofs iff permutations and garbage collection connect them. It is the classical counterpart of Theorem 53 of *Intuitionistic proofs without syntax* (local equivalence and excising).

Everything here is also proved in Lean, see §4. [local-moves.md](../local-moves.md) gives an overview.

**Which excision?** Excision must keep everything that garbage collection keeps. It is Hughes's *syntactic hub* (2006, §7.1), not the coarser excision in the proof of McKinley's Prop. 4, which drops the whole other premise of a conjunction one of whose conjuncts is weak.

The two differ. Take `⊢ p, p̄, q∧r, r̄, u, ū` obtained from

```
ax p, ax u, ax r  ;  q weakened  ;  ∧ on q and r  ;  Mix
```

with the axiom on `u` inside the right premise of the `∧`. Garbage collection deletes the
couple `r, r̄`, but keeps `u, ū`: its tokens have nothing to do with `q`. Dropping the whole
right premise would lose `u, ū` and break Theorem A. Hughes 2006 discusses this example in §7.

## 1. Definitions

### 1.1 Calculus LK\*W

Formulas, addresses and sequents are as in `LKStarPerm.lean`:

- unit-free negation normal form;
- addresses with the last digit first, the children of `x` being `d :: x`;
- sequents are partial maps `Addr → Option Formula` with pairwise incomparable addresses.

**LK\*W** is LK\* plus weakening. Its rules are:

| Rule | From | To |
|---|---|---|
| `ax` | | `a` at `p`, `ā` at `q` |
| `∨₀`, `∨₁`, `∨` at `x` | as in LK\* | |
| `∧` at `x` | `Γ₁, A@0::x` and `Γ₂, B@1::x` | `Γ₁, Γ₂, A∧B@x` |
| `Mix` | `Γ₁` and `Γ₂` | `Γ₁, Γ₂` |
| `C` at `x` | `Γ, A@2::x, A@3::x` | `Γ, A@x` (A a literal or a conjunction) |
| **`W` at `x`** | `Γ` | `Γ, A@x` (any `A`, `x` fresh) |

In Lean this is `PT` with one more constructor, `wk (x : Addr) (A : Formula) (t : PT)`. It
needs its own `concl`, `WF` and `Proves`, with the same freshness and disjointness conditions.

LK\*W is complete for classical propositional logic. It differs from Acclavio–Straßburger's
LK (Fig. 2) in two respects. Both restrictions are lifted in [G5_FULL.md](G5_FULL.md):

- **contraction on disjunctions** is excluded (Extension D);
- **compound identity axioms** `⊢ A, Ā` are excluded (Extension E). They bring
  η-expansion equations.

### 1.2 Lax combinatorial proof `Ilax`

`Ilax π` is Hughes's token tracing (2006, §1.2). It works as `direct` in `LKStarPerm.lean`,
with one more case: **`W` at `x` puts the empty graph at `x`**. The wires (couples) are the
axioms of `π`. A token is a wire with a sign, and it lies over a leaf `(root, path)`. Edges
appear only at `∧`, between every token over the left conjunct and every token over the right
one. Edges never join different roots.

`Ilax` is compositional: the graph of a rule's conclusion is a function of the graphs of its
premises.

### 1.3 Skew lifting and the hub

The **formula graph** of a sequent is the disjoint union of the graphs of its occurrences.
In the graph of a formula:

- the vertices are its leaves;
- two leaves are **adjacent** iff their lowest common ancestor is a conjunction. This is the
  join for `∧` and the union for `∨` (Hughes's `G(Γ)`).

Let `f` be a coupling over `Γ`: a set of wires, their tokens over leaves, and edges between
tokens. A token `t` over leaf `ℓ` satisfies **skew lifting** (Hughes's condition (C5)) when:

> for every leaf `y` adjacent to `ℓ` there is a token `z` joined to `t` by an edge whose leaf is
> not adjacent to `y` (it may be `y` itself).

A *sub-coupling* keeps a set `K` of wires, with their tokens and the edges among them. It
*avoids* a set `S` of addresses if none of its tokens lies over an occurrence at an address
in `S`.

**Hub.** `Hub_S(f)` is the union of all sub-couplings that avoid `S` and in which every token
satisfies skew lifting.

- Skew lifting is preserved by unions (Hughes, Lemma 5.4), so `Hub_S(f)` is itself such a
  sub-coupling: the largest one.
- It equals the result of deleting first every couple with a token over `S`, and then
  exhaustively deleting couples that contain a token failing skew lifting (Hughes, Def. 5.1
  and Lemma 5.2).
- `Hub := Hub_∅`.

The **combinatorial proof** of an LK\*W derivation is `CP(π) := Hub(Ilax π)`: `Ilax π`
restricted to the wires of the hub. Two of them are **isomorphic** when one bijection of
these wires preserves the leaf of each token and the edges. This is `CPIso` on the restricted
graphs.

**Roots and padding.** Like `Ilax π`, `Hub_S(Ilax π)` has a graph at *every* address of the
conclusion `Γ`. At a root that keeps no token it is the empty graph, not "no root". So `Hub(Ilax
π)` and `I(ε π)` must be compared through two operations:

- `pad_Γ G` adds the empty graph at every address of `Γ` where `G` has none;
- `I? none` is the empty forest, and `I? (some ρ) := I ρ`.

### 1.4 Excision `ε_S`

Fix a set `S` of conclusion addresses, the occurrences *forced weak*. `ε_S(π) : Option PT` is
the syntactic hub of `π` when the occurrences in `S` are declared dead. It is defined by
recursion on `π`. Below, `π₀`, `π₁`, `π₂` are the premises, and `Mix?` is Mix on optional
derivations (`Mix? none ρ = ρ`, and so on).

- **`ax` at `p, q`:** `none` if `p ∈ S` or `q ∈ S`; otherwise the axiom.
- **`W` at `x`:** `ε_{S∖{x}}(π₀)`.
- **`∨`-rule at `x`:** `S' := S` with `x` replaced by its inputs, if `x ∈ S`. Compute
  `ε_{S'}(π₀)` and see which inputs survive in its conclusion. Both survive: `∨`. Only `0::x`:
  `∨₀`. Only `1::x`: `∨₁`. The same rule applies to `∨₀` and `∨₁`, which have one input. None:
  `ε_{S'}(π₀)` itself, so the disjunction is dead.
- **`C` at `x`:** `S' := S` with `x` replaced by `2::x, 3::x`, if `x ∈ S`. Compute
  `ε_{S'}(π₀)`.
  - Both copies survive: `C` at `x`.
  - Only copy `c :: x` survives: **readdress** every address below `c :: x` to the same stem
    below `x`, so the surviving copy becomes the occurrence at `x`. No bijection of all
    addresses can do this while fixing everything outside `x`.
    Use a readdressing lemma for maps that are injective on the addresses of the surviving
    subproof and commute with taking children there.
  - Neither survives: `ε_{S'}(π₀)`.
- **`Mix`:** `Mix?(ε_{S∩Γ₁}(π₁), ε_{S∩Γ₂}(π₂))`.
- **`∧` at `x`:**
  - If `x ∈ S`, the result is `Mix?(ε_{S₁ ∪ {0::x}}(π₁), ε_{S₂ ∪ {1::x}}(π₂))`, with
    `S₁ := S ∩ Γ₁` and `S₂ := S ∩ Γ₂`.
  - Otherwise, let `ρ₁ := ε_{S₁}(π₁)` and `ρ₂ := ε_{S₂}(π₂)`.
    - **A dead** (`0::x` is not in the conclusion of `ρ₁`): `Mix?(ρ₁, ε_{S₂ ∪ {1::x}}(π₂))`.
    - **Else B dead** (`1::x` is not in the conclusion of `ρ₂`):
      `Mix?(ε_{S₁ ∪ {0::x}}(π₁), ρ₂)`.
    - **Else:** `∧` at `x` of `ρ₁` and `ρ₂`.

`ε := ε_∅`. By induction `ε(π) ≠ none`: forcing only ever happens inside one premise of a
conjunction, and the other premise keeps a non-empty hub.

The **strong subsequent** `Γ⁺` is the conclusion of `ε π`: the occurrences of `Γ` that are not
dead. Inside a strong occurrence, dead parts can only lie under disjunctions, and appear as
`∨₀` or `∨₁`. Formulas are never changed. The dead occurrences form `Γ⁻`.

**Garbage-collected form.** `gc(π) := W_{Γ⁻}(ε π)` re-adds the dead occurrences by weakenings,
in increasing address order. Then `gc(π)` is an LK\*W derivation of `Γ`.

*Complexity.* As a definition the recursion is fine. Computed literally, it redoes a
premise each time a conjunct dies, which is exponential in the nesting. To compute `ε_S` and
the hub, use Hughes's closure (the umbra) or iterative deletion on `Ilax`. Both are
polynomial. The recursion is the specification.

*Remark.* `ε_S` is a recursive presentation of Hughes's syntactic hub. The closure rules there
(axiom, conjunction, predecessor) are exactly what the recursion propagates: forcing a
conjunct dead when its partner is dead, and lifting `S` through `∨` and `C`. Proving the two
equal is optional.

### 1.5 The relation `≈ₑ`

`≈ₑ` on LK\*W derivations is the equivalence generated, in all proof contexts, by:

1. the **24 families** of [permutations](../local-moves.md#the-24-families) (the `RStep` shapes of `LKStarPerm.lean`, with the same
   side conditions), now acting on LK\*W derivations;
2. **garbage collection**: `π ≈ₑ gc(π)`.

This is the classical counterpart of local equivalence plus excising in Theorem 53 of the
intuitionistic paper. Their excising deletes a subproof; ours deletes exactly what garbage
collection deletes, which is canonical and polynomial-time.

The usual weakening laws need not be generators, because they follow from 2:

- moving a `W` past another rule;
- contracting with a weakened copy;
- absorbing a weakened disjunct into `∨₀` or `∨₁`.

In each case both sides have the same `gc`, so `π ≈ₑ gc π = gc π′ ≈ₑ π′`.

### 1.6 Statements

**Theorem A (garbage commutation).** For every good LK\*W derivation `π` of `Γ`, and every set
`S` of conclusion addresses:

```
Hub_S(Ilax π)  ≅  pad_Γ (I? (ε_S π)).
```

The wires of `ε_S π` are a subset of those of `π`. The isomorphism is this inclusion, and
after identifying wires the two sides are equal.

In particular the combinatorial proof of an LK\*W derivation is, up to padding, that of an
LK\* derivation of its strong subsequent. It is non-empty, since `ε π ≠ none`.

**Corollary A″.** `Hub(Ilax π) ≅ Ilax(gc π)`. Both sides now have the same conclusion `Γ`:
the weakenings in `gc π` are exactly the padding.

**Lemma G (contextual garbage collection).** For every proof context `C[·]` of LK\*W, such that
`C[π]` is good: `CP(C[π]) ≅ CP(C[gc π])`. The proof is in §2.5.

**Theorem B (local canonicity for LK\*W).** For LK\*W derivations `π`, `π′` of the same
sequent: `CP(π) ≅ CP(π′) ⟺ π ≈ₑ π′`.

**Local moves.** Garbage collection acts on a whole subproof. [G5_LOCAL.md](G5_LOCAL.md) asks whether finitely many local moves can replace it. The answer is no for ordinary LK\*W derivations (Theorem N there), and yes with marks and the empty proof (Theorem C‡).

## 2. Proof of Theorem A

We use the characterisation of §1.3: `Hub_S(f)` is the largest sub-coupling avoiding `S` in
which every token satisfies skew lifting. We write *closed* for such a sub-coupling. Two facts
are used throughout:

- **(F1)** An edge only ever joins tokens of the same root.
- **(F2)** Adjacency of leaves only ever relates leaves of the same root.

So whether a token satisfies skew lifting depends only on its own root: on the tokens and
edges there, and on that root's formula.

We argue by induction on `π`, with `S` arbitrary, and consider the last rule.

**`ax` at `p, q`.** If `p ∈ S` or `q ∈ S`, the only couple has a token over `S`, so the hub is
empty, and `ε_S = none`. Otherwise `p` and `q` are different roots, each a single leaf with
no adjacent leaf, so skew lifting holds vacuously and the hub is the axiom.

**`W` at `x`.** `Ilax` adds the root `x` with no tokens. Its leaves are adjacent to no other
root (F2). The closed sub-couplings of the two couplings are the same, and avoiding `x` is
automatic. So `Hub_S = Hub_{S∖{x}}(Ilax π₀)`, which matches `ε_S`.

**A `∨`-rule at `x`.** In the formula graph, `A∨B` is the disjoint union of `A` and `B`. So the
root `x` of the conclusion is the roots `0::x` and `1::x` of the premise, placed side by side,
with the same leaves, the same adjacency and the same tokens and edges. A token lies over `x`
iff it lies over one of the inputs. Closed sub-couplings avoiding `S` correspond exactly to
closed sub-couplings of the premise avoiding `S'`. Which inputs keep tokens decides the rule
kind, so the restriction is `I(ε_S π)`.

**`C` at `x`.** The two copies are separate roots in the premise, and the conclusion merges
them leaf by leaf. Consider a token `t` over copy `c`. By (F1) all its neighbours lie over
copy `c` too. The leaves adjacent to `t`'s leaf inside the merged formula correspond to the
leaves adjacent to it inside copy `c`, because the formula is the same. So skew lifting holds
at `t` before merging iff it holds after. The closed sub-couplings correspond, with
`S ↔ S'`.

- If both copies keep tokens, the restriction is `I` of the contraction.
- If only copy `c` does, the merged graph at `x` is copy `c`'s graph, which is `I` of the
  readdressed derivation.
- If neither does, `x` has no tokens.

**`Mix`.** The coupling is the disjoint union of the two premises' couplings, over disjoint
roots. By (F1) and (F2), a sub-coupling is closed iff its two parts are. So the hub is the
union of the two hubs.

**`∧` at `x`.** `Ilax π` consists of:

- `Ilax π₁` over `Γ₁` and `A` at `0::x`;
- `Ilax π₂` over `Γ₂` and `B` at `1::x`;
- the roots `0::x` and `1::x` merged into `A∧B` at `x`;
- the *cross edges*, joining every token over `A` to every token over `B`.

In `A∧B` every leaf of `A` is adjacent to every leaf of `B`.

*Restriction lemma.* Let `K` be a closed sub-coupling of `Ilax π`. Then its part `K₁` from
`π₁` is closed in `Ilax π₁`, and likewise for `π₂`.

- A token over `Γ₁` has the same leaves, neighbours and adjacent leaves as before.
- Take a token `t` over `A`, and a leaf `y` of `A` adjacent to its leaf. The witness `z` given
  by closedness of `K` cannot lie over `B`, since every leaf of `B` is adjacent to `y`. So `z`
  lies over `A` and belongs to `K₁`.

*Case `x ∈ S`.* No token may lie over `x`, so `K` has no tokens over `A` or `B`. Then `K` is
closed iff its two parts are, avoiding `S₁ ∪ {0::x}` and `S₂ ∪ {1::x}`. This gives the hub, and
it matches `ε_S`.

*Case `x ∉ S`.* Let `H₁ := Hub_{S₁}(Ilax π₁)` and `H₂ := Hub_{S₂}(Ilax π₂)`. These are
`I(ρ₁)` and `I(ρ₂)` by induction.

- **(i) Both conjuncts have tokens.** Suppose `H₁` has a token over `A` and `H₂` has one over
  `B`. We show that `H := H₁ ∪ H₂` (with its cross edges) is closed in `Ilax π`.
  - Tokens over `Γ₁` or `Γ₂` are unchanged.
  - Take a token `t` over `A`. For leaves `y` in `A`, the witness from `H₁` still works.
  - For a leaf `y` in `B`, pick a token `w` of `H₂` over `B`. It is a neighbour of `t`, by a
    cross edge. If `w`'s leaf is not adjacent to `y`, it is the witness. Otherwise skew lifting
    in `H₂`, at `w` for `y`, gives a neighbour `z` of `w` whose leaf is not adjacent to `y`.
    By (F1), `z` lies over `B`, so it is joined to `t` by a cross edge, and it is the witness.
  - Tokens over `B` are symmetric.

  So `H` is a closed sub-coupling avoiding `S`, and `H ⊆ Hub_S`. Conversely, by the
  restriction lemma the parts of `Hub_S` lie in `H₁` and in `H₂`. So `Hub_S = H`, the
  restriction of `Ilax π` to the wires of `∧(ρ₁, ρ₂)`, which is `I` of it. The cross edges
  are exactly the edges the `∧` adds.
- **(ii) `A` has no token in `H₁`.** Let `K` be closed and avoid `S`. Its part `K₁` lies in
  `H₁`, so it has no token over `A`.

  Suppose `w` were a token of `K` over `B`. Take any leaf `y` of `A`; it is adjacent to `w`'s
  leaf. The neighbours of `w` lie over `B`, whose leaves are all adjacent to `y`, or over `A`,
  where there are none. So skew lifting fails at `w`, and `K` has no token over `B`.

  Hence `K₂` avoids `S₂ ∪ {1::x}`, and `Hub_S` lies in `H₁ ∪ Hub_{S₂ ∪ {1::x}}(Ilax π₂)`. This
  union has no token over `x` at all, so by (F1) and (F2) it is closed. Therefore it is the
  hub, which is `I(Mix?(ρ₁, ε_{S₂ ∪ {1::x}} π₂))`.
- **(iii) `B` has no token in `H₂`, but `A` has one.** Symmetric to (ii).

Every edge of the restriction is an edge of `I(ε_S π)`, and conversely. Each rule of `ε_S π`
creates exactly the edges among surviving tokens that the corresponding rule of `π` creates:
an `∧` that became Mix had no surviving tokens over its conjuncts. ∎

**Corollary A′.** `CP(π) ≅ pad_Γ(I(ε π))`, and `I(ε π)` is a genuine combinatorial proof. Indeed `ε π` is an LK\*
derivation (`LKStarAnnals`, part B). Hughes notes that the hub of a coupling is a
combinatorial proof whenever it is non-empty.

### 2.5 Proof of Lemma G

`Ilax` is compositional, so `Ilax(C[π]) = C̃(Ilax π)`. Here `C̃` is the operation on couplings
built from the rules of `C`: it merges roots at unary rules, takes disjoint unions at Mix and
at `∧`, adds the cross edges at `∧`, puts empty graphs at `W`, and adds the couplings of the
other branches.

1. **Restriction.** If `K` is a closed sub-coupling of `C̃(f)`, then its part from the hole is
   closed in `f`. This holds rule by rule, by the cases of §2: skew lifting is unchanged
   through unary rules and Mix, and the `∧` case is the restriction lemma. Then induct on the
   depth of the context.
2. **Compatibility.** `C̃` commutes with restriction to a set of wires of the hole. The edges
   that `∧` adds among the surviving tokens are the same either way.
3. Hence `Hub(C̃(f)) = Hub(C̃(Hub f))`.
   - **(⊆)** Let `K := Hub(C̃(f))`. By 1 its part from the hole lies in `Hub f`. By 2, `K` is
     then a sub-coupling of `C̃(Hub f)`. It is still closed there, because closedness depends
     only on a sub-coupling's own tokens and edges. So `K ⊆ Hub(C̃(Hub f))`.
   - **(⊇)** By 2, `Hub(C̃(Hub f))` is a closed sub-coupling of `C̃(f)`.
4. Take `f := Ilax π`. By Corollary A″, `Hub f ≅ Ilax(gc π)`. Also `Ilax(gc π)` equals its own
   hub, because `ε(gc π) = ε π` (§3). `C̃` respects renaming of wires. Therefore

   ```
   CP(C[π]) = Hub(C̃(Hub f)) ≅ Hub(C̃(Ilax(gc π))) = CP(C[gc π]).  ∎
   ```

A surrounding inference can never rescue a wire that the hub of a premise has discarded.

## 3. Proof of Theorem B

**(⇐) Soundness.**

- *The 24 families.* Each move leaves `Ilax` unchanged up to the evident wire bijection. The
  argument is that of `RStep.sound`, carried out on graphs rather than nets, and the
  extra constructor `W` is inert. Since `Ilax` is compositional, this survives proof
  contexts. Then `Hub(Ilax)` is unchanged too.
- *Garbage collection.* `CP(gc π) ≅ pad_Γ(I(ε(gc π)))` by Theorem A. We have `ε(gc π) = ε π`:
  - the final weakenings only add dead roots, which `ε` removes (case `W`);
  - `ε` is the identity on LK\* derivations. Without weakening nothing is ever forced dead:
    every axiom survives, and every `∧` keeps both conjuncts, by induction.

  So `CP(gc π) = CP(π)` at the top level, and Lemma G gives the same in every proof context.

**(⇒) Completeness.** Suppose `CP(π) ≅ CP(π′)`.

1. By Theorem A, `pad_Γ(I(ε π)) ≅ pad_Γ(I(ε π′))`.
2. An occurrence is strong iff the hub has a token over it. The isomorphism preserves leaves,
   so `Γ⁺ = Γ⁺′` and `Γ⁻ = Γ⁻′`. Removing the padding on `Γ⁻` gives `I(ε π) ≅ I(ε π′)`.
3. `ε π` and `ε π′` are LK\* derivations of `Γ⁺`. By completeness of the permutations (`cpIso_iff_permEq`), `ε π ≈ ε π′`
   under the 24 families.
4. The 24 families are generators of `≈ₑ`, which is closed under contexts, and in particular
   under the context `W_{Γ⁻}(·)`. So `gc π = W_{Γ⁻}(ε π) ≈ₑ W_{Γ⁻}(ε π′) = gc π′`.
5. Hence `π ≈ₑ gc π ≈ₑ gc π′ ≈ₑ π′`. ∎

So the substance is **Theorem A** together with the theorem for LK\*. Theorem B is then a short
corollary.

## 4. Lean

| Statement | Lean, in `PWS.LKStar.Weak` | Module |
|---|---|---|
| Derivations, `Ilax`, the hub | `WPT`, `WProves`, `lax`, `Ilax`, `Skew`, `Hub`, `hub_greatest` | `LKStarW`, `LKStarWHub` |
| Restriction lemma, case (i) of `∧` | `valid_and`, `PWS.LKStar.Graph.lifts_fork` | `LKStarWRestrict`, `LKStarWFusion` |
| `ε_S`, `gc` | `prune`, `excise`, `ε`, `core`, `gc` | `LKStarWExcise`, `LKStarWCollect` |
| Theorem A, Corollary A″ | `theoremA`, `corollaryA''` | `LKStarWPadding`, `LKStarWCollect` |
| Lemma G | `lemmaG` | `LKStarWCanon` |
| Theorem B | `theoremB`, `annalsIso_iff_excEq` | `LKStarWCanon`, `LKStarWAnnals` |

The readdressing in the case `C` of `ε_S` is no bijection of all addresses. Lean deletes a digit down to the largest depth that the surviving tree uses, which extends to a permutation that acts correctly on this tree.
