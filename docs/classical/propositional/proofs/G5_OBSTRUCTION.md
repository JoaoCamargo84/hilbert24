# No local garbage collection in full classical LK with Mix

Proof on paper. This document extends Theorem N of [G5_LOCAL.md](G5_LOCAL.md) to the full calculus LK\*W^DE of [G5_FULL.md](G5_FULL.md), which contains Acclavio–Straßburger's LK with Mix. It also proves that O1–O5 follow from garbage collection (§6), and it examines each clause of the definition of a local move (§8).

Definitions are those of [G5_PROOF.md](G5_PROOF.md) §1, `G5_LOCAL.md` §§1, 3, 5.1, and `G5_FULL.md` §§1–2. Comments in the Lean sources cite the sections of this document. For an overview of the results see [finite-families.md](../finite-families.md).

## 0. The statements and their Lean names

Names are relative to `PWS.LKStar.Weak.Full`, unless they start with `PWS`.

| Statement | Lean | Where |
|---|---|---|
| Lemma T (traces climb one level at a time) | `lemmaT`, with the creator at every strict prefix | §2 |
| Lemma Ed (edges come from the unique `∧` at the common ancestor) | `lemmaEd_ilax`, `linked_origin` | §2 |
| Lemma O (clique origin), which replaces (Φ5) | `lemmaO_ilax`, `lemmaO_subproof` | §2 |
| Lemma Λ (clique liveness), which replaces (Φ4) for cliques | `lemmaΛ_ilax` | §2 |
| Lemma N2 (the invariant `Clq` survives every step, forward or backward, of a sound ordinary scheme of size `≤ s`) | `lemmaN2`, `lemmaN2_iso` | §4 |
| **Theorem N_DE** (no finite local presentation for LK\*W^DE) | `theoremNDE`; `theoremNDE_finite` for finite families | §4 |
| B5 (compositionality) and B5′ (transport) | `ilax_plug`, `transport_ilax` | §9 |
| Proposition G_F (O1–O5 follow from global garbage collection) | `propositionG` | §6 |
| Theorem B_F | `theoremBF` | §6 |
| Lemma N2 and Theorem N_DE are false if holes may undergo raw address substitutions | `RawWidth.width_two`, `PWS.LKStar.Syn.theoremNDE_raw_false` | §11 |

## 1. Why the proof of Theorem N fails with contraction on disjunctions

Theorem N's invariant `Ψ_k` is the largest number of tokened leaves on *one* occurrence of
`Z_k`. Its proof needs the origin fact (Φ5): all tokens over the `Z_k`-part of a disjunction
come through a single occurrence of `Z_k`.

With contraction on disjunctions this fails. Two copies of `Z_j`, each carrying some of the
tokens, can be contracted, so the tokens of one occurrence come from several occurrences
higher up. Nothing in a set of tokens on a disjunction records where they came from.

**Edges do record it.** An edge is created only by an `∧` instance, between tokens on its two
conjuncts. Contraction and the `∨` rules never create edges. In particular they never join
tokens of two copies that were separate before the contraction.

Hence the idea:

- put a conjunction `Y` at the bottom of the tower;
- use as invariant a **clique** of tokens covering all leaves of `Y`.

Such a clique certifies a single origin (Lemma O) and is live away from the killing
conjunction (Lemma Λ).

## 2. Traces, edges and cliques

Let `τ` be a derivation of LK\*W^DE, possibly containing `∗`, all of whose axioms are atomic.
A compound axiom can be read as its η-expansion, which has the same `Ilax`. In §4 only
atomic axioms occur (Fact A).

**Positions.** Every occurrence of every sequent of `τ` traces down to a unique position of
the conclusion of `τ`, carrying the same formula, because no rule deletes an occurrence.
For a token `t`, its *trace* is the sequence of occurrences that contain it, from its axiom
to the conclusion. The *root position* of `t` at a step is the position to which the
occurrence containing `t` traces.

**Lemma T (one level at a time).** Along the trace of `t`, the root position:

- moves up exactly one level at each rule of `∨` type or `∧` that takes the occurrence of
  `t` as an input;
- is unchanged at every other rule, including contraction (both copies trace to the same
  position).

Hence, for every ancestor `Q` of the leaf of `t` up to its final root, exactly one rule
instance on the trace of `t` creates `Q`. Write it `inst_Q(t)`.

*Proof.* A rule of `∨` type or `∧` puts one new connective above its inputs. Contraction
merges two occurrences into one, at the same position. Other rules leave the occurrence as
it is. ∎

**Lemma Ed (where edges come from).** Let `t` and `t′` be joined by an edge in `Ilax τ`,
over leaves `λ ≠ λ′`, and let `Q` be the lowest common ancestor of `λ` and `λ′`. Then `Q` is a
conjunction, and `inst_Q(t) = inst_Q(t′)`.

In particular, two tokens over the same leaf are never joined. Tokens whose `Q`-creating
instances differ, for example tokens of two copies that a contraction later merges, are
never joined.

*Proof.* Edges are created only by `∧` instances, between tokens in the two conjunct
occurrences. The conclusion of that instance has a root position that is an ancestor of
both leaves, with `λ` and `λ′` under different children. So that position is `Q`, and the
instance creates `Q` on both traces. By Lemma T it is `inst_Q` of each. ∎

A **full clique** over a position `P` whose subformula `F` is a pure conjunction (at least
two leaves, all connectives `∧`) is a set `K` of tokens over the leaves of `F` such that:

- every leaf of `F` carries a token of `K`;
- any two tokens of `K` are joined.

By Lemma Ed, `K` has exactly one token per leaf.

**Lemma O (clique origin; replaces Φ5).** Let `K` be a full clique over a pure-conjunction
position `P` with subformula `F`. Then:

- some `∧` instance `I` of `τ` has a conclusion occurrence with formula `F`;
- that occurrence contains every token of `K`;
- every edge between tokens of `K` is already present in `Ilax` of the subderivation of `τ`
  ending at `I`.

*Proof.* Write `F = F₀ ∧ F₁`.

- **One instance for all of `K`.** For `t₀ ∈ K` over `F₀` and `t₁ ∈ K` over `F₁`, Lemma Ed
  gives `inst_P(t₀) = inst_P(t₁)`. The tokens over `F₀` and those over `F₁` are all joined
  to each other. So all of `K` shares one instance `I := inst_P`, an `∧` that creates `P`.
- **Its conclusion carries `K`.** The conclusion of `I` traces to `P`, so its formula is
  `F`, and it contains every token of `K`.
- **The edges are already there.** An edge between tokens of `K` is created at the instance
  that creates the lowest common ancestor of their leaves. By Lemma T, that instance lies at
  or above `I` on both traces.

Contraction and the `∨` rules play no role, because they create no edges. ∎

**Lemma Λ (clique liveness; replaces Φ4).** Let `ζ` be an occurrence of the conclusion of
`τ`, and `P` a pure-conjunction position in `ζ`. Suppose that:

- every proper ancestor of `P` within `ζ` is a disjunction;
- `K` is a full clique over `P`;
- the partner of every token of `K` lies over a literal occurrence of the conclusion of `τ`.

Then every wire of `K` belongs to `Hub(Ilax τ)`.

*Proof.* The wires of `K` form a closed sub-coupling.

- **Tokens of `K`.** Let `t ∈ K` lie over the leaf `λ`. The leaves adjacent to `λ` are
  exactly the other leaves of `F`. The lowest common ancestor of `λ` and any leaf of `ζ`
  outside `F` is a proper ancestor of `P`, hence a disjunction. Leaves of other roots are
  never adjacent. For each adjacent leaf `λ′`, the token of `K` over `λ′` is joined to `t`,
  and its leaf `λ′` is not adjacent to itself. So skew lifting holds at `t`.
- **Partner tokens.** They lie over literal occurrences, which have no adjacent leaves.

The hub is the largest closed sub-coupling, so it contains these wires. ∎

## 3. The family `π^Y_s`

Fix `s ≥ 2`, and take distinct atoms `d, e, c₁, …, c_s, y₁, …, y_s`. Define

```
Y_s := y_s,   Y_i := y_i ∧ Y_{i+1},   Y := Y₁                    (a pure conjunction of s atoms)
X_{s+1} := Y,  X_j := c_j ∨ X_{j+1},   B := X₁                   (s disjunctions above Y)
Σ^Y_s  :=  d@p,  d̄@p̄,  (e ∧ B)@y,  ȳ₁@q₁, …, ȳ_s@q_s.
```

Addresses:

- `X_j` is at `1^j::y`;
- `Y` is at `a₁ := 1^{s+1}::y`;
- `Y_i` is at `a_i := 1^{i−1}::a₁`;
- `y_i` is at `0::a_i` for `i < s`, and `y_s` is at `a_s`.

```
κ_s := ax(a_s, q_s)
κ_i := ∧_{a_i}( ax(0::a_i, q_i), κ_{i+1} )              (i < s)
ρ_{s+1} := κ₁
ρ_j := ∨₁[c_j]_{1^j::y}( ρ_{j+1} )                       (j = s, …, 1)
π^Y_s := ∧_y( W[e]_{0::y} ax(p, p̄),  ρ₁ )
```

- `κ₁` proves `Y, ȳ₁, …, ȳ_s`, and its tokens over `Y` form a full clique: each `∧`
  joins `y_i` to every token over `Y_{i+1}`.
- `e` is weakened, so `CP(π^Y_s)` is the single `d`-couple.
- `gc(π^Y_s) = W[e∧B]_y W[ȳ₁]_{q₁} ⋯ W[ȳ_s]_{q_s} ax(p, p̄)`, and the two are
  `≈ₑ`-equivalent.
- For Acclavio–Straßburger's rules, replace `∨₁[c_j]_z ρ` by `∨_z(W[c_j]_{0::z} ρ)` (O3).
  Nothing below changes.

**The invariant.**

```
Clq(σ)  :⟺  some sequent of σ has an occurrence of Y carrying a full clique
             (in Ilax of the subderivation proving that sequent).
```

`Clq(π^Y_s)` holds, witnessed by the conclusion of `κ₁`. `Clq(gc π^Y_s)` fails: a weakening
introduces `e∧B` whole, so no sequent of `gc(π^Y_s)` contains an occurrence of `Y`.

**Facts about every derivation `σ` of `Σ^Y_s` in LK\*W^DE**, with `∗` allowed:

- **(A) Only atomic axioms.** An axiom `ax_A` creates occurrences of `A` and `Ā`, which trace
  to positions of `Σ^Y_s` carrying them. The only complementary pairs among the subformulas
  of `Σ^Y_s` are `d, d̄` and `y_i, ȳ_i`. No `Ȳ_i` with `i < s`, `X̄_j`, `c̄_j` or `ē` occurs.
  (`Ȳ_s = ȳ_s` is a literal root, covered by the pair `y_s, ȳ_s`.)
- **(B) Partners are separate literals.** The partner of a token over a leaf `y_i` lies over
  `ȳ_i`. In every sequent on the partner's trace, that leaf belongs to an occurrence of the
  literal `ȳ_i`,
  since `ȳ_i` occurs in `Σ^Y_s` only as a root. The atoms are distinct, so the partners of
  the `s` tokens of a full clique on `Y` lie in `s` distinct occurrences.
- **(C) Far from the killing conjunction.** The only conjunctions above the position of `Y`
  in `Σ^Y_s` are `e∧B`. So, until it comes under `e∧B`, an occurrence containing the
  position of `Y` has formula `X_j` or `Y`, and every proper ancestor of `Y` in it is a
  disjunction. To come under `e∧B`, a token over `Y` passes through at least `s + 1` rule
  instances: by Lemma T, one rule of `∨` type creating each of `X_s, …, X₁`, and then the
  `∧`.

## 4. The invariant survives, and Theorem N_DE

Schemes, size and soundness are as in `G5_LOCAL.md` §5.1, read for LK\*W^DE:

- schemes may contain contraction on any formula, compound axioms and `∗`, but no marks;
- readdressing is transport;
- the trivial context is always an application;
- a chain uses steps in both directions, with properties (S1)–(S3);
- the 24 families, O1–O5, D and E all have size at most 4.

**Lemma N2.** Let `σ → σ′` be a step, forward or backward, of a sound ordinary scheme of
size at most `s`, between derivations of `Σ^Y_s`. If `Clq(σ)`, then `Clq(σ′)`.

*Proof.* Write `σ = C[l′(θ)]` and `σ′ = C[r′(θ)]` as in `G5_LOCAL.md` §5.1. The proof uses
only (S1)–(S3), so it treats both directions at once. Below, `l` and `r` stand for `l′` and
`r′`. Let `β` be an occurrence of `Y` in `σ` carrying a full clique `K`. The cases follow
the region of `σ` containing `β`. Each sequent node of `σ` is in exactly one region:

- **H:** the hole copies of `l(θ)`, including their conclusions;
- **R:** the other nodes of `l(θ)`;
- **C:** the nodes of the context.

**Case H: `β` is inside a copy of a hole `θ_j`, including its conclusion.**

- If `r(θ)` has a transported copy of it, then by B5′ (§9) that copy has an occurrence `β′`
  corresponding to `β`. `β′` carries the image of `K`, which is again a full clique,
  because transport renames positions and keeps formulas, tokens and edges. The copy is a
  subderivation of `σ′`.
- Otherwise, by (S2), `θ_j` has no context variable, so its conclusion
  has at most `s` occurrences. But it contains the descendant of `β`, together with the `s`
  distinct literal occurrences of the partners of `K`, by (B). That makes at least
  `s + 1 > s` occurrences, a contradiction.

**Case R: `β` is in a sequent of `l` other than a hole conclusion.**

- By (C), if `l` contained the `∧` that puts the descendant of `β` under `e∧B`, then `l`
  would contain at least `s + 1` rule instances, against (S1). So the descendant `ζ` of `β` in the
  conclusion of `l` has formula `X_j` or `Y`, with only disjunctions above the position of
  `Y`.
- `ζ` carries all of `K` with its edges. All of `K` lies in `β`, rules never split an
  occurrence, and edges persist. This holds even if `l` contracts the descendant of `β`
  with another copy: the merged occurrence carries `K` together with other tokens, which
  Lemma Λ ignores.
- By (B) and Lemma Λ, the wires of `K` belong to `Hub(Ilax l(θ))`.
- (S3) gives an isomorphism `CP(l(θ)) ≅ CP(r(θ))` that
  preserves the leaves of tokens and the edges. So `Hub(Ilax r(θ))` contains a full clique
  `K′` over the position of `Y` in `ζ`.
- By Lemma O, applied in `r(θ)` (whose axioms are atomic by (A)), some occurrence of `Y` in
  `r(θ)` carries `K′`. It lies in `σ′`.

**Case C: `β` is in a sequent of the context `C`.**

- *C1: the redex is not inside the subderivation proving that sequent.* That subderivation
  is unchanged.
- *C2: the redex is inside the subderivation `σ_v` proving that sequent*, where `v` is the
  node of the sequent of `β`. So the redex is a strict ancestor of `v` in proof order. Let
  `Ω` be the set of occurrences of the conclusion of `l` through which some token of `K`
  passes on its way to `v`. `Ω` may be empty; then `K = K_C` below, and Step 5 alone
  applies. For `ω ∈ Ω`:
  - `K_ω` is the set of tokens of `K` that pass through `ω`;
  - `K_C := K ∖ ⋃_ω K_ω` is the set of tokens whose traces avoid the redex. They lie
    entirely in `C`, including its other branches.

  *Step 1 (shape of `ω`).* Let `p_ω` be the position of `ω` at `v`. It lies inside the
  position of `β`: the tokens of `K_ω` end over leaves of `β`, positions only become
  sub-positions as one goes down, and `β` is a root occurrence at `v`. So the formula
  `F_ω` of `ω` is a subformula of `Y`, i.e. some `Y_i` or some atom `y_i`.

  *Step 2 (`K_ω` is a full clique over `ω`).* By Lemma Ed, `K` has exactly one token `t_λ`
  over each leaf `λ` of `β`. Fix a leaf `λ` under `p_ω`; we show `t_λ ∈ K_ω`.
  - If `F_ω` is an atom, `λ` is its only leaf, and the token of the non-empty set `K_ω` is
    `t_λ`.
  - Otherwise, the tokens of `K` over the leaves under `p_ω` form a full clique over `p_ω`.
    As in the proof of Lemma O, they all share one instance `J` creating `p_ω`.
  - Take `u ∈ K_ω`. At the conclusion of `l`, `u` already lies in `ω`, whose root position
    is `p_ω`. So `J` lies on the trace of `u` at or above that conclusion: `J` is a rule of
    `l(θ)`, possibly its last rule.
  - `J` is shared, so after `J` the tokens `t_λ` and `u` are in one occurrence. No rule
    separates tokens of one occurrence, so `t_λ` is in `ω` at the conclusion of `l`, i.e.
    `t_λ ∈ K_ω`.
  - The edges among `K_ω` are created at instances that create positions *at or inside*
    `p_ω`. The edges between tokens over the two children of `p_ω` are created at `J`
    itself; for two leaves that is the only edge. By Lemma T all these instances lie at or
    above `J`, so the edges are present in `Ilax(l(θ))`.

  *Step 3 (liveness).* If `F_ω` has at least two leaves, (B) and Lemma Λ, applied with
  `P` the root of `ω` (which has no proper ancestors), put the wires of `K_ω` in
  `Hub(Ilax l(θ))`. If `F_ω` is an atom, `K_ω` is a single token over a literal root
  occurrence, and by (B) its partner lies over another literal occurrence. Neither leaf
  has an adjacent leaf, so skew lifting holds vacuously and the wire is in the hub by
  maximality (as in (Φ4) of `G5_LOCAL.md`).

  *Step 4 (transfer).* (S3) gives one isomorphism `φ : CP(l(θ)) ≅ CP(r(θ))`, preserving
  token leaves and edges. It is used for all `ω ∈ Ω` at once. `φ` is a bijection of hub
  wires. It acts on tokens, the signed ends of wires, by keeping the side.
  - Let `K′_ω` be the image of `K_ω`.
  - It is a full clique over the same occurrence `ω` of the shared conclusion.
  - Its wires are wires of `r(θ)`, disjoint from those of `C`.

  *Step 5 (reassembly in `σ′_v`), by compositionality (fact B5 of §9).* `Clq` concerns
  `Ilax(σ_v)`. Let `C_v` be the context `C` truncated at `v`: the derivation `σ_v` with the
  redex as its hole. Then `Ilax(σ_v) = C̃_v(Ilax l(θ))` and `Ilax(σ′_v) = C̃_v(Ilax r(θ))`,
  where `C̃_v` depends only on `C_v` and the shared conclusion of `l` and `r`.
  - **What `C̃_v` does.** Given a coupling over the conclusion of `l`, `C̃_v` moves each of
    its tokens to a position determined only by the token's position in that conclusion.
    It adds the wires of `C_v`. It adds edges according to the positions of the tokens
    involved and nothing else: whether an edge is added between a token at position `π` of
    the conclusion of `l` and another token depends only on `π` and the other token.
  - **The new set.** Let `K_l := ⋃_ω K_ω`, a set of tokens; their wires are exactly the
    wires of `K` coming from `l(θ)`. Let `K″ := K_C ∪ φ(K_l)`.
  - **Leaves.** Each `φ(t)` lies at the same position of the conclusion of `l` as `t`. So
    `C̃_v` moves it to the same leaf of `β` as `t`, and `K″` covers every leaf of `β`.
  - **Edges.** Let `a, b ∈ K″`, with `a*`, `b*` the tokens of `K` they replace. In `σ_v`,
    `a*` and `b*` are joined.
    - If both lie in `K_l` and the edge is already present in `Ilax(l(θ))`: both wires are
      hub wires (Step 3), and `φ` preserves the edges among hub tokens. So `a` and `b` are
      joined in `Ilax(r(θ))`.
    - Otherwise the edge was added by `C̃_v`: always if one of them is in `K_C`, whose
      wires are wires of `C_v`. By the property above, `C̃_v` adds the same edge between
      `a` and `b`, since they sit at the same positions as `a*` and `b*`.
  - So `K″` is a full clique on `β` in `σ′_v`, the subderivation of `σ′` at `v`. ∎

**Remark (the strong form actually proved).** The proof of Lemma N2 uses soundness only for
the bare redex, in the trivial context (S3). Otherwise it uses only the shape of the step:

- at most `s` rules in the source side (S1);
- each hole copy of the source side either reappears as a transported copy in the target
  side, or has at most `s` conclusion occurrences (S2).

So `Clq` is preserved by **every concrete local replacement** `l(θ) ↦ r(θ)` of that shape
with `CP(l(θ)) ≅ CP(r(θ))`, whether or not it comes from a sound scheme. For
`s = 2` and `s = 3` this form was also checked by an exhaustive search on small proofs, see [experiments.md](../experiments.md#marked-moves-and-garbage-collection).

**Direction of the bound.** The remark is a directed implication. For a
scheme, §5.1 supplies the hypotheses again when the application is read
backwards. Taking the symmetric closure of *arbitrary* source-bounded
replacements would lose this property. At size four, put the `d` axiom
and the first restored weakening of `gc(π^Y_4)` in a hole of width three.
The four outer weakenings are the entire source frame. Drop the hole and
take `π^Y_4` as a closed target. This satisfies (S1)–(S3) in the direction
from the collected proof to the original. Reading that edge backwards
loses `Clq`. Lean checks the endpoints, the step and the invariant in
[`TowerFour.counterexample`](../../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarNFour.lean).
This particular closed target exceeds the scheme bound.

**Theorem N_DE.** Let `𝓜` be any finite set of sound ordinary move schemes on LK\*W^DE.
Let `s ≥ 4` bound the sizes of the schemes in `𝓜`, the 24 families, D and E. Then
`π^Y_s` and `gc(π^Y_s)` are `≈ₑ`-equivalent, but no chain of moves from `𝓜`, the 24
families, D and E connects them, in either direction and in any context.

*Proof.* Every step of such a chain is a forward or backward step of a sound scheme of size
at most `s`. Every intermediate derivation proves `Σ^Y_s`. By Lemma N2, which covers both
directions, every derivation in a chain from `π^Y_s` satisfies `Clq`. But `gc(π^Y_s)` does
not. ∎

**What the proof covers.**

| Feature | Where it is handled |
|---|---|
| Arbitrary contexts | Case C |
| Reverse moves | Lemma N2 is stated for backward steps too, through (S1)–(S3). The reverse of a scheme need not be a scheme. |
| Deleting or duplicating holes | Case H |
| Readdressing by transport | Case H with B5′; Lemma O is address-free. Raw address substitutions are not covered (§11). |
| `∗` | It contributes no tokens and no edges |
| Contraction on any formula | Lemmas T, Ed and O |
| Compound axioms | Fact (A) |
| D and E | They are sound schemes of size `≤ 4` |

**Corollaries.**

1. **Acclavio–Straßburger's LK with Mix.** With `∨` over weakened `c_j` in place of `∨₁`,
   `π^Y_s` is one of their derivations. No finite set of sound local moves, even moves
   allowed to leave their rule set, connects it to its garbage-collected form.
2. **A second witness for ordinary LK\*W.** Run the same argument with schemes sound on
   LK\*W, which need not be sound on all of LK\*W^DE.
   - It goes through: every derivation in the chain stays in LK\*W, and the proof uses
     soundness only on applications that occur in the chain.
   - So `π^Y_s` is a second witness that LK\*W has no finite ordinary local presentation.
   - This proves the conclusion of Theorem N, not its exact statement. That statement names
     `π_{2s}`, whose sequent differs from `Σ^Y_s`, and Lemma N1 remains its proof.

**Remark (the tower is necessary).** With no disjunctions above `Y` (`B := Y`), the
following ordinary scheme of size 5 is sound, by Lemma K and Lemma G‡:

```
∧_x( W[A]_{0::x} ρ, ∧_{1::x}( ax(0::1::x, q), h ) )
   ⇌  W[ℓ̄]_q ∧_x( W[A]_{0::x} ρ, ∧_{1::x}( W[ℓ]_{0::1::x} ∗, h ) )
```

It deletes the axiom on `y₁` and so destroys `Clq`. Two parameters are therefore essential:

- **Depth** (`s` disjunctions above `Y`), which defeats Case R;
- **Width** (`s` atoms in `Y`), which defeats Case H.

The scheme also shows that `∗` in ordinary moves allows some axiom deletion next to the
killing conjunction, and no more.

## 5. What the obstruction is

**A sound local move cannot destroy a full clique on a conjunction while the conjunction that
kills it is outside the redex** (Lemma Λ with soundness in the trivial context). Copies cannot
fake a clique (Lemma O).

When the killing conjunction is `s + 1` rules away, and the clique is too wide to sit in a
deletable hole, the clique can never be removed. This is a refinement of `G5_LOCAL.md` §5.4,
and it no longer depends on contraction being restricted.

## 6. The generators of Theorem B_F

The generators in Theorem B_F are the 24 families, D, E and garbage collection. Its proof goes through Lemma Nm, which also uses O1 and O2, the latter for disjunctions as well. So one has to show that these moves follow from the generators.

**Proposition G_F.** For every instance `l ⇌ r` of O1, O2 (on any formula), O3, O4 or O5,
`gc(l) = gc(r)`. Hence each of these moves lies in the equivalence generated by garbage
collection in all contexts: `C[l] ≈ C[gc l] = C[gc r] ≈ C[r]`.

*Proof.* Both sides have the same conclusion. Since `gc = W_{Γ⁻}(ε ·)`, with the weakenings
in a fixed order and `Γ⁻` determined by `ε`, it suffices to show `ε(l) = ε(r)`, with
`S = ∅`. We use the recursion of `G5_PROOF.md` §1.4, read for LK\*W^DE as in Theorem A_F.

- **O1.**
  - For a unary `R` at `y` with `x` not an input of `R`: the premise of `R` is `W[A]_x ρ`,
    and `ε_{S′}(W[A]_x ρ) = ε_{S′∖{x}}(ρ) = ε_{S′}(ρ)`, since `x` is not a conclusion
    address of `ρ`. The case of `R` then makes the same choices as for `ε(W[A]_x(R ρ))
    = ε(R ρ)`.
  - For `∧` and `Mix` the same equality holds for each premise. Here the side condition
    `x ≠ 0::y` is what keeps the forced set `S₁ ∪ {0::y}` from meeting `x`.
- **O2.** `ε(C_x(W[A]_{2::x} ρ))`:
  - copy `2::x` does not survive;
  - if `3::x` survives in `ε(ρ)`, the result is `ε(ρ)⟨3::x ↦ x⟩`, and otherwise `ε(ρ)`.
  - `ε` commutes with injective readdressing (induction on the recursion, which is uniform
    in addresses), so this equals `ε(ρ⟨3::x ↦ x⟩)`.
- **O3.**
  - (a): the input `0::x` is absent from `ε(ρ)`, so `ε(∨_x(W ρ))` makes the same choice as
    `ε(∨₁[A]_x ρ)`.
  - (b) is symmetric.
  - (c) and (d): both sides give `ε(ρ)`, and `x` is dead on both sides.
- **O4.** On the left, `A` is dead, so case (ii) of the `∧` gives
  `Mix?(ε ρ₁, ε_{1::x}(W[B]_{1::x} ρ₂)) = Mix?(ε ρ₁, ε ρ₂)`. This is `ε(W_x Mix(ρ₁, ρ₂))`.
- **O5.** The left side gives `Mix?(ε ρ, ε_{1::x}(ax)) = ε ρ`, which is `ε(W_x W_q ρ)`. ∎

D and E are *not* derivable in this way. Their two sides are different derivations even when
nothing is garbage, so they must remain generators.

**Theorem B_F.** For LK\*W^DE derivations `π` and `π′` of the same sequent,
`CP(π) ≅ CP(π′)` iff `π ≈_F π′`. Here `≈_F` is generated, in all contexts of LK\*W^DE, by:

1. the 24 families, as schemes. Their redexes never need contraction on a disjunction, but
   their contexts may contain one;
2. D;
3. E;
4. `π ≈ gc(π)` for LK\*W^DE derivations, with `ε` as in Theorem A_F.

*Proof.*

- **(⇐)** The families, D and E leave `Ilax` unchanged (`G5_PROOF.md` §3 and Proposition
  S_F). Garbage collection is sound by Theorem A_F and Lemma G.
- **(⇒)** Lemma Nm takes `π` to an LK\*W derivation `π̂` using E, D, O1, O2 and the
  families. By Proposition G_F, O1 and O2 lie in `≈_F`.
  - In the families step of Lemma Nm, the redex is a rule of `∨` type commuting with a rule
    that does not act on its address. No contraction on a disjunction lies between them,
    because the chosen contraction is topmost. So these are ordinary family instances.
  - Likewise `π′ ≈_F π̂′`, and Theorem B of `G5_PROOF.md` gives `π̂ ≈ₑ π̂′`. Its generators
    are the families and garbage collection on LK\*W derivations, which are instances of 1
    and 4. ∎

**Theorem C‡_F.** The generators are:

- the 24 families;
- D and E;
- O1–O4, with O2 on any formula;
- M1–M5, with M2(b) for contraction on any formula and M4 for compound axioms.

These are exactly the moves used in the proof in `G5_FULL.md` §5. Soundness of the extended O2,
M2(b) and M4 is Proposition S of `G5_LOCAL.md`, whose proof never used the shape of the
contracted formula. For M4 on `ax_A`, every couple has one token over `p` and one over `q`.

## 7. Are marks and `∗` necessary?

1. **Marks are necessary** for schemes that transport their holes. Theorems N and N_DE allow `∗` in
   ordinary schemes and still exclude every finite local presentation. So `∗` without marks does not suffice there. With raw substitutions of stored addresses it does (§11).
2. **`∗` is not necessary once marks are allowed.** The construction of `G5_LOCAL.md` uses `∗` in exactly two moves: M4 replaces a marked axiom by two weakenings over `∗`, and M5 removes `∗` beside a Mix. A finite family of linear schemes without `∗` is also complete (`PWS.LKStar.Syn.linear_presents`), see
   [finite-families.md](../finite-families.md#4-with-marks-and-without-the-empty-proof).

At first sight the second point is surprising. Consider `∧_x(W[e]_{0::x} ax(d, d̄), τ)`, where `τ` proves the single formula `B@1::x`. Without `∗`, the right premise must stay a derivation of a non-empty sequent. While `d, d̄` stay in the left premise, that sequent is the dead conjunct alone, and the smallest proof
of `⊢ B` without `∗` can be arbitrarily large. The way out is to move *weakened* copies of `d` and `d̄` to the dead premise, which does not change `CP` (`PWS.LKStar.Syn.killing_path`).

## 8. The clauses of the definition of locality

The table checks each clause of the definition (`G5_LOCAL.md` §5.1, read for LK\*W^DE)
against the proofs of Theorems N and N_DE.

| # | Clause | Used where | Sharp? |
|---|---|---|---|
| 1 | Finitely many schemes, each a finite open derivation | Gives the bound `s` | Yes: infinitely many schemes could contain each tower whole. |
| 2 | Each rule instance is a single rule. No schematic multi-rules: no "weaken a whole context", no tower of variable height | Size counts (Cases R and H) | **Yes, see (a) below.** |
| 3 | Linearity: each context variable occurs once in the conclusion, so a hole with a context variable is used exactly once | Case H: only holes with a bounded sequent can be dropped | **Yes, see (a) below.** |
| 4 | At most `s` explicit occurrences per hole | Case H | Yes: an unbounded literal list is clause (a). |
| 5 | At most `s` rule instances in `l` | Case R | Yes, together with clause 1: a redex that contains the whole tower and the killing `∧` can delete the clique. When the tower is short, the Remark in §4 does this at size 5. |
| 6 | Side conditions refer only to the instantiation of variables, never to hole contents or the surrounding derivation | Makes the trivial context an application | **Yes, see (b) below.** |
| 7 | Side conditions are decidable | Not used | No (it can be dropped). |
| 8 | Holes may be readdressed only by transport along a fixed, injective schematic map of their root addresses (`G5_LOCAL.md` §5.1) | Case H, through B5′ | **Yes.** A raw substitution of stored addresses gives a sound scheme of size 1 that breaks `Clq` (§11). With raw substitutions Theorem N_DE is false (`PWS.LKStar.Syn.theoremNDE_raw_false`). |
| 9 | `∗` allowed | Harmless: no tokens, no edges | — |
| 10 | Soundness for every application, including the trivial context | Cases R and C2 apply soundness to the bare redex `l(θ)` | **Yes.** If soundness were required only inside derivations of a fixed end sequent, a scheme could be correct only because of the surrounding derivation. That is another disguised global rule, and Cases R and C2 would fail. |
| 11 | Ordinary: no marks | Lemma Λ fails for forced tokens | **Yes:** with marks, Theorem C‡ gives a finite local presentation. |

**(a) A multi-weakening rule breaks Theorem N.** Allow one rule `W_L` that weakens a whole
list `L` of literals, and allow a hole carrying `L` to be dropped. Then

```
∧_x(W[A]_{0::x} ρ, h:[B@1::x, L]) ⇌ W[A∧B]_x W_L ρ
```

with side condition "no two literals of `L` are complementary" is sound. Every couple of `h`
has a token over the dead `B`. This single scheme takes `π_n` and `π^Y_s` to `gc` in one
step. Clauses 2 and 3 are exactly what exclude it.

**(b) A side condition on the surroundings makes garbage collection itself a rule.** A side
condition such as "the occurrence `x` carries no hub token in the surrounding derivation"
makes `π ≈ gc(π)` itself a one-step "local" rule. Clause 6 is exactly the exclusion of
"global garbage collection as a disguised local rule".

**Sizes of the named move sets** (rule instances per side / explicit occurrences per hole):

| Moves | Rules per side | Explicit occurrences per hole |
|---|---|---|
| 24 families | ≤ 3 | ≤ 4 |
| O1–O5 | ≤ 3 | ≤ 2 |
| D | ≤ 3 | ≤ 4 |
| E | 1 on the left, 4 on the right | 0 |

So `s = 4` covers them all. The size of the Remark's scheme is 5.

## 9. The basic facts, from the definitions

The proofs of §§2–4 use the following basic facts. Each one is proved here directly from the
definition of `Ilax` (`G5_PROOF.md` §1.2) and of the rules.

**B1 (no deletion).** Every rule sends each premise occurrence to exactly one position of its
conclusion, with the same formula.

- `∨`, `∨₀`, `∨₁`, `∧` send their inputs to children of the new root;
- `C` sends both copies to the merged root;
- every other occurrence is passed unchanged;
- `W` and `Mix` pass everything;
- axioms and `∗` have no premise.

*Consequence.* Every occurrence traces to a unique position of the final conclusion (used in
§2, and in Facts A and B).

**B2 (no splitting).** If two tokens are in the same occurrence at some node, they are in the
same occurrence at every node below. This follows from B1, since an occurrence is mapped as
a whole. (Used in Lemma O, and in Steps 2 and 5 of Case C2.)

**B3 (roots are not re-created).** The root position of a token moves up by exactly one
level at a rule of `∨` type or `∧` taking its occurrence as input, and stays put at every
other rule.

- This is Lemma T, by inspection of B1.
- A position that has been a proper sub-position of an occurrence's root never becomes a
  root again lower down.

(Used in Lemmas T, Ed, O, in Fact C, and in Step 1 of Case C2.)

**B4 (edges).** In `Ilax`, edges are created only by `∧` instances, between every token over
the left conjunct occurrence and every token over the right one. Every other rule, and `∗`,
creates no edge. Edges are never removed going down.

This is the definition of the token-tracing graph: `∧` adds the cross edges, and the other
cases add nothing (`direct` in `LKStarPerm.lean`, extended by `W` and `∗`). (Used in Lemmas
Ed and O, and in Case C2.)

*Scope.* B4 holds for atomic axioms. A compound axiom `ax_{a∧b}` has edges in its
translation, through its η-expansion, without a displayed `∧` rule. §2 reads compound axioms
as their η-expansions, and in §4 Fact A excludes them.

**B5 (compositionality).** For a context `C` and a derivation `τ` plugged into it,
`Ilax(C[τ]) = C̃(Ilax τ)`. The map `C̃` does three things:

1. moves each token of `τ` according to its position in the conclusion of `τ` only;
2. adds the wires of `C`;
3. adds edges at the `∧` instances of `C`, between tokens over their two conjunct
   occurrences.

Whether a token is over a given conjunct occurrence depends only on its position. So `C̃` is
determined by `C` and the conclusion of `τ`, and commutes with any bijection of wires that
preserves positions.

*Proof.* Induction on `C`, using the case definition of `Ilax` (the same argument as
`G5_PROOF.md` §2.5). (Used in Steps 4–5 of Case C2, and in Case C1.)

**B5′ (transport).** Let `θ′` be the transport of `θ` along a map `f` of its root addresses
(`G5_LOCAL.md` §5.1), with induced map `f̂(w ++ z) := w ++ f(z)`. Then:

- `θ′` has the same tree of rules as `θ`, with every address `x` renamed `f̂(x)`;
- `Ilax(θ′)` is `Ilax(θ)` with every position renamed by `f̂`. The wires, the leaves of
  tokens within their formulas, and the edges are the same.

*Proof.* Induction on `θ`. A rule at `x` with inputs `d::x` becomes a rule at `f̂(x)` with
inputs `f̂(d::x) = d::f̂(x)`. So it consumes the images of the same occurrences, and each case
of the definition of `Ilax` (`G5_PROOF.md` §1.2) commutes with the renaming.

An arbitrary injective substitution `g` of the stored addresses can fail
`g(d::x) = d::g(x)`. A rule then consumes a different occurrence, and `Ilax` changes (§11).
(Used in Case H.)

**B6 (`CP` isomorphism).** An isomorphism `CP(τ) ≅ CP(τ′)` is a bijection between hub wires
that preserves the leaf of each token and preserves edges (`G5_PROOF.md` §1.3). (Used in
Case R and Step 4.)

**B7 (closedness is local).** Whether a sub-coupling is closed depends only on its own tokens,
the edges among them, and the conclusion's formulas. The hub is the largest closed
sub-coupling, and unions of closed sub-couplings are closed (`G5_PROOF.md` §1.3). (Used in
Lemma Λ.)

**B8 (linearity).** A hole that `r` does not use has no context variable (`G5_LOCAL.md`
§5.1). So in every instance its conclusion has exactly its explicit occurrences, at most
`s` of them. (Used in Case H.)

**Dependency table for Lemma N2.**

| Case | Steps | Facts used |
|---|---|---|
| H, hole kept | the hole copy reappears in `σ′` as a transported copy | (S2); B5′ (transport keeps `Ilax` up to renaming positions) |
| H, hole dropped | the dropped hole's conclusion has at least `s + 1` occurrences | (S2); B1, B2, Fact B, B8 |
| R | the killing `∧` is outside `l`; `K` is live; transfer; origin in `r(θ)` | (S1), (S3); Fact C (B3); Lemma Λ (B7, Fact B); B6; Lemma O (B2, B3, B4), Fact A |
| C1 | the subderivation is unchanged | — |
| C2 | Steps 1–5 | (S3); B3; Lemma Ed and Lemma O's argument (B2, B4); Lemma Λ; B6; B5 for the truncated context `C_v` |
| Theorem N_DE | induction along the chain | Lemma N2 for forward and backward steps |

## 10. Where the questions of this document are answered

| Question | Answer |
|---|---|
| Is `∗` necessary with marks? | No, for linear schemes and with bounded excising: [finite-families.md](../finite-families.md#4-with-marks-and-without-the-empty-proof) |
| Does Theorem N_DE hold for raw address substitutions? | No, a finite raw family is complete: [finite-families.md](../finite-families.md#5-exchange-of-stored-addresses) |
| Which marked moves are needed? | M3 is redundant, each of the other eight is needed: [local-moves.md](../local-moves.md#6-the-moves-as-directed-rules) |
| Does the obstruction hold without Mix? | Yes: [finite-families.md](../finite-families.md#3-no-finite-family-without-marks) |

## 11. Raw substitution of stored addresses

A scheme may readdress a hole only by transport (`G5_LOCAL.md` §5.1). Without this clause Lemma N2 is false.

**The example.** Take `s = 2`, so `Y = y₁ ∧ y₂` and `B = c₁ ∨ (c₂ ∨ Y)`. Let
`a = 1::1::1::y`, `u = 2::a`, `v = 3::a`, `i = 0::u` and `j = 0::v`.

```
L  = W[y₁]_j ax_{y₁}(i, q₁)          L′ = W[y₁]_i ax_{y₁}(j, q₁)
U  = ∧_u(L, ax_{y₂}(1::u, q₂))
V  = ∧_v(U, W[y₂]_{1::v} ∗)
H  = ∨₁[c₁]_{1::y} ∨₁[c₂]_{1::1::y} C_a V
σ  = ∧_y(W[e]_{0::y} ax_d(p, p̄), H)     σ′ = the same with L′ for L
```

- **The two derivations.** Both are good and prove `Σ^Y_2`, and `CP(σ) ≅ CP(σ′)` is the
  `d`-couple.
- **In `σ`.** `U` joins the axiom's `y₁` token to the `y₂` token, so `Clq(σ)` holds.
- **In `σ′`.** The address convention makes `U` consume the weakening at `i` and `V` consume
  the axiom at `j`. The contraction then puts the two tokens over `Y` with no edge between
  them, so `Clq(σ′)` fails.
- **The scheme.** `∧_y(k, h) ⇌ ∧_y(k, h⟨τ⟩)`, where `τ` transposes `i` and `j`, with holes
  `k : Γ, e` and `h : Δ, B` and the side condition that no leaf of `Γ` is `ē`. It is
  sound, and it has size 1.
- **Why this is not a transport.** `τ(0::u) = j ≠ i = 0::τ(u)`, so `τ` does not commute
  with taking children.
- **Larger widths.** The construction extends to width `m` with tower height `m`.
- **In Lean** the two derivations are `RawWidth.width_two` for `s = 2` and `RawWidths.width` for
  every `s ≥ 2`. The transport of the same transposition keeps the clique.

**Why transport is the natural reading.**

- **The proofs use it.** Case H of Lemmas N1 and N2, and B5, used "a readdressed hole
  has the same `Ilax` up to renaming". That holds exactly for transport (B5′).
- **Raw substitutions would test the hole.** Under a raw substitution, whether the two sides
  are good depends on the hole's contents. For example, if the hole has a `∨` rule at `i`,
  its substituted copy is not good. Clause 6 forbids this kind of dependence for side
  conditions. Under transport, goodness of the copy follows from goodness of the hole.
- **The positive results are unaffected.** Every named move readdresses by transport: the
  24 families, O1–O5, D (whose `κ` maps the cone of `d::c::x`, `G5_FULL.md` §2) and E.
  The same holds for the Lean constructors of Theorem C‡.
- **What the theorems say.** Theorems N and N_DE quantify over schemes whose
  readdressing is transport. With raw substitutions, Lemma N2 and Theorem N_DE are
  false.
