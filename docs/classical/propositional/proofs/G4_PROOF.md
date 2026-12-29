# Permutations generate exactly the expansion nets

Proof on paper for LK\* without ⊤ and ⊥: two derivations of a sequent have isomorphic expansion nets iff the 24 permutation families connect them. The Lean proof follows it: [LKStarPerm.lean](../../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarPerm.lean) contains soundness and
[LKStarCanon.lean](../../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarCanon.lean) completeness. Comments in the Lean sources cite the facts (A)–(F) below. For the statements in Lean see [local-moves.md](../local-moves.md#2-permutations).

## Setting

**Addresses.** An occurrence is a pair `(x, A)` of an address and a formula, as in
[lkstar.py](../../../../scripts/classical_propositional/lkstar.py). An address is a root index followed by digits: `0`/`1`
for the children of a connective, `2`/`3` for the two inputs of a contraction. A sequent
is a finite set of occurrences whose addresses are pairwise prefix-incomparable.

**Derivations.** Derivations are trees with the rules `ax`, `∨₀`, `∨₁`, `∨`, `∧`, `Mix`
and `C`, each tagged with its principal address. There are no exchange steps. `π ≈ π′` is
the equivalence closure, in all proof contexts, of the 24 move families of
[local-moves.md](../local-moves.md#the-24-families). Write `∧ₒ(π₁, π₂)` for an `∧` at `o` with
ordered premises, and `M(…)` for any Mix tree over the listed factors.

**Nets.** `EN π` gives each conclusion occurrence a typed tree, and `≅` is isomorphism by
one wire bijection. The **wires** of `π` are its axioms. Each wire has two ends, one in
the tree of some conclusion occurrence and one in another.

### Basic facts

- **(A) Roots.** Every occurrence of every sequent inside `π` has exactly one conclusion
  occurrence whose address is a prefix of its own. Call it its root. Hence a colouring
  `κ` of the conclusion occurrences extends to all addresses in `π` by `κ(root)`.
- **(B) Binary rules.** The two premises of an `∧` or a Mix have disjoint wires, and both
  ends of each wire lie in the same premise.
- **(C) Premise nets.** The last rule and `EN π` determine the premise nets:
  - after `∨`, the children of the disjunction;
  - after `C`, the two summands;
  - after Mix, the restrictions to the two parts;
  - after `∧ₒ`, the restrictions, with the two children of the single witness at `o`.

  A wire bijection witnessing `EN π ≅ EN π′` restricts to the premises.
- **(D) Soundness.** Every move preserves `EN` up to `≅`.
- **(E) Mix is associative and commutative.** Mix assoc and Mix comm connect all
  bracketings and orders of a Mix of `n` factors.
- **(F) Moving a factor across `∧ₒ`.** If `X` proves the left conjunct `o0`, then
  `∧ₒ(M(X, Y), Z) ≈ M(∧ₒ(X, Z), Y)` by one `∧/Mix` rotation, and symmetrically on the
  right. So a Mix factor next to `∧ₒ` that contains neither `o0` nor `o1` can be moved
  into either premise, or out of it. *(Families: ∧/Mix, with (E).)*

A colouring `κ` of the conclusion is **wire-respecting** if both ends of every wire have
the same colour.

## Lemma MIX (separation; `separateMix`)

> Let `π ⊢ Γ`, and let `κ : Γ → {L, R}` be a wire-respecting colouring that uses both
> colours. Then `π ≈ Mix(π_L, π_R)` with `π_L ⊢ Γ_L` and `π_R ⊢ Γ_R`.

*Proof.* By induction on `π`. In the induction hypothesis allow one colour, in which case
nothing changes. Consider the last rule.

- **`ax`.** It has one wire, so it is monochrome.
- **Unary rule at `a`.** Its inputs get colour `κ(a)` by (A), and the colouring stays
  wire-respecting. The premise is `M(ρ_L, ρ_R)` with the inputs in `ρ_{κ(a)}`. Commute the
  rule up into that factor. *(Families: C/Mix, Mix/V, Mix/V0, Mix/V1.)*
- **Mix.** Separate each premise, then regroup the up to four monochrome factors by (E).
- **`∧ₐ`.** Both conjuncts `a0` and `a1` have colour `κ(a)`. Separate each premise.
  Move every factor of the other colour out of the `∧` by (F), then regroup by (E). ∎

No `∧/∧` rotation is used.

## Lemma F∨ (expose a disjunction)

> If `(o, A ∨ B) ∈ Γ`, then `π ≈ r(π₀)`, where `r` is the ∨-rule at `o` of the kind shown
> by `EN π`.

*Proof.* Exactly one rule of `π` has principal address `o`. By induction on `π`: if the
last rule `t` is not it, then `t` acts on an occurrence incomparable with `o`. Expose `r`
in the premise containing `o`, then commute `r` down past `t`. *(Families: V\*/unary,
∧/V\*, Mix/V\*.)* ∎

## Lemma FC (expose a contraction with a prescribed split)

> Let `o ∈ Γ` be contractible with witnesses `W`, where `|W| ≥ 2`. For every ordered split
> `W = S₁ + S₂` into nonempty parts, `π ≈ C_o(π₀)` with `S₁` at `o2` and `S₂` at `o3` in
> `EN π₀`.

*Proof.*

1. **Gather.** Generalize to a set `O` of marked conclusion occurrences. Claim: all
   contractions of `π` at addresses in `O·{2,3}*` can be moved to a block at the bottom.
   Induct on `π`.
   - If the last rule is `C_o` with `o ∈ O`, recurse into its premise with
     `O ∖ {o} ∪ {o2, o3}`.
   - Otherwise the last rule `t` acts on an unmarked occurrence, which is incomparable
     with every marked address. Gather in each premise, then move the gathered
     contractions down past `t` one at a time. *(Families: C/C, C/V\*, ∧/C, C/Mix.)*
2. **The block is a tree.** An occurrence `o·v` with `v ∈ {2,3}*` that no contraction of
   the block consumes is produced by an `∧` or an axiom. So it carries exactly one
   witness. The block is therefore a binary tree whose leaves are exactly the witnesses
   `W`, and all distinct because wires are distinct.
3. **Regroup.** C comm swaps two children, with readdressing. C assoc rotates
   `((x,y),z) → (x,(y,z))`, after C/C commutations make parent and child adjacent. These
   connect all binary trees with leaf set `W`: rotations reach a right comb, and
   `(a,(b,R)) → ((a,b),R) → ((b,a),R) → (b,(a,R))` swaps adjacent leaves. So any root
   split `(S₁, S₂)` is reachable. *(Families: C comm, C assoc, C/C.)* ∎

## Lemma AND (expose a conjunction with a prescribed split)

> Let `(o, A∧B) ∈ Γ` have a single witness `t ∧ s` in `EN π`. Colour the other
> occurrences `L`/`R`, the ends in `t` `L` and the ends in `s` `R`, and assume every wire
> is monochrome. Then `π ≈ ∧ₒ(π_L, π_R)` with `π_L ⊢ Γ_L, (o0, A)` and
> `π_R ⊢ Γ_R, (o1, B)`.

Addresses below `o0` are coloured `L` and those below `o1` are coloured `R`. Other
addresses inherit the colour of their root.

*Proof.* By induction on `π`. Consider the last rule.

- **`∧ₒ` itself, with another split.** Say `π = ∧ₒ(π₁, π₂)`.
  - Apply MIX to `π₁`, colouring `o0` `L`. It is wire-respecting by hypothesis. This
    gives `π₁ ≈ M(π₁ᴸ, π₁ᴿ)` with `o0` in `π₁ᴸ`. Likewise `π₂ ≈ M(π₂ᴸ, π₂ᴿ)` with `o1` in
    `π₂ᴿ`.
  - By (F), move `π₁ᴿ` out of the left premise and `π₂ᴸ` out of the right premise.
    Then move `π₂ᴸ` into the left premise and `π₁ᴿ` into the right premise.
  - *(Families: ∧/Mix, Mix assoc/comm.)*
- **Unary rule at `a ≠ o`.** Its inputs have colour `κ(a)`. Apply the induction
  hypothesis to the premise, then commute the rule up into premise `κ(a)` of `∧ₒ`.
  *(Families: ∧/C, ∧/V\*.)* A contraction at `o` cannot occur, since `o` has one witness.
- **Mix.** Apply the induction hypothesis to the premise containing `o`. Separate the
  other premise by MIX, then move its factors into the correct premises by (E) and (F).
- **`∧_q` with `q ≠ o`.** Let `c = κ(q)`, so `q0` and `q1` also have colour `c`. Suppose
  `o` is in the left premise of `∧_q`; the other case is symmetric.
  - The induction hypothesis gives `∧ₒ(ρ_L, ρ_R)` with `q0` in `ρ_c`.
  - MIX splits the other premise into `M(σ_c, σ_c̄)` with `q1` in `σ_c`.
  - Then:
    ```
    ∧_q(∧ₒ(ρ_L, ρ_R), M(σ_c, σ_c̄))
      ≈ M(∧_q(∧ₒ(ρ_L, ρ_R), σ_c), σ_c̄)      (∧/Mix)
      ≈ M(∧ₒ(…∧_q(ρ_c, σ_c)…), σ_c̄)          (∧/∧ through the branch holding q0)
      ≈ ∧ₒ(…)                                 (F: move σ_c̄ into premise c̄)
    ```
  - This is the only use of `∧/∧`. It is needed only when `q0` and `o` are linked by
    wires; otherwise MIX can split them first. ∎

## Theorem (completeness)

> If `π, π′ ⊢ Γ` and `EN π ≅ EN π′`, then `π ≈ π′`.

*Proof.* By induction on `π`, with `π′` arbitrary. Fix the wire bijection `e`. Consider
the last rule of `π`.

- **`ax`.** One wire and two single witnesses force `π′` to have one axiom, so no
  contraction and no Mix. Hence `π′ = ax` at the same two addresses.
- **∨ at `o`.** F∨ on `π′` exposes the same kind of rule.
- **`C_o`, with summands `S₁ + S₂`.** FC on `π′` with the split `(e S₁, e S₂)`.
- **Mix with parts `Γ₁`, `Γ₂`.** Colour `Γ₁` `L` and `Γ₂` `R`. The colouring is
  wire-respecting in `π` by (B), hence in `π′` via `e`. Apply MIX to `π′`.
- **`∧ₒ` with parts `Γ₁`, `Γ₂`.** The witness at `o` is single, and the colouring
  `Γ₁, t ↦ L` and `Γ₂, s ↦ R` is wire-respecting in `π` by (B), hence in `π′`. Apply AND
  to `π′`.

In each case `π′` now ends with the same rule as `π` and the same premise sequents. The
premise nets are `≅` via the restrictions of `e` by (C). Apply the induction hypothesis
to the premises and close by congruence. ∎

**Corollary (local canonicity for LK\*).** With (D) and the reconstruction of the net from the graph:
`CPIso (I π) (I π′) ↔ NetIso (EN π) (EN π′) ↔ π ≈ π′`.

## Where each family is used

| Family | Used in |
|---|---|
| ∨-kinds among themselves and with C, ∧, Mix | F∨, MIX, AND (unary cases) |
| C/C, ∧/C, C/Mix | FC gather, MIX and AND (unary cases) |
| C comm, C assoc | FC regroup only |
| Mix comm, Mix assoc | (E): MIX, AND |
| ∧/Mix | (F): MIX, AND |
| ∧/∧ | AND, case `∧_q` only |

All 24 families appear. In the enumeration described in [experiments.md](../experiments.md) every family is needed: without it at least one class splits.

## Two examples

**Crossing contraction splits.** For `(p ∧ p) ∧ (p ∧ p), ¬p`, name the four negative witnesses `a, b, c, d` by the order of their positive mates. Write `(x y)` for the contraction of two copies. Two partitions can cross although the premise formulas are identical. A path of five steps uses only commutativity and
associativity of contraction.

```text
((a b) (c d))  ≈  ((a b) (d c))  ≈  (a (b (d c)))
               ≈  (a ((b d) c))  ≈  (a (c (b d)))  ≈  ((a c) (b d))
```

**A premise with both colours.** For `p ∧ q, ¬p ∧ r, ¬q, ¬r, s, ¬s`, let `P, Q, R, S` be the four axioms, `X` and `Y` the introductions of the first and the second conjunction, and `M` the Mix rule. To finish with `X` and have `S` on the right, first separate it from `R`. The rotation in the middle keeps `¬p` in the
left input of `Y`.

```text
Y(X(P,Q), M(R,S))  ≈  M(Y(X(P,Q), R), S)
                   ≈  M(X(Y(P,R), Q), S)  ≈  X(Y(P,R), M(Q,S))
```

## Formalization in Lean

Facts (A)–(D) are in `LKStarPerm.lean`. In `LKStarCanon.lean`, (E) and (F) support `separateMix`. The argument that exposes a unary rule underlies both `forceOr` and `gather`. For FC, `Bracket.connected` pulls a common leaf to the front of both trees and recurses on the remaining multisets. This works even for
repeated labels. `forceCtr` lifts those swaps and rotations to the requested root split. `forceAnd` uses the same induction as MIX on the opened forest.

`permEq_of_annotate` works with injective labels in one common type. Fact (C) then gives equality of the labelled premise nets directly. `permEq_of_netIso` chooses the common labelling from the given wire bijection. `forestAt_roots_injective` reflects equality through root placement, so `EN_erase` and `I_erase` give
both directions of the transfer to `Deriv`.

## Appendix: the Lean representation

In `PWS.LKStar.Perm`, `Proves t Γ` is `t.WF ∧ t.concl = Γ ∧ Incomp Γ`, and nets
are `Addr → Option (Σ A, Tree ι A)`. The single constructor `un` handles the
three disjunction rules and contraction.

```lean
/-- An address, stored with the last digit first, so a child of `x` is `d :: x`.
"x is below y" becomes a suffix test, and structural recursion is direct. -/
abbrev Addr := List ℕ

/-- Proof trees with their principal addresses, as in lkstar.py. -/
inductive PT where
  | ax  (pos neg : Addr) (a : ℕ)
  | un (r : URule) (x : Addr) (t : PT)
  | and (x : Addr) (l r : PT)
  | mix (l r : PT)

/-- Sequents as finite partial maps, so equality is extensional and needs no permutations. -/
abbrev ASeq := Addr → Option Formula

def Proves (t : PT) (Γ : ASeq) : Prop := t.WF ∧ t.concl = Γ ∧ Incomp Γ
```

`erase : Deriv Γ → PT` reads addresses off the swaps. The final theorem
`annalsIso_iff_permEq` relates isomorphism of Annals combinatorial proofs over
the fixed sequent to `PermEq (erase p) (erase q)`.
