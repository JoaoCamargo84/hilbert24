# Finite families of local moves

Two sequent proofs have the same combinatorial proof iff they are connected by the moves in [Local moves](local-moves.md). Those moves use marks and the empty proof `∗`,
which are not part of ordinary sequent calculus. This document answers whether a **finite list of local rule schemes** can do without them. The answers depend on what a scheme may do with the
subproofs that it moves.

Names are relative to `PWS.LKStar`. For calculi with ⊤ and ⊥ they are relative to `PWS.LKStar.Units.Structural`, which is written `U`. The paper proofs are in
[G5_LOCAL.md](proofs/G5_LOCAL.md) and [G5_OBSTRUCTION.md](proofs/G5_OBSTRUCTION.md).

## 1. Schemes

A *scheme* is a pair of finite open derivations l ⇌ r. The open leaves are *holes*, which are filled with arbitrary derivations. An application replaces l by r, or r by l, inside any context, if both sides are
well-formed and have the same conclusion.

* **Holes.** A hole has a finite list of explicit formulas and possibly a *context variable*, which stands for all other formulas. A hole with a context variable must be kept. A hole without one has a bounded conclusion and may be omitted
  or repeated, unless the family is *linear*, which means that every hole is used once on each side.
* **Side conditions** compare addresses only. They cannot look into a hole or at the surrounding proof.
* **Size.** A scheme has size at most s if each side has at most s rules, marks included, and each hole at most s explicit formulas.
* **Soundness.** Both sides have isomorphic combinatorial proofs in every application.
* **Moving a hole.** A formula occurrence has an address, a list of digits (`0::x` and `1::x` are the inputs of a connective at x, `2::x` and `3::x` those of a contraction). *Transport* renames a root of the hole together with everything above it. An
  *exchange of stored addresses* swaps two single addresses inside the hole and leaves everything above them in place. A scheme that uses it is called *raw*.

In Lean, `Weak.Full.Scheme` is the class of transport schemes without marks, with arbitrary types as parameters. `Weak.Full.RawScheme` differs from it in one field, the renaming of the holes. `Syn.Schema` is finite syntax, with the classes
`Schema.Linear`, `Schema.Deletion`, `Schema.Excision` and `Schema.Raw`.

A family *presents* equality, or is *complete*, if for all proofs p, q of a sequent Γ the combinatorial proofs of p and q are isomorphic iff a path of applications connects p and q through proofs of Γ. The usual rule permutations (24 *rotations*) are always
allowed and never counted. For families without marks, the *fixed moves* are allowed as well: expansions of identities, binary distribution of contraction over ∨, and O1–O5 (`GenMove`), or O1–O4 with ⊤ and ⊥ (`U.Weak.Full.LocalMove`).

## 2. Answers

"Without Mix" means that the two given proofs and all proofs on the path have no Mix rule.

| Kind of family | Mix | Without Mix | ⊤, ⊥ and Mix | ⊤, ⊥, without Mix |
|---|---|---|---|---|
| **Marks and `∗`**, LK\*W and full LK | Yes | Yes | Yes | Yes |
| **Marks, linear, no `∗`**, LK\*W | **Yes**, 40 schemes, `Syn.linear_presents` | **Yes**, 43, `Syn.mixless_free_presents` | **No**, `U.Syn.not_presents` | **No**, `U.Syn.not_free_presents` |
| The same if ⊤ may be contracted | | | **Yes**, 43, `U.Syn.Top.linear_presents` | **Yes**, 47, `U.Syn.Top.mixless_free_presents` |
| **No marks, transport**, full LK | **No**, `Weak.Full.theoremNDE_finite` | **No**, `Weak.Full.mixfree_incomplete` | **No**, `U.FromFree.units_incomplete` | **No**, `U.FromFree.units_free_incomplete` |
| **No marks, exchange of stored addresses**, full LK | **Yes**, 8, `Syn.raw_presentation` | **Yes**, 10, `Syn.mixless_raw_presentation` | **Yes**, 12, `U.Syn.raw_presentation` | **Yes**, the same 12, `U.Syn.raw_mixfree_presentation` |
| Raw schemas satisfying the syntactic proximity condition in §5 | **No**, `G12.c4`, `Syn.near_incomplete` | **No** | **No**, `U.G13.RawDown.near_incomplete` | **No** |

The positive results without marks allow exchanges inside a hole. The two restrictions on the reach of a scheme in §5 each prevent a finite presentation under the stated hypotheses.

## 3. No finite family without marks

> **Theorem** (`Weak.Full.theoremNDE_finite`). For every finite list of sound transport schemes without marks there are two proofs in LK\*W of one sequent with isomorphic combinatorial proofs that no path of these schemes, the
> rotations, expansions of identities, binary distribution and O1–O5 connects.

The path may use every move in both directions, in every context, with no bound on its length or on the size of the proofs. `∗` may occur in schemes and in intermediate proofs. The two proofs are ordinary, and they have no Mix.
`theoremNDE` is the version for all bounded replacements (`BRep s`), `theoremNDE_exists` computes the bound s from the list, and `G12.c5_transport` is the version in which soundness is only asked for proofs without Mix.

### The two proofs

Let s ≥ 2 and take the atoms d, e, c₁, …, c_s, y₁, …, y_s.

```text
Y = y₁ ∧ (y₂ ∧ … ∧ y_s)                       a conjunction of s atoms
B = c₁ ∨ (c₂ ∨ … ∨ (c_s ∨ Y))                 s disjunctions above it
Σ = d, d̄, e ∧ B, ȳ₁, …, ȳ_s                   the sequent, SigmaY s
π = ∧( W[e] ax(d, d̄), ρ )                     the proof, piY s
```

Here ρ proves B, ȳ₁, …, ȳ_s from the axioms yᵢ, ȳᵢ. Since e is weakened, ρ is garbage. So the combinatorial proof of π is the single link on d, d̄, and `gc π` is that axiom with weakenings (`core_piY`, `piY_annalsIso`).

**The invariant** `Clq`: some sequent in the proof has an occurrence of Y with a *full clique*, that is, links over all leaves of Y whose ends are pairwise adjacent. It holds for π (`clq_piY`) and fails for `gc π` (`not_clq_gc`).

### Why no bounded move destroys the clique

> **Lemma N2** (`lemmaN2`, `lemmaN2_iso`). An application of a sound scheme of size at most s between proofs of Σ, in either direction, preserves `Clq`.

Four facts about proofs without marks are needed. They hold for all proofs in full LK, with contraction on any formula.

| Fact | Lean |
|---|---|
| **Traces.** On its way down, the position of a link end moves up one level at each logical rule, and each connective above it is introduced by exactly one rule | `lemmaT` |
| **Edges.** An edge between two link ends is created by the ∧-rule at their lowest common ancestor. Contraction creates none | `lemmaEd_ilax`, `linked_origin` |
| **Origin.** All of a full clique on a conjunction F comes from a single ∧-rule that introduces F | `lemmaO_ilax`, `lemmaO_subproof` |
| **Liveness.** If only disjunctions lie above F in its formula, and the other ends of the links lie over literals, then the links of a full clique on F are useful | `lemmaΛ_ilax` |

About proofs of Σ one has: all axioms are atomic (`factA`), the other ends of the links of a clique on Y lie over s different literals (`factB`, `width_of_clq`), and a conjunction above Y is s + 1 rules away (`factC`, `factC_conj`). The proof of the lemma then has three cases.

* *The clique lies in a hole.* If the hole is kept, moved or copied, then the clique goes with it, since transport renames whole subtrees (`cc_transport`). If the hole is omitted, its conclusion has at most s formulas. But a proof that carries the clique has at least s + 1 of them.
* *The clique lies in the redex.* The redex has at most s rules, so it does not contain the conjunction e ∧ B that makes the clique useless. So the clique is live within the redex. By soundness it is live on the other side, and by the origin fact some
  sequent there carries it (`redex_fwd`, `redex_bwd`).
* *The clique lies in the context.* The part that comes from the redex is live, so it is replaced by its image. The edges to the rest depend on positions only (`context_trans`, `ilax_plug`, `act_mor`).

Both parameters are essential. The depth s defeats the redex, the width s defeats omitted holes. If B is replaced by Y, a sound scheme of size 5 destroys the clique.

**A second witness.** The first counterexample was a tower of disjunctions over axioms, with the count of link ends on one occurrence as invariant. It works for LK\*W, where disjunctions are not contracted (`G12.c8`, `G13.N1.lemmaN1`, `G13.N1.theoremN`). In full LK two copies of
a disjunction can be contracted, which is why the proof above uses a clique.

### Two traps

* **The direction of O5.** O5 deletes an axiom beside a weakened conjunct. If no link remains, then there is no map from the wires of the first proof to those of the second (`O5Example.counterexample`). In the other direction there always is one, so each instance is a step in at
  least one direction (`Garbage.strong_either`).
* **Bounds on both sides.** If only the source of a replacement is bounded (`StrongStep`), then the invariant survives each step in the direction from the bounded side. But the symmetric closure of such steps connects π to `gc π` already for s = 4 (`TowerFour.counterexample`). A scheme bounds both sides, so this
  does not affect the theorem.

## 4. With marks and without the empty proof

> **Theorem** (`Syn.linear_presents`, `Syn.conjecture_e_star_false`). For LK\*W with Mix there is a complete family of 40 linear schemes of size at most four, together with the rotations. The empty proof `∗` occurs in no scheme and in no proof on the paths.

It had been conjectured that `∗` is necessary. The schemes are as follows. In Lean `o2a` is `Syn.s_o2a`, and so on. Here `W[A]_x` is weakening, `†_x` a mark, `r` one of the rules ∨₀, ∨₁, ∨, C, and `W_x W_y` weakens the two formulas of an axiom.

| Names | Scheme |
|---|---|
| `o2a`, `o2b` | `C_x(W[A]_{2::x} ρ) ⇌ ρ⟨3::x ↦ x⟩`, and with 2 and 3 exchanged |
| `ww` | `W[B]_y W[A]_x ρ ⇌ W[A]_x W[B]_y ρ` |
| `wun_or0`, `wun_or1`, `wun_or2`, `wun_ctr` | `r_x(W[A]_y ρ) ⇌ W[A]_y r_x(ρ)`, if y is no input of r |
| `wmixL`, `wmixR` | `Mix(W[A]_x ρ, σ) ⇌ W[A]_x Mix(ρ, σ)`, and on the right |
| `wandL`, `wandR` | `∧_x(W[A]_y ρ, σ) ⇌ W[A]_y ∧_x(ρ, σ)` for y ≠ 0::x, and on the right |
| `o3a`, `o3b` | `∨_x(W[A]_{0::x} ρ) ⇌ ∨₁[A]_x ρ`, `∨_x(W[B]_{1::x} ρ) ⇌ ∨₀[B]_x ρ` |
| `o3c`, `o3d` | `∨₀[B]_x(W[A]_{0::x} ρ) ⇌ W[A∨B]_x ρ`, `∨₁[A]_x(W[B]_{1::x} ρ) ⇌ W[A∨B]_x ρ` |
| `o4` | `∧_x(W[A]_{0::x} ρ, W[B]_{1::x} σ) ⇌ W[A∧B]_x Mix(ρ, σ)` |
| `m1R`, `m1L` | `∧_x(W[A]_{0::x} ρ, σ) ⇌ ∧_x(W[A]_{0::x} ρ, †_{1::x} σ)`, and the mirror image |
| `m2un_or0`, …, `m2un_ctr` | `†_x r_x(ρ) ⇌ r_x(ρ′)`, where ρ′ has a mark on each input of r |
| `m2side_or0`, …, `m2side_ctr` | `†_y r_x(ρ) ⇌ r_x(†_y ρ)` for y ≠ x |
| `m2wk` | `†_y W[A]_x ρ ⇌ W[A]_x †_y ρ` for y ≠ x |
| `m2and` | `†_x ∧_x(ρ, σ) ⇌ ∧_x(†_{0::x} ρ, †_{1::x} σ)` |
| `m2andL`, `m2andR`, `m2mixL`, `m2mixR` | A mark on a side formula passes ∧ or Mix into the premise that contains it |
| `m2comm`, `m2idem` | `†_y †_x ρ ⇌ †_x †_y ρ`, `†_x †_x ρ ⇌ †_x ρ` |
| `m3` | `†_x W[A]_x ρ ⇌ W[A]_x ρ` |
| `m6R`, `m6L` | `∧_x(†_{0::x} ρ, σ) ⇌ ∧_x(†_{0::x} ρ, †_{1::x} σ)`, and the mirror image |
| `flip` | `†_x ax(x,y) ⇌ †_y ax(x,y)` |
| `exch` | `W_a W_b †_x ax(x,y) ⇌ W_x W_y †_a ax(a,b)` |
| `absorb` | `Mix(†_x ax(x,y), ρ) ⇌ W_x W_y ρ` |
| **Without Mix** (43) | |
| `drop` | `∧_x(W[A]_{0::x} †_a ax(a,b), W[B]_{1::x} ρ) ⇌ W[A∧B]_x W_a W_b ρ` |
| `swap` | `∧_x(W[A]_{0::x} ρ, W[B]_{1::x} σ) ⇌ ∧_x(W[A]_{0::x} σ, W[B]_{1::x} ρ)` |
| `exchange` | `W[A∧B]_x ∧_y(W[C]_{0::y} ρ, W[D]_{1::y} σ) ⇌ W[C∧D]_y ∧_x(W[A]_{0::x} ρ, W[B]_{1::x} σ)` |
| **With ⊤**, if ⊤ may be contracted (43 and 47) | |
| `exchT`, `exchTT` | `exch` with one or two axioms ⊤ in place of axioms on literals |
| `absorbT`, `dropT` | `absorb` and `drop` with an axiom ⊤ |

**Why it works.** A subproof in which every axiom is dead cannot shrink to weakenings over `∗`. It shrinks to weakenings over one marked axiom, provided that two fresh dual literals are weakened next to it. The live subproof beside it supplies them. Take an axiom `ax(a,b)` of the live
part and duplicate both of its literals by O2 backwards. The weakened copies move to the dead side, `exch` uses them there, and `absorb` removes the remaining marked axiom (`Weak.Marked.Free.leaf_slide`, `Weak.Marked.Free.collect`).

**The expected obstruction does not exist.** One would think that in `∧(W[e] ax(d,d̄), τ)`, where τ proves the single formula B, a large τ cannot be removed step by step, because its replacements must still prove B alone. But contraction sends weakened copies of d and d̄ into this branch, and then it need not prove B alone.
`Syn.killing_path` removes every such τ by schemes of size at most four.

**Deletion of a whole branch.** The scheme `∧_x(W[A]_{0::x} ρ, h) ⇌ W[A∧B]_x ρ`, where h proves only B, is sound (`Syn.delete_sound`) and not linear. The family does not need it. So marks and bounded excision suffice without `∗` (`Syn.question_q1`).

**With ⊤ and ⊥.** In LK\*W the constant ⊤ is not contracted by default. Then the theorem fails. Let Bₙ be a conjunction of n + 1 copies of ⊤ and take the sequent ⊤, p ∧ Bₙ. A marked proof without `∗` has one axiom ⊤ or at least n + 2 of them (`U.Syn.gap`). Proofs of both kinds have the same
combinatorial proof (`U.Syn.ends_iso`), and one step changes this number by at most the size of the scheme (`U.Syn.step_count`). If ⊤ may be contracted, then axioms ⊤ can be added and removed one at a time, and the gap disappears (`U.Syn.Top.wide_answer`).

## 5. Exchange of stored addresses

> **Theorem** (`Syn.raw_presentation`). For full LK with Mix a family of eight raw schemes of size at most five is complete without marks, together with the fixed moves.

| Schemes | Content |
|---|---|
| `r_exchT`, `r_exchF` | A contraction of two conjunctions, each with a weakened conjunct: exchange an address above the other conjunct of one copy with an address above that of the other copy |
| `r_delT`, `r_delF`, for both signs | Delete a dead conjunct whose only other conclusion is a literal: `∧_x(W[A] ∗, h) ⇌ W[A∧B]_x W[ℓ] ∗` for h with the conclusion B, ℓ |
| `r_unitL`, `r_unitR` | `Mix(∗, ρ) ⇌ ρ`, and the mirror image |
| `r_wipeT`, `r_wipeF` (without Mix) | `∧_x(W[A] ∗, W[B] ρ) ⇌ W[A∧B]_x ρ`, and the mirror image |
| `r_oneT`, `r_oneF` (with ⊤ and ⊥) | Delete a dead conjunct with no other conclusion: `∧_x(W[A] ∗, h) ⇌ W[A∧B]_x ∗` for h with the conclusion B |

**Why it is sound.** Nothing above a conjunct survives in the combinatorial proof if the other conjunct is weakened. So exchanging addresses there changes nothing (`Weak.Full.Raw.swap_sound`).

**Why it is complete.** Take a marked path and erase the marks. Every axiom that a mark reaches becomes two weakenings over `∗`. So one must remove the axioms above a dead conjunct B, one at a time (`Weak.Marked.Raw.kill_one`): make a second, weakened copy of the conjunction by O2
backwards, open its conjunct B down to a weakened literal c, exchange c with the literal of the axiom, and delete the axiom in the second copy, whose only other conclusion is one literal.

The exchange is no transport, since the two addresses can have different depths and different rules below them. So the clique argument of section 3 breaks at one place only.

| Case of Lemma N2 | With raw schemes | Lean |
|---|---|---|
| Hole | **Fails.** A hole that is kept can lose its clique | `Weak.Full.RawWidth.hole_lost`, `width_two` |
| Redex | Holds | `Weak.Full.Raw.redex_case` |
| Context | Holds | `Weak.Full.Raw.context_case` |

For every s ≥ 2 a single exchange joins two proofs of Σ with the same combinatorial proof and destroys the clique of width s (`Weak.Full.RawWidths.width`). One family of size five joins π to `gc π` for every s (`Syn.theoremNDE_raw_false`), so it has no presentation by transport schemes (`Syn.rawFamily_not_transport`).

**Two restrictions on addresses.** A distance restriction and a syntactic restriction give different impossibility theorems.

- In unit-free full LK with Mix, `G12.Near` bounds the number of address digits prefixed to a rule address on the left. The bound covers addresses in side conditions as well as those reached by substitutions. No finite family satisfying this restriction is complete (`G12.c4`).
- In `Syn.Schema.Near` a schema has no `above` condition. The variable of every address in a clause must occur at a rule or an explicit occurrence of the left frame. No finite family satisfying these requirements presents equality in any of the four settings (`Syn.near_incomplete`, `U.G13.RawDown.near_incomplete`). In the eight-member family, precisely the two exchanges fail this condition (`Syn.exch_not_near`, `Syn.others_near`).

See [the semantic test](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarG12Statements.lean) and [the syntactic test](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarG13Near.lean). In each proof a sufficiently deep clique in the hole can only be moved as a whole.

## 6. Which schemes are needed

A scheme of a complete family is *needed* if no complete part of the family omits it, and *redundant* otherwise.

### Least numbers and least sizes

| Family | Schemes | Needed | Least complete part | Least size of any complete linear family |
|---|---:|---:|---|---|
| LK\*W with Mix, `Syn.linear` | 40 | 14 | **21**, `G13.Trim.linear_least` | **3**, `Syn.linear_size` |
| LK\*W without Mix, `Syn.mixless` | 43 | 17 | **21**, `Syn.mixless_least` | **5**, `Syn.mixless_size` |
| With constants, ⊤ contractible, Mix, `U.Syn.Top.linear` | 43 | 14 | **22**, `U.G13.Fam.linear_least` | **3**, `U.G13.Fam.linear_size` |
| With constants, ⊤ contractible, no Mix, `U.Syn.Top.mixless` | 47 | 17 | **22**, `U.G13.Fam.mixless_least` | **5**, `U.G13.Fam.mixless_size` |
| 8 raw schemes with Mix, `Syn.rawFamily` | 8 | 6 | **7**, `Syn.raw_eight` | |
| 10 raw schemes, with or without Mix, `Syn.mixlessRaw` | 10 | 6 | **7**, `Syn.raw_ten` | |
| 12 raw schemes with ⊤ and ⊥, `U.Syn.rawFamily` | 12 | 8 | **9**, `U.Syn.raw_twelve` | |

The least number refers to parts of the named family. The least size refers to all families of sound linear schemes without `∗`. How few schemes suffice among all linear schemes is [open](../../../OPEN_QUESTIONS.md#2-how-few-linear-schemes-suffice-if-they-may-be-large).

### Linear schemes

Every complete part contains the needed schemes and at least one member of each of the following sets.

| | With Mix | Without Mix |
|---|---|---|
| **Needed** | `wun_or2`, `wun_ctr`, `o3a`, `o3b`, `o4`, `m2un_or2`, `m2un_ctr`, `m2side_or2`, `m2side_ctr`, `m2and`, `m2andL`, `m2andR`, `flip`, `absorb` | `wun_or2`, `wun_ctr`, `o3a`, `o3b`, `m2un_or2`, `m2un_ctr`, `m2side_or2`, `m2side_ctr`, `m2and`, `m2andL`, `m2andR`, `flip`, `ww`, `wandL`, `wandR`, `m2wk`, `drop` |
| **One of each set** | {`o2a`, `o2b`}, {`o3c`, `o3d`}, {`m1R`, `m6R`}, {`m1L`, `m6L`}, {`wmixL`, `wmixR`}, {`wandL`, `wandR`}, {`m2wk`, `m2mixL`, `m2mixR`}, and {`m3`, `m1R`, `m1L`} | {`o2a`, `o2b`}, {`o3c`, `o3d`}, {`m1R`, `m6R`}, {`m1L`, `m6L`} |
| **With ⊤ also one of** | {`exchT`, `exchTT`, `absorbT`} | {`dropT`, `exchT`, `exchTT`, `absorbT`} |
| **Least part** | the needed schemes with `o2b`, `o3d`, `m1R`, `m1L`, `wmixL`, `wandR`, `m2mixL`, and `absorbT` with ⊤ | the needed schemes with `o2b`, `o3d`, `m1R`, `m1L`, and `dropT` with ⊤ |

For Mix, the first seven sets are disjoint. The eighth overlaps the third and fourth, so it gives no additional unit in this count. Without Mix all four pairs are disjoint. The lower bounds are 14 + 7 and 17 + 4, and one more with contractible ⊤. All other schemes are redundant. An irredundant part need not be least: there are complete parts with 22 schemes from which none can be deleted (`G12.c3_part`, `Syn.Need.small_irredundant`).

**Theorems.** With Mix, `G12.c3` states all 40 verdicts, and `G12.Need.Act.o2_needed`, `o3cd_needed`, `right_needed`, `left_needed`, `G12.Need.wand_needed`, `G12.Field.MixWeak.wmix_needed`, `G12.Field.MarkWeak.mark_needed` and `G12.Tint.MarkMix.markmix_needed` treat the sets.
Without Mix there is one theorem in `Syn.Need` for each needed scheme, for example `Syn.Need.Direct.drop_needed`. The sets are treated by `o2_needed`, `o3cd_needed`, `right_needed` and `left_needed` in `Syn.Need.Act`, and the redundant schemes by `Syn.spare_redundant` (21 of them together),
`Syn.o2b_redundant`, `Syn.o3d_redundant`, `Syn.m3_redundant`, `Syn.m6R_redundant` and `Syn.m6L_redundant`. With ⊤ the statements are in `U.G13.Fam` (`linear_meets`, `linear_needed`, `linear_constant`, and the same with `mixless`).

**Proof methods.**

* *Needed.* Two proofs with the same combinatorial proof are told apart by a function that all other schemes and all rotations keep, in every context.
* *Redundant.* With Mix an axiom is a contraction of two copies of itself, one of them dead. So weakenings and marks above a proof can be moved through it, and what holds beside a dead copy holds everywhere (`G12.Erase.split_back`, `G12.Erase.globalise`). Marks can be pushed to the axioms, where `absorb` or `drop` removes them.
* *With ⊤ and ⊥.* A proof is translated to one without constants, the path is taken there and translated back (`U.G13.Away.path_back`).
* *Least size.* Take A = P ∨ P with P = c̄ ∨ c, and D = A ∧ A as the only conjunction. One more ∧-rule on one side of a scheme has to be paid by formulas of total weight 6 on that side, and one rule writes at most 3. So three rules are needed. Without Mix, one more ∧-rule also needs one more axiom, and four rules do
  not suffice.

### Raw schemes

| Scheme | Without Mix | With Mix |
|---|---|---|
| `r_exchT`, `r_exchF` | Needed | Needed |
| `r_delT`, `r_delF`, for both signs | Needed | Needed |
| `r_oneT`, `r_oneF`, with ⊤ and ⊥ | Needed | Needed |
| `r_wipeT`, `r_wipeF` | One of the two | Redundant beside `r_unitL` or `r_unitR` |
| `r_unitL`, `r_unitR` | Contain a Mix, so they do not apply | One of the two, or one of `r_wipeT` and `r_wipeF` |

The whole table is `Syn.raw_answer` and `U.Syn.raw_answer`, with `raw_exch_needed`, `raw_del_needed`, `raw_one_needed` and `wipe_either`. The invariant is a truth value for each formula of the conclusion, computed from the rules without following links. The deletions, the exchanges and the axioms ⊤ need different choices of which literals count and of
how ∧ is read (`Weak.Full.Val.ev`).

**One scheme can be enough.** `RawScheme` allows arbitrary types as parameters, so any number of schemes of bounded size can be merged into one (`Weak.Full.RawScheme.merge_step`). The least number is therefore 1 (`Syn.raw_number`), and the least size of a complete raw scheme is 2 (`Syn.raw_size`), also with ⊤ and ⊥
(`U.Syn.raw_number`, `U.Syn.raw_size`). For schemas, which are finite syntax, both numbers are [open](../../../OPEN_QUESTIONS.md#3-how-small-and-how-few-can-raw-schemas-be).

## 7. Expected statements that are false

| Statement | Counterexample |
|---|---|
| With marks, `∗` is necessary for a finite linear family | `Syn.conjecture_e_star_false` |
| Marks are necessary for a finite family, whatever a scheme does with its holes | `Syn.raw_presentation` |
| A large dead branch survives all bounded linear schemes without `∗` | `Syn.killing_path` |
| A clique survives an exchange of stored addresses | `Weak.Full.RawWidth.width_two` |
| The invariant survives the symmetric closure of replacements with a bounded source | `TowerFour.counterexample` |
| An irredundant complete part has the least number of schemes | `G12.c3_part` with `G13.Trim.linear_least` |

## 8. Modules

All files are in [ProofsWithoutSyntax](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/).

| Files | Content |
|---|---|
| `LKStarNTransport`, `NStep`, `NContext` | Transport of a derivation, bounded replacements `BRep`, drawings of contexts |
| `LKStarNClique`, `NTrace`, `NBuild`, `NOrigin` | Traces, edges, cliques, the lemmas T, Ed, O and Λ |
| `LKStarNInst`, `NStrong`, `NMoves`, `NBoundary`, `NFour` | The generators as bounded replacements, `O5Example`, `TowerFour` |
| `LKStarN2Tools`, `N2Family`, `N2Facts`, `N2Lax`, `N2Redex`, `N2Context`, `N2Theorem`, `N2Schemes`, `N2MixFree` | The family `piY`, facts A to C, Lemma N2, `Scheme`, `theoremNDE_finite`, `mixfree_incomplete` |
| `LKStarG12Token`, `G12Tower`, `LKStarG13Tokens`, `G13TheoremN` | The second witness |
| `LKStarG9Linear`, `G9LinearSlide`, `G9LinearDead`, `G9LinearCanon` | Collection without `∗` |
| `LKStarG9Syntax`, `G9Family`, `G9Delete` | `Schema`, the 40 schemes, deletion and `killing_path` |
| `LKStarFreeMF`, `FreeMFSim`, `FreeMFCanon`, `FreeMFFamily` | The 43 schemes without Mix |
| `LKStarUnitSchema`, `UnitTruthBound`, `LKStarG11Top*` | ⊤ and ⊥ with linear schemes, without and with contraction on ⊤ |
| `LKStarG9Raw*`, `LKStarRawMF*`, `LKStarUnitRaw*` | Raw schemes: soundness, collection, the three families, the audit of Lemma N2 |
| `LKStarUnitSchemes`, `UnitSchemesPull` | Transport schemes with ⊤ and ⊥, reduced to the calculus without them |
| `LKStarG12Near`, `G12Local`, `LKStarG13Near`, `G13UnitNear` | Exchanges near the redex |
| Other `LKStarG11*` (without `Cut`) | Needed and redundant schemes without Mix, and the raw families |
| `LKStarG12Erase` to `G12NoM3`, `G12Need` to `G12MarkMix`, `G12Part` | The same for the 40 schemes |
| `LKStarG13Trim*`, `G13Tiny*`, `G13Least`, `G13Size*`, `G13Widths`, `G13Merge`, `G13RawSize`, `G13Schemas` | Least numbers, least sizes, merging |
| `LKStarG13Unit*` | The same with ⊤ and ⊥ |
