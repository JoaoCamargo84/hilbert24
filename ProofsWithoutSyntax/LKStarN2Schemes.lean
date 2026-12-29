import ProofsWithoutSyntax.LKStarN2Theorem

/-! # G5n2, milestone 5b: Theorem N_DE for finite families of sound ordinary schemes

`G5_LOCAL.md` §5.1 and `G5_OBSTRUCTION.md` §4 (Theorem N_DE).

## Schemes

A `Scheme` is given by its legal instances, as in §5.1:

* `Param` is the type of legal parameter assignments: instantiations of the atom, formula
  and address variables satisfying the side conditions. Side conditions therefore never
  look at hole contents or the surrounding derivation.
* `lhs π` and `rhs π` are the instantiated frames, open derivations with numbered holes
  (`OT`). They contain no marks; contraction on any formula, compound identity and `∗` are
  allowed. A use of a hole in `rhs π` carries its fixed transport map, or none for a copy
  in place.
* `ctxVar π i` says that hole `i` has a context variable; `explicit π i` is its number of
  explicit occurrences.
* `Fills π θ` says that `θ` fills each hole with a derivation of an instance of its
  sequent.

The laws are those of §5.1: `l` uses each hole once in place; at most `size` rule
instances on each side and `size` explicit occurrences per hole; `r` uses only holes of
`l`; linearity (a hole with a context variable is used by `r`); a hole without a context
variable has only its explicit occurrences; readdressing is transport along an injective
map with incomparable images; and soundness: every application `C[l(θ)]`, `C[r(θ)]` of good
derivations of one sequent, in any mark-free context `C` *including the trivial one*, has
isomorphic combinatorial proofs (`Iso`). Soundness is the paper's symmetric isomorphism of
combinatorial proofs; it does not provide a function between the wires.

`Scheme.Step` is an application. `Scheme.Step.brepIso` derives every replacement
condition of `BRepIso S.size` from these data: (S1)–(S2) from the frame laws, the
equality of the redex conclusions from that of the whole derivations
(`plug_concl_cancel`), and (S3) from soundness in the trivial context. No forward
`HubIso` is claimed: an instance of O5 with a wireless hole has none
(`O5Example.counterexample`). Preservation of the invariant is proved for these `Iso`
steps directly (`lemmaN2_iso`), in both directions.

## The permitted moves

`GenMove` collects, in any mark-free context, the 24 rotation families, E on both
connectives, binary D and O1–O5. Each is a `BRep 4` step in one direction
(`Rotation.brep`, `brep_eConj`, `brep_eDisj`, `brep_d`, `Garbage.brep_either`).
`SchemeMove 𝓜` adds the applications of the schemes of a finite list `𝓜`.

## Scope

`theoremNDE_finite` holds for every finite list of schemes whose sizes are at most a
common `s ≥ 4`: the vertices are mark-free derivations of `Σ^Y_s`, the edges are
`SchemeMove 𝓜` steps read in either direction, and there is no bound on path length,
context depth, filling size or intermediate proof size. `theoremNDE_exists` takes
`s = max 4 (sizes)`. Readdressing is transport; raw address substitutions are not
covered (`G5_OBSTRUCTION.md` §11).
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Full

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Graph

variable {s : ℕ}

/-! ## The redex conclusion is determined by the whole conclusion -/

lemma fseq_input_eq {r : URule} {x : Addr} {Γ Δ : ASeq} (hΓ : r.fseq x Γ ≠ none)
    (hΔ : r.fseq x Δ ≠ none) (e : r.fseq x Γ = r.fseq x Δ) {d : ℕ} (hd : d ∈ r.digits) :
    Γ (d :: x) = Δ (d :: x) := by
  cases r with
  | or₀ B =>
    simp only [URule.digits, List.mem_singleton] at hd; subst hd
    exact Option.map_injective (fun A A' h => (Formula.disj.inj h).1) e
  | or₁ A =>
    simp only [URule.digits, List.mem_singleton] at hd; subst hd
    exact Option.map_injective (fun B B' h => (Formula.disj.inj h).2) e
  | or₂ =>
    obtain ⟨A, a₀⟩ := Option.ne_none_iff_exists'.mp
      (URule.finput_ne_none hΓ (mem_inputs.mpr ⟨0, by simp [URule.digits], rfl⟩))
    obtain ⟨B, b₁⟩ := Option.ne_none_iff_exists'.mp
      (URule.finput_ne_none hΓ (mem_inputs.mpr ⟨1, by simp [URule.digits], rfl⟩))
    obtain ⟨A', a₀'⟩ := Option.ne_none_iff_exists'.mp
      (URule.finput_ne_none hΔ (mem_inputs.mpr ⟨0, by simp [URule.digits], rfl⟩))
    obtain ⟨B', b₁'⟩ := Option.ne_none_iff_exists'.mp
      (URule.finput_ne_none hΔ (mem_inputs.mpr ⟨1, by simp [URule.digits], rfl⟩))
    simp only [URule.fseq, a₀, b₁, a₀', b₁', Option.some.injEq, Formula.disj.injEq] at e
    simp only [URule.digits, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · rw [a₀, a₀', e.1]
    · rw [b₁, b₁', e.2]
  | ctr =>
    obtain ⟨A, a₂, a₃⟩ := fctr_seq_ne_none hΓ
    obtain ⟨A', a₂', a₃'⟩ := fctr_seq_ne_none hΔ
    rw [fctr_seq_eq a₂ a₃, fctr_seq_eq a₂' a₃'] at e
    simp only [URule.digits, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · rw [a₂, a₂', e]
    · rw [a₃, a₃', e]

/-- **The conclusion of the hole is determined by the conclusion of the whole tree.** -/
theorem plug_concl_cancel (C : Context) {a b : FPT} (ha : (C.plug a).WF) (hb : (C.plug b).WF)
    (e : (C.plug a).concl = (C.plug b).concl) : a.concl = b.concl := by
  induction C with
  | hole => exact e
  | mark x C ih => exact ih ha.1 hb.1 e
  | wk x A C ih =>
    apply ih ha.1 hb.1
    funext z
    by_cases zx : z = x
    · subst zx; rw [ha.2, hb.2]
    · simpa [Context.plug, FPT.concl, addRoot, zx] using congrFun e z
  | un r x C ih =>
    apply ih ha.1 hb.1
    funext z
    by_cases zx : z = x
    · subst zx; rw [ha.2.2, hb.2.2]
    by_cases hi : z ∈ r.digits.map (· :: x)
    · have ex := congrFun e x
      simp only [Context.plug, FPT.concl, unOp, ite_true] at ex
      obtain ⟨d, hd, rfl⟩ := mem_inputs.mp hi
      exact fseq_input_eq ha.2.1 hb.2.1 ex hd
    · simpa only [Context.plug, FPT.concl, unOp_of_ne _ _ zx hi] using congrFun e z
  | andL x C q ih =>
    apply ih ha.1 hb.1
    obtain ⟨-, -, a0, a1, ax, -, ad⟩ := ha
    obtain ⟨-, -, b0, b1, bx, -, bd⟩ := hb
    funext z
    by_cases zx : z = x
    · subst zx; rw [ax, bx]
    by_cases z0 : z = 0 :: x
    · subst z0
      have ex := congrFun e x
      obtain ⟨A, hA⟩ := Option.ne_none_iff_exists'.mp a0
      obtain ⟨A', hA'⟩ := Option.ne_none_iff_exists'.mp b0
      obtain ⟨B, hB⟩ := Option.ne_none_iff_exists'.mp a1
      simp only [Context.plug, FPT.concl, andOp_self, andSeq, andV, hA, hA', hB,
        Option.some.injEq, Formula.conj.injEq] at ex
      rw [hA, hA', ex.1]
    by_cases z1 : z = 1 :: x
    · subst z1; rw [(ad _).resolve_right a1, (bd _).resolve_right b1]
    have ez := congrFun e z
    simp only [Context.plug, FPT.concl, andOp_of_ne _ _ _ zx z0 z1] at ez
    cases hq : q.concl z with
    | none => simpa [hq] using ez
    | some _ =>
      rw [(ad z).resolve_right (by rw [hq]; simp), (bd z).resolve_right (by rw [hq]; simp)]
  | andR x p C ih =>
    apply ih ha.2.1 hb.2.1
    obtain ⟨-, -, a0, a1, -, ax, ad⟩ := ha
    obtain ⟨-, -, b0, b1, -, bx, bd⟩ := hb
    funext z
    by_cases zx : z = x
    · subst zx; rw [ax, bx]
    by_cases z1 : z = 1 :: x
    · subst z1
      have ex := congrFun e x
      obtain ⟨B, hB⟩ := Option.ne_none_iff_exists'.mp a1
      obtain ⟨B', hB'⟩ := Option.ne_none_iff_exists'.mp b1
      obtain ⟨A, hA⟩ := Option.ne_none_iff_exists'.mp a0
      simp only [Context.plug, FPT.concl, andOp_self, andSeq, andV, hA, hB, hB',
        Option.some.injEq, Formula.conj.injEq] at ex
      rw [hB, hB', ex.2]
    by_cases z0 : z = 0 :: x
    · subst z0; rw [(ad _).resolve_left a0, (bd _).resolve_left b0]
    have ez := congrFun e z
    simp only [Context.plug, FPT.concl, andOp_of_ne _ _ _ zx z0 z1] at ez
    cases hp : p.concl z with
    | none => simpa [hp] using ez
    | some _ =>
      rw [(ad z).resolve_left (by rw [hp]; simp), (bd z).resolve_left (by rw [hp]; simp)]
  | mixL C q ih =>
    apply ih ha.1 hb.1
    funext z
    have ez := congrFun e z
    simp only [Context.plug, FPT.concl, mixOp] at ez
    cases hq : q.concl z with
    | none => simpa [hq] using ez
    | some _ =>
      rw [(ha.2.2 z).resolve_right (by rw [hq]; simp),
        (hb.2.2 z).resolve_right (by rw [hq]; simp)]
  | mixR p C ih =>
    apply ih ha.2.1 hb.2.1
    funext z
    have ez := congrFun e z
    simp only [Context.plug, FPT.concl, mixOp] at ez
    cases hp : p.concl z with
    | none => simpa [hp] using ez
    | some _ =>
      rw [(ha.2.2 z).resolve_left (by rw [hp]; simp),
        (hb.2.2 z).resolve_left (by rw [hp]; simp)]

/-! ## Schemes -/

/-- **A sound ordinary move scheme** of `G5_LOCAL.md` §5.1, given by its legal
instances. See the module documentation for the reading of each field. -/
structure Scheme where
  /-- Legal parameter assignments (instantiations meeting the side conditions). -/
  Param : Type
  /-- The size bound. -/
  size : ℕ
  /-- The instantiated left frame. -/
  lhs : Param → OT
  /-- The instantiated right frame. -/
  rhs : Param → OT
  /-- Holes carrying a context variable. -/
  ctxVar : Param → ℕ → Prop
  /-- The number of explicit occurrences of each hole. -/
  explicit : Param → ℕ → ℕ
  /-- Fillings of the holes by derivations of instances of their sequents. -/
  Fills : Param → (ℕ → FPT) → Prop
  /-- `l` uses each hole exactly once, in place. -/
  lhs_inPlace : ∀ π, (lhs π).InPlace
  /-- At most `size` rule instances on the left. -/
  lhs_rules : ∀ π, (lhs π).rules ≤ size
  /-- At most `size` rule instances on the right. -/
  rhs_rules : ∀ π, (rhs π).rules ≤ size
  /-- At most `size` explicit occurrences per hole. -/
  explicit_le : ∀ π i, explicit π i ≤ size
  /-- `r` uses only holes of `l`. -/
  rhs_idx : ∀ π, ∀ i ∈ (rhs π).idx, i ∈ (lhs π).idx
  /-- Linearity: a hole with a context variable is used by `r`. -/
  linear : ∀ π, ∀ i ∈ (lhs π).idx, ctxVar π i → i ∈ (rhs π).idx
  /-- Without a context variable, a filling has only the explicit occurrences. -/
  width_fill : ∀ π θ, Fills π θ → ∀ i ∈ (lhs π).idx, ¬ ctxVar π i → (θ i).width ≤ explicit π i
  /-- Readdressing is transport along an injective map with incomparable images. -/
  transport_map : ∀ π θ, Fills π θ → ∀ i f, (i, some f) ∈ (rhs π).holes → TMap (θ i).concl f
  /-- Soundness: every application, in every mark-free context including the trivial
  one, has isomorphic combinatorial proofs. -/
  sound : ∀ π θ (C : Context), C.MarkFree → Fills π θ →
    FGood (C.plug ((lhs π).fill θ)) → FGood (C.plug ((rhs π).fill θ)) →
    (C.plug ((lhs π).fill θ)).concl = (C.plug ((rhs π).fill θ)).concl →
    Iso (C.plug ((lhs π).fill θ)) (C.plug ((rhs π).fill θ))

/-- **An application of a scheme**: a pair `C[l(θ)]`, `C[r(θ)]` of good derivations of the
same sequent, for a legal instance and filling, in any context. -/
def Scheme.Step (S : Scheme) (σ σ' : FPT) : Prop :=
  ∃ (π : S.Param) (θ : ℕ → FPT) (C : Context), S.Fills π θ ∧
    σ = C.plug ((S.lhs π).fill θ) ∧ σ' = C.plug ((S.rhs π).fill θ) ∧
    FGood σ ∧ FGood σ' ∧ σ.concl = σ'.concl

/-- **Legal scheme instances are bounded replacements**, with `Iso` in (S3) obtained from
soundness in the trivial context. -/
theorem Scheme.Step.brepIso {S : Scheme} {σ σ' : FPT} (st : S.Step σ σ') (m : σ.MarkFree)
    (m' : σ'.MarkFree) : BRepIso S.size σ σ' := by
  obtain ⟨π, θ, C, fills, rfl, rfl, g, g', c⟩ := st
  have ga : FGood ((S.lhs π).fill θ) := Context.good g
  have gb : FGood ((S.rhs π).fill θ) := Context.good g'
  have mL := (Context.markFree_plug.mp m).2
  refine ⟨C, S.lhs π, S.rhs π, θ, rfl, rfl, m, m', S.lhs_inPlace π, S.lhs_rules π,
    S.rhs_rules π, ?_, S.rhs_idx π, ?_, ga, gb, plug_concl_cancel C g.1 g'.1 c, ?_⟩
  · intro i hi
    by_cases cv : S.ctxVar π i
    · exact .inl (S.linear π i hi cv)
    · exact .inr ((S.width_fill π θ fills i hi cv).trans (S.explicit_le π i))
  · intro i f hf
    have hi : i ∈ (S.lhs π).idx := S.rhs_idx π i (List.mem_map.mpr ⟨_, hf, rfl⟩)
    obtain ⟨gi, mi⟩ := OT.InPlace.good (S.lhs_inPlace π) ga mL hi
    exact ⟨gi, mi, S.transport_map π θ fills i f hf⟩
  · exact S.sound π θ .hole trivial fills ga gb (plug_concl_cancel C g.1 g'.1 c)

/-! ## The generators -/

/-- The 24 rotation families, E, binary D and O1–O5, in mark-free contexts. -/
inductive GenMove : FPT → FPT → Prop
  | rot {l r : FPT} (C : Context) : Rotation l r → C.MarkFree → l.MarkFree →
      GenMove (C.plug l) (C.plug r)
  | eConj {p q : Addr} {A B : Formula} (C : Context) : FGood (.ident p q (.conj A B)) →
      C.MarkFree → GenMove (C.plug (.ident p q (.conj A B)))
        (C.plug (.un .or₂ q (.and p (idt (0::p) (0::q) A) (idt (1::p) (1::q) B))))
  | eDisj {p q : Addr} {A B : Formula} (C : Context) : FGood (.ident p q (.disj A B)) →
      C.MarkFree → GenMove (C.plug (.ident p q (.disj A B)))
        (C.plug (.un .or₂ p (.and q (idt (0::p) (0::q) A) (idt (1::p) (1::q) B))))
  | d {x : Addr} {ρ : FPT} (C : Context) :
      FGood (.un .ctr x (.un .or₂ (2::x) (.un .or₂ (3::x) ρ))) → C.MarkFree → ρ.MarkFree →
      GenMove (C.plug (.un .ctr x (.un .or₂ (2::x) (.un .or₂ (3::x) ρ))))
        (C.plug (.un .or₂ x (.un .ctr (0::x) (.un .ctr (1::x) (ρ.readdress (dMap x))))))
  | garbage {l r : FPT} (C : Context) : Garbage l r → FGood l → C.MarkFree → l.MarkFree →
      GenMove (C.plug l) (C.plug r)

/-- Each generator is a size-four bounded replacement in one direction. -/
theorem GenMove.brep {σ σ' : FPT} (g : GenMove σ σ') : BRep 4 σ σ' ∨ BRep 4 σ' σ := by
  cases g with
  | rot C m mC ml => exact .inl (Rotation.brep m C mC ml)
  | eConj C h mC => exact .inl (brep_eConj h C mC)
  | eDisj C h mC => exact .inl (brep_eDisj h C mC)
  | d C h mC mρ => exact .inl (brep_d h C mC mρ)
  | garbage C g h mC ml => exact g.brep_either h C mC ml

/-- The moves: applications of the schemes of `𝓜` and the generators. -/
def SchemeMove (𝓜 : List Scheme) (σ σ' : FPT) : Prop :=
  (∃ S ∈ 𝓜, S.Step σ σ') ∨ GenMove σ σ'

/-- Every move between mark-free derivations is a bounded replacement with `Iso` in (S3),
in one direction, once `s` bounds the sizes and `4 ≤ s`. -/
theorem SchemeMove.brepIso {𝓜 : List Scheme} (h4 : 4 ≤ s) (hsz : ∀ S ∈ 𝓜, S.size ≤ s)
    {σ σ' : FPT} (m : σ.MarkFree) (m' : σ'.MarkFree) (st : SchemeMove 𝓜 σ σ') :
    BRepIso s σ σ' ∨ BRepIso s σ' σ := by
  rcases st with ⟨S, hS, st⟩ | g
  · exact .inl (BRepBy.mono (st.brepIso m m') (hsz S hS))
  · exact (g.brep).imp (fun b => (b.mono h4).toIso) (fun b => (b.mono h4).toIso)

/-- **Theorem N_DE.** Let `𝓜` be a finite family of sound ordinary schemes and `s ≥ 4` a
common bound on their sizes. Then `π^Y_s` and `gc(π^Y_s)` have isomorphic combinatorial
proofs, but no chain of moves from `𝓜`, the 24 rotation families, E, binary D and O1–O5,
in either direction and in any context, joins them through derivations of `Σ^Y_s`. -/
theorem theoremNDE_finite (𝓜 : List Scheme) (h4 : 4 ≤ s) (hsz : ∀ S ∈ 𝓜, S.size ≤ s) :
    HubIso (piY s) (gc (piY s)) ∧
      ¬ MixFree.PathIn (fun σ => FProves σ (SigmaY s) ∧ σ.MarkFree)
          (SchemeMove 𝓜) (piY s) (gc (piY s)) :=
  ⟨piY_hubIso s, no_path_of (by omega) fun ha hb e => SchemeMove.brepIso h4 hsz ha.2 hb.2 e⟩

/-- The bound `max 4 (sizes of 𝓜)`. -/
def schemeBound (𝓜 : List Scheme) : ℕ := 𝓜.foldr (fun S m => max S.size m) 4

lemma four_le_schemeBound (𝓜 : List Scheme) : 4 ≤ schemeBound 𝓜 := by
  induction 𝓜 with
  | nil => exact le_rfl
  | cons S 𝓜 ih => exact ih.trans (le_max_right _ _)

lemma size_le_schemeBound {𝓜 : List Scheme} {S : Scheme} (h : S ∈ 𝓜) : S.size ≤ schemeBound 𝓜 := by
  induction 𝓜 with
  | nil => cases h
  | cons S' 𝓜 ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

/-- **No finite local presentation.** For every finite family of sound ordinary schemes
there are two ordinary derivations of one sequent with isomorphic combinatorial proofs,
in the sense of `HubIso`, of excision equivalence and of the fixed-target Annals, that no
chain of moves joins. -/
theorem theoremNDE_exists (𝓜 : List Scheme) :
    ∃ (Γ : ASeq) (σ σ' : FPT) (h : FProves σ Γ) (h' : FProves σ' Γ) (o : σ.Ordinary)
      (o' : σ'.Ordinary), HubIso σ σ' ∧ ExcEqF σ σ' ∧
        (toCombinatorialProof h o).toData.Iso (toCombinatorialProof h' o').toData ∧
        ¬ MixFree.PathIn (fun t => FProves t Γ ∧ t.MarkFree) (SchemeMove 𝓜) σ σ' := by
  let s := schemeBound 𝓜
  exact ⟨SigmaY s, piY s, gc (piY s), piY_proves s, gc_piY_proves s, piY_ordinary s,
    gc_piY_ordinary s, piY_hubIso s, piY_excEqF s, piY_annalsIso s,
    (theoremNDE_finite 𝓜 (four_le_schemeBound 𝓜) fun _ h => size_le_schemeBound h).2⟩

end PWS.LKStar.Weak.Full
