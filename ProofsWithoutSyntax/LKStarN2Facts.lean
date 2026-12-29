import ProofsWithoutSyntax.LKStarN2Family

/-! # G5n2, milestone 2: facts A–C

`G5_OBSTRUCTION.md` §3, facts (A)–(C), for arbitrary derivations of `Σ^Y_s` and all of
their subderivations.

* `RootSub t p`: every root formula of `p` is a subformula of a root formula of `t`.
  It holds for every subderivation of a well-formed tree (`rootSub_plug`).
* `Inh Γ t`: every root formula of `t` is a subformula of a formula of `Γ`. Every
  subderivation of a derivation of `Γ` satisfies it (`inh_of_plug`). All facts below
  are derived from `Inh (SigmaY s)`.
* **(A)** `atomic_of_inh`, `factA`: no compound identity.
* **(B)** `factB`: a root carrying a negative leaf is that negative literal.
  `partner_literal`: the partner of a token over a positive leaf lies over a literal root.
  `live_of_clique`: Lemma Λ applies, so the wires of such a clique are live.
  `width_of_clq`: a derivation that carries a full `Y` clique somewhere has at least
  `s + 1` conclusion occurrences.
* **(C)** `factC`: in a root formula, every strict prefix of a path of length at most `s`
  to `Y` is a disjunction. `factC_conj`: a conjunction above `Y` needs `s + 1` levels.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Full

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Graph

variable {ι : Type} {t p q : FPT} {x y z : Addr} {A B F G : Formula} {r : URule} {s : ℕ}

/-! ## Subformulas of the conclusion -/

/-- Every root formula of `p` is a subformula of a root formula of `t`. -/
def RootSub (t p : FPT) : Prop :=
  ∀ z G, p.concl z = some G → ∃ z' X c, t.concl z' = some X ∧ X.sub c = some G

lemma RootSub.refl (t : FPT) : RootSub t t := fun z G h => ⟨z, G, [], h, Formula.sub_nil G⟩

lemma RootSub.trans {u : FPT} (a : RootSub t p) (b : RootSub p u) : RootSub t u := by
  intro z G h
  obtain ⟨z', X, c, h', e⟩ := b z G h
  obtain ⟨z'', X', c', h'', e'⟩ := a z' X h'
  exact ⟨z'', X', c' ++ c, h'', by rw [Formula.sub_append e']; exact e⟩

lemma rootSub_un (h : (FPT.un r x t).WF) : RootSub (.un r x t) t := by
  intro z G hz
  have hx : (FPT.un r x t).concl x = r.fseq x t.concl := by simp [FPT.concl, unOp]
  by_cases hi : z ∈ r.digits.map (· :: x)
  · obtain ⟨d, hd, rfl⟩ := mem_inputs.mp hi
    refine ⟨x, ?_⟩
    cases r with
    | or₀ B =>
      simp only [URule.digits, List.mem_singleton] at hd; subst hd
      exact ⟨.disj G B, [false], by simp [hx, URule.fseq, hz], Formula.sub_nil G⟩
    | or₁ A =>
      simp only [URule.digits, List.mem_singleton] at hd; subst hd
      exact ⟨.disj A G, [true], by simp [hx, URule.fseq, hz], Formula.sub_nil G⟩
    | or₂ =>
      obtain ⟨A, a₀⟩ := Option.ne_none_iff_exists'.mp
        (URule.finput_ne_none h.2.1 (mem_inputs.mpr ⟨0, by simp [URule.digits], rfl⟩))
      obtain ⟨B, b₁⟩ := Option.ne_none_iff_exists'.mp
        (URule.finput_ne_none h.2.1 (mem_inputs.mpr ⟨1, by simp [URule.digits], rfl⟩))
      have e : (FPT.un .or₂ x t).concl x = some (.disj A B) := by
        simp [hx, URule.fseq, a₀, b₁]
      simp only [URule.digits, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · rw [a₀] at hz; cases hz; exact ⟨_, [false], e, Formula.sub_nil _⟩
      · rw [b₁] at hz; cases hz; exact ⟨_, [true], e, Formula.sub_nil _⟩
    | ctr =>
      obtain ⟨A, a₂, a₃⟩ := fctr_seq_ne_none h.2.1
      have e : (FPT.un .ctr x t).concl x = some A := by rw [hx]; exact fctr_seq_eq a₂ a₃
      simp only [URule.digits, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · rw [a₂] at hz; cases hz; exact ⟨_, [], e, Formula.sub_nil _⟩
      · rw [a₃] at hz; cases hz; exact ⟨_, [], e, Formula.sub_nil _⟩
  · have zx : z ≠ x := by rintro rfl; rw [h.2.2] at hz; cases hz
    exact ⟨z, G, [], by simp only [FPT.concl]; rw [unOp_of_ne _ _ zx hi, hz], Formula.sub_nil G⟩

lemma rootSub_wk (h : (FPT.wk x A t).WF) : RootSub (.wk x A t) t := by
  intro z G hz
  have zx : z ≠ x := by rintro rfl; rw [h.2] at hz; cases hz
  exact ⟨z, G, [], by simp [FPT.concl, addRoot, zx, hz], Formula.sub_nil G⟩

lemma rootSub_mark : RootSub (.mark x t) t := RootSub.refl t

lemma rootSub_andL (h : (FPT.and x p q).WF) : RootSub (.and x p q) p := by
  obtain ⟨-, -, -, h1, hxp, -, hd⟩ := h
  intro z G hz
  by_cases e : z = 0 :: x
  · subst e
    obtain ⟨B, hB⟩ := Option.ne_none_iff_exists'.mp h1
    exact ⟨x, .conj G B, [false], by simp [FPT.concl, andSeq, andV, hz, hB], Formula.sub_nil G⟩
  have zx : z ≠ x := by rintro rfl; rw [hxp] at hz; cases hz
  have z1 : z ≠ 1 :: x := by
    rintro rfl; rw [(hd _).resolve_right h1] at hz; cases hz
  exact ⟨z, G, [], by simp only [FPT.concl]; rw [andOp_of_ne _ _ _ zx e z1, hz]; rfl,
    Formula.sub_nil G⟩

lemma rootSub_andR (h : (FPT.and x p q).WF) : RootSub (.and x p q) q := by
  obtain ⟨-, -, h0, -, -, hxq, hd⟩ := h
  intro z G hz
  by_cases e : z = 1 :: x
  · subst e
    obtain ⟨A, hA⟩ := Option.ne_none_iff_exists'.mp h0
    exact ⟨x, .conj A G, [true], by simp [FPT.concl, andSeq, andV, hz, hA], Formula.sub_nil G⟩
  have zx : z ≠ x := by rintro rfl; rw [hxq] at hz; cases hz
  have z0 : z ≠ 0 :: x := by
    rintro rfl; rw [(hd _).resolve_left h0] at hz; cases hz
  have pz : p.concl z = none := (hd z).resolve_right (by rw [hz]; simp)
  exact ⟨z, G, [], by simp only [FPT.concl]; rw [andOp_of_ne _ _ _ zx z0 e, pz, hz]; rfl,
    Formula.sub_nil G⟩

lemma rootSub_mixL : RootSub (.mix p q) p := by
  intro z G hz
  exact ⟨z, G, [], by simp [FPT.concl, mixOp, hz], Formula.sub_nil G⟩

lemma rootSub_mixR (h : (FPT.mix p q).WF) : RootSub (.mix p q) q := by
  intro z G hz
  have pz : p.concl z = none := (h.2.2 z).resolve_right (by rw [hz]; simp)
  exact ⟨z, G, [], by simp [FPT.concl, mixOp, hz, pz], Formula.sub_nil G⟩

/-- Every subderivation's roots are subformulas of the roots of the whole tree. -/
theorem rootSub_plug (C : Context) (h : (C.plug p).WF) : RootSub (C.plug p) p := by
  induction C with
  | hole => exact RootSub.refl _
  | wk x A C ih => exact (rootSub_wk h).trans (ih h.1)
  | un r x C ih => exact (rootSub_un h).trans (ih h.1)
  | mark x C ih => exact rootSub_mark.trans (ih h.1)
  | andL x C q ih => exact (rootSub_andL h).trans (ih h.1)
  | andR x q C ih => exact (rootSub_andR h).trans (ih h.2.1)
  | mixL C q ih => exact rootSub_mixL.trans (ih h.1)
  | mixR q C ih => exact (rootSub_mixR h).trans (ih h.2.1)

/-- A subformula of a formula of `Γ`. -/
def SubOf (Γ : ASeq) (G : Formula) : Prop := ∃ w H c, Γ w = some H ∧ H.sub c = some G

/-- Every root formula of `t` is a subformula of a formula of `Γ`. -/
def Inh (Γ : ASeq) (t : FPT) : Prop := ∀ z G, t.concl z = some G → SubOf Γ G

lemma Inh.sub {Γ : ASeq} (hi : Inh Γ t) (h : RootSub t p) : Inh Γ p := by
  intro z G hz
  obtain ⟨z', X, c, h', e⟩ := h z G hz
  obtain ⟨w, H, c', hw, e'⟩ := hi z' X h'
  exact ⟨w, H, c' ++ c, hw, by rw [Formula.sub_append e']; exact e⟩

lemma inh_of_proves {Γ : ASeq} (h : FProves t Γ) : Inh Γ t :=
  fun z G hz => ⟨z, G, [], by rw [← h.2.1]; exact hz, Formula.sub_nil G⟩

/-- **Every subderivation of a derivation of `Γ` has its roots among the subformulas
of `Γ`.** -/
theorem inh_of_plug {Γ : ASeq} (C : Context) (h : FProves (C.plug p) Γ) : Inh Γ p :=
  (inh_of_proves h).sub (rootSub_plug C h.1)

/-! ## The subformulas of `Σ^Y_s` -/

lemma Xchain_pos {c k : ℕ} {Y : Formula} (hY : Y.Pos) : (Xchain c k Y).Pos := by
  induction k generalizing c with
  | zero => exact hY
  | succ k ih =>
    intro l n b h
    cases l with
    | nil => cases h
    | cons d l =>
      cases d
      · exact (Formula.lit.inj (Formula.sub_lit h).2).2
      · exact ih l n b h

lemma Bform_pos (s : ℕ) : (Bform s).Pos := Xchain_pos (Yform_pos s)

lemma eB_pos (s : ℕ) : (Formula.conj (.lit 1 false) (Bform s)).Pos := by
  intro l n b h
  cases l with
  | nil => cases h
  | cons d l =>
    cases d
    · exact (Formula.lit.inj (Formula.sub_lit h).2).2
    · exact Bform_pos s l n b h

/-- Subformulas of `Σ^Y_s` are literals or have only positive leaves. -/
theorem sigma_sub (h : SubOf (SigmaY s) G) : (∃ n b, G = .lit n b) ∨ G.Pos := by
  obtain ⟨w, H, c, hw, e⟩ := h
  rcases sigmaY_cases hw with ⟨-, rfl⟩ | ⟨m, b, rfl⟩
  · exact .inr ((eB_pos s).sub e)
  · exact .inl ⟨m, b, (Formula.sub_lit e).2⟩

/-- **Fact (A)** for every subderivation. -/
theorem atomic_of_inh (h : t.WF) (hi : Inh (SigmaY s) t) : t.Atomic := by
  induction t with
  | ax => trivial
  | star => trivial
  | ident a b A =>
    obtain ⟨hc, ne⟩ := h
    have ha : (FPT.ident a b A).concl a = some A := by simp [FPT.concl, axOp]
    have hb : (FPT.ident a b A).concl b = some A.dual := by simp [FPT.concl, axOp, Ne.symm ne]
    have nl : ∀ {D : Formula}, Compound D → ∀ n s, D ≠ .lit n s := by
      intro D hD n s e; subst e; exact hD
    have hcd : Compound A.dual := by cases A <;> simp_all [Compound, Formula.dual]
    rcases sigma_sub (hi a A ha) with ⟨n, s, e⟩ | pa
    · exact absurd e (nl hc n s)
    rcases sigma_sub (hi b _ hb) with ⟨n, s, e⟩ | pb
    · exact absurd e (nl hcd n s)
    exact Formula.not_pos_dual A ⟨pa, pb⟩
  | un r x t ih => exact ih h.1 (hi.sub (rootSub_un h))
  | wk x A t ih => exact ih h.1 (hi.sub (rootSub_wk h))
  | mark x t ih => exact ih h.1 (hi.sub rootSub_mark)
  | and x p q ip iq => exact ⟨ip h.1 (hi.sub (rootSub_andL h)), iq h.2.1 (hi.sub (rootSub_andR h))⟩
  | mix p q ip iq => exact ⟨ip h.1 (hi.sub rootSub_mixL), iq h.2.1 (hi.sub (rootSub_mixR h))⟩

/-- **Fact (A).** Every derivation of `Σ^Y_s` has only atomic axioms. -/
theorem factA {σ : FPT} (h : FProves σ (SigmaY s)) : σ.Atomic :=
  atomic_of_inh h.1 (inh_of_proves h)

/-- **Fact (B).** A root formula with a negative leaf is that negative literal: negative
literals occur in `Σ^Y_s` only as roots. -/
theorem factB (hi : Inh (SigmaY s) t) (hz : t.concl z = some G) {l : Path} {n : ℕ}
    (hl : G.sub l = some (.lit n true)) : G = .lit n true := by
  rcases sigma_sub (hi z G hz) with ⟨m, b, rfl⟩ | hp
  · exact (Formula.sub_lit hl).2.symm
  · exact absurd (hp l n true hl) (by simp)

/-! ## Fact (C) -/

lemma Xchain_sub_Y {c k : ℕ} {Y : Formula} (hY : ∃ D E, Y = .conj D E) {l : Path}
    (h : (Xchain c k Y).sub l = some Y) : l = List.replicate k true := by
  induction k generalizing c l with
  | zero => exact Formula.sub_self h
  | succ k ih =>
    obtain ⟨D, E, rfl⟩ := hY
    cases l with
    | nil => cases h
    | cons d l =>
      cases d
      · cases (Formula.sub_lit h).2
      · rw [ih h]; rfl

lemma Xchain_sub_rep {c k j : ℕ} {Y : Formula} (hj : j < k) :
    ∃ D E, (Xchain c k Y).sub (List.replicate j true) = some (.disj D E) := by
  induction j generalizing c k with
  | zero =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact ⟨_, _, rfl⟩
  | succ j ih =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact ih (c := c + 1) (k := k) (by omega)

lemma Yform_conj (hs : 2 ≤ s) : ∃ D E, Yform s = .conj D E := (Yform_pureConj hs).1

lemma Yform_eq (hs : 2 ≤ s) : Yform s = .conj (.lit (s + 2) false) (Ychain (s + 3) (s - 2)) := by
  obtain ⟨k, hk⟩ : ∃ k, s = k + 2 := ⟨s - 2, by omega⟩
  subst hk
  rfl

/-- The only occurrence of `Y` in `Σ^Y_s`. -/
theorem sigma_Y (hs : 2 ≤ s) {w : Addr} {H : Formula} (hw : SigmaY s w = some H) {l : Path}
    (h : H.sub l = some (Yform s)) :
    H = .conj (.lit 1 false) (Bform s) ∧ l = List.replicate (s + 1) true := by
  rcases sigmaY_cases hw with ⟨-, rfl⟩ | ⟨m, b, rfl⟩
  · refine ⟨rfl, ?_⟩
    cases l with
    | nil =>
      exfalso
      rw [Formula.sub_nil, Yform_eq hs] at h
      simp only [Option.some.injEq, Formula.conj.injEq, Formula.lit.injEq] at h
      omega
    | cons d l =>
      cases d
      · obtain ⟨D, E, e⟩ := Yform_conj hs
        rw [e] at h; cases (Formula.sub_lit h).2
      · rw [Xchain_sub_Y (Yform_conj hs) h]; rfl
  · obtain ⟨D, E, e⟩ := Yform_conj hs
    rw [e] at h; cases (Formula.sub_lit h).2

/-- **Fact (C).** In a root formula of a subderivation, every strict prefix of a path of
length at most `s` that leads to `Y` is a disjunction. -/
theorem factC (hs : 2 ≤ s) (hi : Inh (SigmaY s) t) (hz : t.concl z = some G) {c : Path}
    (hY : G.sub c = some (Yform s)) (hc : c.length ≤ s) :
    ∀ (c₁ : Path) (b : Bool) (c₂ : Path), c₁ ++ b :: c₂ = c →
      ∃ D E, G.sub c₁ = some (.disj D E) := by
  intro c₁ b c₂ e
  obtain ⟨w, H, c₀, hw, hc₀⟩ := hi z G hz
  have hH : H.sub (c₀ ++ c) = some (Yform s) := by rw [Formula.sub_append hc₀]; exact hY
  obtain ⟨rfl, hl⟩ := sigma_Y hs hw hH
  have len : (c₀ ++ c).length = s + 1 := by rw [hl]; simp
  have all : ∀ x ∈ c₀ ++ c₁, x = true := by
    intro x hx
    have : x ∈ c₀ ++ c := by
      rw [← e]; simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto
    rw [hl] at this
    exact List.eq_of_mem_replicate this
  have rep : c₀ ++ c₁ = List.replicate (c₀ ++ c₁).length true := List.eq_replicate_iff.mpr ⟨rfl, all⟩
  have l1 : 1 ≤ c₀.length := by
    have := congrArg List.length e; simp at this len; omega
  have l2 : (c₀ ++ c₁).length ≤ s := by
    have := congrArg List.length e; simp at this len ⊢; omega
  rw [← Formula.sub_append hc₀, rep]
  obtain ⟨j, hj⟩ : ∃ j, (c₀ ++ c₁).length = j + 1 := ⟨(c₀ ++ c₁).length - 1, by simp; omega⟩
  rw [hj, List.replicate_succ]
  exact Xchain_sub_rep (by omega)

/-- **Fact (C), counting form.** If a strict prefix of the path to `Y` in a root formula of
a subderivation is a conjunction, the path has length at least `s + 1`: by Lemma T, at
least `s + 1` connective introductions lie on the trace. -/
theorem factC_conj (hs : 2 ≤ s) (hi : Inh (SigmaY s) t) (hz : t.concl z = some G) {c : Path}
    (hY : G.sub c = some (Yform s)) {c₁ : Path} {b : Bool} {c₂ : Path} (e : c₁ ++ b :: c₂ = c)
    {D E : Formula} (hc : G.sub c₁ = some (.conj D E)) : s + 1 ≤ c.length := by
  by_contra n
  obtain ⟨D', E', h⟩ := factC hs hi hz hY (by omega) c₁ b c₂ e
  rw [hc] at h; cases h

/-! ## Fact (B): partners and liveness -/

/-- **Partners of positive tokens lie over literal roots.** -/
theorem partner_literal (h : FGood t) (hi : Inh (SigmaY s) t) {z : Addr} {A : Formula}
    {g : Graph t.Wire} (hz : t.concl z = some A) (hg : Ilax t z = some g) {u : Token t.Wire}
    {l : Path} (m : (u, l) ∈ g.vertices) (pos : ∃ n, A.sub l = some (.lit n false)) :
    ∃ z' n b g', t.concl z' = some (.lit n b) ∧ Ilax t z' = some g' ∧
      (u.1, !u.2) ∈ g'.support := by
  obtain ⟨n, hn⟩ := pos
  have r := record_sub h Function.injective_id hz hg (w := u.1) (b := u.2) m
  rw [hn] at r
  obtain ⟨-, hb⟩ := Formula.lit.inj (Option.some.inj r)
  obtain ⟨z', hz'⟩ := end_exists h.1 _root_.id u.1 true
  cases eg : lax t _root_.id z' with
  | none => simp [endsAt, eg] at hz'
  | some g' =>
    rw [endsAt_of_some eg] at hz'
    obtain ⟨l', m'⟩ := mem_support.mp hz'
    obtain ⟨A', hA'⟩ := Option.ne_none_iff_exists'.mp
      (fun e => by rw [(lax_none h.1).mpr e] at eg; cases eg)
    have r' := record_sub h Function.injective_id hA' eg (w := u.1) (b := true) m'
    refine ⟨z', t.atom u.1, true, g', by rw [hA', factB hi hA' r'], eg, ?_⟩
    rw [← hb]
    exact hz'

/-- **Lemma Λ for cliques over positive formulas.** In a subderivation of a derivation of
`Σ^Y_s`, a full clique over a positive subformula whose proper ancestors in the root
formula are disjunctions consists of live wires. -/
theorem live_of_clique (h : FGood t) (hi : Inh (SigmaY s) t) {z : Addr} {A F : Formula}
    {c : Path} {g : Graph t.Wire} {K : Set (Token t.Wire)}
    (hz : t.concl z = some A) (hg : Ilax t z = some g) (hs : A.sub c = some F) (pos : F.Pos)
    (anc : ∀ (c₁ : Path) (b : Bool) (c₂ : Path), c₁ ++ b :: c₂ = c →
      ∃ D E, A.sub c₁ = some (.disj D E))
    (k : FullClique g F c K) : ∀ u ∈ K, u.1 ∈ LiveWires t := by
  refine lemmaΛ_ilax h hz hg hs anc k fun u hu => ?_
  obtain ⟨l, hl, m⟩ := k.2.1 u hu
  obtain ⟨n, b, e⟩ := Formula.leafPath_iff.mp hl
  have hb := pos l n b e
  subst hb
  exact partner_literal h hi hz hg m ⟨n, by rw [Formula.sub_append hs]; exact e⟩

/-! ## The width of a derivation carrying the clique -/

lemma atom_holeLab (C : Context) (f : (C.plug p).Wire → ι) (name : ι → ℕ)
    (hn : ∀ w, name (f w) = (C.plug p).atom w) (w : p.Wire) : name (C.holeLab f w) = p.atom w := by
  induction C with
  | hole => exact hn w
  | wk _ _ C ih | un _ _ C ih | mark _ C ih => exact ih f hn
  | andL _ C _ ih | mixL C _ ih => exact ih (f ∘ Sum.inl) (fun w => hn (Sum.inl w))
  | andR _ _ C ih | mixR _ C ih => exact ih (f ∘ Sum.inr) (fun w => hn (Sum.inr w))

/-- The negative end of a wire of atom `n` lies at a root carrying `¬n` alone. -/
lemma negative_end (h : FGood t) (hi : Inh (SigmaY s) t) (w : t.Wire) :
    ∃ z, t.concl z = some (.lit (t.atom w) true) := by
  obtain ⟨z', hz'⟩ := end_exists h.1 _root_.id w true
  cases eg : lax t _root_.id z' with
  | none => simp [endsAt, eg] at hz'
  | some g' =>
    rw [endsAt_of_some eg] at hz'
    obtain ⟨l', m'⟩ := mem_support.mp hz'
    obtain ⟨A', hA'⟩ := Option.ne_none_iff_exists'.mp
      (fun e => by rw [(lax_none h.1).mpr e] at eg; cases eg)
    have r' := record_sub h Function.injective_id hA' eg (w := w) (b := true) m'
    exact ⟨z', by rw [hA', factB hi hA' r']⟩

/-- The positive end of a wire lies at a root that is not a negative literal. -/
lemma positive_end (h : FGood t) (w : t.Wire) :
    ∃ z A, t.concl z = some A ∧ ∀ n, A ≠ .lit n true := by
  obtain ⟨z', hz'⟩ := end_exists h.1 _root_.id w false
  cases eg : lax t _root_.id z' with
  | none => simp [endsAt, eg] at hz'
  | some g' =>
    rw [endsAt_of_some eg] at hz'
    obtain ⟨l', m'⟩ := mem_support.mp hz'
    obtain ⟨A', hA'⟩ := Option.ne_none_iff_exists'.mp
      (fun e => by rw [(lax_none h.1).mpr e] at eg; cases eg)
    have r' := record_sub h Function.injective_id hA' eg (w := w) (b := false) m'
    refine ⟨z', A', hA', fun n e => ?_⟩
    subst e
    cases (Formula.sub_lit r').2

/-- **Width.** A subderivation of a derivation of `Σ^Y_s` that carries a full `Y` clique has
at least `s + 1` conclusion occurrences: the `s` negative literals of the partners, by (B),
and the root of the positive ends. -/
theorem width_of_clq (hs : 1 ≤ s) (h : FGood t) (hi : Inh (SigmaY s) t) (hc : Clq s t) :
    s + 1 ≤ t.width := by
  obtain ⟨D, p, x, g, K, rfl, hx, hg, k⟩ := hc
  have hp : FGood p := Context.good h
  -- each atom `y_i` labels a wire of `p`
  have tok : ∀ i, 1 ≤ i → i ≤ s → ∃ w : p.Wire, p.atom w = s + 1 + i := by
    intro i h1 h2
    obtain ⟨l, hl⟩ := Yform_leaf h1 h2
    obtain ⟨u, -, m⟩ := k.1 l (Formula.leafPath_iff.mpr ⟨_, _, hl⟩)
    have r := record_sub hp Function.injective_id hx hg (w := u.1) (b := u.2) m
    rw [List.nil_append, hl] at r
    exact ⟨u.1, (Formula.lit.inj (Option.some.inj r)).1.symm⟩
  have atom : ∀ w : p.Wire, (D.plug p).atom (D.holeLab _root_.id w) = p.atom w :=
    atom_holeLab D _root_.id _ (fun _ => rfl)
  have neg : ∀ i, 1 ≤ i → i ≤ s → ∃ z, (D.plug p).concl z = some (.lit (s + 1 + i) true) := by
    intro i h1 h2
    obtain ⟨w, hw⟩ := tok i h1 h2
    obtain ⟨z, hz⟩ := negative_end h hi (D.holeLab _root_.id w)
    exact ⟨z, by rw [hz, atom, hw]⟩
  obtain ⟨w₁, -⟩ := tok 1 le_rfl (by omega)
  obtain ⟨z₀, A₀, hz₀, n₀⟩ := positive_end h (D.holeLab _root_.id w₁)
  let Z := (candidates (D.plug p)).filter (fun z => (D.plug p).concl z ≠ none)
  let V : Finset (Option Formula) :=
    insert (some A₀) ((Finset.range s).image (fun m => some (Formula.lit (s + 2 + m) true)))
  have sub : V ⊆ Z.image (D.plug p).concl := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact Finset.mem_image.mpr ⟨z₀, Finset.mem_filter.mpr
        ⟨covered (by rw [hz₀]; simp), by rw [hz₀]; simp⟩, hz₀⟩
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨z, hz⟩ := neg (m + 1) (by omega) (by simp at hm; omega)
      refine Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr
        ⟨covered (by rw [hz]; simp), by rw [hz]; simp⟩, ?_⟩
      rw [hz, show s + 1 + (m + 1) = s + 2 + m by omega]
  have card : V.card = s + 1 := by
    rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ (fun a b e => by
      simpa using e), Finset.card_range]
    intro m
    obtain ⟨j, -, e⟩ := Finset.mem_image.mp m
    exact n₀ _ (Option.some.inj e).symm
  calc s + 1 = V.card := card.symm
    _ ≤ (Z.image (D.plug p).concl).card := Finset.card_le_card sub
    _ ≤ Z.card := Finset.card_image_le
    _ = (D.plug p).width := rfl

end PWS.LKStar.Weak.Full
