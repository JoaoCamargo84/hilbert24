import ProofsWithoutSyntax.LKStarUnitRawCollect

/-! # Raw address exchange with units: completeness in the full calculus

`RawRoot` has six patterns: the exchange of two addresses under two dead conjunctions, the deletion
of a dead conjunct of width two or one, the removal of a conjunction with one dead and one weakened
premise, and the two units of Mix. `RawMove` adds the permutations, the expansions of identities,
binary distribution and O1–O4. O5 is not needed.

`raw_complete` has a bit `b`. For `b = true` the endpoints and all proofs on the path are Mix-free.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Weak.Full

open PWS.LKStar.Units.UnitFree (formula)
open PWS.LKStar.Units PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm
open PWS.LKStar.Units.Structural.MixFree
open PWS.LKStar.MixFree (PathIn)

variable {p q t u : FPT} {x y z a b : Addr} {A B : Formula} {Γ : ASeq}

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

lemma markFree_plug {C : Context} : (C.plug t).MarkFree ↔ C.MarkFree ∧ t.MarkFree := by
  induction C <;> simp_all [Context.plug, Context.MarkFree, FPT.MarkFree] <;> tauto

lemma ordinary_markFree {t : FPT} (o : t.Ordinary) : t.MarkFree := by
  induction t <;> simp_all [FPT.Ordinary, FPT.MarkFree]

/-! ## The generators -/

/-- The generators of `GenMove` without O5. -/
inductive Local : FPT → FPT → Prop where
  | rot {l r : FPT} : Rotation l r → Local l r
  | eTop {p q : Addr} : Local (.ident p q .top) (.wk q .bot (.one p))
  | eBot {p q : Addr} : Local (.ident p q .bot) (.wk p .bot (.one q))
  | eConj {p q : Addr} {A B : Formula} : Local (.ident p q (.conj A B))
      (.un .or₂ q (.and p (idt (0::p) (0::q) A) (idt (1::p) (1::q) B)))
  | eDisj {p q : Addr} {A B : Formula} : Local (.ident p q (.disj A B))
      (.un .or₂ p (.and q (idt (0::p) (0::q) A) (idt (1::p) (1::q) B)))
  | d {x : Addr} {ρ : FPT} : Local (.un .ctr x (.un .or₂ (2::x) (.un .or₂ (3::x) ρ)))
      (.un .or₂ x (.un .ctr (0::x) (.un .ctr (1::x) (ρ.readdress (dMap x)))))
  | o2 {x : Addr} {A : Formula} {p : FPT} {d c : ℕ} (b : Copies d c) :
      Local (.un .ctr x (.wk (d::x) A p)) (p.readdress (dropCopy x c))
  | ww {x y : Addr} {A B : Formula} {p : FPT} :
      Local (.wk y B (.wk x A p)) (.wk x A (.wk y B p))
  | wun {x y : Addr} {A : Formula} {r : URule} {p : FPT} (b : y ∉ Inputs r x) :
      Local (.un r x (.wk y A p)) (.wk y A (.un r x p))
  | wmixL {x : Addr} {A : Formula} {p q : FPT} :
      Local (.mix (.wk x A p) q) (.wk x A (.mix p q))
  | wmixR {x : Addr} {A : Formula} {p q : FPT} :
      Local (.mix p (.wk x A q)) (.wk x A (.mix p q))
  | wandL {x y : Addr} {A : Formula} {p q : FPT} (b : y ≠ 0::x) :
      Local (.and x (.wk y A p) q) (.wk y A (.and x p q))
  | wandR {x y : Addr} {B : Formula} {p q : FPT} (b : y ≠ 1::x) :
      Local (.and x p (.wk y B q)) (.wk y B (.and x p q))
  | o3a {x : Addr} {A : Formula} {p : FPT} :
      Local (.un .or₂ x (.wk (0::x) A p)) (.un (.or₁ A) x p)
  | o3b {x : Addr} {B : Formula} {p : FPT} :
      Local (.un .or₂ x (.wk (1::x) B p)) (.un (.or₀ B) x p)
  | o3c {x : Addr} {A B : Formula} {p : FPT} :
      Local (.un (.or₀ B) x (.wk (0::x) A p)) (.wk x (.disj A B) p)
  | o3d {x : Addr} {A B : Formula} {p : FPT} :
      Local (.un (.or₁ A) x (.wk (1::x) B p)) (.wk x (.disj A B) p)
  | o4 {x : Addr} {A B : Formula} {p q : FPT} :
      Local (.and x (.wk (0::x) A p) (.wk (1::x) B q)) (.wk x (.conj A B) (.mix p q))

lemma Local.law (m : Local p q) : Law p q := by
  cases m with
  | rot m => exact law_rot m
  | eTop => exact Rule.law .eTop
  | eBot => exact Rule.law .eBot
  | eConj => exact Rule.law .eConj
  | eDisj => exact Rule.law .eDisj
  | d => exact Rule.law .d
  | o2 b => exact Rule.law (.o2 b)
  | ww => exact Rule.law .ww
  | wun b => exact Rule.law (.wun b)
  | wmixL => exact Rule.law .wmixL
  | wmixR => exact Rule.law .wmixR
  | wandL b => exact Rule.law (.wandL b)
  | wandR b => exact Rule.law (.wandR b)
  | o3a => exact Rule.law .o3a
  | o3b => exact Rule.law .o3b
  | o3c => exact Rule.law .o3c
  | o3d => exact Rule.law .o3d
  | o4 => exact Rule.law .o4

lemma Local.basic (m : Local p q) : Basic p q := by
  cases m with
  | rot m => exact .rot m
  | eTop => exact .eTop
  | eBot => exact .eBot
  | eConj => exact .eConj
  | eDisj => exact .eDisj
  | d => exact .d
  | o2 b => exact .erase (.o2 b)
  | ww => exact .erase .ww
  | wun b => exact .erase (.wun b)
  | wmixL => exact .erase .wmixL
  | wmixR => exact .erase .wmixR
  | wandL b => exact .erase (.wandL b)
  | wandR b => exact .erase (.wandR b)
  | o3a => exact .erase .o3a
  | o3b => exact .erase .o3b
  | o3c => exact .erase .o3c
  | o3d => exact .erase .o3d
  | o4 => exact .erase .o4

lemma idt_markFree (p q : Addr) (A : Formula) : (idt p q A).MarkFree := by
  cases A with
  | lit n b => cases b <;> trivial
  | _ => trivial

lemma Local.markFree (m : Local p q) (k : p.MarkFree) : q.MarkFree := by
  cases m with
  | rot m => cases m <;> simp_all [FPT.MarkFree]
  | eConj | eDisj => exact ⟨idt_markFree _ _ _, idt_markFree _ _ _⟩
  | _ => simp_all [FPT.MarkFree]

/-- The generators in contexts without marks. -/
inductive LocalMove : FPT → FPT → Prop where
  | mk {l r : FPT} (C : Context) : Local l r → FGood l → C.MarkFree → l.MarkFree →
      LocalMove (C.plug l) (C.plug r)

/-- They are among the generators of the scheme theorems with units. -/
theorem LocalMove.gen (m : LocalMove p q) : GenMove p q := by
  obtain ⟨C, m, g, k, l⟩ := m; exact .mk C m.basic g k l

namespace Raw

/-- The added patterns. Both sides are required to be good with one conclusion in
`RawMove.root`; the premises here speak only about the explicit occurrences. -/
inductive RawRoot : FPT → FPT → Prop where
  | exch {s : Bool} {x a b : Addr} {A : Formula} {ρ ρ' h : FPT}
      (l : h.concl (live s :: 2 :: x) ≠ none)
      (ha : live s :: 2 :: x <:+ a) (hb : live s :: 3 :: x <:+ b) :
      RawRoot (twin s x A ρ ρ' h) (twin s x A ρ ρ' (h.readdress (swap a b)))
  | excise {s : Bool} {y z : Addr} {A B : Formula} {n : ℕ} {β : Bool} {h : FPT}
      (hc : ∀ w, h.concl w ≠ none → w = live s :: y ∨ w = z)
      (hz : h.concl z = some (.lit n β)) (hB : h.concl (live s :: y) = some B) :
      RawRoot (dead s y A .star h) (.wk y (conjOf s A B) (.wk z (.lit n β) .star))
  | single {s : Bool} {y : Addr} {A B : Formula} {h : FPT}
      (hc : ∀ w, h.concl w ≠ none → w = live s :: y) (hB : h.concl (live s :: y) = some B) :
      RawRoot (dead s y A .star h) (.wk y (conjOf s A B) .star)
  | wipe {s : Bool} {x : Addr} {A B : Formula} {t : FPT} :
      RawRoot (dead s x A .star (.wk (live s :: x) B t)) (.wk x (conjOf s A B) t)
  | m5L {p : FPT} : RawRoot (.mix .star p) p
  | m5R {p : FPT} : RawRoot (.mix p .star) p

/-- Soundness of the added patterns. -/
theorem RawRoot.sound (m : RawRoot p q) (g : FGood p) (g' : FGood q) (k : p.MarkFree)
    (k' : q.MarkFree) (c : p.concl = q.concl) : Iso p q := by
  cases m with
  | exch l ha hb => exact swap_sound g g' k k' c l ha hb
  | excise hc hz hB => exact excise_sound g g' c hc hz
  | single hc hB => exact excise_single g g' c hc
  | wipe => exact (law_wipe g).2.2
  | m5L => exact ((Rule.m5L).law g).2.2
  | m5R => exact ((Rule.m5R).law g).2.2

inductive RawMove : FPT → FPT → Prop where
  | root {p q : FPT} (C : Context) : RawRoot p q → C.MarkFree → p.MarkFree → q.MarkFree →
      FGood p → FGood q → p.concl = q.concl → RawMove (C.plug p) (C.plug q)
  | gen {p q : FPT} : LocalMove p q → RawMove p q

/-! ## Contexts -/

def comp : Context → Context → Context
  | .hole, D => D
  | .wk x A C, D => .wk x A (comp C D)
  | .un r x C, D => .un r x (comp C D)
  | .andL x C q, D => .andL x (comp C D) q
  | .andR x p C, D => .andR x p (comp C D)
  | .mixL C q, D => .mixL (comp C D) q
  | .mixR p C, D => .mixR p (comp C D)
  | .mark x C, D => .mark x (comp C D)

lemma plug_comp (C D : Context) (t : FPT) : (comp C D).plug t = C.plug (D.plug t) := by
  induction C <;> simp_all [comp, Context.plug]

lemma comp_markFree {C D : Context} : (comp C D).MarkFree ↔ C.MarkFree ∧ D.MarkFree := by
  induction C <;> simp_all [comp, Context.MarkFree] <;> tauto

lemma RawMove.ctx (C : Context) (k : C.MarkFree) (m : RawMove p q) :
    RawMove (C.plug p) (C.plug q) := by
  cases m with
  | root D m kD kp kq g g' c =>
    simp only [← plug_comp]; exact .root _ m (comp_markFree.mpr ⟨k, kD⟩) kp kq g g' c
  | gen m =>
    obtain ⟨D, m, g, kD, kl⟩ := m
    simp only [← plug_comp]; exact .gen (.mk _ m g (comp_markFree.mpr ⟨k, kD⟩) kl)

lemma _root_.PWS.LKStar.Units.Structural.Weak.Full.LocalMove.structural (m : LocalMove p q) :
    (p.WF ↔ q.WF) ∧ p.concl = q.concl := by
  obtain ⟨C, m, g, -, -⟩ := m
  have l := m.law g
  exact ⟨plug_wf C l.2.1.symm (iff_of_true g.1 l.1), plug_concl C l.2.1.symm⟩

lemma _root_.PWS.LKStar.Units.Structural.Weak.Full.LocalMove.iso (m : LocalMove p q)
    (g : FGood p) (g' : FGood q) : Iso p q := by
  obtain ⟨C, m, h, -, -⟩ := m
  have l := m.law h
  exact l.2.2.context C l.2.1.symm g g'

lemma RawMove.structural (m : RawMove p q) : (p.WF ↔ q.WF) ∧ p.concl = q.concl := by
  cases m with
  | root C m kC kp kq g g' c => exact ⟨plug_wf C c (iff_of_true g.1 g'.1), plug_concl C c⟩
  | gen m => exact m.structural

lemma RawMove.markFree (m : RawMove p q) : p.MarkFree ∧ q.MarkFree := by
  cases m with
  | root C m kC kp kq => exact ⟨markFree_plug.mpr ⟨kC, kp⟩, markFree_plug.mpr ⟨kC, kq⟩⟩
  | gen m =>
    obtain ⟨C, m, g, k, kl⟩ := m
    exact ⟨markFree_plug.mpr ⟨k, kl⟩, markFree_plug.mpr ⟨k, m.markFree kl⟩⟩

/-- **Contextual soundness**, in every mark-free context. -/
theorem RawMove.sound (m : RawMove p q) (g : FGood p) (g' : FGood q) : Iso p q := by
  cases m with
  | root C m kC kp kq h h' c => exact (m.sound h h' kp kq c).context C c g g'
  | gen m => exact m.iso g g'

/-! ## The normalization steps -/

/-- A marked step between mark-free derivations is a raw move. -/
theorem raw_of_step (m : Step p q) : FGood p → p.MarkFree → q.MarkFree → RawMove p q := by
  induction m with
  | localRule m g =>
    intro _ k k'
    have gg {l r : FPT} (m : Local l r) (g : FGood l) (k : l.MarkFree) : RawMove l r :=
      .gen (.mk .hole m g trivial k)
    cases m with
    | o2 b => exact gg (.o2 b) g k
    | ww => exact gg .ww g k
    | wun b => exact gg (.wun b) g k
    | wmixL => exact gg .wmixL g k
    | wmixR => exact gg .wmixR g k
    | wandL b => exact gg (.wandL b) g k
    | wandR b => exact gg (.wandR b) g k
    | o4 => exact gg .o4 g k
    | o3a => exact gg .o3a g k
    | o3b => exact gg .o3b g k
    | o3c => exact gg .o3c g k
    | o3d => exact gg .o3d g k
    | m5L => exact .root .hole .m5L trivial k k' g g.mix.2 ((Rule.m5L).law g).2.1.symm
    | m5R => exact .root .hole .m5R trivial k k' g g.mix.1 ((Rule.m5R).law g).2.1.symm
    | m1R => exact k'.2.elim
    | m1L => exact k'.1.elim
    | eTop => exact gg .eTop g k
    | eBot => exact gg .eBot g k
    | eConj => exact gg .eConj g k
    | eDisj => exact gg .eDisj g k
    | d => exact gg .d g k
    | m2un | m2side | m2wk | m2and | m2mixL | m2mixR | m2andL | m2andR | m2comm | m2idem | m3
      | m4 | mTruth => exact k.elim
  | perm m => exact fun g k _ => .gen (.mk .hole (.rot m) g trivial k)
  | ctx C _ ih =>
    intro g k k'
    exact (ih (Context.good g) (markFree_plug.mp k).2 (markFree_plug.mp k').2).ctx C
      (markFree_plug.mp k).1

/-! ## Lifting -/

lemma ofM_markFree {t : Marked.MPT} : (ofM t).MarkFree ↔ t.MarkFree := by
  induction t <;> simp_all [ofM, FPT.MarkFree, Marked.MPT.MarkFree]

lemma ofMC_markFree {C : Marked.Context} : (ofMC C).MarkFree ↔ C.MarkFree := by
  induction C <;> simp_all [ofMC, Context.MarkFree, Marked.Context.MarkFree, ofM_markFree]

lemma ofM_dead {s : Bool} {ρ h : Marked.MPT} :
    ofM (Marked.Raw.dead s x A ρ h) = dead s x A (ofM ρ) (ofM h) := by
  cases s <;> rfl

/-- A move between good mark-free derivations is a raw move. -/
theorem lift_raw {b' : Bool} {p q : Marked.MPT} (m : Marked.Raw.TStep b' p q) :
    Marked.MGood p → p.MarkFree → RawMove (ofM p) (ofM q) := by
  induction m with
  | @base p q m h =>
    intro g k
    have k' : (ofM q).MarkFree := ofM_markFree.mpr
      ((Marked.Raw.TStep.base m h).markFree.mp k)
    have g' := ofM_good g
    have kp := ofM_markFree.mpr k
    have gg {l r : FPT} (m : Local l r) (g : FGood l) (k : l.MarkFree) : RawMove l r :=
      .gen (.mk .hole m g trivial k)
    cases m with
    | o2 b => rw [ofM_readdress]; exact gg (.o2 b) g' kp
    | ww => exact gg .ww g' kp
    | wun b => exact gg (.wun b) g' kp
    | wmixL => exact gg .wmixL g' kp
    | wmixR => exact gg .wmixR g' kp
    | wandL b => exact gg (.wandL b) g' kp
    | wandR b => exact gg (.wandR b) g' kp
    | o4 => exact gg .o4 g' kp
    | o3a => exact gg .o3a g' kp
    | o3b => exact gg .o3b g' kp
    | o3c => exact gg .o3c g' kp
    | o3d => exact gg .o3d g' kp
    | wipe =>
      rw [ofM_dead] at g' kp ⊢
      have l := law_wipe g'
      exact .root .hole .wipe trivial kp k' g' (Law.good law_wipe g') l.2.1.symm
    | m5L => exact .root .hole .m5L trivial kp k' g' g'.mix.2 ((Rule.m5L).law g').2.1.symm
    | m5R => exact .root .hole .m5R trivial kp k' g' g'.mix.1 ((Rule.m5R).law g').2.1.symm
  | @ext p q m h h' c =>
    intro g k
    have k' : (ofM q).MarkFree := ofM_markFree.mpr
      ((Marked.Raw.TStep.ext (b := b') m h h' c).markFree.mp k)
    have cc : (ofM p).concl = (ofM q).concl := by rw [ofM_concl h.1, ofM_concl h'.1, c]
    have go {r : FPT} (e : ofM q = r) (m : RawRoot (ofM p) r) : RawMove (ofM p) (ofM q) := by
      subst e
      exact .root .hole m trivial (ofM_markFree.mpr k) k' (ofM_good h) (ofM_good h') cc
    cases m with
    | @exch s x a b A ρ ρ' t l ha hb =>
      have gt := (Marked.Raw.dead_parts (Marked.Raw.dead_parts h.un).1).1
      have R := RawRoot.exch (s := s) (x := x) (a := a) (b := b) (A := A) (ρ := ofM ρ)
        (ρ' := ofM ρ') (h := ofM t) (by rwa [ofM_concl gt.1]) ha hb
      have e₁ : ofM (.un .ctr x (Marked.Raw.dead s (2::x) A ρ (Marked.Raw.dead s (3::x) A ρ' t)))
          = twin s x A (ofM ρ) (ofM ρ') (ofM t) := by simp only [ofM, ofM_dead, twin]
      have e₂ : ofM (.un .ctr x (Marked.Raw.dead s (2::x) A ρ
          (Marked.Raw.dead s (3::x) A ρ' (t.readdress (swap a b)))))
          = twin s x A (ofM ρ) (ofM ρ') ((ofM t).readdress (swap a b)) := by
        simp only [ofM, ofM_dead, twin, ofM_readdress]
      exact go e₂ (by rw [e₁]; exact R)
    | @excise s y z A B n β t o o' hc hz hB =>
      have gt := (Marked.Raw.dead_parts h).1
      have e := ofM_concl gt.1
      refine go rfl ?_
      rw [ofM_dead]
      exact .excise (by rwa [e]) (by rwa [e]) (by rwa [e])
    | @single s y A B t o o' hc hB =>
      have gt := (Marked.Raw.dead_parts h).1
      have e := ofM_concl gt.1
      refine go rfl ?_
      rw [ofM_dead]
      exact .single (by rwa [e]) (by rwa [e])
  | perm m =>
    exact fun g k => .gen (.mk .hole (.rot (lift_rotation m)) (ofM_good g) trivial
      (ofM_markFree.mpr k))
  | ctx C _ ih =>
    intro g k
    obtain ⟨kC, k'⟩ := Marked.Raw.markFree_plug.mp k
    rw [ofM_plugC, ofM_plugC]
    exact (ih (Marked.Context.good g) k').ctx _ (ofMC_markFree.mpr kC)

/-! ## The theorem -/

/-- A vertex allowed on a path: a proof of `Γ` without marks, and without Mix if `b` is set. -/
def Vertex (b : Bool) (Γ : ASeq) (t : FPT) : Prop :=
  FProves t Γ ∧ t.MarkFree ∧ (b = true → fMixes t = 0)

/-- Moves that keep the Mix count if `b` is set. -/
def Even (b : Bool) (p q : FPT) : Prop := RawMove p q ∧ (b = true → fMixes p = fMixes q)

variable {b : Bool}

lemma lift_even {p q : Marked.MPT} (m : Marked.Raw.TStep b p q) (g : Marked.MGood p)
    (k : p.MarkFree) : Even b (ofM p) (ofM q) :=
  ⟨lift_raw m g k, fun e => by rw [fMixes_ofM, fMixes_ofM, m.mixes e]⟩

lemma lift_walk {p q : Marked.MPT} (e : Marked.Raw.RE b p q) :
    Marked.MGood p → p.MarkFree → Relation.EqvGen (Even b) (ofM p) (ofM q) := by
  induction e with
  | rel _ _ m => exact fun g k => .rel _ _ (lift_even m g k)
  | refl => exact fun _ _ => .refl _
  | symm _ _ e i =>
    intro g k
    exact .symm _ _ (i (Marked.Raw.RE.good (.symm e) g) ((Marked.Raw.RE.markFree e).mpr k))
  | trans _ _ _ e _ i j =>
    intro g k
    exact .trans _ _ _ (i g k) (j (Marked.Raw.RE.good e g) ((Marked.Raw.RE.markFree e).mp k))

lemma walk_even (hp : FGood p) (e : NWalk p q) : Relation.EqvGen (Even b) p q := by
  have aux : ∀ {p q}, NWalk p q → FGood p → Relation.EqvGen (Even b) p q := by
    intro p q e
    induction e with
    | rel _ _ m =>
      exact fun g => .rel _ _ ⟨raw_of_step m.1.step g (ordinary_markFree m.2.1)
        (ordinary_markFree m.2.2.1), fun _ => m.2.2.2.1⟩
    | refl => exact fun _ => .refl _
    | symm _ _ e i => exact fun g => .symm _ _ (i (NWalk.good (.symm e) g))
    | trans _ _ _ e _ i j => exact fun g => .trans _ _ _ (i g) (j (NWalk.good e g))
  exact aux e hp

lemma path_of_eqv (e : Relation.EqvGen (Even b) p q) (h : Vertex b Γ p) :
    PathIn (Vertex b Γ) RawMove p q := by
  refine PathIn.map (PathIn.of_eqvGen (ok := Vertex b Γ) e (fun {a c} m => ?_) h) _root_.id
    (fun _ h => h) (fun m => m.1)
  obtain ⟨w, c⟩ := m.1.structural
  exact ⟨fun ⟨⟨h₁, h₂, h₃⟩, _, h₄⟩ =>
      ⟨⟨w.mp h₁, c.symm.trans h₂, h₃⟩, m.1.markFree.2, fun e => (m.2 e).symm.trans (h₄ e)⟩,
    fun ⟨⟨h₁, h₂, h₃⟩, _, h₄⟩ =>
      ⟨⟨w.mpr h₁, c.trans h₂, h₃⟩, m.1.markFree.1, fun e => (m.2 e).trans (h₄ e)⟩⟩

/-- **Completeness with units.** Two ordinary proofs of `Γ` with the same combinatorial proof are
joined by raw moves through mark-free proofs of `Γ`. For `b = true` everything is Mix-free. -/
theorem raw_complete (b : Bool) (hp : FProves p Γ) (hq : FProves q Γ) (op : p.Ordinary)
    (oq : q.Ordinary) (mp : b = true → fMixes p = 0) (mq : b = true → fMixes q = 0)
    (a : HubIso p q) : PathIn (Vertex b Γ) RawMove p q := by
  obtain ⟨wp, np, jp⟩ := normalizeAux p op hp.good
  obtain ⟨wq, nq, jq⟩ := normalizeAux q oq hq.good
  have Wp : WProves wp Γ :=
    ⟨np, by rw [← ofW_concl np]; exact jp.concl.symm.trans hp.2.1, hp.2.2⟩
  have Wq : WProves wq Γ :=
    ⟨nq, by rw [← ofW_concl nq]; exact jq.concl.symm.trans hq.2.1, hq.2.2⟩
  have h : Weak.HubIso wp wq :=
    (hubIso_transfer hp hq Wp.2.1 Wq.2.1 jp.inv.2.2 jq.inv.2.2).mp a
  have r : Marked.Raw.RE b (Marked.embed wp) (Marked.embed wq) := by
    cases b with
    | true =>
      exact Marked.Raw.kill_path ((Marked.hubIso_iff_mfPath Wp Wq
        ((fMixes_ofW wp).symm.trans (jp.inv.2.1.symm.trans (mp rfl)))
        ((fMixes_ofW wq).symm.trans (jq.inv.2.1.symm.trans (mq rfl)))).mp h)
    | false =>
      have := Marked.Raw.kill_steps ((Marked.theoremC Wp Wq).mp h)
        ((Marked.embed_good _).mpr Wp.good) ∅ (by intro z _ w _; simp)
      rwa [Marked.Raw.kill_empty, Marked.Raw.kill_empty] at this
  have m := lift_walk r ((Marked.embed_good _).mpr Wp.good)
    (ofM_markFree.mp (ordinary_markFree (ofW_ordinary wp)))
  exact path_of_eqv (((walk_even hp.good jp).trans _ _ _ m).trans _ _ _
    (.symm _ _ (walk_even hq.good jq))) ⟨hp, ordinary_markFree op, mp⟩

end Raw

end PWS.LKStar.Units.Structural.Weak.Full
