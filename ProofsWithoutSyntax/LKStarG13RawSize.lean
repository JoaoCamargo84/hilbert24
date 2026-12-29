import ProofsWithoutSyntax.LKStarG13Merge

/-! # G13 A4: no raw scheme of size one presents

`Uses n t`: the proof `t` has an axiom with the atom n. The formulas of `delG` have these three
properties for the atom 1 (`Separate`): no formula has both literals, no formula and its dual both have
the atom unless it is a literal, and the atom is never in a conjunct whose dual is in `delG`.

* `Uses.two`: a proof with the atom has at least two conclusions, so it cannot fill a hole of width
  one that a scheme drops.
* `uses_gen`: the fixed moves keep `Uses n`.
* `uses_step`: every raw scheme of size at most one keeps it.
* `raw_size`: the least size of a raw scheme that presents is two, with and without Mix. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Full

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm PWS.LKStar.Weak.Full.Val

variable {p q t u : FPT} {x y z : Addr} {A B : Formula} {Γ : ASeq} {n : ℕ} {G : Formula → Prop}

/-- The proof has an axiom with the atom `n`. -/
def Uses (n : ℕ) : FPT → Prop
  | .ax _ _ m => m = n
  | .ident _ _ A => ∃ b, Leafs n b A
  | .star => False
  | .un _ _ t | .wk _ _ t | .mark _ t => Uses n t
  | .and _ p q | .mix p q => Uses n p ∨ Uses n q

@[simp] lemma uses_readdress (σ : Addr → Addr) : Uses n (t.readdress σ) ↔ Uses n t := by
  induction t <;> simp_all [Uses,FPT.readdress]

lemma leafs_both {b : Bool} (h : Leafs n b A) (c : Bool) : Leafs n c A ∨ Leafs n c A.dual := by
  rw [leafs_dual]
  cases b <;> cases c <;> tauto

/-- Both literals of the atom occur in the conclusion. -/
lemma Uses.avail (w : t.WF) (h : Uses n t) (b : Bool) : Avail t.concl n b := by
  induction t with
  | ax a c m =>
    obtain rfl : m = n := h
    cases b
    · exact ⟨a,.lit m false,by simp [FPT.concl,axOp],rfl,rfl⟩
    · exact ⟨c,.lit m true,by simp [FPT.concl,axOp,Ne.symm w],rfl,rfl⟩
  | ident a c A =>
    obtain ⟨c',h⟩ := h
    rcases leafs_both h b with k | k
    · exact ⟨a,_,by simp [FPT.concl,axOp],k⟩
    · exact ⟨c,A.dual,by simp [FPT.concl,axOp,Ne.symm w.2],k⟩
  | star => exact h.elim
  | mark _ _ i => exact i w.1 h
  | wk _ _ _ i => exact avail_wk w (i w.1 h)
  | un _ _ _ i => exact avail_un w (i w.1 h)
  | and _ _ _ i j => exact h.elim (fun h => avail_andL w (i w.1 h)) fun h => avail_andR w (j w.2.1 h)
  | mix p q i j =>
    rcases h with h | h
    · obtain ⟨z,B,e,l⟩ := i w.1 h
      exact ⟨z,B,by simp [FPT.concl,mixOp,e],l⟩
    · obtain ⟨z,B,e,l⟩ := j w.2.1 h
      exact ⟨z,B,by simp [FPT.concl,mixOp,(w.2.2 z).resolve_right (by simp [e]),e],l⟩

/-- What the formulas of the example have for one atom. -/
structure Separate (n : ℕ) (G : Formula → Prop) : Prop where
  one : ∀ {A}, G A → ¬ (Leafs n true A ∧ Leafs n false A)
  two : ∀ {A b}, G A → G A.dual → Leafs n b A → ∃ c, A = .lit n c
  dead : ∀ {P Q b}, G (.conj P Q) ∨ G (.conj Q P) → G Q.dual → ¬ Leafs n b Q

lemma Uses.two (a : Separate n G) (w : t.WF) (i : In G t.concl) (h : Uses n t) : 2 ≤ t.width := by
  obtain ⟨z,A,e,l⟩ := h.avail w true
  obtain ⟨y,B,f,m⟩ := h.avail w false
  have ne : z ≠ y := by
    rintro rfl
    rw [e] at f; cases f
    exact a.one (i _ _ e) ⟨l,m⟩
  have sub : {z,y} ⊆ (candidates t).filter (fun z => t.concl z ≠ none) := by
    intro v k
    rcases Finset.mem_insert.mp k with rfl | k
    · exact Finset.mem_filter.mpr ⟨covered (by simp [e]),by simp [e]⟩
    · obtain rfl := Finset.mem_singleton.mp k
      exact Finset.mem_filter.mpr ⟨covered (by simp [f]),by simp [f]⟩
  have := Finset.card_le_card sub
  rwa [Finset.card_pair ne] at this

/-! ## The fixed moves -/

lemma uses_plug (C : Context) (h : Uses n p ↔ Uses n q) : Uses n (C.plug p) ↔ Uses n (C.plug q) := by
  induction C <;> simp_all [Context.plug,Uses]

lemma uses_idt (p q : Addr) (A : Formula) : Uses n (idt p q A) ↔ ∃ b, Leafs n b A := by
  cases A with
  | lit m b => cases b <;> simp [idt,Uses,Leafs]
  | _ => rfl

lemma uses_gen (cl : Closed G) (a : Separate n G) (m : GenMove p q) (g : FGood p) (i : In G p.concl) :
    Uses n p ↔ Uses n q := by
  cases m with
  | rot C m => refine uses_plug C ?_; cases m <;> simp only [Uses,uses_readdress] <;> tauto
  | eConj C | eDisj C =>
    refine uses_plug C ?_
    simp only [Uses,uses_idt,Leafs]
    constructor
    · rintro ⟨b,h | h⟩
      exacts [.inl ⟨b,h⟩,.inr ⟨b,h⟩]
    · rintro (⟨b,h⟩ | ⟨b,h⟩)
      exacts [⟨b,.inl h⟩,⟨b,.inr h⟩]
  | d C => exact uses_plug C (by simp [Uses])
  | @garbage l r C m gl =>
    refine uses_plug C ?_
    have k := i.plug cl g.1
    have law := m.law gl
    rw [law.2.1.symm] at k
    cases m with
    | @o5R x y A p b m =>
      have k₁ := k x (.conj A (.lit m b)) (by simp [FPT.concl,addRoot])
      have ne : y ≠ x := fun e => by have := law.1.2; simp [e,FPT.concl,addRoot] at this
      have k₂ := k y (.lit m (!b)) (by simp [FPT.concl,addRoot,ne])
      have := a.dead (b := b) (.inl k₁) k₂
      cases b <;> simp_all [Uses,axAt,Leafs]
    | @o5L x y B p b m =>
      have k₁ := k x (.conj (.lit m b) B) (by simp [FPT.concl,addRoot])
      have ne : y ≠ x := fun e => by have := law.1.2; simp [e,FPT.concl,addRoot] at this
      have k₂ := k y (.lit m (!b)) (by simp [FPT.concl,addRoot,ne])
      have := a.dead (b := b) (.inr k₁) k₂
      cases b <;> simp_all [Uses,axAt,Leafs]
    | @o5Rid x y A C p b =>
      have k₁ := k x (.conj A (cond b C.dual C)) (by simp [FPT.concl,addRoot])
      have ne : y ≠ x := fun e => by have := law.1.2; simp [e,FPT.concl,addRoot] at this
      have k₂ := k y (cond b C C.dual) (by simp [FPT.concl,addRoot,ne])
      have := fun d => a.dead (b := d) (.inl k₁) (by cases b <;> simpa using k₂)
      cases b <;> simp_all [Uses,idAt,leafs_dual]
    | @o5Lid x y B C p b =>
      have k₁ := k x (.conj (cond b C.dual C) B) (by simp [FPT.concl,addRoot])
      have ne : y ≠ x := fun e => by have := law.1.2; simp [e,FPT.concl,addRoot] at this
      have k₂ := k y (cond b C C.dual) (by simp [FPT.concl,addRoot,ne])
      have := fun d => a.dead (b := d) (.inr k₁) (by cases b <;> simpa using k₂)
      cases b <;> simp_all [Uses,idAt,leafs_dual]
    | _ => simp only [Uses,uses_readdress]

/-! ## Raw schemes of size one -/

/-- An axiom with the atom that is written in the frame. -/
def _root_.PWS.LKStar.Weak.Full.OT.Uses (n : ℕ) : OT → Prop
  | .hole .. | .star => False
  | .ax _ _ m => m = n
  | .ident _ _ A => ∃ b, Leafs n b A
  | .un _ _ t | .wk _ _ t => t.Uses n
  | .and _ t u | .mix t u => t.Uses n ∨ u.Uses n

lemma uses_fill (θ : ℕ → FPT) (L : OT) :
    Uses n (L.rawFill θ) ↔ L.Uses n ∨ ∃ i ∈ L.idx, Uses n (θ i) := by
  induction L with
  | hole i f => cases f <;> simp [OT.rawFill,OT.Uses,OT.idx,OT.holes]
  | ax | ident | star => simp [OT.rawFill,OT.Uses,OT.idx,OT.holes,Uses]
  | un _ _ _ i | wk _ _ _ i => exact i
  | and _ t u i j | mix t u i j =>
    simp only [OT.rawFill,Uses,OT.Uses,i,j,OT.idx,OT.holes,List.map_append,List.mem_append]
    constructor
    · rintro ((h | ⟨k,m,h⟩) | (h | ⟨k,m,h⟩))
      exacts [.inl (.inl h),.inr ⟨k,.inl m,h⟩,.inl (.inr h),.inr ⟨k,.inr m,h⟩]
    · rintro ((h | h) | ⟨k,m | m,h⟩)
      exacts [.inl (.inl h),.inr (.inl h),.inl (.inr ⟨k,m,h⟩),.inr (.inr ⟨k,m,h⟩)]

lemma OT.Uses.pos {L : OT} (h : L.Uses n) : 1 ≤ L.rules := by
  induction L with
  | hole | star => exact h.elim
  | ax | ident => exact le_rfl
  | un _ _ _ i | wk _ _ _ i => simp only [OT.rules]; omega
  | and _ _ _ i j | mix _ _ i j => simp only [OT.rules]; omega

/-- With one rule in the frame this axiom is the whole frame. -/
lemma OT.Uses.whole {L : OT} (h : L.Uses n) (s : L.rules ≤ 1) :
    (∃ x y, L = .ax x y n) ∨ ∃ x y A b, L = .ident x y A ∧ Leafs n b A := by
  cases L with
  | hole | star => exact h.elim
  | ax x y m => obtain rfl : m = n := h; exact .inl ⟨x,y,rfl⟩
  | ident x y A => obtain ⟨b,h⟩ := h; exact .inr ⟨x,y,A,b,rfl,h⟩
  | un _ _ t | wk _ _ t =>
    have : 1 ≤ t.rules := OT.Uses.pos h
    simp only [OT.rules] at s; omega
  | and _ t u | mix t u =>
    have : 1 ≤ t.rules + u.rules := by
      rcases h with h | h <;> have := OT.Uses.pos h <;> omega
    simp only [OT.rules] at s; omega

/-- A proof with a wire whose formulas are literals of one atom has an axiom with it. -/
lemma uses_of_wire (w : t.WF) (i : In (fun A => ∃ b, A = .lit n b) t.concl) (v : t.Wire) :
    Uses n t := by
  have cl : Closed fun A => ∃ b, A = .lit n b := ⟨by simp,by simp⟩
  induction t with
  | ax x y m =>
    obtain ⟨b,e⟩ := i x (.lit m false) (by simp [FPT.concl,axOp])
    exact (Formula.lit.inj e).1
  | ident x y A =>
    obtain ⟨b,rfl⟩ := i x A (by simp [FPT.concl,axOp])
    exact w.1.elim
  | star => exact v.elim
  | mark _ _ h => exact h w.1 i v
  | un _ _ _ h => exact h w.1 (i.un cl w) v
  | wk _ _ _ h => exact h w.1 (i.wk w) v
  | and _ _ _ h k =>
    rcases v with v | v
    exacts [.inl (h w.1 (i.andL cl w) v),.inr (k w.2.1 (i.andR cl w) v)]
  | mix _ _ h k =>
    rcases v with v | v
    · exact .inl (h w.1 (fun z A e => i z A (by simp [FPT.concl,mixOp,e])) v)
    · exact .inr (k w.2.1 (fun z A e => i z A (by
        simp [FPT.concl,mixOp,(w.2.2 z).resolve_right (by simp [e]),e])) v)

/-- The wire of an axiom survives. -/
lemma ax_live : () ∈ LiveWires (.ax x y n) := by
  refine ⟨Set.univ,?_,trivial⟩
  rintro z A g ⟨h,k⟩
  refine ⟨?_,fun _ => id⟩
  have : ∃ b, A = .lit n b := by
    simp only [FPT.concl,axOp] at h
    split_ifs at h <;> cases h
    exacts [⟨_,rfl⟩,⟨_,rfl⟩]
  obtain ⟨b,rfl⟩ := this
  exact skew_lit _ _ _

/-- A proof with the drawing of one axiom has an axiom with that atom. -/
lemma uses_of_ax (a : Iso (.ax x y n) t) (w : t.WF) (m : t.MarkFree)
    (c : (FPT.ax x y n).concl = t.concl) (o : x ≠ y) : Uses n t := by
  obtain ⟨v⟩ : Nonempty t.Wire := by
    by_contra e
    rw [not_nonempty_iff] at e
    have d : HubIso t (.ax x y n) :=
      hubIso_of_iso_mf w o m trivial a.symm ⟨fun v => (e.false v).elim⟩
    obtain ⟨j,b,-⟩ := d
    obtain ⟨v,-⟩ := b.surjOn ax_live
    exact e.false v
  refine uses_of_wire w (fun z A e => ?_) v
  rw [← c] at e
  simp only [FPT.concl,axOp] at e
  split_ifs at e <;> cases e <;> exact ⟨_,rfl⟩

/-- Holes that stay in place prove good sequents over the same formulas. -/
lemma in_holes (cl : Closed G) {θ : ℕ → FPT} {L : OT} (h : ∀ k ∈ L.holes, k.2 = none)
    (w : (L.rawFill θ).WF) (i : In G (L.rawFill θ).concl) :
    ∀ k ∈ L.idx, (θ k).WF ∧ In G (θ k).concl := by
  induction L with
  | hole k f =>
    obtain rfl : f = none := h _ (List.mem_singleton.mpr rfl)
    intro j m
    obtain rfl : j = k := List.mem_singleton.mp m
    exact ⟨w,i⟩
  | ax | ident | star => intro k m; exact nomatch m
  | un _ _ _ ih => exact ih h w.1 (i.un cl w)
  | wk _ _ _ ih => exact ih h w.1 (i.wk w)
  | and _ _ _ ih jh =>
    intro k m
    rw [OT.idx,OT.holes,List.map_append] at m
    rcases List.mem_append.mp m with m | m
    · exact ih (fun k m => h k (List.mem_append_left _ m)) w.1 (i.andL cl w) k m
    · exact jh (fun k m => h k (List.mem_append_right _ m)) w.2.1 (i.andR cl w) k m
  | mix _ _ ih jh =>
    intro k m
    rw [OT.idx,OT.holes,List.map_append] at m
    rcases List.mem_append.mp m with m | m
    · exact ih (fun k m => h k (List.mem_append_left _ m)) w.1
        (fun z A e => i z A (by simp [OT.rawFill,FPT.concl,mixOp,e])) k m
    · exact jh (fun k m => h k (List.mem_append_right _ m)) w.2.1
        (fun z A e => i z A (by
          have o := (w.2.2 z).resolve_right (by simp [e])
          simp [OT.rawFill,FPT.concl,mixOp,e,o])) k m

/-- An identity on a compound formula with the atom is not over the formulas of `G`. -/
lemma no_ident (a : Separate n G) (w : (FPT.ident x y A).WF) (i : In G (FPT.ident x y A).concl)
    {b : Bool} (l : Leafs n b A) : False := by
  have h := i x A (by simp [FPT.concl,axOp])
  have k := i y A.dual (by simp [FPT.concl,axOp,Ne.symm w.2])
  obtain ⟨c,rfl⟩ := a.two h k l
  exact w.1

/-- **A raw scheme of size at most one keeps the atom.** -/
theorem uses_step {S : RawScheme} (s : S.size ≤ 1) (cl : Closed G) (a : Separate n G)
    (m : S.Step p q) (k : p.MarkFree) (k' : q.MarkFree) (i : In G p.concl) :
    Uses n p ↔ Uses n q := by
  obtain ⟨π,θ,C,f,rfl,rfl,g,g',c⟩ := m
  refine uses_plug C ?_
  have gl := Context.good g
  have gr := Context.good g'
  have kl := (Context.markFree_plug.mp k).2
  have kr := (Context.markFree_plug.mp k').2
  have cc := plug_concl_cancel C g.1 g'.1 c
  have il := i.plug cl g.1
  have ir : In G ((S.rhs π).rawFill θ).concl := by rw [← cc]; exact il
  have iso := S.sound π θ .hole trivial f gl gr cc
  have hl := in_holes cl (S.lhs_inPlace π).2 gl.1 il
  constructor
  · intro h
    rcases (uses_fill θ _).mp h with h | ⟨j,m,h⟩
    · rcases h.whole ((S.lhs_rules π).trans s) with ⟨x,y,e⟩ | ⟨x,y,A,b,e,l⟩
      · rw [e] at iso cc gl
        exact uses_of_ax iso gr.1 kr cc gl.1
      · rw [e] at il gl
        exact (no_ident a gl.1 il l).elim
    · by_cases v : S.ctxVar π j
      · exact (uses_fill θ _).mpr (.inr ⟨j,S.linear π j m v,h⟩)
      · have := h.two a (hl j m).1 (hl j m).2
        have := S.width_fill π θ f j m v
        have := S.explicit_le π j
        omega
  · intro h
    rcases (uses_fill θ _).mp h with h | ⟨j,m,h⟩
    · rcases h.whole ((S.rhs_rules π).trans s) with ⟨x,y,e⟩ | ⟨x,y,A,b,e,l⟩
      · rw [e] at iso cc gr
        exact uses_of_ax iso.symm gl.1 kl cc.symm gr.1
      · rw [e] at ir gr
        exact (no_ident a gr.1 ir l).elim
    · exact (uses_fill θ _).mpr (.inr ⟨j,S.rhs_idx π j m,h⟩)

end PWS.LKStar.Weak.Full

namespace PWS.LKStar.Syn

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm PWS.LKStar.Weak.Full
open PWS.LKStar.Weak.Full.Val
open PWS.LKStar.MixFree (PathIn)

variable {p q : FPT} {𝓝 : List RawScheme} {mf : Bool} {Γ : ASeq} {n : ℕ} {G : Formula → Prop}

lemma delG_separate : Separate 1 (delG true true) := by
  constructor
  · intro A h
    simp only [delG,delForm,Raw.conjOf] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Leafs]
  · intro A b h k l
    simp only [delG,delForm,Raw.conjOf] at h k
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp_all [Leafs,Formula.dual]
  · intro P Q b h k l
    simp only [delG,delForm,Raw.conjOf] at h k
    simp at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp_all [Leafs,Formula.dual]

/-- **No family of raw schemes of size one presents**, with and without Mix. -/
theorem size_one_fails (h : ∀ S ∈ 𝓝, S.size ≤ 1) : ¬ RawPresents mf 𝓝 := by
  have e : Need.Check.same 12 (delA true true) (delB true true) = true := by decide +kernel
  refine not_presents e rfl rfl fun k => ?_
  have iG : In (delG true true) (delA true true).concl :=
    in_of [delForm true true,.lit 1 true,.lit 3 false,.lit 3 true] (by decide +kernel) (by simp [delG])
  have key : Uses 1 (ofW (delA true true)) ↔ Uses 1 (ofW (delB true true)) := by
    obtain ⟨hp,hq,k⟩ := k
    suffices ∀ x y : Subtype (RawVert mf (delA true true).concl), Relation.EqvGen
        (fun a b : Subtype (RawVert mf (delA true true).concl) => RawSchemeMove 𝓝 a.val b.val) x y →
        (Uses 1 x.val ↔ Uses 1 y.val) from this _ _ k
    intro x y k
    induction k with
    | rel a b m =>
      have i : In (delG true true) a.1.concl := by rw [a.2.1.2.1]; exact iG
      rcases m with ⟨S,l,m⟩ | m
      · exact uses_step (h S l) (delG_closed _ _) delG_separate m a.2.2.1 b.2.2.1 i
      · exact uses_gen (delG_closed _ _) delG_separate m a.2.1.good i
    | refl => exact .rfl
    | symm _ _ _ i => exact i.symm
    | trans _ _ _ _ _ i j => exact i.trans j
  have yes : Uses 1 (ofW (delA true true)) := Or.inr rfl
  have no : ¬ Uses 1 (ofW (delB true true)) := fun h => absurd (show (3 : ℕ) = 1 from h) (by decide)
  exact no (key.mp yes)

/-- **A4.3 without units.** The least size of a raw scheme that presents is two. -/
theorem raw_size (mf : Bool) : (∃ S : RawScheme, S.size = 2 ∧ RawPresents mf [S]) ∧
    ∀ S : RawScheme, RawPresents mf [S] → 2 ≤ S.size := by
  refine ⟨⟨united,rfl,united_presents mf⟩,fun S P => ?_⟩
  by_contra h
  exact size_one_fails (by simpa using Nat.lt_succ_iff.mp (not_le.mp h)) P

/-- **A4.1 without units.** The least number of raw schemes that present is one. -/
theorem raw_number (mf : Bool) : (∃ 𝓝 : List RawScheme, 𝓝.length = 1 ∧ RawPresents mf 𝓝) ∧
    ∀ 𝓝 : List RawScheme, RawPresents mf 𝓝 → 1 ≤ 𝓝.length := by
  refine ⟨⟨[united],rfl,united_presents mf⟩,fun 𝓝 P => ?_⟩
  by_contra h
  obtain rfl : 𝓝 = [] := List.length_eq_zero_iff.mp (by omega)
  exact size_one_fails (by simp) P

end PWS.LKStar.Syn
