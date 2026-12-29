import ProofsWithoutSyntax.LKStarG13Least

/-! # G13 A4: raw schemes with units can be merged, and the least size of one is two

The field `Param` of a `RawScheme` is an arbitrary type.

* `merge`, `merge_step`: any family of schemes with a common size bound, finite or not, is one
  scheme of that size, with the same applications.
* `raw_number`: the least number of raw schemes that present is one.
* `raw_size`: the least size of a raw scheme that presents is two. `united` has size two. For size
  one the proof `delA` keeps an axiom with the atom 1 along every path. A dropped hole proves at
  most one formula, and no formula of the sequent has both literals of that atom. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Weak.Full

open PWS.LKStar.Units PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm

variable {p q t u h ρ ρ' : FPT} {x y z a b : Addr} {A B : Formula} {Γ : ASeq}

/-! ## Merging -/

/-- Schemes of size at most `s`, as one scheme. The parameter also chooses the scheme. -/
def RawScheme.merge {ι : Type} (F : ι → RawScheme) (s : ℕ) (h : ∀ i, (F i).size ≤ s) :
    RawScheme where
  Param := Σ i, (F i).Param
  size := s
  lhs π := (F π.1).lhs π.2
  rhs π := (F π.1).rhs π.2
  ctxVar π := (F π.1).ctxVar π.2
  explicit π := (F π.1).explicit π.2
  Fills π := (F π.1).Fills π.2
  lhs_inPlace π := (F π.1).lhs_inPlace π.2
  lhs_rules π := ((F π.1).lhs_rules π.2).trans (h _)
  rhs_rules π := ((F π.1).rhs_rules π.2).trans (h _)
  explicit_le π i := ((F π.1).explicit_le π.2 i).trans (h _)
  rhs_idx π := (F π.1).rhs_idx π.2
  linear π := (F π.1).linear π.2
  width_fill π := (F π.1).width_fill π.2
  raw_map π := (F π.1).raw_map π.2
  sound π := (F π.1).sound π.2

/-- The merged scheme has exactly the applications of its members. -/
theorem RawScheme.merge_step {ι : Type} {F : ι → RawScheme} {s : ℕ} {h : ∀ i, (F i).size ≤ s} :
    (RawScheme.merge F s h).Step p q ↔ ∃ i, (F i).Step p q := by
  constructor
  · rintro ⟨⟨i,π⟩,θ,C,f⟩; exact ⟨i,π,θ,C,f⟩
  · rintro ⟨i,π,θ,C,f⟩; exact ⟨⟨i,π⟩,θ,C,f⟩

/-! ## Three small schemes -/

/-- Replace the addresses of a proof, wherever this is sound. No rule is written down. -/
def turn : RawScheme where
  Param := {π : FPT × (Addr → Addr) // Set.InjOn π.2 {w | π.1.Occurs w} ∧
    ∀ C : Context, C.MarkFree → FGood (C.plug π.1) → FGood (C.plug (π.1.readdress π.2)) →
      (C.plug π.1).concl = (C.plug (π.1.readdress π.2)).concl →
      Iso (C.plug π.1) (C.plug (π.1.readdress π.2))}
  size := 0
  lhs _ := .hole 0 none
  rhs π := .hole 0 (some π.1.2)
  ctxVar _ _ := True
  explicit _ _ := 0
  Fills π θ := θ 0 = π.1.1
  lhs_inPlace _ := ⟨by simp [OT.idx,OT.holes],by simp [OT.holes]⟩
  lhs_rules _ := le_rfl
  rhs_rules _ := le_rfl
  explicit_le _ _ := le_rfl
  rhs_idx _ _ m := m
  linear _ _ m _ := m
  width_fill _ _ _ _ _ k := (k trivial).elim
  raw_map π θ f i g m := by
    obtain ⟨rfl,rfl⟩ : i = 0 ∧ g = π.1.2 := by simpa [OT.holes] using m
    rw [f]; exact π.2.1
  sound π θ C m f := by
    change θ 0 = _ at f
    simp only [OT.rawFill,f]
    exact π.2.2 C m

/-- A conjunction with one dead and one weakened premise is a weakening. The dead premise fills
a hole that is dropped. -/
def wipeTwo : RawScheme where
  Param := Bool × Addr × Formula × Formula
  size := 2
  lhs | (true,x,_,B) => .and x (.hole 1 none) (.wk (1::x) B (.hole 0 none))
      | (false,x,_,B) => .and x (.wk (0::x) B (.hole 0 none)) (.hole 1 none)
  rhs | (s,x,A,B) => .wk x (Raw.conjOf s A B) (.hole 0 none)
  ctxVar _ i := i = 0
  explicit _ _ := 1
  Fills | (s,x,A,_),θ => θ 1 = .wk ((if s then 0 else 1)::x) A .star
  lhs_inPlace := by rintro ⟨s,x,A,B⟩; cases s <;> simp [OT.InPlace,OT.idx,OT.holes]
  lhs_rules := by rintro ⟨s,x,A,B⟩; cases s <;> simp [OT.rules]
  rhs_rules := by rintro ⟨s,x,A,B⟩; simp [OT.rules]
  explicit_le _ _ := by simp
  rhs_idx := by rintro ⟨s,x,A,B⟩; cases s <;> simp [OT.idx,OT.holes]
  linear := by rintro ⟨s,x,A,B⟩; cases s <;> simp [OT.idx,OT.holes]
  width_fill := by
    rintro ⟨s,x,A,B⟩ θ f i m n
    have : i = 1 := by cases s <;> simp_all [OT.idx,OT.holes]
    subst this
    change θ 1 = _ at f
    rw [f]
    exact (Finset.card_filter_le _ _).trans (by simp [candidates])
  raw_map := by rintro ⟨s,x,A,B⟩ θ f i g m; simp [OT.holes] at m
  sound := by
    rintro ⟨s,x,A,B⟩ θ C _ f g g' c
    change θ 1 = _ at f
    cases s
    · simp only [OT.rawFill,f] at g g' c ⊢
      exact (Raw.law_wipe (s := false) (Context.good g)).2.2.context C
        (Raw.law_wipe (s := false) (Context.good g)).2.1.symm g g'
    · simp only [OT.rawFill,f] at g g' c ⊢
      exact (Raw.law_wipe (s := true) (Context.good g)).2.2.context C
        (Raw.law_wipe (s := true) (Context.good g)).2.1.symm g g'

lemma readdress_fixed {σ : Addr → Addr} (k : t.MarkFree) (h : ∀ z, t.Occurs z → σ z = z) :
    t.readdress σ = t := by
  induction t <;> simp_all [FPT.readdress,FPT.Occurs,FPT.MarkFree]

/-- A root of a premise that is not consumed is a root of the conclusion. -/
lemma root_andL {y : Addr} (w : (FPT.and x p q).WF) (r : p.concl y ≠ none) (n : y ≠ 0::x) :
    (FPT.and x p q).concl y ≠ none := by
  have n₁ : y ≠ 1::x := by
    rintro rfl; exact (w.2.2.2.2.2.2 (1::x)).elim r w.2.2.2.1
  have n₀ : y ≠ x := by rintro rfl; exact r w.2.2.2.2.1
  rw [and_concl_of_ne n₀ n n₁]
  cases e : p.concl y with
  | none => exact (r e).elim
  | some => simp
lemma root_andR {y : Addr} (w : (FPT.and x p q).WF) (r : q.concl y ≠ none) (n : y ≠ 1::x) :
    (FPT.and x p q).concl y ≠ none := by
  have n₁ : y ≠ 0::x := by
    rintro rfl; exact (w.2.2.2.2.2.2 (0::x)).elim w.2.2.1 r
  have n₀ : y ≠ x := by rintro rfl; exact r w.2.2.2.2.2.1
  rw [and_concl_of_ne n₀ n₁ n]
  cases e : p.concl y with
  | none => simpa using r
  | some => simp

/-- The first weakened proof of a twin does not mention the addresses above the twin. -/
lemma dead_out {s : Bool} (w : (Raw.dead s x A ρ h).WF) {y : Addr} (r : ρ.concl y ≠ none) :
    (Raw.dead s x A ρ h).concl y ≠ none ∧ y ≠ x := by
  cases s
  · have w' := w
    obtain ⟨w₁,w₂,l₁,l₂,f₁,f₂,o⟩ := w
    have n : y ≠ 1::x := by rintro rfl; exact r w₂.2
    have k : (FPT.wk (1::x) A ρ).concl y ≠ none := by simpa [FPT.concl,addRoot,n] using r
    exact ⟨root_andR w' k n,by rintro rfl; exact k f₂⟩
  · have w' := w
    obtain ⟨w₁,w₂,l₁,l₂,f₁,f₂,o⟩ := w
    have n : y ≠ 0::x := by rintro rfl; exact r w₁.2
    have k : (FPT.wk (0::x) A ρ).concl y ≠ none := by simpa [FPT.concl,addRoot,n] using r
    exact ⟨root_andL w' k n,by rintro rfl; exact k f₁⟩

lemma dead_in {s : Bool} (w : (Raw.dead s x A ρ h).WF) {y : Addr} (r : h.concl y ≠ none)
    (n : y ≠ Raw.live s::x) : (Raw.dead s x A ρ h).concl y ≠ none := by
  cases s
  · exact root_andL w r n
  · exact root_andR w r n

/-- The exchange in the last branch of a twin moves no other address of the twin. -/
lemma twin_swap {s : Bool} (g : FGood (Raw.twin s x A ρ ρ' h)) (m : (Raw.twin s x A ρ ρ' h).MarkFree)
    (l2 : h.concl (Raw.live s :: 2 :: x) ≠ none)
    (ha : Raw.live s :: 2 :: x <:+ a) (hb : Raw.live s :: 3 :: x <:+ b) :
    (Raw.twin s x A ρ ρ' h).readdress (Raw.swap a b) =
      Raw.twin s x A ρ ρ' (h.readdress (Raw.swap a b)) := by
  have xa : x <:+ a := ((List.suffix_cons 2 x).trans (List.suffix_cons _ _)).trans ha
  have xb : x <:+ b := ((List.suffix_cons 3 x).trans (List.suffix_cons _ _)).trans hb
  have la : x.length + 1 < a.length := by simpa using ha.length_le
  have lb : x.length + 1 < b.length := by simpa using hb.length_le
  have short {z : Addr} (l : z.length ≤ x.length + 1) : Raw.swap a b z = z :=
    Raw.swap_of_ne (by rintro rfl; omega) (by rintro rfl; omega)
  have beside {d : ℕ} (n : d ≠ Raw.live s) : Raw.swap a b (d::2::x) = d::2::x ∧
      Raw.swap a b (d::3::x) = d::3::x := by
    have key {c : Addr} {e e' : ℕ} (k : Raw.live s :: e :: x <:+ c) : d::e'::x ≠ c := by
      rintro rfl
      exact n (List.cons.inj (k.eq_of_length (by simp))).1.symm
    exact ⟨Raw.swap_of_ne (key ha) (key hb),Raw.swap_of_ne (key ha) (key hb)⟩
  -- A root of the premise of the contraction that is no copy is a root of the twin.
  have out {y z : Addr} (r : (Raw.dead s (2::x) A ρ (Raw.dead s (3::x) A ρ' h)).concl y ≠ none)
      (n₂ : y ≠ 2::x) (n₃ : y ≠ 3::x) (k : y <:+ z) : Raw.swap a b z = z := by
    have n : y ≠ x := by rintro rfl; exact r g.1.2.2
    have r' : (Raw.twin s x A ρ ρ' h).concl y ≠ none :=
      wconcl_un_ne_none_of r (by simp [URule.digits,n₂,n₃]) g.1.2.2
    have c : (Raw.twin s x A ρ ρ' h).concl x ≠ none := by
      change unOp _ x _ _ x ≠ none
      rw [unOp_self]; exact g.1.2.1
    have no : ¬ x <:+ z := fun l => by
      rcases List.suffix_or_suffix_of_suffix k l with e | e
      · exact n (g.2 y x r' c e)
      · exact n (g.2 x y c r' e).symm
    exact Raw.swap_of_ne (by rintro rfl; exact no xa) (by rintro rfl; exact no xb)
  have w := g.1.1
  have three : (Raw.dead s (3::x) A ρ' h).concl (3::x) ≠ none := by
    have g₂ := (Raw.FGood.dead_parts g.un).1
    cases s
    · exact FGood.and_self (t₁ := h) (t₂ := .wk (1::3::x) A ρ') g₂
    · exact FGood.and_self (t₁ := .wk (0::3::x) A ρ') (t₂ := h) g₂
  have w₂ : (Raw.dead s (3::x) A ρ' h).WF := by cases s <;> [exact w.1; exact w.2.1]
  have o : Disj (Raw.dead s (3::x) A ρ' h).concl (FPT.wk ((if s then 0 else 1)::2::x) A ρ).concl := by
    cases s
    · exact w.2.2.2.2.2.2
    · exact fun z => (w.2.2.2.2.2.2 z).symm
  have mρ : ρ.MarkFree ∧ ρ'.MarkFree := by
    cases s
    · exact ⟨m.2,m.1.2⟩
    · exact ⟨m.1,m.2.1⟩
  have wρ : ρ.WF ∧ ρ.concl ((if s then 0 else 1)::2::x) = none := by
    cases s <;> [exact w.2.1; exact w.1]
  have wρ' : ρ'.WF ∧ ρ'.concl ((if s then 0 else 1)::3::x) = none := by
    cases s <;> [exact w₂.2.1; exact w₂.1]
  have fix₁ : ρ.readdress (Raw.swap a b) = ρ := by
    refine readdress_fixed mρ.1 fun z hz => ?_
    obtain ⟨y,r,k⟩ := FPT.exists_root wρ.1 hz
    obtain ⟨r₁,n₁⟩ := dead_out w r
    refine out r₁ n₁ ?_ k
    rintro rfl
    refine (o (3::x)).elim three fun e => r ?_
    simpa [FPT.concl,addRoot] using e
  have fix₂ : ρ'.readdress (Raw.swap a b) = ρ' := by
    refine readdress_fixed mρ.2 fun z hz => ?_
    obtain ⟨y,r,k⟩ := FPT.exists_root wρ'.1 hz
    obtain ⟨r₁,n₁⟩ := dead_out w₂ r
    have n₂ : y ≠ Raw.live s::2::x := by
      rintro rfl
      cases s
      · exact (w₂.2.2.2.2.2.2 _).elim l2 fun e => r (by simpa [FPT.concl,addRoot,Raw.live] using e)
      · exact (w₂.2.2.2.2.2.2 _).elim (fun e => r (by simpa [FPT.concl,addRoot,Raw.live] using e)) l2
    refine out (dead_in w r₁ n₂) ?_ n₁ k
    rintro rfl
    cases s
    · exact r₁ w.2.2.2.2.1
    · exact r₁ w.2.2.2.2.2.1
  have e₀ := short (z := x) (by simp)
  have e₂ := short (z := 2::x) (by simp)
  have e₃ := short (z := 3::x) (by simp)
  cases s
  · obtain ⟨b₂,b₃⟩ := beside (d := 1) (by simp [Raw.live])
    simp [Raw.twin,Raw.dead,FPT.readdress,fix₁,fix₂,e₀,e₂,e₃,b₂,b₃]
  · obtain ⟨b₂,b₃⟩ := beside (d := 0) (by simp [Raw.live])
    simp [Raw.twin,Raw.dead,FPT.readdress,fix₁,fix₂,e₀,e₂,e₃,b₂,b₃]

end PWS.LKStar.Units.Structural.Weak.Full

/-! ## The scheme of size two -/

namespace PWS.LKStar.Units.Structural.Syn

open PWS.LKStar.Units PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm
open PWS.LKStar.Units.Structural.Weak.Full
open PWS.LKStar.Units.Structural.Weak.Full.Val
open PWS.LKStar.MixFree (PathIn)

variable {p q t : FPT} {𝓜 𝓝 : List RawScheme} {mf : Bool} {Γ : ASeq}

/-- Moves of any raw family are sound, so only the steps have to be found again. -/
theorem presents_step (P : RawPresents mf 𝓜) (h : ∀ S ∈ 𝓜, ∀ p q, S.Step p q → p.MarkFree →
    RawSchemeMove 𝓝 p q) : RawPresents mf 𝓝 := by
  intro Γ p q hp hq op oq mp mq
  refine ⟨fun i => ?_,fun e => ?_⟩
  · refine path_mono (fun a b g _ m => .inl ?_) ((P Γ p q hp hq op oq mp mq).mp i)
    rcases m with ⟨S,l,m⟩ | m
    · exact h S l _ _ m g.2.1
    · exact .inr m
  · exact hubIso_of_full hp hq op oq (raw_path_iso e)

lemma del_bounded (s β : Bool) : (RN.schema (.del s β)).Bounded 2 := by
  cases s <;> cases β <;> exact ⟨by decide,by decide,fun _ => le_rfl⟩
lemma unit_bounded (s : Bool) : (RN.schema (.unit s)).Bounded 2 := by
  cases s <;> exact ⟨by decide,by decide,fun _ => Nat.zero_le _⟩
lemma one_bounded (s : Bool) : (RN.schema (.one s)).Bounded 2 := by
  cases s <;> exact ⟨by decide,by decide,fun _ => Nat.le_succ 1⟩

/-- The exchange is an application of `turn`. -/
lemma turn_twin {s : Bool} {x a b : Addr} {A : Formula} {ρ ρ' h : FPT} {C : Context}
    (g : FGood (C.plug (Raw.twin s x A ρ ρ' h)))
    (g' : FGood (C.plug (Raw.twin s x A ρ ρ' (h.readdress (Raw.swap a b)))))
    (c : (C.plug (Raw.twin s x A ρ ρ' h)).concl =
      (C.plug (Raw.twin s x A ρ ρ' (h.readdress (Raw.swap a b)))).concl)
    (k : (Raw.twin s x A ρ ρ' h).MarkFree) (l2 : h.concl (Raw.live s :: 2 :: x) ≠ none)
    (ha : Raw.live s :: 2 :: x <:+ a) (hb : Raw.live s :: 3 :: x <:+ b) :
    turn.Step (C.plug (Raw.twin s x A ρ ρ' h))
      (C.plug (Raw.twin s x A ρ ρ' (h.readdress (Raw.swap a b)))) := by
  have e := twin_swap (Context.good g) k l2 ha hb
  have k' := (markFree_readdress (Raw.swap a b) _).mpr k
  have snd : ∀ D : Context, D.MarkFree → FGood (D.plug (Raw.twin s x A ρ ρ' h)) →
      FGood (D.plug ((Raw.twin s x A ρ ρ' h).readdress (Raw.swap a b))) →
      (D.plug (Raw.twin s x A ρ ρ' h)).concl =
        (D.plug ((Raw.twin s x A ρ ρ' h).readdress (Raw.swap a b))).concl →
      Weak.Full.Iso (D.plug (Raw.twin s x A ρ ρ' h))
        (D.plug ((Raw.twin s x A ρ ρ' h).readdress (Raw.swap a b))) := by
    rw [e] at k' ⊢
    intro D _ h h' d
    have d' := plug_concl_cancel D h.1 h'.1 d
    exact (Raw.swap_sound (Context.good h) (Context.good h') k k' d' l2 ha hb).context D d' h h'
  exact ⟨⟨(_,Raw.swap a b),(Raw.swap_injective _ _).injOn,snd⟩,fun _ => Raw.twin s x A ρ ρ' h,C,
    rfl,rfl,congrArg C.plug e.symm,g,g',c⟩

lemma turn_exch {s : Bool} (m : (RN.exch s).raw.Step p q) (k : p.MarkFree) : turn.Step p q := by
  obtain ⟨V,θ,C,f,rfl,rfl,g,g',c⟩ := m
  have kk := (markFree_plug.mp k).2
  cases s
  · exact turn_twin (s := false) g g' c kk
      (fun e => nomatch e.symm.trans ((f 2 (by decide)).2.1 _ (.head _)))
      (V.2 _ (.head _)) (V.2 _ (.tail _ (.head _)))
  · exact turn_twin (s := true) g g' c kk
      (fun e => nomatch e.symm.trans ((f 2 (by decide)).2.1 _ (.head _)))
      (V.2 _ (.head _)) (V.2 _ (.tail _ (.head _)))

/-- The parts of the scheme of size two. -/
def part : Unit ⊕ Unit ⊕ (Bool × Bool) ⊕ Bool ⊕ Bool → RawScheme
  | .inl _ => turn
  | .inr (.inl _) => wipeTwo
  | .inr (.inr (.inl (s,β))) => (RN.schema (.del s β)).toRaw 2 (del_bounded s β)
      (rawSchemas_raw _ (RN.mem _)) (rawSchemas_sound _ (RN.mem _))
  | .inr (.inr (.inr (.inl s))) => (RN.schema (.unit s)).toRaw 2 (unit_bounded s)
      (rawSchemas_raw _ (RN.mem _)) (rawSchemas_sound _ (RN.mem _))
  | .inr (.inr (.inr (.inr s))) => (RN.schema (.one s)).toRaw 2 (one_bounded s)
      (rawSchemas_raw _ (RN.mem _)) (rawSchemas_sound _ (RN.mem _))

lemma part_size (i) : (part i).size ≤ 2 := by
  rcases i with _ | _ | ⟨s,β⟩ | s | s
  exacts [Nat.zero_le _,le_rfl,le_rfl,le_rfl,le_rfl]

/-- One raw scheme of size two. -/
def united : RawScheme := RawScheme.merge part 2 part_size

theorem united_presents (mf : Bool) : RawPresents mf [united] := by
  refine presents_step (family_presents mf) fun S l p q m k => .inl ⟨united,List.mem_singleton.mpr rfl,?_⟩
  obtain ⟨n,rfl⟩ := name_of l
  refine RawScheme.merge_step.mpr ?_
  rcases n with s | ⟨s,β⟩ | s | s | s
  · exact ⟨.inl (),turn_exch m k⟩
  · exact ⟨.inr (.inr (.inl (s,β))),m⟩
  · exact ⟨.inr (.inr (.inr (.inl s))),m⟩
  · refine ⟨.inr (.inl ()),?_⟩
    obtain ⟨V,θ,C,f,rfl,rfl,g,g',c⟩ := m
    refine ⟨(s,V.1.addr 0,V.1.form 0,V.1.form 1),
      fun i => if i = 0 then θ 0 else .wk ((if s then 0 else 1)::V.1.addr 0) (V.1.form 0) .star,C,?_⟩
    cases s <;> exact ⟨rfl,rfl,rfl,g,g',c⟩
  · exact ⟨.inr (.inr (.inr (.inr s))),m⟩

end PWS.LKStar.Units.Structural.Syn
