import ProofsWithoutSyntax.LKStarG11SmallFamily

/-! # G11-b: named schemes, and semantics that separate them

`Nm` names the 43 schemes of `mixless`, and `R n p q` lists the instances of scheme `n`. A `Sem`
interprets marked proofs without Mix by sets of states, one relation for each rule, so equal
values stay equal in every context. `needed_of` turns a function that is invariant under the
other schemes and the 24 rotations, and that differs on two proofs with the same combinatorial
proof, into a proof that a scheme is needed. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Syn.Need

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Weak.Marked PWS.LKStar.Weak.Marked.Free
open PWS.LKStar.Weak (addRoot Sole liftCopy liftCopy_eq)

inductive Nm where
  | exchange
  | swap
  | drop
  | o2a
  | o2b
  | ww
  | wun_or0
  | wun_or1
  | wun_or2
  | wun_ctr
  | wmixL
  | wmixR
  | wandL
  | wandR
  | o4
  | o3a
  | o3b
  | o3c
  | o3d
  | m2un_or0
  | m2un_or1
  | m2un_or2
  | m2un_ctr
  | m2side_or0
  | m2side_or1
  | m2side_or2
  | m2side_ctr
  | m2wk
  | m2and
  | m2mixL
  | m2mixR
  | m2andL
  | m2andR
  | m2comm
  | m2idem
  | m3
  | m1R
  | m1L
  | flip
  | exch
  | absorb
  | m6R
  | m6L

def sch : Nm → Schema
  | .exchange => s_exchange
  | .swap => s_swap
  | .drop => s_drop
  | .o2a => s_o2a
  | .o2b => s_o2b
  | .ww => s_ww
  | .wun_or0 => s_wun_or0
  | .wun_or1 => s_wun_or1
  | .wun_or2 => s_wun_or2
  | .wun_ctr => s_wun_ctr
  | .wmixL => s_wmixL
  | .wmixR => s_wmixR
  | .wandL => s_wandL
  | .wandR => s_wandR
  | .o4 => s_o4
  | .o3a => s_o3a
  | .o3b => s_o3b
  | .o3c => s_o3c
  | .o3d => s_o3d
  | .m2un_or0 => s_m2un_or0
  | .m2un_or1 => s_m2un_or1
  | .m2un_or2 => s_m2un_or2
  | .m2un_ctr => s_m2un_ctr
  | .m2side_or0 => s_m2side_or0
  | .m2side_or1 => s_m2side_or1
  | .m2side_or2 => s_m2side_or2
  | .m2side_ctr => s_m2side_ctr
  | .m2wk => s_m2wk
  | .m2and => s_m2and
  | .m2mixL => s_m2mixL
  | .m2mixR => s_m2mixR
  | .m2andL => s_m2andL
  | .m2andR => s_m2andR
  | .m2comm => s_m2comm
  | .m2idem => s_m2idem
  | .m3 => s_m3
  | .m1R => s_m1R
  | .m1L => s_m1L
  | .flip => s_flip
  | .exch => s_exch
  | .absorb => s_absorb
  | .m6R => s_m6R
  | .m6L => s_m6L

theorem mixless_names : mixless = [.exchange, .swap, .drop, .o2a, .o2b, .ww, .wun_or0, .wun_or1, .wun_or2, .wun_ctr, .wmixL, .wmixR, .wandL, .wandR, .o4, .o3a, .o3b, .o3c, .o3d, .m2un_or0, .m2un_or1, .m2un_or2, .m2un_ctr, .m2side_or0, .m2side_or1, .m2side_or2, .m2side_ctr, .m2wk, .m2and, .m2mixL, .m2mixR, .m2andL, .m2andR, .m2comm, .m2idem, .m3, .m1R, .m1L, .flip, .exch, .absorb, .m6R, .m6L].map sch := rfl

/-- The instances of each scheme. -/
inductive R : Nm → MPT → MPT → Prop where
  | exchange {x y : Addr} {A B D E : Formula} {p q : MPT} :
      R .exchange (.wk x (.conj A B) (K y D E p q))
        (.wk y (.conj D E) (K x A B p q))
  | swap {x : Addr} {A B : Formula} {p q : MPT} :
      R .swap (K x A B p q)
        (K x A B q p)
  | drop {x a b : Addr} {A B : Formula} {n : ℕ} {p : MPT} :
      R .drop (K x A B (dax a b n) p)
        (.wk x (.conj A B) (.wk a (.lit n false) (.wk b (.lit n true) p)))
  | o2a {x : Addr} {A : Formula} {p : MPT} :
      R .o2a (.un .ctr x (.wk (2::x) A p))
        (p.readdress (dropCopy x 3))
  | o2b {x : Addr} {A : Formula} {p : MPT} :
      R .o2b (.un .ctr x (.wk (3::x) A p))
        (p.readdress (dropCopy x 2))
  | ww {x y : Addr} {A B : Formula} {p : MPT} :
      R .ww (.wk y B (.wk x A p))
        (.wk x A (.wk y B p))
  | wun_or0 {x y : Addr} {A : Formula} {B : Formula} {p : MPT} (b : y ∉ Inputs (.or₀ B) x) :
      R .wun_or0 (.un (.or₀ B) x (.wk y A p))
        (.wk y A (.un (.or₀ B) x p))
  | wun_or1 {x y : Addr} {A : Formula} {B : Formula} {p : MPT} (b : y ∉ Inputs (.or₁ B) x) :
      R .wun_or1 (.un (.or₁ B) x (.wk y A p))
        (.wk y A (.un (.or₁ B) x p))
  | wun_or2 {x y : Addr} {A : Formula} {p : MPT} (b : y ∉ Inputs .or₂ x) :
      R .wun_or2 (.un .or₂ x (.wk y A p))
        (.wk y A (.un .or₂ x p))
  | wun_ctr {x y : Addr} {A : Formula} {p : MPT} (b : y ∉ Inputs .ctr x) :
      R .wun_ctr (.un .ctr x (.wk y A p))
        (.wk y A (.un .ctr x p))
  | wmixL {x : Addr} {A : Formula} {p q : MPT} :
      R .wmixL (.mix (.wk x A p) q)
        (.wk x A (.mix p q))
  | wmixR {x : Addr} {A : Formula} {p q : MPT} :
      R .wmixR (.mix p (.wk x A q))
        (.wk x A (.mix p q))
  | wandL {x y : Addr} {A : Formula} {p q : MPT} (b : y ≠ 0::x) :
      R .wandL (.and x (.wk y A p) q)
        (.wk y A (.and x p q))
  | wandR {x y : Addr} {A : Formula} {p q : MPT} (b : y ≠ 1::x) :
      R .wandR (.and x p (.wk y A q))
        (.wk y A (.and x p q))
  | o4 {x : Addr} {A B : Formula} {p q : MPT} :
      R .o4 (K x A B p q)
        (.wk x (.conj A B) (.mix p q))
  | o3a {x : Addr} {A : Formula} {p : MPT} :
      R .o3a (.un .or₂ x (.wk (0::x) A p))
        (.un (.or₁ A) x p)
  | o3b {x : Addr} {B : Formula} {p : MPT} :
      R .o3b (.un .or₂ x (.wk (1::x) B p))
        (.un (.or₀ B) x p)
  | o3c {x : Addr} {A B : Formula} {p : MPT} :
      R .o3c (.un (.or₀ B) x (.wk (0::x) A p))
        (.wk x (.disj A B) p)
  | o3d {x : Addr} {A B : Formula} {p : MPT} :
      R .o3d (.un (.or₁ A) x (.wk (1::x) B p))
        (.wk x (.disj A B) p)
  | m2un_or0 {x : Addr} {B : Formula} {p : MPT} :
      R .m2un_or0 (.mark x (.un (.or₀ B) x p))
        (.un (.or₀ B) x (.mark (0::x) p))
  | m2un_or1 {x : Addr} {B : Formula} {p : MPT} :
      R .m2un_or1 (.mark x (.un (.or₁ B) x p))
        (.un (.or₁ B) x (.mark (1::x) p))
  | m2un_or2 {x : Addr} {p : MPT} :
      R .m2un_or2 (.mark x (.un .or₂ x p))
        (.un .or₂ x (.mark (0::x) (.mark (1::x) p)))
  | m2un_ctr {x : Addr} {p : MPT} :
      R .m2un_ctr (.mark x (.un .ctr x p))
        (.un .ctr x (.mark (2::x) (.mark (3::x) p)))
  | m2side_or0 {x y : Addr} {B : Formula} {p : MPT} (n : y ≠ x) :
      R .m2side_or0 (.mark y (.un (.or₀ B) x p))
        (.un (.or₀ B) x (.mark y p))
  | m2side_or1 {x y : Addr} {B : Formula} {p : MPT} (n : y ≠ x) :
      R .m2side_or1 (.mark y (.un (.or₁ B) x p))
        (.un (.or₁ B) x (.mark y p))
  | m2side_or2 {x y : Addr} {p : MPT} (n : y ≠ x) :
      R .m2side_or2 (.mark y (.un .or₂ x p))
        (.un .or₂ x (.mark y p))
  | m2side_ctr {x y : Addr} {p : MPT} (n : y ≠ x) :
      R .m2side_ctr (.mark y (.un .ctr x p))
        (.un .ctr x (.mark y p))
  | m2wk {x y : Addr} {A : Formula} {p : MPT} (n : y ≠ x) :
      R .m2wk (.mark y (.wk x A p))
        (.wk x A (.mark y p))
  | m2and {x : Addr} {p q : MPT} :
      R .m2and (.mark x (.and x p q))
        (.and x (.mark (0::x) p) (.mark (1::x) q))
  | m2mixL {y : Addr} {p q : MPT} (a : p.concl y ≠ none) :
      R .m2mixL (.mark y (.mix p q))
        (.mix (.mark y p) q)
  | m2mixR {y : Addr} {p q : MPT} (a : q.concl y ≠ none) :
      R .m2mixR (.mark y (.mix p q))
        (.mix p (.mark y q))
  | m2andL {x y : Addr} {p q : MPT} (a : p.concl y ≠ none) (n : y ≠ 0::x) :
      R .m2andL (.mark y (.and x p q))
        (.and x (.mark y p) q)
  | m2andR {x y : Addr} {p q : MPT} (a : q.concl y ≠ none) (n : y ≠ 1::x) :
      R .m2andR (.mark y (.and x p q))
        (.and x p (.mark y q))
  | m2comm {x y : Addr} {p : MPT} :
      R .m2comm (.mark y (.mark x p))
        (.mark x (.mark y p))
  | m2idem {x : Addr} {p : MPT} :
      R .m2idem (.mark x (.mark x p))
        (.mark x p)
  | m3 {x : Addr} {A : Formula} {p : MPT} :
      R .m3 (.mark x (.wk x A p))
        (.wk x A p)
  | m1R {x : Addr} {A : Formula} {p q : MPT} :
      R .m1R (.and x (.wk (0::x) A p) q)
        (.and x (.wk (0::x) A p) (.mark (1::x) q))
  | m1L {x : Addr} {B : Formula} {p q : MPT} :
      R .m1L (.and x p (.wk (1::x) B q))
        (.and x (.mark (0::x) p) (.wk (1::x) B q))
  | flip {x y : Addr} {n : ℕ} :
      R .flip (.mark y (.ax x y n))
        (dax x y n)
  | exch {a b x y : Addr} {m n : ℕ} :
      R .exch (.wk a (.lit m false) (.wk b (.lit m true) (dax x y n)))
        (.wk x (.lit n false) (.wk y (.lit n true) (dax a b m)))
  | absorb {x y : Addr} {n : ℕ} {p : MPT} :
      R .absorb (.mix (dax x y n) p)
        (.wk x (.lit n false) (.wk y (.lit n true) p))
  | m6R {x : Addr} {p q : MPT} :
      R .m6R (.and x (.mark (0::x) p) q)
        (.and x (.mark (0::x) p) (.mark (1::x) q))
  | m6L {x : Addr} {p q : MPT} :
      R .m6L (.and x p (.mark (1::x) q))
        (.and x (.mark (0::x) p) (.mark (1::x) q))

lemma instance_of (n : Nm) (V : Val) (θ : ℕ → MPT) (h : (sch n).Legal V θ) :
    R n ((sch n).lhs.fill V θ) ((sch n).rhs.fill V θ) := by
  cases n
  · exact .exchange
  · exact .swap
  · exact .drop
  · exact .o2a
  · exact .o2b
  · exact .ww
  · exact .wun_or0 (fun i => h.1 _ (.head _) (List.mem_singleton.mp i))
  · exact .wun_or1 (fun i => h.1 _ (.head _) (List.mem_singleton.mp i))
  · exact .wun_or2 (fun i => (List.mem_cons.mp i).elim (h.1 _ (.head _)) fun i => h.1 _ (.tail _ (.head _)) (List.mem_singleton.mp i))
  · exact .wun_ctr (fun i => (List.mem_cons.mp i).elim (h.1 _ (.head _)) fun i => h.1 _ (.tail _ (.head _)) (List.mem_singleton.mp i))
  · exact .wmixL
  · exact .wmixR
  · exact .wandL (h.1 _ (List.mem_singleton.mpr rfl))
  · exact .wandR (h.1 _ (List.mem_singleton.mpr rfl))
  · exact .o4
  · exact .o3a
  · exact .o3b
  · exact .o3c
  · exact .o3d
  · exact .m2un_or0
  · exact .m2un_or1
  · exact .m2un_or2
  · exact .m2un_ctr
  · exact .m2side_or0 (h.1 _ (List.mem_singleton.mpr rfl))
  · exact .m2side_or1 (h.1 _ (List.mem_singleton.mpr rfl))
  · exact .m2side_or2 (h.1 _ (List.mem_singleton.mpr rfl))
  · exact .m2side_ctr (h.1 _ (List.mem_singleton.mpr rfl))
  · exact .m2wk (h.1 _ (List.mem_singleton.mpr rfl))
  · exact .m2and
  · exact .m2mixL (live (S := s_m2mixL) h 0 (by decide) (a := v 1) (by simp [s_m2mixL]))
  · exact .m2mixR (live (S := s_m2mixR) h 1 (by decide) (a := v 1) (by simp [s_m2mixR]))
  · exact .m2andL (live (S := s_m2andL) h 0 (by decide) (a := v 1) (by simp [s_m2andL])) (h.1 _ (List.mem_singleton.mpr rfl))
  · exact .m2andR (live (S := s_m2andR) h 1 (by decide) (a := v 1) (by simp [s_m2andR])) (h.1 _ (List.mem_singleton.mpr rfl))
  · exact .m2comm
  · exact .m2idem
  · exact .m3
  · exact .m1R
  · exact .m1L
  · exact .flip
  · exact .exch
  · exact .absorb
  · exact .m6R
  · exact .m6L

/-! ## The criterion -/

variable {p q t u : MPT} {x y z : Addr} {A B : Formula} {r : URule} {Γ : ASeq}

/-- All formulas of the sequent are in `G`. -/
def In (G : Formula → Prop) (Γ : ASeq) : Prop := ∀ z A, Γ z = some A → G A

/-- `G` is closed under immediate subformulas. -/
structure Closed (G : Formula → Prop) : Prop where
  conj : ∀ {A B}, G (.conj A B) → G A ∧ G B
  disj : ∀ {A B}, G (.disj A B) → G A ∧ G B

variable {G : Formula → Prop}

lemma In.un (c : Closed G) (h : MGood (.un r x p)) (k : In G (MPT.un r x p).concl) :
    In G p.concl := by
  intro z A e
  by_cases m : z ∈ Inputs r x
  · have s := k x
    simp only [MPT.concl,unOp_self] at s
    have w := h.1.2.1
    cases r with
    | or₀ B =>
      obtain rfl := List.mem_singleton.mp m
      exact (c.disj (s (.disj A B) (by simpa [URule.seq] using e))).1
    | or₁ B =>
      obtain rfl := List.mem_singleton.mp m
      exact (c.disj (s (.disj B A) (by simpa [URule.seq] using e))).2
    | or₂ =>
      obtain ⟨D,h₀⟩ := Option.ne_none_iff_exists'.mp (URule.input_ne_none w (z:=0::x) (by simp [URule.digits]))
      obtain ⟨F,h₁⟩ := Option.ne_none_iff_exists'.mp (URule.input_ne_none w (z:=1::x) (by simp [URule.digits]))
      have d := c.disj (s (.disj D F) (by simp [URule.seq,h₀,h₁]))
      rcases List.mem_cons.mp m with rfl | m
      · rw [h₀] at e; cases e; exact d.1
      · obtain rfl := List.mem_singleton.mp m
        rw [h₁] at e; cases e; exact d.2
    | ctr =>
      obtain ⟨D,h₀,h₁,l⟩ := ctr_seq_ne_none w
      have d := s D (ctr_seq_eq h₀ h₁ l)
      rcases List.mem_cons.mp m with rfl | m
      · rw [h₀] at e; cases e; exact d
      · obtain rfl := List.mem_singleton.mp m
        rw [h₁] at e; cases e; exact d
  · have n : z ≠ x := by rintro rfl; rw [h.1.2.2] at e; cases e
    exact k z A (by simp only [MPT.concl]; rwa [unOp_of_ne _ _ n m])

lemma In.wk (h : MGood (.wk x B p)) (k : In G (MPT.wk x B p).concl) : In G p.concl := by
  intro z A e
  have n : z ≠ x := by rintro rfl; rw [h.1.2] at e; cases e
  exact k z A (by simp [MPT.concl,addRoot,n,e])

lemma In.andL (c : Closed G) (h : MGood (.and x p q)) (k : In G (MPT.and x p q).concl) :
    In G p.concl := by
  intro z A e
  rcases Small.rootsL h (z := z) (by simp [e]) with rfl | ⟨n,-⟩
  · obtain ⟨B,f⟩ := Option.ne_none_iff_exists'.mp h.1.2.2.2.1
    exact (c.conj (k x (.conj A B) (by simp [MPT.concl,andSeq,andV,e,f]))).1
  · by_cases m : z = 0::x
    · subst m
      obtain ⟨B,f⟩ := Option.ne_none_iff_exists'.mp h.1.2.2.2.1
      exact (c.conj (k x (.conj A B) (by simp [MPT.concl,andSeq,andV,e,f]))).1
    have l : z ≠ x := by rintro rfl; rw [h.1.2.2.2.2.1] at e; cases e
    exact k z A (by rw [Weak.Marked.and_concl_of_ne l m n,e]; rfl)

lemma In.andR (c : Closed G) (h : MGood (.and x p q)) (k : In G (MPT.and x p q).concl) :
    In G q.concl := by
  intro z A e
  by_cases m : z = 1::x
  · subst m
    obtain ⟨B,f⟩ := Option.ne_none_iff_exists'.mp h.1.2.2.1
    exact (c.conj (k x (.conj B A) (by simp [MPT.concl,andSeq,andV,e,f]))).2
  rcases Small.rootsR h (z := z) (by simp [e]) with n | ⟨n,-⟩
  · exact (m n).elim
  have l : z ≠ x := by rintro rfl; rw [h.1.2.2.2.2.2.1] at e; cases e
  have o := (h.1.2.2.2.2.2.2 z).resolve_right (by simp [e])
  exact k z A (by rw [Weak.Marked.and_concl_of_ne l n m,e,o]; rfl)

/-- What the fixed moves and the schemes outside `out` have to preserve. -/
structure Invariant {α : Type} (F : MPT → α) (G : Formula → Prop) (out : Nm → Prop) : Prop where
  ctx : ∀ {p q : MPT} (C : Context), p.concl = q.concl → F p = F q → MGood (C.plug p) →
    F (C.plug p) = F (C.plug q)
  rule : ∀ {n : Nm} {p q : MPT}, ¬ out n → R n p q → MGood p → MGood q → In G p.concl →
    mMixes p = 0 → mMixes q = 0 → p.StarFree → F p = F q
  rot : ∀ {p q : MPT}, Rotation p q → MGood p → MGood q → In G p.concl →
    mMixes p = 0 → F p = F q

lemma plug_in (c : Closed G) {C : Context} (h : MGood (C.plug p)) (m : mMixes (C.plug p) = 0)
    (k : In G (C.plug p).concl) : In G p.concl ∧ mMixes p = 0 := by
  induction C with
  | hole => exact ⟨k,m⟩
  | wk _ _ _ i => exact i h.wk m (k.wk h)
  | un _ _ _ i => exact i h.un m (k.un c h)
  | mark _ _ i => exact i h.mark m k
  | andL _ _ _ i => exact i h.and.1 (Nat.add_eq_zero_iff.mp m).1 (k.andL c h)
  | andR _ _ _ i => exact i h.and.2 (Nat.add_eq_zero_iff.mp m).2 (k.andR c h)
  | mixL => simp [Context.plug,mMixes] at m
  | mixR => simp [Context.plug,mMixes] at m

lemma plug_starFree {C : Context} (h : (C.plug p).StarFree) : p.StarFree := by
  induction C <;> simp_all [Context.plug,MPT.StarFree]

/-- **The criterion.** Two proofs with one combinatorial proof are separated by an invariant of
the rotations and of all schemes but those in `out`. Then no family without the schemes in `out`
presents equality of Mix-free proofs. -/
theorem needed_of {α : Type} {F : MPT → α} {out : Nm → Prop} (I : Invariant F G out)
    (c : Closed G) {a b : Weak.WPT} (ha : Weak.WProves a Γ) (hb : Weak.WProves b Γ)
    (ma : MixFree.wMixes a = 0) (mb : MixFree.wMixes b = 0) (g : In G Γ)
    (e : Weak.HubIso a b) (ne : F (embed a) ≠ F (embed b)) (𝓝 : List Schema)
    (sub : 𝓝 ⊆ mixless) (no : ∀ n, out n → sch n ∉ 𝓝) : ¬ FreePresents 𝓝 := by
  intro P
  obtain ⟨hp,hq,k⟩ := (P Γ a b ha hb ma mb).mp e
  suffices ∀ a b : Subtype (MixlessVertex Γ), Relation.EqvGen
      (fun a b : Subtype (MixlessVertex Γ) => Edge 𝓝 a.val b.val) a b → F a.val = F b.val from
    ne (this _ _ k)
  intro a b k
  induction k with
  | refl => rfl
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j
  | rel a b m =>
    have ga := a.2.1.1.good
    have gb := b.2.1.1.good
    have ia : In G a.val.concl := by rw [a.2.1.1.2.1]; exact g
    have na := a.2.2
    have nb := b.2.2
    have sa : a.val.StarFree := a.2.1.2
    generalize a.val = s at *
    generalize b.val = t at *
    cases m with
    | @scheme _ _ T k m =>
      obtain ⟨C,l,r,m,rfl,rfl⟩ := m
      obtain ⟨V,θ,w,rfl,rfl,gl,gr,cc⟩ := m
      have ex : ∃ n, T = sch n := by
        have k := sub k
        rw [mixless_names] at k
        obtain ⟨n,-,e⟩ := List.mem_map.mp k
        exact ⟨n,e.symm⟩
      obtain ⟨n,rfl⟩ := ex
      have o : ¬ out n := fun o => no n o k
      have pa := plug_in c ga na ia
      have pb := plug_in c gb nb (by rw [← plug_concl C cc]; exact ia)
      exact I.ctx C cc (I.rule o (instance_of n V θ w) gl gr pa.1 pa.2 pb.2 (plug_starFree sa)) ga
    | @perm l r C m =>
      have pa := plug_in c ga na ia
      exact I.ctx C m.sound.2.2.concl.symm (I.rot m m.sound.1 m.good pa.1 pa.2) ga

/-- The case of one scheme. -/
theorem needed_one {α : Type} {F : MPT → α} {n : Nm} (I : Invariant F G (· = n))
    (c : Closed G) {a b : Weak.WPT} (ha : Weak.WProves a Γ) (hb : Weak.WProves b Γ)
    (ma : MixFree.wMixes a = 0) (mb : MixFree.wMixes b = 0) (g : In G Γ)
    (e : Weak.HubIso a b) (ne : F (embed a) ≠ F (embed b)) :
    Needed FreePresents mixless (sch n) := fun 𝓝 s o =>
  needed_of I c ha hb ma mb g e ne 𝓝 s (by rintro _ rfl; exact o)

/-! ## Compositional semantics -/

/-- One relation between states for each rule. -/
structure Sem (σ : Type) where
  ax : Addr → Addr → ℕ → σ → Prop
  un : URule → Addr → σ → σ → Prop
  and : Addr → σ → σ → σ → Prop
  wk : Addr → Formula → σ → σ → Prop
  mark : Addr → σ → σ → Prop

variable {σ : Type} (M : Sem σ)

def Sem.eval : MPT → σ → Prop
  | .ax x y n => M.ax x y n
  | .star | .mix .. => fun _ => False
  | .un r x p => fun s => ∃ u, Sem.eval p u ∧ M.un r x u s
  | .wk x A p => fun s => ∃ u, Sem.eval p u ∧ M.wk x A u s
  | .mark x p => fun s => ∃ u, Sem.eval p u ∧ M.mark x u s
  | .and x p q => fun s => ∃ u v, Sem.eval p u ∧ Sem.eval q v ∧ M.and x u v s

lemma Sem.ctx (C : Context) (e : M.eval p = M.eval q) :
    M.eval (C.plug p) = M.eval (C.plug q) := by
  induction C with
  | hole => exact e
  | _ => rename_i i; simp only [Context.plug,Sem.eval,i]

/-- An action of the permutations of addresses that commutes with the rules. -/
structure Sem.Equivariant (M : Sem σ) where
  act : (Addr ≃ Addr) → σ → σ
  symm : ∀ τ s, act τ (act τ.symm s) = s
  ax : ∀ τ x y n s, M.ax x y n s → M.ax (τ x) (τ y) n (act τ s)
  un : ∀ τ r x u s, (∀ d, τ (d::x) = d::τ x) → M.un r x u s → M.un r (τ x) (act τ u) (act τ s)
  and : ∀ τ x u v s, (∀ d, τ (d::x) = d::τ x) → M.and x u v s →
    M.and (τ x) (act τ u) (act τ v) (act τ s)
  wk : ∀ τ x A u s, M.wk x A u s → M.wk (τ x) A (act τ u) (act τ s)
  mark : ∀ τ x u s, M.mark x u s → M.mark (τ x) (act τ u) (act τ s)

variable {M}

lemma Sem.Equivariant.forward (E : M.Equivariant) {τ : Addr ≃ Addr} (d : Respects τ p) {s : σ}
    (h : M.eval p s) : M.eval (p.readdress τ) (E.act τ s) := by
  induction p generalizing s with
  | ax => exact E.ax _ _ _ _ _ h
  | star | mix => exact h
  | un r x p i =>
    obtain ⟨u,h,k⟩ := h
    exact ⟨_,i (fun y a => d y (.inr a)) h,E.un _ _ _ _ _ (d x (.inl rfl)) k⟩
  | wk x A p i =>
    obtain ⟨u,h,k⟩ := h
    exact ⟨_,i (fun y a => d y a) h,E.wk _ _ _ _ _ k⟩
  | mark x p i =>
    obtain ⟨u,h,k⟩ := h
    exact ⟨_,i (fun y a => d y a) h,E.mark _ _ _ _ k⟩
  | and x p q i j =>
    obtain ⟨u,v,h,h',k⟩ := h
    exact ⟨_,_,i (fun y a => d y (.inr (.inl a))) h,j (fun y a => d y (.inr (.inr a))) h',
      E.and _ _ _ _ _ (d x (.inl rfl)) k⟩

lemma respects_symm {τ : Addr ≃ Addr} (d : Respects τ p) : Respects τ.symm (p.readdress τ) := by
  intro y o k
  have : ∃ z, p.Principals z ∧ y = τ z := by
    clear d
    induction p <;> simp only [MPT.readdress,MPT.Principals] at * <;> grind
  obtain ⟨z,a,rfl⟩ := this
  rw [← d z a k,Equiv.symm_apply_apply,Equiv.symm_apply_apply]

lemma Sem.Equivariant.eval (E : M.Equivariant) {τ : Addr ≃ Addr} (d : Respects τ p) {s : σ} :
    M.eval (p.readdress τ) (E.act τ s) ↔ M.eval p s := by
  refine ⟨fun h => ?_,E.forward d⟩
  have a := E.forward (respects_symm d) h
  rw [readdress_twice] at a
  have i : p.readdress (τ.symm ∘ τ) = p := by
    clear h a d
    induction p <;> simp only [MPT.readdress, Function.comp_apply, Equiv.symm_apply_apply, *]
  rw [i] at a
  have k := E.symm τ.symm s
  rw [Equiv.symm_symm] at k
  rwa [k] at a

/-- Dropping an unused copy is a permutation of addresses. -/
lemma drop_equiv {c : ℕ} (h : MGood p) (s : Sole p.concl x c) : ∃ τ : Addr ≃ Addr,
    Respects τ p ∧ p.readdress (dropCopy x c) = p.readdress τ ∧ τ (c::x) = x ∧
      ∀ z, p.concl z ≠ none → z ≠ c::x → τ z = z := by
  let n := bound p + 1
  have cone (l : Addr) (b : l.length ≤ n) : liftCopy x c n (l++c::x) = l++x := liftCopy_eq x c n l b
  have out {z : Addr} (f : ¬ x <:+ z) : liftCopy x c n z = z := stemMap_of_not _ f
  have root : ∀ z, p.concl z ≠ none → z ≠ c::x → ¬ x <:+ z := fun z m e f => e (s.only z m f)
  have pos (y) (a : p.Principals y) : (∃ l, l.length < n ∧ y = l++c::x) ∨
      (¬ x <:+ y ∧ ∀ d, ¬ x <:+ d::y) := by
    obtain ⟨z,hz,l,rfl⟩ := MPT.exists_root h.1 (MPT.occurs_of_principals a)
    by_cases e : z = c::x
    · subst e
      have g := principal_bound a
      rw [List.length_append] at g
      exact .inl ⟨l,by omega,rfl⟩
    have f := root z hz e
    have up (k : Addr) : ¬ x <:+ k++z := by
      intro i
      rcases List.suffix_or_suffix_of_suffix i (List.suffix_append k z) with i | i
      · exact f i
      · exact e (h.2 _ _ hz s.main (i.trans (List.suffix_cons _ _)))
    exact .inr ⟨up l,fun d => up (d::l)⟩
  have res : Respects (liftCopy x c n) p := by
    intro y a d
    rcases pos y a with ⟨l,b,rfl⟩ | ⟨f,g⟩
    · rw [show d::(l++c::x) = (d::l)++c::x from rfl,cone (d::l) (by simpa using b),cone l b.le]
      rfl
    · rw [out f,out (g d)]
  refine ⟨liftCopy x c n,res,?_,cone [] (by simp),fun z m e => out (root z m e)⟩
  refine readdress_congr h.1 (drop_children h s) res fun z m => ?_
  by_cases e : z = c::x
  · subst e; exact (drop_append x c []).trans (cone [] (by simp)).symm
  · rw [drop_out (root z m e),out (root z m e)]

end PWS.LKStar.Syn.Need
