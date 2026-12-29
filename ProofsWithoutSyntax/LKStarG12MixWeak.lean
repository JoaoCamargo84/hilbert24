import ProofsWithoutSyntax.LKStarG12FieldRot
import ProofsWithoutSyntax.LKStarG12Shape

/-! # c3: a weakening below a Mix

On literals `1`, `2` and `5` a state follows some links. A weakened literal `5` is *high* when the
links that are followed above it do not have both atoms `1` and `2`. Only the two schemes that
move a weakening past Mix can change this. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Field.MixWeak

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Weak.Marked PWS.LKStar.Weak.Marked.Free
open PWS.LKStar.Weak (addRoot)
open PWS.LKStar.Syn hiding Frame Schema.Step
open PWS.LKStar.Syn.Need (Nm R sch In Closed)
open PWS.LKStar.Syn.Need.Act (l d)
open PWS.LKStar.G12.Erase (Real)
open PWS.LKStar.G12.Need (Invariant needed_of)
open Fd

variable {p q t : MPT} {x y z : Addr} {A B : Formula} {r : URule} {Γ : ASeq} {n : ℕ}

abbrev State := Fs Bool (Set ℕ)

def Full (T : Set ℕ) : Prop := 1 ∈ T ∧ 2 ∈ T

def none' : State := ⟨fun _ => ∅,∅⟩

/-- The set `true` holds the ends of links, the set `false` the high literals. -/
def model : Fd Bool (Set ℕ) where
  tr _ := False
  op _ _ a b := a ∨ b
  ext _ _ _ T := T
  conOk _ _ := True
  con _ _ _ := False
  add a b := a ∪ b
  apart _ _ := True
  leaf x y n s := s = none' ∨ s = ⟨fun k => if k then {x,y} else ∅,{n}⟩
  weak _ x A u s := s = ⟨fun k => u.S k ∪ {z | k = false ∧ z = x ∧ A = l 5 ∧ ¬ Full u.T},u.T⟩
  marks b := ¬ b true

theorem laws : model.Laws where
  op_comm _ _ _ := or_comm
  op_assoc _ _ _ _ := or_assoc
  op_none _ _ h := h.elim
  ext_comm _ _ _ := rfl
  ext_assoc _ _ _ _ := rfl
  ext_swap _ _ _ _ _ _ _ := rfl
  ext_add _ _ _ _ _ := rfl
  ext_same _ _ _ _ _ _ _ _ := rfl
  ok_same _ _ := Iff.rfl
  con_same _ _ _ _ _ _ _ _ := Iff.rfl
  add_comm := Set.union_comm
  add_assoc := Set.union_assoc
  apart_symm h := h
  apart_ext _ _ _ _ _ := Iff.rfl
  apart_add _ _ _ := (and_self_iff).symm
  leaf_roots := by
    rintro x y n s k z (rfl | rfl) m
    · exact m.elim
    · cases k <;> simpa using m
  weak_roots := by
    rintro Γ x A u s k z rfl (m | m)
    · exact .inr m
    · exact .inl m.2.1
  leaf_move := by
    rintro σ x y n s (rfl | rfl)
    · exact .inl rfl
    · right
      refine Fs.ext (funext fun k => ?_) rfl
      cases k <;> ext z <;> simp [Fs.move,Equiv.symm_apply_eq]
  weak_move := by
    rintro σ Γ x A u s rfl
    refine Fs.ext (funext fun k => ?_) rfl
    ext z; simp [Fs.move,Equiv.symm_apply_eq]

/-- Literals `1`, `2` with both signs and the literal `5`. -/
def Lit (A : Formula) : Prop := A = l 5 ∨ A = l 1 ∨ A = d 1 ∨ A = l 2 ∨ A = d 2

lemma lit_disj : ¬ Lit (.disj A B) := by simp [Lit,l,d]
lemma lit_conj : ¬ Lit (.conj A B) := by simp [Lit,l,d]
lemma closed_lit : Closed Lit := ⟨fun h => (lit_conj h).elim,fun h => (lit_disj h).elim⟩

lemma no_or (h : MGood (.un r x p)) (i : In Lit (MPT.un r x p).concl) (n : r ≠ .ctr) : False := by
  obtain ⟨C,e⟩ := Option.ne_none_iff_exists'.mp h.un_seq
  have k := i x C e
  simp only [MPT.concl,unOp_self] at e
  cases r with
  | or₀ | or₁ =>
    simp only [URule.seq,Option.map_eq_some_iff] at e
    obtain ⟨a,-,rfl⟩ := e; exact lit_disj k
  | or₂ =>
    simp only [URule.seq] at e
    split at e
    · cases e; exact lit_disj k
    · cases e
  | ctr => exact n rfl

lemma no_and (h : MGood (.and x p q)) (i : In Lit (MPT.and x p q).concl) : False := by
  obtain ⟨A,a⟩ := Option.ne_none_iff_exists'.mp h.1.2.2.1
  obtain ⟨B,b⟩ := Option.ne_none_iff_exists'.mp h.1.2.2.2.1
  exact lit_conj (i x (.conj A B) (by simp [MPT.concl,andSeq,andV,a,b]))

/-- As long as one of the two atoms is missing all literals `5` are high. -/
lemma high (h : MGood p) (i : In Lit p.concl) {u : State} (e : model.eval p u) (f : ¬ Full u.T) :
    ∀ z, p.concl z = some (l 5) → z ∈ u.S false := by
  induction p generalizing u with
  | star => exact e.elim
  | ax x y n =>
    intro z k
    have : l n = l 5 ∨ d n = l 5 := by
      simp only [MPT.concl,axOp] at k
      split_ifs at k <;> cases k
      exact .inl rfl
    have n5 : n = 5 := by simpa [l,d] using this
    subst n5
    have m := i y (.lit 5 true) (by simp [MPT.concl,axOp,Ne.symm h.1])
    simp [Lit,l,d] at m
  | wk x A p ih =>
    obtain ⟨v,e,rfl⟩ := e
    intro z k
    simp only [MPT.concl,addRoot] at k
    split_ifs at k with g
    · cases k; exact .inr ⟨rfl,g,rfl,f⟩
    · exact .inl (ih h.wk (i.wk h) e f z k)
  | mark x p ih => exact ih h.mark i e.1 f
  | un r x p ih =>
    obtain ⟨v,e,rfl⟩ := e
    by_cases g : r = .ctr
    · subst g
      have ih := ih h.un ((PWS.LKStar.G12.Need.in_ctr h).mp i) e f
      intro z k
      by_cases m : z = x
      · subst m
        obtain ⟨C,a,b,-⟩ := Perm.ctr_seq_ne_none h.1.2.1
        rw [mem_un_self]
        have : C = l 5 := by
          simp only [MPT.concl,unOp_self,URule.seq,a,b] at k
          split_ifs at k; exact Option.some.inj k
        exact .inl (ih _ (this ▸ a))
      · have n : z ∉ Inputs .ctr x := by
          intro m'; obtain ⟨c,-,rfl⟩ := List.mem_map.mp m'
          rw [h.child_none h.un_seq] at k; cases k
        simp only [MPT.concl] at k
        rw [unOp_of_ne _ _ m n] at k
        refine (mem_un m).mpr ⟨ih _ k,?_,?_⟩ <;> rintro rfl <;> exact n (by simp [Inputs,URule.digits,Need.i₀,Need.i₁])
    · exact (no_or h i g).elim
  | and x p q => exact (no_and h i).elim
  | mix p q ih jh =>
    obtain ⟨u,v,e,f',-,rfl⟩ := e
    have a := ih h.mix.1 (PWS.LKStar.G12.Need.In.mixL i) e fun k => f ⟨.inl k.1,.inl k.2⟩
    have b := jh h.mix.2 (PWS.LKStar.G12.Need.In.mixR h i) f' fun k => f ⟨.inr k.1,.inr k.2⟩
    intro z k
    refine mem_mix.mpr ⟨id,?_⟩
    simp only [MPT.concl,mixOp] at k
    cases g : p.concl z with
    | some B => rw [g] at k; exact .inl (a z (by rw [g]; exact k))
    | none => rw [g] at k; exact .inr (b z k)

lemma eval_dax {s : State} : model.eval (dax x y n) s ↔ s = none' := by
  constructor
  · rintro ⟨rfl | rfl,m⟩
    · rfl
    · exact (m (show x ∈ ({x,y} : Set Addr) from .inl rfl)).elim
  · rintro rfl; exact ⟨.inl rfl,id⟩

lemma weak_eq {u : State} (h : A ≠ l 5) :
    (⟨fun k => u.S k ∪ {z | k = false ∧ z = x ∧ A = l 5 ∧ ¬ Full u.T},u.T⟩ : State) = u := by
  refine Fs.ext (funext fun k => ?_) rfl
  ext z; simp [h]

lemma d_five : (Formula.lit n true) ≠ l 5 := by simp [l]

lemma weak_ne {u s : State} (h : A ≠ l 5) : model.weak Γ x A u s ↔ s = u := by
  change s = _ ↔ _
  rw [weak_eq h]

/-- Contraction with a weakened copy. -/
lemma copy {c c' : ℕ} (b : Copies c' c) (h : MGood (.un .ctr x (.wk (c'::x) A p)))
    (i : In Lit (MPT.un .ctr x (.wk (c'::x) A p)).concl) {s : State} :
    model.eval (.un .ctr x (.wk (c'::x) A p)) s ↔ model.eval (p.readdress (dropCopy x c)) s := by
  obtain ⟨σ,a,k⟩ := drop laws b h
  have ip := ((PWS.LKStar.G12.Need.in_ctr h).mp i).wk h.un
  have ca := (only_copy b h).2.1
  have same {u : State} (e : model.eval p u) : model.un .ctr x
      ⟨fun k => u.S k ∪ {z | k = false ∧ z = c'::x ∧ A = l 5 ∧ ¬ Full u.T},u.T⟩ = u.move σ := by
    refine k u _ e (fun k z n => by simp [n]) (fun j => ?_) rfl
    have no : c'::x ∉ u.S j := absent laws h.un.wk.1 h.un.1.2 e j
    have hi : A = l 5 → ¬ Full u.T → c::x ∈ u.S false := fun f f' =>
      high h.un.wk ip e f' _ (f ▸ ca)
    rcases b with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp only [model,Set.mem_union,no,false_or] <;>
      cases j <;> simp <;> tauto
  constructor
  · rintro ⟨_,⟨u,e,rfl⟩,rfl⟩
    rw [same e]; exact (a u).mpr e
  · intro e
    rw [← move_symm (u := s) σ] at e ⊢
    have e := (a _).mp e
    exact ⟨_,⟨_,e,rfl⟩,(same e).symm⟩

theorem invariant : Invariant model.eval Lit (fun n => n = .wmixL ∨ n = .wmixR) where
  ctx C c e _ := ctx C c e
  rot e h _ _ _ := rot laws e h
  rule {n p q} real o e h g i _ _ := by
    funext s
    apply propext
    cases e with
    | exchange => exact (real.1 rfl).elim
    | swap => exact (real.2.1 rfl).elim
    | drop => exact (real.2.2 rfl).elim
    | wmixL => exact (o (.inl rfl)).elim
    | wmixR => exact (o (.inr rfl)).elim
    | wun_or0 | wun_or1 | wun_or2 | o3a | o3b | o3c | o3d => exact (no_or h i (by simp)).elim
    | m2un_or0 | m2un_or1 | m2un_or2 | m2side_or0 | m2side_or1 | m2side_or2 =>
      exact (no_or h.mark i (by simp)).elim
    | wandL | wandR | o4 | m1R | m1L | m6R | m6L => exact (no_and h i).elim
    | m2and | m2andL | m2andR => exact (no_and h.mark i).elim
    | o2a | o2b =>
      first | exact copy (.inl ⟨rfl,rfl⟩) h i | exact copy (.inr ⟨rfl,rfl⟩) h i
    | ww =>
      constructor
      all_goals
        rintro ⟨_,⟨u,e,rfl⟩,rfl⟩
        refine ⟨_,⟨u,e,rfl⟩,Fs.ext (funext fun k => ?_) rfl⟩
        simp only [Set.union_right_comm]
    | @wun_ctr x y A p b =>
      have ny : y ≠ x := by
        rintro rfl
        have := h.1.2.2; simp [MPT.concl,addRoot] at this
      have b' : y ≠ 2::x ∧ y ≠ 3::x := by simpa [URule.digits,eq_comm] using b
      have same (u : State) : model.un .ctr x
          ⟨fun k => u.S k ∪ {z | k = false ∧ z = y ∧ A = l 5 ∧ ¬ Full u.T},u.T⟩ =
          ⟨fun k => (model.un .ctr x u).S k ∪ {z | k = false ∧ z = y ∧ A = l 5 ∧ ¬ Full u.T},u.T⟩ := by
        refine Fs.ext (funext fun k => ?_) rfl
        ext z
        rw [Set.mem_union]
        by_cases f : z = x
        · subst f; rw [mem_un_self,mem_un_self]
          simp [model,Need.i₀,Need.i₁,b'.1.symm,b'.2.symm,ny.symm]
        · rw [mem_un f,mem_un f]
          simp only [Set.mem_union,Set.mem_setOf_eq,Need.i₀,Need.i₁]
          have : z = y → z ≠ 2::x ∧ z ≠ 3::x := fun e => e ▸ b'
          tauto
      constructor
      · rintro ⟨_,⟨u,e,rfl⟩,rfl⟩; exact ⟨_,⟨u,e,rfl⟩,same u⟩
      · rintro ⟨_,⟨u,e,rfl⟩,rfl⟩; exact ⟨_,⟨u,e,rfl⟩,(same u).symm⟩
    | @m2un_ctr x p =>
      constructor
      · rintro ⟨⟨u,e,rfl⟩,m⟩
        have m : ¬ (2::x ∈ u.S true ∨ 3::x ∈ u.S true) := fun f => m (mem_un_self.mpr f)
        push Not at m
        exact ⟨u,⟨⟨e,m.2⟩,m.1⟩,rfl⟩
      · rintro ⟨u,⟨⟨e,m⟩,m'⟩,rfl⟩
        exact ⟨⟨u,e,rfl⟩,fun f => (mem_un_self.mp f).elim m' m⟩
    | @m2side_ctr x y p n =>
      have k : y ≠ 2::x ∧ y ≠ 3::x := by
        constructor <;> · rintro rfl; exact h.1.2 (h.mark.child_none h.mark.un_seq _)
      constructor
      · rintro ⟨⟨u,e,rfl⟩,m⟩
        exact ⟨u,⟨e,fun f => m ((mem_un n).mpr ⟨f,k⟩)⟩,rfl⟩
      · rintro ⟨u,⟨e,m⟩,rfl⟩
        exact ⟨⟨u,e,rfl⟩,fun f => m ((mem_un n).mp f).1⟩
    | m2wk n =>
      constructor
      · rintro ⟨⟨u,e,rfl⟩,m⟩
        exact ⟨u,⟨e,fun f => m (.inl f)⟩,rfl⟩
      · rintro ⟨u,⟨e,m⟩,rfl⟩
        exact ⟨⟨u,e,rfl⟩,fun f => f.elim m fun f => by cases f.1⟩
    | @m2mixL y p q a =>
      constructor
      · rintro ⟨⟨u,v,e,f,d,rfl⟩,m⟩
        exact ⟨u,v,⟨e,fun f => m (mem_mix.mpr ⟨id,.inl f⟩)⟩,f,d,rfl⟩
      · rintro ⟨u,v,⟨e,m⟩,f,d,rfl⟩
        exact ⟨⟨u,v,e,f,d,rfl⟩,fun g => (mem_mix.mp g).2.elim m
          (absent laws h.mark.mix.2.1 ((h.mark.1.2.2 y).resolve_left a) f _)⟩
    | @m2mixR y p q a =>
      constructor
      · rintro ⟨⟨u,v,e,f,d,rfl⟩,m⟩
        exact ⟨u,v,e,⟨f,fun f => m (mem_mix.mpr ⟨id,.inr f⟩)⟩,d,rfl⟩
      · rintro ⟨u,v,e,⟨f,m⟩,d,rfl⟩
        exact ⟨⟨u,v,e,f,d,rfl⟩,fun g => (mem_mix.mp g).2.elim
          (absent laws h.mark.mix.1.1 ((h.mark.1.2.2 y).resolve_right a) e _) m⟩
    | m2comm => exact and_right_comm
    | m2idem => exact ⟨fun k => k.1,fun k => ⟨k,k.2⟩⟩
    | @m3 x A p =>
      refine ⟨fun k => k.1,fun k => ⟨k,?_⟩⟩
      obtain ⟨u,e,rfl⟩ := k
      exact fun f => f.elim (absent laws h.mark.wk.1 h.mark.1.2 e _) fun f => by cases f.1
    | @flip x y n =>
      rw [eval_dax]
      constructor
      · rintro ⟨rfl | rfl,m⟩
        · rfl
        · exact (m (show y ∈ ({x,y} : Set Addr) from .inr rfl)).elim
      · rintro rfl; exact ⟨.inl rfl,id⟩
    | @exch a b x y m n =>
      have key {a b x y : Addr} {m n : ℕ} (hm : m ≠ 5) : model.eval (.wk a (.lit m false)
          (.wk b (.lit m true) (dax x y n))) s ↔ s = none' := by
        have a5 : (Formula.lit m false) ≠ l 5 := by simpa [l] using hm
        constructor
        · rintro ⟨_,⟨u,e,f⟩,g⟩
          rw [(weak_ne a5).mp g,(weak_ne d_five).mp f]; exact eval_dax.mp e
        · rintro rfl
          exact ⟨_,⟨_,eval_dax.mpr rfl,(weak_ne d_five).mpr rfl⟩,(weak_ne a5).mpr rfl⟩
      have hm : m ≠ 5 := by
        rintro rfl
        have ne : b ≠ a := by rintro rfl; have := h.1.2; simp [MPT.concl,addRoot] at this
        have := i b (.lit 5 true) (by simp [MPT.concl,addRoot,ne]); simp [Lit,l,d] at this
      have hn : n ≠ 5 := by
        rintro rfl
        have a' := h.wk.1.2
        have b' := h.1.2
        have hy : (dax x y 5).concl y = some (.lit 5 true) := by
          have := h.wk.wk.mark.1; simp [dax,MPT.concl,axOp,Ne.symm this]
        have e₁ : y ≠ b := by rintro rfl; rw [a'] at hy; cases hy
        have e₂ : y ≠ a := by
          rintro rfl; simp only [MPT.concl,addRoot,e₁,if_false] at b'
          have hy' := hy; simp only [dax,MPT.concl] at hy' b'; rw [b'] at hy'; cases hy'
        have hy' := hy; simp only [dax,MPT.concl] at hy'
        have := i y (.lit 5 true) (by simp only [MPT.concl,addRoot,e₁,e₂,if_false]; exact hy')
        simp [Lit,l,d] at this
      rw [key hm,key hn]
    | @absorb x y n p =>
      have hn : n ≠ 5 := by
        rintro rfl
        have := h.mix.1.mark.1
        have := i y (.lit 5 true) (by simp [dax,MPT.concl,mixOp,axOp,Ne.symm this])
        simp [Lit,l,d] at this
      have a5 : (Formula.lit n false) ≠ l 5 := by simpa [l] using hn
      have z (u : State) : model.mix none' u = u := by
        refine Fs.ext (funext fun k => ?_) (Set.empty_union _)
        ext z; rw [mem_mix]; simp [model,none']
      constructor
      · rintro ⟨u,v,e,f,-,rfl⟩
        rw [eval_dax.mp e,z]
        exact ⟨_,⟨v,f,(weak_ne d_five).mpr rfl⟩,(weak_ne a5).mpr rfl⟩
      · rintro ⟨_,⟨u,e,f⟩,g⟩
        rw [(weak_ne a5).mp g,(weak_ne d_five).mp f]
        exact ⟨none',u,eval_dax.mpr rfl,e,trivial,(z u).symm⟩

/-- One of the two exchanges of a weakening with Mix is needed. -/
theorem wmix_needed (𝓝 : List Schema) (sub : 𝓝 ⊆ linear) (a : s_wmixL ∉ 𝓝) (b : s_wmixR ∉ 𝓝) :
    ¬ Presents 𝓝 := by
  obtain ⟨ha,hb,i⟩ := PWS.LKStar.Syn.Need.Check.same_spec (n := 12)
    (a := .mix (.wk [1] (l 5) (.ax [2] [3] 1)) (.ax [4] [5] 2))
    (b := .wk [1] (l 5) (.mix (.ax [2] [3] 1) (.ax [4] [5] 2))) (by decide +kernel)
  refine needed_of invariant closed_lit ha hb ?_ i ?_ 𝓝 sub
    (by rintro _ (rfl | rfl) <;> assumption)
  · intro z A e
    simp only [Weak.WPT.concl,mixOp,addRoot,axOp] at e
    split_ifs at e <;> simp_all [Lit,l,d]
  · intro e
    have k : model.eval (embed (.mix (.wk [1] (l 5) (.ax [2] [3] 1)) (.ax [4] [5] 2)))
        (model.mix ⟨fun k => (if k then {[2],[3]} else ∅) ∪ {z | k = false ∧ z = [1] ∧ l 5 = l 5 ∧ ¬ Full {1}},{1}⟩
          ⟨fun k => if k then {[4],[5]} else ∅,{2}⟩) :=
      ⟨_,_,⟨_,.inr rfl,rfl⟩,.inr rfl,trivial,rfl⟩
    rw [e] at k
    obtain ⟨w,⟨u,v,e₁,e₂,-,rfl⟩,eq⟩ := k
    have T := congrArg Fs.T eq
    have m : ([1] : Addr) ∈ (model.mix (⟨fun k => (if k then {[2],[3]} else ∅) ∪
        {z | k = false ∧ z = [1] ∧ l 5 = l 5 ∧ ¬ Full {1}},{1}⟩ : State)
          ⟨fun k => if k then {[4],[5]} else ∅,{2}⟩).S false := by
      refine mem_mix.mpr ⟨id,.inl (.inr ⟨rfl,rfl,rfl,?_⟩)⟩
      rintro ⟨-,h⟩; simp at h
    rw [eq] at m
    have full : Full (model.mix u v).T := by
      change _ = (model.mix u v).T at T
      rw [← T]; exact ⟨.inl rfl,.inr rfl⟩
    rcases m with m | m
    · rcases (mem_mix.mp m).2 with m | m
      · rcases e₁ with rfl | rfl <;> exact m.elim
      · rcases e₂ with rfl | rfl <;> exact m.elim
    · exact m.2.2.2 full

end PWS.LKStar.G12.Field.MixWeak
