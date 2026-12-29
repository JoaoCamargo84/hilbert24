import ProofsWithoutSyntax.LKStarG12FieldRules
import ProofsWithoutSyntax.LKStarG12Shape

/-! # c3: a mark on a weakened conjunct

A weakened literal `5` may be *ready*. A conjunction with a ready premise may consume an active
root of the other premise. A mark forbids readiness, so exactly the schemes `m3`, `m1R` and `m1L`,
which introduce a mark beside or on a weakened root, change the states. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Field.MarkWeak

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Weak.Marked PWS.LKStar.Weak.Marked.Free
open PWS.LKStar.Weak (addRoot)
open PWS.LKStar.Syn hiding Frame Schema.Step
open PWS.LKStar.Syn.Need (Nm R sch In Closed i₀ i₁)
open PWS.LKStar.Syn.Need.Act (l d)
open PWS.LKStar.G12.Erase (Real)
open PWS.LKStar.G12.Need (Invariant needed_of)
open Fd

variable {p q t : MPT} {x y z : Addr} {A B : Formula} {r : URule} {Γ : ASeq} {n : ℕ}

abbrev State := Fs Bool Unit

def none' : State := ⟨fun _ => ∅,()⟩

/-- Make the root `x` ready. -/
def rdy (x : Addr) (u : State) : State := ⟨fun k => u.S k ∪ {z | k = false ∧ z = x},()⟩

/-- The set `true` holds the ends of links, the set `false` the ready roots. -/
def model : Fd Bool Unit where
  tr _ := False
  op r k a b := match k with
    | true => a ∨ b
    | false => r = .ctr ∧ a ∧ b
  ext _ _ _ _ := ()
  conOk a b := (a true → b true ∨ b false) ∧ (b true → a true ∨ a false)
  con k a b := k = true ∧ (a true ∨ b true)
  add _ _ := ()
  apart _ _ := True
  leaf x y _ s := s = none' ∨ s = ⟨fun k => if k then {x,y} else ∅,()⟩
  weak _ x A u s := s = u ∨ A = l 5 ∧ s = rdy x u
  marks b := ¬ b true ∧ ¬ b false

theorem laws : model.Laws where
  op_comm k a b := by cases k <;> simp only [model] <;> tauto
  op_assoc k a b c := by cases k <;> simp only [model] <;> tauto
  op_none _ _ h := h.elim
  ext_comm _ _ _ := rfl
  ext_assoc _ _ _ _ := rfl
  ext_swap _ _ _ _ _ _ _ := rfl
  ext_add _ _ _ _ _ := rfl
  ext_same _ _ _ _ _ _ _ _ := rfl
  ok_same h h' := by simp only [model,h true id,h false id,h' true id,h' false id]
  con_same k _ _ _ _ _ h h' := by simp only [model,h true id,h' true id]
  add_comm _ _ := rfl
  add_assoc _ _ _ := rfl
  apart_symm h := h
  apart_ext _ _ _ _ _ := Iff.rfl
  apart_add _ _ _ := (and_self_iff).symm
  leaf_roots := by
    rintro x y n s k z (rfl | rfl) m
    · exact m.elim
    · cases k <;> simpa using m
  weak_roots := by
    rintro Γ x A u s k z (rfl | ⟨-,rfl⟩) m
    · exact .inr m
    · exact m.elim .inr fun m => .inl m.2
  leaf_move := by
    rintro σ x y n s (rfl | rfl)
    · exact .inl rfl
    · right
      refine Fs.ext (funext fun k => ?_) rfl
      cases k <;> ext z <;> simp [Fs.move,Equiv.symm_apply_eq]
  weak_move := by
    rintro σ Γ x A u s (rfl | ⟨h,rfl⟩)
    · exact .inl rfl
    · refine .inr ⟨h,Fs.ext (funext fun k => ?_) rfl⟩
      ext z; simp [rdy,Fs.move,Equiv.symm_apply_eq]

lemma same {a b : Bool → Prop} (h : model.Same a b) : model.marks a ↔ model.marks b := by
  simp only [model,h true id,h false id]

/-! ## Ready roots -/

/-- Keep only the ready roots in `V`. -/
def cut (V : Set Addr) (u : State) : State := ⟨fun k => {z | z ∈ u.S k ∧ (k = false → z ∈ V)},()⟩

lemma mem_cut {V : Set Addr} {u : State} {k : Bool} : z ∈ (cut V u).S k ↔ z ∈ u.S k ∧ (k = false → z ∈ V) :=
  Iff.rfl

lemma st_ext {u v : State} (h : ∀ z, z ∈ u.S true ↔ z ∈ v.S true) (h' : ∀ z, z ∈ u.S false ↔ z ∈ v.S false) :
    u = v := by
  refine Fs.ext (funext fun k => ?_) rfl
  cases k <;> ext z
  exacts [h' z,h z]

lemma mem_rdy {u : State} {k : Bool} : z ∈ (rdy x u).S k ↔ z ∈ u.S k ∨ k = false ∧ z = x := Iff.rfl

/-- Readiness can be given up. -/
lemma less {u : State} (e : model.eval p u) (V : Set Addr) : model.eval p (cut V u) := by
  induction p generalizing u V with
  | star => exact e
  | ax x y n =>
    rcases e with rfl | rfl
    · exact .inl (st_ext (fun z => by simp [mem_cut,none']) (fun z => by simp [mem_cut,none']))
    · exact .inr (st_ext (fun z => by simp [mem_cut]) (fun z => by simp [mem_cut]))
  | mark x p i => exact ⟨i e.1 V,fun h => e.2.1 h.1,fun h => e.2.2 h.1⟩
  | wk x A p i =>
    obtain ⟨u,e,rfl | ⟨a,rfl⟩⟩ := e
    · exact ⟨_,i e V,.inl rfl⟩
    · by_cases h : x ∈ V
      · refine ⟨_,i e V,.inr ⟨a,st_ext (fun z => ?_) (fun z => ?_)⟩⟩ <;>
          simp only [mem_cut,mem_rdy] <;> grind
      · refine ⟨_,i e V,.inl ?_⟩
        refine st_ext (fun z => ?_) (fun z => ?_) <;> simp only [mem_cut,mem_rdy] <;> grind
  | un r x p i =>
    obtain ⟨u,e,rfl⟩ := e
    refine ⟨_,i e {z | if z = i₀ r::x ∨ z = i₁ r::x then x ∈ V else z ∈ V},st_ext (fun z => ?_) fun z => ?_⟩
    · rw [mem_cut]
      by_cases f : z = x
      · subst f; rw [mem_un_self,mem_un_self]; simp [model,mem_cut]
      · rw [mem_un f,mem_un f]; simp [mem_cut]
    · rw [mem_cut]
      by_cases f : z = x
      · subst f; rw [mem_un_self,mem_un_self]
        simp only [model,mem_cut,Set.mem_setOf_eq,true_or,or_true,if_true]; tauto
      · rw [mem_un f,mem_un f]
        simp only [mem_cut,Set.mem_setOf_eq,forall_const]
        constructor
        · rintro ⟨⟨a,c⟩,b⟩; exact ⟨⟨a,by rw [if_neg (not_or.mpr c)]; exact b⟩,c⟩
        · rintro ⟨⟨a,b⟩,c⟩; rw [if_neg (not_or.mpr c)] at b; exact ⟨⟨a,c⟩,b⟩
  | mix p q i j =>
    obtain ⟨u,v,e,f,-,rfl⟩ := e
    refine ⟨_,_,i e V,j f V,trivial,st_ext (fun z => ?_) fun z => ?_⟩ <;>
      simp only [mem_cut,mem_mix] <;> tauto
  | and x p q i j =>
    obtain ⟨u,v,e,f,-,c,rfl⟩ := e
    refine ⟨_,_,i e (V ∪ {0::x}),j f (V ∪ {1::x}),trivial,?_,st_ext (fun z => ?_) fun z => ?_⟩
    · constructor
      · exact fun a => (c.1 a.1).imp (fun b => ⟨b,by simp⟩) fun b => ⟨b,fun _ => .inr rfl⟩
      · exact fun a => (c.2 a.1).imp (fun b => ⟨b,by simp⟩) fun b => ⟨b,fun _ => .inr rfl⟩
    · rw [mem_cut]
      by_cases f : z = x
      · subst f; rw [mem_and_self,mem_and_self]; simp [model,mem_cut,Fs.b]
      · rw [mem_and f,mem_and f]; simp [mem_cut]
    · rw [mem_cut]
      by_cases f : z = x
      · subst f; rw [mem_and_self,mem_and_self]; simp [model]
      · rw [mem_and f,mem_and f]; simp only [mem_cut]
        have a : z ≠ 0::x → z ≠ 1::x → ((z ∈ V ∪ {0::x} ↔ z ∈ V) ∧ (z ∈ V ∪ {1::x} ↔ z ∈ V)) := by
          intro a b; simp [a,b]
        constructor
        · rintro ⟨⟨a₁,a₂,a₃,a₄⟩,b⟩
          exact ⟨a₁,a₂.imp (fun h => ⟨h,fun _ => .inl (b trivial)⟩) (fun h => ⟨h,fun _ => .inl (b trivial)⟩),a₃,a₄⟩
        · rintro ⟨a₁,a₂,a₃,a₄⟩
          have a := a a₃ a₄
          rcases a₂ with a₂ | a₂
          · exact ⟨⟨a₁,.inl a₂.1,a₃,a₄⟩,fun _ => a.1.mp (a₂.2 trivial)⟩
          · exact ⟨⟨a₁,.inr a₂.1,a₃,a₄⟩,fun _ => a.2.mp (a₂.2 trivial)⟩

/-- Only literals `5` are ready. -/
lemma ready (h : MGood p) {u : State} (e : model.eval p u) (m : z ∈ u.S false) :
    p.concl z = some (l 5) := by
  induction p generalizing u z with
  | star => exact e.elim
  | ax x y n => rcases e with rfl | rfl <;> exact absurd m (by simp [none'])
  | mark x p i => exact i h.mark e.1 m
  | wk x A p i =>
    have old {u : State} (e : model.eval p u) (m : z ∈ u.S false) :
        (MPT.wk x A p).concl z = some (l 5) := by
      have k := i h.wk e m
      have : z ≠ x := by rintro rfl; rw [h.1.2] at k; cases k
      simpa [MPT.concl,addRoot,this] using k
    obtain ⟨u,e,rfl | ⟨rfl,rfl⟩⟩ := e
    · exact old e m
    · rcases m with m | m
      · exact old e m
      · simp [MPT.concl,addRoot,show z = x from m.2]
  | un r x p i =>
    obtain ⟨u,e,rfl⟩ := e
    by_cases f : z = x
    · subst f
      obtain ⟨rfl,a,-⟩ := mem_un_self.mp m
      obtain ⟨C,b,c,k⟩ := Perm.ctr_seq_ne_none h.1.2.1
      have := i h.un e a
      change p.concl (2::z) = _ at this
      rw [b] at this; cases this
      simp [MPT.concl,URule.seq,b,c]; rfl
    · obtain ⟨a,b,c⟩ := (mem_un f).mp m
      have k := i h.un e a
      simp only [MPT.concl]
      rw [unOp_of_ne _ _ f (by cases r <;> simpa [URule.digits,i₀,i₁] using (by
        first | exact b | exact c | exact ⟨b,c⟩))]
      exact k
  | mix p q i j =>
    obtain ⟨u,v,e,f,-,rfl⟩ := e
    rcases (mem_mix.mp m).2 with m | m
    · simp [MPT.concl,mixOp,i h.mix.1 e m]
    · have k := j h.mix.2 f m
      have := (h.1.2.2 z).resolve_right (by simp [k])
      simp [MPT.concl,mixOp,this,k]
  | and x p q i j =>
    obtain ⟨u,v,e,f,-,-,rfl⟩ := e
    by_cases g : z = x
    · subst g; exact absurd (mem_and_self.mp m).2 (by simp [model])
    · obtain ⟨-,m,a,b⟩ := (mem_and g).mp m
      rw [Weak.Marked.and_concl_of_ne g a b]
      rcases m with m | m
      · rw [i h.and.1 e m]; rfl
      · have k := j h.and.2 f m
        rw [(h.1.2.2.2.2.2.2 z).resolve_right (by simp [k]),k]; rfl

/-! ## The schemes -/

/-- The negation of the literal `5` does not occur. -/
def No5 : Formula → Prop
  | .lit n b => ¬ (n = 5 ∧ b = true)
  | .conj A B | .disj A B => No5 A ∧ No5 B

lemma closed_no5 : Closed No5 := ⟨fun h => h,fun h => h⟩

lemma eval_dax {s : State} : model.eval (dax x y n) s ↔ s = none' := by
  constructor
  · rintro ⟨rfl | rfl,m⟩
    · rfl
    · exact (m.1 (show x ∈ ({x,y} : Set Addr) from .inl rfl)).elim
  · rintro rfl; exact ⟨.inl rfl,id,id⟩

lemma weak_ne {u s : State} (h : A ≠ l 5) : model.weak Γ x A u s ↔ s = u :=
  ⟨fun k => k.resolve_right fun k => h k.1,.inl⟩

/-- Contraction with a weakened copy. -/
lemma copy {c c' : ℕ} (b : Copies c' c) (h : MGood (.un .ctr x (.wk (c'::x) A p))) {s : State} :
    model.eval (.un .ctr x (.wk (c'::x) A p)) s ↔ model.eval (p.readdress (dropCopy x c)) s := by
  obtain ⟨σ,a,k⟩ := drop laws b h
  have ca := (only_copy b h).2.1
  have cc : c::x ≠ c'::x := by rcases b with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  have no {u : State} (e : model.eval p u) (j) : c'::x ∉ u.S j :=
    absent laws h.un.wk.1 h.un.1.2 e j
  -- without a new ready root the other copy is not ready either
  have none {u : State} (e : model.eval p u) (r : c::x ∉ u.S false) : model.un .ctr x u = u.move σ := by
    refine k u _ e (fun _ _ _ => Iff.rfl) (fun j => ?_) rfl
    have := no e j
    rcases b with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> cases j <;> simp only [model] <;> tauto
  have some_ {u : State} (e : model.eval p u) : model.un .ctr x (rdy (c'::x) u) = u.move σ := by
    refine k u _ e (fun j z n => by simp [mem_rdy,n]) (fun j => ?_) rfl
    have := no e j
    rcases b with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> cases j <;> simp only [model,mem_rdy] <;> simp <;> tauto
  constructor
  · rintro ⟨w,⟨u,e,g | ⟨-,g⟩⟩,rfl⟩ <;> rw [g]
    · have : model.un .ctr x u = model.un .ctr x (cut {c::x}ᶜ u) := by
        have n₁ := no e false
        refine st_ext (fun z => ?_) fun z => ?_ <;> by_cases f : z = x
        · subst f; rw [mem_un_self,mem_un_self]; simp [model,mem_cut]
        · rw [mem_un f,mem_un f]; simp [mem_cut]
        · subst f; rw [mem_un_self,mem_un_self]
          rcases b with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [model,mem_cut,i₀,i₁,n₁]
        · rw [mem_un f,mem_un f]
          simp only [mem_cut,i₀,i₁,Set.mem_compl_iff,Set.mem_singleton_iff]
          rcases b with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> tauto
      have lost : c::x ∉ (cut {c::x}ᶜ u).S false := by
        rw [mem_cut]; rintro ⟨-,m⟩; exact m rfl rfl
      rw [this,none (less e _) lost]
      exact (a _).mpr (less e _)
    · rw [some_ e]; exact (a u).mpr e
  · intro e
    rw [← move_symm (u := s) σ] at e ⊢
    have e := (a _).mp e
    by_cases r : c::x ∈ (s.move σ.symm).S false
    · have : A = l 5 := by
        have := ready h.un.wk e r; rw [ca] at this; exact Option.some.inj this
      exact ⟨_,⟨_,e,.inr ⟨this,rfl⟩⟩,(some_ e).symm⟩
    · exact ⟨_,⟨_,e,.inl rfl⟩,(none e r).symm⟩

lemma un_rdy {u : State} (n : y ≠ x) (a : y ≠ i₀ r::x) (b : y ≠ i₁ r::x) :
    model.un r x (rdy y u) = rdy y (model.un r x u) := by
  refine Fs.ext (funext fun k => ?_) rfl
  ext z
  rw [mem_rdy]
  by_cases f : z = x
  · subst f; rw [mem_un_self,mem_un_self]
    simp only [mem_rdy,a.symm,b.symm,n.symm,and_false,or_false]
  · rw [mem_un f,mem_un f,mem_rdy]
    have : z = y → z ≠ i₀ r::x ∧ z ≠ i₁ r::x := fun e => e ▸ ⟨a,b⟩
    tauto

lemma wk_un (h : MGood (.un r x (.wk y A p))) (b : y ∉ Inputs r x) {s : State} :
    model.eval (.un r x (.wk y A p)) s ↔ model.eval (.wk y A (.un r x p)) s := by
  have i : Indep x y := by
    have n : y ≠ x := by rintro rfl; have := h.1.2.2; simp [MPT.concl,addRoot] at this
    refine roots_indep h.2 h.un_seq ?_ n.symm
    simp only [MPT.concl]; rw [unOp_of_ne _ _ n b]; simp [addRoot]
  have e (u : State) := un_rdy (u := u) (r := r) i.ne.symm (i.cons_ne _).symm (i.cons_ne _).symm
  constructor
  · rintro ⟨w,⟨u,k,g | ⟨a,g⟩⟩,rfl⟩ <;> rw [g]
    exacts [⟨_,⟨u,k,rfl⟩,.inl rfl⟩,⟨_,⟨u,k,rfl⟩,.inr ⟨a,e u⟩⟩]
  · rintro ⟨_,⟨u,k,rfl⟩,rfl | ⟨a,rfl⟩⟩
    exacts [⟨_,⟨u,k,.inl rfl⟩,rfl⟩,⟨_,⟨u,k,.inr ⟨a,rfl⟩⟩,(e u).symm⟩]

lemma mix_rdy {u v : State} : model.mix (rdy y u) v = rdy y (model.mix u v) := by
  refine Fs.ext (funext fun k => ?_) rfl
  ext z; rw [mem_rdy,mem_mix,mem_mix,mem_rdy]; simp only [model]; tauto

lemma mix_swap {u v : State} : model.mix u v = model.mix v u := by
  refine Fs.ext (funext fun k => ?_) rfl
  ext z; rw [mem_mix,mem_mix,or_comm]

lemma and_rdyL {u v : State} (a : y ≠ x) (b : y ≠ 0::x) (c : y ≠ 1::x) :
    model.and x (rdy y u) v = rdy y (model.and x u v) := by
  refine Fs.ext (funext fun k => ?_) rfl
  ext z; rw [mem_rdy]
  by_cases f : z = x
  · subst f; rw [mem_and_self,mem_and_self]; simp [model,Fs.b,mem_rdy,a.symm]
  · rw [mem_and f,mem_and f,mem_rdy]; simp only [model]
    have : z = y → z ≠ 0::x ∧ z ≠ 1::x := fun e => e ▸ ⟨b,c⟩
    tauto

lemma and_rdyR {u v : State} (a : y ≠ x) (b : y ≠ 0::x) (c : y ≠ 1::x) :
    model.and x u (rdy y v) = rdy y (model.and x u v) := by
  refine Fs.ext (funext fun k => ?_) rfl
  ext z; rw [mem_rdy]
  by_cases f : z = x
  · subst f; rw [mem_and_self,mem_and_self]; simp [model,Fs.b,mem_rdy,a.symm]
  · rw [mem_and f,mem_and f,mem_rdy]; simp only [model]
    have : z = y → z ≠ 0::x ∧ z ≠ 1::x := fun e => e ▸ ⟨b,c⟩
    tauto

lemma b_rdy {u : State} (n : z ≠ y) : (rdy y u).b z = u.b z := by
  funext k; simp [Fs.b,mem_rdy,n]

/-- Dropping the readiness of the inputs of a rule does not change its conclusion when they are
not joined. -/
lemma un_cut {u : State} {V : Set Addr} (hV : ∀ z, z ≠ i₀ r::x → z ≠ i₁ r::x → z ∈ V)
    (h : ¬ (r = .ctr ∧ i₀ r::x ∈ u.S false ∧ i₁ r::x ∈ u.S false)) :
    model.un r x (cut V u) = model.un r x u := by
  refine st_ext (fun z => ?_) fun z => ?_ <;> by_cases f : z = x
  · subst f; rw [mem_un_self,mem_un_self]; simp [model,mem_cut]
  · rw [mem_un f,mem_un f]; simp [mem_cut]
  · subst f; rw [mem_un_self,mem_un_self]
    exact iff_of_false (fun m => h ⟨m.1,m.2.1.1,m.2.2.1⟩) h
  · rw [mem_un f,mem_un f]
    simp only [mem_cut]
    have := hV z; tauto

lemma and_cut {u v : State} {V W : Set Addr} (hV : ∀ z, z ≠ 0::x → z ∈ V) (hW : ∀ z, z ≠ 1::x → z ∈ W) :
    model.and x (cut V u) (cut W v) = model.and x u v := by
  refine st_ext (fun z => ?_) fun z => ?_ <;> by_cases f : z = x
  · subst f; rw [mem_and_self,mem_and_self]; simp [model,Fs.b,mem_cut]
  · rw [mem_and f,mem_and f]; simp [mem_cut]
  · subst f; rw [mem_and_self,mem_and_self]; simp [model]
  · rw [mem_and f,mem_and f]
    simp only [mem_cut]
    have a := hV z
    have b := hW z
    tauto

lemma lit_ne {n : ℕ} (h : No5 (.lit n true)) : Formula.lit n false ≠ l 5 ∧ Formula.lit n true ≠ l 5 := by
  have : n ≠ 5 := by simpa [No5] using h
  simp [l,this]

lemma un_none (h : MGood (.un r x p)) {u : State} (e : model.eval p u) {d : ℕ}
    (n : d::x ∉ Inputs r x) (j) : d::x ∉ u.S j := by
  refine absent laws h.un.1 ?_ e j
  have := h.child_none h.un_seq d
  simp only [MPT.concl] at this
  rwa [unOp_of_ne _ _ (cons_ne_self _ _) n] at this

/-- A mark on the root of a unary rule. -/
lemma mark_root (h : MGood (.mark x (.un r x p))) {s : State} :
    model.eval (.mark x (.un r x p)) s ↔
      ∃ u, (model.eval p u ∧ model.marks (u.b (i₀ r::x)) ∧ model.marks (u.b (i₁ r::x))) ∧
        s = model.un r x u := by
  constructor
  · rintro ⟨⟨u,e,rfl⟩,m⟩
    have m₁ : ¬ (i₀ r::x ∈ u.S true ∨ i₁ r::x ∈ u.S true) := fun f => m.1 (mem_un_self.mpr f)
    push Not at m₁
    have m₂ : ¬ (r = .ctr ∧ i₀ r::x ∈ u.S false ∧ i₁ r::x ∈ u.S false) := fun f => m.2 (mem_un_self.mpr f)
    refine ⟨cut {i₀ r::x,i₁ r::x}ᶜ u,⟨less e _,⟨fun f => m₁.1 f.1,fun f => f.2 rfl (by simp)⟩,
      fun f => m₁.2 f.1,fun f => f.2 rfl (by simp)⟩,(un_cut (fun z a b => by simp [a,b]) m₂).symm⟩
  · rintro ⟨u,⟨e,m,m'⟩,rfl⟩
    exact ⟨⟨u,e,rfl⟩,fun f => (mem_un_self.mp f).elim m.1 m'.1,fun f => m.2 (mem_un_self.mp f).2.1⟩

lemma eval_K (h : MGood (K x A B p q)) (g : MGood (.wk x (.conj A B) (.mix p q))) {s : State} :
    model.eval (K x A B p q) s ↔ model.eval (.wk x (.conj A B) (.mix p q)) s := by
  have ap := g.apart
  have fr {t : MPT} {u : State} (gt : t.WF) (e : model.eval t u)
      (d : ∀ z, t.concl z ≠ none → (MPT.mix p q).concl z ≠ none) (j) :
      x ∉ u.S j ∧ 0::x ∉ u.S j ∧ 1::x ∉ u.S j := by
    refine ⟨?_,?_,?_⟩ <;> intro m <;> have k := ap _ (d _ (roots laws gt e m))
    · exact k.ne rfl
    · exact k.1 (List.suffix_cons _ _)
    · exact k.1 (List.suffix_cons _ _)
  have key {u v u' v' : State} (e : model.eval p u) (f : model.eval q v)
      (hu : u' = u ∨ u' = rdy (0::x) u) (hv : v' = v ∨ v' = rdy (1::x) v) :
      model.conOk (u'.b (0::x)) (v'.b (1::x)) ∧ model.and x u' v' = model.mix u v := by
    have a := fr g.wk.mix.1.1 e fun z m => mix_ne_none_left m
    have b := fr g.wk.mix.2.1 f fun z m => mix_ne_none_right m
    have a' : 0::x ∉ u'.S true ∧ ∀ j z, z ≠ 0::x → (z ∈ u'.S j ↔ z ∈ u.S j) := by
      rcases hu with rfl | rfl
      · exact ⟨(a _).2.1,fun _ _ _ => Iff.rfl⟩
      · exact ⟨fun m => m.elim (a _).2.1 (by simp),fun j z n => by simp [mem_rdy,n]⟩
    have b' : 1::x ∉ v'.S true ∧ ∀ j z, z ≠ 1::x → (z ∈ v'.S j ↔ z ∈ v.S j) := by
      rcases hv with rfl | rfl
      · exact ⟨(b _).2.2,fun _ _ _ => Iff.rfl⟩
      · exact ⟨fun m => m.elim (b _).2.2 (by simp),fun j z n => by simp [mem_rdy,n]⟩
    refine ⟨⟨fun m => (a'.1 m).elim,fun m => (b'.1 m).elim⟩,Fs.ext (funext fun k => ?_) rfl⟩
    ext z
    rw [mem_mix]
    by_cases f : z = x
    · subst f; rw [mem_and_self]
      refine iff_of_false (fun m => m.2.2.elim a'.1 b'.1) fun m => m.2.elim (a k).1 (b k).1
    · rw [mem_and f]
      have h₀ : z = 0::x → z ∉ u.S k ∧ z ∉ v.S k := fun e => e ▸ ⟨(a k).2.1,(b k).2.1⟩
      have h₁ : z = 1::x → z ∉ u.S k ∧ z ∉ v.S k := fun e => e ▸ ⟨(a k).2.2,(b k).2.2⟩
      have a'' := a'.2 k z
      have b'' := b'.2 k z
      tauto
  constructor
  · rintro ⟨u',v',⟨u,e,a⟩,⟨v,f,b⟩,-,-,rfl⟩
    exact ⟨_,⟨u,v,e,f,trivial,rfl⟩,.inl (key e f (a.imp_right (·.2)) (b.imp_right (·.2))).2⟩
  · rintro ⟨w,⟨u,v,e,f,-,rfl⟩,a⟩
    rw [(weak_ne (by simp [l])).mp a]
    have := key e f (.inl rfl) (.inl rfl)
    exact ⟨u,v,⟨u,e,.inl rfl⟩,⟨v,f,.inl rfl⟩,trivial,this.1,this.2.symm⟩

lemma un_or {r r' : URule} {u : State} (h : r ≠ .ctr) (h' : r' ≠ .ctr) :
    model.un r x u = model.un r' x u := by
  have i : i₀ r = i₀ r' ∧ i₁ r = i₁ r' := by cases r <;> cases r' <;> simp_all [i₀,i₁]
  refine Fs.ext (funext fun k => ?_) rfl
  ext z; by_cases f : z = x
  · subst f; rw [mem_un_self,mem_un_self,i.1,i.2]; cases k <;> simp [model,h,h']
  · rw [mem_un f,mem_un f,i.1,i.2]

lemma un_or_rdy {u : State} (h : r ≠ .ctr) (e : y = i₀ r::x ∨ y = i₁ r::x) (n : ∀ j, y ∉ u.S j) :
    model.un r x (rdy y u) = model.un r x u := by
  refine st_ext (fun z => ?_) fun z => ?_ <;> by_cases f : z = x
  · subst f; rw [mem_un_self,mem_un_self]; simp [model,mem_rdy]
  · rw [mem_un f,mem_un f]; simp [mem_rdy]
  · subst f; rw [mem_un_self,mem_un_self]; simp [model,h]
  · rw [mem_un f,mem_un f,mem_rdy]
    have := n false
    constructor
    · rintro ⟨a | ⟨-,rfl⟩,b,c⟩
      · exact ⟨a,b,c⟩
      · exact (e.elim b c).elim
    · rintro ⟨a,b⟩; exact ⟨.inl a,b⟩

lemma un_idle {u : State} (h : r ≠ .ctr) (n : ∀ j, x ∉ u.S j) (n₀ : ∀ j, 0::x ∉ u.S j)
    (n₁ : ∀ j, 1::x ∉ u.S j) : model.un r x u = u := by
  have i : i₀ r = 0 ∧ i₁ r = 1 := by cases r <;> simp_all [i₀,i₁]
  refine Fs.ext (funext fun k => ?_) rfl
  ext z; by_cases f : z = x
  · subst f; rw [mem_un_self,i.1,i.2]; cases k <;> simp [model,h,n,n₀,n₁]
  · rw [mem_un f,i.1,i.2]
    refine ⟨fun a => a.1,fun a => ⟨a,?_,?_⟩⟩ <;> rintro rfl
    exacts [n₀ k a,n₁ k a]

set_option maxHeartbeats 1000000 in
theorem invariant : Invariant model.eval No5 (fun n => n = .m3 ∨ n = .m1R ∨ n = .m1L) where
  ctx C c e _ := ctx C c e
  rot e h _ _ _ := rot laws e h
  rule {n p q} real o e h g i _ _ := by
    funext s
    apply propext
    cases e with
    | exchange => exact (real.1 rfl).elim
    | swap => exact (real.2.1 rfl).elim
    | drop => exact (real.2.2 rfl).elim
    | m3 => exact (o (.inl rfl)).elim
    | m1R => exact (o (.inr (.inl rfl))).elim
    | m1L => exact (o (.inr (.inr rfl))).elim
    | o2a => exact copy (.inl ⟨rfl,rfl⟩) h
    | o2b => exact copy (.inr ⟨rfl,rfl⟩) h
    | wun_or0 b | wun_or1 b | wun_or2 b | wun_ctr b => exact wk_un h b
    | @ww x y A B p =>
      have c (u : State) : rdy y (rdy x u) = rdy x (rdy y u) :=
        st_ext (fun z => by simp only [mem_rdy]; tauto) fun z => by simp only [mem_rdy]; tauto
      constructor
      · rintro ⟨w,⟨u,e,f | ⟨a,f⟩⟩,k | ⟨b,k⟩⟩ <;> rw [k,f]
        exacts [⟨_,⟨u,e,.inl rfl⟩,.inl rfl⟩,⟨_,⟨u,e,.inr ⟨b,rfl⟩⟩,.inl rfl⟩,
          ⟨_,⟨u,e,.inl rfl⟩,.inr ⟨a,rfl⟩⟩,⟨_,⟨u,e,.inr ⟨b,rfl⟩⟩,.inr ⟨a,c u⟩⟩]
      · rintro ⟨w,⟨u,e,f | ⟨a,f⟩⟩,k | ⟨b,k⟩⟩ <;> rw [k,f]
        exacts [⟨_,⟨u,e,.inl rfl⟩,.inl rfl⟩,⟨_,⟨u,e,.inr ⟨b,rfl⟩⟩,.inl rfl⟩,
          ⟨_,⟨u,e,.inl rfl⟩,.inr ⟨a,rfl⟩⟩,⟨_,⟨u,e,.inr ⟨b,rfl⟩⟩,.inr ⟨a,(c u).symm⟩⟩]
    | wmixL =>
      constructor
      · rintro ⟨w,v,⟨u,e,f | ⟨a,f⟩⟩,k,-,rfl⟩ <;> rw [f]
        exacts [⟨_,⟨u,v,e,k,trivial,rfl⟩,.inl rfl⟩,⟨_,⟨u,v,e,k,trivial,rfl⟩,.inr ⟨a,mix_rdy⟩⟩]
      · rintro ⟨w,⟨u,v,e,k,-,rfl⟩,f | ⟨a,f⟩⟩ <;> rw [f]
        exacts [⟨_,v,⟨u,e,.inl rfl⟩,k,trivial,rfl⟩,⟨_,v,⟨u,e,.inr ⟨a,rfl⟩⟩,k,trivial,mix_rdy.symm⟩]
    | wmixR =>
      have mr {y} {u v : State} : model.mix u (rdy y v) = rdy y (model.mix u v) := by
        rw [mix_swap,mix_rdy,mix_swap]
      constructor
      · rintro ⟨u,w,e,⟨v,k,f | ⟨a,f⟩⟩,-,rfl⟩ <;> rw [f]
        exacts [⟨_,⟨u,v,e,k,trivial,rfl⟩,.inl rfl⟩,⟨_,⟨u,v,e,k,trivial,rfl⟩,.inr ⟨a,mr⟩⟩]
      · rintro ⟨w,⟨u,v,e,k,-,rfl⟩,f | ⟨a,f⟩⟩ <;> rw [f]
        exacts [⟨u,_,e,⟨v,k,.inl rfl⟩,trivial,rfl⟩,⟨u,_,e,⟨v,k,.inr ⟨a,rfl⟩⟩,trivial,mr.symm⟩]
    | @wandL x y A p q b =>
      have r : (MPT.wk y A p).concl y ≠ none := by simp [MPT.concl,addRoot]
      have a : y ≠ x := by rintro rfl; exact r h.1.2.2.2.2.1
      have c : y ≠ 1::x := by
        rintro rfl; exact (h.1.2.2.2.2.2.2 _).elim r h.1.2.2.2.1
      constructor
      · rintro ⟨w,v,⟨u,e,f | ⟨a',f⟩⟩,k,-,j,rfl⟩ <;> rw [f] at j ⊢
        · exact ⟨_,⟨u,v,e,k,trivial,j,rfl⟩,.inl rfl⟩
        · rw [b_rdy b.symm] at j
          exact ⟨_,⟨u,v,e,k,trivial,j,rfl⟩,.inr ⟨a',and_rdyL a b c⟩⟩
      · rintro ⟨w,⟨u,v,e,k,-,j,rfl⟩,f | ⟨a',f⟩⟩ <;> rw [f]
        · exact ⟨_,v,⟨u,e,.inl rfl⟩,k,trivial,j,rfl⟩
        · exact ⟨_,v,⟨u,e,.inr ⟨a',rfl⟩⟩,k,trivial,by rw [b_rdy b.symm]; exact j,(and_rdyL a b c).symm⟩
    | @wandR x y A p q b =>
      have r : (MPT.wk y A q).concl y ≠ none := by simp [MPT.concl,addRoot]
      have a : y ≠ x := by rintro rfl; exact r h.1.2.2.2.2.2.1
      have c : y ≠ 0::x := by
        rintro rfl; exact (h.1.2.2.2.2.2.2 _).elim h.1.2.2.1 r
      constructor
      · rintro ⟨u,w,e,⟨v,k,f | ⟨a',f⟩⟩,-,j,rfl⟩ <;> rw [f] at j ⊢
        · exact ⟨_,⟨u,v,e,k,trivial,j,rfl⟩,.inl rfl⟩
        · rw [b_rdy b.symm] at j
          exact ⟨_,⟨u,v,e,k,trivial,j,rfl⟩,.inr ⟨a',and_rdyR a c b⟩⟩
      · rintro ⟨w,⟨u,v,e,k,-,j,rfl⟩,f | ⟨a',f⟩⟩ <;> rw [f]
        · exact ⟨u,_,e,⟨v,k,.inl rfl⟩,trivial,j,rfl⟩
        · exact ⟨u,_,e,⟨v,k,.inr ⟨a',rfl⟩⟩,trivial,by rw [b_rdy b.symm]; exact j,(and_rdyR a c b).symm⟩
    | o4 => exact eval_K h g
    | @o3a x A p =>
      have n {u : State} (e : model.eval p u) := absent laws h.un.wk.1 h.un.1.2 e
      constructor
      · rintro ⟨w,⟨u,e,a | ⟨-,a⟩⟩,rfl⟩ <;> rw [a]
        · exact ⟨u,e,un_or (by simp) (by simp)⟩
        · exact ⟨u,e,(un_or_rdy (by simp) (.inl rfl) (n e)).trans (un_or (by simp) (by simp))⟩
      · rintro ⟨u,e,rfl⟩; exact ⟨u,⟨u,e,.inl rfl⟩,un_or (by simp) (by simp)⟩
    | @o3b x A p =>
      have n {u : State} (e : model.eval p u) := absent laws h.un.wk.1 h.un.1.2 e
      constructor
      · rintro ⟨w,⟨u,e,a | ⟨-,a⟩⟩,rfl⟩ <;> rw [a]
        · exact ⟨u,e,un_or (by simp) (by simp)⟩
        · exact ⟨u,e,(un_or_rdy (by simp) (.inr rfl) (n e)).trans (un_or (by simp) (by simp))⟩
      · rintro ⟨u,e,rfl⟩; exact ⟨u,⟨u,e,.inl rfl⟩,un_or (by simp) (by simp)⟩
    | @o3c x A B p =>
      have n {u : State} (e : model.eval p u) := absent laws h.un.wk.1 h.un.1.2 e
      have n' {u : State} (e : model.eval p u) := un_none h ⟨u,e,.inl rfl⟩ (d := 1) (by simp [URule.digits])
      have nx {u : State} (e : model.eval p u) := absent laws h.un.1 h.1.2.2 (⟨u,e,.inl rfl⟩ : model.eval (.wk (0::x) A p) u)
      constructor
      · rintro ⟨w,⟨u,e,a | ⟨-,a⟩⟩,rfl⟩ <;> rw [a]
        · exact ⟨u,e,.inl (un_idle (by simp) (nx e) (n e) (n' e))⟩
        · exact ⟨u,e,.inl ((un_or_rdy (by simp) (.inl rfl) (n e)).trans
            (un_idle (by simp) (nx e) (n e) (n' e)))⟩
      · rintro ⟨u,e,a⟩
        rw [(weak_ne (by simp [l])).mp a]
        exact ⟨u,⟨u,e,.inl rfl⟩,(un_idle (by simp) (nx e) (n e) (n' e)).symm⟩
    | @o3d x A B p =>
      have n {u : State} (e : model.eval p u) := absent laws h.un.wk.1 h.un.1.2 e
      have n' {u : State} (e : model.eval p u) := un_none h ⟨u,e,.inl rfl⟩ (d := 0) (by simp [URule.digits])
      have nx {u : State} (e : model.eval p u) := absent laws h.un.1 h.1.2.2 (⟨u,e,.inl rfl⟩ : model.eval (.wk (1::x) B p) u)
      constructor
      · rintro ⟨w,⟨u,e,a | ⟨-,a⟩⟩,rfl⟩ <;> rw [a]
        · exact ⟨u,e,.inl (un_idle (by simp) (nx e) (n' e) (n e))⟩
        · exact ⟨u,e,.inl ((un_or_rdy (by simp) (.inr rfl) (n e)).trans
            (un_idle (by simp) (nx e) (n' e) (n e)))⟩
      · rintro ⟨u,e,a⟩
        rw [(weak_ne (by simp [l])).mp a]
        exact ⟨u,⟨u,e,.inl rfl⟩,(un_idle (by simp) (nx e) (n' e) (n e)).symm⟩
    | m2un_or0 =>
      rw [mark_root h]
      constructor
      · rintro ⟨u,⟨e,m,m'⟩,rfl⟩; exact ⟨u,⟨e,m⟩,rfl⟩
      · rintro ⟨u,⟨e,m⟩,rfl⟩
        have n := un_none h.mark e (d := 1) (by simp [URule.digits])
        exact ⟨u,⟨e,m,n _,n _⟩,rfl⟩
    | m2un_or1 =>
      rw [mark_root h]
      constructor
      · rintro ⟨u,⟨e,m,m'⟩,rfl⟩; exact ⟨u,⟨e,m'⟩,rfl⟩
      · rintro ⟨u,⟨e,m⟩,rfl⟩
        have n := un_none h.mark e (d := 0) (by simp [URule.digits])
        exact ⟨u,⟨e,⟨n _,n _⟩,m⟩,rfl⟩
    | m2un_or2 =>
      rw [mark_root h]
      constructor
      · rintro ⟨u,⟨e,m,m'⟩,rfl⟩; exact ⟨u,⟨⟨e,m'⟩,m⟩,rfl⟩
      · rintro ⟨u,⟨⟨e,m'⟩,m⟩,rfl⟩; exact ⟨u,⟨e,m,m'⟩,rfl⟩
    | m2un_ctr =>
      rw [mark_root h]
      constructor
      · rintro ⟨u,⟨e,m,m'⟩,rfl⟩; exact ⟨u,⟨⟨e,m'⟩,m⟩,rfl⟩
      · rintro ⟨u,⟨⟨e,m'⟩,m⟩,rfl⟩; exact ⟨u,⟨e,m,m'⟩,rfl⟩
    | m2side_or0 n | m2side_or1 n | m2side_or2 n | m2side_ctr n => exact mark_un h n
    | @m2wk x y A p n =>
      constructor
      · rintro ⟨⟨u,e,a⟩,m⟩
        rcases a with rfl | ⟨a,rfl⟩
        · exact ⟨_,⟨e,m⟩,.inl rfl⟩
        · exact ⟨u,⟨e,by rwa [b_rdy n] at m⟩,.inr ⟨a,rfl⟩⟩
      · rintro ⟨u,⟨e,m⟩,a⟩
        rcases a with rfl | ⟨a,rfl⟩
        · exact ⟨⟨_,e,.inl rfl⟩,m⟩
        · exact ⟨⟨u,e,.inr ⟨a,rfl⟩⟩,by rwa [b_rdy n]⟩
    | m2mixL a => exact mark_mixL laws same h a
    | m2mixR a => exact mark_mixR laws same h a
    | m2andL a n => exact mark_andL laws same h a n
    | m2andR a n => exact mark_andR laws same h a n
    | m2comm => exact mark_comm
    | m2idem => exact mark_idem
    | @m2and x p q =>
      constructor
      · rintro ⟨⟨u,v,e,f,-,c,rfl⟩,m⟩
        have m : ¬ (0::x ∈ u.S true ∨ 1::x ∈ v.S true) := fun k => m.1 (mem_and_self.mpr ⟨id,rfl,k⟩)
        push Not at m
        exact ⟨_,_,⟨less e {0::x}ᶜ,fun k => m.1 k.1,fun k => k.2 rfl rfl⟩,
          ⟨less f {1::x}ᶜ,fun k => m.2 k.1,fun k => k.2 rfl rfl⟩,trivial,
          ⟨fun k => (m.1 k.1).elim,fun k => (m.2 k.1).elim⟩,
          (and_cut (fun _ n => n) (fun _ n => n)).symm⟩
      · rintro ⟨u,v,⟨e,m⟩,⟨f,m'⟩,-,c,rfl⟩
        refine ⟨⟨u,v,e,f,trivial,c,rfl⟩,fun k => ?_,fun k => ?_⟩
        · exact (mem_and_self.mp k).2.2.elim m.1 m'.1
        · exact absurd (mem_and_self.mp k).2.1 (by simp)
    | @m6R x p q =>
      constructor
      · rintro ⟨u,v,⟨e,m⟩,f,-,c,rfl⟩
        have m' : 1::x ∉ v.S true := fun k => (c.2 k).elim m.1 m.2
        refine ⟨u,_,⟨e,m⟩,⟨less f {1::x}ᶜ,fun k => m' k.1,fun k => k.2 rfl rfl⟩,trivial,
          ⟨fun k => (m.1 k).elim,fun k => (m' k.1).elim⟩,?_⟩
        have := and_cut (u := u) (v := v) (x := x) (V := Set.univ) (W := {1::x}ᶜ) (fun _ _ => trivial) fun _ n => n
        rw [← this]; congr 1
        exact st_ext (fun z => by simp [mem_cut]) fun z => by simp [mem_cut]
      · rintro ⟨u,v,e,⟨f,-⟩,-,c,rfl⟩; exact ⟨u,v,e,f,trivial,c,rfl⟩
    | @m6L x p q =>
      constructor
      · rintro ⟨u,v,e,⟨f,m⟩,-,c,rfl⟩
        have m' : 0::x ∉ u.S true := fun k => (c.1 k).elim m.1 m.2
        refine ⟨_,v,⟨less e {0::x}ᶜ,fun k => m' k.1,fun k => k.2 rfl rfl⟩,⟨f,m⟩,trivial,
          ⟨fun k => (m' k.1).elim,fun k => (m.1 k).elim⟩,?_⟩
        have := and_cut (u := u) (v := v) (x := x) (W := Set.univ) (V := {0::x}ᶜ) (fun _ n => n) fun _ _ => trivial
        rw [← this]; congr 1
        exact st_ext (fun z => by simp [mem_cut]) fun z => by simp [mem_cut]
      · rintro ⟨u,v,⟨e,-⟩,f,-,c,rfl⟩; exact ⟨u,v,e,f,trivial,c,rfl⟩
    | @flip x y n =>
      rw [eval_dax]
      constructor
      · rintro ⟨rfl | rfl,m⟩
        · rfl
        · exact (m.1 (show y ∈ ({x,y} : Set Addr) from .inr rfl)).elim
      · rintro rfl; exact ⟨.inl rfl,id,id⟩
    | @exch a b x y m n =>
      have key {a b x y : Addr} {m n : ℕ} (hm : No5 (.lit m true)) : model.eval (.wk a (.lit m false)
          (.wk b (.lit m true) (dax x y n))) s ↔ s = none' := by
        constructor
        · rintro ⟨_,⟨u,e,f⟩,g⟩
          rw [(weak_ne (lit_ne hm).1).mp g,(weak_ne (lit_ne hm).2).mp f]; exact eval_dax.mp e
        · rintro rfl
          exact ⟨_,⟨_,eval_dax.mpr rfl,.inl rfl⟩,.inl rfl⟩
      have hm : No5 (.lit m true) := by
        have ne : b ≠ a := by rintro rfl; have := h.1.2; simp [MPT.concl,addRoot] at this
        exact i b _ (by simp [MPT.concl,addRoot,ne])
      have hn : No5 (.lit n true) := by
        have a' := h.wk.1.2
        have b' := h.1.2
        have hy : (dax x y n).concl y = some (.lit n true) := by
          have := h.wk.wk.mark.1; simp [dax,MPT.concl,axOp,Ne.symm this]
        have e₁ : y ≠ b := by rintro rfl; rw [a'] at hy; cases hy
        have e₂ : y ≠ a := by
          rintro rfl; simp only [MPT.concl,addRoot,e₁,if_false] at b'
          have hy' := hy; simp only [dax,MPT.concl] at hy' b'; rw [b'] at hy'; cases hy'
        have hy' := hy; simp only [dax,MPT.concl] at hy'
        exact i y _ (by simp only [MPT.concl,addRoot,e₁,e₂,if_false]; exact hy')
      rw [key hm,key hn]
    | @absorb x y n p =>
      have hn : No5 (.lit n true) := by
        have := h.mix.1.mark.1
        exact i y _ (by simp [dax,MPT.concl,mixOp,axOp,Ne.symm this])
      have z (u : State) : model.mix none' u = u := by
        refine Fs.ext (funext fun k => ?_) rfl
        ext z; rw [mem_mix]; simp [model,none']
      constructor
      · rintro ⟨u,v,e,f,-,rfl⟩
        rw [eval_dax.mp e,z]
        exact ⟨_,⟨v,f,.inl rfl⟩,.inl rfl⟩
      · rintro ⟨_,⟨u,e,f⟩,g⟩
        rw [(weak_ne (lit_ne hn).1).mp g,(weak_ne (lit_ne hn).2).mp f]
        exact ⟨none',u,eval_dax.mpr rfl,e,trivial,(z u).symm⟩

/-- No active root contains the literal `5`. -/
lemma far {s : State} (e : model.eval (.wk [1] (.conj (l 5) (l 1)) (.wk [4] (d 1) (.ax [2] [3] 0))) s) :
    [4] ∉ s.S true := by
  obtain ⟨u,⟨v,e | e,f⟩,g⟩ := e <;> subst e <;>
    rw [(weak_ne (by simp [l])).mp g,(weak_ne (by simp [l,d])).mp f] <;> simp [none']

/-- One of the marks that a weakened root allows is needed. -/
theorem mark_needed (𝓝 : List Schema) (sub : 𝓝 ⊆ linear) (a : s_m3 ∉ 𝓝) (b : s_m1R ∉ 𝓝)
    (c : s_m1L ∉ 𝓝) : ¬ Presents 𝓝 := by
  obtain ⟨ha,hb,i⟩ := PWS.LKStar.Syn.Need.Check.same_spec (n := 12)
    (a := .and [1] (.wk [0,1] (l 5) (.ax [2] [3] 0)) (.ax [1,1] [4] 1))
    (b := .wk [1] (.conj (l 5) (l 1)) (.wk [4] (d 1) (.ax [2] [3] 0))) (by decide +kernel)
  refine needed_of invariant closed_no5 ha hb ?_ i ?_ 𝓝 sub
    (by rintro _ (rfl | rfl | rfl) <;> assumption)
  · intro z A e
    simp only [Weak.WPT.concl,andOp,andSeq,andV,addRoot,axOp] at e
    split_ifs at e <;> simp_all [No5,l,d] <;> grind [No5]
  · intro e
    have k : model.eval (embed (.and [1] (.wk [0,1] (l 5) (.ax [2] [3] 0)) (.ax [1,1] [4] 1)))
        (model.and [1] (rdy [0,1] none') ⟨fun k => if k then {[1,1],[4]} else ∅,()⟩) :=
      ⟨_,_,⟨_,.inl rfl,.inr ⟨rfl,rfl⟩⟩,.inr rfl,trivial,
        ⟨fun h => by simp [Fs.b,rdy,none'] at h,fun _ => .inr (by simp [Fs.b,rdy,none'])⟩,rfl⟩
    rw [e] at k
    refine far k ((mem_and (by simp)).mpr ⟨id,.inr ?_,by simp,by simp⟩)
    simp

end PWS.LKStar.G12.Field.MarkWeak
