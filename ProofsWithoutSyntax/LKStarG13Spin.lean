import ProofsWithoutSyntax.LKStarG12Confluent
import ProofsWithoutSyntax.LKStarG12Mixed

/-! # G13 D1: rotations and normal forms, part 1

`Spins` is equality up to the 24 rotations in marked contexts. This module has its laws for the
operations `jn` and `reb` of the normal form `nrm`, and the monotonicity of `nrm`.

A conjunction or Mix is written with a side `d`, so that the four families ∧/∧ and the four
families ∧/Mix become one each. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Full

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm

variable {p q t u v a b m n : FPT} {x y z : Addr} {A B : Formula} {r s : URule}
  {S T : Set Addr} {Γ Γ' : ASeq} {c : ℕ} {d e : Bool}

/-! ## Equality up to rotations -/

/-- One of the 24 rotations, in a marked context. -/
inductive Spin : FPT → FPT → Prop where
  | root {p q : FPT} : Rotation p q → Spin p q
  | ctx {p q : FPT} (C : Context) : Spin p q → Spin (C.plug p) (C.plug q)

/-- Equality up to the 24 rotations. -/
def Spins : FPT → FPT → Prop := Relation.EqvGen Spin

lemma Spin.exists_ctx (h : Spin p q) :
    ∃ (C : Context) (a b : FPT), Rotation a b ∧ p = C.plug a ∧ q = C.plug b := by
  induction h with
  | root m => exact ⟨.hole,_,_,m,rfl,rfl⟩
  | ctx C _ ih =>
    obtain ⟨D,a,b,m,rfl,rfl⟩ := ih
    exact ⟨C.comp D,a,b,m,(Context.plug_comp C D a).symm,(Context.plug_comp C D b).symm⟩

lemma Rotation.structural (m : Rotation p q) : (p.WF ↔ q.WF) ∧ p.concl = q.concl :=
  let l := law_rot m m.sound.1
  ⟨iff_of_true m.sound.1.1 l.1,l.2.1.symm⟩

lemma Spin.structural (h : Spin p q) : (p.WF ↔ q.WF) ∧ p.concl = q.concl := by
  induction h with
  | root m => exact m.structural
  | ctx C _ i => exact ⟨plug_wf C i.2 i.1,plug_concl C i.2⟩

namespace Spins

lemma refl (p : FPT) : Spins p p := Relation.EqvGen.refl _
lemma of_eq (e : p = q) : Spins p q := e ▸ refl _
lemma symm (e : Spins p q) : Spins q p := Relation.EqvGen.symm _ _ e
lemma trans (e : Spins p q) (d : Spins q t) : Spins p t := Relation.EqvGen.trans _ _ _ e d
lemma one (m : Rotation p q) : Spins p q := .rel _ _ (.root m)

lemma structural (e : Spins p q) : (p.WF ↔ q.WF) ∧ p.concl = q.concl := by
  induction e with
  | rel _ _ h => exact h.structural
  | refl => exact ⟨Iff.rfl,rfl⟩
  | symm _ _ _ i => exact ⟨i.1.symm,i.2.symm⟩
  | trans _ _ _ _ _ i j => exact ⟨i.1.trans j.1,i.2.trans j.2⟩

lemma concl (e : Spins p q) : p.concl = q.concl := e.structural.2

lemma good (e : Spins p q) (h : FGood p) : FGood q :=
  ⟨e.structural.1.mp h.1,e.structural.2 ▸ h.2⟩

lemma ctx (C : Context) (e : Spins p q) : Spins (C.plug p) (C.plug q) := by
  induction e with
  | rel _ _ h => exact .rel _ _ (.ctx C h)
  | refl => exact refl _
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j

lemma star_iff (e : Spins p q) : p = .star ↔ q = .star := by
  induction e with
  | rel _ _ h =>
    obtain ⟨C,a,b,m,rfl,rfl⟩ := h.exists_ctx
    refine iff_of_false ?_ ?_
    · cases C <;> simp only [Context.plug,reduceCtorEq,not_false_iff]
      cases m <;> simp
    · cases C <;> simp only [Context.plug,reduceCtorEq,not_false_iff]
      cases m <;> simp
  | refl => rfl
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j

end Spins

/-! ## Mix with the empty proof as unit -/

lemma jn_eq (a b : FPT) : jn a b = if a = .star then b else if b = .star then a else .mix a b := by
  cases a <;> cases b <;> simp [jn]

@[simp] lemma jn_star (a : FPT) : jn a .star = a := by cases a <;> rfl
@[simp] lemma star_jn (a : FPT) : jn .star a = a := by cases a <;> rfl

lemma jn_mix (h : a ≠ .star) (k : b ≠ .star) : jn a b = .mix a b := by
  rw [jn_eq,ite_eq_right h,ite_eq_right k]

lemma ne_star (h : a.concl z ≠ none) : a ≠ .star := by rintro rfl; exact h rfl

lemma Spins.jn (e : Spins a u) (f : Spins b v) : Spins (Full.jn a b) (Full.jn u v) := by
  by_cases h : a = .star
  · rw [h,e.star_iff.mp h]; simpa using f
  have h' := mt e.star_iff.mpr h
  by_cases k : b = .star
  · rw [k,f.star_iff.mp k]; simpa using e
  rw [jn_mix h k,jn_mix h' (mt f.star_iff.mpr k)]
  exact (e.ctx (.mixL .hole b)).trans (f.ctx (.mixR u .hole))

lemma jn_good (h : FGood (jn a b)) : FGood a ∧ FGood b := by
  by_cases k : a = .star
  · subst k; exact ⟨⟨trivial,fun _ _ m => (m rfl).elim⟩,by simpa using h⟩
  by_cases l : b = .star
  · subst l; exact ⟨by simpa using h,⟨trivial,fun _ _ m => (m rfl).elim⟩⟩
  rw [jn_mix k l] at h; exact h.mix

lemma jn_comm (h : FGood (jn a b)) : Spins (jn a b) (jn b a) := by
  by_cases k : a = .star
  · subst k; simpa using Spins.refl _
  by_cases l : b = .star
  · subst l; simpa using Spins.refl _
  rw [jn_mix k l] at h
  rw [jn_mix k l,jn_mix l k]
  exact .one (.mixComm h)

lemma jn_assoc (h : FGood (jn (jn a b) t)) : Spins (jn (jn a b) t) (jn a (jn b t)) := by
  by_cases k : a = .star
  · subst k; simpa using Spins.refl _
  by_cases l : b = .star
  · subst l; simpa using Spins.refl _
  by_cases j : t = .star
  · subst j; simpa using Spins.refl _
  have n (u v : FPT) : FPT.mix u v ≠ .star := by simp
  rw [jn_mix k l,jn_mix (n _ _) j] at h
  rw [jn_mix k l,jn_mix (n _ _) j,jn_mix l j,jn_mix k (n _ _)]
  exact .one (.mixAssoc h)

/-! ## Binary rules with a side -/

/-- Mix with unit; `d` says that `m` is the right premise. -/
def jd (d : Bool) (m n : FPT) : FPT := cond d (jn n m) (jn m n)

/-- A conjunction with `m` as its right premise if `d`, and as its left premise otherwise. -/
def an (d : Bool) (x : Addr) (m n : FPT) : FPT := cond d (.and x n m) (.and x m n)

/-- Mix with `m` as its right premise if `d`. -/
def mx (d : Bool) (m n : FPT) : FPT := cond d (.mix n m) (.mix m n)

/-- The digit of the side `d`. -/
def dg (d : Bool) : ℕ := cond d 1 0

lemma jd_none : (jd d a b).concl z = none ↔ a.concl z = none ∧ b.concl z = none := by
  cases d
  · exact jn_none
  · exact jn_none.trans and_comm

lemma jd_mx (h : a ≠ .star) (k : b ≠ .star) : jd d a b = mx d a b := by
  cases d
  · exact jn_mix h k
  · exact jn_mix k h

@[simp] lemma jd_star (a : FPT) : jd d a .star = a := by cases d <;> simp [jd]
@[simp] lemma star_jd (a : FPT) : jd d .star a = a := by cases d <;> simp [jd]

lemma Spins.jd (e : Spins a u) (f : Spins b v) : Spins (Full.jd d a b) (Full.jd d u v) := by
  cases d
  · exact e.jn f
  · exact f.jn e

lemma Spins.an (e : Spins a u) (f : Spins b v) : Spins (Full.an d x a b) (Full.an d x u v) := by
  cases d
  · exact (e.ctx (.andL x .hole b)).trans (f.ctx (.andR x u .hole))
  · exact (f.ctx (.andL x .hole a)).trans (e.ctx (.andR x v .hole))

lemma jd_good (h : FGood (jd d a b)) : FGood a ∧ FGood b := by
  cases d
  · exact jn_good h
  · exact (jn_good h).symm

/-- `q` is reached by rotations if `p` is good. -/
def Go (p q : FPT) : Prop := FGood p → Spins p q

namespace Go

lemma refl (p : FPT) : Go p p := fun _ => .refl p
lemma of_eq (e : p = q) : Go p q := fun _ => .of_eq e
lemma of (e : Spins p q) : Go p q := fun _ => e
lemma trans (e : Go p q) (f : Go q t) : Go p t := fun h => (e h).trans (f ((e h).good h))
lemma one (m : FGood p → Rotation p q) : Go p q := fun h => .one (m h)
lemma jnL (e : Go a u) : Go (Full.jn a b) (Full.jn u b) := fun h => (e (jn_good h).1).jn (.refl b)
lemma jnR (e : Go b v) : Go (Full.jn a b) (Full.jn a v) := fun h => (Spins.refl a).jn (e (jn_good h).2)

end Go

lemma jn_assoc' : Go (jn a (jn b t)) (jn (jn a b) t) :=
  Go.trans jn_comm (Go.trans jn_assoc (Go.trans jn_comm (Go.trans jn_assoc jn_comm)))

/-- Two joins with a common part. -/
lemma jd_jd : Go (jd d (jd e m a) b) (jd e (jd d m b) a) := by
  cases d <;> cases e
  · exact Go.trans jn_assoc (Go.trans (Go.jnR jn_comm) jn_assoc')
  · exact jn_assoc
  · exact jn_assoc'
  · exact Go.trans jn_assoc' (Go.trans (Go.jnL jn_comm) jn_assoc)

/-- A conjunction and a join with a common premise. -/
lemma jd_an (hm : m ≠ .star) : Go (jd d (an e y m a) b) (an e y (jd d m b) a) := by
  by_cases k : b = .star
  · subst k; simpa using Go.refl _
  have n : an e y m a ≠ .star := by cases e <;> simp [an]
  rw [jd_mx n k,jd_mx hm k]
  cases d <;> cases e
  exacts [.one .ma00,.one .ma01,.one .ma10,.one .ma11]

/-- Two conjunctions with a common premise. -/
lemma an_an (i : Indep x y) (hm : m.concl (dg d::x) ≠ none) :
    Go (an d x (an e y m a) b) (an e y (an d x m b) a) := by
  cases d <;> cases e
  exacts [.one (.aa00 i hm),.one (.aa01 i hm),.one (.aa10 i hm),.one (.aa11 i hm)]

/-! ## Unary rules after a reduction -/

/-- What becomes of a unary rule: nothing, a rule, or a promotion of the only copy. -/
inductive Kind where
  | keep
  | rule (r : URule)
  | lift (c : ℕ)

/-- Apply it to the reduced premise. -/
def Kind.act : Kind → Addr → FPT → FPT
  | .keep, _, a => a
  | .rule r, x, a => .un r x a
  | .lift c, x, a => a.readdress (dropCopy x c)

/-- It depends on the inputs that are left. -/
def kind (r : URule) (x : Addr) (Γ L : ASeq) : Kind :=
  match r with
  | .or₀ B => if L (0::x) = none then .keep else .rule (.or₀ B)
  | .or₁ A => if L (1::x) = none then .keep else .rule (.or₁ A)
  | .or₂ =>
    if L (0::x) = none then
      if L (1::x) = none then .keep else .rule (.or₁ ((Γ (0::x)).getD (.lit 0 false)))
    else if L (1::x) = none then .rule (.or₀ ((Γ (1::x)).getD (.lit 0 false)))
    else .rule .or₂
  | .ctr =>
    if L (2::x) = none then if L (3::x) = none then .keep else .lift 3
    else if L (3::x) = none then .lift 2 else .rule .ctr

lemma reb_kind : reb r x Γ a = (kind r x Γ a.concl).act x a := by
  cases r <;> simp only [reb,kind] <;> split_ifs <;> rfl

variable {L L' : ASeq}

lemma kind_congr (h : ∀ z ∈ Inputs r x, Γ z = Γ' z) (k : ∀ z ∈ Inputs r x, L z = L' z) :
    kind r x Γ L = kind r x Γ' L' := by
  cases r <;> simp_all [kind,Inputs,URule.digits]

/-- The facts about the kind of a rule. -/
def Kind.Fits (r : URule) (x : Addr) (L : ASeq) : Kind → Prop
  | .keep => ∀ z ∈ Inputs r x, L z = none
  | .rule r' => (∀ z ∈ Inputs r' x, z ∈ Inputs r x) ∧ ∃ z ∈ Inputs r' x, L z ≠ none
  | .lift c => c::x ∈ Inputs r x ∧ Sole L x c

lemma kind_fits (h : FGood (.un r x p)) (sub : ∀ z, a.concl z ≠ none → p.concl z ≠ none) :
    (kind r x Γ a.concl).Fits r x a.concl := by
  have so {c} (n : a.concl (c::x) ≠ none) (i : c::x ∈ Inputs .ctr x)
      (d : ∀ z ∈ Inputs .ctr x, z ≠ c::x → a.concl z = none) (e : r = .ctr) :
      Kind.Fits r x a.concl (.lift c) := by
    subst e
    exact ⟨i,sole_left h sub n d⟩
  cases r with
  | ctr =>
    simp only [kind]
    split_ifs with m n n
    · simpa [Kind.Fits,Inputs,URule.digits] using ⟨m,n⟩
    · exact so n (by simp [Inputs,URule.digits]) (by simp [Inputs,URule.digits,m]) rfl
    · exact so m (by simp [Inputs,URule.digits]) (by simp [Inputs,URule.digits,n]) rfl
    · exact ⟨fun _ h => h,2::x,by simp [Inputs,URule.digits],m⟩
  | _ => simp only [kind]; split_ifs <;> simp_all [Kind.Fits,Inputs,URule.digits]

lemma nrm_un (r : URule) (x : Addr) (p : FPT) (S : Set Addr) : nrm (.un r x p) S =
    (kind r x p.concl (nrm p (pull S r x)).concl).act x (nrm p (pull S r x)) := reb_kind

/-- A proof without a root over `x` is not moved below `x`. -/
lemma drop_fixed (h : FGood a) (n : ∀ z, a.concl z ≠ none → ¬ x <:+ z) (i : ∀ z, a.concl z ≠ none → ¬ z <:+ x) :
    a.readdress (dropCopy x c) = a := by
  conv_rhs => rw [← readdress_id' a]
  refine G12.readdress_occ_wf h.1 fun z o => ?_
  obtain ⟨y,k,l,rfl⟩ := FPT.exists_root h.1 o
  refine drop_out fun s => ?_
  rcases List.suffix_or_suffix_of_suffix s (List.suffix_append l y) with j | j
  · exact n y k j
  · exact i y k j

lemma jd_readdress (σ : Addr → Addr) (a b : FPT) :
    (jd d a b).readdress σ = jd d (a.readdress σ) (b.readdress σ) := by
  cases d <;> exact jn_readdress σ _ _

/-- A unary rule over one part of a join. -/
lemma jd_act {K : Kind} (hK : K.Fits r y a.concl) (hb : FGood b)
    (n : ∀ z, b.concl z ≠ none → ¬ y <:+ z) (i : ∀ z, b.concl z ≠ none → ¬ z <:+ y) :
    Go (jd d (K.act y a) b) (K.act y (jd d a b)) := by
  cases K with
  | keep => exact Go.refl _
  | rule r' =>
    obtain ⟨-,z,-,hz⟩ := hK
    by_cases k : b = .star
    · subst k; simpa using Go.refl _
    simp only [Kind.act]
    rw [jd_mx (by simp) k,jd_mx (ne_star hz) k]
    cases d
    exacts [.one .mixL,.one .mixR]
  | lift c => exact .of_eq (by simp only [Kind.act]; rw [jd_readdress,drop_fixed hb n i])

/-- A unary rule over a premise of a conjunction. -/
lemma an_act {K : Kind} (j : Indep x y) (hb : FGood b)
    (n : ∀ z, b.concl z ≠ none → ¬ y <:+ z) (i : ∀ z, b.concl z ≠ none → ¬ z <:+ y) :
    Go (an d x (K.act y a) b) (K.act y (an d x a b)) := by
  cases K with
  | keep => exact Go.refl _
  | rule r' => cases d; exacts [.one (.andL j),.one (.andR j)]
  | lift c =>
    refine .of_eq ?_
    have e : dropCopy y c x = x := drop_out j.2
    cases d <;> simp only [Kind.act,an,cond,FPT.readdress,e,drop_fixed hb n i]

lemma drop_comm (j : Indep x y) (c c' : ℕ) (z : Addr) :
    dropCopy x c (dropCopy y c' z) = dropCopy y c' (dropCopy x c z) := by
  have k {x y : Addr} (j : Indep x y) {l : Addr} : ¬ x <:+ l ++ y := fun s => by
    rcases List.suffix_or_suffix_of_suffix s (List.suffix_append l y) with m | m
    exacts [j.1 m,j.2 m]
  by_cases a : c'::y <:+ z
  · obtain ⟨l,rfl⟩ := a
    have m : ¬ x <:+ l ++ c'::y := by simpa using k (l:=l ++ [c']) j
    rw [drop_append,drop_out m,drop_out (k j),drop_append]
  by_cases b : c::x <:+ z
  · obtain ⟨l,rfl⟩ := b
    have m : ¬ y <:+ l ++ c::x := by simpa using k (l:=l ++ [c]) j.symm
    rw [drop_append,drop_out m,drop_out (k j.symm),drop_append]
  have e : dropCopy y c' z = z := by simp [dropCopy,a]
  have f : dropCopy x c z = z := by simp [dropCopy,b]
  rw [e,f,e]

/-- Two unary rules at independent addresses. -/
lemma act_act {K K' : Kind} (j : Indep x y) :
    Go (K.act x (K'.act y a)) (K'.act y (K.act x a)) := by
  have e c : dropCopy y c x = x := drop_out j.2
  have f c : dropCopy x c y = y := drop_out j.1
  cases K <;> cases K'
  case rule.rule r s => exact .one (.uu j)
  case lift.lift c c' =>
    refine .of_eq ?_
    simp only [Kind.act]
    rw [readdress_comp,readdress_comp]
    congr 1
    funext z
    exact drop_comm j c c' z
  all_goals exact .of_eq (by simp only [Kind.act,FPT.readdress,e,f])

end PWS.LKStar.Weak.Full
