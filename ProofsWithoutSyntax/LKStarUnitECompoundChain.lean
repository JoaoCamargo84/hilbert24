import ProofsWithoutSyntax.LKStarUnitECompoundSpin

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Compound

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val NetAt)

/-! ## Two smaller cuts. The second residual is read from the first result. -/

open Cell

abbrev Slot := Cell ℕ
abbrev Rows := Row ℕ
abbrev Cut := Slot → Rows → Slot → Rows → Rows → Rows → Prop

def Safe (R : Cut) : Prop :=
  ∀ {x l y m p q}, R x l y m p q → y.ty = x.ty.dual →
    Sound (x :: l) → Sound (y :: m) →
    ctx p = ctx l ∧ ctx q = ctx m ∧ Sound (p ++ q)

def TotalBelow (R : Cut) (n : ℕ) : Prop :=
  ∀ {x l y m}, rank x.ty < n → y.ty = x.ty.dual →
    Sound (x :: l) → Sound (y :: m) → ∃ p q, R x l y m p q

variable {x y u v w : Slot} {l m p q d e : Rows} {R : Cut} {n : ℕ}

def Chain (R : Cut) (x : Slot) (l : Rows) (y : Slot) (m : Rows)
    (u v : Slot) (d p q e : Rows) : Prop :=
  ∃ a w b, R x l u (v :: d) a (w :: b) ∧ R y m w (a ++ b) q (p ++ e) ∧ ctx p = ctx l

lemma Chain.safe (s : Safe R) (h : Chain R x l y m u v d p q e)
    (a : u.ty = x.ty.dual) (b : v.ty = y.ty.dual)
    (i : Sound (x :: l)) (j : Sound (y :: m)) (k : Sound (u :: v :: d)) :
    ctx p = ctx l ∧ ctx q = ctx m ∧ ctx e = ctx d ∧ Sound (p ++ q ++ e) := by
  obtain ⟨f,w,t,g,r,hp⟩ := h
  obtain ⟨hf,ht,ss⟩ := s g a i k
  rw [ctx_cons,ctx_cons] at ht
  obtain ⟨hw,ht⟩ := List.cons.inj ht
  obtain ⟨hq,he,hq'⟩ := s r (hw.trans b) j (ss.perm List.perm_middle)
  rw [ctx_app,ctx_app,hf,ht,hp,List.append_cancel_left_eq] at he
  refine ⟨hp,hq,he,?_⟩
  rw [List.append_assoc]
  exact hq'.perm (List.perm_append_comm_assoc q p e)

lemma Chain.total (s : Safe R) (t : TotalBelow R n) (rx : rank x.ty < n)
    (ry : rank y.ty < n) (a : u.ty = x.ty.dual) (b : v.ty = y.ty.dual)
    (i : Sound (x :: l)) (j : Sound (y :: m)) (k : Sound (u :: v :: d)) :
    ∃ p q e, Chain R x l y m u v d p q e := by
  obtain ⟨f,c,g⟩ := t rx a i k
  obtain ⟨hf,hc,_⟩ := s g a i k
  obtain ⟨w,t',rfl,hw,ht⟩ := cons_ctx hc
  have ss := (s g a i k).2.2.perm List.perm_middle
  obtain ⟨q,z,r⟩ := t ry (hw.trans b) j ss
  have he := (s r (hw.trans b) j ss).2.1
  rw [ctx_app,hf,ht] at he
  obtain ⟨p,e,rfl,hp,_⟩ := split_ctx he
  exact ⟨p,q,e,f,w,t',g,r,hp⟩

/-- Both orders of evaluation are available. -/
def Orders (R : Cut) (x : Slot) (l : Rows) (y : Slot) (m : Rows)
    (u v : Slot) (d p q e : Rows) : Prop :=
  Chain R x l y m u v d p q e ∨ Chain R y m x l v u d q p e

lemma Orders.safe (s : Safe R) (h : Orders R x l y m u v d p q e)
    (a : u.ty = x.ty.dual) (b : v.ty = y.ty.dual)
    (i : Sound (x :: l)) (j : Sound (y :: m)) (k : Sound (u :: v :: d)) :
    ctx p = ctx l ∧ ctx q = ctx m ∧ ctx e = ctx d ∧ Sound (p ++ q ++ e) := by
  rcases h with h|h
  · exact h.safe s a b i j k
  obtain ⟨hq,hp,he,g⟩ := h.safe s b a j i (k.perm (.swap ..))
  exact ⟨hp,hq,he,g.perm (List.perm_append_comm.append_right e)⟩

inductive Erase : Cut
  | left (A : Formula) (l : Rows) (y : Slot) (m : Rows) :
      Erase (gap A) l y m l (blanks (ctx m))
  | right (x : Slot) (l : Rows) (B : Formula) (m : Rows) :
      Erase x l (gap B) m (blanks (ctx l)) m

lemma erase_safe : Safe Erase := by
  intro x l y m p q h _ i j
  cases h with
  | left => exact ⟨rfl,ctx_blanks _,i.ungap.pad _⟩
  | right => exact ⟨ctx_blanks _,rfl,(j.ungap.pad _).perm List.perm_append_comm⟩

end PWS.LKStar.Units.Structural.Compound
