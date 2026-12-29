import ProofsWithoutSyntax.LKStarUnitECompoundMarks

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Compound

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val NetAt)

/-! ## Residual lists at binary context nodes -/

open Cell
variable {x y z : Slot} {l m p q d e f k : Rows}

lemma ctx_pieces (h : ctx p = ctx (l ++ d) ++ ctx (m ++ e)) :
    ∃ a b c g, p = a ++ b ++ (c ++ g) ∧
    ctx a = ctx l ∧ ctx b = ctx d ∧ ctx c = ctx m ∧ ctx g = ctx e := by
  obtain ⟨u,v,rfl,i,j⟩ := split_ctx h
  rw [ctx_app] at i j
  obtain ⟨a,b,rfl,ha,hb⟩ := split_ctx i
  obtain ⟨c,g,rfl,hc,hg⟩ := split_ctx j
  exact ⟨_,_,_,_,rfl,ha,hb,hc,hg⟩

/-- Context tensor, followed by contraction of its accumulated copies. -/
def Rejoin (x : Slot) (l d : Rows) (y : Slot) (m e : Rows)
    (z : Slot) (p k : Rows) : Prop :=
  ∃ a b c g, Spin (x.rename even) (tag even l ++ tag even d)
    (y.rename odd) (tag odd m ++ tag odd e) z (a ++ b ++ (c ++ g)) ∧
    ctx a = ctx l ∧ ctx b = ctx d ∧ ctx c = ctx m ∧ ctx g = ctx e ∧
    p = a ++ c ∧ Fold b g k

lemma Rejoin.total (x y : Slot) (l m : Rows) (h : ctx d = ctx e) :
    ∃ z p k, Rejoin x l d y m e z p k := by
  obtain ⟨z,r,s⟩ := Spin.exists (x.rename even) (y.rename odd)
    (tag even l ++ tag even d) (tag odd m ++ tag odd e)
  have hr : ctx r = ctx (l ++ d) ++ ctx (m ++ e) := by simp [s.types.2]
  obtain ⟨a,b,c,g,rfl,ha,hb,hc,hg⟩ := ctx_pieces hr
  obtain ⟨k,t⟩ := Fold.exists (hb.trans (h.trans hg.symm))
  exact ⟨_,_,_,a,b,c,g,s,ha,hb,hc,hg,rfl,t⟩

lemma Rejoin.safe (h : Rejoin x l d y m e z p k)
    (i : Sound (x :: (l ++ d))) (j : Sound (y :: (m ++ e))) :
    z.ty = conj x.ty y.ty ∧ ctx p = ctx (l ++ m) ∧ ctx k = ctx d ∧ Sound (z :: (p ++ k)) := by
  obtain ⟨a,b,c,g,s,ha,hb,hc,_,rfl,t⟩ := h
  have r := i.tagged inj_even
  have u := j.tagged inj_odd
  have w := apart (x :: (l ++ d)) (y :: (m ++ e))
  simp only [tag_cons,tag_app] at r u w
  have v := s.sound r u w
  refine ⟨by simpa using s.types.1,by rw [ctx_app,ctx_app,ha,hc],t.types.1.trans hb,?_⟩
  exact t.weave (p:=z::a) (q:=c) v

def Parallel (l d m e p k : Rows) :=
  p = tag even l ++ tag odd m ∧ Fold (tag even d) (tag odd e) k

lemma Parallel.total (l m : Rows) (h : ctx d = ctx e) : ∃ p k, Parallel l d m e p k := by
  obtain ⟨_,t⟩ := Fold.exists ((ctx_tag (l:=d) even).trans (h.trans (ctx_tag odd).symm))
  exact ⟨_,_,rfl,t⟩

lemma Parallel.safe (h : Parallel l d m e p k) (i : Sound (l ++ d)) (j : Sound (m ++ e)) :
    ctx p = ctx (l ++ m) ∧ ctx k = ctx d ∧ Sound (p ++ k) := by
  obtain ⟨rfl,t⟩ := h
  have g := (i.tagged inj_even).mix (j.tagged inj_odd) (apart _ _)
  rw [tag_app,tag_app] at g
  exact ⟨by simp,t.types.1.trans (ctx_tag even),t.weave g⟩

/-- Primitive operations for the two evaluations of the same choices. -/
structure Ops where
  one : ℕ → Slot
  point : ℕ → Bool → ℕ → Slot
  fork : Slot → Slot → Slot
  join : Val ℕ → Val ℕ → Slot
  add : Slot → Slot → Slot → Prop
  mix : Rows → Rows → Rows → Rows → Rows → Rows → Prop
  rebuild : Slot → Rows → Rows → Slot → Rows → Rows → Slot → Rows → Rows → Prop
  main : Cut → Slot → Rows → Rows → Slot → Rows → Rows → Slot → Rows → Rows → Rows → Prop

def forest : Ops :=
  ⟨fun i => hit (truth i),fun a s i => hit (atom a s i),par,fun a b => hit (Perm.andVal a b),AddCell,
    Parallel,Rejoin,Principal⟩

end PWS.LKStar.Units.Structural.Compound
