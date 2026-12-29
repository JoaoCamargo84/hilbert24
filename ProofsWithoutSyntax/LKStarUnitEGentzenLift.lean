import ProofsWithoutSyntax.LKStarUnitEGentzenPrincipal
import ProofsWithoutSyntax.LKStarUnitEGentzenRejoin
import ProofsWithoutSyntax.LKStarUnitEElementaryLimits

/-! Realizing a prescribed simultaneous calculation. No induction
hypothesis on the shape of the result proof is needed. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Gentzen

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val)
open PWS.LKStar.Units.Structural.Compound Cell
open PWS.LKStar.Units.Structural.Weak.Full (FPT FProves FGood)
open PWS.LKStar.Gentzen (Shuffle)

variable {T : Cut} {R : Method} {p q r s a b Q : Code} {A B X Y : Formula}
  {L M D : Seq} {x y u v z : Slot} {l m d e f k g i j : Rows}

variable {w t : Mask} {α β γ : Marks} {n : ℕ}

theorem lift_send (safe : Safe T) (ih : Lifts T R)
    (o : Rep Q (z::f)) (e : z.ty = A.dual) (h : Sweep forest T A z f α i k) :
    ∃ p r, Paint p (input α) ∧ Send R A (ctx f) Q (pattern α) p r ∧ Rep r (i ++ k) := by
  induction h with
  | one i =>
    exact ⟨_,_,.one i,.one,((Paint.one i).rep (Sound.one i)).fill _⟩
  | ax a i =>
    exact ⟨_,_,.ax a i,.ax a,((Paint.ax a i).rep (Sound.ax a i)).fill _⟩
  | @plugL a i h => exact ⟨_,_,.ax a i,.plugL a h,o⟩
  | @plugR a i h => exact ⟨_,_,.ax a i,.plugR a h,o⟩
  | @perm w t l m d k h i =>
    obtain ⟨p,r,b,c,v⟩ := i
    obtain ⟨s,rfl,rfl⟩ := route_word k
    rw [input_ex,pattern_ex]
    have a := (h.safe safe e o.sound).1
    exact ⟨_,_,.ex s b,.ex s c,v.route _ (by rw [rest_pattern,← a,ctx_len]) s⟩
  | gap B _ i =>
    obtain ⟨_,_,b,c,v⟩ := i
    exact ⟨_,_,.wk B b,.wk B c,v.wk B⟩
  | par _ i =>
    obtain ⟨_,_,b,c,v⟩ := i
    simp only [input_cons,pattern_cons] at b c ⊢
    change ∃ p r, Paint p (par _ _ :: _) ∧ Send _ _ _ _ (((par _ _).ty,false)::_) p r ∧ _
    rw [par_ty]
    exact ⟨_,_,.par b,.par c,v.par⟩
  | @sum x y z a b c w l d h j _ i =>
    obtain ⟨_,_,p,k,t⟩ := i
    change AddCell x y z at h
    rw [pattern_cons,pattern_cons,← h.types.1] at k
    rw [pattern_cons,h.types.2]
    exact ⟨_,_,.ctr h p,.ctr k,t.ctr j⟩
  | @split x y u w l d a h i =>
    obtain ⟨_,_,p,k,t⟩ := i
    change AddCell x y u at a
    have s := proper_true.mp (Elementary.return_proper h)
    rw [pattern_cons,pattern_cons,← a.types.1,s.1.1] at k
    rw [pattern_cons,a.types.2,s.1.1]
    exact ⟨_,_,.ctr a p,.split k,t⟩
  | @mix w t l m d e' p k h j g i r =>
    obtain ⟨_,r1,a,b,c⟩ := i
    obtain ⟨_,r2,u,v,y⟩ := r
    obtain ⟨hl,hd,_⟩ := h.safe safe e o.sound
    obtain ⟨hm,_,_⟩ := j.safe safe e o.sound
    rw [input_app,pattern_app]
    refine ⟨_,Code.fuse (rest (pattern w)).length (rest (pattern t)).length (ctx f).length r1 r2,.mix a u,?_,?_⟩
    · rw [input_len]
      have len : w.length = (pattern w).length := pattern_len.symm
      rw [len]
      exact .mix b v
    · simpa only [rest_pattern,ctx_len,ctx_size hl,ctx_size hm,ctx_size hd] using c.fuse y g
  | @tensor a b x y u w t l m d e' p k h j g i r =>
    obtain ⟨_,r1,a1,b1,c1⟩ := i
    obtain ⟨_,r2,a2,b2,c2⟩ := r
    obtain ⟨hl,hd,_⟩ := h.safe safe e o.sound
    obtain ⟨hm,_,_⟩ := j.safe safe e o.sound
    simp only [stay_false,ctx_cons,List.cons.injEq] at hl hm
    rw [input_cons,input_app,pattern_cons,pattern_app]
    refine ⟨_,Code.rebuild (rest (pattern w)).length (rest (pattern t)).length (ctx f).length r1 r2,.tensor a1 a2,?_,?_⟩
    · rw [input_len]
      have len : w.length = (pattern w).length := pattern_len.symm
      rw [len]
      exact .tensor b1 b2
    · simpa only [rest_pattern,ctx_len,ctx_size hl.2,ctx_size hm.2,ctx_size hd,List.cons_append] using
        c1.rebuild c2 g
  | @fire a b x y w t l m d e' p k eq h j g i r =>
    obtain ⟨_,r1,a1,b1,c1⟩ := i
    obtain ⟨_,r2,a2,b2,c2⟩ := r
    obtain ⟨hl,hd,_⟩ := h.safe safe e o.sound
    obtain ⟨hm,he,_⟩ := j.safe safe e o.sound
    simp only [stay_false,ctx_cons,List.cons.injEq] at hl hm
    have hz : z.ty = (conj x.ty y.ty).dual := by rw [hl.1,hm.1]; exact e.trans (congrArg dual eq.symm)
    obtain ⟨s,r',u,v,t',d'⟩ := lift_main safe ih c1 c2 o hz hd he g
    rw [hl.1,hm.1] at u v
    rw [hl.1,hm.1,hl.2,hm.2,← rest_pattern,← rest_pattern] at t'
    rw [input_cons,input_app,pattern_cons,pattern_app]
    refine ⟨_,r'.triple (rest (pattern w)).length (rest (pattern t)).length (ctx f).length,.tensor a1 a2,?_,?_⟩
    · rw [input_len]
      have len : w.length = (pattern w).length := pattern_len.symm
      rw [len]
      exact .fire eq b1 b2 u v t'
    · simpa only [rest_pattern,ctx_len,ctx_size hl.2,ctx_size hm.2] using d'

end PWS.LKStar.Units.Structural.Gentzen
