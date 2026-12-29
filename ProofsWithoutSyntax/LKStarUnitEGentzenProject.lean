import ProofsWithoutSyntax.LKStarUnitEGentzenInvert
import ProofsWithoutSyntax.LKStarUnitEGentzenPrincipal
import ProofsWithoutSyntax.LKStarUnitEGentzenRejoin

/-! Every syntactically allowed simultaneous traversal projects. -/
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

lemma Reading.sizes (h : Reading p α w) (a : Sweep forest T A z f α l d)
    (safe : Safe T) (o : Rep Q (z::f)) (e : z.ty = A.dual) :
    ctx l = rest w ∧ ctx d = ctx f := by
  obtain ⟨k,u,_⟩ := a.safe safe e o.sound
  rw [← h.pat,rest_pattern]
  exact ⟨k,u⟩

lemma size_of_ctx (e : ctx l = L) : L.length = l.length := e ▸ ctx_len l

theorem Send.project (safe : Safe T) (ih : Projects R T)
    (o : Rep Q (z::f)) (e : z.ty = A.dual) (h : Send R A (ctx f) Q w p r)
    (d : Reading p α w) :
    ∃ i k, Sweep forest T A z f α i k ∧ Rep r (i ++ k) := by
  induction h generalizing α with
  | one =>
    obtain ⟨i,rfl⟩ := reading_one d
    exact ⟨_,_,.one i,((Paint.one i).rep (Sound.one i)).fill _⟩
  | ax a =>
    obtain ⟨i,rfl⟩ := reading_ax d
    exact ⟨_,_,.ax a i,((Paint.ax a i).rep (Sound.ax a i)).fill _⟩
  | plugL a eq =>
    obtain ⟨i,rfl⟩ := reading_ax d
    exact ⟨_,_,.plugL i eq,o⟩
  | plugR a eq =>
    obtain ⟨i,rfl⟩ := reading_ax d
    exact ⟨_,_,.plugR i eq,o⟩
  | @ex s w p r _ i =>
    have a := d.exchange
    obtain ⟨l,k,h,t⟩ := i a
    have y := route_of_ex s (h.safe safe e o.sound).1
    rw [Shuffle.act_rev,a.pat] at y
    exact ⟨_,_,.perm y h,t.route w (size_of_ctx (a.sizes h safe o e).1) s⟩
  | wk B _ i =>
    obtain ⟨β,rfl,b⟩ := d.wk
    obtain ⟨l,k,h,t⟩ := i b
    exact ⟨_,_,.gap B h,t.wk B⟩
  | par _ i =>
    obtain ⟨x,y,β,rfl,b⟩ := d.par
    obtain ⟨l,k,h,t⟩ := i b
    have a := (h.safe safe e o.sound).1
    rw [stay_false,stay_false,ctx_cons,ctx_cons] at a
    obtain ⟨_,_,rfl,_,a⟩ := cons_ctx a
    obtain ⟨_,_,rfl,_,_⟩ := cons_ctx a
    exact ⟨_,_,.par h,t.par⟩
  | ctr _ i =>
    obtain ⟨x,y,v,β,rfl,c,b⟩ := d.ctr
    obtain ⟨l,k,h,t⟩ := i b
    have a := (h.safe safe e o.sound).1
    rw [stay_false,stay_false,ctx_cons,ctx_cons] at a
    obtain ⟨_,_,rfl,hx,a⟩ := cons_ctx a
    obtain ⟨_,_,rfl,hy,_⟩ := cons_ctx a
    obtain ⟨_,g⟩ := AddCell.exists (hx.trans (c.types.1.trans hy.symm))
    exact ⟨_,_,.sum c g h,t.ctr g⟩
  | split _ i =>
    obtain ⟨x,y,v,β,rfl,c,b⟩ := d.ctr
    obtain ⟨l,k,h,t⟩ := i b
    exact ⟨_,_,.split c h,t⟩
  | mix _ _ i j =>
    obtain ⟨β,γ,rfl,b,c⟩ := d.mix
    obtain ⟨l,d',u,a⟩ := i b
    obtain ⟨m,e',v,t⟩ := j c
    obtain ⟨hl,hd⟩ := b.sizes u safe o e
    obtain ⟨hm,he⟩ := c.sizes v safe o e
    obtain ⟨_,_,g⟩ := Parallel.total l m (hd.trans he.symm)
    refine ⟨_,_,.mix u v g,?_⟩
    rw [size_of_ctx hl,size_of_ctx hm,← hd,ctx_len]
    exact a.fuse t g
  | tensor _ _ i j =>
    obtain ⟨a,b,β,γ,rfl,rfl,rfl,w,t⟩ := d.tensor
    obtain ⟨l,d',u,p⟩ := i w
    obtain ⟨m,e',v,q⟩ := j t
    obtain ⟨hl,hd⟩ := w.sizes u safe o e
    obtain ⟨hm,he⟩ := t.sizes v safe o e
    rw [rest_false] at hl hm
    obtain ⟨x,l,rfl,_,hl⟩ := cons_ctx hl
    obtain ⟨y,m,rfl,_,hm⟩ := cons_ctx hm
    obtain ⟨_,_,_,g⟩ := Rejoin.total x y l m (hd.trans he.symm)
    refine ⟨_,_,.tensor u v g,?_⟩
    rw [size_of_ctx hl,size_of_ctx hm,← hd,ctx_len]
    exact p.rebuild q g
  | fire g _ _ c n h i j =>
    obtain ⟨a,b,β,γ,rfl,rfl,rfl,w,t⟩ := d.tensor
    obtain ⟨l,d',u,p⟩ := i w
    obtain ⟨m,e',v,q⟩ := j t
    obtain ⟨hl,hd⟩ := w.sizes u safe o e
    obtain ⟨hm,he⟩ := t.sizes v safe o e
    rw [rest_false] at hl hm
    obtain ⟨x,l,rfl,hx,hl⟩ := cons_ctx hl
    obtain ⟨y,m,rfl,hy,hm⟩ := cons_ctx hm
    have r : z.ty = (conj x.ty y.ty).dual := by rw [hx,hy,g,e]
    rw [← hx,← hy] at c n h
    rw [← hl,← hm] at h
    obtain ⟨_,_,k,s⟩ := project_main safe ih p q o r hd he c n h
    exact ⟨_,_,.fire g u v k,by rw [size_of_ctx hl,size_of_ctx hm,ctx_len]; exact s⟩

end PWS.LKStar.Units.Structural.Gentzen
