import ProofsWithoutSyntax.LKStarUnitEGentzenBanks
import ProofsWithoutSyntax.LKStarUnitEGentzenStrategy

/-! The residual in a principal cut, in both directions. -/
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

def Projects (R : Method) (T : Cut) : Prop :=
  ∀ {x : Slot} {l : Rows} {y : Slot} {m : Rows} {p q r : Code}, y.ty = x.ty.dual → Rep p (x::l) → Rep q (y::m) →
    R x.ty (ctx l) (ctx m) p q r → ∃ i j, T x l y m i j ∧ Rep r (i ++ j)

def Lifts (T : Cut) (R : Method) : Prop :=
  ∀ {x : Slot} {l : Rows} {y : Slot} {m : Rows} {p q : Code} {i j : Rows}, y.ty = x.ty.dual → Rep p (x::l) → Rep q (y::m) →
    T x l y m i j → ∃ r, R x.ty (ctx l) (ctx m) p q r ∧ Rep r (i ++ j)

lemma Rep.flip (h : Rep p (x::y::l)) : Rep (.ex .swap p) (y::x::l) :=
  h.ex .swap

lemma Rep.rotate (h : Rep p (j ++ (i ++ f))) (a : ctx i = ctx l) (b : ctx j = ctx m) :
    Rep (p.roll (ctx m).length (ctx l).length) (i ++ j ++ f) := by
  rw [← List.append_assoc] at h
  rw [← a,← b,ctx_len,ctx_len]
  exact h.roll

lemma chain_project (safe : Safe T) (ih : Projects R T)
    (hx : u.ty = x.ty.dual) (hy : v.ty = y.ty.dual)
    (hp : Rep p (x::l)) (hq : Rep q (y::m)) (hs : Rep s (u::v::f))
    (c : R x.ty (ctx l) (v.ty :: ctx f) p s a)
    (t : R y.ty (ctx m) (ctx l ++ ctx f) q (a.pivot (ctx l).length) b) :
    ∃ i j g, Chain T x l y m u v f i j g ∧ Rep b (j ++ (i ++ g)) := by
  obtain ⟨w,d,k,r⟩ := ih hx hp hs c
  obtain ⟨hw,hd,_⟩ := safe k hx hp.sound hs.sound
  rw [ctx_cons] at hd
  obtain ⟨z,d,rfl,hz,hd⟩ := cons_ctx hd
  have h : Rep (a.pivot (ctx l).length) (z::(w ++ d)) := by
    rw [← hw,ctx_len]
    exact r.pivot
  rw [show ctx l ++ ctx f = ctx (w ++ d) by rw [ctx_app,hw,hd]] at t
  obtain ⟨j,e,v',q'⟩ := ih (hz.trans hy) hq h t
  have he := (safe v' (hz.trans hy) hq.sound h.sound).2.1
  rw [ctx_app,hw] at he
  obtain ⟨i,g,rfl,hi,_⟩ := split_ctx he
  exact ⟨i,j,g,⟨w,z,d,k,v',hi⟩,q'⟩

lemma chain_lift (safe : Safe T) (ih : Lifts T R)
    (hx : u.ty = x.ty.dual) (hy : v.ty = y.ty.dual)
    (hp : Rep p (x::l)) (hq : Rep q (y::m)) (hs : Rep s (u::v::f))
    (c : Chain T x l y m u v f i j g) :
    ∃ a b, R x.ty (ctx l) (v.ty :: ctx f) p s a ∧
      R y.ty (ctx m) (ctx l ++ ctx f) q (a.pivot (ctx l).length) b ∧
      Rep b (j ++ (i ++ g)) := by
  obtain ⟨w,z,d,k,t,_⟩ := c
  obtain ⟨a,e,r⟩ := ih hx hp hs k
  obtain ⟨hw,hd,_⟩ := safe k hx hp.sound hs.sound
  rw [ctx_cons,ctx_cons,List.cons.injEq] at hd
  have h : Rep (a.pivot (ctx l).length) (z::(w ++ d)) := by
    rw [← hw,ctx_len]
    exact r.pivot
  obtain ⟨b,s',q'⟩ := ih (hd.1.trans hy) hq h t
  rw [ctx_app,hw,hd.2] at s'
  exact ⟨a,b,e,s',q'⟩

theorem Pairing.project (safe : Safe T) (ih : Projects R T)
    (hx : u.ty = x.ty.dual) (hy : v.ty = y.ty.dual)
    (hp : Rep p (x::l)) (hq : Rep q (y::m)) (hs : Rep s (u::v::f))
    (c : Pairing R x.ty y.ty (ctx l) (ctx m) (ctx f) p q s r) :
    ∃ i j g, Orders T x l y m u v f i j g ∧ Rep r (i ++ j ++ g) := by
  cases c with
  | first a b =>
    rw [← hy] at a
    obtain ⟨i,j,g,k,t⟩ := chain_project safe ih hx hy hp hq hs a b
    obtain ⟨hi,hj,_⟩ := k.safe safe hx hy hp.sound hq.sound hs.sound
    exact ⟨i,j,g,.inl k,t.rotate hi hj⟩
  | second a b =>
    rw [← hx] at a
    obtain ⟨j,i,g,k,t⟩ := chain_project safe ih hy hx hq hp hs.flip a b
    exact ⟨i,j,g,.inr k,by rwa [List.append_assoc]⟩

theorem pair_lift (safe : Safe T) (ih : Lifts T R)
    (hx : u.ty = x.ty.dual) (hy : v.ty = y.ty.dual)
    (hp : Rep p (x::l)) (hq : Rep q (y::m)) (hs : Rep s (u::v::f))
    (c : Orders T x l y m u v f i j g) :
    ∃ r, Pairing R x.ty y.ty (ctx l) (ctx m) (ctx f) p q s r ∧ Rep r (i ++ j ++ g) := by
  rcases c with c|c
  · obtain ⟨a,b,e,t,w⟩ := chain_lift safe ih hx hy hp hq hs c
    obtain ⟨hi,hj,_⟩ := c.safe safe hx hy hp.sound hq.sound hs.sound
    rw [hy] at e
    exact ⟨_,.first e t,w.rotate hi hj⟩
  · obtain ⟨a,b,e,t,w⟩ := chain_lift safe ih hy hx hq hp hs.flip c
    rw [hx] at e
    exact ⟨_,.second e t,by rwa [List.append_assoc]⟩

end PWS.LKStar.Units.Structural.Gentzen
