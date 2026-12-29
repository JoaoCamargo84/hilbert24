import ProofsWithoutSyntax.LKStarUnitEGentzenChain

/-! Compatibility at a principal pair surrounded by other copies. -/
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

lemma Paint.openPar (h : Paint (.par b) (z :: f)) :
    ∃ u v, z = Compound.par u v ∧ Paint b (u::v::f) := by
  cases h with
  | par a => exact ⟨_,_,rfl,a⟩

lemma Rep.openPar (h : Rep Q (z::f)) (w : z.ty = (conj x.ty y.ty).dual)
    (c : Convert (disj x.ty.dual y.ty.dual :: ctx f) Q (.par b))
    (g : Clean (.par b) (disj x.ty.dual y.ty.dual :: ctx f)) :
    ∃ u v, z = Compound.par u v ∧ u.ty = x.ty.dual ∧ v.ty = y.ty.dual ∧ Rep b (u::v::f) := by
  rw [dual] at w
  have r : Paint (.par b) (z::f) :=
    (h.change (by rw [ctx_cons,w]; exact c)).clean (by rw [ctx_cons,w]; exact g)
  obtain ⟨u,v,rfl,a⟩ := r.openPar
  rw [par_ty] at w
  obtain ⟨d,e⟩ := disj.inj w
  exact ⟨u,v,rfl,d,e,a.rep h.sound.openPar⟩

theorem project_main (safe : Safe T) (ih : Projects R T)
    (h : Rep p (x :: (l ++ d))) (k' : Rep q (y :: (m ++ e))) (o : Rep Q (z::f))
    (w : z.ty = (conj x.ty y.ty).dual) (hd : ctx d = ctx f) (he : ctx e = ctx f)
    (c : Convert (disj x.ty.dual y.ty.dual :: ctx f) Q (.par b))
    (n : Clean (.par b) (disj x.ty.dual y.ty.dual :: ctx f))
    (t : Pairing R x.ty y.ty (ctx l ++ ctx f) (ctx m ++ ctx f) (ctx f) p q b r) :
    ∃ i k, Principal T x l d y m e z f i k ∧
      Rep (r.triple l.length m.length f.length) (i ++ k) := by
  obtain ⟨u,v,rfl,hx,hy,s⟩ := o.openPar w c n
  have a : ctx l ++ ctx f = ctx (l ++ d) := by rw [ctx_app,hd]
  have b' : ctx m ++ ctx f = ctx (m ++ e) := by rw [ctx_app,he]
  rw [a,b'] at t
  obtain ⟨P,S,g,j,t'⟩ := t.project safe ih hx hy h k' s
  obtain ⟨hp,hq,hg,_⟩ := j.safe safe hx hy h.sound k'.sound s.sound
  rw [ctx_app,hd] at hp
  rw [ctx_app,he] at hq
  obtain ⟨p',d',rfl,hp,hd'⟩ := split_ctx hp
  obtain ⟨q',e',rfl,hq,he'⟩ := split_ctx hq
  obtain ⟨j',d1⟩ := Fold.exists (hd'.trans he'.symm)
  obtain ⟨k,d2⟩ := Fold.exists (d1.types.1.trans (hd'.trans hg.symm))
  exact ⟨_,k,⟨u,v,p',q',d',e',g,j',rfl,j,hp,hq,rfl,d1,d2⟩,
    by simpa only [ctx_size hp,ctx_size hq,ctx_size hd'] using t'.triple d1 d2⟩

theorem lift_main (safe : Safe T) (ih : Lifts T R)
    (h : Rep p (x :: (l ++ d))) (k' : Rep q (y :: (m ++ e))) (o : Rep Q (z::f))
    (w : z.ty = (conj x.ty y.ty).dual) (hd : ctx d = ctx f) (he : ctx e = ctx f)
    (v' : Principal T x l d y m e z f i k) :
    ∃ b r, Convert (disj x.ty.dual y.ty.dual :: ctx f) Q (.par b) ∧
      Clean (.par b) (disj x.ty.dual y.ty.dual :: ctx f) ∧
      Pairing R x.ty y.ty (ctx l ++ ctx f) (ctx m ++ ctx f) (ctx f) p q b r ∧
      Rep (r.triple l.length m.length f.length) (i ++ k) := by
  obtain ⟨u,v,p',q',d',e',g,j',rfl,j,hp,hq,rfl,d1,d2⟩ := v'
  rw [par_ty,dual] at w
  obtain ⟨hx,hy⟩ := disj.inj w
  obtain ⟨b,s⟩ := factor_code o.sound.openPar.factor
  have c := Paint.par s
  have a := o.equate (c.rep o.sound)
  have n := c.clean
  rw [ctx_cons,par_ty,hx,hy] at a n
  obtain ⟨r,t,t'⟩ := pair_lift safe ih hx hy h k' (s.rep o.sound.openPar) j
  rw [ctx_app,ctx_app,hd,he] at t
  have hd' := d1.types.1.symm.trans (d2.types.2.trans
    (j.safe safe hx hy h.sound k'.sound o.sound.openPar).2.2.1)
  exact ⟨b,r,a,n,t,by simpa only [ctx_size hp,ctx_size hq,ctx_size hd'] using t'.triple d1 d2⟩

end PWS.LKStar.Units.Structural.Gentzen
