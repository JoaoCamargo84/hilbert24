import ProofsWithoutSyntax.LKStarUnitECompoundChain

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Compound

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val NetAt)

/-! ## A principal tensor amid other marked copies -/

open Cell
variable {x y z : Slot} {l m p q d e f k out : Rows} {R : Cut} {n : ℕ}

/-- The opposite proof occurs once more at this vertex. The two subcomputations
may already have accumulated copies of its residual slots. -/
def Principal (R : Cut) (x : Slot) (l d : Rows) (y : Slot) (m e : Rows)
    (z : Slot) (f out k : Rows) : Prop :=
  ∃ u v p q a b c g, z = par u v ∧
    Orders R x (l ++ d) y (m ++ e) u v f (p ++ a) (q ++ b) c ∧
    ctx p = ctx l ∧ ctx q = ctx m ∧ out = p ++ q ∧ Fold a b g ∧ Fold g c k

theorem Principal.safe (s : Safe R) (h : Principal R x l d y m e z f out k)
    (a : z.ty = (conj x.ty y.ty).dual)
    (i : Sound (x :: (l ++ d))) (j : Sound (y :: (m ++ e))) (t : Sound (z :: f)) :
    ctx out = ctx (l ++ m) ∧ ctx k = ctx f ∧ Sound (out ++ k) := by
  obtain ⟨u,v,p,q,b,c,r,g,rfl,h,hp,hq,rfl,F,G⟩ := h
  rw [par_ty,dual] at a
  obtain ⟨a₁,a₂⟩ := disj.inj a
  obtain ⟨_,_,hr,hs⟩ := h.safe s a₁ a₂ i j t.openPar
  refine ⟨by rw [ctx_app,ctx_app,hp,hq],G.types.1.trans (G.types.2.trans hr),?_⟩
  apply G.suffix
  have perm := (weave p b q c).append_right r
  have h' := hs.perm perm
  rw [List.append_assoc (p ++ q)] at h' ⊢
  have h'' : Sound (b ++ c ++ (r ++ (p ++ q))) := by
    rw [← List.append_assoc]
    exact h'.perm List.perm_append_comm
  have h''' := F.sound h''
  rw [← List.append_assoc] at h'''
  exact h'''.perm List.perm_append_comm

theorem Principal.total (s : Safe R) (t : TotalBelow R n) (o : rank (conj x.ty y.ty) < n+1)
    (a : z.ty = (conj x.ty y.ty).dual)
    (hd : ctx d = ctx f) (he : ctx e = ctx f)
    (i : Sound (x :: (l ++ d))) (j : Sound (y :: (m ++ e))) (w : Sound (z :: f)) :
    ∃ out k, Principal R x l d y m e z f out k := by
  rw [dual] at a
  obtain ⟨u,v,hu,hv,rfl⟩ := split_par a
  rw [rank] at o
  have op := w.openPar
  obtain ⟨p',q',c,h⟩ := Chain.total s t (x:=x) (y:=y) (by omega) (by omega) hu hv i j op
  obtain ⟨hp,hq,hc,_⟩ := h.safe s hu hv i j op
  rw [ctx_app,hd] at hp
  rw [ctx_app,he] at hq
  obtain ⟨p,a,rfl,hp,ha⟩ := split_ctx hp
  obtain ⟨q,b,rfl,hq,hb⟩ := split_ctx hq
  obtain ⟨g,F⟩ := Fold.exists (ha.trans hb.symm)
  obtain ⟨k,G⟩ := Fold.exists (F.types.1.trans (ha.trans hc.symm))
  exact ⟨_,_,u,v,p,q,a,b,c,g,rfl,.inl h,hp,hq,rfl,F,G⟩

end PWS.LKStar.Units.Structural.Compound
