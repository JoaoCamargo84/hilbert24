import ProofsWithoutSyntax.LKStarUnitEGentzenConvert
import ProofsWithoutSyntax.LKStarUnitEGentzenRelabel

/-! A proof may have garbage under its last logical rule. Comparisons
are always through actual ordinary excision paths. -/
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

variable {Γ : ASeq} {zs : List Addr} {l m : Rows} {x y z : Slot}
  {p q r : Code} {a b : Val ℕ} {f : ℕ → ℕ}

structure Rep (p : Code) (l : Rows) : Prop where
  sound : Sound l
  witness : ∃ q, Convert (ctx l) p q ∧ Paint q l

theorem Paint.rep (h : Paint p l) (s : Sound l) : Rep p l :=
  ⟨s,p,.refl h.free,h⟩

lemma Rep.free (h : Rep p l) : Free p (ctx l) := h.witness.choose_spec.1.src

lemma Rep.view (h : Rep p l) (u : Boundary Γ zs (ctx l)) :
    View (u.print h.free).cp zs l := by
  obtain ⟨q,k,g⟩ := h.witness
  exact (g.view h.sound u).map (related_iff.mp (k.path u).symm)

lemma Rep.equate (h : Rep p l) (k : Rep q l) : Convert (ctx l) p q := by
  obtain ⟨a,c,j⟩ := h.witness
  obtain ⟨b,d,w⟩ := k.witness
  exact (c.trans (j.equate w h.sound)).trans d.symm

lemma Rep.change (h : Rep p l) (u : Convert (ctx l) p q) : Rep q l := by
  obtain ⟨a,d,j⟩ := h.witness
  exact ⟨h.sound,a,u.symm.trans d,j⟩

lemma Rep.clean (h : Rep p l) (k : Clean p (ctx l)) : Paint p l := by
  let u := boundary (Perm.nice_roots (ctx l).length) (Perm.roots_length (ctx l).length)
  exact k.read u h.sound (h.view u)

theorem rep_of_all (s : Sound l) (u : Free p (ctx l))
    (h : ∀ (zs : List Addr) (d : Boundary (table zs (ctx l)) zs (ctx l)),
      Shows (d.print u) zs l) : Rep p l := by
  obtain ⟨q,k⟩ := factor_code s.factor
  refine ⟨s,q,⟨u,k.free,fun zs n e => ?_⟩,k⟩
  have d := boundary n e
  exact related_equations.mp (related_iff.mpr (((h zs d).view d s).iso (k.view s d)))

lemma Rep.rename (h : Rep p l) (i : Function.Injective f) : Rep p (tag f l) := by
  obtain ⟨q,u,a⟩ := h.witness
  exact ⟨h.sound.tagged i,q,by rw [ctx_tag]; exact u,a.rename _⟩

lemma Rep.ex (h : Rep p l) (s : Shuffle) : Rep (.ex s p) (s.act l) := by
  obtain ⟨q,u,a⟩ := h.witness
  exact ⟨h.sound.perm (s.perm _),_,by rw [ctx_ex]; exact u.ex s,.ex s a⟩

lemma Rep.wk (h : Rep p l) (A : Formula) : Rep (.wk A p) (gap A :: l) := by
  obtain ⟨q,u,a⟩ := h.witness
  exact ⟨h.sound.gap _,_,u.wk A,.wk A a⟩

lemma Rep.par (h : Rep p (x::y::l)) : Rep (.par p) (Compound.par x y :: l) := by
  obtain ⟨q,u,a⟩ := h.witness
  refine ⟨h.sound.closePar,_,?_,.par a⟩
  rw [ctx_cons,par_ty]
  exact u.par

lemma Rep.ctr (h : Rep p (x::y::l)) (c : AddCell x y z) : Rep (.ctr p) (z :: l) := by
  obtain ⟨q,u,a⟩ := h.witness
  refine ⟨h.sound.add c,_,?_,.ctr c a⟩
  rw [ctx_cons,c.types.2]
  rw [ctx_cons,ctx_cons,← c.types.1] at u
  exact u.ctr

lemma Rep.mix (h : Rep p l) (k : Rep q m) (d : Disjoint (ends l) (ends m)) :
    Rep (.mix l.length p q) (l ++ m) := by
  obtain ⟨_,u,t⟩ := h.witness
  obtain ⟨_,v,r⟩ := k.witness
  exact ⟨h.sound.mix k.sound d,_,by simpa using u.mix v,.mix t r⟩

lemma Rep.tensor (h : Rep p (hit a :: l)) (k : Rep q (hit b :: m))
    (d : Disjoint (ends (hit a :: l)) (ends (hit b :: m))) :
    Rep (.tensor l.length p q) (hit (Perm.andVal a b) :: (l ++ m)) := by
  obtain ⟨_,u,t⟩ := h.witness
  obtain ⟨_,v,r⟩ := k.witness
  refine ⟨h.sound.tensor k.sound d,_,?_,.tensor t r⟩
  rw [ctx_cons] at u v
  simpa using! u.tensor v

end PWS.LKStar.Units.Structural.Gentzen
