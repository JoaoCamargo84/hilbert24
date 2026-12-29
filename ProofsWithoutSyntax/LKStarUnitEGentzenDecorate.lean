import ProofsWithoutSyntax.LKStarUnitEGentzenPaint

/-! Exposed proofs always admit an injectively named decoration. No
proof rule invokes this construction. -/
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
open Elementary (Fresh)

variable {p q : Code} {L M : Seq} {w t : List Bool} {l m : Rows}
  {a b : Val ℕ} {x y z : Slot}

lemma tensor_fresh (h : Fresh (hit (Perm.andVal a b) :: (l ++ m))) :
    Fresh ((hit a :: l) ++ (hit b :: m)) := by
  simp only [Fresh,ends_app,ends_cons,Cell.draw,graph_and,support_fork] at *
  convert h using 1
  ac_rfl

lemma FreshSplit (h : Fresh (l ++ m)) : Disjoint (ends l) (ends m) := by
  rw [Fresh,ends_app,Multiset.nodup_add] at h
  exact h.2.2

theorem Paint.sound (h : Paint p l) (f : Fresh l) : Sound l := by
  induction h with
  | one i => exact Sound.one i
  | ax a i => exact Sound.ax a i
  | @ex s p l _ i => exact (i (f.perm (s.perm _).symm)).perm (s.perm _)
  | wk A _ i => exact (i f).gap A
  | par _ i =>
    unfold Fresh at f
    rw [par_ends] at f
    exact (i f).closePar
  | ctr a _ i => exact (i ((Elementary.fresh_sum a).mp f)).add a
  | tensor _ _ i j =>
    obtain ⟨u,v⟩ := f.openTensor
    exact (i u).tensor (j v) (FreshSplit (tensor_fresh f))
  | mix _ _ i j => exact (i f.parts.1).mix (j f.parts.2) (FreshSplit f)

theorem Light.decorate (h : Light p L w) :
    ∃ l : Rows, Paint p l ∧ ctx l = L ∧ bits l = w ∧ Sound l := by
  induction h with
  | one => exact ⟨_,.one 0,rfl,rfl,Sound.one 0⟩
  | ax a => exact ⟨_,.ax a 0,rfl,rfl,Sound.ax a 0⟩
  | ex s _ i =>
    obtain ⟨l,a,rfl,rfl,h⟩ := i
    exact ⟨_,.ex s a,ctx_ex _ _,bits_ex _ _,h.perm (s.perm _)⟩
  | wk A _ i =>
    obtain ⟨l,a,rfl,rfl,h⟩ := i
    exact ⟨_,.wk A a,rfl,rfl,h.gap _⟩
  | par _ i =>
    obtain ⟨_ | ⟨x,_ | ⟨y,l⟩⟩,p,c,d,h⟩ := i <;> simp only [ctx_cons,ctx_nil,
      bits_cons,List.cons.injEq,reduceCtorEq,and_false] at c d
    rcases c with ⟨rfl,rfl,rfl⟩
    rcases d with ⟨rfl,rfl,rfl⟩
    exact ⟨_,.par p,by rw [ctx_cons,par_ty],by rw [bits_cons,bit_par],h.closePar⟩
  | ctr _ i =>
    obtain ⟨_ | ⟨x,_ | ⟨y,l⟩⟩,p,c,d,h⟩ := i <;> simp only [ctx_cons,ctx_nil,
      bits_cons,List.cons.injEq,reduceCtorEq,and_false] at c d
    rcases c with ⟨rfl,e,rfl⟩
    rcases d with ⟨rfl,rfl,rfl⟩
    obtain ⟨z,u⟩ := AddCell.exists e.symm
    exact ⟨_,.ctr u p,by rw [ctx_cons,u.types.2],by rw [bits_cons,bit_add u],h.add u⟩
  | tensor _ _ i j =>
    obtain ⟨_ | ⟨_ | a,l⟩,p,c,d,h⟩ := i
    · cases c
    · cases d
    obtain ⟨_ | ⟨_ | b,m⟩,q,e,f,r⟩ := j
    · cases e
    · cases f
    simp only [ctx_cons,bits_cons,List.cons.injEq] at c e d f
    obtain ⟨rfl,rfl⟩ := c
    obtain ⟨rfl,rfl⟩ := e
    obtain ⟨_,rfl⟩ := d
    obtain ⟨_,rfl⟩ := f
    rw [ctx_len,← tag_len even l]
    have t := Paint.tensor (a:=a.rename even) (b:=b.rename odd)
      (l:=tag even l) (m:=tag odd m) (p.rename even) (q.rename odd)
    refine ⟨_,t,?_,?_,(h.tagged inj_even).tensor (r.tagged inj_odd)
      (apart (hit a :: l) (hit b :: m))⟩
    · simp only [ctx_cons,ctx_app,ctx_tag]; rfl
    · simp
  | mix _ _ i j =>
    obtain ⟨l,p,rfl,rfl,h⟩ := i
    obtain ⟨m,q,rfl,rfl,r⟩ := j
    rw [ctx_len,← tag_len even l]
    exact ⟨_,.mix (p.rename even) (q.rename odd),by simp,by simp,
      (h.tagged inj_even).mix (r.tagged inj_odd) (apart _ _)⟩

end PWS.LKStar.Units.Structural.Gentzen
