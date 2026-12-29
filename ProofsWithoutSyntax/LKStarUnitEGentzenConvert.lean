import ProofsWithoutSyntax.LKStarUnitEGentzenPaper

/-! Cut-free equations lift through all list constructors. -/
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

variable {L M : Seq} {p q r s : Code} {A B : Formula}

lemma Convert.ex (u : Convert L p q) (a : Shuffle) :
    Convert (a.act L) (.ex a p) (.ex a q) :=
  ⟨.ex _ u.src,.ex _ u.dst,fun _ n e => u.eqn (a.rev.unice n) (by simpa using e)⟩

lemma Convert.wk (u : Convert L p q) (A : Formula) :
    Convert (A :: L) (.wk A p) (.wk A q) := by
  refine ⟨.wk A u.src,.wk A u.dst,?_⟩
  rintro (_ | ⟨x,zs⟩) n e
  · cases e
  exact (u.eqn (List.pairwise_cons.mp n).2 (Nat.succ.inj e)).ctx (.wk x A .hole) trivial

lemma Convert.par (u : Convert (A :: B :: L) p q) :
    Convert (disj A B :: L) (.par p) (.par q) := by
  refine ⟨.par u.src,.par u.dst,?_⟩
  rintro (_ | ⟨x,zs⟩) n e
  · cases e
  exact (u.eqn (n.child2 (d:=0) (e:=1) (by decide)) (by simpa using e)).ctx
    (.un .or₂ x .hole) trivial

lemma Convert.ctr (u : Convert (A :: A :: L) p q) :
    Convert (A :: L) (.ctr p) (.ctr q) := by
  refine ⟨.ctr u.src,.ctr u.dst,?_⟩
  rintro (_ | ⟨x,zs⟩) n e
  · cases e
  exact (u.eqn (n.child2 (d:=2) (e:=3) (by decide)) (by simpa using e)).ctx
    (.un .ctr x .hole) trivial

lemma Convert.mix (u : Convert L p q) (v : Convert M r s) :
    Convert (L ++ M) (.mix L.length p r) (.mix L.length q s) := by
  refine ⟨.mix u.src v.src,.mix u.dst v.dst,fun zs n e => ?_⟩
  obtain ⟨xs,ys,rfl,a,b⟩ := unpack e
  have c := n.sublist (List.sublist_append_left ..)
  have d := n.sublist (List.sublist_append_right ..)
  rw [Code.write_mix a,Code.write_mix a]
  exact ((u.eqn c a).ctx (.mixL .hole (r.write ys)) ⟨trivial,v.src.ordinary d b⟩).trans
    ((v.eqn d b).ctx (.mixR (q.write xs) .hole) ⟨u.dst.ordinary c a,trivial⟩)

lemma Convert.tensor (u : Convert (A::L) p q) (v : Convert (B::M) r s) :
    Convert (conj A B :: (L ++ M)) (.tensor L.length p r) (.tensor L.length q s) := by
  refine ⟨.tensor u.src v.src,.tensor u.dst v.dst,?_⟩
  rintro (_ | ⟨x,zs⟩) n e
  · cases e
  obtain ⟨xs,ys,rfl,a,b⟩ := unpack (u:=zs) (v:=L) (w:=M) (Nat.succ.inj e)
  have c := split_left n
  have d := split_right n
  rw [Code.write_tensor a,Code.write_tensor a]
  exact ((u.eqn c (by simp [a])).ctx (.andL x .hole (r.write ((1::x)::ys)))
    ⟨trivial,v.src.ordinary d (by simp [b])⟩).trans
    ((v.eqn d (by simp [b])).ctx (.andR x (q.write ((0::x)::xs)) .hole)
      ⟨u.dst.ordinary c (by simp [a]),trivial⟩)

end PWS.LKStar.Units.Structural.Gentzen
