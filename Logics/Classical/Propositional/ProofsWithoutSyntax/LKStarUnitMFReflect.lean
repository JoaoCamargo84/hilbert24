import ProofsWithoutSyntax.LKStarUnitMFLiteral

/-! # Opening a binary disjunction reflects isomorphism

No edge is introduced at the disjunction. Restriction to surviving
wires commutes with the fork, whose two graphs are recovered using
their distinct leaf paths, even when one or both graphs are empty.
-/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Weak.Marked

-- Contraction of constants is a local choice of calculus.
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [pol : Policy]

open PWS.LKStar.MixFree (PathIn)
open PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm PWS.LKStar.Units.Structural.MixFree

variable {Γ : ASeq} {p q t u v : MPT} {x y z : Addr} {A B D E : Formula} {r : URule}

open PWS.LKStar.Graph

variable {ι : Type} {a b : WPT} {f : a.Wire → ι} {g : b.Wire → ι}

lemma hub_un_empty (h : WGood (.un r x a)) (i : Function.Injective f) :
    Hub (WPT.un r x a).concl (Weak.lax (.un r x a) f) ∅ =
      Hub a.concl (Weak.lax a f) ∅ := by
  have e : pull ∅ r x = ∅ := by ext; simp [pull]
  ext w
  apply exists_congr
  intro L
  exact and_congr ((Weak.valid_un (S:=∅) (K:=L) h i).trans (by rw [e])) Iff.rfl

lemma side_un_empty (h : WGood (.un r x a)) (i : Function.Injective f)
    (d : y ≠ x) (m : y ∉ Inputs r x) :
    collected (.un r x a) f ∅ y = collected a f ∅ y := by
  unfold collected cut
  rw [hub_un_empty h i]
  simp only [Weak.lax,unOp_of_ne _ _ d m]

lemma drawing_or (h : WGood (.un .or₂ x a)) (i : Function.Injective f) :
    ∃ L R : Graph ι,
      collected a f ∅ (0::x) = some L ∧ collected a f ∅ (1::x) = some R ∧
      collected (.un .or₂ x a) f ∅ x = some (fork false L R) ∧ L.Closed ∧ R.Closed ∧
      (fork false L R).support.Nodup := by
  let J := Hub a.concl (Weak.lax a f) ∅
  obtain ⟨A,L,u⟩ := Weak.input_slot h f 0 (by simp [URule.digits])
  obtain ⟨B,R,v⟩ := Weak.input_slot h f 1 (by simp [URule.digits])
  have w := Weak.or2_slot u v
  refine ⟨keep J L,keep J R,?_,?_,?_,((Weak.typed_any h.un i u).keep J).closed,
    ((Weak.typed_any h.un i v).keep J).closed,?_⟩
  · simp [collected,cut,u.2,J]
  · simp [collected,cut,v.2,J]
  · unfold collected cut
    rw [hub_un_empty h i,w.2,Option.map_some,keep_fork]
  rw [← keep_fork,support_keep]
  exact (w.nodup h.1 i).filter _

lemma or_premise (h : WGood (.un .or₂ x a)) (w : WGood (.un .or₂ x b))
    (d : (WPT.un .or₂ x a).concl = (WPT.un .or₂ x b).concl) :
    a.concl = b.concl := by
  obtain ⟨A,_,l⟩ := Weak.input_slot h id 0 (by simp [URule.digits])
  obtain ⟨B,_,r⟩ := Weak.input_slot h id 1 (by simp [URule.digits])
  obtain ⟨C,_,j⟩ := Weak.input_slot w id 0 (by simp [URule.digits])
  obtain ⟨D,_,k⟩ := Weak.input_slot w id 1 (by simp [URule.digits])
  have e := (Weak.or2_slot l r).1.symm.trans ((congrFun d x).trans (Weak.or2_slot j k).1)
  obtain ⟨rfl,rfl⟩ := Formula.disj.inj (Option.some.inj e)
  funext z
  by_cases m : z = x
  · subst z; exact h.1.2.2.trans w.1.2.2.symm
  by_cases n : z ∈ Inputs .or₂ x
  · simp [Inputs,URule.digits] at n
    rcases n with rfl|rfl
    · exact l.1.trans j.1.symm
    exact r.1.trans k.1.symm
  simpa only [WPT.concl,unOp_of_ne _ _ m n] using congrFun d z

theorem collected_or_inj (h : WGood (.un .or₂ x a)) (w : WGood (.un .or₂ x b))
    (i : Function.Injective f) (j : Function.Injective g)
    (e : collected (.un .or₂ x a) f ∅ = collected (.un .or₂ x b) g ∅) :
    collected a f ∅ = collected b g ∅ := by
  obtain ⟨L,R,l,r,u,c,d,t⟩ := drawing_or h i
  obtain ⟨M,N,m,n,v,k,o,_⟩ := drawing_or w j
  have aeq := Option.some.inj (u.symm.trans ((congrFun e x).trans v))
  obtain ⟨rfl,rfl⟩ := fork_injective c d k o t aeq
  funext z
  by_cases b0 : z = x
  · subst z
    simp [collected,cut,(Weak.lax_none h.un.1).mpr h.1.2.2,(Weak.lax_none w.un.1).mpr w.1.2.2]
  by_cases b1 : z ∈ Inputs .or₂ x
  · simp [Inputs,URule.digits] at b1
    rcases b1 with rfl|rfl
    · exact l.trans m.symm
    exact r.trans n.symm
  rw [← side_un_empty h i b0 b1,← side_un_empty w j b0 b1,e]

lemma sem_as_collected (a : WPT) (f : (embed a).Wire → ι) :
    sem (embed a) f = collected a (f ∘ (embWire a).symm) ∅ := by
  rw [← sem_embed]
  have e : (f ∘ (embWire a).symm) ∘ embWire a = f := by funext w; simp
  rw [e]

theorem reflect_or (h : MGood (embed (.un .or₂ x a))) (w : MGood (embed (.un .or₂ x b)))
    (d : (embed (.un .or₂ x a)).concl = (embed (.un .or₂ x b)).concl)
    (e : Iso (embed (.un .or₂ x a)) (embed (.un .or₂ x b))) :
    (embed a).concl = (embed b).concl ∧ Iso (embed a) (embed b) := by
  rw [embed_good] at h w
  rw [embed_concl,embed_concl] at d ⊢
  obtain ⟨ι,f,g,i,j,k⟩ := e
  refine ⟨or_premise h w d,ι,f,g,i,j,?_⟩
  rw [sem_as_collected,sem_as_collected] at k
  exact (sem_as_collected a f).trans ((collected_or_inj h w
    (i.comp (embWire a).symm.injective) (j.comp (embWire b).symm.injective) k).trans
    (sem_as_collected b g).symm)

end PWS.LKStar.Units.Structural.Weak.Marked
