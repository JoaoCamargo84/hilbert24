import ProofsWithoutSyntax.LKStarMFK

/-! # The four-versus-three and five-versus-five tests -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Marked

open PWS.LKStar.Formula PWS.LKStar.Perm PWS.LKStar.MixFree

variable {Γ : ASeq} {p q t u v : MPT} {x y z : Addr} {A B D E : Formula} {r : URule}

/-- O5 for a positive axiom input, without ever introducing Mix. -/
lemma mf_o5 {n : ℕ} (d : y ≠ 1::x) :
    Route (.and x (.wk (0::x) A p) (.ax (1::x) y n))
      (.wk x (.conj A (.lit n false)) (.wk y (.lit n true) p)) := by
  apply (Route.rule .m1R).trans
  apply (Route.rule (.m4 (.inl rfl))).andR.trans
  apply (Route.rule .ww).andR.trans
  apply (Route.rule (.wandR d)).trans
  exact Route.right.wk.trans (Route.rule .ww)

namespace Tests

def U : WPT := .and [4] (.wk [0,4] (.lit 2 false) Obstruction.D) (.ax [1,4] [3] 1)
def V : WPT := .wk [4] (.conj (.lit 2 false) (.lit 1 false)) (.wk [3] (.lit 1 true) Obstruction.D)

lemma proves_U : WProves U U.concl := by
  refine ⟨?_, rfl, ?_⟩
  · simp [U,Obstruction.D,WPT.WF,WPT.concl,Disj,addRoot,axOp]
    intro z
    split_ifs <;> simp_all
  have len (x) (hx : U.concl x ≠ none) : x.length = 1 := by
    simp [U,Obstruction.D,WPT.concl,andOp,addRoot,axOp] at hx
    split_ifs at hx <;> simp_all
  intro x y a b l
  exact l.eq_of_length ((len x a).trans (len y b).symm)

lemma U_to_V : Walk (embed U) (embed V) :=
  mf_o5 (x:=[4]) (y:=[3]) (by decide) ((embed_proves.mpr proves_U).good)

lemma proves_V : WProves V U.concl :=
  embed_proves.mp ⟨(U_to_V.good (embed_proves.mpr proves_U).good).1,
    U_to_V.concl.symm.trans (embed_concl U),proves_U.2.2⟩

/-- Both hubs consist exactly of the wire of D. The G5c collection
therefore agrees even though the old Mix-free marked invariant differs. -/
theorem survivors :
    LiveWires U = Set.range (Sum.inl : Unit → Unit ⊕ Unit) ∧
    LiveWires V = Set.univ ∧ core U = .ax [0] [1] 0 ∧ core V = .ax [0] [1] 0 ∧
    gc U = gc V := by
  have u : prune U id ∅ = .tree (.ax [0] [1] 0) Sum.inl := by
    simp [U,Obstruction.D,prune,Weak.Part.concl,Weak.Part.join,force,PT.concl,axOp]
    rfl
  have v : prune V id ∅ = .tree (.ax [0] [1] 0) id := by
    simp [V,Obstruction.D,prune]
    rfl
  have cu : core U = .ax [0] [1] 0 := by
    apply Option.some.inj
    rw [← ε_core,ε,excise,u]; rfl
  have cv : core V = .ax [0] [1] 0 := by
    apply Option.some.inj
    rw [← ε_core,ε,excise,v]; rfl
  refine ⟨?_,?_,cu,cv,?_⟩
  · ext i
    have e := (prune_result proves_U.good Function.injective_id ∅).mem i
    rw [u] at e
    exact e
  · ext i
    have e := (prune_result proves_V.good Function.injective_id ∅).mem i
    rw [v] at e
    exact e.trans (iff_of_true ⟨i,rfl⟩ (Set.mem_univ i))
  have c := proves_V.2.1.symm
  have d := dead_eq c (by rw [cu,cv])
  rw [gc,gc,d,cu,cv,c]

theorem four_three :
    nodes U = 4 ∧ nodes V = 3 ∧ wMixes U = 0 ∧ wMixes V = 0 ∧
    HubIso U V ∧ (toCombinatorialProof proves_U).toData.Iso
      (toCombinatorialProof proves_V).toData ∧
    ¬ OldPath U.concl (embed U) (embed V) ∧ MFPath U.concl (embed U) (embed V) := by
  exact ⟨rfl,rfl,rfl,rfl,(theoremC proves_U proves_V).mpr U_to_V.sound,
    (annalsIso_iff_markedEq proves_U proves_V).mpr U_to_V.sound,
    fun m => (by decide : mAnds (embed U) ≠ mAnds (embed V)) (oldPath_ands m),
    U_to_V.path (embed_proves.mpr proves_U) rfl⟩

open Obstruction in
theorem five_swap : MFPath targetSeq (embed P) (embed Q) :=
  (swapK (x:=[4]) (A:=a) (B:=a) (p:=embed Obstruction.D) (q:=embed Obstruction.E)
    (embed_proves.mpr proves_P).good).path (embed_proves.mpr proves_P) rfl

end Tests
end PWS.LKStar.Weak.Marked
