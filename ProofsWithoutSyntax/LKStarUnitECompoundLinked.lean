import ProofsWithoutSyntax.LKStarUnitECompoundCopies

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Compound

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val NetAt)
open PWS.LKStar.Units.Image (Site Annals JoinOK UnitOK Covers joins pairs singles signing)
open PWS.LKStar.Units.Structural.Image (HasConj HasTensor)

namespace Examples

open Cell
open PWS.LKStar.Units.Structural.Atomic (StrongAt WeakFree FullFree)

/-! ## The context edge and the counts of the copied proof -/

theorem context_edge :
    Link (live ctxC) (0,true) (2,true) := by
  refine ⟨Perm.andVal (atom 0 true 0) (atom 0 true 2),List.mem_cons_self ..,?_⟩
  rw [graph_and,linked_fork,graph_atom,graph_atom]
  simp [support,point]

/-- No partition closed under colours and residual edges can separate
the two singleton witnesses, even with the cut-root edges removed. -/
theorem no_independent_split :
    ¬ ∃ b : Token ℕ → Bool, (∀ i, b (i,false) = b (i,true)) ∧
      (∀ u v, Link (live ctxC) u v → b u = b v) ∧
      (∀ u ∈ (PQ 0 1).draw.support, b u = false) ∧
      (∀ u ∈ (PQ 2 3).draw.support, b u = true) := by
  rintro ⟨b,c,e,l,r⟩
  have s (i j : ℕ) : (i,false) ∈ (PQ i j).draw.support := by
    change (i,false) ∈ (Perm.andVal (atom 0 false i) (atom 1 false j)).toks
    simp
  exact Bool.false_ne_true ((l _ (s 0 1)).symm.trans ((c 0).trans
    ((e _ _ context_edge).trans ((c 2).symm.trans (r _ (s 2 3))))))

lemma double_support (a i j : ℕ) :
    (two a i j).draw.support = {(i,false)} + {(j,false)} := by
  have h : AddCell (pos a i) (pos a j) (two a i j) := .plus (lit a false) _ _
  rw [h.draw,support_merge]
  exact congrArg₂ (· + ·) (toks_atom a false i) (toks_atom a false j)

lemma output_size : (ends (outC ++ doubles)).card = 8 := by
  simp only [outC,doubles,List.cons_append,List.nil_append,ends_cons,double_support]
  have a : (nn 0 1).draw.support = {(0,true)} + {(1,true)} := by
    change (Perm.andVal (atom 0 true 0) (atom 0 true 1)).toks = _
    simp
  have b (n) : (qn n).draw.support = {(n,true)} := toks_atom 1 true n
  rw [a,b,b]
  simp [ends,bag,live]

lemma output_colours : (wires (outC ++ doubles)).card = 4 := by
  have a : (nn 0 1).draw.support = {(0,true)} + {(1,true)} := by
    change (Perm.andVal (atom 0 true 0) (atom 0 true 1)).toks = _
    simp
  have b (n) : (qn n).draw.support = {(n,true)} := toks_atom 1 true n
  unfold wires
  simp only [outC,doubles,List.cons_append,List.nil_append,ends_cons,double_support]
  rw [a,b,b]
  simp [ends,bag,live]

abbrev leftC := board [port,[0],[1],[2]]
  [conj P Q,conj P.dual P.dual,Q.dual,Q.dual]
abbrev rightC := board [port,[3],[4]] [(conj P Q).dual,P,Q]
abbrev resultC := board [[0],[1],[2],[3],[4]] [conj P.dual P.dual,Q.dual,Q.dual,P,Q]

theorem linked_example :
    ∃ (X : Annals leftC) (Y : Annals rightC) (Z : Annals resultC),
      Trial P Q [[0],[1],[2]] [[3],[4]] bothPQ full ctxC supply outC doubles X Y Z ∧
      Nat.card Z.W = 8 ∧ joins Z = 1 ∧ (∀ k, StrongAt Z k ↔ k = 2) ∧
      WeakFree Z ∧ FullFree Z := by
  obtain ⟨X,Y,Z,t⟩ := trial (zs:=[[0],[1],[2]]) (ws:=[[3],[4]]) (A:=P) (B:=Q)
    (by constructor <;> simp [port,ctxC]) (by constructor <;> simp [port,supply])
    (by constructor <;> simp [ctxC,supply]) rfl rfl linked_sound full_sound copying_step
  have c := t.result.images
  have n : Nat.card Z.W = 8 := t.result.size.trans output_size
  have j : joins Z = 1 := t.result.count
  have g : HasConj resultC := ⟨[0],conj P.dual P.dual,rfl,True.intro⟩
  have q : (wires (outC ++ doubles)).card = 4 := output_colours
  have u := t.result.unit (by rw [output_size,q])
  refine ⟨X,Y,Z,t,n,j,?_,c.weakFree.mpr ⟨u.2,.inl g⟩,c.fullFree.mpr (.inl g)⟩
  intro k
  have cov : Covers Z := (t.result.view.covered t.result.enum).mpr
    (by simp [AllLive,outC,doubles,Cell.val])
  exact (c.count k).trans (by rw [t.result.colours,q,j,and_iff_right cov]; omega)


end Examples

end PWS.LKStar.Units.Structural.Compound
