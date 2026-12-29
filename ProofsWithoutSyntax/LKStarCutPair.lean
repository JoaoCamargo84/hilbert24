import ProofsWithoutSyntax.LKStarCutCommute

noncomputable section
open scoped Classical

namespace PWS.LKStar.Atomic

open Image Graph
open Weak (Site target)
open Perm (Addr ASeq)
open Ports (flip)

variable {L R L' R' : Port} {Ω : ASeq}

/-! ## The two contracted inputs, built from literal axioms -/

namespace Grid

open Perm (PT axOp)
open PWS.LKStar.Formula

def w (s : Bool) : Addr := if s then [1] else [0]
def tensor (s : Bool) := conj (lit 0 (!s)) (lit 0 (!s))
def ctx (s : Bool) : ASeq := axOp [2] (w s) (lit 0 s) (tensor s)
def goal : ASeq := axOp [0] [1] (tensor false) (tensor true)

def tree : Bool → PT
  | false => .un .ctr [2] (.and [0] (.ax [2,2] [0,0] 0) (.ax [3,2] [1,0] 0))
  | true => .un .ctr [2] (.and [1] (.ax [0,1] [2,2] 0) (.ax [1,1] [3,2] 0))

lemma two_incomp (a b : ℕ) (A B : Formula) : Perm.Incomp (axOp [a] [b] A B) := by
  intro u v m n e
  apply e.eq_of_length
  simp only [axOp] at m n
  split_ifs at m n <;> simp_all

lemma ctx_incomp (s : Bool) : Perm.Incomp (ctx s) := by
  cases s <;> exact two_incomp _ _ _ _

lemma incomp : Perm.Incomp goal := two_incomp _ _ _ _

lemma wf (s : Bool) : (tree s).WF := by
  cases s <;>
    simp [tree,PT.WF,PT.concl,Perm.URule.seq,Perm.contractible,
      Perm.andOp,axOp,Perm.Disj] <;>
    intro z <;> split_ifs <;> simp_all

lemma concludes (s : Bool) : (tree s).concl = ctx s := by
  funext z
  by_cases a : z = [2]
  · subst z; cases s <;> rfl
  by_cases b : z = w s
  · subst z; cases s <;> rfl
  cases s <;> simp only [tree,PT.concl,ctx,Perm.unOp,Perm.andOp,axOp,
    Perm.URule.digits,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,w,
    Bool.false_eq_true,ite_false,ite_true] at * <;> split_ifs <;> first | rfl | grind

theorem proves (s : Bool) : Perm.Proves (tree s) (ctx s) :=
  ⟨wf s,concludes s,ctx_incomp s⟩

abbrev input (s : Bool) := strongProof (proves s)

lemma free (s : Bool) : StrongAt (input s) 0 :=
  ⟨_,proves s,by cases s <;> rfl,iso_refl _⟩

def bits : (Unit ⊕ Unit) ≃ Bool where
  toFun := Sum.elim (fun _ => false) (fun _ => true)
  invFun b := if b then .inr () else .inl ()
  left_inv := by rintro (⟨⟩|⟨⟩) <;> rfl
  right_inv := by intro b; cases b <;> rfl

def lab : (s : Bool) → (tree s).Wire ≃ Bool
  | false => bits
  | true => bits

lemma cut_eq (s : Bool) :
    Perm.direct (tree s) (lab s) [2] = some (merge (point false s) (point true s)) := by
  cases s <;> rfl

lemma tensor_eq (s : Bool) :
    Perm.direct (tree s) (lab s) (w s) =
      some (fork true (point false (!s)) (point true (!s))) := by
  cases s <;> rfl

lemma cut_rec (s i : Bool) :
    Weak.Record (Perm.direct (tree s) (lab s)) (i,s) [2] [] := by
  refine ⟨_,cut_eq s,?_⟩
  cases i <;> simp [merge,point]

lemma branch_rec (s i : Bool) :
    Weak.Record (Perm.direct (tree s) (lab s)) (i,!s) (w s) [i] := by
  refine ⟨_,tensor_eq s,?_⟩
  cases i <;> simp [fork,point]

lemma tensor_edge (s : Bool) :
    Weak.Edge (Perm.direct (tree s) (lab s)) (false,!s) (true,!s) := by
  refine ⟨_,_,tensor_eq s,Or.inl ?_⟩
  simp [fork,point]
  exact Multiset.mem_product.mpr ⟨by simp,by simp⟩

def cutSite (s : Bool) : Site (ctx s) :=
  ⟨[2],lit 0 s,by cases s <;> rfl,by cases s <;> exact ()⟩

def branchSite (s i : Bool) : Site (ctx s) :=
  ⟨w s,tensor s,by cases s <;> rfl,by
    cases s <;> cases i
    · exact Sum.inl ()
    · exact Sum.inr ()
    · exact Sum.inl ()
    · exact Sum.inr ()⟩

lemma coordinates (s : Bool) :
    ∃ d : Signing (input s) Bool,
      (∀ i, d.tips (i,s) = cutSite s) ∧
      (∀ i, d.tips (i,!s) = branchSite s i) ∧ d.C.Adj (false,!s) (true,!s) := by
  obtain ⟨e,g,c,r⟩ := trace_core (strong_proves (proves s)) (core_strong (wf s)) (lab s)
  have cut (i) : (input s).h (e (i,s)) = cutSite s := by
    have a := (r _ _ _).mp (cut_rec s i)
    exact Site.unique a.1 (a.2.trans (by cases s <;> rfl))
  have branch (i) : (input s).h (e (i,!s)) = branchSite s i := by
    have a := (r _ _ _).mp (branch_rec s i)
    exact Site.unique a.1 (a.2.trans (by cases s <;> cases i <;> rfl))
  refine ⟨⟨fun _ => 0,e,?_,fun u v => (c u v).symm⟩,cut,branch,(g _ _).mp (tensor_edge s)⟩
  rintro ⟨i,b⟩
  by_cases h : b = s
  · subst b; erw [cut]; cases s <;> rfl
  have k : b = !s := by cases b <;> cases s <;> simp_all
  subst b
  erw [branch]
  cases s <;> cases i <;> rfl

end Grid

end PWS.LKStar.Atomic
