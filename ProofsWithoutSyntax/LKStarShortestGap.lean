import ProofsWithoutSyntax.LKStarShortestExamples
import ProofsWithoutSyntax.LKStarShortestDepth

/-!
# One link, two placements and an unbounded difference of minima

The atoms need not be distinct. The same two constructions and the same
lower bounds work with and without Mix.
-/
noncomputable section
namespace PWS.LKStar.Shortest
open Perm Weak Image PWS.LKStar.Formula
open MixFree (nodes wMixes)

variable {Γ : ASeq} {ι : Type} {x y : Addr} {u : WPT} {a b k : ℕ}

/-- The positive end sits k left turns below the root. -/
def nest (a b : ℕ) : ℕ → Formula
  | 0 => lit a false
  | k+1 => disj (nest a b k) (lit b false)

def chain (a b : ℕ) : ℕ → Addr → PT
  | 0, x => .ax x [1] a
  | k+1, x => .un (.or₀ (lit b false)) x (chain a b k (0::x))

lemma raise_left {α : Type} (A : Formula) (x : Addr) (l r v : α) :
    unOp (.or₀ A) x (some v) (axOp (0::x) [1] l r) = axOp x [1] v r := by
  funext z
  by_cases h : z = 0::x
  · subst z; simp [unOp,URule.digits,axOp]
  · simp [unOp,URule.digits,axOp,h]

lemma chain_concl (a b k : ℕ) (x : Addr) :
    (chain a b k x).concl = axOp x [1] (nest a b k) (lit a true) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [chain,PT.concl,ih,nest]
    apply Eq.trans _ (raise_left (lit b false) x (nest a b k) (lit a true) _)
    simp [URule.seq,axOp]

lemma chain_wf (d : x ≠ [1]) : (chain a b k x).WF := by
  induction k generalizing x with
  | zero => exact d
  | succ k ih =>
    refine ⟨ih (by simp),?_,?_⟩ <;> simp [chain_concl,URule.seq,axOp,d]

lemma chain_cost (a b k : ℕ) (x : Addr) :
    nodes (strong (chain a b k x)) = k+1 ∧ wMixes (strong (chain a b k x)) = 0 := by
  induction k generalizing x with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih => simp [chain,strong,nodes,wMixes,(ih (0::x)).1,(ih (0::x)).2]

def single (i : ι) (k : ℕ) : Graph ι := ⟨{((i,false), List.replicate k false)},0⟩

/-- Label the unique wire. This is the whole drawing, including all edges. -/
lemma chain_draw (a b k : ℕ) (x : Addr) (f : (chain a b k x).Wire → ι) :
    ∃ i, Perm.direct (chain a b k x) f = axOp x [1] (single i k) (Graph.point i true) := by
  induction k generalizing x with
  | zero => exact ⟨f (),rfl⟩
  | succ k ih =>
    obtain ⟨i,c⟩ := ih (0::x) f
    refine ⟨i,?_⟩
    change unOp _ _ (URule.graph x (Perm.direct (chain a b k (0::x)) f) (.or₀ (lit b false)))
      (Perm.direct (chain a b k (0::x)) f) = _
    rw [c]
    apply Eq.trans _ (raise_left (lit b false) x (single i k) (Graph.point i true) _)
    simp [URule.graph,axOp,single,Graph.fork,Graph.empty,List.replicate_succ]

def OneLink (X : Annals Γ) (x : Addr) (k : ℕ) : Prop :=
  ∃ e : Token Unit ≃ X.W,
    (∀ v w, ¬ X.C.Adj (e v) (e w)) ∧
    (∀ v w, X.colouring.r (e v) (e w)) ∧
    row X.h x (e ((),false)) (List.replicate k false) ∧ row X.h [1] (e ((),true)) []

theorem chain_link (h : WProves u Γ) (c : core u = chain a b k x) (d : x ≠ [1]) :
    OneLink (Weak.toCombinatorialProof h) x k := by
  have unit : Nonempty ((chain a b k x).Wire ≃ Unit) := by
    clear c
    induction k generalizing x with
    | zero => exact ⟨Equiv.refl Unit⟩
    | succ k ih => exact ih (x:=0::x) (by simp)
  obtain ⟨f⟩ := unit
  obtain ⟨e,i,j,r⟩ := trace_core h c f
  obtain ⟨⟨⟩,g⟩ := chain_draw a b k x f
  refine ⟨e,?_,fun v w => (j _ _).mp rfl,(r _ _ _).mp ?_,(r _ _ _).mp ?_⟩
  · intro v w l
    obtain ⟨z,G,m,t⟩ := (i _ _).mpr l
    rw [g,axOp] at m
    split_ifs at m <;> simp at m <;> subst G <;> simp [Graph.Linked,single,Graph.point] at t
  · exact ⟨single () k,by rw [g]; simp [axOp],by simp [single]⟩
  · exact ⟨Graph.point () true,by rw [g]; simp [axOp,d.symm],by simp [Graph.point]⟩

lemma chain_hit (h : WProves u Γ) (c : core u = chain a b k x) (a' : u.concl x ≠ none) :
    ∃ v, Record (Weak.CP u) v x (List.replicate k false) := by
  have e := ε_core u
  rw [c] at e
  obtain ⟨j,_,m⟩ := (excise_spec h.good e).2.2
  obtain ⟨i,l⟩ := chain_draw a b k x j
  refine ⟨(i,false),single i k,?_,by simp [single]⟩
  change cut (Weak.Ilax u) (Hub u.concl (Weak.Ilax u) ∅) x = _
  rw [m,l]
  simp [pad,a',axOp]

/-- Both graphs have this very same addressed target. -/
def triple (a b k : ℕ) : ASeq :=
  addRoot [0] (lit a false) (axOp [2] [1] (nest a b k) (lit a true))

def nearProof (a b k : ℕ) : WPT :=
  .wk [2] (nest a b k) (.ax [0] [1] a)

def farProof (a b k : ℕ) : WPT :=
  .wk [0] (lit a false) (strong (chain a b k [2]))

lemma triple_incomp : Incomp (triple a b k) := by
  have len (z) (h : triple a b k z ≠ none) : z.length = 1 := by
    simp only [triple,addRoot,axOp] at h
    split_ifs at h <;> simp_all
  intro z w i j d
  exact d.eq_of_length ((len z i).trans (len w j).symm)

lemma triple_flat : FlatAt (triple a b k) := by
  have l : Flat (nest a b k) := by induction k <;> simp_all [nest,Flat]
  intro z A m
  simp only [triple,addRoot,axOp] at m
  split_ifs at m <;> simp at m <;> subst A <;> simp [Flat,l]

lemma near_proves : WProves (nearProof a b k) (triple a b k) := by
  refine ⟨by simp [nearProof,WPT.WF,WPT.concl,axOp],?_,triple_incomp⟩
  funext z
  simp only [nearProof,WPT.concl,triple,addRoot,axOp]
  split_ifs <;> simp_all

lemma far_proves : WProves (farProof a b k) (triple a b k) := by
  refine ⟨⟨(strong_wf _).mpr (chain_wf (by simp)),?_⟩,?_,triple_incomp⟩
  · simp [strong_concl,chain_concl,axOp]
  · simp [farProof,WPT.concl,triple,strong_concl,chain_concl]

lemma far_core : core (farProof a b k) = chain a b k [2] := by
  apply Eq.trans _ (core_strong (chain_wf (by simp)))
  exact Option.some.inj ((ε_core _).symm.trans (ε_core _))

lemma near_core : core (nearProof a b k) = chain a b 0 [0] := by
  apply Eq.trans _ (core_strong (chain_wf (by simp)))
  exact Option.some.inj ((ε_core _).symm.trans (ε_core _))

def near (a b k : ℕ) : Annals (triple a b k) := Weak.toCombinatorialProof near_proves
def far (a b k : ℕ) : Annals (triple a b k) := Weak.toCombinatorialProof far_proves

theorem near_optimal (a b k : ℕ) (mix : Bool) : Optimal mix (near a b k) 2 :=
  zero_excess near_proves (iso_refl _) (.inr rfl) rfl

theorem far_optimal (a b k : ℕ) (mix : Bool) : Optimal mix (far a b k) (k+2) := by
  have h : WProves (farProof a b k) (triple a b k) := far_proves
  obtain ⟨c,m⟩ := chain_cost a b k [2]
  refine optimal_of_lower ⟨_,h,.inr m,iso_refl _,congrArg Nat.succ c⟩ ?_
  intro n t
  obtain ⟨v,r⟩ := chain_hit h far_core (by rw [h.2.1]; simp [triple,addRoot,axOp])
  have lower := endpoint_lower h triple_flat r t
  have width3 : 2 + 1 = width (triple a b k) + 0 :=
    weak_account (near_proves (a:=a) (b:=b) (k:=k))
  rw [List.length_replicate] at lower
  omega

/-- A single colour pair, no edges, identical negative endpoint, and the
same three roots. Moving just the positive endpoint costs exactly k. -/
theorem placement_gap (a b k : ℕ) :
    OneLink (near a b k) [0] 0 ∧ OneLink (far a b k) [2] k ∧
    ∀ mix, Optimal mix (near a b k) 2 ∧ Optimal mix (far a b k) (k+2) :=
  ⟨chain_link near_proves near_core (by simp),chain_link far_proves far_core (by simp),
    fun mix => ⟨near_optimal _ _ _ mix,far_optimal _ _ _ mix⟩⟩

theorem placement_noniso (a b : ℕ) (d : 0 < k) :
    ¬ (far a b k).toData.Iso (near a b k).toData := by
  intro i
  have m : 2 ∈ weakLengths true (far a b k) :=
    ⟨_,near_proves,.inl rfl,i,rfl⟩
  have := (far_optimal a b k true).1.2 m
  omega

end PWS.LKStar.Shortest
