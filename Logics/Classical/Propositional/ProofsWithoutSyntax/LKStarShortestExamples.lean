import ProofsWithoutSyntax.LKStarShortestCore
import ProofsWithoutSyntax.LKStarMFExamples

/-!
# Representatives attaining the root bound
-/
namespace PWS.LKStar.Shortest
open Perm Weak Weak.Full Image PWS.LKStar.Formula
open MixFree (nodes wMixes)

variable {Γ : ASeq} {u : WPT} {mix : Bool} {X : Annals Γ} {n : ℕ}

/-- The asserted minimum includes membership in both systems. -/
def Optimal (mix : Bool) (X : Annals Γ) (n : ℕ) : Prop :=
  IsLeast (weakLengths mix X) n ∧ IsLeast (fullLengths mix X) n

lemma optimal_of_lower (w : n ∈ weakLengths mix X)
    (l : ∀ {m}, m ∈ fullLengths mix X → n ≤ m) : Optimal mix X n :=
  ⟨⟨w,fun _ e => l (weak_subset_full mix X e)⟩,weak_subset_full mix X w,fun _ e => l e⟩

/-- Any presentation consisting of literal axioms, Mix and weakenings is shortest. -/
theorem zero_excess (h : WProves u Γ) (i : X.toData.Iso (Weak.toCombinatorialProof h).toData)
    (m : Allows mix (wMixes u)) (z : toll 0 u = 0) :
    Optimal mix X (nodes u) := by
  apply optimal_of_lower ⟨u,h,m,i,rfl⟩
  intro n l
  have b := full_lower l
  have a := weak_account h
  rw [toll_eq,Nat.zero_mul,Nat.add_zero] at z
  omega

open Weak.Marked.Tests in
/-- Figure 4. The four-step presentation U admits V of length three.
The same lower bound holds with compound identity and with Mix. -/
theorem four_three_optimal (mix : Bool) :
    Optimal mix (Weak.toCombinatorialProof proves_U) 3 :=
  zero_excess proves_V four_three.2.2.2.2.2.1 (.inr rfl) rfl

/-- h+1 independent axiom pairs, with arbitrary (possibly repeated) atoms. -/
def pairs (a : ℕ → ℕ) : ℕ → WPT
  | 0 => .ax [0] [1] (a 0)
  | h+1 => .mix (pairs a h) (.ax [2*h+2] [2*h+3] (a (h+1)))

def unused (n : ℕ) (u : WPT) : List Formula → WPT
  | [] => u
  | A::l => .wk [n+l.length] A (unused n u l)

def Below (u : WPT) (n : ℕ) := ∀ z, u.concl z ≠ none → ∃ i < n, z = [i]

lemma pairs_spec (a : ℕ → ℕ) (h : ℕ) :
    (pairs a h).WF ∧ Below (pairs a h) (2*h+2) ∧ toll 0 (pairs a h) = 0 ∧
      nodes (pairs a h) = 2*h+1 := by
  induction h with
  | zero =>
    refine ⟨by simp [pairs,WPT.WF],?_,rfl,rfl⟩
    intro z e
    simp only [pairs,WPT.concl,axOp] at e
    split_ifs at e with b c
    · exact ⟨0,by decide +kernel,b⟩
    · exact ⟨1,by decide +kernel,c⟩
    · contradiction
  | succ h ih =>
    obtain ⟨w,r,t,k⟩ := ih
    have d (z) (e : (pairs a h).concl z ≠ none) :
        (WPT.ax [2*h+2] [2*h+3] (a (h+1))).concl z = none := by
      obtain ⟨i,j,rfl⟩ := r z e
      simp [WPT.concl,axOp,j.ne,show i ≠ 2*h+3 by omega]
    refine ⟨⟨w,by simp [WPT.WF],fun z => or_iff_not_imp_left.mpr (d z)⟩,?_,?_,?_⟩
    · intro z e
      by_cases b : (pairs a h).concl z = none
      · simp only [pairs,WPT.concl,mixOp,b,Option.none_or,axOp] at e
        split_ifs at e with b c
        · exact ⟨_,by omega,b⟩
        · exact ⟨_,by omega,c⟩
        · contradiction
      obtain ⟨i,j,g⟩ := r z b
      exact ⟨i,by omega,g⟩
    · simp [pairs,toll,t]
    · simp only [pairs,nodes,k]; omega

lemma unused_spec (b : Below u n) (w : u.WF) (l : List Formula) :
    (unused n u l).WF ∧ Below (unused n u l) (n+l.length) ∧
      toll 0 (unused n u l) = toll 0 u ∧ nodes (unused n u l) = nodes u + l.length := by
  induction l with
  | nil => exact ⟨w,b,rfl,rfl⟩
  | cons A l ih =>
    obtain ⟨w',r,t,k⟩ := ih
    refine ⟨⟨w',?_⟩,?_,t,?_⟩
    · by_contra e
      obtain ⟨i,j,c⟩ := r _ e
      simp at c
      omega
    · intro z e
      by_cases d : z = [n+l.length]
      · exact ⟨_,by simp,d⟩
      obtain ⟨i,j,c⟩ := r z (by simpa [unused,WPT.concl,addRoot,d] using e)
      exact ⟨i,by simp; omega,c⟩
    · simp [unused,nodes,k,add_assoc]

/-- For h+1 pairs and j unused roots the optimum is 2(h+1)+j-1. -/
theorem pairs_optimal (a : ℕ → ℕ) (h : ℕ) (l : List Formula) :
    let v := unused (2*h+2) (pairs a h) l
    ∃ w : WProves v v.concl, Optimal true (Weak.toCombinatorialProof w) (2*(h+1)+l.length-1) := by
  intro v
  obtain ⟨w,b,z,k⟩ := pairs_spec a h
  obtain ⟨w',b',z',k'⟩ := unused_spec b w l
  have i : Incomp v.concl := by
    intro x y s t f
    obtain ⟨_,_,rfl⟩ := b' x s
    obtain ⟨_,_,rfl⟩ := b' y t
    exact f.eq_of_length rfl
  have g : WProves v v.concl := ⟨w',rfl,i⟩
  refine ⟨g,?_⟩
  rw [show 2*(h+1)+l.length-1 = nodes v by unfold v; omega]
  exact zero_excess g (iso_refl _) (.inl rfl) (z'.trans z)

end PWS.LKStar.Shortest
