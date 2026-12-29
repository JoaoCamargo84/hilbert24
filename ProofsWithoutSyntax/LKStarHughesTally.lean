import ProofsWithoutSyntax.LKStarHughesSample

/-!
# Counting verdicts

The sample consists of the 154 listed cuts and of the same cuts with p and ¬p exchanged. The
kernel evaluates both halves in pieces of at most 39 cuts.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open Perm (PT URule)

/-! ## The sample -/

namespace Sample

/-- Exchange the two literals. -/
def mirror : Formula → Formula
  | .lit x s => .lit x !s
  | .conj A B => .conj (mirror A) (mirror B)
  | .disj A B => .disj (mirror A) (mirror B)

def mirrorRule : URule → URule
  | .or₀ B => .or₀ (mirror B)
  | .or₁ A => .or₁ (mirror A)
  | .or₂ => .or₂
  | .ctr => .ctr

def mirrorProof : PT → PT
  | .ax x y a => .ax y x a
  | .un r x t => .un (mirrorRule r) x (mirrorProof t)
  | .and x t u => .and x (mirrorProof t) (mirrorProof u)
  | .mix t u => .mix (mirrorProof t) (mirrorProof u)

/-- The number of axioms. -/
def links : PT → ℕ
  | .ax .. => 1
  | .un _ _ t => links t
  | .and _ t u | .mix t u => links t + links u

/-- All cuts of the list with at most four links. -/
def listed : List Trial := inputs.flatMap fun g => g.2.1.flatMap fun x =>
  (g.2.2.filter fun y => links x + links y ≤ 4).map fun y => ⟨g.1,x,y⟩

/-- The same with p and ¬p exchanged. -/
def mirrored : List Trial := listed.map fun k => ⟨mirror k.A,mirrorProof k.x,mirrorProof k.y⟩

def sample : List Trial := listed ++ mirrored

def piece (L : List Trial) (n : ℕ) : List Trial := (L.drop (39 * n)).take 39

end Sample

/-! ## Counting -/

/-- G8b has at most one result, up to isomorphism. -/
def Trial.One (k : Trial) : Prop :=
  ∃ c : k.Cut, ∀ Y Z, Trial.Large c Y → Trial.Large c Z → Y.toData.Iso Z.toData

lemma Trial.one {k : Trial} {v : Bool × Bool} (h : Eval.verdict k = some v) : k.One := by
  obtain ⟨c,o,_⟩ := Trial.verdict_spec h
  exact ⟨c,o⟩

/-- All members of L are cuts for which G8b has at most one result, and each of the three
verdicts occurs so many times. -/
structure Tally (L : List Trial) (a b c : ℕ) : Prop where
  cut : ∀ k ∈ L, k.Cut
  one : ∀ k ∈ L, k.One
  agree : L.countP (fun k => k.Agree) = a
  partly : L.countP (fun k => k.Partly) = b
  apart : L.countP (fun k => k.Apart) = c

namespace Eval

/-- Add one verdict. -/
def score (v : Bool × Bool) (s : ℕ × ℕ × ℕ) : Option (ℕ × ℕ × ℕ) :=
  cond v.1 (cond v.2 (some (s.1,Nat.succ s.2.1,s.2.2)) (some (Nat.succ s.1,s.2)))
    (cond v.2 (some (s.1,s.2.1,Nat.succ s.2.2)) none)

/-- The numbers of the three verdicts, if every cut has one. -/
def tally (L : List Trial) : Option (ℕ × ℕ × ℕ) :=
  List.rec (some (0,0,0)) (fun k _ r => Option.rec none (fun s =>
    Option.rec none (fun v => score v s) (verdict k)) r) L

theorem tally_spec {L : List Trial} {a b c : ℕ} (h : tally L = some (a,b,c)) :
    Tally L a b c := by
  induction L generalizing a b c with
  | nil => cases h; exact ⟨by simp,by simp,rfl,rfl,rfl⟩
  | cons k L ih =>
    have step (r) (e : tally L = r) : tally (k :: L) = Option.rec none (fun s =>
        Option.rec none (fun v => score v s) (verdict k)) r := by rw [← e]; rfl
    cases e : tally L with
    | none => rw [step _ e] at h; cases h
    | some s =>
      rw [step _ e] at h
      obtain ⟨a',b',c'⟩ := s
      have t := ih e
      cases v : verdict k with
      | none => rw [v] at h; cases h
      | some w =>
        rw [v] at h
        have one := List.forall_mem_cons.mpr ⟨Trial.one v,t.one⟩
        obtain ⟨_|_,_|_⟩ := w <;> cases h
        · have p := Trial.apart v
          obtain ⟨cut,_⟩ := id p
          refine ⟨List.forall_mem_cons.mpr ⟨cut,t.cut⟩,one,?_,?_,?_⟩
          · rw [List.countP_cons_of_neg (by simpa using fun q => Trial.agree_apart q p),t.agree]
          · rw [List.countP_cons_of_neg (by simpa using fun q => Trial.partly_apart q p),t.partly]
          · rw [List.countP_cons_of_pos (by simpa using p),t.apart]
        · have p := Trial.agree v
          obtain ⟨cut,_⟩ := id p
          refine ⟨List.forall_mem_cons.mpr ⟨cut,t.cut⟩,one,?_,?_,?_⟩
          · rw [List.countP_cons_of_pos (by simpa using p),t.agree]
          · rw [List.countP_cons_of_neg (by simpa using fun q => Trial.agree_partly p q),t.partly]
          · rw [List.countP_cons_of_neg (by simpa using fun q => Trial.agree_apart p q),t.apart]
        · have p := Trial.partly v
          obtain ⟨cut,_⟩ := id p
          refine ⟨List.forall_mem_cons.mpr ⟨cut,t.cut⟩,one,?_,?_,?_⟩
          · rw [List.countP_cons_of_neg (by simpa using fun q => Trial.agree_partly q p),t.agree]
          · rw [List.countP_cons_of_pos (by simpa using p),t.partly]
          · rw [List.countP_cons_of_neg (by simpa using fun q => Trial.partly_apart p q),t.apart]

end Eval

lemma Tally.append {L M : List Trial} {a b c a' b' c' : ℕ} (h : Tally L a b c)
    (k : Tally M a' b' c') : Tally (L ++ M) (a + a') (b + b') (c + c') where
  cut := fun q m => (List.mem_append.mp m).elim (h.cut q) (k.cut q)
  one := fun q m => (List.mem_append.mp m).elim (h.one q) (k.one q)
  agree := by rw [List.countP_append,h.agree,k.agree]
  partly := by rw [List.countP_append,h.partly,k.partly]
  apart := by rw [List.countP_append,h.apart,k.apart]

namespace Sample

lemma tally_take {L : List Trial} (n : ℕ) {a b c a' b' c' : ℕ} (h : Tally (L.take (39 * n)) a b c)
    (k : Tally (piece L n) a' b' c') :
    Tally (L.take (39 * (n + 1))) (a + a') (b + b') (c + c') := by
  rw [Nat.mul_succ,List.take_add]
  exact h.append k

lemma tally_none (L : List Trial) : Tally (L.take (39 * 0)) 0 0 0 :=
  ⟨by simp,by simp,rfl,rfl,rfl⟩

end Sample

end PWS.LKStar.Hughes
