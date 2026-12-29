import ProofsWithoutSyntax.LKStarShortestMix

/-!
# A quantitative version of the G6-MF Mix elimination construction

Each Mix consumes one empty conjunction. The first such slot needs
no contraction when the root is already empty. Reserving a further
slot costs one contraction. The formula size of a slot is immaterial.
-/
namespace PWS.LKStar.Shortest
open Perm Weak Image MixFree Weak.Marked

namespace Reserve

variable {s t : MPT} {p : WPT} {l : List Addr} {x : Addr} {A B : Formula}
  {n m : ℕ}

def cost : MPT → ℕ
  | .ax .. => 1
  | .star => 0
  | .wk _ _ p | .un _ _ p | .mark _ p => cost p + 1
  | .and _ p q | .mix p q => cost p + cost q + 1

lemma cost_embed (u : WPT) : cost (Marked.embed u) = nodes u := by
  induction u <;> simp_all [Marked.embed,cost,nodes]

lemma code_cost (a : Code A B s l t) : cost t = cost s + 2 * l.length := by
  induction a <;> simp only [cost,K,List.length_nil,List.length_cons,List.length_append] at * <;>
    omega

lemma address (u : WPT) (σ : Addr → Addr) :
    nodes (u.readdress σ) = nodes u ∧ wMixes (u.readdress σ) = wMixes u := by
  induction u <;> simp_all [WPT.readdress,nodes,wMixes]

def Fits (s : MPT) (n : ℕ) : Prop :=
  ∃ u : WPT, MarkedEq s (Marked.embed u) ∧ mMixes (Marked.embed u) = 0 ∧ nodes u ≤ n

lemma Fits.before (e : MarkedEq s t) (a : Fits t n) : Fits s n := by
  obtain ⟨u,c,z,b⟩ := a
  exact ⟨u,e.trans c,z,b⟩

lemma Fits.mono (a : Fits s n) (l : n ≤ m) : Fits s m := by
  obtain ⟨u,c,z,b⟩ := a
  exact ⟨u,c,z,b.trans l⟩

lemma Fits.un {r : URule} (a : Fits s n) : Fits (.un r x s) (n+1) := by
  obtain ⟨u,c,z,b⟩ := a
  exact ⟨.un r x u,c.un,z,Nat.succ_le_succ b⟩

/-- Split one unhit slot into n+1. Closing it takes exactly n contractions. -/
lemma reserve (n : ℕ) (h : MGood (.wk x (.conj A B) (Marked.embed p))) :
    ∃ l : List Addr, l.length = n+1 ∧ MGood (Marked.pad A B l (Marked.embed p)) ∧
      (∀ m, Fits (Marked.pad A B l (Marked.embed p)) m →
        Fits (.wk x (.conj A B) (Marked.embed p)) (m+n)) := by
  induction n generalizing p x with
  | zero => exact ⟨[x],rfl,h,fun _ a => a⟩
  | succ n ih =>
    have w := double_good h
    obtain ⟨l,len,g,close⟩ := ih (p:=.wk (3::x) (.conj A B) p) w.un
    refine ⟨l ++ [3::x],by simp [len],?_⟩
    rw [pad_append]
    exact ⟨g,fun m a => (close m a).un.before (double_wk w).symm.sound⟩

lemma empty_root (h : MGood (.wk x (.conj A B) (Marked.embed p))) (k : 0 < wMixes p) :
    Fits (.wk x (.conj A B) (Marked.embed p)) (nodes p + 3 * wMixes p - 1) := by
  obtain ⟨l,len,g,close⟩ := reserve (wMixes p - 1) h
  have len' : l.length = mMixes (Marked.embed p) := by rw [mMixes_embed]; omega
  obtain ⟨u,c⟩ := code_ordinary A B p l len'
  have e := code_cost c
  rw [cost_embed,cost_embed] at e
  exact (close _ ⟨u,c.interpret g,c.noMix,le_refl _⟩).mono (by omega)

/-- For a possibly hit conjunction, reserve a fresh copy, then contract it
against the original. All the other contractions combine empty copies. -/
lemma at_root (h : MGood (Marked.embed p)) (e : (Marked.embed p).concl x = some (.conj A B))
    (k : 0 < wMixes p) : Fits (Marked.embed p) (nodes p + 3 * wMixes p) := by
  have b := Nat.lt_succ_self (Marked.bound (Marked.embed p))
  have w := pushed_good h e b
  have j := undo_push h e b
  rw [← embed_readdress] at w j
  have a := address p (pushCopy x (Marked.bound (Marked.embed p) + 1))
  have f := empty_root w.un (by rw [a.2]; exact k)
  exact (f.un.before j.symm.sound).mono (by rw [a.1,a.2]; omega)

end Reserve
end PWS.LKStar.Shortest
