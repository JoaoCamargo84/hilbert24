import ProofsWithoutSyntax.LKStarG6MFLiteral
import ProofsWithoutSyntax.LKStarMFOpen

noncomputable section
open scoped Classical

namespace PWS.LKStar.Image
open PWS.LKStar.Formula Graph
open Perm (Addr ASeq NetAt Val PT)
open Weak (WPT WProves WGood)

variable {V W ι κ : Type} {Γ : ASeq} {A B : Formula} {x y z : Addr}
  {G : SimpleGraph V} {P Q : V → Path → Prop} {D S : Set V}
  {N : NetAt ι} {t : PT} {p : WPT} {X Y : Annals Γ}

/-! ## Removing every Mix using one weakened conjunction

The simulation is internal to the marked calculus. Both the generated
code and the proof left after discharging its slots are ordinary. -/

open Weak.Marked

/-- Split precisely the available number of slots into the two sublists. -/
private lemma split_slots (l : List Addr) {n m : ℕ} (h : l.length = n + m) :
    ∃ j k : List Addr, l = j ++ k ∧ j.length = n ∧ k.length = m := by
  exact ⟨l.take n,l.drop n,(List.take_append_drop n l).symm,by simp [h],by simp [h]⟩

/-- Allocate a different slot to each Mix. Well-formedness of the chosen
addresses enters later through the padded source of `Code.interpret`. -/
lemma code_ordinary (A B : Formula) (p : WPT) (l : List Addr)
    (len : l.length = mMixes (embed p)) :
    ∃ u : WPT, Code A B (embed p) l (embed u) := by
  induction p generalizing l with
  | ax x y n =>
    have e : l = [] := List.length_eq_zero_iff.mp len
    subst l
    exact ⟨.ax x y n,.ax⟩
  | wk x D p ih =>
    obtain ⟨u,c⟩ := ih l len
    exact ⟨.wk x D u,.wk c⟩
  | un r x p ih =>
    obtain ⟨u,c⟩ := ih l len
    exact ⟨.un r x u,.un c⟩
  | and x p q i j =>
    change l.length = mMixes (embed p) + mMixes (embed q) at len
    obtain ⟨a,b,rfl,ha,hb⟩ := split_slots l len
    obtain ⟨u,c⟩ := i a ha
    obtain ⟨v,d⟩ := j b hb
    exact ⟨.and x u v,.and c d⟩
  | mix p q i j =>
    change l.length = mMixes (embed p) + mMixes (embed q) + 1 at len
    cases l with
    | nil => simp at len
    | cons x l =>
      obtain ⟨a,b,rfl,ha,hb⟩ := split_slots l (Nat.succ.inj len)
      obtain ⟨u,c⟩ := i a ha
      obtain ⟨v,d⟩ := j b hb
      exact ⟨.and x (.wk (0::x) A u) (.wk (1::x) B v),.mix c d⟩

/-- The output type rules out both marks and empty leaves. -/
def Eliminable (s : MPT) : Prop :=
  ∃ u : WPT, MarkedEq s (embed u) ∧ mMixes (embed u) = 0

lemma Eliminable.before {s t : MPT} (e : MarkedEq s t) (h : Eliminable t) :
    Eliminable s := by
  obtain ⟨u,c,m⟩ := h
  exact ⟨u,e.trans c,m⟩

lemma Eliminable.un {s : MPT} {r : Perm.URule} (h : Eliminable s) :
    Eliminable (.un r x s) := by
  obtain ⟨u,c,m⟩ := h
  exact ⟨.un r x u,c.un,m⟩

/-- Undoing a contraction of two weakenings creates one more available
slot. The continuation rebuilds only ordinary inferences. -/
lemma reserve_ordinary (n : ℕ) (h : MGood (.wk x (.conj A B) (embed p))) :
    ∃ l : List Addr, l.length = n ∧ MGood (pad A B l (embed p)) ∧
      (Eliminable (pad A B l (embed p)) → Eliminable (.wk x (.conj A B) (embed p))) := by
  induction n generalizing p x with
  | zero =>
    refine ⟨[],rfl,h.wk,?_⟩
    rintro ⟨u,c,m⟩
    exact ⟨.wk x (.conj A B) u,c.wk,m⟩
  | succ n ih =>
    have w := double_good h
    obtain ⟨l,len,g,close⟩ := ih (p:=.wk (3::x) (.conj A B) p) w.un
    refine ⟨l ++ [3::x],by simp [len],?_⟩
    rw [pad_append]
    exact ⟨g,fun a => (close a).un.before (double_wk w).symm.sound⟩

theorem eliminate_weakened (h : MGood (.wk x (.conj A B) (embed p))) :
    Eliminable (.wk x (.conj A B) (embed p)) := by
  obtain ⟨l,len,g,close⟩ := reserve_ordinary (mMixes (embed p)) h
  obtain ⟨u,c⟩ := code_ordinary A B p l len
  exact close ⟨u,c.interpret g,c.noMix⟩

/-- Push the original root to the surviving copy at 3::x and use
the extra copy at 2::x to absorb arbitrarily many Mix inferences. -/
theorem eliminate_root (h : MGood (embed p)) (m : (embed p).concl x = some (.conj A B)) :
    Eliminable (embed p) := by
  have b := Nat.lt_succ_self (bound (embed p))
  have w := pushed_good h m b
  have e := undo_push h m b
  rw [← embed_readdress] at w e
  exact (eliminate_weakened w.un).un.before e.symm.sound

end PWS.LKStar.Image
