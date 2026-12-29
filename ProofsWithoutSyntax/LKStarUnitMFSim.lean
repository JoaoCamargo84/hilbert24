import ProofsWithoutSyntax.LKStarUnitDMFRoot

/-! # One-step simulation interface

The input supplies one spare address z. A move can use it, return one
active copy, or keep the set of active copies. The relation is directed,
so an arbitrary assignment can be continued from either end of an edge.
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

variable {l k j : List Addr} {σ : Addr → Addr}

/-- A substitution on the old proof must fix each auxiliary address
and the two inputs of its simulated Mix. -/
def Fixes (σ : Addr → Addr) (l : List Addr) : Prop :=
  ∀ x ∈ l, σ x = x ∧ σ (0::x) = 0::x ∧ σ (1::x) = 1::x

lemma Safe.fixes (s : Safe Γ l) (m : Γ x ≠ none)
    (f : ∀ y, ¬ x <:+ y → σ y = y) : Fixes σ l := by
  intro y b
  have d := (s.apart y b x m).symm
  exact ⟨f _ d.1,f _ (deeperR d 0).1,f _ (deeperR d 1).1⟩

lemma Fixes.left (f : Fixes σ (l++k)) : Fixes σ l :=
  fun x a => f x (List.mem_append_left k a)
lemma Fixes.right (f : Fixes σ (l++k)) : Fixes σ k :=
  fun x a => f x (List.mem_append_right l a)
lemma Fixes.tail (f : Fixes σ (x::l)) : Fixes σ l :=
  fun y a => f y (List.mem_cons_of_mem x a)

lemma readdressK (f : Fixes σ (x::l)) :
    (K x A B p q).readdress σ = K x A B (p.readdress σ) (q.readdress σ) := by
  obtain ⟨e,m,n⟩ := f x (by simp)
  simp [K,MPT.readdress,e,m,n]

lemma Code.readdress (c : Code A B p l u) (f : Fixes σ l) :
    Code A B (p.readdress σ) l (u.readdress σ) := by
  induction c with
  | truth => exact .truth
  | ax => exact .ax
  | star => exact .star
  | wk _ i => exact .wk (i f)
  | mark _ i => exact .mark (i f)
  | un _ i => exact .un (i f)
  | and _ _ i j => exact .and (i f.left) (j f.right)
  | mix _ _ i j =>
    rw [readdressK f]
    exact .mix (i f.tail.left) (j f.tail.right)

/-- Pull back the assignment, even for the noninvertible dropCopy map. -/
lemma Code.of_readdress (c : Code A B (p.readdress σ) l u) (f : Fixes σ l) :
    ∃ v, Code A B p l v ∧ u = v.readdress σ := by
  induction p generalizing l u with
  | one => cases c; exact ⟨_,.truth,rfl⟩
  | ax => cases c; exact ⟨_,.ax,rfl⟩
  | star => cases c; exact ⟨_,.star,rfl⟩
  | wk _ _ _ i =>
    cases c with
    | wk b =>
      obtain ⟨_,d,rfl⟩ := i b f
      exact ⟨_,.wk d,rfl⟩
  | mark _ _ i =>
    cases c with
    | mark b =>
      obtain ⟨_,d,rfl⟩ := i b f
      exact ⟨_,.mark d,rfl⟩
  | un _ _ _ i =>
    cases c with
    | un b =>
      obtain ⟨_,d,rfl⟩ := i b f
      exact ⟨_,.un d,rfl⟩
  | and _ _ _ i j =>
    cases c with
    | and a b =>
      obtain ⟨_,d,rfl⟩ := i a f.left
      obtain ⟨_,e,rfl⟩ := j b f.right
      exact ⟨_,.and d e,rfl⟩
  | mix _ _ i j =>
    cases c with
    | mix a b =>
      obtain ⟨_,d,rfl⟩ := i a f.tail.left
      obtain ⟨_,e,rfl⟩ := j b f.tail.right
      exact ⟨_,.mix d e,(readdressK f).symm⟩

inductive Change (A B : Formula) (z : Addr) (l : List Addr) (u : MPT) :
    List Addr → MPT → Prop where
  | same {k : List Addr} {v : MPT} : l.Perm k → Walk u v → Change A B z l u k v
  | take {k : List Addr} {v : MPT} : (z::l).Perm k → Walk (.wk z (.conj A B) u) v →
      Change A B z l u k v
  | give {k : List Addr} {v : MPT} {x : Addr} : l.Perm (x::k) → Walk u (.wk x (.conj A B) v) →
      Change A B z l u k v

def Result (A B : Formula) (z : Addr) (l : List Addr) (u q : MPT) : Prop :=
  ∃ k v, Code A B q k v ∧ Change A B z l u k v

def Runs (A B : Formula) (p q : MPT) : Prop :=
  ∀ {l u z}, Code A B p l u → Safe p.concl (z::l) → Result A B z l u q

def Sim (A B : Formula) (p q : MPT) : Prop := Runs A B p q ∧ Runs A B q p

lemma Result.forward (c : Code A B p l u) (d : Code A B q k v) (h : MGood p)
    (s : Safe p.concl (z::l)) (e : l.Perm k) (a : Safe p.concl l → Route u v) : Result A B z l u q :=
  ⟨_,_,d,.same e (a s.tail (c.good h s.tail))⟩

lemma Result.backward (c : Code A B p l u) (h : MGood p)
    (s : Safe p.concl (z::k)) (e : l.Perm k) (a : Safe p.concl l → Route u v) : Result A B z k v p :=
  ⟨_,_,c,.same e.symm (a (s.tail.perm e.symm) (c.good h (s.tail.perm e.symm))).symm⟩

lemma Result.keep (d : Code A B q k v) (e : l.Perm k) (a : Walk u v) :
    Result A B z l u q := ⟨_,_,d,.same e a⟩

lemma Code.spare (a : Code A B p l u) (h : MGood p) (s : Safe p.concl (z::l)) :
    MGood (.wk z (.conj A B) u) :=
  (a.interpret (s.tail.good h A B)).wk.good (s.good h A B)

lemma Safe.other (a : Step true p q) (s : Safe q.concl l) : Safe p.concl l :=
  a.structural.2.symm ▸ s

lemma Route.kmarkL (d : Indep x y) (m : p.concl y ≠ none) :
    Route (.mark y (K x A B p q)) (K x A B (.mark y p) q) :=
  (Route.rule (.m2andL (by simp [MPT.concl,addRoot,(d.cons_ne 0).symm,m])
    (d.cons_ne 0).symm)).trans (Route.rule (.m2wk (d.cons_ne 0).symm)).andL

lemma Route.kmarkR (d : Indep x y) (m : q.concl y ≠ none) :
    Route (.mark y (K x A B p q)) (K x A B p (.mark y q)) :=
  (Route.rule (.m2andR (by simp [MPT.concl,addRoot,(d.cons_ne 1).symm,m])
    (d.cons_ne 1).symm)).trans (Route.rule (.m2wk (d.cons_ne 1).symm)).andR

lemma Safe.mark (s : Safe (MPT.mark y p).concl l) : Safe p.concl l := s

/-- Permutations only reorder entire lists of unchanged assignments. -/
macro "slot_perm" : tactic => `(tactic|
  (apply Multiset.coe_eq_coe.mp
   try simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add]
   all_goals ac_rfl))

end PWS.LKStar.Units.Structural.Weak.Marked
