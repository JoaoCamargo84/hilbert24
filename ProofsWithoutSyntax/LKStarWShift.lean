import ProofsWithoutSyntax.LKStarWFusion

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm

variable {ι κ : Type}

open PWS.LKStar.Graph

variable {Γ Δ : ASeq} {N M : Drawing ι} {S : Set Addr} {K J : Set ι}
  {t p q : WPT} {x y z : Addr} {A B : Formula} {r : URule} {f : t.Wire → ι}
  {g k : Graph ι} {name : ι → ℕ}

/-! Readdressing a sole contraction input.  At the finitely many relevant
depths this is prefix deletion. We extend it to a permutation only to use
the G4 transport lemmas. The extension can move unused addresses. -/

def liftTail (e : Addr ≃ Addr) : Addr ≃ Addr where
  toFun l := match l with | [] => [] | d :: s => d :: e s
  invFun l := match l with | [] => [] | d :: s => d :: e.symm s
  left_inv l := by cases l <;> simp
  right_inv l := by cases l <;> simp

def shorten (c : ℕ) : ℕ → Addr ≃ Addr
  | 0 => Equiv.swap [c] []
  | n+1 => (Equiv.swap [c] []).trans (liftTail (shorten c n))

lemma shorten_apply (c n : ℕ) (l : Addr) (h : l.length ≤ n) :
    shorten c n (l ++ [c]) = l := by
  induction n generalizing l with
  | zero =>
    obtain rfl : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact Equiv.swap_apply_left _ _
  | succ n ih =>
    cases l with
    | nil => simp [shorten,liftTail]
    | cons d l =>
      have ne : d :: (l ++ [c]) ≠ [c] := by simp
      rw [shorten,List.cons_append,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne ne (by simp)]
      exact congrArg (List.cons d) (ih l (by simpa using h))

def backwards : Addr ≃ Addr :=
  ⟨List.reverse,List.reverse,List.reverse_reverse,List.reverse_reverse⟩

def liftCopy (x : Addr) (c n : ℕ) :=
  stemEquiv x (backwards.trans ((shorten c n).trans backwards))

lemma liftCopy_eq (x : Addr) (c n : ℕ) (l : Addr) (h : l.length ≤ n) :
    liftCopy x c n (l ++ c :: x) = l ++ x := by
  rw [show l ++ c :: x = (l ++ [c]) ++ x by simp]
  unfold liftCopy stemEquiv
  simp only [Equiv.coe_fn_mk,stemMap_append,Equiv.trans_apply,backwards,List.reverse_reverse]
  rw [shorten_apply c n l h]

def bound : PT → ℕ
  | .ax .. => 0
  | .un _ y u => max y.length (bound u)
  | .and y u v => max y.length (max (bound u) (bound v))
  | .mix u v => max (bound u) (bound v)

lemma principal_bound {u : PT} (h : u.Principals z) : z.length ≤ bound u := by
  induction u with
  | ax => cases h
  | un r y u ih =>
    rcases h with rfl|h
    · simp [bound]
    exact le_max_of_le_right (ih h)
  | and y u v i j =>
    rcases h with rfl|h|h
    · simp [bound]
    · exact le_max_of_le_right (le_max_of_le_left (i h))
    exact le_max_of_le_right (le_max_of_le_right (j h))
  | mix u v i j => exact h.elim (fun h => le_max_of_le_left (i h)) (fun h => le_max_of_le_right (j h))

def promote (u : PT) (x : Addr) (c : ℕ) := liftCopy x c (bound u + 1)

lemma promote_main (u : PT) (x : Addr) (c : ℕ) : promote u x c (c::x) = x :=
  liftCopy_eq x c _ [] (by simp)

lemma promote_out (u : PT) (c : ℕ) (n : ¬ x <:+ z) : promote u x c z = z :=
  stemMap_of_not _ n

structure Sole (Γ : ASeq) (x : Addr) (c : ℕ) : Prop where
  main : Γ (c :: x) ≠ none
  only : ∀ z, Γ z ≠ none → x <:+ z → z = c :: x

lemma promote_children {u : PT} {c : ℕ} (h : Good u) (s : Sole u.concl x c)
    (y : Addr) (hy : u.Principals y) (d : ℕ) :
    promote u x c (d :: y) = d :: promote u x c y := by
  obtain ⟨z,hz,zy⟩ := PT.exists_root h.1 (PT.occurs_of_principals hy)
  by_cases n : x <:+ y
  · have eq : z = c :: x := by
      rcases List.suffix_or_suffix_of_suffix n zy with e|e
      · exact s.only _ hz e
      exact h.2 z _ hz s.main (e.trans (List.suffix_cons c x))
    subst z
    obtain ⟨l,rfl⟩ := zy
    have len := principal_bound hy
    simp only [List.length_append,List.length_cons] at len
    unfold promote
    rw [show d :: (l ++ c :: x) = (d :: l) ++ c :: x from rfl,
      liftCopy_eq x c _ (d::l) (by simp; omega), liftCopy_eq x c _ l (by omega)]
    rfl
  have n' : ¬ x <:+ d :: y := by
    intro e
    rcases List.suffix_cons_iff.mp e with rfl|e
    · have eq := h.2 z _ hz s.main (zy.trans ((List.suffix_cons d y).trans (List.suffix_cons c _)))
      subst z
      exact not_cons_suffix_self d y (suffix_of_cons_suffix zy)
    exact n e
  rw [promote_out u c n', promote_out u c n]

lemma direct_readdress (σ : Addr ≃ Addr) (u : PT) (hw : u.WF)
    (hs : ∀ y, u.Principals y → ∀ d, σ (d :: y) = d :: σ y) (j : u.Wire → ι) (z : Addr) :
    Perm.direct (u.readdress σ) (j ∘ PT.readdressWire σ u) z = Perm.direct u j (σ.symm z) := by
  rw [direct_eq_E ((wf_readdress σ u hs).mpr hw),direct_eq_E hw,annotate_readdress σ u hs]
  simp [Perm.E,Function.comp_def]

/-! The labelled output contains only the surviving axioms. -/
inductive Part (ι : Type) where
  | zero
  | tree (u : PT) (j : u.Wire → ι)

namespace Part

variable {a b : Part ι}

def proof : Part ι → Option PT
  | .zero => none
  | .tree u _ => some u

def concl : Part ι → ASeq
  | .zero => fun _ => none
  | .tree u _ => u.concl

def draw : Part ι → Drawing ι
  | .zero => fun _ => none
  | .tree u j => Perm.direct u j

def wires : Part ι → Set ι
  | .zero => ∅
  | .tree _ j => Set.range j

def OK : Part ι → Prop
  | .zero => True
  | .tree u j => u.WF ∧ Function.Injective j

def join : Part ι → Part ι → Part ι
  | .zero, a => a
  | a, .zero => a
  | .tree u j, .tree v l => .tree (.mix u v) (Sum.elim j l)

def pair (x : Addr) : Part ι → Part ι → Part ι
  | .tree u j, .tree v l => .tree (.and x u v) (Sum.elim j l)
  | _, _ => .zero

def unary (r : URule) (x : Addr) : Part ι → Part ι
  | .zero => .zero
  | .tree u j => .tree (.un r x u) j

def rise (x : Addr) (c : ℕ) : Part ι → Part ι
  | .zero => .zero
  | .tree u j => .tree (u.readdress (promote u x c)) (j ∘ PT.readdressWire (promote u x c) u)

lemma rise_spec {c : ℕ} (h : a.OK) (inc : Incomp a.concl) (s : Sole a.concl x c) :
    (a.rise x c).OK ∧ (a.rise x c).wires = a.wires ∧
    (a.rise x c).concl x = a.concl (c::x) ∧ (a.rise x c).draw x = a.draw (c::x) ∧
    ∀ z, z ≠ x → (a.rise x c).concl z = (if z = c::x then none else a.concl z) ∧
      (a.rise x c).draw z = (if z = c::x then none else a.draw z) := by
  cases a with
  | zero => exact (s.main rfl).elim
  | tree u j =>
    let σ := promote u x c
    have hs := promote_children (u:=u) ⟨h.1,inc⟩ s
    have m : σ.symm x = c::x := (σ.symm_apply_eq).mpr (promote_main u x c).symm
    refine ⟨⟨(wf_readdress σ u hs).mpr h.1,h.2.comp (PT.readdressWire σ u).injective⟩,?_,
      (concl_readdress σ u hs x).trans (congrArg u.concl m),
      (direct_readdress σ u h.1 hs j x).trans (congrArg (Perm.direct u j) m),?_⟩
    · change Set.range (j ∘ PT.readdressWire σ u) = Set.range j
      rw [Set.range_comp,Equiv.range_eq_univ,Set.image_univ]
    intro z n
    simp only [rise,concl,draw,concl_readdress _ _ hs,direct_readdress _ _ h.1 hs]
    by_cases l : x <:+ z
    · have d : u.concl (σ.symm z) = none := by
        by_contra e
        have q := s.only _ e (stemEquiv_symm_cone _ l)
        exact n ((σ.symm.injective) (q.trans m.symm))
      have k : Perm.direct u j (σ.symm z) = none := by
        rw [direct_eq_E h.1]
        simp [Perm.E,annotate_eq_none,d]
      by_cases b : z = c::x
      · simp only [ite_eq_left b]; exact ⟨d,k⟩
      have e : u.concl z = none := by by_contra f; exact b (s.only _ f l)
      have w : Perm.direct u j z = none := by
        rw [direct_eq_E h.1]
        simp [Perm.E,annotate_eq_none,e]
      simp only [ite_eq_right b]
      exact ⟨d.trans e.symm,k.trans w.symm⟩
    have b : z ≠ c::x := by rintro rfl; exact l (List.suffix_cons _ _)
    have e : (promote u x c).symm z = z := stemEquiv_symm_of_not _ l
    simp [b,e]

end Part
