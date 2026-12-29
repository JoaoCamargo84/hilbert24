import ProofsWithoutSyntax.LKStarFRotate

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Full

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm

variable {ι κ : Type}

open PWS.LKStar.Graph

variable {Γ Δ : ASeq} {N M : Drawing ι} {S : Set Addr} {K J : Set ι}
  {t p q : FPT} {x y z : Addr} {A B : Formula} {r : URule} {f : t.Wire → ι}
  {g k : Graph ι} {name : ι → ℕ}

def bound : FPT → ℕ
  | .star => 0
  | .wk _ _ t | .mark _ t => bound t
  | .ax .. | .ident .. => 0
  | .un _ y u => max y.length (bound u)
  | .and y u v => max y.length (max (bound u) (bound v))
  | .mix u v => max (bound u) (bound v)

lemma principal_bound {u : FPT} (h : u.Principals z) : z.length ≤ bound u := by
  induction u with
  | ax | ident | star => cases h
  | wk _ _ _ ih | mark _ _ ih => exact ih h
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

def promote (u : FPT) (x : Addr) (c : ℕ) := liftCopy x c (bound u + 1)

lemma promote_main (u : FPT) (x : Addr) (c : ℕ) : promote u x c (c::x) = x :=
  liftCopy_eq x c _ [] (by simp)

lemma promote_out (u : FPT) (c : ℕ) (n : ¬ x <:+ z) : promote u x c z = z :=
  stemMap_of_not _ n

lemma promote_children {u : FPT} {c : ℕ} (h : FGood u) (s : Sole u.concl x c)
    (y : Addr) (hy : u.Principals y) (d : ℕ) :
    promote u x c (d :: y) = d :: promote u x c y := by
  obtain ⟨z,hz,zy⟩ := FPT.exists_root h.1 (FPT.occurs_of_principals hy)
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
/-- The fixed substitution removing one copy digit. -/
def dropCopy (x : Addr) (c : ℕ) (z : Addr) : Addr :=
  if c :: x <:+ z then z.take (z.length - (c :: x).length) ++ x else z

lemma drop_append (x : Addr) (c : ℕ) (l : Addr) :
    dropCopy x c (l ++ c::x) = l ++ x := by
  simp [dropCopy, List.suffix_append]

lemma drop_out {c : ℕ} (n : ¬ x <:+ z) : dropCopy x c z = z := by
  simp [dropCopy,show ¬c :: x <:+ z from fun e => n (suffix_of_cons_suffix e)]

lemma drop_children {c : ℕ} (h : FGood t) (s : Sole t.concl x c)
    (y : Addr) (hy : t.Principals y) (d : ℕ) :
    dropCopy x c (d :: y) = d :: dropCopy x c y := by
  obtain ⟨z,hz,zy⟩ := FPT.exists_root h.1 (FPT.occurs_of_principals hy)
  by_cases n : x <:+ y
  · have eq : z = c :: x := by
      rcases List.suffix_or_suffix_of_suffix n zy with e|e
      · exact s.only _ hz e
      exact h.2 z _ hz s.main (e.trans (List.suffix_cons c x))
    subst z
    obtain ⟨l,rfl⟩ := zy
    rw [show d :: (l ++ c :: x) = (d :: l) ++ c :: x from rfl,
      drop_append,drop_append]
    rfl
  have n' : ¬ x <:+ d :: y := by
    intro e
    rcases List.suffix_cons_iff.mp e with rfl|e
    · have eq := h.2 z _ hz s.main (zy.trans ((List.suffix_cons d y).trans (List.suffix_cons c _)))
      subst z
      exact not_cons_suffix_self d y (suffix_of_cons_suffix zy)
    exact n e
  rw [drop_out n',drop_out n]

lemma readdress_congr {σ τ : Addr → Addr} (h : t.WF)
    (s : ∀ y, t.Principals y → ∀ d, σ (d::y) = d :: σ y)
    (r : ∀ y, t.Principals y → ∀ d, τ (d::y) = d :: τ y)
    (e : ∀ z, t.concl z ≠ none → σ z = τ z) : t.readdress σ = t.readdress τ := by
  induction t with
  | star => rfl
  | ax x y n =>
    have l := e x (by simp [FPT.concl,axOp])
    have b := e y (by simp [FPT.concl,axOp, show y ≠ x from Ne.symm h])
    simp [FPT.readdress,l,b]
  | ident x y A =>
    have l := e x (by simp [FPT.concl,axOp])
    have b := e y (by simp [FPT.concl,axOp, show y ≠ x from Ne.symm h.2])
    simp [FPT.readdress,l,b]
  | mark x p ih =>
    simp only [FPT.readdress,e x h.2,ih h.1 s r e]
  | wk x A p ih =>
    have m := e x (by simp [FPT.concl,addRoot])
    refine congrArg₂ (fun y u => FPT.wk y A u) m (ih h.1 s r ?_)
    intro z a
    apply e
    by_cases k : z = x <;> simp [FPT.concl,addRoot,k,a]
  | mix p q l b =>
    exact congrArg₂ FPT.mix (l h.1 (fun y m => s y (.inl m)) (fun y m => r y (.inl m))
      (fun z a => e z (mix_ne_none_left a)))
      (b h.2.1 (fun y m => s y (.inr m)) (fun y m => r y (.inr m))
      (fun z a => e z (mix_ne_none_right a)))
  | un u x p ih =>
    have m := e x (by simpa [FPT.concl] using h.2.1)
    refine congrArg₂ (FPT.un u) m (ih h.1 (fun y a => s y (.inr a)) (fun y a => r y (.inr a)) ?_)
    intro z a
    by_cases n : z ∈ Inputs u x
    · obtain ⟨d,_,rfl⟩ := mem_inputs.mp n
      rw [s x (.inl rfl),r x (.inl rfl),m]
    exact e z (wconcl_un_ne_none_of a n h.2.2)
  | and x p q l b =>
    have m := e x (by simpa [FPT.concl] using andSeq_live h.2.2.1 h.2.2.2.1)
    have v (z : Addr) (a : p.concl z ≠ none ∨ q.concl z ≠ none) : σ z = τ z := by
      by_cases k : z = x
      · exact k.symm ▸ m
      by_cases k0 : z = 0::x
      · rw [k0,s x (.inl rfl),r x (.inl rfl),m]
      by_cases k1 : z = 1::x
      · rw [k1,s x (.inl rfl),r x (.inl rfl),m]
      apply e
      simp only [FPT.concl,andOp_of_ne _ _ _ k k0 k1,ne_eq,Option.or_eq_none_iff]
      tauto
    exact congrArg₂ (fun y u => FPT.and y u (q.readdress σ)) m
      (l h.1 (fun y a => s y (.inr (.inl a))) (fun y a => r y (.inr (.inl a)))
        (fun z a => v z (.inl a))) |>.trans
      (congrArg (FPT.and (τ x) (p.readdress τ))
        (b h.2.1 (fun y a => s y (.inr (.inr a))) (fun y a => r y (.inr (.inr a)))
        (fun z a => v z (.inr a))))

lemma readdress_drop {c : ℕ} (h : FGood t) (s : Sole t.concl x c) :
    t.readdress (dropCopy x c) = t.readdress (promote t x c) := by
  apply readdress_congr h.1 (drop_children h s) (promote_children h s)
  intro z a
  by_cases n : x <:+ z
  · rw [s.only z a n,promote_main]
    exact drop_append x c []
  rw [drop_out n,promote_out _ _ n]
