import ProofsWithoutSyntax.LKStarG13Live
import ProofsWithoutSyntax.LKStarG13TrimFamily
import ProofsWithoutSyntax.LKStarG13TinyFamily

/-! # G13 A2 without units: the least size bound

Weigh a formula by its number of `∨` outside every conjunction. Contraction applies only to
formulas of weight 0. Hence the weight of the conclusion is what the rules `∨` and `W` write, minus
what the conjunctions use (`tot_ands`). If `A∧A` is the only conjunction, one more conjunction on one
side of a scheme has to be paid by at least two rules on the same side.

* With at most two rules on each side the number of conjunctions cannot change (`two`).
* Without Mix one more conjunction also needs one more axiom. With at most four rules on each side,
  the side with more conjunctions consists of `∧`, an axiom and two weakenings. The links of the holes
  can be erased, and then one side has a live link and the other has none (`four`).

Two proofs with one combinatorial proof have different numbers of conjunctions (`pair`). So the least
size bound is 3 with Mix (`linear_size`) and 5 without Mix (`mixless_size`). -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Syn.Size

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Weak (addRoot)
open PWS.LKStar.Weak.Marked hiding Frame
open PWS.LKStar.Syn.Need (In Closed)

variable {t u p q : MPT} {x y z a b : Addr} {A B : Formula} {G : Formula → Prop} {Γ : ASeq}

/-! ## The weight of a formula -/

def dis : Formula → ℕ
  | .disj A B => dis A + dis B + 1
  | _ => 0

lemma dis_contractible (h : contractible A = true) : dis A = 0 := by
  cases A <;> simp_all [contractible,dis]

def wt (o : Option Formula) : ℕ := o.elim 0 dis

/-- One value at `x`. -/
def sg (x : Addr) (n : ℕ) : Addr → ℕ := fun z => if z = x then n else 0

lemma sg_fin (x : Addr) (n : ℕ) : (Function.support (sg x n)).Finite :=
  (Set.finite_singleton x).subset fun z h => by
    by_contra k
    exact h (ite_eq_right (show z ≠ x from k))

lemma sum_sg (x : Addr) (n : ℕ) : ∑ᶠ z, sg x n z = n := by
  rw [finsum_eq_single (sg x n) x (fun z k => by simp [sg,k])]
  simp [sg]

lemma sum_add {f g : Addr → ℕ} (a : (Function.support f).Finite) (b : (Function.support g).Finite) :
    ∑ᶠ z, (f + g) z = ∑ᶠ z, f z + ∑ᶠ z, g z := finsum_add_distrib a b

lemma fin_add {f g : Addr → ℕ} (a : (Function.support f).Finite)
    (b : (Function.support g).Finite) : (Function.support (f + g)).Finite :=
  (a.union b).subset (Function.support_add f g)

/-- The weights of the roots. -/
def tot (Γ : ASeq) : ℕ := ∑ᶠ z, wt (Γ z)

lemma roots_fin : ∀ t : MPT, {z | t.concl z ≠ none}.Finite
  | .star => by simp [MPT.concl]
  | .ax a b _ => ((Set.finite_singleton b).insert a).subset fun z h => by
    by_contra k
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at k
    exact h (by simp [MPT.concl,axOp,k.1,k.2])
  | .wk x _ p => ((roots_fin p).insert x).subset fun z h => by
    by_contra k
    simp only [Set.mem_insert_iff,Set.mem_ofPred_eq,not_or,not_not] at k
    exact h (by simp [MPT.concl,addRoot,k.1,k.2])
  | .mark _ p => roots_fin p
  | .un r x p => ((roots_fin p).insert x).subset fun z h => by
    by_contra k
    simp only [Set.mem_insert_iff,Set.mem_ofPred_eq,not_or,not_not] at k
    refine h ?_
    simp only [MPT.concl,unOp,ite_eq_right k.1,k.2]
    split_ifs <;> rfl
  | .and x p q => (((roots_fin p).union (roots_fin q)).insert x).subset fun z h => by
    by_contra k
    simp only [Set.mem_insert_iff,Set.mem_union,Set.mem_ofPred_eq,not_or,not_not] at k
    refine h ?_
    simp only [MPT.concl,andOp,ite_eq_right k.1,k.2.1,k.2.2]
    split_ifs <;> rfl
  | .mix p q => ((roots_fin p).union (roots_fin q)).subset fun z h => by
    by_contra k
    simp only [Set.mem_union,Set.mem_ofPred_eq,not_or,not_not] at k
    exact h (by simp [MPT.concl,mixOp,k.1,k.2])

lemma wt_fin (t : MPT) : (Function.support fun z => wt (t.concl z)).Finite :=
  (roots_fin t).subset fun z h k => h (by simp [k,wt])

/-! ## What the rules write and use -/

def gain : URule → ℕ
  | .or₀ B => dis B + 1
  | .or₁ A => dis A + 1
  | .or₂ => 1
  | .ctr => 0

/-- The weight written by the rules. -/
def paid : MPT → ℕ
  | .ax .. | .star => 0
  | .wk _ A p => dis A + paid p
  | .mark _ p => paid p
  | .un r _ p => gain r + paid p
  | .and _ p q | .mix p q => paid p + paid q

def ands : MPT → ℕ
  | .ax .. | .star => 0
  | .wk _ _ p | .mark _ p | .un _ _ p => ands p
  | .and _ p q => ands p + ands q + 1
  | .mix p q => ands p + ands q

def axs : MPT → ℕ
  | .ax .. => 1
  | .star => 0
  | .wk _ _ p | .mark _ p | .un _ _ p => axs p
  | .and _ p q | .mix p q => axs p + axs q

lemma in_mixL (k : In G (MPT.mix p q).concl) : In G p.concl := by
  intro z A e
  exact k z A (by simp [MPT.concl,mixOp,e])

lemma in_mixR (h : MGood (.mix p q)) (k : In G (MPT.mix p q).concl) : In G q.concl := by
  intro z A e
  have n := (h.1.2.2 z).resolve_right (by simp [e])
  exact k z A (by simp [MPT.concl,mixOp,e,n])

private lemma merge_sum {f g h k : Addr → ℕ} (a : (Function.support f).Finite)
    (b : (Function.support g).Finite) (c : (Function.support h).Finite)
    (d : (Function.support k).Finite) (e : f + g = h + k) :
    ∑ᶠ z, f z + ∑ᶠ z, g z = ∑ᶠ z, h z + ∑ᶠ z, k z := by
  rw [← sum_add a b,← sum_add c d,e]

/-- **The balance.** If the inputs of every conjunction weigh `n`, then the roots weigh what the
rules write, minus `n` for each conjunction. -/
theorem tot_ands {n : ℕ} (c : Closed G) (w : ∀ {A B}, G (.conj A B) → dis A + dis B = n)
    (h : MGood t) (k : In G t.concl) : tot t.concl + n * ands t = paid t := by
  induction t with
  | star => simp [tot,MPT.concl,wt,ands,paid]
  | ax a b m =>
    have e : (fun z => wt ((MPT.ax a b m).concl z)) = fun _ => 0 := by
      funext z
      simp only [MPT.concl,axOp]
      split_ifs <;> simp [wt,dis]
    simp only [tot,ands,paid,mul_zero,add_zero]
    rw [e]; simp
  | mark x p i => exact i h.mark k
  | wk x A p i =>
    have e : (fun z => wt ((MPT.wk x A p).concl z)) = sg x (dis A) + fun z => wt (p.concl z) := by
      funext z
      by_cases f : z = x
      · subst f; simp [MPT.concl,addRoot,sg,wt,h.1.2]
      · simp [MPT.concl,addRoot,sg,f]
    have j := i h.wk (k.wk h)
    simp only [tot,ands,paid] at j ⊢
    rw [e,sum_add (sg_fin _ _) (wt_fin p),sum_sg]
    omega
  | mix p q i j =>
    have e : (fun z => wt ((MPT.mix p q).concl z)) =
        (fun z => wt (p.concl z)) + fun z => wt (q.concl z) := by
      funext z
      rcases h.1.2.2 z with f | f <;> simp [MPT.concl,mixOp,f,wt]
    have l := i h.mix.1 (in_mixL k)
    have m := j h.mix.2 (in_mixR h k)
    simp only [tot,ands,paid] at l m ⊢
    rw [e,sum_add (wt_fin p) (wt_fin q),Nat.mul_add]
    omega
  | un r x p i =>
    have j := i h.un (k.un c h)
    have hx := h.1.2.2
    have ne (d : ℕ) : d::x ≠ x := cons_ne_self d x
    simp only [tot,ands,paid] at j ⊢
    cases r with
    | or₀ B =>
      obtain ⟨A,f⟩ := Option.ne_none_iff_exists'.mp
        (URule.input_ne_none h.1.2.1 (z := 0::x) (by simp [URule.digits]))
      have e : (fun z => wt ((MPT.un (.or₀ B) x p).concl z)) + sg (0::x) (dis A) =
          (fun z => wt (p.concl z)) + sg x (dis A + dis B + 1) := by
        funext z
        by_cases a : z = x
        · subst a
          simp [MPT.concl,unOp,URule.seq,f,sg,wt,dis,hx,(ne 0).symm]
        by_cases b : z = 0::x
        · subst b
          simp [MPT.concl,unOp,URule.digits,f,sg,wt]
        · simp [MPT.concl,unOp,URule.digits,sg,a,b]
      have s := merge_sum (wt_fin _) (sg_fin _ _) (wt_fin _) (sg_fin _ _) e
      rw [sum_sg,sum_sg] at s
      simp only [gain]; omega
    | or₁ B =>
      obtain ⟨A,f⟩ := Option.ne_none_iff_exists'.mp
        (URule.input_ne_none h.1.2.1 (z := 1::x) (by simp [URule.digits]))
      have e : (fun z => wt ((MPT.un (.or₁ B) x p).concl z)) + sg (1::x) (dis A) =
          (fun z => wt (p.concl z)) + sg x (dis B + dis A + 1) := by
        funext z
        by_cases a : z = x
        · subst a
          simp [MPT.concl,unOp,URule.seq,f,sg,wt,dis,hx,(ne 1).symm]
        by_cases b : z = 1::x
        · subst b
          simp [MPT.concl,unOp,URule.digits,f,sg,wt]
        · simp [MPT.concl,unOp,URule.digits,sg,a,b]
      have s := merge_sum (wt_fin _) (sg_fin _ _) (wt_fin _) (sg_fin _ _) e
      rw [sum_sg,sum_sg] at s
      simp only [gain]; omega
    | or₂ =>
      obtain ⟨A,f⟩ := Option.ne_none_iff_exists'.mp
        (URule.input_ne_none h.1.2.1 (z := 0::x) (by simp [URule.digits]))
      obtain ⟨B,g⟩ := Option.ne_none_iff_exists'.mp
        (URule.input_ne_none h.1.2.1 (z := 1::x) (by simp [URule.digits]))
      have e : (fun z => wt ((MPT.un .or₂ x p).concl z)) + (sg (0::x) (dis A) + sg (1::x) (dis B)) =
          (fun z => wt (p.concl z)) + sg x (dis A + dis B + 1) := by
        funext z
        by_cases a : z = x
        · subst a
          simp [MPT.concl,unOp,URule.seq,f,g,sg,wt,dis,hx,(ne 0).symm,(ne 1).symm]
        by_cases b : z = 0::x
        · subst b
          simp [MPT.concl,unOp,URule.digits,f,sg,wt]
        by_cases b' : z = 1::x
        · subst b'
          simp [MPT.concl,unOp,URule.digits,g,sg,wt]
        · simp [MPT.concl,unOp,URule.digits,sg,a,b,b']
      have s := merge_sum (wt_fin _) (fin_add (sg_fin _ _) (sg_fin _ _)) (wt_fin _) (sg_fin _ _) e
      rw [sum_add (sg_fin _ _) (sg_fin _ _),sum_sg,sum_sg,sum_sg] at s
      simp only [gain]; omega
    | ctr =>
      obtain ⟨A,f,g,l⟩ := ctr_seq_ne_none h.1.2.1
      have e : (fun z => wt ((MPT.un .ctr x p).concl z)) = fun z => wt (p.concl z) := by
        funext z
        by_cases a : z = x
        · subst a
          simp only [MPT.concl,unOp_self,ctr_seq_eq f g l]
          simp [wt,dis_contractible l,hx]
        by_cases b : z = 2::x
        · subst b
          simp [MPT.concl,unOp,URule.digits,f,wt,dis_contractible l]
        by_cases b' : z = 3::x
        · subst b'
          simp [MPT.concl,unOp,URule.digits,g,wt,dis_contractible l]
        · simp [MPT.concl,unOp,URule.digits,a,b,b']
      rw [e]; simp only [gain]; omega
  | and x p q i j =>
    have l := i h.and.1 (k.andL c h)
    have m := j h.and.2 (k.andR c h)
    obtain ⟨A,f⟩ := Option.ne_none_iff_exists'.mp h.1.2.2.1
    obtain ⟨B,g⟩ := Option.ne_none_iff_exists'.mp h.1.2.2.2.1
    have hw : dis A + dis B = n := w (k x _ (by simp [MPT.concl,andSeq,andV,f,g]))
    have d := h.1.2.2.2.2.2.2
    have f' := (d (0::x)).resolve_left (by simp [f])
    have g' := (d (1::x)).resolve_right (by simp [g])
    have e : (fun z => wt ((MPT.and x p q).concl z)) + (sg (0::x) (dis A) + sg (1::x) (dis B)) =
        (fun z => wt (p.concl z)) + fun z => wt (q.concl z) := by
      funext z
      by_cases a : z = x
      · subst a
        have n₀ : z ≠ 0::z := (cons_ne_self 0 z).symm
        have n₁ : z ≠ 1::z := (cons_ne_self 1 z).symm
        simp [MPT.concl,andSeq,andV,f,g,sg,wt,dis,h.1.2.2.2.2.1,h.1.2.2.2.2.2.1,n₀,n₁]
      by_cases b : z = 0::x
      · subst b
        simp [MPT.concl,andOp,f,f',sg,wt]
      by_cases b' : z = 1::x
      · subst b'
        simp [MPT.concl,andOp,g,g',sg,wt]
      · rcases d z with o | o <;> simp [MPT.concl,andOp,sg,a,b,b',o,wt]
    have s := merge_sum (wt_fin _) (fin_add (sg_fin _ _) (sg_fin _ _)) (wt_fin _) (wt_fin _) e
    rw [sum_add (sg_fin _ _) (sg_fin _ _),sum_sg,sum_sg] at s
    simp only [tot,ands,paid] at l m ⊢
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_one]
    omega

end PWS.LKStar.Syn.Size
