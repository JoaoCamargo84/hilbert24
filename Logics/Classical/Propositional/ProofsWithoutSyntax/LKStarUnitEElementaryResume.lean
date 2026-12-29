import ProofsWithoutSyntax.LKStarUnitEElementaryBudget

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Elementary

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val)
open PWS.LKStar.Units.Structural.Compound Cell


/-! # Returning from each kind of suspended link -/

variable {n : ℕ} {x y z u v : Slot} {l m d e p q f k a b c g : Rows}
  {A B : Formula} {s t w : Marks} {i : ℕ} {K : Set ℕ} {r : Bool}
  {L D M E : Seq} {j h : Val ℕ}


lemma no_sockets (h : ctx l = []) : l = [] := by simpa only [ctx,List.map_eq_nil_iff] using h

lemma resume_unary {o : Link} (h : Pins o (ctx l) (ctx d) L D)
    (v : o.valid) : ∃ b, Redex (.one o (.val l d)) b := by
  generalize hl : ctx l = X at h
  generalize hd : ctx d = Y at h
  cases h with
  | swap => exact ⟨_,.swap⟩
  | route =>
    obtain ⟨_,g⟩ := Route.exists v hl
    exact ⟨_,.returnRoute g⟩
  | pad => exact ⟨_,.returnPad⟩
  | par =>
    obtain ⟨_,_,rfl,_,e⟩ := cons_ctx hl
    obtain ⟨_,_,rfl,_⟩ := cons_ctx e
    exact ⟨_,.returnPar⟩
  | sum =>
    obtain ⟨_,_,rfl,hx,e⟩ := cons_ctx hl
    obtain ⟨_,_,rfl,hy,_⟩ := cons_ctx e
    obtain ⟨_,a⟩ := AddCell.exists (hx.trans hy.symm)
    exact ⟨_,.returnAdd a⟩
  | push => exact ⟨_,.push⟩
  | again => exact ⟨_,.again⟩
  | dropL => obtain rfl := no_sockets hd; exact ⟨_,.dropL⟩
  | dropR => obtain rfl := no_sockets hd; exact ⟨_,.dropR⟩
  | weave =>
    obtain ⟨_,_,rfl,_,e⟩ := cons_ctx hl
    obtain rfl := no_sockets e
    obtain ⟨_,_,rfl,a,b⟩ := split_ctx hd
    obtain ⟨_,_,rfl,i,j⟩ := split_ctx a
    obtain ⟨_,_,rfl,p,q⟩ := split_ctx b
    exact ⟨_,.weave i j p q⟩
  | wait =>
    obtain ⟨_,_,rfl,_⟩ := cons_ctx hd
    exact ⟨_,.second⟩
  | «seal» =>
    obtain ⟨_,_,rfl,i,_⟩ := split_ctx hl
    obtain ⟨_,_,rfl,j,_⟩ := split_ctx hd
    obtain ⟨_,_,rfl,k,_⟩ := split_ctx j
    exact ⟨_,.«seal» k i j⟩

lemma resume_binary {o : Branch} (h : Fork o (ctx l) (ctx d) (ctx m) (ctx e) L D) :
    ∃ b, Redex (.two o (.val l d) (.val m e)) b := by
  generalize hl : ctx l = X at h
  generalize hd : ctx d = Y at h
  generalize hm : ctx m = Z at h
  generalize he : ctx e = W at h
  cases h with
  | mix => exact ⟨_,.combine⟩
  | tensor =>
    obtain ⟨_,_,rfl,_⟩ := cons_ctx hl
    obtain ⟨_,_,rfl,_⟩ := cons_ctx hm
    exact ⟨_,.rebuild⟩
  | fire g =>
    obtain ⟨_,_,rfl,_⟩ := cons_ctx hl
    obtain ⟨_,_,rfl,_⟩ := cons_ctx hm
    rw [dual] at g
    obtain ⟨_,_,_,_,rfl⟩ := split_par g
    exact ⟨_,.firstL⟩

lemma resume_cut (h : y.ty = x.ty.dual) (k : rank x.ty ≤ n) :
    ∃ b, Redex (.cut n x l y m) b := by
  cases n with
  | zero => exact False.elim ((Nat.not_lt_of_le k) (rank_pos _))
  | succ n =>
    cases x with
    | gap => exact ⟨_,.eraseL⟩
    | hit x =>
      cases y with
      | gap => exact ⟨_,.eraseR⟩
      | hit y =>
        by_cases g : Positive (hit x).ty
        · exact ⟨_,.left (by simp [Cell.val]) (by simp [Cell.val]) g⟩
        have u : Positive (hit y).ty := by
          rw [h]
          cases a : (hit x).ty <;> simp_all [Positive,dual]
        exact ⟨_,.right (by simp [Cell.val]) (by simp [Cell.val]) u⟩

lemma resume_zip (h : ctx l = ctx m) : ∃ b, Redex (.zip p l m) b := by
  cases l with
  | nil => obtain rfl := no_sockets h.symm; exact ⟨_,.nil⟩
  | cons x l =>
    obtain ⟨_,_,rfl,j,_⟩ := cons_ctx h.symm
    obtain ⟨_,a⟩ := AddCell.exists j.symm
    exact ⟨_,.merge a⟩

lemma resume_joint (x y : Slot) (l m : Rows) : ∃ b, Redex (.joint x l y m) b := by
  cases x with
  | gap => exact ⟨_,.brokenL⟩
  | hit => cases y with
    | gap => exact ⟨_,.brokenR⟩
    | hit => exact ⟨_,.join⟩

lemma resume_loss (x : Slot) (l : Rows) (K : Set ℕ) : ∃ b, Redex (.loss x l K) b := by
  by_cases h : ∃ i, Forced x l K i
  · obtain ⟨_,g⟩ := h
    exact ⟨_,.delete g⟩
  have g := settled (not_exists.mp h)
  obtain ⟨_,q⟩ := slices_exist g.2
  exact ⟨_,.clear g q⟩

end PWS.LKStar.Units.Structural.Elementary
