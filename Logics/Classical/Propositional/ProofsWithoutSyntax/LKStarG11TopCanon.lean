import ProofsWithoutSyntax.LKStarG11TopDead
import ProofsWithoutSyntax.LKStarUnitMFCanon

/-! # Local canonicity without the empty proof when ⊤ can be contracted

The port of `LKStarG9LinearCanon`. If the policy contracts ⊤, two ordinary LK*W proofs with units
have isomorphic combinatorial proofs exactly when a path of linear rules and rotations joins them
through marked proofs without `∗` (`star_free_complete`). -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Weak.Marked.Free

-- Contraction of constants is a local choice of calculus.
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [pol : Policy]

open PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm
open PWS.LKStar.MixFree (PathIn)
open PWS.LKStar.Units.Structural.Syn (starFree_readdress)

variable {ι κ : Type} {t p q u v w : MPT} {x y z : Addr} {A B : Formula} {r : URule}
  {a b : Part ι} {S : Set Addr} {l : List Addr} {n : ℕ}

lemma push_wk (l : List Addr) (h : MGood (marks l (.wk x A p))) :
    ∃ k, FEq (marks l (.wk x A p)) (.wk x A (marks k p)) ∧
      ∀ z, z ≠ x → (z ∈ k ↔ z ∈ l) := by
  induction l with
  | nil => exact ⟨[],FEq.refl _,by simp⟩
  | cons y l ih =>
    obtain ⟨k,e,m⟩ := ih h.mark
    have c := e.mark (x:=y)
    by_cases n : y = x
    · subst y
      exact ⟨k,c.trans (FEq.single .m3 (c.good h)),fun z v => by simp [v,m z v]⟩
    exact ⟨y::k,c.trans (FEq.single (.m2wk n) (c.good h)),fun z v => by simp [m z v]⟩

lemma push_un (l : List Addr) (h : MGood (marks l (.un r x p))) :
    ∃ k, FEq (marks l (.un r x p)) (.un r x (marks k p)) ∧
      ∀ z, z ≠ x → (z ∈ k ↔ if z ∈ Inputs r x then x ∈ l else z ∈ l) := by
  induction l with
  | nil => exact ⟨[],FEq.refl _,by simp⟩
  | cons y l ih =>
    obtain ⟨k,e,m⟩ := ih h.mark
    have c := e.mark (x:=y)
    by_cases n : y = x
    · subst y
      refine ⟨Inputs r x ++ k,by rw [marks_append]; exact c.trans (FEq.single .m2un (c.good h)),?_⟩
      intro z nx
      -- At the principal address there is no root in the premise.
      by_cases u : z ∈ Inputs r x
      · simp [u]
      simp [nx,u,m z nx]
    have w : y ∉ Inputs r x := by
      intro a
      have v := h.1.2
      rw [marks_concl] at v
      exact v (unOp_input _ _ a)
    refine ⟨y::k,c.trans (FEq.single (.m2side n) (c.good h)),?_⟩
    intro z nx; simp only [List.mem_cons,m z nx]; split <;> grind

lemma push_mix (l : List Addr) (h : MGood (marks l (.mix p q))) :
    ∃ j k, FEq (marks l (.mix p q)) (.mix (marks j p) (marks k q)) ∧
      (∀ z, p.concl z ≠ none → (z ∈ j ↔ z ∈ l)) ∧
      (∀ z, q.concl z ≠ none → (z ∈ k ↔ z ∈ l)) := by
  induction l with
  | nil => exact ⟨[],[],FEq.refl _,by simp⟩
  | cons y l ih =>
    obtain ⟨j,k,e,a,b⟩ := ih h.mark
    have c := e.mark (x:=y)
    have v := h.1.2
    rw [marks_concl] at v
    by_cases n : p.concl y ≠ none
    · have w := ((unmarked_good h.mark).1.2.2 y).resolve_left n
      refine ⟨y::j,k,c.trans (FEq.single (.m2mixL (by simpa using n)) (c.good h)),?_,?_⟩
      · intro z u; simp [a z u]
      intro z u; simp [b z u,show z ≠ y by rintro rfl; exact u w]
    have m : q.concl y ≠ none := by simpa [MPT.concl,mixOp,not_not.mp n] using v
    refine ⟨j,y::k,c.trans (FEq.single (.m2mixR (by simpa using m)) (c.good h)),?_,?_⟩
    · intro z u; simp [a z u,show z ≠ y by rintro rfl; exact n u]
    intro z u; simp [b z u]

lemma push_and (l : List Addr) (h : MGood (marks l (.and x p q))) :
    ∃ j k, FEq (marks l (.and x p q)) (.and x (marks j p) (marks k q)) ∧
      (∀ z, p.concl z ≠ none → (z ∈ j ↔ if z = 0::x then x ∈ l else z ∈ l)) ∧
      (∀ z, q.concl z ≠ none → (z ∈ k ↔ if z = 1::x then x ∈ l else z ∈ l)) := by
  induction l with
  | nil => exact ⟨[],[],FEq.refl _,by simp⟩
  | cons y l ih =>
    obtain ⟨j,k,e,a,b⟩ := ih h.mark
    have c := e.mark (x:=y)
    obtain ⟨_,_,px,qx,d,_,_⟩ := (unmarked_good h.mark).and_facts
    have v := h.1.2
    rw [marks_concl] at v
    by_cases n : y = x
    · subst y
      refine ⟨(0::x)::j,(1::x)::k,c.trans (FEq.single .m2and (c.good h)),?_,?_⟩
      · intro z u; simp only [List.mem_cons,a z u]; split <;> grind
      intro z u; simp only [List.mem_cons,b z u]; split <;> grind
    have n0 : y ≠ 0::x := by rintro rfl; exact v (andOp_zero _ _ _)
    have n1 : y ≠ 1::x := by rintro rfl; exact v (andOp_one _ _ _)
    by_cases m : p.concl y ≠ none
    · have w := (d y).resolve_left m
      refine ⟨y::j,k,c.trans (FEq.single (.m2andL (by simpa using m) n0) (c.good h)),?_,?_⟩
      · intro z u; simp only [List.mem_cons,a z u]; split <;> grind
      intro z u; simp only [List.mem_cons,b z u]; split <;> grind
    have r : q.concl y ≠ none := by
      simpa [MPT.concl,andOp,n,n0,n1,not_not.mp m] using v
    refine ⟨j,y::k,c.trans (FEq.single (.m2andR (by simpa using r) n1) (c.good h)),?_,?_⟩
    · intro z u; simp only [List.mem_cons,a z u]; split <;> grind
    intro z u; simp only [List.mem_cons,b z u]; split <;> grind


lemma normal_un (h : MGood (.un r x p)) (s : Normal p (node a))
    (ha : ∀ z ∈ Inputs r x, a.concl z ≠ none) :
    Normal (.un r x p) (node (a.unary r x)) := by
  obtain ⟨v,e,l⟩ := s
  have c := e.un (r:=r) (x:=x)
  apply Normal.pre c
  apply l.through (.un r x .hole) (c.good h)
    (fun u y B k w => .wun (fun b => k.no_wk w.un (by simpa using ha y b) rfl))
  intro w
  cases a with
  | zero =>
    have d := w.1.2.1
    cases r <;> exact (d rfl).elim
  | tree => exact Normal.refl _

lemma normal_or0 (h : MGood (.un (.or₀ B) x p)) (s : Normal p (node a)) :
    Normal (.un (.or₀ B) x p) (node (a.rebuild (.or₀ B) x p.concl)) := by
  simp only [Part.rebuild]
  split
  next n =>
    obtain ⟨A,v,e,l⟩ := s.dead h.un (by simpa using n)
      (URule.input_ne_none h.1.2.1 (by simp [URule.digits]))
    have c := e.un (r:=.or₀ B) (x:=x)
    exact .pre (c.trans (FEq.single .o3c (c.good h))) (Normal.wk ⟨_,FEq.refl _,l⟩)
  next n => exact normal_un h s (by simpa [Inputs,URule.digits])

lemma normal_or1 (h : MGood (.un (.or₁ A) x p)) (s : Normal p (node a)) :
    Normal (.un (.or₁ A) x p) (node (a.rebuild (.or₁ A) x p.concl)) := by
  simp only [Part.rebuild]
  split
  next n =>
    obtain ⟨B,v,e,l⟩ := s.dead h.un (by simpa using n)
      (URule.input_ne_none h.1.2.1 (by simp [URule.digits]))
    have c := e.un (r:=.or₁ A) (x:=x)
    exact .pre (c.trans (FEq.single .o3d (c.good h))) (Normal.wk ⟨_,FEq.refl _,l⟩)
  next n => exact normal_un h s (by simpa [Inputs,URule.digits])

lemma normal_or2 (h : MGood (.un .or₂ x p)) (s : Normal p (node a)) :
    Normal (.un .or₂ x p) (node (a.rebuild .or₂ x p.concl)) := by
  by_cases n : a.concl (0::x) = none
  · obtain ⟨A,v,e,l⟩ := s.dead h.un (by simpa using n)
      (URule.input_ne_none h.1.2.1 (by simp [URule.digits]))
    have c := e.un (r:=.or₂) (x:=x)
    have m := c.trans (FEq.single .o3a (c.good h))
    apply Normal.pre m
    have u := normal_or1 (m.good h) (a:=a) ⟨_,FEq.refl _,l⟩
    simpa [Part.rebuild,n,e.structural.2,MPT.concl,addRoot] using u
  by_cases k : a.concl (1::x) = none
  · obtain ⟨B,v,e,l⟩ := s.dead h.un (by simpa using k)
      (URule.input_ne_none h.1.2.1 (by simp [URule.digits]))
    have c := e.un (r:=.or₂) (x:=x)
    have m := c.trans (FEq.single .o3b (c.good h))
    apply Normal.pre m
    have u := normal_or0 (m.good h) (a:=a) ⟨_,FEq.refl _,l⟩
    simpa [Part.rebuild,n,k,e.structural.2,MPT.concl,addRoot] using u
  simpa [Part.rebuild,n,k] using normal_un h s (by simp [Inputs,URule.digits,n,k])

lemma pads_drop {c : ℕ} (h : MGood v) (s : Sole v.concl x c) (d : Pads (node a) v) :
    Pads (node (if a.concl (c::x) = none then a else a.rise x c)) (v.readdress (dropCopy x c)) := by
  have ha := d.good h
  have root (z) (m : (node a).concl z ≠ none) : v.concl z ≠ none := (d.sub h m).symm ▸ m
  split
  next e =>
    have n : ∀ z, (node a).concl z ≠ none → ¬x <:+ z := by
      intro z m u
      rw [s.only z (root z m) u,node_concl,e] at m
      contradiction
    have e : (node a).readdress (dropCopy x c) = node a := by
      have k : ∀ y, (node a).Principals y → ∀ d, dropCopy x c (d::y) = d :: dropCopy x c y := by
        intro y u
        exact drop_children h s y (by
          have sub {p t : MPT} (d : Pads p t) (g : p.Principals y) : t.Principals y := by
            induction d with
            | base => exact g
            | wk _ ih => exact ih
          exact sub d u)
      have r := readdress_congr (τ:=id) ha.1 k (by intros; rfl) (fun z m => drop_out (n z m))
      have i (t : MPT) : t.readdress id = t := by
        induction t <;> simp [MPT.readdress, *]
      exact r.trans (i _)
    exact e ▸ d.rename (dropCopy x c)
  next e =>
    rw [node_rise ha ⟨by simpa using e,fun z m => s.only z (root z m)⟩]
    exact d.rename _

lemma normal_copy {c d : ℕ} (b : Copies d c) (h : MGood (.un .ctr x p))
    (s : Normal p (node a)) (e : a.concl (d::x) = none) :
    Normal (.un .ctr x p) (node (if a.concl (c::x) = none then a else a.rise x c)) := by
  obtain ⟨A,v,f,l⟩ := s.dead h.un (by simpa using e)
    (URule.input_ne_none h.1.2.1 (by rcases b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [URule.digits]))
  have m := f.un (r:=.ctr) (x:=x)
  have w := m.good h
  exact ⟨_,m.trans (FEq.single (.o2 b) w),pads_drop w.un.wk (only_copy b w).1 l⟩

lemma normal_ctr (h : MGood (.un .ctr x p)) (s : Normal p (node a)) :
    Normal (.un .ctr x p) (node (a.rebuild .ctr x p.concl)) := by
  by_cases n : a.concl (2::x) = none
  · simpa only [Part.rebuild,ite_eq_left n] using normal_copy (.inl ⟨rfl,rfl⟩) h s n
  by_cases k : a.concl (3::x) = none
  · simpa [Part.rebuild,n,k] using normal_copy (.inr ⟨rfl,rfl⟩) h s k
  simpa [Part.rebuild,n,k] using normal_un h s (by simp [Inputs,URule.digits,n,k])

lemma normal_rebuild (h : MGood (.un r x p)) (s : Normal p (node a)) :
    Normal (.un r x p) (node (a.rebuild r x p.concl)) := by
  cases r with
  | or₀ => exact normal_or0 h s
  | or₁ => exact normal_or1 h s
  | or₂ => exact normal_or2 h s
  | ctr => exact normal_ctr h s


/-- The result of collection. A dead result has the substitute `Zero`. -/
def Norm (t : MPT) (a : Part ι) : Prop :=
  match a with
  | .zero => Zero t
  | .tree u j => Normal t (node (.tree u j))

lemma Norm.pre (e : FEq t p) (h : MGood t) (n : Norm p a) : Norm t a := by
  cases a with
  | zero => exact Zero.pre e h n
  | tree => exact Normal.pre e n

lemma Norm.wk (h : MGood (.wk x A t)) (n : Norm t a) : Norm (.wk x A t) a := by
  cases a with
  | zero => exact zero_wk h n
  | tree => exact Normal.wk n

lemma norm_un (h : MGood (.un r x p)) (n : Norm p a) :
    Norm (.un r x p) (a.rebuild r x p.concl) := by
  cases a with
  | zero =>
    have : (Part.zero : Part ι).rebuild r x p.concl = .zero := by
      cases r <;> simp [Part.rebuild, Part.concl]
    rw [this]; exact zero_un h n
  | tree u j =>
    have k := normal_rebuild h n
    cases e : (Part.tree u j).rebuild r x p.concl with
    | tree => rw [e] at k; exact k
    | zero =>
      exfalso
      revert e
      cases r <;> simp only [Part.rebuild] <;> split_ifs <;>
        simp [Part.unary, Part.rise]

lemma norm_mix (wid : pol.wide = true) (op : p.StarFree) (oq : q.StarFree) (h : MGood (.mix p q)) (s : Norm p a)
    (d : Norm q b) : Norm (.mix p q) (a.join b) := by
  cases a with
  | zero =>
    cases b with
    | zero => exact zero_mix h s d
    | tree =>
      obtain ⟨v, e, k⟩ := d
      obtain ⟨w, f, k'⟩ := mixL_dead wid oq h s
      have g := (f.good h)
      -- reduce the surviving premise before removing the dead one
      have c := e.mixR (t := p)
      obtain ⟨w, f, k'⟩ := mixL_dead wid (e.starFree.mp oq) (c.good h) s
      exact ⟨w, c.trans f, k.append k'⟩
  | tree =>
    cases b with
    | zero =>
      obtain ⟨v, e, k⟩ := s
      have c := e.mixL (t := q)
      obtain ⟨w, f, k'⟩ := mixR_dead wid (e.starFree.mp op) (c.good h) d
      exact ⟨w, c.trans f, k.append k'⟩
    | tree =>
      obtain ⟨v, e, l⟩ := s
      obtain ⟨w, f, r⟩ := d
      have c := (e.mixL (t := q)).trans (f.mixR (t := v))
      apply Normal.pre c
      apply l.through (.mixL .hole w) (c.good h) (fun _ _ _ _ _ => .wmixL)
      intro k
      exact r.through (.mixR _ .hole) k (fun _ _ _ _ _ => .wmixR) (fun _ => Normal.refl _)

lemma norm_pair (h : MGood (.and x p q)) (s : Norm p a) (d : Norm q b)
    (ha : a.concl (0::x) ≠ none) (hb : b.concl (1::x) ≠ none) :
    Norm (.and x p q) (a.pair x b) := by
  cases a with
  | zero => exact (ha rfl).elim
  | tree =>
    cases b with
    | zero => exact (hb rfl).elim
    | tree =>
      obtain ⟨v, e, l⟩ := s
      obtain ⟨w, f, r⟩ := d
      have c := (e.andL (t := q) (x := x)).trans (f.andR (t := v))
      apply Normal.pre c
      apply l.through (.andL x .hole w) (c.good h)
        (fun _ _ _ k u => .wandL (k.no_wk u.and.1 (by simpa using ha)))
      intro k
      exact r.through (.andR x _ .hole) k
        (fun _ _ _ k u => .wandR (k.no_wk u.and.2 (by simpa using hb))) (fun _ => Normal.refl _)

/-- Both conjuncts are dead. -/
lemma norm_both (wid : pol.wide = true) (op : p.StarFree) (oq : q.StarFree) (h : MGood (.and x p q)) (s : Norm p a)
    (d : Norm q b) (ha : a.concl (0::x) = none) (hb : b.concl (1::x) = none) :
    Norm (.and x p q) (a.join b) := by
  cases a with
  | zero =>
    cases b with
    | zero => exact zero_and wid h s d
    | tree =>
      obtain ⟨B, v, e, k⟩ := Normal.dead d h.and.2 (by simpa using hb) h.and_facts.2.1
      have c := e.andR (x := x) (t := p)
      obtain ⟨w, f, k'⟩ := andL_dead wid (show v.StarFree from e.starFree.mp oq) (c.good h) s
      exact ⟨w, c.trans f, k.append k'⟩
  | tree =>
    obtain ⟨A, v, e, k⟩ := Normal.dead s h.and.1 (by simpa using ha) h.and_facts.1
    have c := e.andL (x := x) (t := q)
    cases b with
    | zero =>
      obtain ⟨w, f, k'⟩ := andR_dead wid (show v.StarFree from e.starFree.mp op) (c.good h) d
      exact ⟨w, c.trans f, k.append k'⟩
    | tree =>
      obtain ⟨B, w, f, k'⟩ := Normal.dead d h.and.2 (by simpa using hb) h.and_facts.2.1
      have c' := c.trans (f.andR (t := .wk _ _ v))
      have m := c'.trans (FEq.single .o4 (c'.good h))
      have n := norm_mix wid (a := .tree _ _) (b := .tree _ _) (show v.StarFree from e.starFree.mp op)
        (show w.StarFree from f.starFree.mp oq)
        (m.good h).wk ⟨_, FEq.refl _, k⟩ ⟨_, FEq.refl _, k'⟩
      exact Norm.pre m h (Norm.wk (m.good h) n)

lemma norm_left (wid : pol.wide = true) (op : p.StarFree) (oq : q.StarFree) (h : MGood (.and x p q)) (s : Norm p a)
    (z : a.concl (0::x) = none) (r : MGood (.mark (1::x) q) → Norm (.mark (1::x) q) b)
    (w : b.concl (1::x) = none) : Norm (.and x p q) (a.join b) := by
  have key : FEq (.and x p q) (.and x p (.mark (1::x) q)) := by
    cases a with
    | zero =>
      have e := (s.1 _ h.and_facts.1).andL (x := x) (t := q)
      exact (e.trans (FEq.single .m6R (e.good h))).trans
        ((s.1 _ h.and_facts.1).andL (x := x) (t := .mark (1::x) q)).symm
    | tree =>
      obtain ⟨A, v, e, k⟩ := Normal.dead s h.and.1 (by simpa using z) h.and_facts.1
      have c := e.andL (x := x) (t := q)
      exact (c.trans (FEq.single .m1R (c.good h))).trans (e.andL).symm
  have g := key.good h
  exact .pre key h (norm_both wid op oq g s (r g.and.2) z w)

lemma norm_right (wid : pol.wide = true) (op : p.StarFree) (oq : q.StarFree) (h : MGood (.and x p q)) (s : Norm q b)
    (w : b.concl (1::x) = none) (r : MGood (.mark (0::x) p) → Norm (.mark (0::x) p) a)
    (z : a.concl (0::x) = none) : Norm (.and x p q) (a.join b) := by
  have key : FEq (.and x p q) (.and x (.mark (0::x) p) q) := by
    cases b with
    | zero =>
      have e := (s.1 _ h.and_facts.2.1).andR (x := x) (t := p)
      exact (e.trans (FEq.single .m6L (e.good h))).trans
        ((s.1 _ h.and_facts.2.1).andR (x := x) (t := .mark (0::x) p)).symm
    | tree =>
      obtain ⟨A, v, e, k⟩ := Normal.dead s h.and.2 (by simpa using w) h.and_facts.2.1
      have c := e.andR (x := x) (t := p)
      exact (c.trans (FEq.single .m1L (c.good h))).trans (e.andR).symm
  have g := key.good h
  exact .pre key h (norm_both wid op oq g (r g.and.1) s z w)

/-- Marks that meet an axiom make it dead. -/
lemma zero_ax (h : MGood (marks l (.ax x y n))) (m : l ≠ []) : Zero (marks l (.ax x y n)) := by
  induction l with
  | nil => contradiction
  | cons z l ih =>
    by_cases d : l = []
    · subst l
      have w : z = x ∨ z = y := by
        have v := h.1.2
        simp only [marks, MPT.concl, axOp] at v
        split_ifs at v <;> grind
      rcases w with rfl | rfl
      · exact zero_dax h
      · have e := FEq.single .flip h
        exact Zero.pre e h (zero_dax (e.good h))
    · have k := ih h.mark d
      have e := (k.1 z h.1.2).symm
      exact Zero.pre e h k

/-- Marks that meet a truth axiom make it dead. -/
lemma zero_one (h : MGood (marks l (.one x))) (m : l ≠ []) : Zero (marks l (.one x)) := by
  induction l with
  | nil => contradiction
  | cons z l ih =>
    by_cases d : l = []
    · subst l
      have w : z = x := by
        have v := h.1.2
        simp only [marks, MPT.concl, oneOp] at v
        split_ifs at v <;> grind
      subst w
      exact zero_dt h
    · have k := ih h.mark d
      have e := (k.1 z h.1.2).symm
      exact Zero.pre e h k

/-- Lemma R without the empty proof. -/
theorem local_prune (wid : pol.wide = true) (u : WPT) (h : WGood u) (f : u.Wire → ι) (hf : Function.Injective f)
    (S : Set Addr) (l : List Addr) (w : MGood (marks l (embed u))) (c : Covers (embed u) l S) :
    Norm (marks l (embed u)) (prune u f S) := by
  induction u generalizing S l with
  | one x =>
    simp only [prune]
    split
    next a =>
      apply zero_one w
      rintro rfl
      exact List.not_mem_nil ((c x (by simp [embed,MPT.concl,oneOp])).mpr a)
    next a =>
      cases l with
      | nil => exact Normal.refl _
      | cons z l =>
        have m : (embed (.one x)).concl z ≠ none := by simpa using w.1.2
        have v := (c z m).mp (by simp)
        simp only [embed,MPT.concl,oneOp] at m
        split_ifs at m <;> grind
  | ax x y n =>
    simp only [prune]
    split
    next a =>
      apply zero_ax w
      rintro rfl
      rcases a with a|a
      · exact List.not_mem_nil ((c x (by simp [embed,MPT.concl,axOp])).mpr a)
      exact List.not_mem_nil ((c y (by simp [embed,MPT.concl,axOp,show y ≠ x from Ne.symm h.1])).mpr a)
    next a =>
      cases l with
      | nil => exact Normal.refl _
      | cons z l =>
        have m : (embed (.ax x y n)).concl z ≠ none := by simpa using w.1.2
        have v := (c z m).mp (by simp)
        simp only [embed,MPT.concl,axOp] at m
        split_ifs at m <;> grind
  | wk x A p ih =>
    obtain ⟨k,e,d⟩ := push_wk (p:=embed p) (x:=x) (A:=A) l w
    apply Norm.pre e w
    apply Norm.wk (e.good w)
    refine ih h.wk f hf S k (e.good w).wk ?_
    intro z m
    have n : z ≠ x := by rintro rfl; exact m (by simpa using h.1.2)
    exact (d z n).trans (c z (by simp only [embed,MPT.concl,addRoot,ite_eq_right n]; exact m))
  | un r x p ih =>
    obtain ⟨k,e,d⟩ := push_un (p:=embed p) (x:=x) (r:=r) l w
    have a := covers_un (p:=embed p) (r:=r) (x:=x) (unmarked_good w) c d
    have m := ih h.un f hf (pull S r x) k (e.good w).un a
    apply Norm.pre e w
    simpa only [prune,marks_concl,embed_concl] using norm_un (e.good w) m
  | mix p q ip iq =>
    change p.Wire ⊕ q.Wire → ι at f
    obtain ⟨j,k,e,a,b⟩ := push_mix (p:=embed p) (q:=embed q) l w
    apply Norm.pre e w
    have v := e.good w
    exact norm_mix wid (by simp [embed_starFree]) (by simp [embed_starFree]) v
      (ip h.mix.1 (f ∘ Sum.inl) (hf.comp Sum.inl_injective) S j v.mix.1
        (fun z m => (a z m).trans (c z (mix_ne_none_left m))))
      (iq h.mix.2 (f ∘ Sum.inr) (hf.comp Sum.inr_injective) S k v.mix.2
        (fun z m => (b z m).trans (c z (mix_ne_none_right m))))
  | and x p q ip iq =>
    change p.Wire ⊕ q.Wire → ι at f
    obtain ⟨j,k,e,a,b⟩ := push_and (p:=embed p) (q:=embed q) (x:=x) l w
    obtain ⟨d,g⟩ := covers_and (p:=embed p) (q:=embed q) (x:=x) (unmarked_good w) c a b
    have v := e.good w
    have lp := ip h.and.1 (f ∘ Sum.inl) (hf.comp Sum.inl_injective)
    have rq := iq h.and.2 (f ∘ Sum.inr) (hf.comp Sum.inr_injective)
    apply Norm.pre e w
    simp only [prune]
    split
    next m =>
      exact norm_left wid (by simp [embed_starFree]) (by simp [embed_starFree]) v (lp _ j v.and.1 d) m
        (fun t => rq _ ((1::x)::k) t (add_force g))
        (absent_forced h.and.2 (hf.comp Sum.inr_injective) S _)
    next m =>
      split
      next n =>
        exact norm_right wid (by simp [embed_starFree]) (by simp [embed_starFree]) v (rq _ k v.and.2 g) n
          (fun t => lp _ ((0::x)::j) t (add_force d))
          (absent_forced h.and.1 (hf.comp Sum.inl_injective) S _)
      next n => exact norm_pair v (lp _ j v.and.1 d) (rq _ k v.and.2 g) m n


lemma pads_stack (Γ : ASeq) (l : List Addr) (d : Pads p t) : Pads p (stack Γ l t) := by
  induction l generalizing t with
  | nil => exact d
  | cons x l ih => exact ih (.wk d)

/-- Theorem L without the empty proof. -/
theorem collect (wid : pol.wide = true) {u : WPT} (h : WGood u) : FEq (embed u) (embed (gc u)) := by
  have g := (embed_good u).mpr h
  have r := local_prune wid u h id Function.injective_id ∅ [] g (by intro z _; simp)
  have e : excise u ∅ = some (core u) := ε_core u
  have b : node (prune u id ∅) = embed (strong (core u)) := by
    rw [node_eq]
    exact (congrArg baseOf e).trans rfl
  have N : Normal (embed u) (embed (strong (core u))) := by
    rw [← b]
    cases k : prune u id ∅ with
    | zero => rw [excise, k] at e; simp [Part.proof] at e
    | tree => rw [k] at r; exact r
  have s := stack_spec (Γ := u.concl) (dead u) (t := embed (strong (core u)))
    ((List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _))
    ((strong_wf _).mpr (core_proves h).1 |> (embed_good _).mpr ∘ (fun w => ⟨w, by
      rw [strong_concl, (core_proves h).2.1]; exact (core_proves h).2.2⟩) |>.1)
    (by
      have v := prune_result h Function.injective_id ∅
      intro z
      have := v.subseq h z
      rwa [← node_concl, b] at this)
    (by simp [dead, mem_dead])
  rw [stack_embed] at s
  have P : Pads (embed (strong (core u))) (stack u.concl (dead u) (embed (strong (core u)))) :=
    pads_stack _ _ .base
  rw [stack_embed] at P
  change MPT.WF (embed (gc u)) ∧ (embed (gc u)).concl = _ at s
  exact N.finish g P ⟨s.1, by rw [s.2]; exact h.2⟩ (by rw [s.2, embed_concl])

variable {p' q' : WPT}

lemma embed_move (wid : pol.wide = true) (m : Weak.Move p' q') : FEq (embed p') (embed q') := by
  induction m with
  | root r => exact FEq.rot (embed_rotation r)
  | gc h => exact collect wid h
  | wk _ ih => exact ih.wk
  | un _ ih => exact ih.un
  | andL _ ih => exact ih.andL
  | andR _ ih => exact ih.andR
  | mixL _ ih => exact ih.mixL
  | mixR _ ih => exact ih.mixR

lemma embed_excEq (wid : pol.wide = true) (m : ExcEq p' q') : FEq (embed p') (embed q') := by
  induction m with
  | rel _ _ e => exact embed_move wid e
  | refl => exact FEq.refl _
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j

variable {Γ : ASeq}

/-- The linear rules without `∗` characterize equality of combinatorial proofs. -/
theorem hubIso_iff_fEq (wid : pol.wide = true) (hp : WProves p' Γ) (hq : WProves q' Γ) :
    HubIso p' q' ↔ FEq (embed p') (embed q') := by
  refine ⟨fun a => embed_excEq wid ((theoremB hp hq).mp a), fun m => ?_⟩
  exact (m.sound ((embed_good _).mpr hp.good)).ordinary hp.good hq.good

/-- A vertex allowed on a path: a marked proof of `Γ` in which `∗` does not occur. -/
def FreeVertex (Γ : ASeq) (t : MPT) : Prop := MProves t Γ ∧ t.StarFree

lemma FEq.path (e : FEq t u) (h : FreeVertex Γ t) :
    PathIn (FreeVertex Γ) FStep t u := by
  refine PathIn.of_eqvGen e (fun {a b} s => ?_) h
  obtain ⟨w, c⟩ := s.structural
  have o := s.starFree
  constructor
  · rintro ⟨⟨w₁, c₁, i⟩, k⟩
    exact ⟨⟨w.mp w₁, c.symm.trans c₁, i⟩, o.mp k⟩
  · rintro ⟨⟨w₁, c₁, i⟩, k⟩
    exact ⟨⟨w.mpr w₁, c.trans c₁, i⟩, o.mpr k⟩

lemma path_eq {V : MPT → Prop} (e : PathIn V FStep t u) : FEq t u := by
  obtain ⟨_, _, e⟩ := e
  generalize_proofs a b at e
  have k : ∀ x y : Subtype V, Relation.EqvGen (fun a b : Subtype V => FStep a.val b.val) x y →
      FEq x.val y.val := by
    intro x y e
    induction e with
    | rel _ _ e => exact FEq.one e
    | refl => exact FEq.refl _
    | symm _ _ _ i => exact i.symm
    | trans _ _ _ _ _ i j => exact i.trans j
  exact k _ _ e

/-- **With ⊤ contracted, `∗` is not needed.** Every vertex is a marked proof of the fixed sequent
without `∗`, and every edge is a linear rule or a rotation in a context. -/
theorem star_free_complete (wid : pol.wide = true) (hp : WProves p' Γ) (hq : WProves q' Γ) :
    HubIso p' q' ↔ PathIn (FreeVertex Γ) FStep (embed p') (embed q') := by
  rw [hubIso_iff_fEq wid hp hq]
  refine ⟨fun e => FEq.path e ⟨⟨(embed_good _).mpr hp.good |>.1, by rw [embed_concl]; exact hp.2.1,
    hp.2.2⟩, embed_starFree _⟩, path_eq⟩

theorem annalsIso_iff_star_free (wid : pol.wide = true) (hp : WProves p' Γ) (hq : WProves q' Γ) :
    (toCombinatorialProof hp).toData.Iso (toCombinatorialProof hq).toData ↔
      PathIn (FreeVertex Γ) FStep (embed p') (embed q') :=
  (annalsIso_iff_excEq hp hq).trans ((theoremB hp hq).symm.trans (star_free_complete wid hp hq))

end PWS.LKStar.Units.Structural.Weak.Marked.Free
