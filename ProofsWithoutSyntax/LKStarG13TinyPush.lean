import ProofsWithoutSyntax.LKStarG13TinyLeaf

/-! # G13 A1: a mark closes every axiom above it, without M3 and M6

`tidy` moves the weakenings of a proof to its axioms. For such proofs `marks_kill` closes all axioms
above a list of marks by induction. So `mark_kill` holds for every proof with marks on axioms only.
The marks stay, since the 21 schemes cannot remove a mark from a weakened root. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Marked.Tiny

open PWS.LKStar.Formula PWS.LKStar.Perm PWS.LKStar.MixFree
open PWS.LKStar.Weak.Marked.Free
open PWS.LKStar.Weak.Marked.Small (Two Plain Nrm kill kill_dax kill_kill kill_congr kill_none
  concl_kill occurs_kill plain_dax above_inputs aboveL aboveR other_side rootsL rootsR)
open PWS.LKStar.Weak.Marked.Slim (wks wks_append wks_plug wks_good concl_wk_self concl_wk_ne wks_base
  wks_cases wks_mem wks_indep)

variable {Γ : ASeq} {p q t u v : MPT} {x y z w w' a b : Addr} {A B C D E F : Formula} {r : URule}
  {n m : ℕ} {f g : Addr → Prop} {l k : List Addr} {L : List (Addr × Formula)} {d : Bool}

/-! ## Weakenings on the axioms -/

/-- Weakenings stand on axioms, and the unary rules have two inputs. -/
inductive Tidy : MPT → Prop where
  | leaf (L : List (Addr × Formula)) (d : Bool) (a b : Addr) (n : ℕ) : Tidy (wks L (pt d a b n))
  | un {r : URule} {x : Addr} {p : MPT} : Two r → Tidy p → Tidy (.un r x p)
  | and {x : Addr} {p q : MPT} : Tidy p → Tidy q → Tidy (.and x p q)

/-- Move a weakening to an axiom. -/
def up (x : Addr) (A : Formula) : MPT → MPT
  | .un r z p => .un r z (up x A p)
  | .and z p q => .and z (up x A p) q
  | t => .wk x A t

def tidy : MPT → MPT
  | .wk x A p => up x A (tidy p)
  | .un (.or₀ B) x p => .un .or₂ x (up (1::x) B (tidy p))
  | .un (.or₁ B) x p => .un .or₂ x (up (0::x) B (tidy p))
  | .un .or₂ x p => .un .or₂ x (tidy p)
  | .un .ctr x p => .un .ctr x (tidy p)
  | .and x p q => .and x (tidy p) (tidy q)
  | t => t

lemma up_leaf : up x A (wks L (pt d a b n)) = wks ((x,A)::L) (pt d a b n) := by
  cases L with
  | nil => cases d <;> rfl
  | cons => rfl

lemma Tidy.up (k : Tidy p) : Tidy (up x A p) := by
  induction k with
  | leaf L d a b n => rw [up_leaf]; exact .leaf _ d a b n
  | un d _ i => exact .un d i
  | and _ k i _ => exact .and i k

lemma up_walk (k : Tidy p) (h : MGood (.wk x A p)) : Walk (.wk x A p) (up x A p) := by
  induction k with
  | leaf L d a b n => rw [up_leaf]; exact .refl _
  | @un r z p d _ i =>
    have a := Route.intoUn (h.apart z h.wk.un_seq) h
    exact a.trans (i (a.good h).un).un
  | @and z p q _ _ i _ =>
    have a := Route.intoL (h.apart z h.wk.and_self) h
    exact a.trans (i (a.good h).and.1).andL

lemma tidy_tidy (k : Nrm p) : Tidy (tidy p) := by
  induction k with
  | @ax a b n => exact .leaf [] false a b n
  | @dax a b n => exact .leaf [] true a b n
  | wk _ i => exact i.up
  | @un r x p _ i =>
    cases r with
    | or₀ B => exact .un (.inl rfl) i.up
    | or₁ B => exact .un (.inl rfl) i.up
    | or₂ => exact .un (.inl rfl) i
    | ctr => exact .un (.inr rfl) i
  | and _ _ i j => exact .and i j

theorem tidy_walk (k : Nrm p) (h : MGood p) : Walk p (tidy p) := by
  induction k with
  | ax | dax => exact .refl _
  | @wk x A p k i =>
    have a := (i h.wk).wk (x := x) (A := A)
    exact a.trans (up_walk (tidy_tidy k) (a.good h))
  | @un r x p k i =>
    have a := (i h.un).un (r := r) (x := x)
    have g := a.good h
    cases r with
    | or₀ B =>
      have b := Route.fillR g
      exact a.trans (b.trans (up_walk (tidy_tidy k) (b.good g).un).un)
    | or₁ B =>
      have b := Route.fillL g
      exact a.trans (b.trans (up_walk (tidy_tidy k) (b.good g).un).un)
    | or₂ => exact a
    | ctr => exact a
  | and _ _ i j => exact (i h.and.1).andL.trans (j h.and.2).andR

lemma kill_wks : kill f (wks L p) = wks L (kill f p) := by
  induction L with
  | nil => rfl
  | cons _ _ i => simp only [wks,kill,i]

lemma kill_pt : ∃ d', kill f (pt d a b n) = pt d' a b n := by
  cases d
  · by_cases c : f a ∨ f b
    · exact ⟨true,ite_eq_left c⟩
    · exact ⟨false,ite_eq_right c⟩
  · exact ⟨true,rfl⟩

lemma kill_up (k : Tidy p) : kill f (up x A p) = up x A (kill f p) := by
  induction k with
  | leaf L d a b n =>
    obtain ⟨d',e⟩ := kill_pt (f := f) (d := d) (a := a) (b := b) (n := n)
    rw [up_leaf,kill_wks,kill_wks,e,up_leaf]
  | un _ _ i => simp only [up,kill,i]
  | and _ _ i _ => simp only [up,kill,i]

theorem kill_tidy (k : Nrm p) : kill f (tidy p) = tidy (kill f p) := by
  induction k with
  | @ax a b n =>
    change kill f (.ax a b n) = _
    simp only [kill]; split_ifs <;> rfl
  | dax => rfl
  | wk k i => simp only [tidy,kill,← i,kill_up (tidy_tidy k)]
  | @un r x p k i =>
    cases r <;> simp only [tidy,kill,← i,kill_up (tidy_tidy k)]
  | and _ _ i j => simp only [tidy,kill,i,j]

/-! ## Marks at the rules -/

lemma marks_append : marks (l ++ k) t = marks l (marks k t) := by
  induction l with
  | nil => rfl
  | cons _ _ i => simp only [List.cons_append,marks,i]

/-- The marks on the input of a unary rule. -/
def below (r : URule) (x : Addr) (l : List Addr) : List Addr :=
  l.flatMap fun z => if z = x then Inputs r x else [z]

lemma below_cons : below r x (z::l) = (if z = x then Inputs r x else [z]) ++ below r x l := rfl

lemma marks_below (d : Two r) (h : MGood (marks l (.un r x p))) :
    Walk (marks l (.un r x p)) (.un r x (marks (below r x l) p)) := by
  induction l with
  | nil => exact .refl _
  | cons e l i =>
    have a := (i h.mark).mark (x := e)
    rw [below_cons,marks_append]
    by_cases c : e = x
    · subst e
      rw [ite_eq_left rfl]
      exact a.trans (Walk.rule (.m2un d) (a.good h))
    · rw [ite_eq_right c]
      exact a.trans (Walk.rule (.m2side d c) (a.good h))

lemma above_below (h : MGood (.un r x p)) (o : p.Occurs z) :
    (∃ i ∈ below r x l, i <:+ z) ↔ ∃ i ∈ l, i <:+ z := by
  induction l with
  | nil => simp [below]
  | cons e l i =>
    rw [below_cons]
    simp only [List.mem_append,or_and_right,exists_or,i,List.mem_cons,exists_eq_left]
    refine or_congr ?_ Iff.rfl
    by_cases c : e = x
    · subst e; rw [ite_eq_left rfl]; exact (above_inputs h o).symm
    · rw [ite_eq_right c]; simp

/-- The marks on a premise of a conjunction. -/
def side (i : ℕ) (x : Addr) (p : MPT) (l : List Addr) : List Addr :=
  l.flatMap fun z => if z = x then [i::x] else if p.concl z = none then [] else [z]

lemma side_cons {i : ℕ} : side i x p (z::l) =
    (if z = x then [i::x] else if p.concl z = none then [] else [z]) ++ side i x p l := rfl

lemma marks_side (h : MGood (marks l (.and x p q))) :
    Walk (marks l (.and x p q)) (.and x (marks (side 0 x p l) p) (marks (side 1 x q l) q)) := by
  have g := marks_good h
  induction l with
  | nil => exact .refl _
  | cons e l i =>
    have a := (i h.mark).mark (x := e)
    have h' := a.good h
    rw [side_cons,side_cons,marks_append,marks_append]
    by_cases c : e = x
    · subst e
      rw [ite_eq_left rfl,ite_eq_left rfl]
      exact a.trans (Walk.rule .m2and h')
    · rw [ite_eq_right c,ite_eq_right c]
      have m : (MPT.and x p q).concl e ≠ none := by
        have := h.1.2; rwa [marks_concl] at this
      have ind := roots_indep g.2 g.and_self m (Ne.symm c)
      rw [and_concl_of_ne c (ind.symm.ne_cons 0) (ind.symm.ne_cons 1)] at m
      by_cases c₁ : p.concl e = none
      · have c₂ : q.concl e ≠ none := by simpa [c₁] using m
        rw [ite_eq_left c₁,ite_eq_right c₂]
        exact a.trans (Walk.rule (.m2andR (by rwa [marks_concl]) (ind.symm.ne_cons 1)) h')
      · have c₂ := (g.1.2.2.2.2.2.2 e).resolve_left c₁
        rw [ite_eq_right c₁,ite_eq_left c₂]
        exact a.trans (Walk.rule (.m2andL (by rwa [marks_concl]) (ind.symm.ne_cons 0)) h')

lemma above_sideL (h : MGood (.and x p q)) (m : ∀ i ∈ l, (MPT.and x p q).concl i ≠ none)
    (o : p.Occurs z) : (∃ i ∈ side 0 x p l, i <:+ z) ↔ ∃ i ∈ l, i <:+ z := by
  induction l with
  | nil => simp [side]
  | cons e l i =>
    rw [side_cons]
    simp only [List.mem_append,or_and_right,exists_or,i fun j k => m j (List.mem_cons_of_mem _ k),
      List.mem_cons,exists_eq_left]
    refine or_congr ?_ Iff.rfl
    by_cases c : e = x
    · subst e; rw [ite_eq_left rfl]; simpa using aboveL h o
    · rw [ite_eq_right c]
      by_cases c₁ : p.concl e = none
      · rw [ite_eq_left c₁]
        have := other_side h (m e (by simp)) c c₁
          (fun z hz => (rootsL h hz).imp_right fun s => .inr s.2) h.and.1 o
        simp [this]
      · rw [ite_eq_right c₁]; simp

lemma above_sideR (h : MGood (.and x p q)) (m : ∀ i ∈ l, (MPT.and x p q).concl i ≠ none)
    (o : q.Occurs z) : (∃ i ∈ side 1 x q l, i <:+ z) ↔ ∃ i ∈ l, i <:+ z := by
  induction l with
  | nil => simp [side]
  | cons e l i =>
    rw [side_cons]
    simp only [List.mem_append,or_and_right,exists_or,i fun j k => m j (List.mem_cons_of_mem _ k),
      List.mem_cons,exists_eq_left]
    refine or_congr ?_ Iff.rfl
    by_cases c : e = x
    · subst e; rw [ite_eq_left rfl]; simpa using aboveR h o
    · rw [ite_eq_right c]
      by_cases c₁ : q.concl e = none
      · rw [ite_eq_left c₁]
        have := other_side h (m e (by simp)) c c₁
          (fun z hz => .inr ((rootsR h hz).imp_right fun s => s.2)) h.and.2 o
        simp [this]
      · rw [ite_eq_right c₁]; simp

/-! ## Every axiom above a mark -/

lemma Near.marks (e : Near E F p q) (l : List Addr) : Near E F (marks l p) (marks l q) := by
  induction l with
  | nil => exact e
  | cons _ _ i => exact i.mark

lemma last_split {P : Addr → Prop} (m : ∃ z ∈ l, P z) :
    ∃ l₁ z l₂, l = l₁ ++ z :: l₂ ∧ P z ∧ ∀ i ∈ l₂, ¬ P i := by
  induction l with
  | nil => simp at m
  | cons e l i =>
    by_cases c : ∃ z ∈ l, P z
    · obtain ⟨l₁,z,l₂,e',a,b⟩ := i c
      exact ⟨e::l₁,z,l₂,by rw [e']; rfl,a,b⟩
    · push Not at c
      obtain ⟨z,m,a⟩ := m
      rcases List.mem_cons.mp m with rfl | m
      · exact ⟨[],z,l,rfl,a,c⟩
      · exact (c z m a).elim

/-- **All axioms above the marks can be closed**, if the weakenings stand on the axioms. -/
theorem marks_kill (k : Tidy p) (h : MGood (marks l p)) :
    Near E F (marks l p) (marks l (kill (fun z => ∃ i ∈ l, i <:+ z) p)) := by
  induction k generalizing l with
  | leaf L d a b n =>
    rw [kill_wks]
    cases d with
    | true => exact .refl _
    | false =>
      have base : MGood (wks L (.ax a b n)) := marks_good h
      have hab : MGood (.ax a b n) := wks_good base
      by_cases c : ∃ z ∈ l, z = a ∨ z = b
      · have e : kill (fun z => ∃ i ∈ l, i <:+ z) (.ax a b n) = dax a b n := ite_eq_left (by
          obtain ⟨z,m,rfl | rfl⟩ := c
          · exact .inl ⟨z,m,List.suffix_refl _⟩
          · exact .inr ⟨z,m,List.suffix_refl _⟩)
        change Near E F (marks l (wks L (.ax a b n))) (marks l (wks L (kill _ (.ax a b n))))
        rw [e]
        obtain ⟨l₁,z,l₂,rfl,o,no⟩ := last_split c
        have g : MGood (.mark z (marks l₂ (wks L (.ax a b n)))) := by
          have h' : MGood (marks (l₁ ++ z::l₂) (wks L (.ax a b n))) := h
          rw [marks_append] at h'; exact marks_good h'
        rw [marks_append,marks_append]
        exact (leaf_kill o (fun m => no a m (.inl rfl)) (fun m => no b m (.inr rfl)) g).marks l₁
      · have e : kill (fun z => ∃ i ∈ l, i <:+ z) (.ax a b n) = .ax a b n := ite_eq_right (by
          have ca : (wks L (.ax a b n)).concl a ≠ none := by
            have o : (MPT.ax a b n).concl a ≠ none := by simp [MPT.concl,axOp]
            rw [wks_base base o]; exact o
          have cb : (wks L (.ax a b n)).concl b ≠ none := by
            have o : (MPT.ax a b n).concl b ≠ none := by
              have : a ≠ b := hab.1
              simp [MPT.concl,axOp,this.symm]
            rw [wks_base base o]; exact o
          rintro (⟨i,m,s⟩ | ⟨i,m,s⟩)
          · exact c ⟨i,m,.inl (base.2 _ _ (marks_live h m) ca s)⟩
          · exact c ⟨i,m,.inr (base.2 _ _ (marks_live h m) cb s)⟩)
        change Near E F (marks l (wks L (.ax a b n))) (marks l (wks L (kill _ (.ax a b n))))
        rw [e]; exact .refl _
  | @un r x p d k i =>
    have g := marks_good h
    have a := marks_below d h
    have near := (i (l := below r x l) (a.good h).un).un (r := r) (x := x)
    have e : kill (fun z => ∃ i ∈ below r x l, i <:+ z) p = kill (fun z => ∃ i ∈ l, i <:+ z) p :=
      kill_congr fun z o => above_below g o
    rw [e] at near
    have g' := near.good (a.good h)
    have h' : MGood (marks l (.un r x (kill (fun z => ∃ i ∈ l, i <:+ z) p))) :=
      marks_build (by
        have c := concl_kill (f := fun z => ∃ i ∈ l, i <:+ z) (p := .un r x p)
        exact ⟨Slim.wf_kill.mpr g.1,by rw [show (MPT.un r x (kill (fun z => ∃ i ∈ l, i <:+ z) p)).concl =
          (MPT.un r x p).concl from c]; exact g.2⟩) fun z m => by
        rw [show (MPT.un r x (kill (fun z => ∃ i ∈ l, i <:+ z) p)).concl = (MPT.un r x p).concl from
          concl_kill (p := .un r x p)]; exact marks_live h m
    exact (Near.walk a).trans (near.trans (Near.walk (marks_below d h')).symm)
  | @and x p q k k' i j =>
    have g := marks_good h
    have a := marks_side h
    have ga := a.good h
    have live := fun j m => marks_live (z := j) h m
    have n₁ := (i (l := side 0 x p l) ga.and.1).andL (x := x) (t := marks (side 1 x q l) q)
    have n₂ := (j (l := side 1 x q l) ga.and.2).andR (x := x)
      (t := marks (side 0 x p l) (kill (fun z => ∃ i ∈ side 0 x p l, i <:+ z) p))
    have near := n₁.trans n₂
    rw [kill_congr fun z o => above_sideL g live o,kill_congr fun z o => above_sideR g live o]
      at near
    have c : (MPT.and x (kill (fun z => ∃ i ∈ l, i <:+ z) p) (kill (fun z => ∃ i ∈ l, i <:+ z) q)).concl
        = (MPT.and x p q).concl := concl_kill (p := .and x p q)
    have h' : MGood (marks l (.and x (kill (fun z => ∃ i ∈ l, i <:+ z) p)
        (kill (fun z => ∃ i ∈ l, i <:+ z) q))) :=
      marks_build ⟨Slim.wf_kill.mpr g.1,by rw [c]; exact g.2⟩ fun z m => by rw [c]; exact live z m
    have a' := marks_side h'
    have s₁ : side 0 x (kill (fun z => ∃ i ∈ l, i <:+ z) p) l = side 0 x p l := by
      simp only [side,concl_kill]
    have s₂ : side 1 x (kill (fun z => ∃ i ∈ l, i <:+ z) q) l = side 1 x q l := by
      simp only [side,concl_kill]
    rw [s₁,s₂] at a'
    exact (Near.walk a).trans (near.trans (Near.walk a').symm)

/-- **A marked proof is a marked proof whose axioms above the mark are closed.** -/
theorem mark_kill (k : Nrm p) (h : MGood (.mark y p)) :
    Near E F (.mark y p) (.mark y (kill (y <:+ ·) p)) := by
  have a := (tidy_walk k h.mark).mark (x := y)
  have b := marks_kill (E := E) (F := F) (l := [y]) (tidy_tidy k) (a.good h)
  have e : kill (fun z => ∃ i ∈ [y], i <:+ z) (tidy p) = tidy (kill (y <:+ ·) p) := by
    rw [← kill_tidy k]; exact kill_congr fun z _ => by simp
  rw [e] at b
  have g : MGood (.mark y (kill (y <:+ ·) p)) :=
    ⟨⟨Slim.wf_kill.mpr h.1.1,by rw [concl_kill]; exact h.1.2⟩,by
      change Incomp (kill (y <:+ ·) p).concl; rw [concl_kill]; exact h.2⟩
  exact (Near.walk a).trans (b.trans (Near.walk (tidy_walk k.kill g.mark).mark).symm)

end PWS.LKStar.Weak.Marked.Tiny
