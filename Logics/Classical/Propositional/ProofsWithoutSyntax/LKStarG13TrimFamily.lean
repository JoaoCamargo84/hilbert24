import ProofsWithoutSyntax.LKStarG13Trim
import ProofsWithoutSyntax.LKStarG13Least

/-! # G13 A1, setting L1: the least number of schemes is 21

`mark_kill` is the induction from `leaf_kill`. A step of the 22 schemes with M1 and M3 becomes a path
of `trim` between the proofs with marks on axioms only (`hat_edge`). So `trim` presents equality
(`trim_presents`). Every presenting part of the 40 schemes contains the 14 needed ones and one of each
of seven groups (`linear_bound`). -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G13.Trim

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Weak (addRoot)
open PWS.LKStar.Weak.Marked PWS.LKStar.MixFree
open PWS.LKStar.Weak.Marked.Free
open PWS.LKStar.Weak.Marked.Small (Two kill hat kill_congr occurs_kill concl_kill)
open PWS.LKStar.Weak.Marked.Slim (Sep Cone wf_kill good_kill hat_embed kill_readdress kill_move
  drop_cone sole_sep equiv_sep wks wks_append wks_plug wks_good wks_base)
open PWS.LKStar.Weak.Marked.Tiny (marks_plug marks_good marks_live marks_build
  below below_cons above_below side side_cons above_sideL above_sideR last_split
  kill_wks)
open PWS.LKStar.Syn hiding Frame Schema.Step
open PWS.LKStar.Syn.Need (Nm R sch)
open PWS.LKStar.G12.Erase (Walk Real sch_injective real_mem)
open PWS.LKStar.G12.Erase renaming leaf → lf, two → pair
open PWS.LKStar.G12.NoM3 (Nrm kill_kill kill_none nrm_hat mix_side mix_side' concl_hat good_hat
  hat_readdress kill_two cone_mix)

variable {p q s t u v P Q U : MPT} {x y z w a b : Addr} {A B C D E F : Formula} {r : URule}
  {f g : Addr → Prop} {n m d c : ℕ} {k : Bool} {l : List Addr} {L : List (Addr × Formula)}

/-! ## Weakenings on the axioms -/

/-- Weakenings stand on axioms, and the unary rules have two inputs. -/
inductive Tidy : MPT → Prop where
  | leaf (L : List (Addr × Formula)) (k : Bool) (a b : Addr) (n : ℕ) : Tidy (wks L (lf k a b n))
  | un {r : URule} {x : Addr} {p : MPT} : Two r → Tidy p → Tidy (.un r x p)
  | and {x : Addr} {p q : MPT} : Tidy p → Tidy q → Tidy (.and x p q)
  | mix {p q : MPT} : Tidy p → Tidy q → Tidy (.mix p q)

/-- Move a weakening to an axiom. -/
def up (x : Addr) (A : Formula) : MPT → MPT
  | .un r z p => .un r z (up x A p)
  | .and z p q => .and z p (up x A q)
  | .mix p q => .mix (up x A p) q
  | t => .wk x A t

def tidy : MPT → MPT
  | .wk x A p => up x A (tidy p)
  | .un (.or₀ B) x p => .un .or₂ x (up (1::x) B (tidy p))
  | .un (.or₁ B) x p => .un .or₂ x (up (0::x) B (tidy p))
  | .un .or₂ x p => .un .or₂ x (tidy p)
  | .un .ctr x p => .un .ctr x (tidy p)
  | .and x p q => .and x (tidy p) (tidy q)
  | .mix p q => .mix (tidy p) (tidy q)
  | t => t

lemma up_leaf : up x A (wks L (lf k a b n)) = wks ((x,A)::L) (lf k a b n) := by
  cases L with
  | nil => cases k <;> rfl
  | cons => rfl

lemma Tidy.up (h : Tidy p) : Tidy (up x A p) := by
  induction h with
  | leaf L k a b n => rw [up_leaf]; exact .leaf _ k a b n
  | un d _ i => exact .un d i
  | and h _ _ i => exact .and h i
  | mix _ h i _ => exact .mix i h

lemma up_walk (k : Tidy p) (h : MGood (.wk x A p)) : W (.wk x A p) (up x A p) := by
  induction k with
  | leaf L d a b n => rw [up_leaf]; exact .refl _
  | @un r z p d _ i =>
    have a := intoUn d (h.apart z h.wk.un_seq) h
    exact a.trans (i (a.good h).un).un
  | @and z p q _ _ _ i =>
    have a := intoR (h.apart z h.wk.and_self) h
    exact a.trans (i (a.good h).and.2).andR
  | @mix p q _ _ i _ =>
    have a := intoMixL h
    exact a.trans (i (a.good h).mix.1).mixL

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
  | mix _ _ i j => exact .mix i j

theorem tidy_walk (k : Nrm p) (h : MGood p) : W p (tidy p) := by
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
      have b := fillR g
      exact a.trans (b.trans (up_walk (tidy_tidy k) (b.good g).un).un)
    | or₁ B =>
      have b := fillL g
      exact a.trans (b.trans (up_walk (tidy_tidy k) (b.good g).un).un)
    | or₂ => exact a
    | ctr => exact a
  | and _ _ i j => exact (i h.and.1).andL.trans (j h.and.2).andR
  | mix _ _ i j => exact (i h.mix.1).mixL.trans (j h.mix.2).mixR

lemma kill_lf : ∃ k', kill f (lf k a b n) = lf k' a b n := by
  cases k
  · by_cases c : f a ∨ f b
    · exact ⟨true,ite_eq_left c⟩
    · exact ⟨false,ite_eq_right c⟩
  · exact ⟨true,rfl⟩

lemma kill_up (k : Tidy p) : kill f (up x A p) = up x A (kill f p) := by
  induction k with
  | leaf L d a b n =>
    obtain ⟨d',e⟩ := kill_lf (f := f) (k := d) (a := a) (b := b) (n := n)
    rw [up_leaf,kill_wks,kill_wks,e,up_leaf]
  | un _ _ i => simp only [up,kill,i]
  | and _ _ _ i => simp only [up,kill,i]
  | mix _ _ i _ => simp only [up,kill,i]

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
  | mix _ _ i j => simp only [tidy,kill,i,j]

/-! ## Marks at the rules -/

lemma marks_below (d : Two r) (h : MGood (marks l (.un r x p))) :
    W (marks l (.un r x p)) (.un r x (marks (below r x l) p)) := by
  induction l with
  | nil => exact .refl _
  | cons e l i =>
    have a := (i h.mark).mark (x := e)
    rw [below_cons,Tiny.marks_append]
    by_cases c : e = x
    · subst e
      rw [ite_eq_left rfl]
      exact a.trans (m2un d (a.good h))
    · rw [ite_eq_right c]
      exact a.trans (m2side d c (a.good h))

lemma marks_side (h : MGood (marks l (.and x p q))) :
    W (marks l (.and x p q)) (.and x (marks (side 0 x p l) p) (marks (side 1 x q l) q)) := by
  have g := marks_good h
  induction l with
  | nil => exact .refl _
  | cons e l i =>
    have a := (i h.mark).mark (x := e)
    have h' := a.good h
    rw [side_cons,side_cons,Tiny.marks_append,Tiny.marks_append]
    by_cases c : e = x
    · subst e
      rw [ite_eq_left rfl,ite_eq_left rfl]
      exact a.trans (W.rule .m2and h')
    · rw [ite_eq_right c,ite_eq_right c]
      have m : (MPT.and x p q).concl e ≠ none := by
        have := h.1.2; rwa [Tiny.marks_concl] at this
      have ind := roots_indep g.2 g.and_self m (Ne.symm c)
      rw [Weak.Marked.and_concl_of_ne c (ind.symm.ne_cons 0) (ind.symm.ne_cons 1)] at m
      by_cases c₁ : p.concl e = none
      · have c₂ : q.concl e ≠ none := by simpa [c₁] using m
        rw [ite_eq_left c₁,ite_eq_right c₂]
        exact a.trans (W.rule (.m2andR (by rwa [Tiny.marks_concl]) (ind.symm.ne_cons 1)) h')
      · have c₂ := (g.1.2.2.2.2.2.2 e).resolve_left c₁
        rw [ite_eq_right c₁,ite_eq_left c₂]
        exact a.trans (W.rule (.m2andL (by rwa [Tiny.marks_concl]) (ind.symm.ne_cons 0)) h')

/-- The marks on a premise of Mix. -/
def part (p : MPT) (l : List Addr) : List Addr :=
  l.flatMap fun z => if p.concl z = none then [] else [z]

lemma part_cons : part p (z::l) = (if p.concl z = none then [] else [z]) ++ part p l := rfl

lemma marks_part (h : MGood (marks l (.mix p q))) :
    W (marks l (.mix p q)) (.mix (marks (part p l) p) (marks (part q l) q)) := by
  have g := marks_good h
  induction l with
  | nil => exact .refl _
  | cons e l i =>
    have a := (i h.mark).mark (x := e)
    have h' := a.good h
    rw [part_cons,part_cons,Tiny.marks_append,Tiny.marks_append]
    have m : (MPT.mix p q).concl e ≠ none := by
      have := h.1.2; rwa [Tiny.marks_concl] at this
    by_cases c₁ : p.concl e = none
    · have c₂ : q.concl e ≠ none := by simpa [MPT.concl,mixOp,c₁] using m
      rw [ite_eq_left c₁,ite_eq_right c₂]
      exact a.trans (markR (by rwa [Tiny.marks_concl]) h')
    · have c₂ := (g.1.2.2 e).resolve_left c₁
      rw [ite_eq_right c₁,ite_eq_left c₂]
      exact a.trans (markL (by rwa [Tiny.marks_concl]) h')

lemma above_partL (h : MGood (.mix p q)) (m : ∀ i ∈ l, (MPT.mix p q).concl i ≠ none)
    (o : p.Occurs z) : (∃ i ∈ part p l, i <:+ z) ↔ ∃ i ∈ l, i <:+ z := by
  induction l with
  | nil => simp [part]
  | cons e l i =>
    rw [part_cons]
    simp only [List.mem_append,or_and_right,exists_or,i fun j k => m j (List.mem_cons_of_mem _ k),
      List.mem_cons,exists_eq_left]
    refine or_congr ?_ Iff.rfl
    by_cases c₁ : p.concl e = none
    · rw [ite_eq_left c₁]
      have k : q.concl e ≠ none := by simpa [MPT.concl,mixOp,c₁] using m e (by simp)
      simp [mix_side' h k o]
    · rw [ite_eq_right c₁]; simp

lemma above_partR (h : MGood (.mix p q)) (m : ∀ i ∈ l, (MPT.mix p q).concl i ≠ none)
    (o : q.Occurs z) : (∃ i ∈ part q l, i <:+ z) ↔ ∃ i ∈ l, i <:+ z := by
  induction l with
  | nil => simp [part]
  | cons e l i =>
    rw [part_cons]
    simp only [List.mem_append,or_and_right,exists_or,i fun j k => m j (List.mem_cons_of_mem _ k),
      List.mem_cons,exists_eq_left]
    refine or_congr ?_ Iff.rfl
    by_cases c₁ : q.concl e = none
    · rw [ite_eq_left c₁]
      have k : p.concl e ≠ none := by
        have := m e (by simp); simpa [MPT.concl,mixOp,c₁] using this
      simp [mix_side h k o]
    · rw [ite_eq_right c₁]; simp

/-! ## Every axiom above a mark -/

/-- **All axioms above the marks can be closed**, if the weakenings stand on the axioms. -/
theorem marks_kill (k : Tidy p) (h : MGood (marks l p)) :
    W (marks l p) (marks l (kill (fun z => ∃ i ∈ l, i <:+ z) p)) := by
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
        change W (marks l (wks L (.ax a b n))) (marks l (wks L (kill _ (.ax a b n))))
        rw [e]
        obtain ⟨l₁,z,l₂,rfl,o,no⟩ := last_split c
        have g : MGood (.mark z (marks l₂ (wks L (.ax a b n)))) := by
          have h' : MGood (marks (l₁ ++ z::l₂) (wks L (.ax a b n))) := h
          rw [Tiny.marks_append] at h'; exact marks_good h'
        rw [Tiny.marks_append,Tiny.marks_append]
        exact marks_walk l₁
          (leaf_kill o (fun m => no a m (.inl rfl)) (fun m => no b m (.inr rfl)) g)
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
        change W (marks l (wks L (.ax a b n))) (marks l (wks L (kill _ (.ax a b n))))
        rw [e]; exact .refl _
  | @un r x p d k i =>
    have g := marks_good h
    have a := marks_below d h
    have near := (i (l := below r x l) (a.good h).un).un (r := r) (x := x)
    have e : kill (fun z => ∃ i ∈ below r x l, i <:+ z) p = kill (fun z => ∃ i ∈ l, i <:+ z) p :=
      kill_congr fun z o => above_below g o
    rw [e] at near
    have c : (MPT.un r x (kill (fun z => ∃ i ∈ l, i <:+ z) p)).concl = (MPT.un r x p).concl :=
      concl_kill (p := .un r x p)
    have h' : MGood (marks l (.un r x (kill (fun z => ∃ i ∈ l, i <:+ z) p))) :=
      marks_build ⟨wf_kill.mpr g.1,by rw [c]; exact g.2⟩ fun z m => by rw [c]; exact marks_live h m
    exact a.trans (near.trans (marks_below d h').symm)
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
      marks_build ⟨wf_kill.mpr g.1,by rw [c]; exact g.2⟩ fun z m => by rw [c]; exact live z m
    have a' := marks_side h'
    have s₁ : side 0 x (kill (fun z => ∃ i ∈ l, i <:+ z) p) l = side 0 x p l := by
      simp only [side,concl_kill]
    have s₂ : side 1 x (kill (fun z => ∃ i ∈ l, i <:+ z) q) l = side 1 x q l := by
      simp only [side,concl_kill]
    rw [s₁,s₂] at a'
    exact a.trans (near.trans a'.symm)
  | @mix p q k k' i j =>
    have g := marks_good h
    have a := marks_part h
    have ga := a.good h
    have live := fun j m => marks_live (z := j) h m
    have n₁ := (i (l := part p l) ga.mix.1).mixL (t := marks (part q l) q)
    have n₂ := (j (l := part q l) ga.mix.2).mixR
      (t := marks (part p l) (kill (fun z => ∃ i ∈ part p l, i <:+ z) p))
    have near := n₁.trans n₂
    rw [kill_congr fun z o => above_partL g live o,kill_congr fun z o => above_partR g live o]
      at near
    have c : (MPT.mix (kill (fun z => ∃ i ∈ l, i <:+ z) p) (kill (fun z => ∃ i ∈ l, i <:+ z) q)).concl
        = (MPT.mix p q).concl := concl_kill (p := .mix p q)
    have h' : MGood (marks l (.mix (kill (fun z => ∃ i ∈ l, i <:+ z) p)
        (kill (fun z => ∃ i ∈ l, i <:+ z) q))) :=
      marks_build ⟨wf_kill.mpr g.1,by rw [c]; exact g.2⟩ fun z m => by rw [c]; exact live z m
    have a' := marks_part h'
    have s₁ : part (kill (fun z => ∃ i ∈ l, i <:+ z) p) l = part p l := by
      simp only [part,concl_kill]
    have s₂ : part (kill (fun z => ∃ i ∈ l, i <:+ z) q) l = part q l := by
      simp only [part,concl_kill]
    rw [s₁,s₂] at a'
    exact a.trans (near.trans a'.symm)

/-- **A marked proof is a marked proof whose axioms above the mark are closed.** -/
theorem mark_kill (k : Nrm p) (h : MGood (.mark y p)) :
    W (.mark y p) (.mark y (kill (y <:+ ·) p)) := by
  have a := (tidy_walk k h.mark).mark (x := y)
  have b := marks_kill (l := [y]) (tidy_tidy k) (a.good h)
  have e : kill (fun z => ∃ i ∈ [y], i <:+ z) (tidy p) = tidy (kill (y <:+ ·) p) := by
    rw [← kill_tidy k]; exact kill_congr fun z _ => by simp
  rw [e] at b
  have g : MGood (.mark y (kill (y <:+ ·) p)) :=
    ⟨⟨wf_kill.mpr h.1.1,by rw [concl_kill]; exact h.1.2⟩,by
      change Incomp (kill (y <:+ ·) p).concl; rw [concl_kill]; exact h.2⟩
  exact a.trans (b.trans (tidy_walk k.kill g.mark).mark.symm)

/-! ## M1 -/

lemma sim_m1R (k : Nrm Q) (h : MGood (.and x (.wk (0::x) A P) Q)) :
    W (.and x (.wk (0::x) A P) Q) (.and x (.wk (0::x) A P) (kill (1::x <:+ ·) Q)) := by
  have a := W.rule .m1R h
  have ha := a.good h
  have b := (mark_kill k ha.and.2).andR (x := x) (t := .wk (0::x) A P)
  have hb := b.good ha
  have g : MGood (.and x (.wk (0::x) A P) (kill (1::x <:+ ·) Q)) :=
    (plug_good (.andR x (.wk (0::x) A P) .hole) (p := .mark (1::x) (kill (1::x <:+ ·) Q))
      (q := kill (1::x <:+ ·) Q) rfl (iff_of_true hb.and.2.1 hb.and.2.mark.1)).mp hb
  exact a.trans (b.trans (W.rule .m1R g).symm)

lemma sim_m1L (k : Nrm P) (h : MGood (.and x P (.wk (1::x) B Q))) :
    W (.and x P (.wk (1::x) B Q)) (.and x (kill (0::x <:+ ·) P) (.wk (1::x) B Q)) := by
  have a := W.rule .m1L h
  have ha := a.good h
  have b := (mark_kill k ha.and.1).andL (x := x) (t := .wk (1::x) B Q)
  have hb := b.good ha
  have g : MGood (.and x (kill (0::x <:+ ·) P) (.wk (1::x) B Q)) :=
    (plug_good (.andL x .hole (.wk (1::x) B Q)) (p := .mark (0::x) (kill (0::x <:+ ·) P))
      (q := kill (0::x <:+ ·) P) rfl (iff_of_true hb.and.1.1 hb.and.1.mark.1)).mp hb
  exact a.trans (b.trans (W.rule .m1L g).symm)

/-! ## The simulation -/

/-- The images are joined, also after more marks above roots. -/
def Sim (p q : MPT) : Prop :=
  p.StarFree → q.StarFree → MGood p → ∀ f, Cone f p → W (kill f (hat p)) (kill f (hat q))

lemma Sim.of_eq (e : p.StarFree → MGood p → hat p = hat q) : Sim p q :=
  fun k _ h f _ => .of_eq (by rw [e k h])

lemma image (h : MGood p) (f : Addr → Prop) : MGood (kill f (hat p)) := good_kill.mpr (good_hat h)

lemma kill_swap (k : Nrm P) : kill f (kill g P) = kill g (kill f P) := by
  rw [kill_kill k,kill_kill k]; exact kill_congr fun _ _ => or_comm

lemma sim_rule {N : Nm} (l : N ∈ (.wandR :: .m1R :: .m1L :: G12.Erase.basic : List Nm)) (e : R N p q) :
    Sim p q := by
  cases e with
  | @o2b x A p =>
    intro k _ h f c
    have i : Copies 3 2 := .inr ⟨rfl,rfl⟩
    have e := kill_move (p := .wk (3::x) A p) (f := f) h c (σ := dropCopy x 2) drop_cone
      (fun _ => drop_out)
    have e' : kill f (hat (p.readdress (dropCopy x 2))) =
        (kill f (hat p)).readdress (dropCopy x 2) := by
      rw [hat_readdress h.un.wk (sole_sep i h),kill_readdress]
      congr 1
      refine kill_congr fun z _ => ?_
      by_cases s : x <:+ z
      · exact (c x h.un_seq _ (drop_cone z s)).trans (c x h.un_seq z s).symm
      · simp only [Function.comp,drop_out s]
    rw [e']
    exact W.rule .o2b (image (p := .un .ctr x (.wk (3::x) A p)) h f)
  | wun_or2 o => exact fun k _ h f _ => W.rule (.wun_or2 o) (image h f)
  | wun_ctr o => exact fun k _ h f _ => W.rule (.wun_ctr o) (image h f)
  | wandR o => exact fun k _ h f _ => W.rule (.wandR o) (image h f)
  | wmixL => exact fun k _ h f _ => W.rule .wmixL (image h f)
  | o4 => exact fun k _ h f _ => W.rule .o4 (image h f)
  | o3a => exact fun k _ h f _ => W.rule .o3a (image h f)
  | o3b => exact fun k _ h f _ => W.rule .o3b (image h f)
  | o3d => exact fun k _ h f _ => W.rule .o3d (image h f)
  | @absorb x y n p =>
    intro k _ h f _
    have e := image h f
    have o : hat (dax x y n) = dax x y n := ite_eq_left (.inl (List.suffix_refl _))
    change MGood (.mix (kill f (hat (dax x y n))) (kill f (hat p))) at e
    change W (.mix (kill f (hat (dax x y n))) (kill f (hat p))) _
    rw [o] at e ⊢
    exact W.rule .absorb e
  | @m2mixL y p q a =>
    refine .of_eq fun k h => ?_
    have w : MGood (.mix (hat p) (hat q)) := good_hat (p := .mix p q) h.mark
    change MPT.mix (kill (y <:+ ·) (hat p)) (kill (y <:+ ·) (hat q)) =
      .mix (kill (y <:+ ·) (hat p)) (hat q)
    rw [kill_none (p := hat q) (nrm_hat k.2) fun z o => mix_side w (by rwa [concl_hat]) o]
  | @m2un_or2 x p =>
    refine .of_eq fun k h => ?_
    have K := nrm_hat (p := p) k
    have w : MGood (.un .or₂ x (hat p)) := good_hat (p := .un .or₂ x p) h.mark
    change MPT.un .or₂ x (kill (x <:+ ·) (hat p)) = .un .or₂ x (kill _ (kill _ (hat p)))
    rw [kill_two (i := 0) (j := 1) K w rfl]
  | @m2un_ctr x p =>
    refine .of_eq fun k h => ?_
    have K := nrm_hat (p := p) k
    have w : MGood (.un .ctr x (hat p)) := good_hat (p := .un .ctr x p) h.mark
    change MPT.un .ctr x (kill (x <:+ ·) (hat p)) = .un .ctr x (kill _ (kill _ (hat p)))
    rw [kill_two (i := 2) (j := 3) K w rfl]
  | m2side_or2 | m2side_ctr => exact .of_eq fun _ _ => rfl
  | @m2and x p q =>
    refine .of_eq fun k h => ?_
    have w : MGood (.and x (hat p) (hat q)) := good_hat (p := .and x p q) h.mark
    change MPT.and x (kill (x <:+ ·) (hat p)) (kill (x <:+ ·) (hat q)) =
      .and x (kill (0::x <:+ ·) (hat p)) (kill (1::x <:+ ·) (hat q))
    rw [← kill_congr (f := (0::x <:+ ·)) (g := (x <:+ ·)) fun z o => Small.aboveL w o,
        ← kill_congr (f := (1::x <:+ ·)) (g := (x <:+ ·)) fun z o => Small.aboveR w o]
  | @m2andL x y p q a n =>
    refine .of_eq fun k h => ?_
    have kk := k
    have w : MGood (.and x (hat p) (hat q)) := good_hat (p := .and x p q) h.mark
    have m : (MPT.and x (hat p) (hat q)).concl y ≠ none := by
      have := concl_hat (p := .and x p q)
      change (hat (MPT.and x p q)).concl y ≠ none
      rw [this]; exact h.1.2
    have e : y ≠ x := by rintro rfl; exact a h.mark.1.2.2.2.2.1
    have c₁ : (hat p).concl y ≠ none := by rwa [concl_hat]
    have c₂ := (w.1.2.2.2.2.2.2 y).resolve_left c₁
    change MPT.and x (kill (y <:+ ·) (hat p)) (kill (y <:+ ·) (hat q)) =
      .and x (kill (y <:+ ·) (hat p)) (hat q)
    rw [kill_none (p := hat q) (nrm_hat kk.2) fun z o => Small.other_side w m e c₂
          (fun z hz => .inr ((Small.rootsR w hz).imp_right fun s => s.2)) w.and.2 o]
  | @m2andR x y p q a n =>
    refine .of_eq fun k h => ?_
    have kk := k
    have w : MGood (.and x (hat p) (hat q)) := good_hat (p := .and x p q) h.mark
    have m : (MPT.and x (hat p) (hat q)).concl y ≠ none := by
      have := concl_hat (p := .and x p q)
      change (hat (MPT.and x p q)).concl y ≠ none
      rw [this]; exact h.1.2
    have e : y ≠ x := by rintro rfl; exact a h.mark.1.2.2.2.2.2.1
    have c₂ : (hat q).concl y ≠ none := by rwa [concl_hat]
    have c₁ := (w.1.2.2.2.2.2.2 y).resolve_right c₂
    change MPT.and x (kill (y <:+ ·) (hat p)) (kill (y <:+ ·) (hat q)) =
      .and x (hat p) (kill (y <:+ ·) (hat q))
    rw [kill_none (p := hat p) (nrm_hat kk.1) fun z o => Small.other_side w m e c₁
          (fun z hz => (Small.rootsL w hz).imp_right fun s => .inr s.2) w.and.1 o]
  | @m3 x A p =>
    refine .of_eq fun k h => ?_
    have w : MGood (.wk x A (hat p)) := good_hat (p := .wk x A p) h.mark
    change MPT.wk x A (kill (x <:+ ·) (hat p)) = .wk x A (hat p)
    rw [kill_none (nrm_hat (p := p) k) fun z o => Small.not_above w.wk (fun c hc => w.apart c hc) o]
  | @flip x y n =>
    refine .of_eq fun k h => ?_
    change kill (y <:+ ·) (.ax x y n) = kill (x <:+ ·) (.ax x y n)
    simp [kill]
  | @m1R x A p q =>
    intro k _ h f _
    have a := nrm_hat (p := q) k.2
    have g := image h f
    change MGood (.and x (.wk (0::x) A (kill f (hat p))) (kill f (hat q))) at g
    change W (.and x (.wk (0::x) A (kill f (hat p))) (kill f (hat q)))
      (.and x (.wk (0::x) A (kill f (hat p))) (kill f (kill (1::x <:+ ·) (hat q))))
    rw [kill_swap a]
    exact sim_m1R a.kill g
  | @m1L x B p q =>
    intro k _ h f _
    have a := nrm_hat (p := p) k.1
    have g := image h f
    change MGood (.and x (kill f (hat p)) (.wk (1::x) B (kill f (hat q)))) at g
    change W (.and x (kill f (hat p)) (.wk (1::x) B (kill f (hat q))))
      (.and x (kill f (kill (0::x <:+ ·) (hat p))) (.wk (1::x) B (kill f (hat q))))
    rw [kill_swap a]
    exact sim_m1L a.kill g
  | _ => simp [G12.Erase.basic] at l

lemma sim_perm (e : Rotation p q) : Sim p q := by
  cases e with
  | uu d h => exact fun k _ h f _ => .perm (.uu d (image h f))
  | andL d h => exact fun k _ h f _ => .perm (.andL d (image h f))
  | andR d h => exact fun k _ h f _ => .perm (.andR d (image h f))
  | @aa00 x y P Q R d m h =>
    intro k _ h f _
    refine .perm (.aa00 d ?_ (image h f))
    rwa [concl_kill,concl_hat]
  | @aa01 x y P Q R d m h =>
    intro k _ h f _
    refine .perm (.aa01 d ?_ (image h f))
    rwa [concl_kill,concl_hat]
  | @aa10 x y P Q R d m h =>
    intro k _ h f _
    refine .perm (.aa10 d ?_ (image h f))
    rwa [concl_kill,concl_hat]
  | @aa11 x y P Q R d m h =>
    intro k _ h f _
    refine .perm (.aa11 d ?_ (image h f))
    rwa [concl_kill,concl_hat]
  | mixL h => exact fun k _ h f _ => .perm (.mixL (image h f))
  | mixR h => exact fun k _ h f _ => .perm (.mixR (image h f))
  | ma00 h => exact fun k _ h f _ => .perm (.ma00 (image h f))
  | ma01 h => exact fun k _ h f _ => .perm (.ma01 (image h f))
  | ma10 h => exact fun k _ h f _ => .perm (.ma10 (image h f))
  | ma11 h => exact fun k _ h f _ => .perm (.ma11 (image h f))
  | mixComm h => exact fun k _ h f _ => .perm (.mixComm (image h f))
  | mixAssoc h => exact fun k _ h f _ => .perm (.mixAssoc (image h f))
  | @ctrComm x t h =>
    intro k _ h f c
    have g : MGood (.un .ctr x (t.readdress (commMap x))) := (Rotation.ctrComm h).good
    have a := kill_move (σ := commMap x) h c (fun z s => stemMap_cone _ s)
      (fun z s => stemMap_of_not _ s)
      (hat_readdress h.un (equiv_sep g.un (PWS.LKStar.Syn.Need.comm_spec h).1))
    change W _ (.un .ctr x (kill f (hat (t.readdress (commMap x)))))
    rw [a]
    exact .perm (.ctrComm (image h f))
  | @ctrAssoc x t h =>
    intro k _ h f c
    have g : MGood (.un .ctr x (.un .ctr (3::x) (t.readdress (assocMap x)))) :=
      (Rotation.ctrAssoc h).good
    have e := hat_readdress h.un.un (equiv_sep g.un.un (PWS.LKStar.Syn.Need.assoc_spec h).1)
    change W _ (.un .ctr x (.un .ctr (3::x) (kill f (hat (t.readdress (assocMap x))))))
    have a : kill f (hat (t.readdress (assocMap x))) =
        (kill f (hat t)).readdress (assocMap x) := by
      rw [e,kill_readdress]
      congr 1
      refine kill_congr fun z _ => ?_
      by_cases s : x <:+ z
      · exact (c x h.un_seq _ (stemMap_cone _ s)).trans (c x h.un_seq z s).symm
      · simp only [Function.comp]
        rw [show assocMap x z = z from stemMap_of_not _ s]
    rw [a]
    exact .perm (.ctrAssoc (image h f))

lemma sim_ctx (C : Context) (e : Sim p q) : Sim (C.plug p) (C.plug q) := by
  induction C with
  | hole => exact e
  | wk x A C i => exact fun k l h f c => (i k l h.wk f (c.wk h)).wk
  | un r x C i => exact fun k l h f c => (i k l h.un f (c.un h)).un
  | andL x C t i =>
    exact fun k l h f c => (i k.1 l.1 h.and.1 f (c.and h).1).andL
  | andR x t C i =>
    exact fun k l h f c => (i k.2 l.2 h.and.2 f (c.and h).2).andR
  | mark y C i =>
    intro k l h f c
    have a := i k l h.mark _ (c.mark h)
    change W (kill f (kill (y <:+ ·) (hat (C.plug p))))
      (kill f (kill (y <:+ ·) (hat (C.plug q))))
    rwa [kill_kill (nrm_hat (p := C.plug p) k),kill_kill (nrm_hat (p := C.plug q) l)]
  | mixL C t i => exact fun k l h f c => (i k.1 l.1 h.mix.1 f (cone_mix c).1).mixL
  | mixR t C i => exact fun k l h f c => (i k.2 l.2 h.mix.2 f (cone_mix c).2).mixR

/-- **A step of the 22 schemes with M1 becomes a path of `trim`.** -/
theorem hat_edge (e : Edge (@G12.Erase.core G12.Erase.one) p q) (k : p.StarFree) (l : q.StarFree)
    (h : MGood p) : W (hat p) (hat q) := by
  have a : Sim p q := by
    cases e with
    | scheme m s =>
      obtain ⟨N,mem,rfl⟩ := List.mem_map.mp m
      obtain ⟨C,l,r,⟨V,θ,w,rfl,rfl,_,_,_⟩,rfl,rfl⟩ := s
      refine sim_ctx C (sim_rule ?_ (Need.instance_of N V θ w))
      have m : N ∈ G12.Erase.basic ++ [.wandR,.m1R,.m1L] := mem
      simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at m ⊢
      tauto
    | perm C m => exact sim_ctx C (sim_perm m)
  have a := a k l h (fun _ => False) (fun _ _ _ _ => Iff.rfl)
  rwa [kill_none (nrm_hat k) (by simp),kill_none (nrm_hat l) (by simp)] at a

lemma one_presents : Presents (@G12.Erase.core G12.Erase.one) :=
  G12.Erase.presents_one G12.Erase.one (by simp [G12.Erase.one_more]) (by simp [G12.Erase.one_more])

/-- **Twenty-one of the 40 schemes present equality.** -/
theorem trim_presents : Presents trim := by
  intro Γ p q hp hq
  constructor
  · intro e
    obtain ⟨a,b,k⟩ := (one_presents Γ p q hp hq).mp e
    have w : W (embed p) (embed q) := by
      rw [← hat_embed p,← hat_embed q]
      change W (hat (Subtype.val ⟨embed p,a⟩)) (hat (Subtype.val ⟨embed q,b⟩))
      generalize (⟨embed p,a⟩ : Subtype (Free.FreeVertex Γ)) = u at k ⊢
      generalize (⟨embed q,b⟩ : Subtype (Free.FreeVertex Γ)) = v at k ⊢
      induction k with
      | rel u v m => exact hat_edge m u.2.2 v.2.2 u.2.1.good
      | refl => exact .refl _
      | symm _ _ _ i => exact i.symm
      | trans _ _ _ _ _ i j => exact i.trans j
    refine ⟨a,b,(MixFree.PathIn.of_eqvGen w (fun {u v} s' => ?_) a).2.2⟩
    have e := edge_step (G12.Erase.edge_mono trim_sub s')
    obtain ⟨w,c⟩ := e.structural
    have o := e.starFree
    constructor
    · rintro ⟨⟨w₁,c₁,i⟩,k⟩; exact ⟨⟨w.mp w₁,c.symm.trans c₁,i⟩,o.mp k⟩
    · rintro ⟨⟨w₁,c₁,i⟩,k⟩; exact ⟨⟨w.mpr w₁,c.trans c₁,i⟩,o.mpr k⟩
  · rintro ⟨a,b,k⟩
    exact (linear_presents Γ p q hp hq).mpr
      ⟨a,b,Relation.EqvGen.mono (fun _ _ m => G12.Erase.edge_mono trim_sub m) _ _ k⟩

/-! ## The least number -/

/-- Schemes of one group have the same number. Every presenting part has a member of each group. -/
def group : Nm → ℕ
  | .o2a | .o2b => 1
  | .o3c | .o3d => 2
  | .m1R | .m6R => 3
  | .m1L | .m6L => 4
  | .wandL | .wandR => 5
  | .wmixL | .wmixR => 6
  | .m2wk | .m2mixL | .m2mixR => 7
  | .wun_or2 => 8
  | .wun_ctr => 9
  | .o4 => 10
  | .o3a => 11
  | .o3b => 12
  | .m2un_or2 => 13
  | .m2un_ctr => 14
  | .m2side_or2 => 15
  | .m2side_ctr => 16
  | .m2and => 17
  | .m2andL => 18
  | .m2andR => 19
  | .flip => 20
  | .absorb => 21
  | _ => 0

/-- A presenting part of the 40 schemes has at least 21 members. -/
theorem linear_bound {𝓝 : List Schema} (sub : 𝓝 ⊆ linear) (P : Presents 𝓝) : 21 ≤ 𝓝.length := by
  have need : ∀ n ∈ G12.neededNames, sch n ∈ 𝓝 := by
    intro n m
    by_contra k
    have o : Real n := by
      simp only [G12.neededNames,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl <;> simp [Real]
    exact (G12.c3 n o).mpr m (G12.Erase.redundant sub k P)
  have one {a b : Nm} (h : sch a ∉ 𝓝 → sch b ∉ 𝓝 → ¬ Presents 𝓝) :
      ∃ n, (n = a ∨ n = b) ∧ sch n ∈ 𝓝 := by
    by_contra k
    push Not at k
    exact h (k a (.inl rfl)) (k b (.inr rfl)) P
  obtain ⟨a,ha,ma⟩ := one (a := .o2a) (b := .o2b) (G12.Need.Act.o2_needed 𝓝 sub)
  obtain ⟨b,hb,mb⟩ := one (a := .o3c) (b := .o3d) (G12.Need.Act.o3cd_needed 𝓝 sub)
  obtain ⟨c,hc,mc⟩ := one (a := .m1R) (b := .m6R) (G12.Need.Act.right_needed 𝓝 sub)
  obtain ⟨d,hd,md⟩ := one (a := .m1L) (b := .m6L) (G12.Need.Act.left_needed 𝓝 sub)
  obtain ⟨e,he,me⟩ := one (a := .wandL) (b := .wandR) (G12.Need.wand_needed 𝓝 sub)
  obtain ⟨f,hf,mf⟩ := one (a := .wmixL) (b := .wmixR) (G12.Field.MixWeak.wmix_needed 𝓝 sub)
  obtain ⟨g,hg,mg⟩ : ∃ n : Nm, (n = .m2wk ∨ n = .m2mixL ∨ n = .m2mixR) ∧ sch n ∈ 𝓝 := by
    by_contra k
    push Not at k
    exact G12.Tint.MarkMix.markmix_needed 𝓝 sub (k .m2wk (.inl rfl)) (k .m2mixL (.inr (.inl rfl)))
      (k .m2mixR (.inr (.inr rfl))) P
  refine G13.length_le (f := sch) (l := a::b::c::d::e::f::g::G12.neededNames) ?_
    (fun _ _ _ _ e => sch_injective e) ?_
  · have ga : group a = 1 := by rcases ha with rfl | rfl <;> rfl
    have gb : group b = 2 := by rcases hb with rfl | rfl <;> rfl
    have gc : group c = 3 := by rcases hc with rfl | rfl <;> rfl
    have gd : group d = 4 := by rcases hd with rfl | rfl <;> rfl
    have ge : group e = 5 := by rcases he with rfl | rfl <;> rfl
    have gf : group f = 6 := by rcases hf with rfl | rfl <;> rfl
    have gg : group g = 7 := by rcases hg with rfl | rfl | rfl <;> rfl
    refine List.Nodup.of_map group ?_
    simp only [List.map_cons,ga,gb,gc,gd,ge,gf,gg]
    decide
  · intro n m
    simp only [List.mem_cons] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | m
    · exact ma
    · exact mb
    · exact mc
    · exact md
    · exact me
    · exact mf
    · exact mg
    · exact need n m

/-- **A1, setting L1**: the least number of the 40 schemes that present is 21. -/
theorem linear_least : G13.Least Presents linear 21 :=
  ⟨⟨trim,trim_sub,rfl,trim_presents⟩,fun _ => linear_bound⟩

end PWS.LKStar.G13.Trim
