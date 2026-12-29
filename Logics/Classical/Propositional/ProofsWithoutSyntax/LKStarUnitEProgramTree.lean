import ProofsWithoutSyntax.LKStarUnitEProgramStore

/-! G7e. One strategy for every cut of a tree.

A plan makes the cuts of a finite tree in some order, and every cut has its
own strategy. Later duplicates can be removed from the given proofs and
after every cut. The result in LK\*W does not depend on where this is done.
In particular it is the same if they are removed only from the given
proofs, everywhere, or only at the end. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Program

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Structural.Perm (Addr ASeq)
open PWS.LKStar.Units.Image (Annals)

/-! ## Edges at vertices which are gone -/

namespace Sheet
variable {g : Sheet} {u v w : Name}

lemma known_iff : g.known u = true ↔ ∃ v ∈ g.vs, v = u ∨ g.twin v u = true := by
  simp only [known,List.any_eq_true,Bool.or_eq_true,beq_iff_eq]

lemma known_of_mem (h : u ∈ g.vs) : g.known u = true := known_iff.mpr ⟨u,h,.inl rfl⟩

lemma known_twin (h : g.twin u v = true) : g.known u = g.known v := by
  have k {u v : Name} (h : g.twin u v = true) (a : g.known u = true) : g.known v = true := by
    obtain ⟨w,m,a⟩ := known_iff.mp a
    exact known_iff.mpr ⟨w,m,.inr (a.elim (fun a => a ▸ h) fun a => twin_trans a h)⟩
  exact Bool.eq_iff_iff.mpr ⟨k h,k (twin_symm h)⟩

/-- The edges between stored vertices stay. -/
lemma tidy_adj (h : u ∈ g.vs) (k : v ∈ g.vs) : g.tidy.adj u v = g.adj u v := by
  simp only [tidy,known_of_mem h,known_of_mem k,Bool.true_and]

/-- After this every duplicate can be dropped. -/
lemma tidy_collapse (g : Sheet) : Drops g.tidy g.tidy.collapse := by
  refine collapse_drops fun u hu v hv h => ?_
  obtain ⟨a,b,c,d⟩ := twin_iff_stored.mp h
  have same (w : Name) : g.adj u w = g.adj v w ∧ g.adj w u = g.adj w v ∨ g.known w = false := by
    cases e : g.known w
    · exact .inr rfl
    · obtain ⟨x,m,e⟩ := known_iff.mp e
      have k := d x m
      rw [tidy_adj (g:=g) hu m,tidy_adj (g:=g) hv m,tidy_adj (g:=g) m hu,
        tidy_adj (g:=g) m hv] at k
      rcases e with rfl|e
      · exact .inl k
      · have t := (twin_iff_stored.mp e).2.2.2
        exact .inl ⟨(t u hu).2.symm.trans (k.1.trans (t v hv).2),
          (t u hu).1.symm.trans (k.2.trans (t v hv).1)⟩
  have ku : g.known u = true := known_of_mem hu
  have kv : g.known v = true := known_of_mem hv
  refine ⟨a,b,c,fun w => ?_,fun w => ?_⟩ <;>
  · simp only [tidy,ku,kv]
    rcases same w with k|k
    · simp only [k.1,k.2]
    · simp only [k,Bool.and_false,Bool.false_and]

end Sheet

lemma Drops.known {g g' : Sheet} (h : Drops g g') : g'.known = g.known := by
  funext u
  unfold Sheet.known
  rw [h.twin]
  refine h.any fun x y k => Bool.eq_iff_iff.mpr ?_
  simp only [Bool.or_eq_true,beq_iff_eq]
  have t := k.twin
  have s := Sheet.twin_symm t
  exact ⟨fun e => .inr (e.elim (fun e => e ▸ s) (Sheet.twin_trans s)),
    fun e => .inr (e.elim (fun e => e ▸ t) (Sheet.twin_trans t))⟩

lemma Drops.tidy {g g' : Sheet} (h : Drops g g') : Drops g.tidy g'.tidy := by
  refine of_thins (h.vs.mono (List.Subset.refl _) fun x y k => ?_) h.seq h.site h.mate ?_
  · have e := Sheet.known_twin k.twin
    obtain ⟨a,b,c,d,f⟩ := k
    exact ⟨a,b,c,fun w => by simp only [Sheet.tidy,e,d],fun w => by simp only [Sheet.tidy,e,f]⟩
  · simp only [Sheet.tidy,h.known,h.adj]

lemma Drops.next {g g' : Sheet} (h : Drops g g') (d : Bool) : Drops g.tidy (g'.next d) := by
  cases d
  · exact h.tidy
  · change Drops g.tidy g'.tidy.collapse
    rw [h.tidy.collapse]
    exact g.tidy_collapse

/-- The sheet stores the same proof as before. -/
theorem stores_tidy {Γ : ASeq} {X : Annals Γ} {g : Sheet} {zs : List Addr} :
    Stores g.tidy zs X ↔ Stores g zs X := by
  refine and_congr Iff.rfl (and_congr Iff.rfl (exists_congr fun e => and_congr ?_ Iff.rfl))
  exact forall_congr' fun u => forall_congr' fun v => iff_of_eq (congrArg
    (fun b => (b = true ↔ X.C.Adj (e u) (e v))) (Sheet.tidy_adj (g:=g) u.property v.property))

/-! ## Plans -/

namespace Plan
variable {Γ : ASeq} {Y Z : Annals Γ} {zs : List Addr} {p q : Plan}

/-- No strategy looks at duplicates. -/
def Blind : Plan → Prop
  | proof .. => True
  | cut _ σ a _ b _ => σ.Blind ∧ a.Blind ∧ b.Blind

lemma plain_blind (p : Plan) : p.plain.Blind ↔ p.Blind := by
  induction p with
  | proof => rfl
  | cut d σ a i b j ha hb => exact and_congr Iff.rfl (and_congr ha hb)

/-- The runs go in step, whatever is removed on the way. -/
theorem run_drops (n : ℕ) (h : p.Blind) : Option.Rel Drops (p.plain.run n) (p.run n) := by
  induction p with
  | proof d x => exact .some ((Drops.refl x).next d)
  | cut d σ a i b j ha hb =>
    exact rel_bind (ha h.2.1) fun x x' k => rel_bind (hb h.2.2) fun y y' l =>
      rel_map (Program.run_drops h.1 n _ _ (.cut i j k l)) fun z z' e => e.next d

/-- The weak result has the same names in the same order. -/
theorem weak_plain (n : ℕ) (h : p.Blind) :
    (p.run n).map Sheet.collapse = (p.plain.run n).map Sheet.collapse := by
  have e := run_drops n h
  generalize p.plain.run n = z at e ⊢
  generalize p.run n = z' at e ⊢
  cases e with
  | none => rfl
  | some e => exact congrArg some e.collapse

lemma run_below {n m : ℕ} (h : n ≤ m) (p : Plan) : Below (p.run n) (p.run m) := by
  induction p with
  | proof => exact .refl _
  | cut d σ a i b j ha hb =>
    exact ha.bind fun x => hb.bind fun y => (Program.run_below h _).map _

/-- Z is the result of the plan in LK\*W. -/
def Result (p : Plan) (zs : List Addr) (Z : Annals Γ) : Prop :=
  ∃ n z, p.run n = some z ∧ Stores z.collapse zs Z

theorem Result.iso (h : p.Result zs Y) (k : p.Result zs Z) : Y.toData.Iso Z.toData := by
  obtain ⟨n,z,a,b⟩ := h
  obtain ⟨m,w,c,d⟩ := k
  have e := run_below (le_max_left n m) _ z a
  rw [run_below (le_max_right n m) _ w c] at e
  cases e
  exact b.iso d

/-- Two plans with the same cuts and strategies have the same result in
LK\*W, wherever they remove later duplicates. -/
theorem result_same (h : p.Blind) (e : p.plain = q.plain) : p.Result zs Z ↔ q.Result zs Z := by
  have k : q.Blind := (plain_blind q).mp (e ▸ (plain_blind p).mpr h)
  have same (n : ℕ) : (p.run n).map Sheet.collapse = (q.run n).map Sheet.collapse := by
    rw [weak_plain n h,weak_plain n k,e]
  have go {p q : Plan} (same : ∀ n, (p.run n).map Sheet.collapse = (q.run n).map Sheet.collapse) :
      p.Result zs Z → q.Result zs Z := by
    rintro ⟨n,z,a,b⟩
    have e := same n
    rw [a] at e
    obtain ⟨w,c,d⟩ := Option.map_eq_some_iff.mp e.symm
    exact ⟨n,w,c,d ▸ b⟩
  exact ⟨go same,go fun n => (same n).symm⟩

end Plan

end PWS.LKStar.Units.Structural.Program
