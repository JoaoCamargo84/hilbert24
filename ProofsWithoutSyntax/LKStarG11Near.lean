import ProofsWithoutSyntax.LKStarG11Turn

/-! # Equality beside a weakened conjunction

`Near E F p q`: the kept rules join `p` and `q` once a weakened conjunction `E ∧ F` stands beside
them. It is a congruence for contexts without Mix. The exchange of two dead axioms is `swap`
between two uses of `drop`. Marks can be pushed to the axioms, which makes two marks commute and a
double mark equal to one. So every step of the family of 43 schemes becomes a `Near` pair. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Marked.Small

open PWS.LKStar.Formula PWS.LKStar.Perm PWS.LKStar.MixFree
open PWS.LKStar.Weak.Marked.Free

variable {Γ : ASeq} {p q t u v : MPT} {x y z w a b : Addr} {A B C D E F : Formula} {r : URule}
  {n m : ℕ} {f g : Addr → Prop}

def Near (E F : Formula) (p q : MPT) : Prop :=
  p.concl = q.concl ∧ (p.WF ↔ q.WF) ∧
    ∀ w, MGood (.wk w (.conj E F) p) → Walk (.wk w (.conj E F) p) (.wk w (.conj E F) q)

namespace Near

lemma refl (p : MPT) : Near E F p p := ⟨rfl,Iff.rfl,fun _ _ => Walk.refl _⟩
lemma symm (e : Near E F p q) : Near E F q p :=
  ⟨e.1.symm,e.2.1.symm,fun w h =>
    (e.2.2 w ((plug_good (.wk w (.conj E F) .hole) e.1 e.2.1).mpr h)).symm⟩
lemma trans (e : Near E F p q) (d : Near E F q t) : Near E F p t :=
  ⟨e.1.trans d.1,e.2.1.trans d.2.1,fun w h => (e.2.2 w h).trans (d.2.2 w ((e.2.2 w h).good h))⟩

lemma good (e : Near E F p q) (h : MGood p) : MGood q :=
  (plug_good .hole e.1 e.2.1).mp h

lemma walk (e : Walk p q) : Near E F p q :=
  ⟨e.concl,e.old.structural.1,fun _ _ => e.wk⟩

lemma route (e : Route p q) (h : MGood p) : Near E F p q := walk (e h)

lemma wk (e : Near E F p q) : Near E F (.wk x A p) (.wk x A q) := by
  have s := plug_wf (.wk x A .hole) e.1 e.2.1
  have c := plug_concl (.wk x A .hole) e.1
  refine ⟨c,s,fun w h => ?_⟩
  have h' := (plug_good (.wk w (.conj E F) .hole) c s).mp h
  have a := Walk.rule .ww h
  exact a.trans ((e.2.2 w (a.good h).wk).wk.trans (Walk.rule .ww h').symm)

lemma mark (e : Near E F p q) : Near E F (.mark x p) (.mark x q) := by
  have s := plug_wf (.mark x .hole) e.1 e.2.1
  have c := plug_concl (.mark x .hole) e.1
  refine ⟨c,s,fun w h => ?_⟩
  have h' := (plug_good (.wk w (.conj E F) .hole) c s).mp h
  have n : w ≠ x := (h.apart x h.wk.1.2).ne
  have a := Route.intoMark n h
  exact a.trans ((e.2.2 w (a.good h).mark).mark.trans (Route.intoMark n h').symm)

lemma un (e : Near E F p q) : Near E F (.un r x p) (.un r x q) := by
  have s := plug_wf (.un r x .hole) e.1 e.2.1
  have c := plug_concl (.un r x .hole) e.1
  refine ⟨c,s,fun w h => ?_⟩
  have h' := (plug_good (.wk w (.conj E F) .hole) c s).mp h
  have n := h.apart x h.wk.un_seq
  have a := Route.intoUn n h
  exact a.trans ((e.2.2 w (a.good h).un).un.trans (Route.intoUn n h').symm)

lemma andL (e : Near E F p q) : Near E F (.and x p t) (.and x q t) := by
  have s := plug_wf (.andL x .hole t) e.1 e.2.1
  have c := plug_concl (.andL x .hole t) e.1
  refine ⟨c,s,fun w h => ?_⟩
  have h' := (plug_good (.wk w (.conj E F) .hole) c s).mp h
  have n := h.apart x h.wk.and_self
  have a := Route.intoL n h
  exact a.trans ((e.2.2 w (a.good h).and.1).andL.trans (Route.intoL n h').symm)

lemma andR (e : Near E F p q) : Near E F (.and x t p) (.and x t q) := by
  have s := plug_wf (.andR x t .hole) e.1 e.2.1
  have c := plug_concl (.andR x t .hole) e.1
  refine ⟨c,s,fun w h => ?_⟩
  have h' := (plug_good (.wk w (.conj E F) .hole) c s).mp h
  have n := h.apart x h.wk.and_self
  have a := Route.intoR n h
  exact a.trans ((e.2.2 w (a.good h).and.2).andR.trans (Route.intoR n h').symm)

lemma ctx (C : Context) (m : mMixes (C.plug p) = 0) (e : Near E F p q) :
    Near E F (C.plug p) (C.plug q) := by
  induction C with
  | hole => exact e
  | wk x A C i => exact (i m).wk
  | un r x C i => exact (i m).un
  | mark x C i => exact (i m).mark
  | andL x C t i => exact (i (Nat.add_eq_zero_iff.mp m).1).andL
  | andR x t C i => exact (i (Nat.add_eq_zero_iff.mp m).2).andR
  | mixL => simp [Context.plug,mMixes] at m
  | mixR => simp [Context.plug,mMixes] at m

end Near

/-! ## Exchange of dead axioms -/

lemma plain_dax : Plain (dax x y n) := ⟨trivial,rfl⟩

theorem near_exch (h : MGood (.wk a (.lit m false) (.wk b (.lit m true) (dax x y n)))) :
    Near E F (.wk a (.lit m false) (.wk b (.lit m true) (dax x y n)))
      (.wk x (.lit n false) (.wk y (.lit n true) (dax a b m))) := by
  have l := (FRule.law .exch) h
  refine ⟨l.2.1.symm,iff_of_true h.1 l.1,fun w g => ?_⟩
  have e := Route.undrop g
  have g₁ := e.good g
  have d := swap plain_dax plain_dax g₁
  exact e.trans (d.trans (Walk.rule .drop (d.good g₁)))

/-! ## A mark on a dead axiom -/

/-- The dead axiom with weakened copies of both literals. -/
def growD (a b : Addr) (n : ℕ) : MPT :=
  .un .ctr a (.un .ctr b (.wk (2::a) (.lit n false) (.wk (2::b) (.lit n true)
    (dax (3::a) (3::b) n))))

lemma ax_of_dax (h : MGood (dax a b n)) : MGood (.ax a b n) := h.mark

lemma growD_good (h : MGood (dax a b n)) : MGood (growD a b n) := by
  have g := grow_good h.mark
  refine (plug_good (.un .ctr a (.un .ctr b (.wk (2::a) (.lit n false)
    (.wk (2::b) (.lit n true) .hole)))) (p := .ax (3::a) (3::b) n) (q := dax (3::a) (3::b) n)
    rfl ?_).mp g
  have k := g.un.un.wk.wk.1
  exact iff_of_true k ⟨k,by simp [MPT.concl,axOp]⟩

lemma walk_growD (h : MGood (dax a b n)) : Walk (growD a b n) (dax a b n) := by
  have g := growD_good h
  have ab : a ≠ b := h.1.1
  have ia : Indep a b := roots_indep h.2 (by simp [dax,MPT.concl,axOp])
    (by simp [dax,MPT.concl,axOp,ab.symm]) ab
  have e₁ := (Walk.rule .ww g.un.un).un (r := .ctr) (x := b)
  have g₁ := e₁.good g.un
  have e₂ := Route.o2 (.inl ⟨rfl,rfl⟩) g₁
  have r₂ : (MPT.wk (2::a) (.lit n false) (dax (3::a) (3::b) n)).readdress (dropCopy b 3) =
      .wk (2::a) (.lit n false) (dax (3::a) b n) := by
    simp [MPT.readdress,dax,show dropCopy b 3 (3::b) = b from drop_append b 3 [],
      drop_out (deeperR ia.symm 2).1,drop_out (deeperR ia.symm 3).1]
  rw [r₂] at e₂
  have e₃ := (e₁.trans e₂).un (r := .ctr) (x := a)
  have g₃ := e₃.good g
  have e₄ := Route.o2 (.inl ⟨rfl,rfl⟩) g₃
  have r₄ : (dax (3::a) b n).readdress (dropCopy a 3) = dax a b n := by
    simp [MPT.readdress,dax,show dropCopy a 3 (3::a) = a from drop_append a 3 [],drop_out ia.1]
  rw [r₄] at e₄
  exact e₃.trans e₄

/-- Two copies of the literals beside each other absorb marks on both. -/
lemma absorb_marks {c d c' d' : Addr}
    (h : MGood (.wk c (.lit n false) (.wk d (.lit n true) (dax c' d' n)))) :
    (∀ z, z = c ∨ z = c' ∨ z = d ∨ z = d' →
      MGood (.mark z (.wk c (.lit n false) (.wk d (.lit n true) (dax c' d' n)))) →
      Near E F (.mark z (.wk c (.lit n false) (.wk d (.lit n true) (dax c' d' n))))
        (.wk c (.lit n false) (.wk d (.lit n true) (dax c' d' n)))) := by
  intro z k g
  have ex := near_exch (E := E) (F := F) h
  have h' := ex.good h
  have cd : ∀ {c d : Addr} {s : MPT}, MGood (.wk c (.lit n false) (.wk d (.lit n true) s)) →
      Near E F (.mark c (.wk c (.lit n false) (.wk d (.lit n true) s)))
        (.wk c (.lit n false) (.wk d (.lit n true) s)) ∧
      Near E F (.mark d (.wk c (.lit n false) (.wk d (.lit n true) s)))
        (.wk c (.lit n false) (.wk d (.lit n true) s)) := by
    intro c d s h
    have w := Walk.rule .ww h
    have k := w.good h
    refine ⟨Near.route (Route.rule .m3) ⟨⟨h.1,by simp [MPT.concl,addRoot]⟩,h.2⟩,?_⟩
    have m := Near.route (E := E) (F := F) (Route.rule .m3)
      (show MGood (.mark d (.wk d (.lit n true) (.wk c (.lit n false) s))) from
        ⟨⟨k.1,by simp [MPT.concl,addRoot]⟩,k.2⟩)
    exact (Near.walk w).mark.trans (m.trans (Near.walk w).symm)
  rcases k with rfl | rfl | rfl | rfl
  · exact (cd h).1
  · exact ex.mark.trans ((cd h').1.trans ex.symm)
  · exact (cd h).2
  · exact ex.mark.trans ((cd h').2.trans ex.symm)

lemma near_idem_leaf (k : y = a ∨ y = b) (h : MGood (.mark y (dax a b n))) :
    Near E F (.mark y (dax a b n)) (dax a b n) := by
  have g := growD_good h.mark
  have e : Near E F (dax a b n) (growD a b n) := (Near.walk (walk_growD h.mark)).symm
  have ab : a ≠ b := h.mark.1.1
  have ia : Indep a b := roots_indep h.mark.2 (by simp [dax,MPT.concl,axOp])
    (by simp [dax,MPT.concl,axOp,ab.symm]) ab
  have s := e.mark (x := y)
  have gs := s.good h
  -- a mark on any copy disappears
  have core := g.un.un
  have cc : ∀ z, z = 2::a ∨ z = 3::a ∨ z = 2::b ∨ z = 3::b →
      (MPT.wk (2::a) (.lit n false) (.wk (2::b) (.lit n true) (dax (3::a) (3::b) n))).concl z ≠ none := by
    rintro z (rfl | rfl | rfl | rfl) <;>
      simp [dax,MPT.concl,axOp,addRoot,(ia.cons_ne_cons _ _).symm,ia.cons_ne_cons]
  have one : ∀ z, z = 2::a ∨ z = 3::a ∨ z = 2::b ∨ z = 3::b → Near E F
      (.mark z (.wk (2::a) (.lit n false) (.wk (2::b) (.lit n true) (dax (3::a) (3::b) n))))
      (.wk (2::a) (.lit n false) (.wk (2::b) (.lit n true) (dax (3::a) (3::b) n))) :=
    fun z k => absorb_marks core z k ⟨⟨core.1,cc z k⟩,core.2⟩
  refine s.trans (Near.trans ?_ e.symm)
  rcases k with rfl | rfl
  · have w₁ := Near.route (E := E) (F := F) (Route.rule (.m2un (.inr rfl))) gs
    have g₁ := w₁.good gs
    have w₂ : Near E F (.mark (3::y) (.un .ctr b (.wk (2::y) (.lit n false)
        (.wk (2::b) (.lit n true) (dax (3::y) (3::b) n)))))
        (.un .ctr b (.wk (2::y) (.lit n false) (.wk (2::b) (.lit n true)
          (dax (3::y) (3::b) n)))) :=
      (Near.route (Route.m2side (ia.cons_ne 3)) g₁.un.mark).trans (one _ (.inr (.inl rfl))).un
    have g₂ := (w₂.mark (x := 2::y)).good g₁.un
    have w₃ := (Near.route (E := E) (F := F) (Route.m2side (ia.cons_ne 2)) g₂).trans
      (one _ (.inl rfl)).un
    exact w₁.trans ((w₂.mark.trans w₃).un)
  · have w₁ := Near.route (E := E) (F := F) (Route.m2side ia.ne.symm) gs
    have g₁ := w₁.good gs
    have w₂ := Near.route (E := E) (F := F) (Route.rule (.m2un (.inr rfl))) g₁.un
    exact w₁.trans (w₂.trans
      ((one _ (.inr (.inr (.inr rfl)))).mark.trans (one _ (.inr (.inr (.inl rfl))))).un).un

/-! ## Pushing marks to the axioms -/

/-- Marks occur only on axioms, on the first literal. -/
inductive Nrm : MPT → Prop where
  | ax {a b : Addr} {n : ℕ} : Nrm (.ax a b n)
  | dax {a b : Addr} {n : ℕ} : Nrm (dax a b n)
  | wk {x : Addr} {A : Formula} {p : MPT} : Nrm p → Nrm (.wk x A p)
  | un {r : URule} {x : Addr} {p : MPT} : Nrm p → Nrm (.un r x p)
  | and {x : Addr} {p q : MPT} : Nrm p → Nrm q → Nrm (.and x p q)

/-- Mark the axioms with a leg in `f`. -/
def kill (f : Addr → Prop) : MPT → MPT
  | .ax a b n => if f a ∨ f b then dax a b n else .ax a b n
  | .star => .star
  | .mark x p => .mark x p
  | .wk x A p => .wk x A (kill f p)
  | .un r x p => .un r x (kill f p)
  | .and x p q => .and x (kill f p) (kill f q)
  | .mix p q => .mix (kill f p) (kill f q)

lemma kill_dax : kill f (dax a b n) = dax a b n := rfl

lemma Nrm.kill (k : Nrm p) : Nrm (kill f p) := by
  induction k with
  | ax => simp only [Small.kill]; split_ifs; exacts [.dax,.ax]
  | dax => exact .dax
  | wk _ i => exact .wk i
  | un _ i => exact .un i
  | and _ _ i j => exact .and i j

lemma kill_kill (k : Nrm p) : kill f (kill g p) = kill (fun z => f z ∨ g z) p := by
  induction k with
  | @ax a b n =>
    by_cases c : g a ∨ g b
    · rw [show kill g (.ax a b n) = dax a b n from ite_eq_left c,kill_dax]
      exact (ite_eq_left (by tauto)).symm
    · rw [show kill g (.ax a b n) = .ax a b n from ite_eq_right c]
      simp only [kill]
      by_cases d : f a ∨ f b
      · rw [ite_eq_left d,ite_eq_left (by tauto)]
      · rw [ite_eq_right d,ite_eq_right (by tauto)]
  | dax => rfl
  | wk _ i | un _ i => simp only [kill,i]
  | and _ _ i j => simp only [kill,i,j]

/-- Only the addresses of the axioms matter. -/
lemma kill_congr (h : ∀ z, p.Occurs z → (f z ↔ g z)) : kill f p = kill g p := by
  induction p with
  | ax a b n =>
    have ha := h a (by simp [MPT.Occurs])
    have hb := h b (by simp [MPT.Occurs])
    simp only [kill,ha,hb]
  | star | mark => rfl
  | wk x A p i | un r x p i =>
    simp only [kill]; rw [i fun z k => h z (by simp [MPT.Occurs,k])]
  | and x p q i j =>
    simp only [kill]
    rw [i fun z k => h z (by simp [MPT.Occurs,k]),j fun z k => h z (by simp [MPT.Occurs,k])]
  | mix p q i j =>
    simp only [kill]
    rw [i fun z k => h z (by simp [MPT.Occurs,k]),j fun z k => h z (by simp [MPT.Occurs,k])]

lemma kill_none (k : Nrm p) (h : ∀ z, p.Occurs z → ¬ f z) : kill f p = p := by
  rw [kill_congr (g := fun _ => False) (fun z k => by simp [h z k])]
  clear h
  induction k with
  | ax => simp [kill]
  | dax => rfl
  | wk _ i | un _ i => simp only [kill,i]
  | and _ _ i j => simp only [kill,i,j]

/-- An occurrence above `y` is above a root comparable with `y`. -/
lemma not_above (h : MGood p) (d : ∀ z, p.concl z ≠ none → Indep y z) (o : p.Occurs z) :
    ¬ y <:+ z := by
  intro s
  obtain ⟨c,hc,e⟩ := MPT.exists_root h.1 o
  rcases List.suffix_or_suffix_of_suffix s e with k | k
  · exact (d c hc).1 k
  · exact (d c hc).2 k

/-- The roots of a premise above `x` are the inputs. -/
lemma above_inputs (h : MGood (.un r x p)) (o : p.Occurs z) :
    x <:+ z ↔ ∃ i ∈ Inputs r x, i <:+ z := by
  constructor
  · intro s
    obtain ⟨c,hc,e⟩ := MPT.exists_root h.un.1 o
    by_cases m : c ∈ Inputs r x
    · exact ⟨c,m,e⟩
    exfalso
    have n : c ≠ x := by rintro rfl; exact hc h.1.2.2
    have k : (MPT.un r x p).concl c ≠ none := by
      simpa only [MPT.concl,unOp_of_ne _ _ n m] using hc
    have d := roots_indep h.2 h.un_seq k n.symm
    rcases List.suffix_or_suffix_of_suffix s e with i | i
    · exact d.1 i
    · exact d.2 i
  · rintro ⟨i,m,e⟩
    obtain ⟨d,-,rfl⟩ := List.mem_map.mp m
    exact (List.suffix_cons d x).trans e

lemma marks_near (l : List Addr) (k : Nrm p) (h : MGood (marks l p))
    (push : ∀ y {p : MPT}, Nrm p → mMixes p = m → MGood (.mark y p) →
      p.concl = q.concl → Near E F (.mark y p) (kill (y <:+ ·) p))
    (e : p.concl = q.concl) (c : mMixes p = m) (km : ∀ (f : Addr → Prop), mMixes (kill f p) = m) :
    Near E F (marks l p) (kill (fun z => ∃ i ∈ l, i <:+ z) p) := by
  induction l with
  | nil => rw [kill_none k (by simp)]; exact .refl _
  | cons i l ih =>
    have a := ih h.mark
    have b := (a.mark (x := i)).good h
    have s := push i k.kill (km _) b (a.1.symm.trans (by
      clear * - e
      induction l with
      | nil => exact e
      | cons _ _ i => exact i))
    refine a.mark.trans (s.trans ?_)
    rw [kill_kill k]
    rw [kill_congr (g := fun z => ∃ j ∈ i::l, j <:+ z) (fun z _ => by simp)]
    exact .refl _

end PWS.LKStar.Weak.Marked.Small
