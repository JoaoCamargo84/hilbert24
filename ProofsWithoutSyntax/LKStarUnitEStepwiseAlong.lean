import ProofsWithoutSyntax.LKStarUnitEStepwiseMeet

/-! # One move of the strategy, answered by the tree

Every admissible move of a related pair is matched. The answer keeps
the edge, the operands and all other components until the phase ends. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Stepwise

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Gentzen (Shuffle)
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK Signing Drop Plain)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Compound Cell
open PWS.LKStar.Units.Structural.Gentzen
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)
open PWS.LKStar.Units.Structural.CutTree (State Diagram Node)
open PWS.LKStar.CutTree (Touch Linked)
open PWS.LKStar.Units.Structural.Elementary (Panel Batch Box Replace Readout Open Nonliteral)
open PWS.LKStar.Units.Structural.Gentzen.Schedule (package Models Board Scene update_models)

variable {V E : Type} [Fintype V] {D : Diagram V E} {s t : State D}
  {P Q : V → Schedule.Book} {Γ Δ Ω Ξ : ASeq} {i j : Addr} {A : Formula} {L M : Seq}
  {xs ys : List Addr} {l : Sign E} {x y : Desk E Γ} {g g' : Scope D} {k : Label}
  {c c' : Ctl} {a b : Code} {e : E}

/-! ## The labels of a literal phase -/

lemma Trail.calm {ι κ μ : Type} [Fintype ι] {R : Stock ι κ μ} {I : Row ι} {S T : Multiset ι}
    (h : Go k c c') (t : Trail R c I S T) : k ≠ .drop ∧ ∀ o, k ≠ .take o := by
  induction h generalizing I S T with
  | exposeL | exposeR | dropL | dropR | left | right | underTurn | underWait | underSeal
    | fireL | fireR => cases t
  | underEx _ i | underWk _ i | underPar _ i | underCtr _ i | mixL _ i | mixR _ i
    | tensorL _ i | tensorR _ i => cases t; exact i ‹_›
  | _ => exact ⟨by simp,by simp⟩

lemma Cast.calm {β : Batch} {o : Bool} {r : Finset β.L.Hit} (h : Go k c c')
    (t : Cast β o xs ys c r) : k ≠ .drop ∧ ∀ o, k ≠ .take o := by
  cases t with
  | straight _ _ t => exact t.calm h
  | done | shut => cases h
  | turned _ _ _ _ t =>
    cases h with
    | closeTurn => exact ⟨by simp,by simp⟩
    | underTurn h => exact t.calm h

/-- After the start only the copies are seen. -/
lemma Cast.unseen {β : Batch} {o : Bool} {r : Finset β.L.Hit} (h : Go k c c')
    (t : Cast β o xs ys c r) (n : ¬ Nonliteral A) (p : k ≠ .plug) :
    (seen A k : Sign E) = .tau := by
  obtain ⟨d,q⟩ := t.calm h
  cases A with
  | lit a s =>
    refine ite_eq_right ?_
    rintro (o|o|⟨_,o⟩)
    exacts [d o,p o,q _ o]
  | _ => exact (n (by intro _ _ h; cases h)).elim

lemma seen_loud (n : ¬ Nonliteral A) (p : k = .drop ∨ k = .plug ∨ ∃ o, k = .take o) :
    (seen A k : Sign E) = .work k := by
  cases A with
  | lit a s => exact ite_eq_left p
  | _ => exact (n (by intro _ _ h; cases h)).elim

lemma firstMove_loud (β : Batch) (o : Bool) : firstMove β o = .drop ∨ firstMove β o = .plug ∨
    ∃ o', firstMove β o = .take o' := by
  unfold firstMove
  split
  · exact .inl rfl
  · exact .inr (.inr ⟨_,rfl⟩)

lemma seen_silent (A : Formula) : (seen A .silent : Sign E) = .tau := by
  cases A <;> simp [seen,loud]

/-! ## Installing a finished body -/

lemma models_of {n : Node} {r : Paper Ω} (e : n.Γ = Ω)
    (h : ∀ X : Annals Ω, n.Has X → r.cp.toData.Iso X.toData) : Models n (package r) := by
  subst Ω
  exact ⟨r,rfl,h _ n.own⟩

/-! ## The end of a phase -/

lemma Shows.change {r r' : Paper Ω} {U : Annals Δ} (h : Shows r U) (e : Related r r') :
    Shows r' U := by
  obtain ⟨_,_,rfl,_⟩ := id h
  exact shows_iff.mpr (iso_trans (iso_symm (related_iff.mp e)) (shows_iff.mp h))

/-- A merge of truth axioms removes one vertex of the present graph. -/
lemma Shows.merge {r r' : Paper Ω} {U : Annals Δ} (h : Shows r U) (e : Merge r r') :
    ∃ Z : Annals Δ, Drop U Z ∧ Shows r' Z := by
  obtain ⟨_,_,rfl,_⟩ := id h
  exact ⟨r'.cp,(merge_iff.mp e).source (shows_iff.mp h),shows_iff.mpr (iso_refl _)⟩

lemma Shows.plain {r : Paper Ω} {U : Annals Δ} (h : Shows r U) (e : Strict r) : Plain U := by
  obtain ⟨_,_,rfl,_⟩ := id h
  exact e.plain.map (shows_iff.mp h)

/-- The state with the present graph on the merged component. -/
theorem install_shows (m : e ∈ s.todo) {r : Paper Ω} {U : Annals (D.merged s.todo e)}
    (h : Shows r U) :
    ∃ t, Replace s e t ∧ (t.side e false).Has U ∧ Models (t.side e false) (package r) := by
  have j : JoinOK U := by
    obtain ⟨_,_,rfl,_⟩ := id h
    exact PWS.LKStar.Units.Image.joinOK_of_iso (shows_iff.mp h) r.joins
  let n : Node := ⟨_,U,s.merged_target m,j⟩
  refine ⟨s.install e n rfl,⟨rfl,fun _ h => ite_eq_right h⟩,?_⟩
  rw [s.installed]
  refine ⟨⟨_,_,rfl⟩,?_⟩
  obtain ⟨_,_,o,_⟩ := id h
  subst o
  exact ⟨r,rfl,shows_iff.mp h⟩

lemma cast_shows {β : Batch} {o : Bool} {r : Finset β.L.Hit} {p : Code}
    (h : Cast β o xs ys (.done p) r) (q : β.Ω = Ω) (w : Boundary Ω (xs ++ ys) L)
    (g : Free p L) (e : Ω = Δ) :
    ∃ U : Annals Δ, Readout (.copies β r) U ∧ Shows (w.print g) U := by
  subst e
  subst q
  obtain ⟨rfl,i⟩ := h.value
  exact ⟨_,.literal (Batch.draws_iff.mpr (iso_symm (i w g))),shows_iff.mpr (iso_refl _)⟩

lemma chart_shows {p q : Rows} {r : Code} (h : Rep r (p ++ q)) (w : Boundary Ω (xs ++ ys) L)
    (g : Free r L) (e : ctx (p ++ q) = L) (o : Ω = Δ) :
    ∃ U : Annals Δ, Readout (.chart xs ys (.val p q)) U ∧ Shows (w.print g) U := by
  subst o
  exact ⟨_,.compound (write_paper w g e h),shows_iff.mpr (iso_refl _)⟩

/-! ## The forward theorem -/

/-- The strategy moves and the graph answers with a move of the same
name after silent moves, or does nothing if the move is not visible. -/
theorem forward_tree {wl : Bool} (h : Admit wl l x y) (m : Meets x g) :
    ∃ g', Follow (Allow wl) l g g' ∧ Meets y g' := by
  obtain ⟨⟨f,h⟩,ok⟩ := h
  cases h with
  | eqn C e =>
    cases m with
    | rest a => exact ⟨_,.idle _,.rest (scene_equation e a)⟩
  | enter κ C ha hb p q =>
    cases m with
    | rest a =>
      have o := core_at a
      exact ⟨_,.move .refl ⟨.enter o.mem o.enumL o.enumR,trivial⟩,
        .aim ha hb a (by rw [p]; exact .refl _) (by rw [q]; exact .refl _)⟩
  | @work κ C k _ c' h h' go =>
    cases m with
    | @aim _ P _ _ a b _ ha hb sc u v =>
      have o := core_at sc
      have ed := o.edge u v
      by_cases w : k = .silent
      · subst w
        rw [seen_silent]
        cases go with
        | exposeL e =>
          have ed := ed.changeL e
          exact ⟨_,.idle _,.aim ed.ha ed.hb sc ed.left ed.right⟩
        | exposeR e =>
          have ed := ed.changeR e
          exact ⟨_,.idle _,.aim ed.ha ed.hb sc ed.left ed.right⟩
      by_cases n : Nonliteral κ.A
      · obtain ⟨R,t⟩ := ed.chart n
        obtain ⟨_,_,p,q,_,z,hp,hq⟩ := ed.rows t
        obtain ⟨_,b',t',z'⟩ := forward go z
        rw [o.i,o.j,o.A] at t
        rw [seen_plain n]
        cases t' with
        | idle => exact (w rfl).elim
        | move q' e =>
          exact ⟨_,.move (.head (show Allow _ _ _ _ from ⟨.compound t,z.lively⟩) (lift_beats q' z))
            ⟨.beat e,z'.lively⟩,.chart sc n z' hp hq⟩
      · obtain ⟨d,β,si,fi,ca⟩ := open_literal ed.frame ed.first ed.second κ.left κ.right n u v go w
        rw [o.i,o.j,o.A] at si
        rw [seen_loud n (fi ▸ firstMove_loud β d),← fi]
        exact ⟨_,.move .refl ⟨.literal si,trivial⟩,.copies sc si ca⟩
    | @chart _ P _ _ _ _ a U W sc n z hp hq =>
      obtain ⟨_,b,t,z'⟩ := forward go z
      rw [seen_plain n]
      cases t with
      | idle => exact ⟨_,.idle _,.chart sc n z' hp hq⟩
      | move q e =>
        exact ⟨_,.move (lift_beats q z) ⟨.beat e,z'.lively⟩,.chart sc n z' hp hq⟩
    | copies sc si ca =>
      have n : ¬ Nonliteral κ.A := by rw [(core_at sc).A]; exact si.literal
      rcases ca.forward go (ok n) with ⟨p,ca'⟩|⟨p,i,m,ca'⟩
      · rw [ca.unseen go n p]
        exact ⟨_,.idle _,.copies sc si ca'⟩
      · rw [seen_loud n (.inr (.inl p)),p]
        exact ⟨_,.move .refl ⟨.copy m,trivial⟩,.copies sc si ca'⟩
  | @read κ C r h w =>
    cases m with
    | chart sc n z hp hq =>
      have o := core_at sc
      obtain ⟨_,p,q,_,qu,rp,u,v⟩ := exit_left z
      have e : ctx (p ++ q) = κ.L ++ κ.M := by rw [ctx_app,u.types,v.types,hp,hq]
      obtain ⟨U,ro,sh⟩ := chart_shows rp κ.out w e o.out
      exact ⟨_,.move (lift_beats qu z) ⟨.read ro,trivial⟩,.settle sc sh⟩
    | copies sc si ca =>
      have o := core_at sc
      obtain ⟨U,ro,sh⟩ := cast_shows ca (si.out.trans o.out.symm) κ.out w o.out
      exact ⟨_,.move .refl ⟨.read ro,trivial⟩,.settle sc sh⟩
  | tidy κ C e =>
    cases m with
    | settle sc sh => exact ⟨_,.idle _,.settle sc (sh.change e)⟩
  | merge κ C u a b g t =>
    cases m with
    | settle sc sh =>
      obtain ⟨Z,d,sh⟩ := sh.merge ⟨_,_,_,_,u,a,b,.refl _,t,.refl _⟩
      exact ⟨_,.move .refl ⟨.merge g d,trivial⟩,.settle sc sh⟩
  | leave κ C g =>
    cases m with
    | settle sc sh =>
      obtain ⟨t,re,ha,mo⟩ := install_shows (core_at sc).mem sh
      exact ⟨_,.move .refl ⟨.leave (fun h => sh.plain (g h)) re ha,trivial⟩,
        .rest (scene_return sc re _ mo)⟩

end PWS.LKStar.Units.Structural.Stepwise
