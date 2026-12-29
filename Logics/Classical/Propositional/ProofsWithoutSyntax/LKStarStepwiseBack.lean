import ProofsWithoutSyntax.LKStarStepwiseAlong

/-! # One move of the tree, answered by the strategy

Every admissible graph move is matched, at any stage of a phase. At a
stable tree the graph may open any pending edge. A term with a fixed
bracketing can only open a cut whose two premises are finished, so
that one case has a hypothesis on the present term. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Stepwise

open PWS.LKStar.Formula Graph
open Image hiding hit blanks ends
open Compound Cell
open Gentzen
open Perm (Addr ASeq)
open CutTree (State Diagram Node Touch Linked)
open Elementary (Panel Batch Box Replace Readout Open Nonliteral)
open Gentzen.Schedule (package Models Board Scene update_models)

variable {V E : Type} [Fintype V] {D : Diagram V E} {s t : State D}
  {P Q : V → Schedule.Book} {Γ Δ Ω Ξ : ASeq} {i j : Addr} {A : Formula} {L M : Seq}
  {xs ys : List Addr} {l : Sign E} {x y : Desk E Γ} {g g' : Scope D} {k : Label}
  {c c' : Ctl} {a b : Code} {e : E}

/-! ## Cuts with finished premises -/

/-- The cut e has two leaves as its premises. -/
def Ready (e : E) (x : Term E Γ) : Prop :=
  ∃ (Ξ Γ' Δ' : ASeq) (i j : Addr) (A : Formula) (f : Frame Γ' Δ' Ξ i j A)
    (o : Perm.Incomp Ξ) (p : Paper Γ') (q : Paper Δ') (C : Hole E Ξ Γ),
    x = C.fill (.cut e f o (.leaf p) (.leaf q))

lemma Ready.fill {x : Term E Ξ} (h : Ready e x) (C : Hole E Ξ Γ) : Ready e (C.fill x) := by
  obtain ⟨_,_,_,_,_,_,f,o,p,q,F,rfl⟩ := h
  exact ⟨_,_,_,_,_,_,f,o,p,q,C.comp F,(C.fill_comp F _).symm⟩

/-- A term with a cut has a ready cut. -/
theorem some_ready (x : Term E Γ) (h : ∀ {Δ : ASeq} {xs : List Addr} {L : Seq} (C : Hole E Δ Γ)
    (u : Boundary Δ xs L) (a : Code) (k : LK a L), x ≠ C.fill (.body u a k)) :
    (∃ p, x = .leaf p) ∨ ∃ e, Ready e x := by
  induction x with
  | leaf p => exact .inl ⟨p,rfl⟩
  | body u a k => exact (h .here u a k rfl).elim
  | cut e f o p q i j =>
    right
    rcases i fun C u a k r => h (.left e f o C q) u a k (by rw [Hole.fill,← r]) with
      ⟨p,rfl⟩|⟨d,i⟩
    · rcases j fun C u a k r => h (.right e f o _ C) u a k (by rw [Hole.fill,← r]) with
        ⟨q,rfl⟩|⟨d,j⟩
      · exact ⟨e,_,_,_,_,_,_,f,o,p,q,.here,rfl⟩
      · exact ⟨d,j.fill (.right e f o (.leaf p) .here)⟩
    · exact ⟨d,i.fill (.left e f o .here q)⟩

def Desk.ready (e : E) : Desk E Γ → Prop
  | .rest x => Ready e x
  | .busy .. => True

lemma eqn_left {f : Frame Γ Δ Ω i j A} {o : Perm.Incomp Ω} {p p' : Paper Γ} {q : Term E Δ}
    (C : Hole E Ω Ξ) (h : Related p p') :
    Admit .tau (.rest (C.fill (.cut e f o (.leaf p) q))) (.rest (C.fill (.cut e f o (.leaf p') q)))
    := by
  have t := Turn.eqn (C.comp (.left e f o .here q)) h
  rw [Hole.fill_comp,Hole.fill_comp] at t
  exact ⟨⟨_,t⟩,trivial⟩

lemma eqn_right {f : Frame Γ Δ Ω i j A} {o : Perm.Incomp Ω} {p : Term E Γ} {q q' : Paper Δ}
    (C : Hole E Ω Ξ) (h : Related q q') :
    Admit .tau (.rest (C.fill (.cut e f o p (.leaf q)))) (.rest (C.fill (.cut e f o p (.leaf q'))))
    := by
  have t := Turn.eqn (C.comp (.right e f o p .here)) h
  rw [Hole.fill_comp,Hole.fill_comp] at t
  exact ⟨⟨_,t⟩,trivial⟩

/-! ## Runs of a literal phase -/

/-- Up to the next copy nothing is seen, and the box is unchanged. -/
theorem Cast.unheard {β : Batch} {o : Bool} {r : Finset β.L.Hit} {w : List Label}
    (h : Run Fair w c c') (t : Cast β o xs ys c r) (n : ¬ Nonliteral A) (p : .plug ∉ w) :
    (∀ k ∈ w, (seen A k : Sign E) = .tau) ∧ Cast β o xs ys c' r := by
  induction h with
  | nil => exact ⟨by simp,t⟩
  | @cons k w _ _ _ e _ i =>
    have np : k ≠ .plug := fun h => p (h ▸ List.mem_cons_self ..)
    rcases t.forward e.1 e.2 with ⟨_,t'⟩|⟨h,_⟩
    · obtain ⟨q,t'⟩ := i t' fun m => p (List.mem_cons_of_mem _ m)
      refine ⟨fun d m => ?_,t'⟩
      rcases List.mem_cons.mp m with rfl|m
      · exact t.unseen e.1 n np
      · exact q d m
    · exact (np h).elim

lemma fair_admit {κ : Core E} {C : Hole E κ.Ω Γ} (h : Fair k c c') (f : Fine c κ.L κ.M) :
    ∃ f', Admit (seen κ.A k) (.busy κ C c f) (.busy κ C c' f') :=
  ⟨h.1.fine f,⟨_,.work κ C f (h.1.fine f) h.1⟩,fun _ => h.2⟩

/-! ## A paper for a given node -/

lemma chart_models {n : Node} {l : Rows} {r : Code} (h : View n.X (xs ++ ys) l) (e : n.Γ = Ω)
    (w : Boundary Ω (xs ++ ys) L) (g : Free r L) (t : ctx l = L) (rp : Rep r l) :
    Models n (package (w.print g)) := by
  subst Ω
  exact ⟨_,rfl,(write_paper w g t rp).iso h⟩

lemma cast_models {n : Node} {β : Batch} {o : Bool} {p : Code} {Z : Annals β.Ω}
    (h : Cast β o xs ys (.done p) ∅) (q : β.Ω = Ω) (hz : n.Has Z) (d : β.Draws Z)
    (w : Boundary Ω (xs ++ ys) L) (g : Free p L) : Models n (package (w.print g)) := by
  subst Ω
  obtain ⟨_,_,rfl⟩ := hz
  exact ⟨_,rfl,iso_trans (h.value.2 w g) (Batch.draws_iff.mp d)⟩

/-! ## The reflection theorem -/

theorem reflect_tree (h : Allow l g g') (m : Meets x g) (r : ∀ e, l = .enter e → x.ready e) :
    ∃ y, Follow Admit l x y ∧ Meets y g' := by
  obtain ⟨h,ok⟩ := h
  cases h with
  | @enter s e xs ys me u v =>
    cases m with
    | @rest _ P _ sc =>
      obtain ⟨Ξ,Γ',Δ',i,j,A,f,o,p,q,C,rfl⟩ := r e rfl
      obtain ⟨_,pl,_⟩ := sc.leaves
      obtain ⟨_,pl⟩ := placed_hole C pl
      obtain ⟨rfl,rfl,rfl,_,hp,hq,rfl⟩ := term_at sc.board pl
      have mp : Models (s.side e false) (package p) := hp ▸ sc.board.models _
      have mq : Models (s.side e true) (package q) := hq ▸ sc.board.models _
      rw [models_seq mp] at u
      rw [models_seq mq] at v
      obtain ⟨_,bl⟩ := boundary_of p.proves.2.2 u
      obtain ⟨L,rfl⟩ := boundary_head bl f.first
      obtain ⟨_,br⟩ := boundary_of q.proves.2.2 v
      obtain ⟨M,rfl⟩ := boundary_head br f.second
      obtain ⟨a,ha,ra⟩ := display p bl
      obtain ⟨b,hb,rb⟩ := display q br
      let κ : Core E := ⟨e,Γ',Δ',_,_,_,_,f,o,xs,ys,L,M,bl.print ha.free,br.print hb.free,bl,br,
        boundary_out f o bl br⟩
      have s₁ : Scene s _ ((C.comp (.left e f o .here (.leaf q))).fill (.leaf (bl.print ha.free))) :=
        scene_equation (P:=P) ra (by rw [Hole.fill_comp]; exact sc)
      rw [Hole.fill_comp] at s₁
      have s₂ : Scene s _ ((C.comp (.right e f o (.leaf (bl.print ha.free)) .here)).fill
          (.leaf (br.print hb.free))) :=
        scene_equation rb (by rw [Hole.fill_comp]; exact s₁)
      rw [Hole.fill_comp] at s₂
      refine ⟨_,.move (.head (eqn_left C ra) (.single (eqn_right C rb)))
        ⟨⟨_,.enter κ C ha.free hb.free rfl rfl⟩,fun _ => trivial⟩,?_⟩
      exact .aim (k:=κ) ha.free hb.free s₂ (.refl _) (.refl _)
  | literal si =>
    cases m with
    | @aim _ P κ C a b _ ha hb sc u v =>
      have o := core_at sc
      have ed := o.edge u v
      have si' := si
      rw [← o.i,← o.j,← o.A] at si'
      obtain ⟨w,c,c',ru,q,_,fi,ca⟩ := answer_literal ed.first ed.second κ.left κ.right u v si'
      obtain ⟨f₁,h₁⟩ := lift_run (C:=C) ru (fun k m => by rw [q k m]; exact seen_silent _) ‹_›
      obtain ⟨f₂,h₂⟩ := fair_admit (C:=C) fi f₁
      rw [seen_loud (by rw [o.A]; exact si.literal) (firstMove_loud _ _)] at h₂
      exact ⟨_,.move h₁ h₂,.copies sc si ca⟩
  | compound t =>
    cases m with
    | @aim _ P κ C a b _ ha hb sc u v =>
      have o := core_at sc
      have ed := o.edge u v
      have n : Nonliteral κ.A := by rw [o.A]; cases t; assumption
      rw [← o.i,← o.j,← o.A] at t
      obtain ⟨_,_,p,q,_,z,hp,hq⟩ := ed.rows t
      exact ⟨_,.idle _,.chart sc n z hp hq⟩
  | copy me =>
    cases m with
    | @copies _ P κ C c h o b r sc si ca =>
      have n : ¬ Nonliteral κ.A := by rw [(core_at sc).A]; exact si.literal
      obtain ⟨w,a,a',ru,p,_,fi,ca'⟩ := ca.reach me
      obtain ⟨q,_⟩ := ca.unheard (E:=E) ru n p
      obtain ⟨f₁,h₁⟩ := lift_run (C:=C) ru q h
      obtain ⟨f₂,h₂⟩ := fair_admit (C:=C) fi f₁
      rw [seen_loud n (.inr (.inl rfl))] at h₂
      exact ⟨_,.move h₁ h₂,.copies sc si ca'⟩
  | beat e =>
    cases m with
    | @chart _ P κ C c h a U W sc n z hp hq =>
      obtain ⟨_,_,_,t,z'⟩ := reflect e z ok
      obtain ⟨_,t⟩ := lift_answer (C:=C) n t h
      exact ⟨_,t,.chart sc n z' hp hq⟩
  | @leave _ t _ _ re ro =>
    cases m with
    | @chart _ P κ C c h a U W sc n z hp hq =>
      have o := core_at sc
      cases ro with
      | compound vi =>
        obtain ⟨r,rfl,rp,u,v⟩ := z.val
        cases h with
        | done w =>
          exact ⟨_,.move .refl ⟨⟨_,.leave κ C (.done w) w⟩,trivial⟩,
            .rest (scene_return sc re _ (chart_models vi (re.target.trans o.out.symm) κ.out w
              (by rw [ctx_app,u.types,v.types,hp,hq]) rp))⟩
    | @copies _ P κ C c h o' b r sc si ca =>
      have o := core_at sc
      have n : ¬ Nonliteral κ.A := by rw [o.A]; exact si.literal
      cases ro with
      | literal hz d =>
        obtain ⟨w,p,np,ru,ca'⟩ := ca.settle
        obtain ⟨q,_⟩ := ca.unheard (E:=E) ru n np
        obtain ⟨f₁,h₁⟩ := lift_run (C:=C) ru q h
        have w' : Free p (κ.L ++ κ.M) := by cases f₁; assumption
        exact ⟨_,.move h₁ ⟨⟨_,.leave κ C f₁ w'⟩,trivial⟩,.rest (scene_return sc re _
          (cast_models ca' (si.out.trans o.out.symm) hz d κ.out w'))⟩

end PWS.LKStar.Stepwise
