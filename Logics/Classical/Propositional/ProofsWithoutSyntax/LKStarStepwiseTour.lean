import ProofsWithoutSyntax.LKStarStepwiseTrek

/-! # Finite runs on both sides

The one-move theorems are applied along runs. A run of the graph also
needs an assembly that supports its order. This is a property of the
bracketing and it does not depend on the proofs at the leaves. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Stepwise

open PWS.LKStar.Formula Graph
open Image hiding hit blanks ends
open Compound Cell
open Gentzen
open Perm (Addr ASeq)
open CutTree (State Diagram Node Touch Linked)
open Elementary (Panel Batch Box Replace Readout Open Nonliteral Inside Move)
open Gentzen.Schedule (package Models Board Scene Act Program pending update_models)

variable {V E : Type} [Fintype V] {D : Diagram V E} {s t : State D}
  {Γ Δ Ω Ξ : ASeq} {i j : Addr} {A : Formula} {L M : Seq} {e : E}
  {xs ys : List Addr} {l : Sign E} {u v : List (Sign E)} {c c' : Ctl} {a b r : Code}
  {w : List Label} {es fs : List E} {x y z x' y' z' : Term E Γ} {d d' : Desk E Γ}
  {g g' : Scope D}

/-! ## Forward along a run -/

theorem forward_trek (h : Trek Admit u d d') (m : Meets d g) :
    ∃ v g', Trek Allow v g g' ∧ audible v = audible u ∧ Meets d' g' := by
  induction h generalizing g with
  | nil => exact ⟨[],g,.nil _,rfl,m⟩
  | cons e _ i =>
    obtain ⟨_,t,m⟩ := forward_tree e m
    obtain ⟨v,p,q⟩ := t.trek
    obtain ⟨v',_,p',q',m⟩ := i m
    exact ⟨v ++ v',_,p.trans p',by rw [audible_app,q,q',← audible_cons],m⟩

/-! ## Programs of G8e as runs -/

omit [Fintype V] in
lemma lift_fair {κ : Core E} {C : Hole E κ.Ω Γ} (h : Run Fair w c c') (f : Fine c κ.L κ.M) :
    ∃ f' u, Trek Admit u (.busy κ C c f) (.busy κ C c' f') ∧ entered u = [] := by
  induction h with
  | nil => exact ⟨f,[],.nil _,rfl⟩
  | cons e _ i =>
    obtain ⟨f₁,h⟩ := fair_admit (C:=C) e f
    obtain ⟨f₂,u,p,q⟩ := i f₁
    exact ⟨f₂,_,.cons h p,by rw [entered_seen,q]⟩

theorem trek_of_act (h : Act e x y) :
    ∃ u, Trek Admit u (.rest x) (.rest y) ∧ entered u = [e] := by
  obtain ⟨Ξ,_,_,_,_,A,f,o,p,q,r,C,rfl,rfl,el⟩ := act_hole h
  obtain ⟨xs,ys,L,M,a,b,c,bl,br,bo,ha,hb,hc,rp,rq,s,rr⟩ := el
  let κ : Core E := ⟨e,_,_,_,_,_,_,f,o,xs,ys,L,M,bl.print ha.free,br.print hb.free,bl,br,bo⟩
  obtain ⟨w,r',g,k⟩ := run_of_solve ha.free hb.free s
  obtain ⟨f',u,t,n⟩ := lift_fair (κ:=κ) (C:=C) g (.cut ha.free hb.free)
  have t₁ : Admit (Γ:=Γ) (.enter e) (.rest (C.fill κ.term))
      (.busy κ C (.cut A L M a b) (.cut ha.free hb.free)) :=
    ⟨⟨_,.enter κ C ha.free hb.free rfl rfl⟩,fun _ => trivial⟩
  have t₂ : Admit (Γ:=Γ) (.leave e) (.busy κ C (.done r') f')
      (.rest (C.fill (.leaf (bo.print k.src)))) :=
    ⟨⟨_,.leave κ C f' k.src⟩,trivial⟩
  have t₃ : Admit (Γ:=Γ) .tau (.rest (C.fill (.leaf (bo.print k.src)))) (.rest (C.fill (.leaf r)))
      := ⟨⟨_,.eqn C ((k.path bo).trans rr)⟩,trivial⟩
  refine ⟨_,.cons (eqn_left C rp) (.cons (eqn_right C rq) (.cons t₁ (t.trans
    (.cons t₂ (.cons t₃ (.nil _)))))),?_⟩
  simp [n]

theorem trek_of_program (h : Program x es y) :
    ∃ u, Trek Admit u (.rest x) (.rest y) ∧ entered u = es := by
  induction h with
  | nil => exact ⟨[],.nil _,rfl⟩
  | cons a _ i =>
    obtain ⟨u,p,q⟩ := trek_of_act a
    obtain ⟨v,p',q'⟩ := i
    exact ⟨_,p.trans p',by rw [entered_app,q,q']; rfl⟩

omit [Fintype V] in
lemma Trek.forget (h : Trek Admit u d d') : Trek Moves u d d' := h.map id fun h => h.1

/-! ## Graph runs -/

lemma inside_trek {b c : Box} {n : Node} (h : Relation.ReflTransGen Inside b c)
    (r : Readout c n) (s : State D) (e : E) :
    ∃ u, Trek Allow u (.busy s e b) (.busy s e c) ∧ entered u = [] := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[],.nil _,rfl⟩
  | head k p i =>
    obtain ⟨u,i,n⟩ := i
    cases k with
    | copy m => exact ⟨_,.cons ⟨.copy m,trivial⟩ i,by rw [entered_work,n]⟩
    | tick k =>
      obtain ⟨_,k⟩ := beat_iff.mp k
      obtain ⟨_,rfl,q⟩ := Elementary.from_chart p
      cases r with
      | compound r =>
        exact ⟨_,.cons ⟨.beat k,Returns.lively ⟨_,_,q⟩⟩ i,by rw [entered_plain,n]⟩

/-- Every step of G8c has a run of admissible moves. -/
theorem trek_of_step (h : CutTree.Step s e t) :
    ∃ u, Trek Allow u (.rest s) (.rest t) ∧ entered u = [e] := by
  obtain ⟨b,c,m,p,f⟩ := Elementary.phase_iff.mpr h
  obtain ⟨xs,ys,k,h₁,h₂⟩ := shift_start m
  cases f with
  | finish re ro =>
    obtain ⟨u,q,n⟩ := inside_trek p ro s e
    have li : (Scope.busy s e b).lively := by
      cases b with
      | copies => trivial
      | chart zs ws a =>
        obtain ⟨_,rfl,st⟩ := Elementary.from_chart p
        cases ro with
        | compound ro => exact Returns.lively ⟨_,_,st⟩
    refine ⟨_,.cons ⟨h₁,trivial⟩ (.cons ⟨h₂,li⟩ (q.trans (.cons ⟨.leave re ro,trivial⟩ (.nil _)))),
      ?_⟩
    have o : entered (k::(u ++ [.leave e])) = [] := by
      cases h₂ <;> simp [n]
    rw [entered_enter,o]

theorem trek_of_trace {log : List (E × State D)} (h : CutTree.Trace (@Reduce) s log t) :
    ∃ u, Trek Allow u (.rest s) (.rest t) ∧ entered u = log.map Prod.fst := by
  induction h with
  | nil => exact ⟨[],.nil _,rfl⟩
  | cons a _ i =>
    obtain ⟨u,p,q⟩ := trek_of_step a
    obtain ⟨v,p',q'⟩ := i
    exact ⟨_,p.trans p',by rw [entered_app,q,q']; rfl⟩

/-- What a run that ends at a stable tree does from a given state. -/
def Traces (g : Scope D) (es : List E) (t : State D) : Prop :=
  match g with
  | .rest s => ∃ log, CutTree.Trace (@Reduce) s log t ∧ log.map Prod.fst = es
  | .aim s e _ _ => ∃ b c t₁ log, Move (.stable s) (.active s e b) ∧
      Relation.ReflTransGen Inside b c ∧ Move (.active s e c) (.stable t₁) ∧
      CutTree.Trace (@Reduce) t₁ log t ∧ log.map Prod.fst = es
  | .busy s e b => ∃ c t₁ log, Relation.ReflTransGen Inside b c ∧
      Move (.active s e c) (.stable t₁) ∧ CutTree.Trace (@Reduce) t₁ log t ∧
      log.map Prod.fst = es

lemma run_traces (h : Trek Shift u g g') (e : g' = .rest t) (o : g.ready) :
    Traces g (entered u) t := by
  induction h with
  | nil => subst e; exact ⟨[],.nil _,rfl⟩
  | cons k _ i =>
    have i := i e (k.ready o)
    cases k with
    | enter m u v =>
      obtain ⟨_,_,_,log,a,b,c,d,f⟩ := i
      exact ⟨_::log,.cons (Elementary.phase_iff.mp ⟨_,_,a,b,c⟩) d,by rw [List.map_cons,f]; rfl⟩
    | literal h =>
      obtain ⟨_,_,log,b,c,d,f⟩ := i
      exact ⟨_,_,_,log,.start o (.literal (sided_iff.mpr ⟨_,h⟩)),b,c,d,f⟩
    | compound h =>
      obtain ⟨_,_,log,b,c,d,f⟩ := i
      exact ⟨_,_,_,log,.start o h,b,c,d,f⟩
    | copy m =>
      obtain ⟨_,_,log,b,c,d,f⟩ := i
      exact ⟨_,_,log,b.head (.copy m),c,d,f⟩
    | beat h =>
      obtain ⟨_,_,log,b,c,d,f⟩ := i
      exact ⟨_,_,log,b.head (.tick h.tick),c,d,by rw [entered_plain,f]⟩
    | leave h k =>
      obtain ⟨log,d,f⟩ := i
      exact ⟨_,_,log,.refl,.finish h k,d,f⟩

/-- A run between stable trees is a sequence of steps of G8c in the
order in which the edges were opened. -/
theorem trace_of_trek (h : Trek Shift u (.rest s) (.rest t)) :
    ∃ log, CutTree.Trace (@Reduce) s log t ∧ log.map Prod.fst = entered u :=
  run_traces h rfl trivial

lemma Trek.allow (h : Trek Allow u g g') : Trek Shift u g g' := h.map id fun h => h.1

end PWS.LKStar.Stepwise
