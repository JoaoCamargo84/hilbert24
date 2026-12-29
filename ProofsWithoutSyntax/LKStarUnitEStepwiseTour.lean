import ProofsWithoutSyntax.LKStarUnitEStepwiseTrek

/-! # Finite runs on both sides

The one-move theorems are applied along runs. A run of the graph also
needs an assembly that supports its order. This is a property of the
bracketing and it does not depend on the proofs at the leaves. -/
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
open PWS.LKStar.Units.Structural.Elementary (Panel Batch Box Replace Readout Open Nonliteral Inside Move)
open PWS.LKStar.Units.Structural.Gentzen.Schedule (package Models Board Scene Act Program pending update_models)

variable {V E : Type} [Fintype V] {D : Diagram V E} {s t : State D}
  {Γ Δ Ω Ξ : ASeq} {i j : Addr} {A : Formula} {L M : Seq} {e : E}
  {xs ys : List Addr} {l : Sign E} {u v : List (Sign E)} {c c' : Ctl} {a b r : Code}
  {wl : Bool} {w : List Label} {es fs : List E} {x y z x' y' z' : Term E Γ} {d d' : Desk E Γ}
  {g g' : Scope D}

/-! ## Forward along a run -/

theorem forward_trek (h : Trek (Admit wl) u d d') (m : Meets d g) :
    ∃ v g', Trek (Allow wl) v g g' ∧ audible v = audible u ∧ Meets d' g' := by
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
    ∃ f' u, Trek (Admit wl) u (.busy κ C c f) (.busy κ C c' f') ∧ entered u = [] := by
  induction h with
  | nil => exact ⟨f,[],.nil _,rfl⟩
  | cons e _ i =>
    obtain ⟨f₁,h⟩ := fair_admit (C:=C) e f
    obtain ⟨f₂,u,p,q⟩ := i f₁
    exact ⟨f₂,_,.cons h p,by rw [entered_seen,q]⟩

omit [Fintype V] in
/-- The merges at the end of a phase are single moves. -/
lemma settle_trek {κ : Core E} {C : Hole E κ.Ω Γ} {p q : Paper κ.Ω}
    (h : Relation.ReflTransGen (Tidy wl) p q) :
    ∃ u, Trek (Admit wl) u (Desk.settle κ C p) (.settle κ C q) ∧ entered u = [] := by
  induction h with
  | refl => exact ⟨[],.nil _,rfl⟩
  | tail _ k i =>
    obtain ⟨u,i,n⟩ := i
    rcases k with k|⟨g,_,_,_,_,o,a,b,x,t,y⟩
    · exact ⟨_,i.trans (.cons ⟨⟨_,.tidy κ C k⟩,trivial⟩ (.nil _)),by simp [n]⟩
    · exact ⟨_,i.trans (.cons ⟨⟨_,.tidy κ C x⟩,trivial⟩ (.cons ⟨⟨_,.merge κ C o a b g t⟩,trivial⟩
        (.cons ⟨⟨_,.tidy κ C y⟩,trivial⟩ (.nil _)))),by simp [n]⟩

theorem trek_of_act (h : Act wl e x y) :
    ∃ u, Trek (Admit wl) u (.rest x) (.rest y) ∧ entered u = [e] := by
  obtain ⟨Ξ,_,_,_,_,A,f,o,p,q,r,C,rfl,rfl,u₀,el,se⟩ := act_hole h
  obtain ⟨xs,ys,L,M,a,b,c,bl,br,bo,ha,hb,hc,rp,rq,s,rr⟩ := el
  let κ : Core E := ⟨e,_,_,_,_,_,_,f,o,xs,ys,L,M,bl.print ha.free,br.print hb.free,bl,br,bo⟩
  obtain ⟨w,r',g,k⟩ := run_of_solve ha.free hb.free s
  obtain ⟨f',u,t,n⟩ := lift_fair (κ:=κ) (C:=C) g (.cut ha.free hb.free)
  have t₁ : Admit (Γ:=Γ) wl (.enter e) (.rest (C.fill κ.term))
      (.busy κ C (.cut A L M a b) (.cut ha.free hb.free)) :=
    ⟨⟨_,.enter κ C ha.free hb.free rfl rfl⟩,fun _ => trivial⟩
  have t₂ : Admit (Γ:=Γ) wl (.read e) (.busy κ C (.done r') f') (.settle κ C (bo.print k.src)) :=
    ⟨⟨_,.read κ C f' k.src⟩,trivial⟩
  have t₃ : Admit (Γ:=Γ) wl .tau (.settle κ C (bo.print k.src)) (.settle κ C u₀) :=
    ⟨⟨_,.tidy κ C ((k.path bo).trans rr)⟩,trivial⟩
  obtain ⟨v,t₄,n'⟩ := settle_trek (κ:=κ) (C:=C) se.1
  have t₅ : Admit (Γ:=Γ) wl (.leave e) (.settle κ C r) (.rest (C.fill (.leaf r))) :=
    ⟨⟨_,.leave κ C se.2⟩,trivial⟩
  refine ⟨_,.cons (eqn_left C rp) (.cons (eqn_right C rq) (.cons t₁ (t.trans
    (.cons t₂ (.cons t₃ (t₄.trans (.cons t₅ (.nil _)))))))),?_⟩
  simp [n,n']

theorem trek_of_program (h : Program wl x es y) :
    ∃ u, Trek (Admit wl) u (.rest x) (.rest y) ∧ entered u = es := by
  induction h with
  | nil => exact ⟨[],.nil _,rfl⟩
  | cons a _ i =>
    obtain ⟨u,p,q⟩ := trek_of_act a
    obtain ⟨v,p',q'⟩ := i
    exact ⟨_,p.trans p',by rw [entered_app,q,q']; rfl⟩

omit [Fintype V] in
lemma Trek.forget (h : Trek (Admit wl) u d d') : Trek (Moves wl) u d d' := h.map id fun h => h.1

/-! ## Graph runs -/

/-- A chart that is read out can return. -/
lemma work_returns {s : State D} {e : E} {xs ys : List Addr} {a : Panel}
    {U : Annals (D.merged s.todo e)}
    (h : Relation.ReflTransGen (Elementary.Work wl s e) (.chart xs ys a) (.graph U)) :
    Returns a := by
  generalize eq : Box.chart xs ys a = b at h
  induction h using Relation.ReflTransGen.head_induction_on generalizing a with
  | refl => cases eq
  | head k _ i =>
    subst eq
    cases k with
    | work k =>
      cases k with
      | tick k =>
        obtain ⟨l,d,p⟩ := i rfl
        exact ⟨l,d,p.head k⟩
    | read r =>
      obtain ⟨_,_,rfl⟩ := readout_value r
      exact ⟨_,_,.refl⟩

lemma work_lively {s : State D} {e : E} {b : Box} {U : Annals (D.merged s.todo e)}
    (h : Relation.ReflTransGen (Elementary.Work wl s e) b (.graph U)) :
    (Scope.busy s e b).lively := by
  cases b with
  | chart => exact (work_returns h).lively
  | _ => trivial

lemma inside_trek {s : State D} {e : E} {b : Box} {U : Annals (D.merged s.todo e)}
    (h : Relation.ReflTransGen (Elementary.Work wl s e) b (.graph U)) :
    ∃ u, Trek (Allow wl) u (.busy s e b) (.busy s e (.graph U)) ∧ entered u = [] := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[],.nil _,rfl⟩
  | head k p i =>
    obtain ⟨u,i,n⟩ := i
    cases k with
    | work k =>
      cases k with
      | copy m => exact ⟨_,.cons ⟨.copy m,trivial⟩ i,by rw [entered_work,n]⟩
      | tick k =>
        obtain ⟨_,k⟩ := beat_iff.mp k
        exact ⟨_,.cons ⟨.beat k,work_lively p⟩ i,by rw [entered_plain,n]⟩
    | read r => exact ⟨_,.cons ⟨.read r,trivial⟩ i,by rw [entered_read,n]⟩
    | drop g d => exact ⟨_,.cons ⟨.merge g d,trivial⟩ i,by rw [entered_merge,n]⟩

/-- Every step of G8c has a run of admissible moves. -/
theorem trek_of_step (h : CutTree.Move (Elementary.rule wl) s e t) :
    ∃ u, Trek (Allow wl) u (.rest s) (.rest t) ∧ entered u = [e] := by
  obtain ⟨b,c,m,p,f⟩ := Elementary.phase_iff.mpr h
  obtain ⟨xs,ys,k,h₁,h₂⟩ := shift_start m
  cases f with
  | finish g re ro =>
    obtain ⟨u,q,n⟩ := inside_trek p
    refine ⟨_,.cons ⟨h₁,trivial⟩ (.cons ⟨h₂,work_lively p⟩
      (q.trans (.cons ⟨.leave g re ro,trivial⟩ (.nil _)))),?_⟩
    have o : entered (k::(u ++ [.leave e])) = [] := by
      cases h₂ <;> simp [n]
    rw [entered_enter,o]

theorem trek_of_trace {log : List (E × State D)} (h : CutTree.Trace (Elementary.rule wl) s log t) :
    ∃ u, Trek (Allow wl) u (.rest s) (.rest t) ∧ entered u = log.map Prod.fst := by
  induction h with
  | nil => exact ⟨[],.nil _,rfl⟩
  | cons a _ i =>
    obtain ⟨u,p,q⟩ := trek_of_step a
    obtain ⟨v,p',q'⟩ := i
    exact ⟨_,p.trans p',by rw [entered_app,q,q']; rfl⟩

/-- What a run that ends at a stable tree does from a given state. -/
def Traces (wl : Bool) (g : Scope D) (es : List E) (t : State D) : Prop :=
  match g with
  | .rest s => ∃ log, CutTree.Trace (Elementary.rule wl) s log t ∧ log.map Prod.fst = es
  | .aim s e _ _ => ∃ b c t₁ log, Move wl (.stable s) (.active s e b) ∧
      Relation.ReflTransGen (Elementary.Work wl s e) b c ∧ Move wl (.active s e c) (.stable t₁) ∧
      CutTree.Trace (Elementary.rule wl) t₁ log t ∧ log.map Prod.fst = es
  | .busy s e b => ∃ c t₁ log, Relation.ReflTransGen (Elementary.Work wl s e) b c ∧
      Move wl (.active s e c) (.stable t₁) ∧ CutTree.Trace (Elementary.rule wl) t₁ log t ∧
      log.map Prod.fst = es

lemma run_traces (h : Trek (Shift wl) u g g') (e : g' = .rest t) (o : g.ready) :
    Traces wl g (entered u) t := by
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
      exact ⟨_,_,log,b.head (.work (.copy m)),c,d,f⟩
    | beat h =>
      obtain ⟨_,_,log,b,c,d,f⟩ := i
      exact ⟨_,_,log,b.head (.work (.tick h.tick)),c,d,by rw [entered_plain,f]⟩
    | read h =>
      obtain ⟨_,_,log,b,c,d,f⟩ := i
      exact ⟨_,_,log,b.head (.read h),c,d,f⟩
    | merge g h =>
      obtain ⟨_,_,log,b,c,d,f⟩ := i
      exact ⟨_,_,log,b.head (.drop g h),c,d,f⟩
    | leave g h k =>
      obtain ⟨log,d,f⟩ := i
      exact ⟨_,_,log,.refl,.finish g h k,d,f⟩

/-- A run between stable trees is a sequence of steps of G8c in the
order in which the edges were opened. -/
theorem trace_of_trek (h : Trek (Shift wl) u (.rest s) (.rest t)) :
    ∃ log, CutTree.Trace (Elementary.rule wl) s log t ∧ log.map Prod.fst = entered u :=
  run_traces h rfl trivial

lemma Trek.allow (h : Trek (Allow wl) u g g') : Trek (Shift wl) u g g' := h.map id fun h => h.1

end PWS.LKStar.Units.Structural.Stepwise
