import ProofsWithoutSyntax.LKStarUnitEStepwiseTour

/-! # Checkpoints of a prescribed schedule

A journal is a pair of runs that are cut at every stable point. Each
piece is one phase with the same names on both sides. Any program of
G8e gives a journal, and so does any trace of G8c for an assembly
that supports its order. The completed correspondence of G8e follows
at every checkpoint. -/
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
open PWS.LKStar.Units.Structural.Gentzen.Schedule (package Models Board Scene Act Program Placed Supply Assembled Result
  pending update_models)

variable {V E : Type} [Fintype V] {D : Diagram V E} {s t t' : State D}
  {Γ Δ Ω Ξ : ASeq} {i j : Addr} {A : Formula} {L M : Seq} {e : E}
  {xs ys : List Addr} {l : Sign E} {u v : List (Sign E)} {c c' : Ctl} {a b r : Code}
  {wl : Bool} {w : List Label} {es fs : List E} {x y z x' y' z' : Term E Γ} {d d' : Desk E Γ}
  {g g' : Scope D}

/-! ## The orders that a bracketing supports -/

/-- The same cuts in the same places. The proofs at the leaves are
arbitrary. -/
inductive Alike {E : Type} : {Γ : ASeq} → Term E Γ → Term E Γ → Prop
  | leaf {Γ : ASeq} (p q : Paper Γ) : Alike (.leaf p) (.leaf q)
  | body {Γ : ASeq} {xs : List Addr} {L : Seq} {u : Boundary Γ xs L} {a : Code} {h : LK a L} :
      Alike (.body u a h) (.body u a h)
  | cut {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula} {e : E} {f : Frame Γ Δ Ω i j A}
      {o : Perm.Incomp Ω} {x x' : Term E Γ} {y y' : Term E Δ} : Alike x x' → Alike y y' →
      Alike (.cut e f o x y) (.cut e f o x' y')

lemma Alike.refl (x : Term E Γ) : Alike x x := by
  induction x with
  | leaf p => exact .leaf _ _
  | body => exact .body
  | cut e f o p q i j => exact .cut i j

lemma Alike.symm (h : Alike x y) : Alike y x := by
  induction h with
  | leaf => exact .leaf _ _
  | body => exact .body
  | cut _ _ i j => exact .cut i j

lemma Alike.fill {x y : Term E Ξ} (h : Alike x y) (C : Hole E Ξ Γ) :
    Alike (C.fill x) (C.fill y) := by
  induction C with
  | here => exact h
  | left _ _ _ _ _ i => exact .cut i (.refl _)
  | right _ _ _ _ _ i => exact .cut (.refl _) i

lemma Kin.alike (h : Kin x y) : Alike x y := by
  induction h with
  | leaf => exact .leaf _ _
  | body => exact .body
  | cut _ _ i j => exact .cut i j

lemma act_alike (h : Act wl e x y) (k : Alike x x') : ∃ y', Act wl e x' y' ∧ Alike y y' := by
  induction h with
  | @here _ _ _ _ _ _ f o _ _ _ h =>
    cases k with
    | cut k k' =>
      cases k
      cases k'
      obtain ⟨_,⟨_,_,_,_,_,_,_,u,v,_⟩,_⟩ := h
      obtain ⟨r,h⟩ := outcome_total (w:=wl) f o _ _
      exact ⟨_,.here h,.leaf _ _⟩
  | left _ i =>
    cases k with
    | cut k k' =>
      obtain ⟨_,a,b⟩ := i k
      exact ⟨_,.left a,.cut b k'⟩
  | right _ i =>
    cases k with
    | cut k k' =>
      obtain ⟨_,a,b⟩ := i k'
      exact ⟨_,.right a,.cut k b⟩

lemma act_mem (h : Act wl e x y) : e ∈ pending x :=
  h.pending_perm.mem_iff.mpr (List.mem_cons_self ..)

/-- A name that occurs once determines the cut. -/
lemma act_once (h : Act wl e x y) (g : Act wl e x z) (n : (pending x).Nodup) : Alike y z := by
  induction h with
  | here =>
    cases g with
    | here => exact .leaf _ _
    | left g => cases g
    | right g => cases g
  | left h i =>
    have n := (List.nodup_cons.mp n).2
    obtain ⟨n₁,_,n₂⟩ := List.nodup_append.mp n
    cases g with
    | here => cases h
    | left g => exact .cut (i g n₁) (.refl _)
    | right g => exact (n₂ _ (act_mem h) _ (act_mem g) rfl).elim
  | right h i =>
    have n := (List.nodup_cons.mp n).2
    obtain ⟨_,n₁,n₂⟩ := List.nodup_append.mp n
    cases g with
    | here => cases h
    | left g => exact (n₂ _ (act_mem g) _ (act_mem h) rfl).elim
    | right g => exact .cut (.refl _) (i g n₁)

/-- The cuts can be removed in this order, whatever proofs are at the
leaves and whatever the phases return. -/
def Supports (wl : Bool) : List E → Term E Γ → Prop
  | [],_ => True
  | e::es,x => (∃ y, Act wl e x y) ∧ ∀ y, Act wl e x y → Supports wl es y

/-- Only the bracketing matters. -/
theorem supports_alike (h : Supports wl es x) (k : Alike x x') : Supports wl es x' := by
  induction es generalizing x x' with
  | nil => trivial
  | cons e es i =>
    obtain ⟨⟨_,a⟩,h⟩ := h
    refine ⟨?_,fun y b => ?_⟩
    · obtain ⟨_,b,_⟩ := act_alike a k
      exact ⟨_,b⟩
    · obtain ⟨_,b,k⟩ := act_alike b k.symm
      exact i (h _ b) k.symm

/-- One program is enough, since the names are distinct. -/
theorem supports_of_program (h : Program wl x es y) (n : (pending x).Nodup) : Supports wl es x := by
  induction h with
  | nil => trivial
  | cons a _ i =>
    have m := (List.nodup_cons.mp (a.pending_perm.nodup_iff.mp n)).2
    exact ⟨⟨_,a⟩,fun _ b => supports_alike (i m) (act_once a b n)⟩

theorem program_of_supports (h : Supports wl es x) : ∃ y, Program wl x es y := by
  induction es generalizing x with
  | nil => exact ⟨_,.nil⟩
  | cons e es i =>
    obtain ⟨⟨_,a⟩,h⟩ := h
    obtain ⟨_,p⟩ := i (h _ a)
    exact ⟨_,.cons a p⟩

/-- The remaining order at a state inside a phase. -/
def Desk.supports (wl : Bool) : Desk E Γ → List E → Prop
  | .rest x,es => Supports wl es x
  | .busy κ C _ _,es | .settle κ C _,es => ∀ r : Paper κ.Ω, Supports wl es (C.fill (.leaf r))

lemma ready_of_act (h : Act wl e x y) : Ready e x := by
  obtain ⟨_,_,_,_,_,_,f,o,p,q,_,C,rfl,_,_⟩ := act_hole h
  exact ⟨_,_,_,_,_,_,f,o,p,q,C,rfl⟩

lemma core_act (κ : Core E) (C : Hole E κ.Ω Γ) :
    ∃ r, Act wl κ.edge (C.fill κ.term) (C.fill (.leaf r)) := by
  obtain ⟨r,h⟩ := outcome_total (w:=wl) κ.frame κ.inc κ.p κ.q
  exact ⟨r,act_fill (.here h) C⟩

/-- A move uses up the name that it opens and keeps the rest. -/
lemma turn_supports (h : Moves wl l d d') (o : d.supports wl (entered [l] ++ es)) : d'.supports wl es := by
  obtain ⟨_,h⟩ := h
  cases h with
  | eqn C h => exact supports_alike o (Alike.fill (.leaf _ _) C)
  | enter κ C =>
    intro r
    obtain ⟨r₀,a⟩ := core_act κ C
    exact supports_alike (o.2 _ a) (Alike.fill (.leaf _ _) C)
  | work κ C => exact fun r => by simpa using o r
  | read | tidy | merge => exact o
  | leave => exact o _

lemma trek_supports (h : Trek (Moves wl) u d d') (o : d.supports wl (entered u ++ es)) :
    d'.supports wl es := by
  induction h with
  | nil => exact o
  | @cons l u _ _ _ k _ i =>
    have e : entered (l::u) = entered [l] ++ entered u := entered_app (u:=[l])
    rw [e,List.append_assoc] at o
    exact i (turn_supports k o)

/-! ## Reflection along a run -/

theorem reflect_trek (h : Trek (Allow wl) u g g') (m : Meets d g)
    (o : d.supports wl (entered u ++ es)) :
    ∃ v d', Trek (Admit wl) v d d' ∧ audible v = audible u ∧ Meets d' g' ∧ d'.supports wl es := by
  induction h generalizing d with
  | nil => exact ⟨[],d,.nil _,rfl,m,o⟩
  | @cons l u _ _ _ k _ i =>
    have r : ∀ e, l = .enter e → d.ready e := by
      rintro e rfl
      cases d with
      | rest x =>
        obtain ⟨⟨_,a⟩,_⟩ := o
        exact ready_of_act a
      | busy | settle => trivial
    obtain ⟨d₁,t,m⟩ := reflect_tree k m r
    obtain ⟨v,p,q⟩ := t.trek
    have o₁ : d₁.supports wl (entered u ++ es) := trek_supports p.forget (by
      rw [entered_eq q]
      have e : entered (l::u) = entered [l] ++ entered u := entered_app (u:=[l])
      rwa [e,List.append_assoc] at o)
    obtain ⟨v',d',p',q',m,o⟩ := i m o₁
    exact ⟨v ++ v',d',p.trans p',by rw [audible_app,q,q',← audible_cons],m,o⟩

/-! ## Journals -/

/-- Two aligned runs, cut at the stable points. Every piece is one
completed phase of G8e and one step of G8c, with the same names. -/
inductive Journal (wl : Bool) : Term E Γ → State D → List (E × Term E Γ × State D) → Term E Γ → State D → Prop
  | nil {x : Term E Γ} {s : State D} : Meets (.rest x) (.rest s) → Journal wl x s [] x s
  | cons {x y z : Term E Γ} {s t t' : State D} {e : E} {l : List (E × Term E Γ × State D)}
      {u v : List (Sign E)} : Meets (.rest x) (.rest s) →
      Trek (Admit wl) u (.rest x) (.rest y) → Trek (Allow wl) v (.rest s) (.rest t) →
      audible u = audible v → entered u = [e] → (∃ y', Act wl e x y' ∧ Kin y' y) →
      CutTree.Move (Elementary.rule wl) s e t → Journal wl y t l z t' → Journal wl x s ((e,y,t)::l) z t'

variable {log : List (E × Term E Γ × State D)}

lemma Journal.start (h : Journal wl x s log y t) : Meets (.rest x) (.rest s) := by
  cases h <;> assumption

lemma Journal.finish (h : Journal wl x s log y t) : Meets (.rest y) (.rest t) := by
  induction h with
  | nil h => exact h
  | cons _ _ _ _ _ _ _ _ i => exact i

/-- The relation holds at every checkpoint. -/
theorem Journal.each (h : Journal wl x s log y t) {e : E} {z : Term E Γ} {t' : State D}
    (m : (e,z,t') ∈ log) : Meets (.rest z) (.rest t') := by
  induction h with
  | nil => cases m
  | cons _ _ _ _ _ _ _ j i =>
    rcases List.mem_cons.mp m with m|m
    · cases m; exact j.start
    · exact i m

theorem Journal.trace (h : Journal wl x s log y t) :
    CutTree.Trace (Elementary.rule wl) s (log.map fun a => (a.1,a.2.2)) t := by
  induction h with
  | nil => exact .nil _
  | cons _ _ _ _ _ _ g _ i => exact .cons g i

theorem Journal.program (h : Journal wl x s log y t) :
    ∃ y', Program wl x (log.map Prod.fst) y' ∧ Kin y' y := by
  induction h with
  | nil => exact ⟨_,.nil,.refl _⟩
  | cons _ _ _ _ _ a _ _ i =>
    obtain ⟨_,a,k⟩ := a
    obtain ⟨_,p,k'⟩ := i
    obtain ⟨_,p,k''⟩ := program_kin p k.symm
    exact ⟨_,.cons a p,k''.symm.trans k'⟩

/-- The two complete runs of a journal. -/
theorem Journal.runs (h : Journal wl x s log y t) : ∃ u v, Trek (Admit wl) u (.rest x) (.rest y) ∧
    Trek (Allow wl) v (.rest s) (.rest t) ∧ audible u = audible v ∧ entered u = log.map Prod.fst := by
  induction h with
  | nil => exact ⟨[],[],.nil _,.nil _,rfl,rfl⟩
  | cons _ p q a b _ _ _ i =>
    obtain ⟨_,_,p',q',a',b'⟩ := i
    exact ⟨_,_,p.trans p',q.trans q',by rw [audible_app,audible_app,a,a'],
      by rw [entered_app,b,b']; rfl⟩

lemma meets_stable (h : Meets (.rest x) g) : ∃ s, g = .rest s := by
  cases h; exact ⟨_,rfl⟩

lemma meets_term (h : Meets d (.rest s)) : ∃ x, d = .rest x := by
  cases h; exact ⟨_,rfl⟩

lemma trace_one {log : List (E × State D)} (h : CutTree.Trace (Elementary.rule wl) s log t)
    (e' : log.map Prod.fst = [e]) : CutTree.Move (Elementary.rule wl) s e t := by
  cases h with
  | nil => cases e'
  | cons a h =>
    cases h with
    | nil => cases e'; exact a
    | cons => cases e'

/-- From the syntax. Any program of G8e has a journal, from any related
tree state, with the same terms at the checkpoints. -/
theorem journal_of_program (h : Program wl x es y) (m : Meets (.rest x) (.rest s)) :
    ∃ log t, Journal wl x s log y t ∧ log.map Prod.fst = es := by
  induction h generalizing s with
  | nil => exact ⟨[],s,.nil m,rfl⟩
  | cons a _ i =>
    obtain ⟨u,p,q⟩ := trek_of_act a
    obtain ⟨v,g,p',q',m'⟩ := forward_trek p m
    obtain ⟨t,rfl⟩ := meets_stable m'
    obtain ⟨_,k,n⟩ := trace_of_trek p'.allow
    rw [entered_eq q',q] at n
    obtain ⟨log,t',j,w⟩ := i m'
    exact ⟨_::log,t',.cons m p p' q'.symm q ⟨_,a,.refl _⟩ (trace_one k n) j,by
      rw [List.map_cons,w]⟩

/-- From the graph. Any trace of G8c has a journal, from any related
term whose bracketing supports its order, with the same tree states at
the checkpoints. -/
theorem journal_of_trace {log : List (E × State D)} (h : CutTree.Trace (Elementary.rule wl) s log t)
    (m : Meets (.rest x) (.rest s)) (o : Supports wl (log.map Prod.fst) x) :
    ∃ log' y, Journal wl x s log' y t ∧ log'.map (fun a => (a.1,a.2.2)) = log := by
  induction h generalizing x with
  | nil => exact ⟨[],x,.nil m,rfl⟩
  | @cons _ _ _ e l a _ i =>
    obtain ⟨v,p,q⟩ := trek_of_step a
    obtain ⟨u,d,p',q',m',o'⟩ := reflect_trek (es:=l.map Prod.fst) p m (by rw [q]; exact o)
    obtain ⟨y,rfl⟩ := meets_term m'
    obtain ⟨_,k,n⟩ := program_of_trek p'.forget
    rw [entered_eq q',q] at k
    obtain ⟨log,z,j,w⟩ := i m' o'
    exact ⟨(e,y,_)::log,z,.cons m p' p q' (by rw [entered_eq q',q]) ⟨_,k.only,n⟩ a j,by
      rw [List.map_cons,w]⟩

end PWS.LKStar.Units.Structural.Stepwise
