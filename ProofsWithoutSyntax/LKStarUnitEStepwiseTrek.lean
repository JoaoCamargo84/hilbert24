import ProofsWithoutSyntax.LKStarUnitEStepwiseAdequate

/-! # Runs between stable points

A run of the strategy from a stable term to a stable term is a program
of G8e, up to equations on the leaves. A run of the graph from a
stable tree to a stable tree is a sequence of steps of G8c. The order
is read from the names of the opened edges. -/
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
open PWS.LKStar.Units.Structural.Elementary (Panel Batch Box Replace Readout Open Nonliteral Inside)
open PWS.LKStar.Units.Structural.Gentzen.Schedule (package Models Board Scene Act Program update_models)

variable {E : Type} {Γ Δ Ω Ξ : ASeq} {i j : Addr} {A : Formula} {L M : Seq} {e : E}
  {xs ys : List Addr} {l : Sign E} {u v : List (Sign E)} {c c' : Ctl} {a b r : Code}
  {wl : Bool} {w : List Label} {es fs : List E} {x y z x' y' z' : Term E Γ}

/-! ## The names of the opened edges -/

def Sign.opened : Sign E → Option E
  | .enter e => some e
  | _ => none

/-- The schedule of a run. -/
def entered (u : List (Sign E)) : List E := u.filterMap Sign.opened

@[simp] lemma entered_nil : entered ([] : List (Sign E)) = [] := rfl
@[simp] lemma entered_app : entered (u ++ v) = entered u ++ entered v := List.filterMap_append ..
@[simp] lemma entered_enter : entered (.enter e::u) = e::entered u := rfl
@[simp] lemma entered_tau : entered (.tau::u) = entered u := rfl
@[simp] lemma entered_work {k : Label} : entered (.work k::u) = entered u := rfl
@[simp] lemma entered_read : entered (.read e::u) = entered u := rfl
@[simp] lemma entered_merge : entered (.merge::u) = entered u := rfl
@[simp] lemma entered_leave : entered (.leave e::u) = entered u := rfl
@[simp] lemma entered_seen {k : Label} : entered (seen A k::u) = entered u := by
  unfold seen; split <;> rfl
@[simp] lemma entered_plain {k : Label} : entered (plain k::u) = entered u := by
  unfold plain; split <;> rfl

lemma audible_loud (h : l ≠ .tau) : audible [l] = [l] := by simp [audible,h]

lemma entered_audible (u : List (Sign E)) : entered (audible u) = entered u := by
  induction u with
  | nil => rfl
  | cons l u i =>
    by_cases h : l = .tau
    · subst h; rw [audible_tau,i]; rfl
    · rw [audible_cons,entered_app,i,audible_loud h]
      exact entered_app.symm

lemma entered_eq (h : audible u = audible v) : entered u = entered v := by
  rw [← entered_audible,h,entered_audible]

/-! ## Terms with equated leaves -/

inductive Kin {E : Type} : {Γ : ASeq} → Term E Γ → Term E Γ → Prop
  | leaf {Γ : ASeq} {p q : Paper Γ} : Related p q → Kin (.leaf p) (.leaf q)
  | body {Γ : ASeq} {xs : List Addr} {L : Seq} {u : Boundary Γ xs L} {a : Code} {h : LK a L} :
      Kin (.body u a h) (.body u a h)
  | cut {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula} {e : E} {f : Frame Γ Δ Ω i j A}
      {o : Perm.Incomp Ω} {x x' : Term E Γ} {y y' : Term E Δ} : Kin x x' → Kin y y' →
      Kin (.cut e f o x y) (.cut e f o x' y')

lemma Kin.refl (x : Term E Γ) : Kin x x := by
  induction x with
  | leaf p => exact .leaf (.refl _)
  | body => exact .body
  | cut e f o p q i j => exact .cut i j

lemma Kin.symm (h : Kin x y) : Kin y x := by
  induction h with
  | leaf h => exact .leaf h.symm
  | body => exact .body
  | cut _ _ i j => exact .cut i j

lemma Kin.trans (h : Kin x y) (g : Kin y z) : Kin x z := by
  induction h with
  | leaf h => cases g with | leaf g => exact .leaf (h.trans g)
  | body => exact g
  | cut _ _ i j => cases g with | cut g g' => exact .cut (i g) (j g')

lemma Kin.fill {x y : Term E Ξ} (h : Kin x y) (C : Hole E Ξ Γ) : Kin (C.fill x) (C.fill y) := by
  induction C with
  | here => exact h
  | left _ _ _ _ _ i => exact .cut i (.refl _)
  | right _ _ _ _ _ i => exact .cut (.refl _) i

/-- A phase does not see which proof of a class is at a leaf. -/
lemma act_kin (h : Act wl e x y) (k : Kin x x') : ∃ y', Act wl e x' y' ∧ Kin y y' := by
  induction h with
  | here h =>
    cases k with
    | cut k k' =>
      cases k with
      | leaf k =>
        cases k' with
        | leaf k' => exact ⟨_,.here (h.change k k'),.leaf (.refl _)⟩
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

lemma program_kin (h : Program wl x es y) (k : Kin x x') : ∃ y', Program wl x' es y' ∧ Kin y y' := by
  induction h generalizing x' with
  | nil => exact ⟨_,.nil,k⟩
  | cons a _ i =>
    obtain ⟨_,b,k⟩ := act_kin a k
    obtain ⟨_,c,k⟩ := i k
    exact ⟨_,.cons b c,k⟩

lemma act_fill {x y : Term E Ξ} (h : Act wl e x y) (C : Hole E Ξ Γ) :
    Act wl e (C.fill x) (C.fill y) := by
  induction C with
  | here => exact h
  | left _ _ _ _ _ i => exact .left i
  | right _ _ _ _ _ i => exact .right i

/-- The cut that a phase removes. -/
lemma act_hole (h : Act wl e x y) : ∃ (Ξ Γ' Δ' : ASeq) (i j : Addr) (A : Formula)
    (f : Frame Γ' Δ' Ξ i j A) (o : Perm.Incomp Ξ) (p : Paper Γ') (q : Paper Δ') (r : Paper Ξ)
    (C : Hole E Ξ Γ), x = C.fill (.cut e f o (.leaf p) (.leaf q)) ∧ y = C.fill (.leaf r) ∧
      Outcome wl f p q r := by
  induction h with
  | here h => exact ⟨_,_,_,_,_,_,_,_,_,_,_,.here,rfl,rfl,h⟩
  | @left _ _ _ _ _ _ d g k _ _ z _ i =>
    obtain ⟨_,_,_,_,_,_,f,o,p,q,r,C,rfl,rfl,h⟩ := i
    exact ⟨_,_,_,_,_,_,f,o,p,q,r,.left d g k C z,rfl,rfl,h⟩
  | @right _ _ _ _ _ _ d g k z _ _ _ i =>
    obtain ⟨_,_,_,_,_,_,f,o,p,q,r,C,rfl,rfl,h⟩ := i
    exact ⟨_,_,_,_,_,_,f,o,p,q,r,.right d g k z C,rfl,rfl,h⟩

/-! ## The strategy -/

/-- A completed run inside a body is a phase of G8e on the two leaves. -/
theorem elim_of_run {κ : Core E} {ha : Free a (κ.A::κ.L)} {hb : Free b (κ.A.dual::κ.M)}
    (p : Related κ.p (κ.left.print ha)) (q : Related κ.q (κ.right.print hb))
    (g : Run Go w (.cut κ.A κ.L κ.M a b) (.done r)) (h : Free r (κ.L ++ κ.M)) :
    Elim κ.frame κ.p κ.q (κ.out.print h) := by
  obtain ⟨a',b',r',ca,cb,ka,kb,s,kr⟩ := solve_of_run ha hb g
  exact ⟨κ.xs,κ.ys,κ.L,κ.M,a',b',r',κ.left,κ.right,κ.out,ca,cb,kr.src,
    p.trans (ka.path κ.left),q.trans (kb.path κ.right),s,kr.path κ.out⟩

/-- Moves with either flag. -/
def Moves (wl : Bool) (l : Sign E) (x y : Desk E Γ) : Prop := ∃ f, Turn wl f l x y

/-- What a run that ends at a stable term computes from a given start. -/
def Computes (wl : Bool) (d : Desk E Γ) (es : List E) (y : Term E Γ) : Prop :=
  match d with
  | .rest x => ∃ y', Program wl x es y' ∧ Kin y' y
  | .busy κ C c _ => ∃ (w : List Label) (r : Code) (h : Free r (κ.L ++ κ.M)) (r' : Paper κ.Ω)
      (y' : Term E Γ), Run Go w c (.done r) ∧ Settled wl (κ.out.print h) r' ∧
      Program wl (C.fill (.leaf r')) es y' ∧ Kin y' y
  | .settle _ C r => ∃ r' y', Settled wl r r' ∧ Program wl (C.fill (.leaf r')) es y' ∧ Kin y' y

lemma run_computes {d d' : Desk E Γ} (h : Trek (Moves wl) u d d') (e : d' = .rest y) :
    Computes wl d (entered u) y := by
  induction h with
  | nil => subst e; exact ⟨_,.nil,.refl _⟩
  | cons t _ i =>
    have i := i e
    obtain ⟨f,t⟩ := t
    cases t with
    | eqn C k =>
      obtain ⟨_,p,q⟩ := i
      obtain ⟨_,p',q'⟩ := program_kin p ((Kin.leaf k.symm).fill C)
      exact ⟨_,p',q'.symm.trans q⟩
    | enter κ C ha hb p q =>
      obtain ⟨_,_,h,_,_,g,s,p',k⟩ := i
      have t := elim_of_run (κ:=κ) (ha:=ha) (hb:=hb) (by rw [p]; exact .refl _)
        (by rw [q]; exact .refl _) g h
      exact ⟨_,.cons (act_fill (.here ⟨_,t,s⟩) C) p',k⟩
    | work κ C h h' g =>
      obtain ⟨_,_,h,_,_,g',s,p,k⟩ := i
      rw [entered_seen]
      exact ⟨_,_,h,_,_,.cons g g',s,p,k⟩
    | read κ C h g =>
      obtain ⟨_,_,s,p,k⟩ := i
      exact ⟨_,_,g,_,_,.nil _,s,p,k⟩
    | tidy κ C e =>
      obtain ⟨_,_,s,p,k⟩ := i
      exact ⟨_,_,s.start e.symm,p,k⟩
    | merge κ C o a b g t =>
      obtain ⟨_,_,s,p,k⟩ := i
      exact ⟨_,_,⟨.head (.inr ⟨g,_,_,_,_,o,a,b,.refl _,t,.refl _⟩) s.1,s.2⟩,p,k⟩
    | leave κ C g =>
      obtain ⟨_,p,k⟩ := i
      exact ⟨_,_,⟨.refl,g⟩,p,k⟩

/-- A run between stable terms is a program of G8e in the order in
which the edges were opened. -/
theorem program_of_trek (h : Trek (Moves wl) u (.rest x) (.rest y)) :
    ∃ y', Program wl x (entered u) y' ∧ Kin y' y := run_computes h rfl

end PWS.LKStar.Units.Structural.Stepwise
