import ProofsWithoutSyntax.LKStarStepwiseRecover
import ProofsWithoutSyntax.LKStarStepwiseLevel
import ProofsWithoutSyntax.LKStarGentzenExample

/-! # What one bracketing cannot follow

The graph may open any pending edge. A term opens a cut only when both
premises are finished. So the root of a term with two cuts is never
ready, although its edge is pending in the graph. The example of G8c
shows that this loses a completed result, not only a move. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Stepwise

open PWS.LKStar.Formula Graph
open Image hiding hit blanks ends
open Compound Cell
open Gentzen
open Perm (Addr ASeq)
open CutTree (State Diagram Node)
open Gentzen.Schedule (Act Program Supply Assembled Result pending)

variable {V E : Type} [Fintype V] {D : Diagram V E} {s : State D} {Γ Δ Ω Ξ : ASeq} {e f : E}
  {i j : Addr} {A : Formula} {u : List (Sign E)} {es fs : List E} {x y : Term E Γ}
  {d d' : Desk E Γ} {g : Scope D}

/-! ## An opening needs a ready cut -/

lemma ready_alike (h : Ready e x) (k : Alike x y) : Ready e y := by
  obtain ⟨Ξ,_,_,_,_,_,f,o,p,q,C,rfl⟩ := h
  suffices ∃ (C' : Hole E Ξ _) (p' : Paper _) (q' : Paper _),
      y = C'.fill (.cut e f o (.leaf p') (.leaf q')) by
    obtain ⟨C',p',q',rfl⟩ := this
    exact ⟨_,_,_,_,_,_,f,o,p',q',C',rfl⟩
  induction C with
  | here =>
    cases k with
    | cut k k' => cases k; cases k'; exact ⟨.here,_,_,rfl⟩
  | left e' _ _ C z i =>
    cases k with
    | @cut _ _ _ _ _ _ _ f₁ o₁ _ _ _ z₁ k _ =>
      obtain ⟨C',p',q',rfl⟩ := i k
      exact ⟨.left e' f₁ o₁ C' z₁,p',q',rfl⟩
  | right e' _ _ z C i =>
    cases k with
    | @cut _ _ _ _ _ _ _ f₁ o₁ _ z₁ _ _ _ k =>
      obtain ⟨C',p',q',rfl⟩ := i k
      exact ⟨.right e' f₁ o₁ z₁ C',p',q',rfl⟩

lemma Alike.trans {z : Term E Γ} (h : Alike x y) (g : Alike y z) : Alike x z := by
  induction h with
  | leaf => cases g; exact .leaf _ _
  | body => exact g
  | cut _ _ i j => cases g with | cut g g' => exact .cut (i g) (j g')

/-- A stable term is changed by an equation at one leaf, or a cut with
two finished premises is opened. -/
lemma turn_rest {b : Bool} {l : Sign E} (h : Turn b l d d') (eq : d = .rest x) :
    (l = .tau ∧ ∃ y, d' = .rest y ∧ Alike x y) ∨ ∃ e, l = .enter e ∧ Ready e x := by
  cases h with
  | eqn C h => cases eq; exact .inl ⟨rfl,_,rfl,Alike.fill (.leaf _ _) C⟩
  | enter κ C => cases eq; exact .inr ⟨_,rfl,_,_,_,_,_,_,κ.frame,κ.inc,κ.p,κ.q,C,rfl⟩
  | work => cases eq
  | leave => cases eq

lemma hush_rest (h : Hush Admit d d') (eq : d = .rest x) : ∃ y, d' = .rest y ∧ Alike x y := by
  induction h with
  | refl => exact ⟨x,eq,.refl _⟩
  | tail _ m i =>
    obtain ⟨y,rfl,k⟩ := i
    obtain ⟨⟨_,m⟩,_⟩ := m
    rcases turn_rest m rfl with ⟨-,z,rfl,k'⟩|⟨_,h,_⟩
    · exact ⟨z,rfl,k.trans k'⟩
    · cases h

/-- Whatever a fragment does before the opening, the cut that it opens
was ready at the start. -/
theorem follow_ready (h : Follow Admit (.enter e) (.rest x) d) : Ready e x := by
  cases h with
  | move q m =>
    obtain ⟨y,rfl,k⟩ := hush_rest q rfl
    obtain ⟨⟨_,m⟩,_⟩ := m
    rcases turn_rest m rfl with ⟨h,_⟩|⟨_,h,r⟩
    · cases h
    · cases h; exact ready_alike r k.symm

/-! ## A pending edge that is not ready -/

lemma Ready.mem (h : Ready e x) : e ∈ pending x := by
  obtain ⟨_,_,_,_,_,_,f,o,p,q,C,rfl⟩ := h
  induction C with
  | here => exact List.mem_cons_self ..
  | left _ _ _ _ _ i => exact List.mem_cons_of_mem _ (List.mem_append_left _ i)
  | right _ _ _ _ _ i => exact List.mem_cons_of_mem _ (List.mem_append_right _ i)

/-- The root is ready only if it is the only cut. -/
lemma root_ready {f : Frame Γ Δ Ω i j A} {o : Perm.Incomp Ω} {p : Term E Γ} {q : Term E Δ}
    (n : (pending (.cut e f o p q)).Nodup) (h : Ready e (.cut e f o p q)) :
    pending (.cut e f o p q) = [e] := by
  have n := (List.nodup_cons.mp n).1
  obtain ⟨_,_,_,_,_,_,f',o',p',q',C,eq⟩ := h
  cases C with
  | here => cases eq; rfl
  | left _ _ _ C _ =>
    cases eq
    exact (n (List.mem_append_left _ (Ready.mem ⟨_,_,_,_,_,_,_,_,_,_,C,rfl⟩))).elim
  | right _ _ _ _ C =>
    cases eq
    exact (n (List.mem_append_right _ (Ready.mem ⟨_,_,_,_,_,_,_,_,_,_,C,rfl⟩))).elim

theorem root_blocked (n : (pending x).Nodup) (two : 1 < (pending x).length) :
    ∃ e ∈ pending x, ¬ Ready e x := by
  cases x with
  | leaf => simp [pending] at two
  | body => simp [pending] at two
  | cut e f o p q =>
    refine ⟨e,List.mem_cons_self ..,fun h => ?_⟩
    rw [root_ready n h] at two
    exact Nat.lt_irrefl 1 two

/-- At a tree with two edges the graph has an opening that a given
assembly cannot follow, whichever assembly was chosen. So reflection
at a stable pair needs the hypothesis on ready cuts. -/
theorem fixed_blocked [Fintype E] {I : D.Input} {a : Supply I} {x : Term E D.Ω}
    (h : Assembled a x) (two : 1 < Fintype.card E) :
    Meets (.rest x) (.rest (CutTree.start I)) ∧ ∃ e g,
      Allow (.enter e) (.rest (CutTree.start I)) g ∧
      ¬ ∃ d, Follow Admit (.enter e) (.rest x) d := by
  refine ⟨meets_start h,?_⟩
  have k : (pending x).length = Fintype.card E := by
    rw [h.2.1.length_eq,Finset.length_toList]; rfl
  obtain ⟨e,-,r⟩ := root_blocked (assembled_nodup h) (by omega)
  have m : e ∈ (CutTree.start I).todo := Finset.mem_univ e
  obtain ⟨xs,u⟩ := port_enum m false
  obtain ⟨ys,v⟩ := port_enum m true
  exact ⟨e,_,⟨.enter m u v,trivial⟩,fun ⟨_,t⟩ => r (follow_ready t)⟩

/-! ## A lost result -/

open CutTree.Example (input diagram) in
/-- For the example of G8c there is an assembly whose completed runs all
miss a ten-vertex class of the same tree. No condition on the choices
inside a phase is involved. -/
theorem lost_class (a : Supply input) : ∃ x Z, Assembled a x ∧
    Supports [CutTree.Example.f,CutTree.Example.e] x ∧ Nat.card Z.W = 10 ∧
    Elementary.Attains (CutTree.start input) [CutTree.Example.e,CutTree.Example.f] Z ∧
    ∀ u r, Trek Admit u (.rest x) (.rest (.leaf r)) → ¬ r.cp.toData.Iso Z.toData := by
  obtain ⟨Z,n,h,k⟩ := Schedule.order_dependence a
  have two : (Finset.univ : Finset Bool).toList.Perm [false,true] :=
    (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (by decide)).mpr fun c => by
      cases c <;> simp
  obtain ⟨x,o,s⟩ := some_assembly a (es:=[true,false]) (two.trans (.swap ..)).symm
  refine ⟨x,Z,o,s,n,(Schedule.elementary_iff a).mp h,fun u r t i => k ?_⟩
  obtain ⟨y,p,q⟩ := program_of_trek t.forget
  have w : (pending x).Perm [false,true] := o.2.1.trans two
  have r₀ : ¬ Ready false x := by
    intro r₁
    obtain ⟨⟨_,a₁⟩,_⟩ := s
    obtain ⟨e,-,r₂⟩ := root_blocked (assembled_nodup o) (by rw [w.length_eq]; decide)
    cases e
    · exact r₂ r₁
    · exact r₂ (ready_of_act a₁)
  have key : entered u = [true,false] := by
    cases q with
    | leaf q =>
      have m : (entered u).Perm [false,true] := p.all_edges.1.symm.trans w
      generalize entered u = es at p m
      match es,m with
      | [],m => cases m.length_eq
      | [_],m => cases m.length_eq
      | [true,true],m => exact absurd (m.nodup_iff.mpr (by decide)) (by decide)
      | [true,false],_ => rfl
      | false::_,_ => cases p with | cons a _ => exact (r₀ (ready_of_act a)).elim
      | _::_::_::_,m => cases m.length_eq
  rw [key] at p
  cases q with
  | leaf q => exact Schedule.result_iff.mp ⟨x,_,o,p,iso_trans (related_iff.mp q) i⟩

end PWS.LKStar.Stepwise
