import ProofsWithoutSyntax.LKStarUnitEStepwiseReflect

/-! # Finite runs, and the end of a phase

The two one-move theorems are applied along a run. A run that returns
on one side is matched by a run that returns on the other. The names
of the visible moves agree. The condition on send rows holds along
every run that returns, so it removes no completed result. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Stepwise

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Gentzen (Shuffle)
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK Signing)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Compound Cell
open PWS.LKStar.Units.Structural.Gentzen
open PWS.LKStar.Units.Structural.Elementary (Panel Link Branch Redex Tick Steps Fresh SimpleRow Reads joinOrder expose)

variable {A B X Y : Formula} {L M D : Seq} {p q r Q : Code} {n : ℕ} {x y z : Slot}
  {l m d e f k s p' : Rows} {U V S T : Mask} {c c' : Ctl} {a b : Panel} {α β γ : Marks} {w t : Mask}
  {j : Label} {u v : List Label}

/-! ## Runs of a panel -/

/-- The panel has a run to a value. -/
def Returns (a : Panel) : Prop := ∃ p k, Steps a (.val p k)

/-- The state has a run to a finished proof. -/
def Ends (c : Ctl) : Prop := ∃ w r, Run Go w c (.done r)

lemma Run.steps (h : Run Beat u a b) : Steps a b := by
  induction h with
  | nil => exact .refl
  | cons e _ i => exact i.head e.tick

lemma run_of_steps (h : Steps a b) : ∃ u, Run Beat u a b := by
  induction h with
  | refl => exact ⟨_,.nil _⟩
  | tail _ e i =>
    obtain ⟨u,i⟩ := i
    obtain ⟨j,e⟩ := beat_iff.mp e
    exact ⟨_,i.trans (.cons e (.nil _))⟩

lemma steps_reads (h : Steps a (.val p' k)) : Reads a p' k :=
  Elementary.steps_back h (p:=p') (k:=k) ⟨rfl,rfl⟩

lemma live_iff : live l ≠ [] ↔ l.any bit = true := by
  induction l with
  | nil => simp [live]
  | cons x l i =>
    cases x with
    | gap => exact i
    | hit => simp

/-- A row that is swept to an end has a hit. -/
theorem sweep_live {R : Cut} {α : Marks} (h : Sweep forest R A z f α s k) :
    live (input α) ≠ [] := by
  rw [live_iff]
  induction h with
  | one | ax | plugL | plugR => rfl
  | perm e _ i =>
    obtain ⟨a,b,p,_,rfl,rfl,_,_⟩ := e
    unfold input at i ⊢
    rw [← ((p.map Prod.fst).map Prod.fst).any_eq]
    exact i
  | gap _ _ i => exact i
  | par _ i =>
    simp only [input_cons,List.any_cons] at i ⊢
    rw [show (forest.fork _ _) = par _ _ from rfl,bit_par,Bool.or_assoc]
    exact i
  | sum a _ _ i | split a _ i =>
    simp only [input_cons,List.any_cons] at i ⊢
    rw [bit_add a,Bool.or_assoc]
    exact i
  | mix _ _ _ i => rw [input_app,List.any_append,i,Bool.true_or]
  | tensor | fire => rfl

theorem reads_live (h : Reads a s k) : Lively a := by
  induction a generalizing s k with
  | send => exact sweep_live h
  | one _ _ i => obtain ⟨_,_,h,_⟩ := h; exact i h
  | two _ _ _ i j => obtain ⟨_,_,_,_,g,h,_⟩ := h; exact ⟨i g,j h⟩
  | _ => trivial

/-- A send row with no hit is a dead end. -/
theorem Returns.lively (h : Returns a) : Lively a := by
  obtain ⟨_,_,h⟩ := h
  exact reads_live (steps_reads h)

theorem Returns.proper (h : Returns a) : a.proper := by
  obtain ⟨_,_,h⟩ := h
  exact (steps_reads h).proper

lemma Returns.back (h : Returns b) (g : Steps a b) : Returns a := by
  obtain ⟨_,_,h⟩ := h
  exact ⟨_,_,g.trans h⟩

/-- A named move whose target passes the check on send rows. -/
def Kept (j : Label) (a b : Panel) : Prop := Beat j a b ∧ Lively b

lemma Run.forget (h : Run Kept u a b) : Run Beat u a b := h.map id fun g => g.1

/-- The check never removes a move from a run that returns. -/
theorem kept_of_returns (h : Run Beat u a b) (r : Returns b) : Run Kept u a b := by
  induction h with
  | nil => exact .nil _
  | cons e g i => exact .cons ⟨e,(r.back g.steps).lively⟩ (i r)

/-- The moves with a checked target have the same completed runs. -/
theorem kept_iff : Run Kept u a (.val s k) ↔ Run Beat u a (.val s k) :=
  ⟨Run.forget,fun h => kept_of_returns h ⟨_,_,.refl⟩⟩

/-! ## The two simulations along a run -/

theorem forward_run (g : Run Go u c c') (h : Match c a U V) :
    ∃ v b, Run Beat v a b ∧ visible v = visible u ∧ Match c' b U V := by
  induction g generalizing a with
  | nil => exact ⟨[],a,.nil _,rfl,h⟩
  | cons e _ i =>
    obtain ⟨n,b,t,h⟩ := forward e h
    obtain ⟨v,r,hv,_⟩ := t.run
    obtain ⟨v',d,r',hv',h⟩ := i h
    exact ⟨v ++ v',d,r.trans r',by rw [visible_app,hv,hv',← visible_cons],h⟩

theorem reflect_run (g : Run Kept u a b) (h : Match c a U V) :
    ∃ v c', Run Go v c c' ∧ visible v = visible u ∧ Match c' b U V := by
  induction g generalizing c with
  | nil => exact ⟨[],c,.nil _,rfl,h⟩
  | cons e _ i =>
    obtain ⟨n,b,_,t,h⟩ := reflect e.1 h e.2
    obtain ⟨v,r,hv,_⟩ := t.run
    obtain ⟨v',d,r',hv',h⟩ := i h
    exact ⟨v ++ v',d,r.trans r',by rw [visible_app,hv,hv',← visible_cons],h⟩

/-! ## The stable exit -/

/-- The syntax has returned. The panel only has bookkeeping left, and a
present measure bounds it. The finished proof represents its value. -/
theorem exit_left (h : Match (.done r) a U V) : ∃ n l k, n ≤ debt a ∧
    Quiet Beat n a (.val l k) ∧ Rep r (l ++ k) ∧ Within l U ∧ Within k V := by
  obtain ⟨n,l,k,q,t,u,v⟩ := h.finish
  exact ⟨n,l,k,(Nat.le_add_right _ _).trans q.bound,q,t,u,v⟩

/-- The panel has returned. The syntax has already returned as well. -/
theorem exit_right (h : Match c (.val l k) U V) : ∃ r, c = .done r ∧ Rep r (l ++ k) := by
  obtain ⟨r,e,t,_⟩ := h.val
  exact ⟨r,e,t⟩

theorem complete_left (g : Run Go u c (.done r)) (h : Match c a U V) :
    ∃ v l k, Run Beat v a (.val l k) ∧ visible v = visible u ∧ Rep r (l ++ k) := by
  obtain ⟨v,b,o,e,h⟩ := forward_run g h
  obtain ⟨n,l,k,_,q,t,_⟩ := exit_left h
  exact ⟨_,l,k,o.trans q.run,by rw [visible_app,visible_silent,List.append_nil,e],t⟩

theorem complete_right (g : Run Beat u a (.val l k)) (h : Match c a U V) :
    ∃ v r, Run Go v c (.done r) ∧ visible v = visible u ∧ Rep r (l ++ k) := by
  obtain ⟨v,b,o,e,h⟩ := reflect_run (kept_iff.mpr g) h
  obtain ⟨r,rfl,t⟩ := exit_right h
  exact ⟨v,r,o,e,t⟩

/-- A related pair returns on both sides or on neither. This includes
states with a marked blank, from which neither side returns. -/
theorem returns_together (h : Match c a U V) : Ends c ↔ Returns a := by
  constructor
  · rintro ⟨u,r,g⟩
    obtain ⟨_,l,k,g,_⟩ := complete_left g h
    exact ⟨l,k,g.steps⟩
  · rintro ⟨l,k,g⟩
    obtain ⟨u,g⟩ := run_of_steps g
    obtain ⟨v,r,g,_⟩ := complete_right g h
    exact ⟨v,r,g⟩

end PWS.LKStar.Units.Structural.Stepwise
