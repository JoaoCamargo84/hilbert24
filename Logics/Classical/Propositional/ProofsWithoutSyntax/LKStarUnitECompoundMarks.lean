import ProofsWithoutSyntax.LKStarUnitECompoundFactor

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Compound

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val NetAt)

/-! ## Transporting marked occurrences without conflating identical formulas -/

open Cell
abbrev Mark := Slot × Bool
abbrev Marks := List Mark

def input (w : Marks) := w.map Prod.fst
def stay (w : Marks) := w.filterMap (fun t => if t.2 then none else some t.1)
def Proper (A : Formula) (w : Marks) :=
  ∀ x : Slot, (x,true) ∈ w → x.ty = A ∧ x.val ≠ none

def quiet (l : Rows) : Marks := l.map (·,false)
variable {A : Formula} {x : Slot} {w t : Marks} {l m : Rows}

@[simp] lemma input_cons {b : Bool} : input ((x,b) :: w) = x :: input w := rfl
@[simp] lemma input_app : input (w ++ t) = input w ++ input t := List.map_append
@[simp] lemma stay_app : stay (w ++ t) = stay w ++ stay t := List.filterMap_append
@[simp] lemma stay_false : stay ((x,false) :: w) = x :: stay w := rfl
@[simp] lemma stay_true : stay ((x,true) :: w) = stay w := rfl
@[simp] lemma input_quiet : input (quiet l) = l := by induction l <;> simp_all [input,quiet]
@[simp] lemma stay_quiet : stay (quiet l) = l := by
  induction l with
  | nil => rfl
  | cons x l ih => exact congrArg (List.cons _) ih

@[simp] lemma proper_quiet : Proper A (quiet l) := by simp [Proper,quiet]
@[simp] lemma proper_false : Proper A ((x,false) :: w) ↔ Proper A w := by simp [Proper]
@[simp] lemma proper_true : Proper A ((x,true) :: w) ↔
    (x.ty = A ∧ x.val ≠ none) ∧ Proper A w := by simp [Proper,or_imp,forall_and]; tauto
@[simp] lemma proper_app : Proper A (w ++ t) ↔ Proper A w ∧ Proper A t := by
  simp [Proper,or_imp,forall_and]; tauto

lemma lift_perm {α β : Type} (f : α → β) {s : List α} {k u : List β}
    (e : k.Perm u) (h : s.map f = k) : ∃ r, s.Perm r ∧ r.map f = u := by
  induction e generalizing s with
  | nil => simp_all
  | cons _ _ ih =>
    cases s with
    | nil => cases h
    | cons a s =>
      obtain ⟨x,y⟩ := List.cons.inj h
      obtain ⟨r,b,c⟩ := ih y
      exact ⟨_,b.cons a,congrArg₂ List.cons x c⟩
  | swap x y k =>
    rcases s with _|⟨a,_|⟨b,s⟩⟩ <;> simp at h
    exact ⟨_,.swap b a s,by simp [h]⟩
  | trans _ _ i j =>
    obtain ⟨_,p,u⟩ := i h
    obtain ⟨_,q,v⟩ := j u
    exact ⟨_,p.trans q,v⟩

abbrev Ticket := Mark × Option Slot
def Fits (p : Ticket) : Prop :=
  match p.2 with
  | none => p.1.2 = true
  | some x => p.1.2 = false ∧ x.ty = p.1.1.ty

def Route (w t : Marks) (l m : Rows) :=
  ∃ a b : List Ticket, a.Perm b ∧ (∀ p ∈ a, Fits p) ∧
    a.map Prod.fst = w ∧ b.map Prod.fst = t ∧
    a.filterMap Prod.snd = l ∧ b.filterMap Prod.snd = m

lemma ticket_types {a : List Ticket} (d : ∀ p ∈ a, Fits p) :
    ctx (a.filterMap Prod.snd) = ctx (stay (a.map Prod.fst)) := by
  induction a with
  | nil => rfl
  | cons p a ih =>
    obtain ⟨e,f⟩ := List.forall_mem_cons.mp d
    specialize ih f
    rcases p with ⟨⟨x,b⟩,_|y⟩
    · change b = true at e; subst b; exact ih
    · change b = false ∧ y.ty = x.ty at e
      obtain ⟨rfl,h⟩ := e
      exact congrArg₂ List.cons h ih

lemma get_tickets (e : ctx l = ctx (stay w)) :
    ∃ a : List Ticket, (∀ p ∈ a, Fits p) ∧ a.map Prod.fst = w ∧ a.filterMap Prod.snd = l := by
  induction w generalizing l with
  | nil =>
    cases l with
    | nil => exact ⟨[],by simp,rfl,rfl⟩
    | cons => cases e
  | cons p w ih =>
    rcases p with ⟨x,_|_⟩
    · obtain ⟨y,l,rfl,k,e⟩ := cons_ctx e
      obtain ⟨a,h,rfl,rfl⟩ := ih e
      exact ⟨((x,false),some y)::a,List.forall_mem_cons.mpr ⟨⟨rfl,k⟩,h⟩,rfl,rfl⟩
    · obtain ⟨a,h,rfl,rfl⟩ := ih e
      exact ⟨((x,true),none)::a,List.forall_mem_cons.mpr ⟨rfl,h⟩,rfl,rfl⟩

lemma Route.exists (p : w.Perm t) (e : ctx l = ctx (stay w)) : ∃ m, Route w t l m := by
  obtain ⟨a,h,u,v⟩ := get_tickets e
  obtain ⟨b,q,r⟩ := lift_perm _ p u
  exact ⟨_,a,b,q,h,u,r,v,rfl⟩

lemma Route.spec (h : Route w t l m) : l.Perm m ∧ ctx m = ctx (stay t) := by
  obtain ⟨a,b,p,f,rfl,rfl,rfl,rfl⟩ := h
  exact ⟨p.filterMap _,ticket_types (fun x h => f x (p.mem_iff.mpr h))⟩

end PWS.LKStar.Units.Structural.Compound
