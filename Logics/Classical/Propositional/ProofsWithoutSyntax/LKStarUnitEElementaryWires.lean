import ProofsWithoutSyntax.LKStarUnitECompoundGraph
import ProofsWithoutSyntax.LKStarUnitECompoundPanel

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Elementary

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val)
open PWS.LKStar.Units.Structural.Compound Cell

/-! # Signed drawings and single-wire deletion

A broken tensor input is a temporary deletion request. Each propagation
step crosses one tensor witness and removes just one entire colour.
The mask is cofinite. Wires outside the drawing are immaterial. -/

/-- The wires with an end over a literal leaf of this slot. -/
def lits : Slot → Set ℕ
  | gap _ => ∅
  | hit v => literals v.1 v.2

/-- Each wire with an end over a literal leaf has both ends here. A wire
over a truth leaf has one end and makes no demand. -/
def Paired (l : Rows) : Prop :=
  ∀ x ∈ l, ∀ i ∈ lits x, ∀ s, (i,s) ∈ ends l

def Marked (A : Formula) (w : Marks) : Prop :=
  ∀ x, (x,true) ∈ w → x.ty = A

/-- The two sides of a broken tensor can be visited in either direction. -/
inductive Forced (x : Slot) (l : Rows) (K : Set ℕ) : ℕ → Prop
  | port {u} : u ∈ x.draw.support → u.1 ∈ K → Forced x l K u.1
  | left {y p u} : y ∈ l → p ∈ y.need → u ∈ p.1.support → u.1 ∈ K →
      ¬ touches K p.2 → Forced x l K u.1
  | right {y p u} : y ∈ l → p ∈ y.need → u ∈ p.2.support → u.1 ∈ K →
      ¬ touches K p.1 → Forced x l K u.1

def eraseWire (K : Set ℕ) (i : ℕ) := K \ {i}

variable {x : Slot} {l : Rows} {K J : Set ℕ} {i : ℕ}

lemma Forced.live (h : Forced x l K i) : i ∈ K := by cases h <;> assumption

lemma touch_mono (a : J ⊆ K) (g : Graph ℕ) (h : touches J g) : touches K g := by
  obtain ⟨u,r⟩ := h
  exact ⟨u,keep_token.mpr ⟨(keep_token.mp r).1,a (keep_token.mp r).2⟩⟩

theorem Forced.safe (h : Forced x l K i) (a : J ⊆ K) (c : ClosedAway x l J) :
    J ⊆ eraseWire K i := by
  have n : i ∉ J := by
    intro m
    cases h with
    | port g _ => exact c.1 ⟨_,keep_token.mpr ⟨g,m⟩⟩
    | left y p g _ t => exact t (touch_mono a _ ((c.2 _ y _ p).mp ⟨_,keep_token.mpr ⟨g,m⟩⟩))
    | right y p g _ t => exact t (touch_mono a _ ((c.2 _ y _ p).mpr ⟨_,keep_token.mpr ⟨g,m⟩⟩))
  exact fun _ b => ⟨a b,fun f => n ((Set.mem_singleton_iff.mp f) ▸ b)⟩

theorem settled (a : ∀ i, ¬ Forced x l K i) : ClosedAway x l K := by
  constructor
  · rintro ⟨u,m⟩
    exact a _ (.port (keep_token.mp m).1 (keep_token.mp m).2)
  intro y h p d
  constructor
  · rintro ⟨u,m⟩
    by_contra n
    exact a _ (.left h d (keep_token.mp m).1 (keep_token.mp m).2 n)
  · rintro ⟨u,m⟩
    by_contra n
    exact a _ (.right h d (keep_token.mp m).1 (keep_token.mp m).2 n)

lemma demand_mem {A : Formula} {s : Tree ℕ A} {p : Graph ℕ × Graph ℕ} {u : Token ℕ}
    (a : p ∈ demands A s) (b : u ∈ p.1.support ∨ u ∈ p.2.support) :
    u ∈ (extract A s).support := by
  induction A with
  | lit | top => cases a
  | bot => exact Empty.elim s
  | conj A B i j =>
    obtain ⟨t,m,e⟩ := a
    rw [extract,mem_support_collect]
    refine ⟨t,m,?_⟩
    rw [support_fork,Multiset.mem_add]
    rcases e with rfl|e|e
    · exact b
    · exact .inl (i e)
    · exact .inr (j e)
  | disj A B i j =>
    cases s with
    | left s => simpa [extract,support_fork] using i (s:=s) a
    | right s => simpa [extract,support_fork] using j (s:=s) a
    | both s t =>
      rw [extract,support_fork,Multiset.mem_add]
      exact Or.imp (fun h => i (s:=s) h) (fun h => j (s:=t) h) a

lemma need_mem {y : Slot} {p : Graph ℕ × Graph ℕ} {u : Token ℕ}
    (m : y ∈ l) (d : p ∈ y.need) (h : u ∈ p.1.support ∨ u ∈ p.2.support) : u ∈ ends l := by
  have a : u ∈ y.draw.support := by
    cases y with
    | gap => cases d
    | hit v => exact demand_mem (s:=v.2) d h
  induction l with
  | nil => cases m
  | cons z l ih =>
    rw [ends_cons,Multiset.mem_add]
    rcases List.mem_cons.mp m with rfl|m
    · exact .inl a
    · exact .inr (ih m)

def remaining (x : Slot) (l : Rows) (K : Set ℕ) :=
  ((ends (x :: l)).map Prod.fst).toFinset.filter (· ∈ K)

lemma Forced.mem (h : Forced x l K i) : i ∈ remaining x l K := by
  simp only [remaining,Finset.mem_filter,Multiset.mem_toFinset,Multiset.mem_map,ends_cons,
    Multiset.mem_add]
  refine ⟨?_,h.live⟩
  cases h with
  | port g _ => exact ⟨_,.inl g,rfl⟩
  | left m d b _ _ => exact ⟨_,.inr (need_mem m d (.inl b)),rfl⟩
  | right m d b _ _ => exact ⟨_,.inr (need_mem m d (.inr b)),rfl⟩

theorem Forced.decrease (h : Forced x l K i) :
    (remaining x l (eraseWire K i)).card < (remaining x l K).card := by
  apply Finset.card_lt_card
  constructor
  · intro j b
    obtain ⟨m,t⟩ := Finset.mem_filter.mp b
    exact Finset.mem_filter.mpr ⟨m,t.1⟩
  · intro r
    have u := (Finset.mem_filter.mp (r h.mem)).2
    exact u.2 rfl

end PWS.LKStar.Units.Structural.Elementary
