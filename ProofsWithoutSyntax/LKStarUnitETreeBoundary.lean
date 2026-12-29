import ProofsWithoutSyntax.LKStarUnitETreeTag

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.CutTree

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Image (Site Annals JoinOK UnitOK Covers row target joins pairs singles
  joinOK_of_iso)
open PWS.LKStar.Units.Structural.Compound (Target Frame Calculation Lawful Reduce ForestReduce
  WeakReduce Images)
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open PWS.LKStar.CutTree (tag tag_eq Walk IsTree Linked Component links block block_eq
  blocks_finite residual Touch merge_iff merged_iff linked_initial linked_erase component_count)

/-! # The fixed input, component sequents and the external boundary -/

/-- The proof-independent data. An edge has a name in E and two specified
local occurrences. Only the pair (vertex, address) must be distinct. -/
structure Diagram (V E : Type) where
  d : E → Bool → V
  tree : IsTree d
  Γ : V → ASeq
  target : ∀ v, Target (Γ v)
  addr : E → Bool → Addr
  A : E → Formula
  first : ∀ e, Γ (d e false) (addr e false) = some (A e)
  second : ∀ e, Γ (d e true) (addr e true) = some (A e).dual
  distinct : ∀ e b f c, d e b = d f c → addr e b = addr f c → e = f ∧ b = c

variable {V E : Type} {Γ Δ : ASeq}

lemma seq_ext (h : ∀ z A, Γ z = some A ↔ Δ z = some A) : Γ = Δ := by
  funext z
  cases a : Γ z with
  | some A => exact ((h z A).mp a).symm
  | none =>
    cases b : Δ z with
    | none => rfl
    | some A => exact a.symm.trans ((h z A).mpr b)

namespace Diagram

variable (D : Diagram V E)

/-- Original arbitrary Annals proofs. No expansion nets or chosen proof
trees are part of the input. -/
structure Input where
  X : ∀ v, Annals (D.Γ v)
  ok : ∀ v, JoinOK (X v)

variable [Fintype V]

def port (e : E) (b : Bool) := tag (D.d e b) (D.addr e b)

def label (e : E) (b : Bool) := if b then (D.A e).dual else D.A e

/-- A root survives iff every incidence using it is still pending. -/
def Live (R : Finset E) (z : Addr) : Prop := ∀ e b, D.port e b = z → e ∈ R

/-- Collect exactly the still present occurrences of vertices satisfying P. -/
def collect (R : Finset E) (P : V → Prop) : ASeq := fun z =>
  if h : ∃ v x, tag v x = z ∧ P v ∧ D.Live R z then
    D.Γ h.choose h.choose_spec.choose
  else none

def scope (R : Finset E) (u : V) := D.collect R (Linked D.d R u)

/-- Fixed before any run. Even roots with no vertices over them occur here. -/
def Ω : ASeq := D.collect ∅ (fun _ => True)

variable {D} {R : Finset E} {e f : E} {b c : Bool} {u v : V} {x z : Addr} {A : Formula}

@[simp] theorem port_eq : D.port e b = D.port f c ↔ e = f ∧ b = c := by
  refine ⟨fun h => ?_, by rintro ⟨rfl,rfl⟩; rfl⟩
  exact D.distinct _ _ _ _ (tag_eq.mp h).1 (tag_eq.mp h).2

lemma live_port (m : e ∈ R) : D.Live R (D.port e b) :=
  fun _ _ h => (port_eq.mp h).1.symm ▸ m

theorem live_erase : D.Live (R.erase e) z ↔
    D.Live R z ∧ z ≠ D.port e false ∧ z ≠ D.port e true := by
  constructor
  · intro h
    exact ⟨fun i a k => Finset.mem_of_mem_erase (h i a k),
      fun k => Finset.notMem_erase _ _ (h e false k.symm),
      fun k => Finset.notMem_erase _ _ (h e true k.symm)⟩
  · rintro ⟨h,l,r⟩ i a k
    refine Finset.mem_erase.mpr ⟨?_,h i a k⟩
    rintro rfl
    cases a
    · exact l k.symm
    · exact r k.symm

theorem collect_spec {P : V → Prop} : D.collect R P z = some A ↔
    ∃ v x, tag v x = z ∧ P v ∧ D.Live R z ∧ D.Γ v x = some A := by
  unfold collect
  split
  next h =>
    obtain ⟨a,k,m⟩ := h.choose_spec.choose_spec
    refine ⟨fun l => ⟨_,_,a,k,m,l⟩,?_⟩
    rintro ⟨v,x,d,_,_,g⟩
    obtain ⟨p,q⟩ := tag_eq.mp (a.trans d.symm)
    subst x
    subst v
    exact g
  next h =>
    refine ⟨by simp,?_⟩
    rintro ⟨v,x,a,k,m,_⟩
    exact (h ⟨v,x,a,k,m⟩).elim

theorem scope_spec : D.scope R u z = some A ↔
    ∃ v x, tag v x = z ∧ Linked D.d R u v ∧ D.Live R z ∧ D.Γ v x = some A :=
  collect_spec

theorem scope_at : D.scope R u (tag v x) = some A ↔
    Linked D.d R u v ∧ D.Live R (tag v x) ∧ D.Γ v x = some A := by
  rw [scope_spec]
  constructor
  · rintro ⟨w,y,h,k,m,g⟩
    obtain ⟨rfl,rfl⟩ := tag_eq.mp h
    exact ⟨k,m,g⟩
  · exact fun ⟨k,m,g⟩ => ⟨v,x,rfl,k,m,g⟩

theorem external_spec : D.Ω z = some A ↔
    ∃ v x, tag v x = z ∧ D.Γ v x = some A ∧ ∀ e b, (D.d e b,D.addr e b) ≠ (v,x) := by
  rw [Ω,collect_spec]
  constructor
  · rintro ⟨v,x,rfl,_,m,g⟩
    refine ⟨v,x,rfl,g,fun e b h => ?_⟩
    exact Finset.notMem_empty e (m e b (tag_eq.mpr (Prod.mk.inj h)))
  · rintro ⟨v,x,rfl,g,h⟩
    exact ⟨v,x,rfl,trivial,fun e b k => (h e b (Prod.ext (tag_eq.mp k).1
      (tag_eq.mp k).2)).elim,g⟩

theorem scope_initial [Fintype E] (D : Diagram V E) (v : V) :
    D.scope Finset.univ v = tagged v (D.Γ v) := by
  apply seq_ext
  intro z A
  rw [scope_spec]
  constructor
  · rintro ⟨w,x,rfl,k,_,g⟩
    obtain rfl := linked_initial.mp k
    rwa [tagged_at]
  · intro g
    obtain ⟨x,rfl,_⟩ := tagged_live (v:=v) (Γ:=D.Γ v) (z:=z) (by simp [g])
    exact ⟨v,x,rfl,.refl _,fun i _ _ => Finset.mem_univ i,(tagged_at _ _ _).symm.trans g⟩

theorem scope_final (D : Diagram V E) (u : V) : D.scope ∅ u = D.Ω := by
  have h : Linked D.d ∅ u = fun _ => True := by
    funext v
    exact propext (iff_true_intro (D.tree.linked_final u v))
  rw [scope,Ω,h]

lemma scope_incomp (D : Diagram V E) (R : Finset E) (u : V) : Perm.Incomp (D.scope R u) := by
  have len (z) (m : D.scope R u z ≠ none) : z.length = 1 := by
    obtain ⟨_,g⟩ := Option.ne_none_iff_exists'.mp m
    obtain ⟨_,_,rfl,_⟩ := scope_spec.mp g
    rfl
  exact fun _ _ a b h => h.eq_of_length ((len _ a).trans (len _ b).symm)

lemma scope_congr (h : Linked D.d R u v) : D.scope R u = D.scope R v := by
  have a : Linked D.d R u = Linked D.d R v := by
    funext w
    exact propext ⟨fun p => h.symm.trans p,fun p => h.trans p⟩
  rw [scope,scope,a]

theorem port_at (m : e ∈ R) (b : Bool) :
    D.scope R (D.d e b) (D.port e b) = some (D.label e b) := by
  refine scope_at.mpr ⟨.refl _,live_port m,?_⟩
  cases b
  · exact D.first e
  · exact D.second e

/-- A live original occurrence belongs to precisely one quotient vertex. -/
theorem owner (g : D.Γ v x = some A) (m : D.Live R (tag v x)) :
    D.scope R u (tag v x) = some A ↔ block D.d R u = block D.d R v :=
  scope_at.trans ((and_iff_left ⟨m,g⟩).trans block_eq.symm)

theorem scope_disjoint (p : D.scope R u z ≠ none) (q : D.scope R v z ≠ none) :
    Linked D.d R u v := by
  obtain ⟨_,a⟩ := Option.ne_none_iff_exists'.mp p
  obtain ⟨_,b⟩ := Option.ne_none_iff_exists'.mp q
  obtain ⟨w,x,rfl,k,_⟩ := scope_spec.mp a
  exact k.trans (scope_at.mp b).1.symm

lemma not_other (m : e ∈ R) (b : Bool) (k : D.scope R (D.d e b) z ≠ none) :
    z ≠ D.port e (!b) := by
  rintro rfl
  have h := scope_disjoint k (Option.ne_none_iff_exists'.mpr ⟨_,port_at m (!b)⟩)
  cases b
  · exact D.tree.separate m h
  · exact D.tree.separate m h.symm

/-- Every component disjoint from both ends retains its entire sequent. -/
theorem scope_off (h : ¬ Touch D.d R e u) : D.scope (R.erase e) u = D.scope R u := by
  apply seq_ext
  intro z A
  rw [scope_spec,scope_spec]
  constructor
  · rintro ⟨v,x,rfl,p,m,g⟩
    exact ⟨v,x,rfl,(merge_iff.mp p).resolve_right (fun a => h a.1),(live_erase.mp m).1,g⟩
  · rintro ⟨v,x,rfl,p,m,g⟩
    have n (b : Bool) : tag v x ≠ D.port e b := by
      intro eq
      have t : v = D.d e b := (tag_eq.mp eq).1
      subst v
      exact h (by cases b; exact .inl p.symm; exact .inr p.symm)
    exact ⟨v,x,rfl,linked_erase p e,live_erase.mpr ⟨m,n false,n true⟩,g⟩

/-- The new component is the union of the two old contexts, with exactly
the two named occurrences removed. -/
def merged (D : Diagram V E) (R : Finset E) (e : E) :=
  D.scope (R.erase e) (D.d e false)

lemma keep_side (m : e ∈ R) (b : Bool) (n : z ≠ D.port e b)
    (k : D.scope R (D.d e b) z ≠ none) :
    D.merged R e z = D.scope R (D.d e b) z := by
  obtain ⟨A,g⟩ := Option.ne_none_iff_exists'.mp k
  obtain ⟨v,x,rfl,p,l,a⟩ := scope_spec.mp g
  have q := not_other m b k
  rw [g]
  apply scope_at.mpr
  refine ⟨merged_iff.mpr ?_,live_erase.mpr ⟨l,?_⟩,a⟩
  · cases b
    · exact .inl p
    · exact .inr p
  · cases b
    · exact ⟨n,q⟩
    · exact ⟨q,n⟩

theorem frame (D : Diagram V E) (m : e ∈ R) :
    Frame (D.scope R (D.d e false)) (D.scope R (D.d e true))
      (D.merged R e) (D.port e false) (D.port e true) (D.A e) where
  first := port_at m false
  second := port_at m true
  left := keep_side m false
  right := keep_side m true
  apart := fun _ a _ b => D.tree.separate m (scope_disjoint a b)
  cover := by
    intro z k
    obtain ⟨A,g⟩ := Option.ne_none_iff_exists'.mp k
    obtain ⟨v,x,rfl,p,l,a⟩ := scope_spec.mp g
    obtain ⟨live,n,q⟩ := live_erase.mp l
    rcases merged_iff.mp p with h|h
    · exact .inl ⟨n,Option.ne_none_iff_exists'.mpr ⟨_,scope_at.mpr ⟨h,live,a⟩⟩⟩
    · exact .inr ⟨q,Option.ne_none_iff_exists'.mpr ⟨_,scope_at.mpr ⟨h,live,a⟩⟩⟩

end Diagram
end PWS.LKStar.Units.Structural.CutTree
