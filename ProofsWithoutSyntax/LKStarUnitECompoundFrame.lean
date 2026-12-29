import ProofsWithoutSyntax.LKStarUnitECompoundRealize

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Compound

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val NetAt)
open PWS.LKStar.Units.Image (Site Annals JoinOK UnitOK Covers row shape joinOK_of_iso)
open PWS.LKStar.Units.Structural.Image (FiniteRoots)

/-! ## A frame fixes the two removed addresses and every residual address -/

structure Frame (Γ Δ Ω : ASeq) (i j : Addr) (A : Formula) : Prop where
  first : Γ i = some A
  second : Δ j = some A.dual
  left : ∀ {z}, z ≠ i → Γ z ≠ none → Ω z = Γ z
  right : ∀ {z}, z ≠ j → Δ z ≠ none → Ω z = Δ z
  apart : ∀ {z}, z ≠ i → Γ z ≠ none → z ≠ j → Δ z ≠ none → False
  cover : ∀ {z}, Ω z ≠ none → (z ≠ i ∧ Γ z ≠ none) ∨ (z ≠ j ∧ Δ z ≠ none)

structure Target (Γ : ASeq) : Prop where
  inc : Perm.Incomp Γ
  fin : FiniteRoots Γ

variable {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula}
  {zs ws : List Addr} {x : Slot} {l : Rows}

lemma Frame.swap (h : Frame Γ Δ Ω i j A) : Frame Δ Γ Ω j i A.dual where
  first := h.second
  second := by rw [dual_dual,h.first]
  left := h.right
  right := h.left
  apart := fun a b c d => h.apart c d a b
  cover := fun h' => (h.cover h').symm

lemma Frame.finite (h : Frame Γ Δ Ω i j A) (a : Target Γ) (b : Target Δ) :
    FiniteRoots Ω := (a.fin.union b.fin).subset fun _ m =>
  (h.cover m).imp And.right And.right

lemma enumerate_first (a : Target Γ) (h : Γ i = some A) :
    ∃ zs, Enumerates Γ (i :: zs) := by
  obtain ⟨l,e⟩ := enumerate a.fin
  obtain ⟨p,q,rfl⟩ := List.append_of_mem ((e.2 i).mpr (by rw [h]; simp))
  have u : (p ++ i :: q).Perm (i :: (p ++ q)) := List.perm_middle
  exact ⟨_,u.nodup_iff.mp e.1,fun z => u.mem_iff.symm.trans (e.2 z)⟩

lemma tail_enum (e : Enumerates Γ (i :: zs)) (z : Addr) :
    z ∈ zs ↔ z ≠ i ∧ Γ z ≠ none := by
  have n := (List.nodup_cons.mp e.1).1
  constructor
  · intro m; exact ⟨fun r => n (r ▸ m),(e.2 _).mp (List.mem_cons_of_mem _ m)⟩
  · exact fun ⟨a,b⟩ => (List.mem_cons.mp ((e.2 z).mpr b)).resolve_left a

theorem Frame.enumerates (h : Frame Γ Δ Ω i j A)
    (e : Enumerates Γ (i :: zs)) (d : Enumerates Δ (j :: ws)) :
    Enumerates Ω (zs ++ ws) := by
  constructor
  · apply List.nodup_append.mpr
    refine ⟨(List.nodup_cons.mp e.1).2,(List.nodup_cons.mp d.1).2,?_⟩
    intro z l y r eq
    subst y
    obtain ⟨a,b⟩ := (tail_enum e z).mp l
    obtain ⟨c,f⟩ := (tail_enum d z).mp r
    exact h.apart a b c f
  intro z
  rw [List.mem_append,tail_enum e,tail_enum d]
  refine ⟨?_,fun m => h.cover m⟩
  rintro (⟨a,b⟩|⟨a,b⟩)
  · rwa [h.left a b]
  · rwa [h.right a b]

lemma Frame.tail (h : Frame Γ Δ Ω i j A) (e : Enumerates Γ (i :: zs))
    (t : FitsAt Γ (i :: zs) (x :: l)) : x.ty = A ∧ FitsAt Ω zs l := by
  change Γ i :: zs.map Γ = some x.ty :: (ctx l).map some at t
  obtain ⟨a,b⟩ := List.cons.inj t
  refine ⟨Option.some.inj (a.symm.trans h.first),Eq.trans ?_ b⟩
  apply List.map_congr_left
  intro z m
  obtain ⟨n,k⟩ := (tail_enum e z).mp m
  exact h.left n k

/-- Fixed fresh addresses for overlapping input contexts. -/
def fresh (Γ Δ : ASeq) (i j : Addr) : ASeq := fun z =>
  if z ≠ Atomic.tag false i ∧ Atomic.tagged false Γ z ≠ none then Atomic.tagged false Γ z
  else if z ≠ Atomic.tag true j then Atomic.tagged true Δ z else none

theorem fresh_frame (a : Γ i = some A) (b : Δ j = some A.dual) :
    Frame (Atomic.tagged false Γ) (Atomic.tagged true Δ) (fresh Γ Δ i j)
      (Atomic.tag false i) (Atomic.tag true j) A := by
  have d {z} (h : Atomic.tagged false Γ z ≠ none) (k : Atomic.tagged true Δ z ≠ none) :
      False := by
    obtain ⟨_,r,_⟩ := Atomic.tagged_live h
    obtain ⟨_,s,_⟩ := Atomic.tagged_live k
    exact Bool.false_ne_true (Atomic.tag_eq.mp (r.trans s.symm)).1
  refine ⟨by simpa,by simpa,fun h k => by simp [fresh,h,k],?_,fun _ h _ k => d h k,?_⟩
  · intro z m n
    have q : Atomic.tagged false Γ z = none := by by_contra t; exact d t n
    simp [fresh,q,m]
  intro z k
  unfold fresh at k
  split at k
  · exact .inl (by assumption)
  split at k
  · exact .inr ⟨by assumption,k⟩
  exact (k rfl).elim

lemma fresh_incomp (Γ Δ : ASeq) (i j : Addr) : Perm.Incomp (fresh Γ Δ i j) := by
  have len (z) (m : fresh Γ Δ i j z ≠ none) : z.length = 1 := by
    unfold fresh at m
    split at m
    · obtain ⟨_,rfl,_⟩ := Atomic.tagged_live m; rfl
    split at m
    · obtain ⟨_,rfl,_⟩ := Atomic.tagged_live m; rfl
    exact (m rfl).elim
  exact fun _ _ a b e => e.eq_of_length ((len _ a).trans (len _ b).symm)

lemma mapProof_row (X : Annals Γ) (s : Bool) (z : Addr) :
    row (Atomic.mapProof s X).h (Atomic.tag s z) = row X.h z := by
  funext u w
  change (Atomic.tag s (X.h u).z = Atomic.tag s z ∧ (X.h u).path = w) = _
  simp [row,Atomic.tag_eq]

lemma mapProof_join (X : Annals Γ) (s : Bool) (h : JoinOK X) :
    JoinOK (Atomic.mapProof s X) := by
  intro y A m
  obtain ⟨z,rfl,_⟩ := Atomic.tagged_live (i:=s) (Γ:=Γ) (z:=y) (by rw [m]; simp)
  rw [mapProof_row]
  exact h z A ((Atomic.tagged_at _ _ _).symm.trans m)

lemma mapProof_unit (X : Annals Γ) (s : Bool) (h : UnitOK X) :
    UnitOK (Atomic.mapProof s X) := by
  intro y A m
  obtain ⟨z,rfl,_⟩ := Atomic.tagged_live (i:=s) (Γ:=Γ) (z:=y) (by rw [m]; simp)
  rw [mapProof_row]
  exact h z A ((Atomic.tagged_at _ _ _).symm.trans m)

end PWS.LKStar.Units.Structural.Compound
