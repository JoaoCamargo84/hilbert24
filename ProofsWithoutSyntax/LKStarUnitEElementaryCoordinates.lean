import ProofsWithoutSyntax.LKStarUnitEElementaryBoundary
import ProofsWithoutSyntax.LKStarUnitECompoundMeasure

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Elementary

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val)
open PWS.LKStar.Units.Structural.Compound Cell
open PWS.LKStar.Units.Image (Site Annals dual_not_one)
open Ports (flip)

/-! # Correctness of the signed input coordinates

In particular opening does not test for a matching, search for an LK
proof, or assume any graph invariant of the eventual output. -/

variable {Γ : ASeq} {X : Annals Γ} {zs : List Addr} {l : Rows}

lemma indexed_of_sound (h : Sound l) : Indexed l := by
  obtain ⟨n,r⟩ := h.raw
  exact ⟨r.distinct,n,r.labels⟩

/-- A class with two members is a dual pair. -/
lemma class_pair (X : Annals Γ) {u v : X.W} (n : u ≠ v) (r : X.colouring.r u v) :
    colourClass X.colouring u = {u,v} := by
  have mu : u ∈ colourClass X.colouring u := X.colouring.refl _
  have mv : v ∈ colourClass X.colouring u := r
  rcases X.axiomatic u with ⟨x,k,_⟩|⟨p,q,_,k,_⟩
  · rw [k] at mu mv
    exact (n (Eq.trans mu (Eq.symm mv))).elim
  · rw [k] at mu mv ⊢
    rcases mu with rfl|rfl <;> rcases mv with rfl|rfl
    · exact (n rfl).elim
    · rfl
    · exact Set.pair_comm _ _
    · exact (n rfl).elim

/-- A vertex over a literal has a partner of its own colour. -/
lemma mate_exists (X : Annals Γ) (u : X.W) (n : (X.h u).label ≠ .one) :
    ∃ v, u ≠ v ∧ X.colouring.r u v := by
  have mu : u ∈ colourClass X.colouring u := X.colouring.refl _
  rcases X.axiomatic u with ⟨x,k,o⟩|⟨p,q,h,k,_⟩
  · rw [k] at mu
    obtain rfl : u = x := mu
    exact (n o).elim
  · have mp : p ∈ colourClass X.colouring u := by rw [k]; simp
    have mq : q ∈ colourClass X.colouring u := by rw [k]; simp
    rw [k] at mu
    rcases mu with rfl|rfl
    · exact ⟨_,h,mq⟩
    · exact ⟨_,h.symm,mp⟩

lemma same_index {u v : Token ℕ} (h : u.1 = v.1) : u = v ∨ flip u = v := by
  rcases u with ⟨i,_|_⟩ <;> rcases v with ⟨j,_|_⟩ <;> simp_all [Ports.flip]

abbrev Points (l : Rows) := {u // u ∈ ends l}

lemma legal_coords (X : Annals Γ) (e : Points l ≃ X.W)
    (adj : ∀ u v, Wide.Link (live l) u.val v.val ↔ X.C.Adj (e u) (e v))
    (colour : ∀ u v, u.val.1 = v.val.1 ↔ X.colouring.r (e u) (e v)) :
    (∀ ⦃u v⦄, Wide.Link (live l) u v → u.1 ≠ v.1) ∧ NoMatching (live l) := by
  constructor
  · intro x y a h
    let u : Points l := ⟨x,a.mem.1⟩
    let v : Points l := ⟨y,a.mem.2⟩
    exact X.isColouring ((colour u v).mp h) ((adj u v).mp a)
  intro U ne closed bad
  have used (u) (h : u ∈ U) : u ∈ ends l := by
    obtain ⟨_,⟨_,k⟩,_⟩ := bad u h
    exact k.mem.1
  let S : Set X.W := {u | (e.symm u).val ∈ U}
  have mem (u : Points l) : e u ∈ S ↔ u.val ∈ U := by simp [S]
  apply X.isNice.2 S
  · intro u hu
    obtain ⟨a,rfl⟩ := e.surjective u
    have m := (mem a).mp hu
    let b : Points l := ⟨flip a.val,used _ (closed _ m)⟩
    have nab : a ≠ b := by
      intro h
      have k := congrArg (fun p : Points l => p.val.2) h
      change a.val.2 = !a.val.2 at k
      cases h : a.val.2 <;> rw [h] at k <;> cases k
    have k := class_pair X (e.injective.ne nab) ((colour a b).mp rfl)
    refine ⟨by rw [k,Set.ncard_pair (e.injective.ne nab)],?_⟩
    intro w hw
    rw [k] at hw
    rcases hw with rfl|rfl
    · exact hu
    · exact (mem b).mpr (closed _ m)
  constructor
  · obtain ⟨u,h⟩ := ne
    exact ⟨_,(mem ⟨u,used u h⟩).mpr h⟩
  intro u hu
  obtain ⟨a,rfl⟩ := e.surjective u
  obtain ⟨v,⟨hv,h⟩,uniq⟩ := bad a.val ((mem a).mp hu)
  let b : Points l := ⟨v,used _ hv⟩
  refine ⟨e b,⟨(mem b).mpr hv,(adj a b).mp h⟩,?_⟩
  rintro w ⟨hw,k⟩
  obtain ⟨c,rfl⟩ := e.surjective w
  exact congrArg e (Subtype.ext (uniq c.val ⟨(mem c).mp hw,(adj a c).mpr k⟩))

theorem Indexed.sound (h : Indexed l) (n : zs.Nodup) (g : View X zs l) : Sound l := by
  obtain ⟨nd,name,labels⟩ := h
  obtain ⟨t,N,d,e,i,j,r⟩ := g
  let b : Points l ≃ Vertices N :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun u => (d.vertices n u).symm)
  let f := b.trans e
  have col (u v : Points l) : u.val.1 = v.val.1 ↔ X.colouring.r (f u) (f v) := j (b u) (b v)
  have link (u v : Points l) :
      Wide.Link (live l) u.val v.val ↔ X.C.Adj (f u) (f v) := by
    rw [← d.active_live,(d.active_enum n).link]
    exact i (b u) (b v)
  have lab (u : Points l) : (X.h (f u)).label = unitLabel name u.val := by
    obtain ⟨g,m,k⟩ := (r (b u) _ _).mpr ⟨rfl,rfl⟩
    obtain ⟨v,o,rfl⟩ := Option.map_eq_some_iff.mp m
    have mv : v ∈ live l := by
      rw [← d.active_live]
      exact List.mem_filterMap.mpr ⟨_,((d.active_enum n).2 _).mpr (by rw [o]; simp),o⟩
    have s := d.sub t o
    revert k
    change (_ : Token ℕ × PWS.LKStar.Path) ∈ _ → _
    have key : ∀ a : Site Γ, Γ a.z = some v.1 →
        (u.val,a.path) ∈ (graph v).vertices → a.label = unitLabel name u.val := by
      rintro ⟨z,A,q,w⟩ e k
      obtain rfl : A = v.1 := Option.some.inj (q.symm.trans e)
      exact labels v mv _ w k
    exact key (X.h (f u)) s
  have t := legal_coords X f link col
  refine ⟨⟨name,nd,labels,?_,t.1,t.2⟩,?_⟩
  · intro u m some
    let v : Points l := ⟨u,m⟩
    have one : (X.h (f v)).label ≠ .one := by
      rw [lab]
      obtain ⟨c,k⟩ := Option.isSome_iff_exists.mp some
      change unitLabel name u ≠ .one
      cases b : u.2 <;> simp [unitLabel,k,b]
    obtain ⟨w,k,r⟩ := mate_exists X (f v) one
    obtain ⟨a,rfl⟩ := f.surjective w
    rcases same_index ((col v a).mpr r) with c|c
    · exact (k (congrArg f (Subtype.ext c))).elim
    · change flip v.val ∈ ends l
      rw [c]
      exact a.property
  · obtain ⟨u⟩ := X.isCograph.1
    have m := (f.symm u).property
    intro emp
    change (f.symm u).val ∈ bag (live l) at m
    simp [emp,bag] at m

end PWS.LKStar.Units.Structural.Elementary
