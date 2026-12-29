import ProofsWithoutSyntax.LKStarElementaryBoundary
import ProofsWithoutSyntax.LKStarCompoundMeasure

noncomputable section
open scoped Classical

namespace PWS.LKStar.Elementary

open PWS.LKStar.Formula Graph
open Image hiding hit blanks
open Perm (Addr ASeq Val)
open Compound Cell


/-! # Correctness of the signed input coordinates

In particular opening does not test for a matching, search for an LK
proof, or assume any graph invariant of the eventual output. -/

variable {Γ : ASeq} {X : Annals Γ} {zs : List Addr} {l : Rows}

lemma indexed_of_sound (h : Sound l) : Indexed l := by
  obtain ⟨n,r⟩ := h.raw
  exact ⟨r.distinct,n,r.labels⟩

lemma mate_exists (X : Annals Γ) (u : X.W) :
    ∃ v, u ≠ v ∧ colourClass X.colouring u = {u,v} := by
  rcases X.axiomatic u with ⟨_,_,a⟩|⟨p,n,h,k,_⟩
  · exact (label_ne_one _ a).elim
  have m : u ∈ colourClass X.colouring u := X.colouring.refl _
  rw [k] at m
  rcases m with rfl|rfl
  · exact ⟨_,h,k⟩
  · exact ⟨_,h.symm,k.trans (Set.pair_comm _ _)⟩

lemma same_index {u v : Token ℕ} (h : u.1 = v.1) : u = v ∨ Ports.flip u = v := by
  rcases u with ⟨i,_|_⟩ <;> rcases v with ⟨j,_|_⟩ <;> simp_all [Ports.flip]

abbrev Points (l : Rows) := {u // u ∈ ends l}

lemma legal_coords (X : Annals Γ) (e : Points l ≃ X.W)
    (adj : ∀ u v, Image.Link (live l) u.val v.val ↔ X.C.Adj (e u) (e v))
    (colour : ∀ u v, u.val.1 = v.val.1 ↔ X.colouring.r (e u) (e v)) :
    Legal (Image.Link (live l)) := by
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
    obtain ⟨v,h,k⟩ := mate_exists X u
    refine ⟨by rw [k,Set.ncard_pair h],?_⟩
    intro w hw
    obtain ⟨b,rfl⟩ := e.surjective w
    obtain ⟨a,rfl⟩ := e.surjective u
    apply (mem b).mpr
    have m := (mem a).mp hu
    rcases same_index ((colour a b).mpr hw) with k|k
    · exact k ▸ m
    · exact k ▸ closed _ m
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
  obtain ⟨_,N,d,e,i,j,_⟩ := g
  let b : Points l ≃ Vertices N :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun u => (d.vertices n u).symm)
  let f := b.trans e
  have col (u v : Points l) : u.val.1 = v.val.1 ↔ X.colouring.r (f u) (f v) := j (b u) (b v)
  have link (u v : Points l) :
      Image.Link (live l) u.val v.val ↔ X.C.Adj (f u) (f v) := by
    rw [← d.active_live,(d.active_enum n).link]
    exact i (b u) (b v)
  have t := legal_coords X f link col
  refine ⟨⟨name,nd,labels,?_,t.proper,t.nice⟩,?_⟩
  · intro u m
    let v : Points l := ⟨u,m⟩
    obtain ⟨w,k,r⟩ := mate_exists X (f v)
    obtain ⟨a,rfl⟩ := f.surjective w
    have z : f a ∈ colourClass X.colouring (f v) := by rw [r]; simp
    rcases same_index ((col v a).mpr z) with c|c
    · exact (k (congrArg f (Subtype.ext c))).elim
    · change Ports.flip v.val ∈ ends l
      rw [c]
      exact a.property
  · obtain ⟨u⟩ := X.isCograph.1
    have m := (f.symm u).property
    intro emp
    change (f.symm u).val ∈ bag (live l) at m
    simp [emp,bag] at m

end PWS.LKStar.Elementary
