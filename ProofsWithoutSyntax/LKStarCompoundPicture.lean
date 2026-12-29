import ProofsWithoutSyntax.LKStarCompoundLayout

noncomputable section
open scoped Classical

namespace PWS.LKStar.Compound

open PWS.LKStar.Formula Graph
open Image hiding hit blanks
open Perm (Addr ASeq Val NetAt)

/-! ## Comparing the calculated graph with an Annals proof

The vertex set consists of exactly the signed tokens used in the drawing.
No ordering of vertices, wire names, or proof witness on the target is fixed. -/

open Weak (Site Edge Record WPT WProves)
variable {Γ : ASeq} {X Y : Annals Γ} {N M : NetAt ℕ} {zs : List Addr} {l : Rows}
  {t : Perm.PT} {p : WPT} {ι : Type} {f : ι → ℕ} {u v : Token ι}

abbrev Vertices (N : NetAt ℕ) := {u // Used N u}

def Picture (X : Annals Γ) (N : NetAt ℕ) : Prop :=
  ∃ e : Vertices N ≃ X.W,
    (∀ u v, Edge (Perm.E N) u.val v.val ↔ X.C.Adj (e u) (e v)) ∧
    (∀ u v, u.val.1 = v.val.1 ↔ X.colouring.r (e u) (e v)) ∧
    (∀ u z s, Record (Perm.E N) u.val z s ↔ row X.h z (e u) s)

def View (X : Annals Γ) (zs : List Addr) (l : Rows) :=
  FitsAt Γ zs l ∧ ∃ N, Layout zs l N ∧ Picture X N

lemma Picture.iso (a : Picture X N) (b : Picture Y N) : X.toData.Iso Y.toData := by
  obtain ⟨i,r,s,h⟩ := a
  obtain ⟨j,t,u,k⟩ := b
  refine iso_index i j (fun x y => (r x y).symm.trans (t x y))
    (fun x y => (s x y).symm.trans (u x y)) ?_
  intro x
  have q := (k x _ _).mp ((h x _ _).mpr ⟨rfl,rfl⟩)
  exact Site.unique q.1 q.2

lemma Picture.map (a : Picture X N) (e : X.toData.Iso Y.toData) : Picture Y N := by
  obtain ⟨i,r,s,h⟩ := a
  obtain ⟨f,b,c,m⟩ := e
  let g : X.W ≃ Y.W := f
  have eq (x : X.W) : Y.h (g x) = X.h x := m x
  refine ⟨i.trans g,fun u v => (r u v).trans (b _ _),fun u v => (s u v).trans (c _ _),?_⟩
  intro u z w
  simpa only [row,Equiv.trans_apply,eq] using h u z w

theorem View.iso (a : View X zs l) (b : View Y zs l) : X.toData.Iso Y.toData := by
  obtain ⟨_,N,d,i⟩ := a
  obtain ⟨_,M,g,j⟩ := b
  obtain rfl := d.unique g
  exact i.iso j

theorem View.map (a : View X zs l) (e : X.toData.Iso Y.toData) : View Y zs l :=
  let ⟨t,_,d,i⟩ := a
  ⟨t,_,d,i.map e⟩

lemma label_edge {L : Weak.Drawing ι} {M : Weak.Drawing ℕ}
    (i : Function.Injective f) (h : ∀ z, M z = (L z).map (Graph.rename f)) :
    Edge L u v ↔ Edge M (Prod.map f id u) (Prod.map f id v) := by
  have t := i.prodMap (Function.injective_id (α:=Bool))
  have m (g : Graph ι) : (g.rename f).Linked (Prod.map f id u) (Prod.map f id v) ↔
      g.Linked u v :=
    or_congr (reindex_mem (t.prodMap t) (l:=g.edges) (x:=(u,v)))
      (reindex_mem (t.prodMap t) (l:=g.edges) (x:=(v,u)))
  constructor
  · rintro ⟨z,g,a,b⟩
    exact ⟨z,_,by rw [h,a]; rfl,(m g).mpr b⟩
  · rintro ⟨z,g,a,b⟩
    rw [h] at a
    obtain ⟨l,r,rfl⟩ := Option.map_eq_some_iff.mp a
    exact ⟨z,l,r,(m l).mp b⟩

lemma label_record {L : Weak.Drawing ι} {M : Weak.Drawing ℕ} {z : Addr} {s : Path}
    (i : Function.Injective f) (h : ∀ z, M z = (L z).map (Graph.rename f)) :
    Record L u z s ↔ Record M (Prod.map f id u) z s := by
  have t := i.prodMap (Function.injective_id (α:=Bool))
  have m (g : Graph ι) : (Prod.map f id u,s) ∈ (g.rename f).vertices ↔ (u,s) ∈ g.vertices :=
    reindex_mem (t.prodMap Function.injective_id) (l:=g.vertices) (x:=(u,s))
  constructor
  · rintro ⟨g,a,b⟩
    exact ⟨_,by rw [h,a]; rfl,(m g).mpr b⟩
  · rintro ⟨g,a,b⟩
    rw [h] at a
    obtain ⟨l,r,rfl⟩ := Option.map_eq_some_iff.mp a
    exact ⟨l,r,(m l).mp b⟩

def usedEquiv (w : t.WF) {f : t.Wire → ℕ} (i : Function.Injective f) :
    Token t.Wire ≃ Vertices (Perm.annotate t f) :=
  Equiv.ofBijective (fun x => ⟨Prod.map f id x,(annotation_used w i).mpr ⟨x.1,rfl⟩⟩) (by
    constructor
    · exact fun _ _ h => (i.prodMap Function.injective_id) (congrArg Subtype.val h)
    · rintro ⟨⟨n,s⟩,m⟩
      obtain ⟨x,hx⟩ := (annotation_used w i).mp m
      exact ⟨(x,s),Subtype.ext (Prod.ext hx rfl)⟩)

theorem picture_core (hp : WProves p Γ) (k : Weak.core p = t)
    {f : t.Wire → ℕ} (i : Function.Injective f) :
    Picture (Weak.toCombinatorialProof hp) (Perm.annotate t f) := by
  have w : t.WF := k ▸ (Weak.core_proves hp.good).1
  let d := usedEquiv w i
  obtain ⟨e,adj,col,rec⟩ := trace_core hp k (Equiv.refl _)
  have h (z) : Perm.E (Perm.annotate t f) z =
      (Perm.direct t (Equiv.refl _) z).map (Graph.rename f) := by
    rw [← Perm.direct_eq_E w]
    exact Weak.direct_comp t id f z
  refine ⟨d.symm.trans e,?_,?_,?_⟩
  · intro x y
    obtain ⟨u,rfl⟩ := d.surjective x
    obtain ⟨v,rfl⟩ := d.surjective y
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
    exact (label_edge i h (u:=u) (v:=v)).symm.trans (adj u v)
  · intro x y
    obtain ⟨u,rfl⟩ := d.surjective x
    obtain ⟨v,rfl⟩ := d.surjective y
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
    exact i.eq_iff.trans (col u v)
  · intro x z s
    obtain ⟨u,rfl⟩ := d.surjective x
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
    exact (label_record i h (u:=u)).symm.trans (rec u z s)

end PWS.LKStar.Compound
