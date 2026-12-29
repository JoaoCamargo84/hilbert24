import ProofsWithoutSyntax.LKStarDerivationUnitCut
import ProofsWithoutSyntax.LKStarDerivationUnitFigure
import ProofsWithoutSyntax.LKStarUnitEElementaryCoordinates

/-! # Figures of listed drawings

A cut-free derivation is read as a list of drawings, one for each formula
of its sequent. This file compares such a list with a figure. The tokens
of the drawings are the vertices, and a colour is a pair of tokens with
the same index. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Derivation

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open PWS.LKStar.Units.Structural.Compound Cell
open PWS.LKStar.Units.Structural.Gentzen
open PWS.LKStar.Gentzen (Shuffle)
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)

variable {A B : Figure ℕ} {g h : Graph ℕ} {gs hs ks : List (Graph ℕ)}
  {u v w : Token ℕ} {Γ : ASeq} {L M : Seq} {zs : List Addr} {l m : Rows} {X : Annals Γ}

def inks (gs : List (Graph ℕ)) (u : Token ℕ) : Prop := ∃ g ∈ gs, u ∈ g.support
def links (gs : List (Graph ℕ)) (u v : Token ℕ) : Prop := ∃ g ∈ gs, g.Linked u v
def recs (gs : List (Graph ℕ)) (u : Token ℕ) (s : ℕ × Path) : Prop :=
  ∃ g, gs[s.1]? = some g ∧ (u,s.2) ∈ g.vertices

/-- The figure is drawn by the list. The vertices are named by the tokens. -/
structure Named (A : Figure ℕ) (gs : List (Graph ℕ)) (F : A.V → Token ℕ) : Prop where
  inj : Function.Injective F
  range : ∀ u, inks gs u ↔ ∃ a, F a = u
  adj : ∀ a b, A.adj a b ↔ links gs (F a) (F b)
  same : ∀ a b, A.same a b ↔ (F a).1 = (F b).1
  spot : ∀ a s, recs gs (F a) s → A.spot a = s

def Drawn (A : Figure ℕ) (gs : List (Graph ℕ)) : Prop := ∃ F, Named A gs F

@[simp] lemma inks_cons : inks (g::gs) u ↔ u ∈ g.support ∨ inks gs u := by simp [inks]
@[simp] lemma inks_app : inks (gs ++ hs) u ↔ inks gs u ∨ inks hs u := by
  simp [inks,or_and_right,exists_or]
@[simp] lemma links_cons : links (g::gs) u v ↔ g.Linked u v ∨ links gs u v := by simp [links]
@[simp] lemma links_app : links (gs ++ hs) u v ↔ links gs u v ∨ links hs u v := by
  simp [links,or_and_right,exists_or]
@[simp] lemma recs_zero {s : Path} : recs (g::gs) u (0,s) ↔ (u,s) ∈ g.vertices := by simp [recs]
@[simp] lemma recs_succ {k : ℕ} {s : Path} : recs (g::gs) u (k+1,s) ↔ recs gs u (k,s) := by
  simp [recs]

lemma inks_ends : inks (l.map Cell.draw) u ↔ u ∈ ends l := by
  induction l with
  | nil => simp [inks,ends,live,bag]
  | cons x l i => rw [List.map_cons,inks_cons,i,ends_cons,Multiset.mem_add]

lemma recs_ink : inks gs u ↔ ∃ s, recs gs u s := by
  constructor
  · rintro ⟨g,m,k⟩
    obtain ⟨n,e⟩ := List.mem_iff_getElem?.mp m
    obtain ⟨t,r⟩ := mem_support.mp k
    exact ⟨(n,t),g,e,r⟩
  · rintro ⟨s,g,m,k⟩
    exact ⟨g,List.mem_of_getElem? m,mem_support.mpr ⟨_,k⟩⟩

lemma Named.here {F : A.V → Token ℕ} (h : Named A gs F) (a : A.V) :
    recs gs (F a) (A.spot a) := by
  obtain ⟨s,r⟩ := recs_ink.mp ((h.range _).mpr ⟨a,rfl⟩)
  rwa [h.spot a s r]

theorem Drawn.iso (h : Drawn A gs) (k : Drawn B gs) : A.Iso B := by
  obtain ⟨F,h⟩ := h
  obtain ⟨G,k⟩ := k
  have t (a : A.V) : ∃ b, G b = F a := (k.range _).mp ((h.range _).mpr ⟨a,rfl⟩)
  choose e he using t
  have bij : Function.Bijective e := by
    constructor
    · intro a b c
      exact h.inj ((he a).symm.trans ((congrArg G c).trans (he b)))
    · intro b
      obtain ⟨a,c⟩ := (h.range _).mp ((k.range _).mpr ⟨b,rfl⟩)
      exact ⟨a,k.inj ((he a).trans c)⟩
  refine ⟨Equiv.ofBijective e bij,fun u v => ?_,fun u v => ?_,fun u => ?_⟩
  · rw [h.adj,Equiv.ofBijective_apply,Equiv.ofBijective_apply,k.adj,he,he]
  · rw [h.same,Equiv.ofBijective_apply,Equiv.ofBijective_apply,k.same,he,he]
  · rw [Equiv.ofBijective_apply]
    exact k.spot _ _ (he u ▸ h.here u)

theorem Drawn.map (h : Drawn A gs) (k : A.Iso B) : Drawn B gs := by
  obtain ⟨F,h⟩ := h
  obtain ⟨e,a,b,c⟩ := k.symm
  refine ⟨F ∘ e,h.inj.comp e.injective,fun u => (h.range u).trans ?_,
    fun u v => (a u v).trans (h.adj _ _),fun u v => (b u v).trans (h.same _ _),
    fun u s r => (c u).symm.trans (h.spot _ _ r)⟩
  constructor
  · rintro ⟨x,rfl⟩; exact ⟨e.symm x,by simp⟩
  · rintro ⟨x,rfl⟩; exact ⟨e x,rfl⟩

/-- One lemma for all rules with one premise. The vertices, the edges and
the colours stay. Only the places change. -/
theorem Drawn.change (h : Drawn A gs) (k : ℕ × Path → ℕ × Path)
    (i : ∀ u, inks gs u ↔ inks hs u) (l : ∀ u v, links gs u v ↔ links hs u v)
    (r : ∀ u s, recs hs u s → ∃ t, recs gs u t ∧ k t = s) : Drawn (A.move k) hs := by
  obtain ⟨F,h⟩ := h
  refine ⟨F,h.inj,fun u => (i u).symm.trans (h.range u),fun u v => (h.adj u v).trans (l _ _),
    h.same,fun u s q => ?_⟩
  obtain ⟨t,m,rfl⟩ := r _ _ q
  exact congrArg k (h.spot u t m)

/-! ## Combinatorial proofs -/

theorem view_drawn (b : Boundary Γ zs (ctx l)) (h : View X zs l) :
    Drawn (Figure.read zs X) (l.map Cell.draw) := by
  obtain ⟨t,N,d,e,i,j,k⟩ := h
  have n := b.enum.1
  have slot (z : ℕ) (x : Slot) (m : l[z]? = some x) :
      ∃ a, zs[z]? = some a ∧ N a = x.val := by
    have s := congrArg (·[z]?) d.slots
    simp only [List.getElem?_map,m,Option.map_some] at s
    cases q : zs[z]? with
    | none => rw [q] at s; cases s
    | some a => rw [q] at s; exact ⟨a,rfl,Option.some.inj s⟩
  have edge (u v : Token ℕ) : links (l.map Cell.draw) u v ↔ Weak.Edge (Perm.E N) u v := by
    constructor
    · rintro ⟨g,m,q⟩
      obtain ⟨x,m',rfl⟩ := List.mem_map.mp m
      obtain ⟨z,o⟩ := List.mem_iff_getElem?.mp m'
      obtain ⟨a,_,c⟩ := slot z x o
      cases x with
      | gap => simp [Cell.draw,Linked,Graph.empty] at q
      | hit v => exact ⟨a,graph v,by rw [Perm.E,c]; rfl,q⟩
    · rintro ⟨a,g,m,q⟩
      obtain ⟨v,c,rfl⟩ := Option.map_eq_some_iff.mp m
      have r : a ∈ zs := by by_contra k; rw [d.off a k] at c; cases c
      obtain ⟨z,r⟩ := List.mem_iff_getElem?.mp r
      have s := congrArg (·[z]?) d.slots
      simp only [List.getElem?_map,r,Option.map_some,c] at s
      obtain ⟨x,m',o⟩ := Option.map_eq_some_iff.mp s.symm
      cases x with
      | gap => cases o
      | hit w =>
        obtain rfl := Option.some.inj o
        exact ⟨_,List.mem_map_of_mem (f:=Cell.draw) (List.mem_of_getElem? m'),q⟩
  refine ⟨fun a => (e.symm a).1,Subtype.val_injective.comp e.symm.injective,fun u => ?_,
    fun u v => ?_,fun u v => ?_,fun u s r => ?_⟩
  · rw [inks_ends,← d.vertices n u]
    constructor
    · intro m; exact ⟨e ⟨u,m⟩,by simp⟩
    · rintro ⟨a,rfl⟩; exact (e.symm a).2
  · have q := i (e.symm u) (e.symm v)
    erw [e.apply_symm_apply,e.apply_symm_apply] at q
    exact q.symm.trans (edge _ _).symm
  · have q := j (e.symm u) (e.symm v)
    erw [e.apply_symm_apply,e.apply_symm_apply] at q
    exact q.symm
  obtain ⟨g,m,q⟩ := r
  obtain ⟨x,m',rfl⟩ := Option.map_eq_some_iff.mp ((List.getElem?_map ..).symm.trans m)
  obtain ⟨a,c,o⟩ := slot _ x m'
  cases x with
  | gap => simp [Cell.draw,Graph.empty] at q
  | hit v =>
    have y := (k (e.symm u) a s.2).mp ⟨graph v,by rw [Perm.E,o]; rfl,q⟩
    erw [e.apply_symm_apply] at y
    refine Prod.ext ?_ y.2
    change zs.idxOf (X.h u).z = s.1
    rw [show (X.h u).z = a from y.1]
    obtain ⟨z,rfl⟩ := List.getElem?_eq_some_iff.mp c
    exact n.idxOf_getElem _ _

end PWS.LKStar.Units.Structural.Derivation
