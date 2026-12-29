import ProofsWithoutSyntax.LKStarDerivationUnitListing

/-! # Coloured graphs over the leaves of a sequent with units

A figure is a coloured graph in which every vertex has a place: the name
of a formula occurrence and the path to a leaf of this formula. In a
derivation the name is the position in the list. A combinatorial proof
gives a figure, and it is determined by its figure up to isomorphism over
the fixed target. The operations of this file mention no derivation, no
row and no expansion tree. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Derivation

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)
open PWS.LKStar.Units.Image (Site FG)
open PWS.LKStar.Units.Image (Annals JoinOK)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open PWS.LKStar.Units.Structural.Gentzen (Boundary)
open PWS.LKStar.Gentzen (Shuffle)

structure Figure (α : Type) where
  V : Type
  adj : V → V → Prop
  same : V → V → Prop
  spot : V → α × Path

namespace Figure

variable {α β γ : Type} {A B C D : Figure α} {Γ : ASeq} {X Y : Annals Γ}
  {zs : List Addr} {L : Seq}

/-- Rename the vertices. Edges, colours and places are kept. -/
def Iso (A B : Figure α) : Prop := ∃ e : A.V ≃ B.V,
  (∀ u v, A.adj u v ↔ B.adj (e u) (e v)) ∧
  (∀ u v, A.same u v ↔ B.same (e u) (e v)) ∧ ∀ u, B.spot (e u) = A.spot u

@[refl] lemma Iso.refl (A : Figure α) : A.Iso A :=
  ⟨.refl _,fun _ _ => .rfl,fun _ _ => .rfl,fun _ => rfl⟩

lemma Iso.symm (h : A.Iso B) : B.Iso A := by
  obtain ⟨e,a,b,c⟩ := h
  refine ⟨e.symm,fun u v => ?_,fun u v => ?_,fun u => ?_⟩
  · simpa using (a (e.symm u) (e.symm v)).symm
  · simpa using (b (e.symm u) (e.symm v)).symm
  · simpa using (c (e.symm u)).symm

lemma Iso.trans (h : A.Iso B) (k : B.Iso C) : A.Iso C := by
  obtain ⟨e,a,b,c⟩ := h
  obtain ⟨f,a',b',c'⟩ := k
  exact ⟨e.trans f,fun _ _ => (a _ _).trans (a' _ _),fun _ _ => (b _ _).trans (b' _ _),
    fun _ => (c' _).trans (c _)⟩

/-! ## Combinatorial proofs -/

/-- Read a combinatorial proof at a fixed enumeration of its target. The
name of a formula is its position in the enumeration. -/
def read (zs : List Addr) (X : Annals Γ) : Figure ℕ :=
  ⟨X.W,X.C.Adj,X.colouring.r,fun v => (zs.idxOf (X.h v).z,(X.h v).path)⟩

lemma site_mem (u : Boundary Γ zs L) (a : PWS.LKStar.Units.Image.Site Γ) : a.z ∈ zs :=
  (u.enum.2 _).mpr (by rw [a.live]; simp)

/-- The figure contains exactly the class over the fixed target. -/
theorem read_iso (u : Boundary Γ zs L) :
    (read zs X).Iso (read zs Y) ↔ X.toData.Iso Y.toData := by
  constructor
  · rintro ⟨e,a,b,c⟩
    refine ⟨e,a,b,fun v => ?_⟩
    obtain ⟨p,q⟩ := Prod.mk.inj (c v)
    exact PWS.LKStar.Units.Image.Site.unique ((List.idxOf_inj (site_mem u _)).mp p) q
  · rintro ⟨e,a,b,c⟩
    refine ⟨e,a,b,fun v => ?_⟩
    have k : Y.h (e v) = X.h v := c v
    change (zs.idxOf (Y.h (e v)).z,(Y.h (e v)).path) = (zs.idxOf (X.h v).z,(X.h v).path)
    rw [k]

/-! ## Operations -/

/-- An axiom. Two vertices of one colour without an edge. -/
def link : Figure ℕ := ⟨Bool,fun _ _ => False,fun _ _ => True,fun b => (if b then 1 else 0,[])⟩

/-- A truth axiom. One vertex with a colour of its own. -/
def dot : Figure ℕ := ⟨Unit,fun _ _ => False,fun _ _ => True,fun _ => (0,[])⟩

/-- The same graph over other places. -/
def move (k : α × Path → β × Path) (A : Figure α) : Figure β :=
  ⟨A.V,A.adj,A.same,fun v => k (A.spot v)⟩

/-- Two graphs side by side. Add every edge between the two graphs whose
ends both lie over formulas with the property P. -/
def glue (P : α → Prop) (A B : Figure α) : Figure α where
  V := A.V ⊕ B.V
  adj
    | .inl u,.inl v => A.adj u v
    | .inr u,.inr v => B.adj u v
    | .inl u,.inr v => P (A.spot u).1 ∧ P (B.spot v).1
    | .inr v,.inl u => P (A.spot u).1 ∧ P (B.spot v).1
  same
    | .inl u,.inl v => A.same u v
    | .inr u,.inr v => B.same u v
    | .inl _,.inr _ => False
    | .inr _,.inl _ => False
  spot := Sum.elim A.spot B.spot

/-- The induced figure on a set of vertices. -/
def only (A : Figure α) (K : Set A.V) : Figure α :=
  ⟨K,fun u v => A.adj u v,fun u v => A.same u v,fun u => A.spot u⟩

lemma Iso.move (h : A.Iso B) (k : α × Path → β × Path) : (A.move k).Iso (B.move k) := by
  obtain ⟨e,a,b,c⟩ := h
  exact ⟨e,a,b,fun u => congrArg k (c u)⟩

lemma move_move (k : α × Path → β × Path) (j : β × Path → γ × Path) (A : Figure α) :
    (A.move k).move j = A.move (j ∘ k) := rfl

lemma move_congr {k j : α × Path → β × Path} (h : ∀ v, k (A.spot v) = j (A.spot v)) :
    A.move k = A.move j := by
  unfold Figure.move
  rw [show (fun v => k (A.spot v)) = fun v => j (A.spot v) from funext h]

lemma Iso.glue (h : A.Iso B) (g : C.Iso D) (P : α → Prop) : (A.glue P C).Iso (B.glue P D) := by
  obtain ⟨e,a,b,c⟩ := h
  obtain ⟨f,a',b',c'⟩ := g
  refine ⟨e.sumCongr f,?_,?_,?_⟩
  · rintro (u|u) (v|v)
    · exact a u v
    · change _ ↔ P (B.spot (e u)).1 ∧ P (D.spot (f v)).1
      rw [c,c']; rfl
    · change _ ↔ P (B.spot (e v)).1 ∧ P (D.spot (f u)).1
      rw [c,c']; rfl
    · exact a' u v
  · rintro (u|u) (v|v)
    · exact b u v
    · exact Iff.rfl
    · exact Iff.rfl
    · exact b' u v
  · rintro (u|u)
    · exact c u
    · exact c' u

/-! ## The part of a figure that satisfies the lifting condition -/

/-- Two literals of one formula of the sequent that are joined in its graph. -/
def Near (L : Seq) (s t : ℕ × Path) : Prop := s.1 = t.1 ∧ ∃ A, L[s.1]? = some A ∧
  ∃ a b : (FG A).V, fmPath A a = s.2 ∧ fmPath A b = t.2 ∧ (FG A).G.Adj a b

/-- K consists of whole colour classes and satisfies the lifting condition
of a skew fibration into the graph of L. -/
def Lifts (L : Seq) (A : Figure ℕ) (K : Set A.V) : Prop :=
  (∀ u ∈ K, ∀ v, A.same u v → v ∈ K) ∧
  ∀ u ∈ K, ∀ t, Near L (A.spot u) t → ∃ v ∈ K, A.adj u v ∧ ¬ Near L (A.spot v) t

/-- The union of all sets of this kind. -/
def safe (L : Seq) (A : Figure ℕ) : Set A.V := {u | ∃ K, Lifts L A K ∧ u ∈ K}

theorem safe_lifts (L : Seq) (A : Figure ℕ) : Lifts L A (safe L A) := by
  constructor
  · rintro u ⟨K,k,m⟩ v e
    exact ⟨K,k,k.1 u m v e⟩
  · rintro u ⟨K,k,m⟩ t e
    obtain ⟨v,n,a,b⟩ := k.2 u m t e
    exact ⟨v,⟨K,k,n⟩,a,b⟩

theorem safe_greatest {A : Figure ℕ} {K : Set A.V} (h : Lifts L A K) : K ⊆ safe L A :=
  fun _ m => ⟨K,h,m⟩

/-- The greatest part of the figure that satisfies the condition. -/
def core (L : Seq) (A : Figure ℕ) : Figure ℕ := A.only (safe L A)

lemma Lifts.map {A B : Figure ℕ} {K : Set A.V} (e : A.V ≃ B.V)
    (a : ∀ u v, A.adj u v ↔ B.adj (e u) (e v)) (b : ∀ u v, A.same u v ↔ B.same (e u) (e v))
    (c : ∀ u, B.spot (e u) = A.spot u) (h : Lifts L A K) : Lifts L B (e.symm ⁻¹' K) := by
  constructor
  · intro u m v s
    refine h.1 _ m _ ((b _ _).mpr ?_)
    simpa using s
  · intro u m t s
    have k := c (e.symm u)
    rw [e.apply_symm_apply] at k
    rw [k] at s
    obtain ⟨v,n,x,y⟩ := h.2 _ m t s
    refine ⟨e v,?_,?_,?_⟩
    · simpa using n
    · simpa using (a _ _).mp x
    · rwa [c]

lemma Iso.core {A B : Figure ℕ} (h : A.Iso B) (L : Seq) : (A.core L).Iso (B.core L) := by
  obtain ⟨e,a,b,c⟩ := h
  have m (u : A.V) : u ∈ safe L A ↔ e u ∈ safe L B := by
    constructor
    · rintro ⟨K,k,m⟩
      exact ⟨_,k.map e a b c,by simpa using m⟩
    · rintro ⟨K,k,m⟩
      refine ⟨_,k.map e.symm (fun u v => ?_) (fun u v => ?_) (fun u => ?_),
        by simpa using m⟩
      · simpa using (a (e.symm u) (e.symm v)).symm
      · simpa using (b (e.symm u) (e.symm v)).symm
      · simpa using (c (e.symm u)).symm
  exact ⟨e.subtypeEquiv m,fun u v => a u.1 v.1,fun u v => b u.1 v.1,fun u => c u.1⟩

/-- If the whole figure satisfies the condition nothing is lost. -/
lemma core_all {A : Figure ℕ} (h : Lifts L A Set.univ) : (A.core L).Iso A := by
  have m (u : A.V) : u ∈ safe L A := safe_greatest h (Set.mem_univ _)
  exact ⟨Equiv.subtypeUnivEquiv m,fun _ _ => .rfl,fun _ _ => .rfl,fun _ => rfl⟩

/-- The figure stays as it is in this case only. -/
theorem core_iff {A : Figure ℕ} [Finite A.V] :
    (A.core L).Iso A ↔ Lifts L A Set.univ := by
  refine ⟨fun h => ?_,core_all⟩
  obtain ⟨e,_⟩ := h
  let f : A.V → A.V := fun u => (e.symm u).1
  have i : Function.Injective f := Subtype.val_injective.comp e.symm.injective
  have k : safe L A = Set.univ := by
    ext u
    refine ⟨fun _ => trivial,fun _ => ?_⟩
    obtain ⟨v,rfl⟩ := Finite.surjective_of_injective i u
    exact (e.symm v).2
  exact k ▸ safe_lifts L A

end Figure

/-! ## Places of the premises in the conclusion -/

/-- A weakening adds one formula in front. -/
def shift (n : ℕ) : ℕ × Path → ℕ × Path := fun s => (n + s.1,s.2)

/-- The premise formula at position k stands at entry k of this list. -/
def moved (s : Shuffle) (n : ℕ) : ℕ × Path → ℕ × Path :=
  fun t => ((s.rev.act (List.range n)).getD t.1 0,t.2)

/-- The first two formulas become the two sides of a disjunction. -/
def pair : ℕ × Path → ℕ × Path
  | (0,s) => (0,false::s)
  | (1,s) => (0,true::s)
  | (k+2,s) => (k+1,s)

/-- The first two formulas are the two copies of a contraction. -/
def fold : ℕ × Path → ℕ × Path
  | (0,s) => (0,s)
  | (1,s) => (0,s)
  | (k+2,s) => (k+1,s)

/-- One premise of a tensor. Its first formula becomes a side of the
conjunction. Its side formulas follow after n others. -/
def enter (b : Bool) (n : ℕ) : ℕ × Path → ℕ × Path
  | (0,s) => (0,b::s)
  | (k+1,s) => (n+k+1,s)

namespace Figure

/-- Mix. The two graphs side by side. -/
def mix (n : ℕ) (A B : Figure ℕ) : Figure ℕ := A.glue (fun _ => False) (B.move (shift n))

/-- Before any deletion: join all vertices over the first formula of one
premise with all vertices over the first formula of the other premise. -/
def fuse (n : ℕ) (A B : Figure ℕ) : Figure ℕ :=
  (A.move (enter false 0)).glue (· = 0) (B.move (enter true n))

variable {A B C D : Figure ℕ}

lemma Iso.mix (h : A.Iso B) (g : C.Iso D) (n : ℕ) : (A.mix n C).Iso (B.mix n D) :=
  h.glue (g.move _) _

lemma Iso.fuse (h : A.Iso B) (g : C.Iso D) (n : ℕ) : (A.fuse n C).Iso (B.fuse n D) :=
  (h.move _).glue (g.move _) _

end Figure
end PWS.LKStar.Units.Structural.Derivation
