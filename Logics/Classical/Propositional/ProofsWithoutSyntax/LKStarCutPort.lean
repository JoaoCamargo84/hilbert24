import ProofsWithoutSyntax.LKStarG6MFEliminate
import ProofsWithoutSyntax.Completeness

noncomputable section
open scoped Classical

namespace PWS.LKStar.Atomic

open Image Graph
open Weak (Site target)
open Perm (Addr ASeq)
open Ports (flip)

/-- An arbitrary unit-free Annals proof, with one distinguished literal
root. Signing only chooses names for the given two-element classes. -/
structure Port where
  Γ : ASeq
  x : Addr
  a : ℕ
  s : Bool
  lit : Γ x = some (.lit a s)
  X : Annals Γ
  ι : Type
  [fin : Fintype ι]
  d : Signing X ι

attribute [instance] Port.fin

namespace Port

def of {Γ : ASeq} (X : Annals Γ) {x : Addr} {a : ℕ} {s : Bool}
    (lit : Γ x = some (.lit a s)) : Port :=
  let d := Classical.choice (signing X)
  letI := Fintype.ofInjective (fun i => d.e (i,false))
    (fun _ _ e => congrArg Prod.fst (d.e.injective e))
  ⟨Γ,x,a,s,lit,X,_,d⟩

variable (P : Port)
abbrev T := Token P.ι
abbrev g := P.d.C
abbrev tip := P.d.tips
def atRoot (u : P.T) := (P.tip u).z = P.x
def used (i : P.ι) := P.atRoot (i,P.s)
abbrev Hit := { i // P.used i }
abbrev Rest := { i // ¬ P.used i }
def mult := Nat.card P.Hit

variable {P} {u v : P.T}

lemma lit_label (a : ℕ) (b : Bool) (v : (Weak.FG (.lit a b)).V) :
    (Weak.FG (.lit a b)).label v = if b then .neg a else .pos a := by
  cases b <;> rfl

lemma lit_eq (a : ℕ) (b : Bool) (v w : (Weak.FG (.lit a b)).V) : v = w := by
  cases b <;> exact Subsingleton.elim (α:=Unit) v w

lemma root_info (h : P.atRoot u) : P.d.name u.1 = P.a ∧ u.2 = P.s := by
  have l : (P.tip u).label = litLabel P.d.name u := P.d.label _
  have z : (P.tip u).z = P.x := h
  generalize P.tip u = p at l z
  obtain ⟨y,A,m,w⟩ := p
  change y = P.x at z
  subst y
  have eq := Option.some.inj (m.symm.trans P.lit)
  subst A
  change (Weak.FG (.lit P.a P.s)).label w = _ at l
  rw [lit_label] at l
  cases e : P.s <;> cases f : u.2 <;>
    simp [litLabel,e,f] at l ⊢ <;> exact l.symm

lemma used_of (h : P.atRoot u) : P.used u.1 := by
  unfold used
  rwa [← (root_info h).2,Prod.mk.eta]

lemma isolated (h : P.atRoot u) : ¬ P.g.Adj u v := by
  intro e
  have adj := P.d.hom e
  change (target P.Γ).Adj (P.tip u) (P.tip v) at adj
  have z : (P.tip u).z = P.x := h
  generalize P.tip u = p at z adj
  generalize P.tip v = q at adj
  cases adj with
  | @here y A m a b k =>
    change y = P.x at z
    subst y
    have eq := Option.some.inj (m.symm.trans P.lit)
    subst A
    have r := lit_eq P.a P.s a b
    subst b
    exact (Weak.FG _).G.irrefl k

lemma partner_out (h : P.atRoot u) : ¬ P.atRoot (flip u) := by
  intro k
  have e := (root_info k).2.trans (root_info h).2.symm
  change (!u.2) = u.2 at e
  cases f : u.2 <;> simp [f] at e

lemma unique_partner (P : Port) (u : P.T) :
    ∃! w, w ≠ P.d.e u ∧ P.X.colouring.r (P.d.e u) w := by
  refine ⟨P.d.e (flip u),⟨?_,(P.d.colour _ _).mpr rfl⟩,?_⟩
  · intro m
    have e := congrArg Prod.snd (P.d.e.injective m)
    rcases u with ⟨i,_|_⟩ <;> cases e
  · rintro w ⟨n,m⟩
    obtain ⟨v,rfl⟩ := P.d.e.surjective w
    have k := (P.d.colour _ _).mp m
    rcases u with ⟨i,_|_⟩ <;> rcases v with ⟨j,_|_⟩ <;>
      change i = j at k <;> subst j <;> first | rfl | exact (n rfl).elim

/-- Identifies the indices with exactly the preimage in the original proof. -/
def fibre (P : Port) : P.Hit ≃ {v // (P.X.h v).z = P.x} :=
  Equiv.ofBijective (fun i => ⟨P.d.e (i.val,P.s),i.property⟩) (by
    constructor
    · intro i j h
      exact Subtype.ext (congrArg Prod.fst (P.d.e.injective (congrArg Subtype.val h)))
    · rintro ⟨w,m⟩
      obtain ⟨u,rfl⟩ := P.d.e.surjective w
      have h : P.atRoot u := m
      refine ⟨⟨u.1,used_of h⟩,Subtype.ext ?_⟩
      change P.d.e (u.1,P.s) = P.d.e u
      rw [← (root_info h).2,Prod.mk.eta])

lemma mult_eq (P : Port) : P.mult = Nat.card {v // (P.X.h v).z = P.x} :=
  Nat.card_congr P.fibre

end Port

/-- The two contexts survive verbatim. This definition allows a removed
address on one side to be used in the other context. -/
structure Frame (L R : Port) (Ω : ASeq) : Prop where
  atom : L.a = R.a
  sign : R.s = !L.s
  left : ∀ {z}, z ≠ L.x → L.Γ z ≠ none → Ω z = L.Γ z
  right : ∀ {z}, z ≠ R.x → R.Γ z ≠ none → Ω z = R.Γ z
  apart : ∀ {z}, z ≠ L.x → L.Γ z ≠ none → z ≠ R.x → R.Γ z ≠ none → False
  cover : ∀ {z}, Ω z ≠ none → (z ≠ L.x ∧ L.Γ z ≠ none) ∨ (z ≠ R.x ∧ R.Γ z ≠ none)

variable {L R : Port} {Ω : ASeq}

theorem Frame.swap (h : Frame L R Ω) : Frame R L Ω where
  atom := h.atom.symm
  sign := by simp [h.sign]
  left := h.right
  right := h.left
  apart := fun a b c d => h.apart c d a b
  cover := fun m => (h.cover m).symm

/-- The orientation erases the right input if the left cut root is
unused. When both are unused either orientation is available. -/
def Allowed (L R : Port) : Prop := Nonempty L.Hit → Nonempty R.Hit

lemma choose_side (L R : Port) : Allowed L R ∨ Allowed R L := by
  by_cases m : Nonempty R.Hit
  · exact Or.inl (fun _ => m)
  exact Or.inr (fun a => (m a).elim)

end PWS.LKStar.Atomic
