import ProofsWithoutSyntax.LKStarTreeFibre

noncomputable section
open scoped Classical

namespace PWS.LKStar.CutTree

open Image PWS.LKStar.Formula
open Perm (Addr ASeq)

/-! # Numerical consequences of an actual atomic step -/

/-- All vertices at z have their colour partner at i. -/
def Feeds {Γ : ASeq} (X : Annals Γ) (z i : Addr) : Prop :=
  ∀ x y, (X.h x).z = z → x ≠ y → X.colouring.r x y → (X.h y).z = i

namespace Fibre

open Atomic
variable {L R : Port} {Ω : ASeq} {z : Addr} {a : ℕ} {b : Bool}

theorem single (h : Frame L R Ω) (ok : Allowed L R) (n : z ≠ L.x) (g : L.Γ z ≠ none)
    (w : R.mult = 1) : hits (compose h ok) z = hits L.X z := by
  rw [left_hits h ok n g,w,Nat.mul_one,partition]

theorem other (h : Frame L R Ω) (ok : Allowed L R) (g : L.Γ z = some (lit a b))
    (d : a ≠ L.a) : hits (compose h ok) z = hits L.X z := by
  have n : z ≠ L.x := by
    intro eq
    subst z
    exact d (Formula.lit.inj (Option.some.inj (g.symm.trans L.lit))).1
  have zero : Nat.card (Moved L z) = 0 := by
    refine Nat.card_eq_zero.mpr (.inl ?_)
    refine ⟨fun u => ?_⟩
    let P : Port := ⟨L.Γ,z,a,b,g,L.X,L.ι,L.d⟩
    have t : L.d.name u.val.val.1 = a :=
      (Port.root_info (P:=P) (u:=u.val.val) u.val.property).1
    have k : L.d.name u.val.val.1 = L.a :=
      (Port.root_info (P:=L) (u:=(u.val.val.1,L.s)) u.property).1
    exact d (t.symm.trans k)
  rw [left_hits h ok n (by simp [g]),← partition L z,zero,zero_mul]

theorem fed (h : Frame L R Ω) (ok : Allowed L R) (n : z ≠ L.x) (g : L.Γ z ≠ none)
    (w : Feeds L.X z L.x) : hits (compose h ok) z = hits L.X z * R.mult := by
  have zero : Nat.card (Fixed L z) = 0 := by
    refine Nat.card_eq_zero.mpr (.inl ?_)
    refine ⟨fun u => ?_⟩
    let x := u.val.val
    have ne : L.d.e x ≠ L.d.e (Ports.flip x) := by
      intro p
      have t : x.2 = !x.2 := congrArg Prod.snd (L.d.e.injective p)
      cases a : x.2 <;> simp [a] at t
    have k : L.atRoot (Ports.flip x) :=
      w _ _ u.val.property ne ((L.d.colour _ _).mpr rfl)
    exact u.property (Port.used_of (u:=Ports.flip x) k)
  rw [left_hits h ok n g,← partition L z,zero,add_zero,add_zero]

end Fibre

def Node.size (n : Node) := Nat.card n.X.W
def Node.mass (n : Node) := hits n.X

theorem Node.Has.size {n : Node} {Γ : ASeq} {X : Annals Γ} (h : n.Has X) :
    n.size = Nat.card X.W := by
  obtain ⟨_,_,rfl⟩ := h
  rfl

theorem Node.Has.mass {n : Node} {Γ : ASeq} {X : Annals Γ} (h : n.Has X) (z : Addr) :
    n.mass z = hits X z := by
  obtain ⟨_,_,rfl⟩ := h
  rfl

/-- l receives copies of r. These are consequences, never tests on a step. -/
structure Effect (a : ℕ) (i j : Addr) (l r n : Node) : Prop where
  count : n.size + 2 * l.mass i = l.size + l.mass i * r.size
  copy : ∀ {z}, z ≠ j → r.Γ z ≠ none → n.mass z = l.mass i * r.mass z
  single : ∀ {z}, z ≠ i → l.Γ z ≠ none → r.mass j = 1 → n.mass z = l.mass z
  other : ∀ {z c b}, l.Γ z = some (lit c b) → c ≠ a → n.mass z = l.mass z
  fed : ∀ {z}, z ≠ i → l.Γ z ≠ none → Feeds l.X z i → n.mass z = l.mass z * r.mass j

open Atomic (Port Allowed compose)

variable {i j : Addr} {a : ℕ} {b c : Bool} {l r n : Node}

lemma effect (p : l.Γ i = some (lit a b)) (q : r.Γ j = some (lit a c))
    (f : Atomic.Frame (Port.of l.X p) (Port.of r.X q) n.Γ) (g : Compound.Go f n.X) :
    Effect a i j l r n := by
  obtain ⟨ok,k⟩ := g
  let L := Port.of l.X p
  let R := Port.of r.X q
  have x : L.mult = l.mass i := L.mult_eq
  have y : R.mult = r.mass j := R.mult_eq
  constructor
  · have u := Atomic.compose_card f ok
    rw [iso_size k,x] at u
    exact u
  · intro z ne live
    exact (iso_hits k z).symm.trans ((Fibre.right_hits f ok ne live).trans
      (congrArg (· * r.mass z) x))
  · intro z ne live one
    exact (iso_hits k z).symm.trans (Fibre.single f ok ne live (y.trans one))
  · intro z d s t ne
    exact (iso_hits k z).symm.trans (Fibre.other f ok t ne)
  · intro z ne live w
    exact (iso_hits k z).symm.trans ((Fibre.fed f ok ne live w).trans
      (congrArg (l.mass z * ·) y))

theorem effects (h : AtCut (@Compound.Reduce) i j (lit a b) l r n) :
    Effect a i j l r n ∨ Effect a j i r l n := by
  obtain ⟨f,k⟩ := h
  have q : r.Γ j = some (lit a (!b)) := f.second
  rcases (Compound.atomic_agreement f).mp k with x|y
  · exact .inl (effect f.first q (f.atom l.X r.X) x)
  · exact .inr (effect q f.first (f.atom l.X r.X).swap y)

variable {V E : Type} [Fintype V] {D : Diagram V E} {s t : State D} {e : E}

theorem step_effects (k : Step s e t) (u : D.A e = lit a b) :
    Effect a (D.port e false) (D.port e true) (s.side e false) (s.side e true) (t.side e false) ∨
    Effect a (D.port e true) (D.port e false) (s.side e true) (s.side e false) (t.side e false) :=
  effects (b:=b) (u ▸ k.result)

lemma allows {L R : Port} (h : 0 < hits R.X R.x) : Allowed L R := by
  have p : 0 < R.mult := R.mult_eq.symm ▸ h
  exact fun _ => (Nat.card_pos_iff.mp p).1

/-- Each orientation is actually realizable when both cut ports are hit. -/
theorem choose_effects (m : e ∈ s.todo) (u : D.A e = lit a b)
    (x : 0 < (s.side e false).mass (D.port e false))
    (y : 0 < (s.side e true).mass (D.port e true)) :
    (∃ t, Step s e t ∧ Effect a (D.port e false) (D.port e true)
        (s.side e false) (s.side e true) (t.side e false)) ∧
    (∃ t, Step s e t ∧ Effect a (D.port e true) (D.port e false)
        (s.side e true) (s.side e false) (t.side e false)) := by
  let l := s.side e false
  let r := s.side e true
  have f : Compound.Frame l.Γ r.Γ (D.merged s.todo e) (D.port e false) (D.port e true)
      (lit a b) := u ▸ s.frame m
  have q : r.Γ (D.port e true) = some (lit a (!b)) := f.second
  let F := f.atom l.X r.X
  have get (Z : Annals (D.merged s.todo e)) (k : Compound.Reduce f l.X r.X Z) :
      ∃ t, Step s e t ∧ (t.side e false).Has Z := by
    have g : AtCut (@Compound.Reduce) (D.port e false) (D.port e true) (D.A e)
        l r ⟨_,Z,s.merged_target m,k.sound (s.merged_target m).inc l.ok r.ok⟩ := by
      rw [u]
      exact ⟨f,k⟩
    exact (step_iff m Z).mpr ((atCut_has (C:=@Compound.Reduce) (s.frame m)
      (Node.own _)).mp g)
  constructor
  · let k : Allowed (Port.of l.X f.first) (Port.of r.X q) := allows y
    obtain ⟨t,g,h⟩ := get (compose F k) ((Compound.atomic_agreement f).mpr
      (.inl ⟨k,iso_refl _⟩))
    refine ⟨t,g,?_⟩
    obtain ⟨a',h',eq⟩ := h
    rw [eq]
    exact effect f.first q F ⟨k,iso_refl _⟩
  · let k : Allowed (Port.of r.X q) (Port.of l.X f.first) := allows x
    obtain ⟨t,g,h⟩ := get (compose F.swap k) ((Compound.atomic_agreement f).mpr
      (.inr ⟨k,iso_refl _⟩))
    refine ⟨t,g,?_⟩
    obtain ⟨a',h',eq⟩ := h
    rw [eq]
    exact effect q f.first F.swap ⟨k,iso_refl _⟩

end PWS.LKStar.CutTree
