import ProofsWithoutSyntax.LKStarCutIso

noncomputable section
open scoped Classical

namespace PWS.LKStar.Atomic

open Image Graph
open Weak (Site target)
open Perm (Addr ASeq)
open Ports (flip)

variable {L R L' R' : Port} {Ω : ASeq}

/-! ## Unused roots and identity interfaces -/

def rebase (P : Port) (f : P.X.W → Site Ω) : CPData (target Ω) Site.label where
  W := P.X.W
  C := P.X.C
  colouring := P.X.colouring
  h := f

def Located {Γ : ASeq} (f : Addr → Addr) (u : Site Γ) (v : Site Ω) : Prop :=
  v.z = f u.z ∧ v.A = u.A ∧ v.path = u.path

/-- The old proof with unchanged source, colours and leaf positions,
viewed over the specified residual target via the root map f. -/
def Retained (P : Port) (Z : Annals Ω) (f : Addr → Addr) : Prop :=
  ∃ g : P.X.W → Site Ω, (∀ u, Located f (P.X.h u) (g u)) ∧
    Z.toData.Iso (rebase P g)

lemma retained_of_wires (h : Frame L R Ω) (ok : Allowed L R) (P : Port)
    (f : Addr → Addr) (e : Wires L R ≃ P.ι)
    (a : ∀ u v, (graphOf L R).Adj u v ↔ P.g.Adj (e u.1,u.2) (e v.1,v.2))
    (b : ∀ u : Ends L R, Located f (P.tip (e u.1,u.2)) (h.tip u)) :
    Retained P (compose h ok) f := by
  let j : Ends L R ≃ P.X.W := (e.prodCongr (Equiv.refl Bool)).trans P.d.e
  let g : P.X.W → Site Ω := h.tip ∘ j.symm
  refine ⟨g,?_,j,a,?_,fun u => congrArg h.tip (j.symm_apply_apply u)⟩
  · intro u
    obtain ⟨v,rfl⟩ := j.surjective u
    rw [show g (j v) = h.tip v from congrArg h.tip (j.symm_apply_apply _)]
    exact b v
  · intro u v
    exact (e.injective.eq_iff (a:=u.1) (b:=v.1)).symm.trans
      (P.d.colour (e u.1,u.2) (e v.1,v.2)).symm

lemma Port.missing (n : ¬ Nonempty L.Hit) (i : L.ι) : ¬ L.used i :=
  fun m => n ⟨⟨i,m⟩⟩

def dropEmpty (L R : Port) (n : ¬ Nonempty L.Hit) : Wires L R ≃ L.ι where
  toFun := Sum.elim Subtype.val (fun q => False.elim (n ⟨q.1⟩))
  invFun := fun i => .inl ⟨i,Port.missing n i⟩
  left_inv := by rintro (i|q); · rfl
                 exact (n ⟨q.1⟩).elim
  right_inv := fun _ => rfl

theorem erasure (h : Frame L R Ω) (ok : Allowed L R) (n : ¬ Nonempty L.Hit) :
    Retained L (compose h ok) id := by
  apply retained_of_wires h ok L id (dropEmpty L R n)
  · rintro ⟨i|q,b⟩ ⟨j|p,c⟩ <;> first | rfl | exact (n ⟨q.1⟩).elim | exact (n ⟨p.1⟩).elim
  · rintro ⟨i|q,b⟩
    · erw [h.left_tip (proj_old i b)]
      exact ⟨rfl,rfl,rfl⟩
    exact (n ⟨q.1⟩).elim

/-- An identity has exactly one colour and only the two literal roots. -/
structure Identity (L : Port) (y : Addr) : Prop where
  single : Subsingleton L.ι
  other : L.Γ y = some (.lit L.a (!L.s))
  only : ∀ z, L.Γ z ≠ none → z = L.x ∨ z = y

variable {y : Addr}

lemma lit_path {Γ : ASeq} {a : ℕ} {s : Bool} {p : Site Γ}
    (e : p.A = .lit a s) : p.path = [] := by
  rcases p with ⟨z,A,m,v⟩
  change A = _ at e
  subst A
  rfl

lemma Identity.side (h : Identity L y) {u : L.T} (n : ¬ L.atRoot u) :
    (L.tip u).z = y ∧ (L.tip u).A = .lit L.a (!L.s) ∧ (L.tip u).path = [] := by
  have m := (L.tip u).live
  have e := (h.only _ (by rw [m]; simp)).resolve_left n
  have a := Option.some.inj (m.symm.trans (e.symm ▸ h.other))
  exact ⟨e,a,lit_path a⟩

lemma Port.root_site {u : L.T} (m : L.atRoot u) :
    (L.tip u).A = .lit L.a L.s ∧ (L.tip u).path = [] := by
  have e : (L.tip u).z = L.x := m
  have a := Option.some.inj ((L.tip u).live.symm.trans (e.symm ▸ L.lit))
  exact ⟨a,lit_path a⟩

lemma Identity.hit (h : Identity L y) (i : L.ι) : L.used i := by
  by_contra n
  have a := (h.side (u:=(i,L.s)) n).2.1
  have e : (L.tip (i,L.s)).label = litLabel L.d.name (i,L.s) := L.d.label _
  have k : ∀ p : Site L.Γ, p.A = .lit L.a (!L.s) →
      p.label = if !L.s then .neg L.a else .pos L.a := by
    rintro ⟨z,A,m,v⟩ d
    change A = _ at d
    subst A
    exact Port.lit_label _ _ _
  rw [k _ a] at e
  cases b : L.s <;> simp [litLabel,b] at e

lemma Identity.live (h : Identity L y) : Nonempty L.Hit := by
  obtain ⟨i,_⟩ := L.d.nice.1.1.some
  exact ⟨⟨i,h.hit i⟩⟩

lemma Identity.eq (h : Identity L y) (i j : L.Hit) : i = j :=
  Subtype.ext (h.single.elim _ _)

lemma Identity.noEdge (h : Identity L y) (u v : L.T) : ¬ L.g.Adj u v :=
  L.d.nice.2.1 (h.single.elim u.1 v.1)

def move (x y : Addr) (z : Addr) := if z = x then y else z

lemma located_hit (h : Frame L R Ω) (idR : Identity R y)
    {u : L.T} (m : L.atRoot u) {v : R.T} (n : ¬ R.atRoot v)
    (k : Ω (R.tip v).z = some (R.tip v).A) :
    Located (move L.x y) (L.tip u) (put (R.tip v) k) := by
  obtain ⟨a,b⟩ := Port.root_site m
  obtain ⟨z,c,d⟩ := idR.side n
  have e : (L.tip u).z = L.x := m
  exact ⟨z.trans (by simp [move,e]),c.trans (by rw [a,h.atom,h.sign,Bool.not_not]),d.trans b.symm⟩

lemma located_out {u : L.T} (n : ¬ L.atRoot u)
    (m : Ω (L.tip u).z = some (L.tip u).A) :
    Located (move L.x y) (L.tip u) (put (L.tip u) m) := ⟨(ite_eq_right n).symm,rfl,rfl⟩

end PWS.LKStar.Atomic
