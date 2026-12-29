import ProofsWithoutSyntax.LKStarUnitECutIso

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Atomic

open PWS.LKStar.Units.Image Graph
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)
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
    (n : ∀ w, name L R w = P.d.name (e w))
    (a : ∀ u v, (graphOf L R).Adj u v ↔ P.g.Adj (e u.1,u.2) (e v.1,v.2))
    (b : ∀ (u : Verts L R) (l : P.Live (e u.val.1,u.val.2)),
      Located f (P.tip ⟨(e u.val.1,u.val.2),l⟩) (h.tip u)) :
    Retained P (compose h ok) f := by
  let j : Verts L R ≃ P.V := (e.prodCongr (Equiv.refl Bool)).subtypeEquiv (fun u => by
    change hasEnd (name L R u.1) u.2 = true ↔ hasEnd (P.d.name (e u.1)) u.2 = true
    rw [n])
  let k : Verts L R ≃ P.X.W := j.trans P.d.vertex.symm
  let g : P.X.W → Site Ω := h.tip ∘ k.symm
  refine ⟨g,?_,k,?_,?_,fun u => congrArg h.tip (k.symm_apply_apply u)⟩
  · intro u
    obtain ⟨v,rfl⟩ := k.surjective u
    rw [show g (k v) = h.tip v from congrArg h.tip (k.symm_apply_apply _)]
    exact b v (j v).property
  · intro u v
    change Verts L R at u v
    refine (a u.val v.val).trans ?_
    change P.d.C.Adj (j u).val (j v).val ↔ P.X.C.Adj (P.d.vertex.symm (j u)) (P.d.vertex.symm (j v))
    rw [← P.d.adj,P.d.e_symm,P.d.e_symm]
  · intro u v
    change Verts L R at u v
    change u.val.1 = v.val.1 ↔ P.X.colouring.r (P.d.vertex.symm (j u)) (P.d.vertex.symm (j v))
    rw [P.d.colour,P.d.e_symm,P.d.e_symm]
    exact e.injective.eq_iff.symm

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
  · rintro (i|q)
    · rfl
    · exact (n ⟨q.1⟩).elim
  · rintro ⟨i|q,b⟩ ⟨j|p,c⟩ <;> first | rfl | exact (n ⟨q.1⟩).elim | exact (n ⟨p.1⟩).elim
  · rintro ⟨⟨i|q,b⟩,l⟩ m
    · erw [h.left_tip (w:=⟨old i b,l⟩) (proj_old i b) m]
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

lemma Identity.side (h : Identity L y) {u : L.T} (l : L.Live u) (n : ¬ L.atRoot u) :
    (L.tip ⟨u,l⟩).z = y ∧ (L.tip ⟨u,l⟩).A = .lit L.a (!L.s) ∧ (L.tip ⟨u,l⟩).path = [] := by
  have m := (L.tip ⟨u,l⟩).live
  have e := (h.only _ (by rw [m]; simp)).resolve_left (out_site l n)
  have a := Option.some.inj (m.symm.trans (e.symm ▸ h.other))
  exact ⟨e,a,lit_path a⟩

lemma Port.root_site {u : L.T} (l : L.Live u) (m : L.atRoot u) :
    (L.tip ⟨u,l⟩).A = .lit L.a L.s ∧ (L.tip ⟨u,l⟩).path = [] := by
  have e : (L.tip ⟨u,l⟩).z = L.x := m.2
  have a := Option.some.inj ((L.tip ⟨u,l⟩).live.symm.trans (e.symm ▸ L.lit))
  exact ⟨a,lit_path a⟩

/-- The unique colour of an identity is a pair, so it meets the cut root. -/
lemma Identity.hit (h : Identity L y) (i : L.ι) : L.used i := by
  by_contra n
  have lab {p : Site L.Γ} (d : p.A = .lit L.a (!L.s)) :
      p.label = if !L.s then .neg L.a else .pos L.a := by
    obtain ⟨z,A,m,v⟩ := p
    change A = _ at d
    subst A
    exact Port.lit_label _ _ _
  have live : L.Live (i,false) := rfl
  -- The class cannot be a singleton, since every leaf is a literal.
  have some : ∃ a, L.d.name i = some a := by
    have e := L.d.tip_label ⟨(i,false),live⟩
    by_cases r : L.atRoot (i,false)
    · exact ⟨_,(Port.root_info r).1⟩
    · change (L.tip ⟨(i,false),live⟩).label = _ at e
      rw [lab (h.side live r).2.1] at e
      cases m : L.d.name i with
      | some a => exact ⟨a,rfl⟩
      | none => cases b : L.s <;> simp [unitLabel,m,b] at e
  obtain ⟨a,m⟩ := some
  have l : L.Live (i,L.s) := by
    change hasEnd (L.d.name i) L.s = true
    simp [hasEnd,m]
  have e : (L.tip ⟨(i,L.s),l⟩).label = unitLabel L.d.name (i,L.s) := L.d.tip_label _
  rw [lab (h.side l n).2.1] at e
  cases b : L.s <;> simp [unitLabel,m,b] at e

lemma Identity.live (h : Identity L y) : Nonempty L.Hit := by
  obtain ⟨i,_⟩ := L.d.nice.1.1.some
  exact ⟨⟨i,h.hit i⟩⟩

lemma Identity.eq (h : Identity L y) (i j : L.Hit) : i = j :=
  Subtype.ext (h.single.elim _ _)

lemma Identity.noEdge (h : Identity L y) (u v : L.T) : ¬ L.g.Adj u v :=
  L.d.nice.2.1 (h.single.elim u.1 v.1)

def move (x y : Addr) (z : Addr) := if z = x then y else z

lemma located_hit (h : Frame L R Ω) (idR : Identity R y)
    {u : L.T} (g : L.Live u) (m : L.atRoot u) {v : R.T} (l : R.Live v) (n : ¬ R.atRoot v)
    (k : Ω (R.tip ⟨v,l⟩).z = some (R.tip ⟨v,l⟩).A) :
    Located (move L.x y) (L.tip ⟨u,g⟩) (put (R.tip ⟨v,l⟩) k) := by
  obtain ⟨a,b⟩ := Port.root_site g m
  obtain ⟨z,c,d⟩ := idR.side l n
  have e : (L.tip ⟨u,g⟩).z = L.x := m.2
  exact ⟨z.trans (by simp [move,e]),c.trans (by rw [a,h.atom,h.sign,Bool.not_not]),d.trans b.symm⟩

lemma located_out {u : L.T} (l : L.Live u) (n : ¬ L.atRoot u)
    (m : Ω (L.tip ⟨u,l⟩).z = some (L.tip ⟨u,l⟩).A) :
    Located (move L.x y) (L.tip ⟨u,l⟩) (put (L.tip ⟨u,l⟩) m) :=
  ⟨(ite_eq_right (out_site l n)).symm,rfl,rfl⟩

end PWS.LKStar.Units.Structural.Atomic
