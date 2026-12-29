import ProofsWithoutSyntax.LKStarG12ResolvedMove

/-!
# Compound cuts keep an extra resolved witness

Only one layer of a split is needed. Stable boundary leaves are always
in one of the two projections at a conjunction, including the second
projection of a conjunction below a pending cut.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Outer

open PWS.LKStar.Formula Hughes Hughes.Linking
open Perm (Addr ASeq)

variable {Γ Δ Θ : ASeq} {X : Linking Γ} {Y : Linking Δ} {P : Addr → Prop}
  {p : X.ι → Bool} {q : Y.ι → Bool} {A B D E : Formula} {c i j : Addr} {b : Bool}

lemma plant_context (n : ¬ P c) (l : Loc) (a : P (plant i c b l).1) : P l.1 := by
  by_cases e : l.1 = i
  · simp only [plant,e,ite_true] at a
    exact (n a).elim
  rwa [plant_off e] at a

lemma Extra.left (a : Extra P X p)
    (f : Plant Γ Θ i c false A B) (g : Plant Δ Θ j c true A B)
    (n : ¬ P i) (m : ¬ P c) (ctx : ∀ z, P z → Θ z = Γ z) :
    Extra P (X.conjoin Y f g) (Sum.elim p q) := by
  refine a.move (transfer_left _ _ _ _ n ctx) (fun i => ⟨_,rfl⟩) ?_ ?_ ?_
  · rintro i _ rfl s
    exact plant_context (i:=_) (b:=false) m (X.loc (i,s))
  · rintro i _ k _ rfl rfl s t
    exact (f.adj (X.leaf (i,s)) (X.leaf (k,t))).mp
  · rintro _ _ rfl; rfl

lemma Extra.right (a : Extra P Y q)
    (f : Plant Γ Θ i c false A B) (g : Plant Δ Θ j c true A B)
    (n : ¬ P j) (m : ¬ P c) (ctx : ∀ z, P z → Θ z = Δ z) :
    Extra P (X.conjoin Y f g) (Sum.elim p q) := by
  refine a.move (transfer_right _ _ _ _ n ctx) (fun i => ⟨_,rfl⟩) ?_ ?_ ?_
  · rintro i _ rfl s
    exact plant_context (i:=_) (b:=true) m (Y.loc (i,s))
  · rintro i _ k _ rfl rfl s t
    exact (g.adj (Y.leaf (i,s)) (Y.leaf (k,t))).mp
  · rintro _ _ rfl; rfl

/-- Early couples are tagged false. Some resolved part of the late
state contains a true tag. -/
def Ahead (P : Addr → Prop) (X : Linking Γ) (Y : Linking Δ) : Prop :=
  ∃ p, Tagged X Y p false ∧ Extra P Y p

variable {U V : Linking Γ}

lemma Ahead.keep (a : Ahead P X Y) (K : Set X.ι) : Ahead P (X.keep K) Y := by
  obtain ⟨p,g,h⟩ := a
  exact ⟨p,g.keep K,h⟩

lemma Ahead.pre (a : Ahead P X Y) (e : U.Iso X) : Ahead P U Y := by
  obtain ⟨p,g,h⟩ := a
  exact ⟨p,g.pre e,h⟩

lemma Ahead.sub (a : Ahead P X Y) : Mend.Sub X Y := by
  obtain ⟨_,⟨e,_,k⟩,_⟩ := a
  exact ⟨e,k⟩

theorem Ahead.reduceOr (a : Ahead P U V) (f : Fresh Γ c)
    (h : Γ c = some (conj (disj A B) (conj D E)))
    (away : ∀ z, P z → Elsewhere c z) :
    Ahead P (U.reduceOr f h) (V.reduceOr f h) := by
  have nc : ¬ P c := fun u => elsewhere_self c (away _ u)
  have nl : ¬ P (0::c) := fun u => elsewhere_low c (away _ u)
  have nh : ¬ P (1::c) := fun u => elsewhere_high c (away _ u)
  obtain ⟨p,g,w⟩ := a
  unfold Linking.reduceOr
  refine ⟨_,((g.opened f h false rfl).conjoin ((g.project h true).project _ false) _ _).conjoin
    ((g.project h true).project _ true) _ _,?_⟩
  rcases w.project h nc with e|e
  · refine Extra.left ?_ _ _ nh nh (fun z k => split_ctx _ (away z k))
    exact (e.opened f h rfl nc nl nh).left _ _ nl nl (fun z k => split_ctx _ (away z k))
  · rcases e.project (A:=D) (B:=E) (update_self_eq _) nc with r|r
    · refine Extra.left ?_ _ _ nh nh (fun z k => split_ctx _ (away z k))
      exact r.right _ _ nc nl (fun z k => split_project_ctx _ (away z k))
    · exact r.right _ _ nc nh (fun z k => split_project_ctx _ (away z k))

theorem Ahead.reduceAnd (a : Ahead P U V) (f : Fresh Γ c)
    (h : Γ c = some (conj (conj A B) (disj D E)))
    (away : ∀ z, P z → Elsewhere c z) :
    Ahead P (U.reduceAnd f h) (V.reduceAnd f h) := by
  have nc : ¬ P c := fun u => elsewhere_self c (away _ u)
  have nl : ¬ P (0::c) := fun u => elsewhere_low c (away _ u)
  have nh : ¬ P (1::c) := fun u => elsewhere_high c (away _ u)
  obtain ⟨p,g,w⟩ := a
  unfold Linking.reduceAnd
  refine ⟨_,((g.project h false).project _ true).conjoin
    (((g.project h false).project _ false).conjoin (g.opened f h true rfl) _ _) _ _,?_⟩
  rcases w.project h nc with e|e
  · rcases e.project (A:=A) (B:=B) (update_self_eq _) nc with r|r
    · refine Extra.right ?_ _ _ nh nh (fun z k => split_ctx _ (away z k))
      exact r.left _ _ nc nl (fun z k => split_project_ctx _ (away z k))
    · exact r.left _ _ nc nh (fun z k => split_project_ctx _ (away z k))
  · refine Extra.right ?_ _ _ nh nh (fun z k => split_ctx _ (away z k))
    exact (e.opened f h rfl nc nl nh).right _ _ nl nl (fun z k => split_ctx _ (away z k))

theorem Ahead.finish (a : Ahead P U V) (p : ∀ z, Γ z ≠ none → P z)
    (l : U.Lifts Set.univ) : count U < count V.core := by
  obtain ⟨_,g,M,w,i,m,h⟩ := a
  have t := inside_lifts w.lift (fun u _ => p _ (V.leaf u).live)
  obtain ⟨e,a,k,_⟩ := g.core l
  have missing : ¬ Function.Surjective e := by
    intro r
    obtain ⟨j,v⟩ := r ⟨i,t.sub_hub m⟩
    have b := a j
    rw [v] at b
    exact Bool.false_ne_true (b.symm.trans h)
  exact Fintype.card_lt_of_injective_not_surjective _ k missing

end PWS.LKStar.G12.Outer
