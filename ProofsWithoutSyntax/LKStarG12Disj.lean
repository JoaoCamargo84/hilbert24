import ProofsWithoutSyntax.LKStarG12Statements

/-!
# d2 · The permutations of ∨ keep exactly the ∧-skeleton

`turn`: a derivation of a sequent with the disjunction X is joined to one whose last rule is on X.
An ∨ that no axiom uses is added over an axiom and then moved down. `lower` does the same for a
conjunction that is already the last rule of the skeleton. Two derivations with one skeleton are
joined by induction on the second (`joined`).
-/

namespace PWS.LKStar.G12.G3p

open Converse (Pos)
open PWS.LKStar.Formula

variable {Γ : List Formula} {S : Set Pos} {X Y p q : Pos} {d d' t t' : Der} {A B : Formula}

/-- No formula of the sequent lies in another. -/
def Anti (S : Set Pos) : Prop := ∀ X ∈ S, ∀ Y ∈ S, X <+: Y → X = Y

lemma anti_roots (Γ : List Formula) : Anti (roots Γ) := by
  rintro _ ⟨k,-,rfl⟩ _ ⟨l,-,rfl⟩ h
  simpa using h

lemma Anti.sub {T : Set Pos} (h : Anti S) (hX : X ∈ S) (hT : ∀ Y ∈ T, ∃ i, Y = X ++ [i]) :
    Anti (S \ {X} ∪ T) := by
  have flat {Y Z : Pos} {i : ℕ} (e : Y = X ++ [i]) (hZ : Z ∈ S) (hn : Z ≠ X) :
      ¬ Y <+: Z ∧ ¬ Z <+: Y := by
    subst e
    refine ⟨fun k => hn (h X hX Z hZ ((List.prefix_append _ _).trans k)).symm,fun k => ?_⟩
    rcases List.prefix_concat_iff.mp k with k|k
    · subst k
      have := h X hX _ hZ (List.prefix_append _ _)
      simp at this
    · exact hn (h Z hZ X hX k)
  rintro Y (⟨hY,nY⟩|hY) Z (⟨hZ,nZ⟩|hZ) k
  · exact h Y hY Z hZ k
  · obtain ⟨i,e⟩ := hT Z hZ
    exact ((flat e hY nY).2 k).elim
  · obtain ⟨i,e⟩ := hT Y hY
    exact ((flat e hZ nZ).1 k).elim
  · obtain ⟨i,rfl⟩ := hT Y hY
    obtain ⟨j,rfl⟩ := hT Z hZ
    exact k.eq_of_length (by simp)

lemma Anti.or (h : Anti S) (hX : X ∈ S) : Anti (S \ {X} ∪ {X ++ [0],X ++ [1]}) :=
  h.sub hX (by rintro Y (rfl|rfl) <;> exact ⟨_,rfl⟩)

lemma Anti.and (h : Anti S) (hX : X ∈ S) (i : ℕ) : Anti (S \ {X} ∪ {X ++ [i]}) :=
  h.sub hX (by rintro Y rfl; exact ⟨_,rfl⟩)

/-- Replacing X and then Y is replacing Y and then X. -/
lemma swap_set {T U : Set Pos} (h : Anti S) (hX : X ∈ S) (hY : Y ∈ S) (n : X ≠ Y)
    (hT : ∀ Z ∈ T, ∃ i, Z = X ++ [i]) (hU : ∀ Z ∈ U, ∃ i, Z = Y ++ [i]) :
    (S \ {X} ∪ T) \ {Y} ∪ U = (S \ {Y} ∪ U) \ {X} ∪ T := by
  have a : Y ∉ T := fun k => by
    obtain ⟨i,e⟩ := hT Y k
    exact n (h X hX Y hY (e ▸ List.prefix_append _ _))
  have b : X ∉ U := fun k => by
    obtain ⟨i,e⟩ := hU X k
    exact n (h Y hY X hX (e ▸ List.prefix_append _ _)).symm
  ext Z
  simp only [Set.mem_union,Set.mem_sdiff,Set.mem_singleton_iff]
  have : Z ∈ T → Z ≠ Y := fun k e => a (e ▸ k)
  have : Z ∈ U → Z ≠ X := fun k e => b (e ▸ k)
  tauto

lemma stem_or (X : Pos) : ∀ Z ∈ ({X ++ [0],X ++ [1]} : Set Pos), ∃ i, Z = X ++ [i] := by
  rintro Z (rfl|rfl) <;> exact ⟨_,rfl⟩

lemma stem_and (X : Pos) (i : ℕ) : ∀ Z ∈ ({X ++ [i]} : Set Pos), ∃ i, Z = X ++ [i] := by
  rintro Z rfl; exact ⟨_,rfl⟩

/-- Paths of derivations of S. -/
abbrev Path (Γ : List Formula) (S : Set Pos) := MixFree.PathIn (Proves Γ S) OrStep

lemma Path.start (h : Proves Γ S d) : Path Γ S d d := ⟨h,h,.refl _⟩

lemma Path.or (hX : X ∈ S) (e : look Γ X = some (disj A B))
    (k : Path Γ (S \ {X} ∪ {X ++ [0],X ++ [1]}) t t') : Path Γ S (.or X t) (.or X t') :=
  k.map (Der.or X) (fun _ h => .or hX e h) (fun s => .or X s)

lemma Path.and {l l' r r' : Der} (hX : X ∈ S) (e : look Γ X = some (conj A B))
    (k : Path Γ (S \ {X} ∪ {X ++ [0]}) l l') (j : Path Γ (S \ {X} ∪ {X ++ [1]}) r r') :
    Path Γ S (.and X l r) (.and X l' r') :=
  (k.map (fun u => Der.and X u r) (fun _ h => .and hX e h j.1) (fun s => .left X r s)).trans
    (j.map (Der.and X l') (fun _ h => .and hX e k.2.1 h) (fun s => .right X l' s))

/-- An ∨ on X can be added over an axiom. -/
lemma ax_or (h : Anti S) (hX : X ∈ S) (e : look Γ X = some (disj A B))
    (k : Proves Γ S (.ax p q)) : Path Γ S (.ax p q) (.or X (.ax p q)) := by
  cases k with
  | ax hp hq ep eq =>
    have np : p ≠ X := by rintro rfl; simp [ep] at e
    have nq : q ≠ X := by rintro rfl; simp [eq] at e
    refine (MixFree.PathIn.single (.or hX e (.ax (.inl ⟨hp,np⟩) (.inl ⟨hq,nq⟩) ep eq))
      (.ax hp hq ep eq) (.unused ?_)).symm
    rintro (u|u)
    · exact np (h X hX p hp u).symm
    · exact nq (h X hX q hq u).symm

/-- Every ∨ of the sequent can be made the last rule. -/
theorem turn (h : Anti S) (k : Proves Γ S d) (hX : X ∈ S) (e : look Γ X = some (disj A B)) :
    ∃ t, Path Γ S d (.or X t) := by
  induction k with
  | ax hp hq ep eq => exact ⟨_,ax_or h hX e (.ax hp hq ep eq)⟩
  | @or S Y A' B' t hY eY k ih =>
    by_cases n : X = Y
    · subst n; exact ⟨t,.start (.or hY eY k)⟩
    obtain ⟨u,j⟩ := ih (h.or hY) (.inl ⟨hX,n⟩)
    refine ⟨.or Y u,(j.or hY eY).trans ?_⟩
    have p := j.2.1
    cases p with
    | or _ _ p =>
      rw [swap_set h hY hX (Ne.symm n) (stem_or Y) (stem_or X)] at p
      exact .single (.or hY eY j.2.1) (.or hX e (.or (.inl ⟨hY,Ne.symm n⟩) eY p)) (.orOr Y X u)
  | @and S Y A' B' l r hY eY k k' ih ih' =>
    have n : X ≠ Y := by rintro rfl; simp [eY] at e
    obtain ⟨u,j⟩ := ih (h.and hY 0) (.inl ⟨hX,n⟩)
    obtain ⟨v,j'⟩ := ih' (h.and hY 1) (.inl ⟨hX,n⟩)
    refine ⟨.and Y u v,(j.and hY eY j').trans ?_⟩
    have p := j.2.1
    have p' := j'.2.1
    cases p with
    | or _ _ p =>
    cases p' with
    | or _ _ p' =>
      rw [swap_set h hY hX (Ne.symm n) (stem_and Y _) (stem_or X)] at p p'
      exact .single (.and hY eY j.2.1 j'.2.1)
        (.or hX e (.and (.inl ⟨hY,Ne.symm n⟩) eY p p')) (.andOr Y X u v)

/-- The last ∧ of the skeleton can be made the last rule if its formula is in the sequent. -/
theorem lower {k l : Skeleton} (h : Anti S) (j : Proves Γ S d) (hY : Y ∈ S)
    (e : look Γ Y = some (conj A B)) (s : d.skeleton = .and Y k l) :
    ∃ u v, Path Γ S d (.and Y u v) := by
  induction j with
  | ax => cases s
  | @or S X A' B' t hX eX j ih =>
    have n : Y ≠ X := by rintro rfl; simp [eX] at e
    obtain ⟨u,v,m⟩ := ih (h.or hX) (.inl ⟨hY,n⟩) s
    refine ⟨.or X u,.or X v,(m.or hX eX).trans ?_⟩
    have p := m.2.1
    cases p with
    | and _ e' p p' =>
      rw [swap_set h hX hY (Ne.symm n) (stem_or X) (stem_and Y _)] at p p'
      exact (MixFree.PathIn.single
        (.and hY e' (.or (.inl ⟨hX,Ne.symm n⟩) eX p) (.or (.inl ⟨hX,Ne.symm n⟩) eX p'))
        (.or hX eX m.2.1) (.andOr Y X u v)).symm
  | @and S X A' B' u v hX eX j j' =>
    cases s
    exact ⟨u,v,.start (.and hX eX j j')⟩

/-- An axiom under rules ∨. -/
theorem drop_all (h : Anti S) (j : Proves Γ S d) (k : Proves Γ S (.ax p q))
    (s : d.skeleton = .ax p q) : Path Γ S d (.ax p q) := by
  induction j with
  | ax hp hq ep eq => cases s; exact .start (.ax hp hq ep eq)
  | @or S X A' B' t hX eX j ih =>
    have m := (ax_or h hX eX k).2.1
    cases m with
    | or _ _ m => exact ((ih (h.or hX) m s).or hX eX).trans (ax_or h hX eX k).symm
  | and => cases s

lemma OrStep.skeleton (s : OrStep d d') : d.skeleton = d'.skeleton := by
  induction s <;> simp_all [Der.skeleton]

lemma Path.skeleton (k : Path Γ S d d') : d.skeleton = d'.skeleton := by
  have h : ∀ {a b}, Relation.EqvGen OrStep a b → a.skeleton = b.skeleton := by
    intro a b h
    induction h with
    | rel _ _ s => exact s.skeleton
    | refl => rfl
    | symm _ _ _ i => exact i.symm
    | trans _ _ _ _ _ i j => exact i.trans j
  exact h k.forget

theorem joined (h : Anti S) (k : Proves Γ S d') (j : Proves Γ S d)
    (s : d.skeleton = d'.skeleton) : Path Γ S d d' := by
  induction k generalizing d with
  | ax hp hq ep eq => exact drop_all h j (.ax hp hq ep eq) s
  | @or S X A' B' t hX eX k ih =>
    obtain ⟨u,m⟩ := turn h j hX eX
    have p := m.2.1
    cases p with
    | or _ _ p => exact m.trans ((ih (h.or hX) p (m.skeleton.symm.trans s)).or hX eX)
  | @and S X A' B' l r hX eX k k' ih ih' =>
    obtain ⟨u,v,m⟩ := lower h j hX eX s
    have q := m.skeleton.symm.trans s
    simp only [Der.skeleton,Skeleton.and.injEq,true_and] at q
    have p := m.2.1
    cases p with
    | and _ _ p p' =>
      exact m.trans (Path.and hX eX (ih (h.and hX 0) p q.1) (ih' (h.and hX 1) p' q.2))

/-- d2. -/
theorem d2 : Qd2 := fun Γ _ _ hd hd' =>
  ⟨joined (anti_roots Γ) hd' hd,Path.skeleton⟩

/-- `Qd2` as first pinned, without the parentheses. The two derivability hypotheses then belong to
the left side only, and the statement fails for trees that are no derivations. -/
theorem first_form_false : ¬ ∀ (Γ : List Formula) (d d' : Der), Derives Γ d → Derives Γ d' →
    d.skeleton = d'.skeleton ↔ MixFree.PathIn (Derives Γ) OrStep d d' := by
  intro h
  have n : ¬ Derives [] (.ax [] []) := by
    rintro ⟨-,-,e,-⟩
    simp [look] at e
  exact n ((h [] _ (.ax [] [])).mp fun k => (n k).elim).1

end PWS.LKStar.G12.G3p
