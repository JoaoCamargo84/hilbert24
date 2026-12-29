import ProofsWithoutSyntax.LKStarDerivationUnitConnect

/-! # Every prescribed order after conversions, with units

All assemblies of the same supplied proofs are connected by exchanges of
adjacent cuts. So every order of the edges can be prescribed for a fixed
assembly, if it may first be converted. The conversions are typed and
keep the owner of every port. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Derivation

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open PWS.LKStar.Units.Structural.Compound
open PWS.LKStar.Units.Structural.Gentzen
open PWS.LKStar.Gentzen (Shuffle)
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)
open PWS.LKStar.Units.Structural.CutTree (Diagram State tagged tagged_live)
open PWS.LKStar.CutTree (tag tag_eq)
open PWS.LKStar.Units.Structural.Elementary (rule)
open PWS.LKStar.Units.Structural.Gentzen.Schedule (pending package Book Supply Assembled Placed)

variable {V E : Type} [Fintype V] {D : Diagram V E} {Γ : ASeq} {x y z : Term E Γ}
  {P : V → Book} {vs ws : List V} {zs : List Addr} {L : Seq} {p q : Code}
  {σ τ : List Place} {es fs : List E} {w : Bool}

/-! ## Conversions of assembled terms -/

/-- The two ports of an edge. -/
def ports (D : Diagram V E) (e : E) : Joint E := ⟨e,D.port e false,D.port e true,D.A e⟩

lemma placed_leaves (h : Placed D P x vs) : leaves x = vs.map P := by
  induction h with
  | leaf v k => rw [List.map_singleton,k]; rfl
  | join _ _ _ _ _ i j => rw [leaves,i,j,List.map_append]

lemma placed_joints (h : Placed D P x vs) : joints x = (pending x).map (ports D) := by
  induction h with
  | leaf => rfl
  | join _ _ _ _ _ i j => rw [joints,i,j,pending,List.map_cons,List.map_append]; rfl

/-- A conversion of a placed term is placed. -/
theorem Turn.placed (h : Turn x y) : ∀ {vs}, Placed D P x vs →
    ∃ ws, Placed D P y ws ∧ vs.Perm ws := by
  have swap {a b c : List V} : (a ++ b ++ c).Perm (a ++ c ++ b) := by
    simp only [List.perm_iff_count,List.count_append]; intro v; omega
  induction h with
  | first f' o₂ g' =>
    rintro _ (_|⟨_,_,_,_|⟨_,_,_,a,b⟩,c⟩)
    exact ⟨_,.join _ _ _ (.join _ _ _ a c) b,swap⟩
  | second f' o₂ g' =>
    rintro _ (_|⟨_,_,_,_|⟨_,_,_,a,b⟩,c⟩)
    exact ⟨_,.join _ _ _ a (.join _ _ _ b c),by rw [List.append_assoc]⟩
  | third f' o₂ g' =>
    rintro _ (_|⟨_,_,_,a,_|⟨_,_,_,b,c⟩⟩)
    exact ⟨_,.join _ _ _ (.join _ _ _ a b) c,by rw [List.append_assoc]⟩
  | fourth f' o₂ g' =>
    rintro _ (_|⟨_,_,_,a,_|⟨_,_,_,b,c⟩⟩)
    refine ⟨_,.join _ _ _ b (.join _ _ _ a c),?_⟩
    simp only [List.perm_iff_count,List.count_append]; intro v; omega
  | left e f o y _ i =>
    rintro _ (_|⟨_,_,_,a,b⟩)
    obtain ⟨_,a',k⟩ := i a
    exact ⟨_,.join _ _ _ a' b,k.append_right _⟩
  | right e f o x _ i =>
    rintro _ (_|⟨_,_,_,a,b⟩)
    obtain ⟨_,b',k⟩ := i b
    exact ⟨_,.join _ _ _ a b',k.append_left _⟩

variable [Fintype E] {I : D.Input} {a : Supply I} {x y : Term E D.Ω} {Z : Annals D.Ω}

omit [Fintype E] in
lemma page_live {v : V} {u : Addr} (h : (a.pages v).Γ u ≠ none) : ∃ w, tag v w = u := by
  obtain ⟨w,k,_⟩ := tagged_live (Γ:=D.Γ v) h
  exact ⟨w,k⟩

omit [Fintype E] in
lemma placed_clear {Γ : ASeq} {x : Term E Γ} (h : Placed D a.pages x vs) (n : vs.Nodup) :
    Clear x := by
  induction h with
  | leaf => trivial
  | @join _ _ _ e f o x y vs ws h g i j =>
    obtain ⟨n₁,n₂,n₃⟩ := List.nodup_append.mp n
    refine ⟨i n₁,j n₂,fun u p v q => ?_⟩
    obtain ⟨b,m,p⟩ := (dom_leaves (placed_bare h)).mp p
    obtain ⟨c,k,q⟩ := (dom_leaves (placed_bare g)).mp q
    rw [placed_leaves h] at m
    rw [placed_leaves g] at k
    obtain ⟨r,m',rfl⟩ := List.mem_map.mp m
    obtain ⟨s,k',rfl⟩ := List.mem_map.mp k
    obtain ⟨u,rfl⟩ := page_live p
    obtain ⟨v,rfl⟩ := page_live q
    have ne : tag r u ≠ tag s v := fun e => n₃ r m' s k' (tag_eq.mp e).1
    refine ⟨fun e => ne (e.eq_of_length rfl),fun e => ne (e.eq_of_length rfl).symm⟩

theorem assembled_clear (h : Assembled a x) : Clear x := by
  obtain ⟨vs,g,k⟩ := h.1
  exact placed_clear g (k.nodup_iff.mpr (Finset.nodup_toList _))

/-- **All assemblies are connected.** -/
theorem assembled_turns (h : Assembled a x) (g : Assembled a y) : Turns x y := by
  refine turns_of_same (assembled_clear h) (assembled_clear g) (assembled_nodup h) ?_ ?_
  · obtain ⟨vs,p,k⟩ := h.1
    obtain ⟨ws,q,l⟩ := g.1
    rw [placed_leaves p,placed_leaves q]
    exact (k.trans l.symm).map _
  · obtain ⟨vs,p,_⟩ := h.1
    obtain ⟨ws,q,_⟩ := g.1
    rw [placed_joints p,placed_joints q]
    exact (h.2.1.trans g.2.1.symm).map _

lemma Turn.cuts {E : Type} {Γ : ASeq} {x y : Term E Γ} (h : Turn x y) : x.cuts = y.cuts := by
  induction h with
  | first | second | third | fourth => simp only [Term.cuts]; omega
  | left _ _ _ _ _ i => simp only [Term.cuts,i]
  | right _ _ _ _ _ i => simp only [Term.cuts,i]

/-- A conversion of an assembly is an assembly. -/
theorem Turn.assembled (h : Turn x y) (g : Assembled a x) : Assembled a y := by
  obtain ⟨⟨vs,p,k⟩,m,n⟩ := g
  obtain ⟨ws,q,l⟩ := h.placed p
  exact ⟨⟨ws,q,l.symm.trans k⟩,h.pending.symm.trans m,h.cuts.symm.trans n⟩

theorem Turns.assembled (h : Turns x y) (g : Assembled a x) : Assembled a y := by
  induction h with
  | refl => exact g
  | tail _ k i => exact k.assembled i

/-- **Every order after conversions.** Begin with any fixed assembly. For
every order of the edges it can be converted into an assembly whose list
derivation has this order as a schedule. This does not depend on the
calculus w. -/
theorem every_schedule (h : Assembled a x) (u : Boundary D.Ω zs L)
    (k : es.Perm Finset.univ.toList) : ∃ y q σ, Turns x y ∧ Assembled a y ∧ Listed y zs L q ∧
      Matches y σ es ∧ Legal (places q) σ := by
  obtain ⟨y,_,_,r,_,g,p,_⟩ := Schedule.every_order false a k
  obtain ⟨q,l⟩ := assembled_listed g u
  obtain ⟨σ,b,m,j,v⟩ := l.project_run (assembled_nodup g) p
  refine ⟨y,q,σ,assembled_turns h g,g,l,m,?_⟩
  cases v with
  | leaf _ c _ => exact j.legal c.zero

end PWS.LKStar.Units.Structural.Derivation
