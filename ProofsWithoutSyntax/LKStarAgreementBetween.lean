import ProofsWithoutSyntax.LKStarAgreementGuest

/-!
# Every result lies between an early and a late one

A step on some couples of a linking gives some of the couples of the step on the whole. So
if garbage is collected at any other time, the result contains a result of early collection
and is contained in a result of late collection. The three runs reduce the same cuts in the
same order and choose the same sides.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Mend

open PWS.LKStar.Formula Hughes Hughes.Linking Hughes.State
open Image (Annals)
open Perm (Addr ASeq)

variable {Γ Δ Θ Ω : ASeq} {A B A₀ A₁ B₀ B₁ : Formula} {c i j : Addr} {x : ℕ} {s b : Bool}
  {X X' : Linking Γ} {P : Annals Γ} {Q : Annals Δ} {Z : Annals Ω}

/-! ## The constructions keep inclusions -/

lemma Sub.opened (g : Sub X X') (f : Fresh Γ c) (h : Γ c = some (conj A B)) (b : Bool)
    (e : cond b B A = disj A₀ A₁) : Sub (X.opened f h b e) (X'.opened f h b e) := by
  obtain ⟨e,i,a,l⟩ := g.project h b
  exact Sub.carry i a l fun _ _ => trivial

lemma Sub.insert {Y Y' : Linking Δ} (g : Sub X X') (k : Sub Y Y') (f : Facing Γ Δ Ω i j x s) :
    Sub (X.insert Y f) (X'.insert Y' f) := by
  obtain ⟨e,n,a,l⟩ := g
  obtain ⟨e',n',a',l'⟩ := k
  have hit (k : X.ι) : k ∈ X.hits i s ↔ e k ∈ X'.hits i s := by
    change (X.loc (k,s)).1 = i ↔ (X'.loc (e k,s)).1 = i
    rw [l (k,s)]
  let m : Slots X Y (X.hits i s) → Slots X' Y' (X'.hits i s) :=
    Sum.map (fun k => ⟨e k.val,fun h => k.property ((hit _).mpr h)⟩)
      (Prod.map (fun k => ⟨e k.val,(hit _).mp k.property⟩) e')
  let φ : Token X.ι ⊕ X.hits i s × Token Y.ι → Token X'.ι ⊕ X'.hits i s × Token Y'.ι :=
    Sum.map (fun u => (e u.1,u.2))
      (Prod.map (fun k => ⟨e k.val,(hit _).mp k.property⟩) fun v => (e' v.1,v.2))
  have o (u : Token (Slots X Y (X.hits i s))) :
      origin Y' (X'.hits i s) j (m u.1,u.2) = φ (origin Y (X.hits i s) j u) := by
    rcases u with ⟨k|⟨k,v⟩,b⟩
    · rfl
    · by_cases h : (Y.loc (v,b)).1 = j
      · have h' : (Y'.loc (e' v,b)).1 = j := by rw [l' (v,b)]; exact h
        exact (origin_moved (v:=(e' v,b)) _ h').trans
          (congrArg φ (origin_moved (v:=(v,b)) k h)).symm
      · have h' : (Y'.loc (e' v,b)).1 ≠ j := by rw [l' (v,b)]; exact h
        exact (origin_kept (v:=(e' v,b)) _ h').trans
          (congrArg φ (origin_kept (v:=(v,b)) k h)).symm
  have edge (u v) : (sheet X Y (X.hits i s)).Adj u v ↔
      (sheet X' Y' (X'.hits i s)).Adj (φ u) (φ v) := by
    rcases u with u|⟨k,u⟩ <;> rcases v with v|⟨k',v⟩
    · exact a u v
    · exact Iff.rfl
    · exact Iff.rfl
    · refine and_congr ?_ (a' u v)
      change k = k' ↔ _
      exact ⟨fun h => h ▸ rfl,fun h => Subtype.ext (n (congrArg Subtype.val h))⟩
  refine ⟨m,?_,fun u v => ?_,fun u => ?_⟩
  · refine Function.Injective.sumMap (fun _ _ q => Subtype.ext (n (congrArg Subtype.val q)))
      (Function.Injective.prodMap (fun _ _ q => Subtype.ext (n (congrArg Subtype.val q))) n')
  · exact (edge (origin Y (X.hits i s) j u) (origin Y (X.hits i s) j v)).trans
      (iff_of_eq (congrArg₂ (sheet X' Y' (X'.hits i s)).Adj (o u).symm (o v).symm))
  · refine (congrArg (Sum.elim X'.loc fun q : X'.hits i s × Token Y'.ι => Y'.loc q.2) (o u)).trans ?_
    change _ = Sum.elim X.loc (fun q : X.hits i s × Token Y.ι => Y.loc q.2) (origin Y (X.hits i s) j u)
    generalize origin Y (X.hits i s) j u = w
    rcases w with w|q
    · exact l w
    · exact l' q.2

/-! ## States -/

/-- The couples of s are among those of t, and both have the same cuts. -/
def Below (s t : State) : Prop := s.Γ = t.Γ ∧ s.cuts = t.cuts ∧ Sub s.X t.X

lemma Below.refl (s : State) : Below s s := ⟨rfl,rfl,.refl _⟩

lemma Below.trans {s t u : State} (h : Below s t) (k : Below t u) : Below s u :=
  ⟨h.1.trans k.1,h.2.1.trans k.2.1,Sub.trans h.2.2 k.2.2⟩

/-- A step on a part of the couples. -/
theorem Below.cut {s t s' : State} (g : Below s t) (h : Hughes.Cut s c s') :
    ∃ t', Hughes.Cut t c t' ∧ Below s' t' := by
  obtain ⟨Γ,K,X⟩ := s
  obtain ⟨_,_,Y⟩ := t
  obtain ⟨Θ,K',X'⟩ := s'
  obtain ⟨rfl,rfl,g⟩ := g
  cases h with
  | orAnd A B f h out cuts iso =>
    cases out
    refine ⟨⟨_,K',Y.reduceOr f h⟩,.orAnd A B f h rfl cuts (.refl _),rfl,rfl,
      (Sub.of_iso iso.symm).trans ?_⟩
    exact Sub.conjoin (Sub.conjoin (g.opened f h _ _) ((g.project h _).project _ _) _ _)
      ((g.project h _).project _ _) _ _
  | andOr A B f h out cuts iso =>
    cases out
    refine ⟨⟨_,K',Y.reduceAnd f h⟩,.andOr A B f h rfl cuts (.refl _),rfl,rfl,
      (Sub.of_iso iso.symm).trans ?_⟩
    exact Sub.conjoin ((g.project h _).project _ _)
      (Sub.conjoin ((g.project h _).project _ _) (g.opened f h _ _) _ _) _ _
  | literal x b side h out cuts iso =>
    cases out
    refine ⟨⟨_,K',Y.literal h side⟩,.literal x b side h rfl cuts (.refl _),rfl,rfl,
      (Sub.of_iso iso.symm).trans ?_⟩
    cases side
    · exact Sub.insert (g.project h _) (g.project h _) facing_first
    · exact Sub.insert (g.project h _) (g.project h _) facing_second

/-- The same for the larger state. -/
theorem Below.cut_down {s t t' : State} (g : Below s t) (h : Hughes.Cut t c t') :
    ∃ s', Hughes.Cut s c s' ∧ Below s' t' := by
  obtain ⟨Γ,K,X⟩ := s
  obtain ⟨_,_,Y⟩ := t
  obtain ⟨Θ,K',Y'⟩ := t'
  obtain ⟨rfl,rfl,g⟩ := g
  cases h with
  | orAnd A B f h out cuts iso =>
    cases out
    refine ⟨⟨_,K',X.reduceOr f h⟩,.orAnd A B f h rfl cuts (.refl _),rfl,rfl,
      Sub.trans ?_ (Sub.of_iso iso)⟩
    exact Sub.conjoin (Sub.conjoin (g.opened f h _ _) ((g.project h _).project _ _) _ _)
      ((g.project h _).project _ _) _ _
  | andOr A B f h out cuts iso =>
    cases out
    refine ⟨⟨_,K',X.reduceAnd f h⟩,.andOr A B f h rfl cuts (.refl _),rfl,rfl,
      Sub.trans ?_ (Sub.of_iso iso)⟩
    exact Sub.conjoin ((g.project h _).project _ _)
      (Sub.conjoin ((g.project h _).project _ _) (g.opened f h _ _) _ _) _ _
  | literal x b side h out cuts iso =>
    cases out
    refine ⟨⟨_,K',X.literal h side⟩,.literal x b side h rfl cuts (.refl _),rfl,rfl,
      Sub.trans ?_ (Sub.of_iso iso)⟩
    cases side
    · exact Sub.insert (g.project h _) (g.project h _) facing_first
    · exact Sub.insert (g.project h _) (g.project h _) facing_second

lemma collects_below {s t : State} (h : Collects s t) : Below t s := by
  obtain ⟨Γ,K,X⟩ := s
  obtain ⟨_,_,Y⟩ := t
  obtain ⟨rfl,rfl,i,_,iso⟩ := h
  exact ⟨rfl,rfl,(Sub.of_iso iso.symm).trans (sub_keep _)⟩

/-- Couples that lift are not collected. -/
lemma Below.collects {s t t' : State} (g : Below s t) (l : s.X.Lifts Set.univ)
    (h : Collects t t') : Below s t' := by
  obtain ⟨Γ,K,X⟩ := s
  obtain ⟨_,_,Y⟩ := t
  obtain ⟨_,_,Y'⟩ := t'
  obtain ⟨rfl,rfl,g⟩ := g
  obtain ⟨rfl,rfl,i,f,iso⟩ := h
  refine ⟨rfl,rfl,Sub.trans ?_ (Sub.of_iso iso)⟩
  obtain ⟨e,n,a,b⟩ := g
  refine ⟨fun k => ⟨e k,fun q => ?_⟩,fun _ _ q => n (congrArg Subtype.val q),a,b⟩
  obtain rfl : e k = i := q
  exact lifts_iff.mp (sub_lifts a b l) (e k) ⟨k,rfl⟩ (f.mono (Set.subset_univ _))

/-- Take the hub. -/
lemma early_hub (s : State) : ∃ t, Relation.ReflTransGen Eager s t ∧
    t.X.Lifts Set.univ ∧ Below t s := by
  obtain ⟨Y,i,r⟩ := Hub.collects s
  exact ⟨_,r,i.lifts.mp s.X.core_lifts,rfl,rfl,(Sub.of_iso i.symm).trans (sub_keep _)⟩

/-- A run of early collection stays inside. -/
theorem run_below {s t : State} (r : Run s t) : ∃ u, Relation.ReflTransGen Eager s u ∧
    u.X.Lifts Set.univ ∧ Below u t := by
  induction r with
  | refl => exact early_hub s
  | tail _ h ih =>
    obtain ⟨u,r,l,g⟩ := ih
    rcases h with ⟨c,m,h⟩|h
    · obtain ⟨u',k,g'⟩ := g.cut_down h
      obtain ⟨v,r',l',g''⟩ := early_hub u'
      exact ⟨v,(r.tail (.inr ⟨l,c,g.2.1 ▸ m,k⟩)).trans r',l',g''.trans g'⟩
    · exact ⟨u,r,l,g.collects l h⟩

/-- A run without collection stays outside. -/
theorem run_above {s t : State} (r : Run s t) : ∃ u, Relation.ReflTransGen Reduce s u ∧
    Below t u := by
  induction r with
  | refl => exact ⟨s,.refl,.refl s⟩
  | tail _ h ih =>
    obtain ⟨u,r,g⟩ := ih
    rcases h with ⟨c,m,h⟩|h
    · obtain ⟨u',k,g'⟩ := g.cut h
      exact ⟨u',r.tail ⟨c,g.2.1 ▸ m,k⟩,g'⟩
    · exact ⟨u,r,(collects_below h).trans g⟩

/-! ## Results -/

/-- Every result contains a result of early collection. -/
theorem contains_early {f : Compound.Frame Γ Δ Ω i j A} (h : Eliminate f P Q Z) :
    ∃ Y, EliminateEarly f P Q Y ∧ Sub (ofAnnals Y) (ofAnnals Z) := by
  obtain ⟨c,k,t,r,⟨n,_⟩,iso⟩ := h
  obtain ⟨u,r',l,g⟩ := run_below r
  have o := start_ok (f:=f) (X:=ofAnnals P) (Y:=ofAnnals Q) k
  have lax₀ := start_lax (f:=f) k P Q
  obtain ⟨_,rest,lax⟩ := Run.sound
    (Relation.ReflTransGen.mono (p:=Step) (fun _ _ => Eager.step) _ _ r') o lax₀
  have m : u.cuts = ∅ := g.2.1.trans n
  obtain rfl : u.Γ = Ω := (State.rest_empty m).symm.trans (rest.trans (start_rest k))
  have q := (core_self l).symm.trans (ofAnnals_result u.X lax).symm
  exact ⟨u.X.result lax,⟨c,k,u,r',⟨m,l⟩,q⟩,
    (Sub.of_iso q.symm).trans (g.2.2.trans (Sub.of_iso iso))⟩

/-- Every result is contained in a result of late collection. -/
theorem within_late {f : Compound.Frame Γ Δ Ω i j A} (h : Eliminate f P Q Z) :
    ∃ Y, EliminateLate f P Q Y ∧ Sub (ofAnnals Z) (ofAnnals Y) := by
  obtain ⟨c,k,t,r,⟨n,l⟩,iso⟩ := h
  obtain ⟨u,r',g⟩ := run_above r
  have o := start_ok (f:=f) (X:=ofAnnals P) (Y:=ofAnnals Q) k
  have lax₀ := start_lax (f:=f) k P Q
  obtain ⟨_,rest,lax⟩ := Run.sound
    (Relation.ReflTransGen.mono (p:=Step) (fun _ _ => Or.inl) _ _ r') o lax₀
  have m : u.cuts = ∅ := g.2.1.symm.trans n
  obtain rfl : u.Γ = Ω := (State.rest_empty m).symm.trans (rest.trans (start_rest k))
  have q := (ofAnnals_result u.X lax).symm
  have sub : Sub t.X u.X.core := by
    obtain ⟨Θ,K,Y⟩ := t
    obtain ⟨a,-,g⟩ := g
    cases a
    exact g.core l
  exact ⟨u.X.result lax,⟨c,k,u,r',m,q⟩,
    (Sub.of_iso iso.symm).trans (sub.trans (Sub.of_iso q))⟩

lemma Sub.card {X : Linking Γ} {Y : Linking Δ} (h : Sub X Y) :
    Fintype.card X.ι ≤ Fintype.card Y.ι :=
  Fintype.card_le_of_injective _ h.choose_spec.1

end PWS.LKStar.Mend
