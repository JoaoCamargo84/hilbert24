import ProofsWithoutSyntax.LKStarUnitOrdinary

/-! G7a. Erasing 1 destroys skew lifting and loses a tensor boundary. -/

namespace PWS.LKStar.Units.Examples

open PWS.LKStar.Units.Formula PWS.LKStar.Units.Deriv

abbrev Γ₀ := [conj (lit 0 false) top, lit 0 true, lit 0 true]
def P : Deriv Γ₀ :=
  ctr .tensor (ex (.keep .here) (mix (and (ax 0) one) (and (ax 0) one)))
def Q : Deriv Γ₀ :=
  and (ctr .atom (ex (.keep .here) (mix (ax 0) (ax 0)))) one

abbrev px : P.Wire := Sum.inl (Sum.inl ())
abbrev py : P.Wire := Sum.inr (Sum.inl ())
abbrev pt : P.Wire := Sum.inl (Sum.inr ())
abbrev pu : P.Wire := Sum.inr (Sum.inr ())
abbrev qx : Q.Wire := Sum.inl (Sum.inl ())
abbrev qy : Q.Wire := Sum.inl (Sum.inr ())
abbrev qt : Q.Wire := Sum.inr ()

theorem P_forest : EN P =
    (Expansion.plus (Expansion.one (Expansion.one px,pt))
      (Expansion.one (Expansion.one py,pu)), Expansion.one px, Expansion.one py, ()) := rfl

theorem Q_forest : EN Q =
    (Expansion.one (Expansion.plus (Expansion.one qx) (Expansion.one qy),qt),
      Expansion.one qx, Expansion.one qy, ()) := rfl

theorem P_edges : (flatten (I P)).edges =
    {((px,false),(pt,false))} + {((py,false),(pu,false))} := rfl

theorem Q_edges : (flatten (I Q)).edges =
    {((qx,false),(qt,false))} + {((qy,false),(qt,false))} := rfl

theorem sizes : Fintype.card (Vertex P) = 6 ∧ Fintype.card (Vertex Q) = 5 := by
  decide

theorem repaired_distinct :
    ¬ (toCombinatorialProof P).toData.Iso (toCombinatorialProof Q).toData := by
  rintro ⟨e,_⟩
  have h : Fintype.card (Vertex P) = Fintype.card (Vertex Q) := Fintype.card_congr e
  rw [sizes.1,sizes.2] at h
  contradiction

theorem nets_distinct : ¬ NetIso (EN P) (EN Q) :=
  fun h => repaired_distinct ((annalsIso_iff_netIso P Q).mpr h)

theorem ordinary_distinct : ¬ OrdinaryIso (EN P) (EN Q) :=
  fun h => nets_distinct (netIso_of_ordinary P Q h)

/-- Both ends of the tensor edge form singleton classes. -/
theorem adjacent_singletons :
    let p := and one one
    ∃ x y : Vertex p, (proofGraph p).Adj x y ∧
      colourClass (wireColour p.varOf) x = {x} ∧ colourClass (wireColour p.varOf) y = {y} ∧
      IsNice (proofGraph p) (wireColour p.varOf) := by
  let p := and one one
  let x := first p.varOf (Sum.inl ())
  let y := first p.varOf (Sum.inr ())
  refine ⟨x,y,Or.inl ?_,singleton_class x rfl,singleton_class y rfl,
    (proofGraph_nice p).2.2⟩
  change (x.val,y.val) ∈ ({(x.val,y.val)} : Multiset (Token p.Wire × Token p.Wire))
  exact Multiset.mem_singleton_self _

variable {Γ : Seq} {ι : Type} [Fintype ι]

abbrev Paired (p : Deriv Γ) := {x : p.Wire // (p.varOf x).isSome}

def keep (p : Deriv Γ) (e : ι ≃ Paired p) (u : Token ι) : Vertex p :=
  ⟨((e u.1).val,u.2), by simp [hasEnd,(e u.1).property]⟩

/-- Restrict to the literal pairs and reindex by their chosen names. -/
noncomputable def naive (p : Deriv Γ) (e : ι ≃ Paired p) :
    CPData (seqGraph Γ).G (seqGraph Γ).label where
  W := Token ι
  C := {
    Adj u v := (proofGraph p).Adj (keep p e u) (keep p e v)
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun _ h => h.ne rfl⟩ }
  colouring := ⟨fun u v => u.1 = v.1, fun _ => rfl, Eq.symm, Eq.trans⟩
  h := leaf p ∘ keep p e

def leftNames : Bool ≃ Paired P where
  toFun
    | false => ⟨px,rfl⟩
    | true => ⟨py,rfl⟩
  invFun
    | ⟨.inl _,_⟩ => false
    | ⟨.inr _,_⟩ => true
  left_inv := by intro b; cases b <;> rfl
  right_inv := by
    rintro ⟨(x | x),h⟩ <;> cases x
    all_goals first | rfl | contradiction

def rightNames : Bool ≃ Paired Q where
  toFun
    | false => ⟨qx,rfl⟩
    | true => ⟨qy,rfl⟩
  invFun
    | ⟨.inl (.inl _),_⟩ => false
    | _ => true
  left_inv := by intro b; cases b <;> rfl
  right_inv := by
    rintro ⟨(x | x),h⟩
    · cases x <;> rfl
    · contradiction

def site : Token Bool → (seqGraph Γ₀).V
  | (_,false) => Sum.inl (Sum.inl ())
  | (false,true) => Sum.inr (Sum.inl ())
  | (true,true) => Sum.inr (Sum.inr (Sum.inl ()))

theorem naive_records (u : Token Bool) :
    (naive P leftNames).h u = site u ∧ (naive Q rightNames).h u = site u := by
  constructor
  · symm
    apply seqPath_injective Γ₀
    apply (record_iff P (keep P leftNames u) _).mp
    rcases u with ⟨_ | _, _ | _⟩ <;>
      decide
  · symm
    apply seqPath_injective Γ₀
    apply (record_iff Q (keep Q rightNames u) _).mp
    rcases u with ⟨_ | _, _ | _⟩ <;>
      decide

theorem naive_empty (u v : Token Bool) :
    ¬ (naive P leftNames).C.Adj u v ∧ ¬ (naive Q rightNames).C.Adj u v := by
  change ¬ (flatten (I P)).Linked (keep P leftNames u).val (keep P leftNames v).val ∧
    ¬ (flatten (I Q)).Linked (keep Q rightNames u).val (keep Q rightNames v).val
  rcases u with ⟨a,i⟩
  rcases v with ⟨b,j⟩
  simp only [Graph.Linked, P_edges, Q_edges, Multiset.mem_add, Multiset.mem_singleton]
  cases a <;> cases b <;> cases i <;> cases j <;> decide

theorem naive_iso : (naive P leftNames).Iso (naive Q rightNames) :=
  ⟨Equiv.refl (Token Bool), fun u v => iff_of_false (naive_empty u v).1 (naive_empty u v).2,
    fun _ _ => Iff.rfl, fun u => (naive_records u).2.trans (naive_records u).1.symm⟩

theorem naive_not_skew :
    ¬ IsSkewFibration (naive P leftNames).C (seqGraph Γ₀).G (naive P leftNames).h ∧
    ¬ IsSkewFibration (naive Q rightNames).C (seqGraph Γ₀).G (naive Q rightNames).h := by
  let u : Token Bool := (false,false)
  let t : (seqGraph Γ₀).V := Sum.inl (Sum.inr ())
  have edge : (seqGraph Γ₀).G.Adj (site u) t := trivial
  constructor
  · intro h
    obtain ⟨v,hv,_⟩ := h.2 u t (by rw [(naive_records u).1]; exact edge)
    exact (naive_empty u v).1 hv
  · intro h
    obtain ⟨v,hv,_⟩ := h.2 u t (by rw [(naive_records u).2]; exact edge)
    exact (naive_empty u v).2 hv

end PWS.LKStar.Units.Examples
