import ProofsWithoutSyntax.LKStarTreeFibre

noncomputable section
open scoped Classical

namespace PWS.LKStar.CutTree

open PWS.LKStar.Formula Image
open Perm (Addr ASeq)
open Weak (Site)

/-! # Comparing colour pairs on literal targets

For each atom choose a sign. Allow arbitrary repetition on the chosen
side, and at most one occurrence on the other side. The chosen endpoint
of each colour pair then determines both sites. -/

structure LiteralTarget (Γ : ASeq) (pick : ℕ → Bool) : Prop where
  literal : ∀ {z A}, Γ z = some A → ∃ a b, A = lit a b
  unique : ∀ {a z w}, Γ z = some (lit a (!(pick a))) → Γ w = some (lit a (!(pick a))) → z = w

namespace LiteralTarget

variable {Γ : ASeq} {pick : ℕ → Bool} {X Y : Annals Γ} {ι κ : Type}
  [Fintype ι] [Fintype κ]

lemma no_edge (t : LiteralTarget Γ pick) (u v : X.W) : ¬ X.C.Adj u v := by
  intro m
  have k := X.isSkewFibration.1 m
  generalize X.h u = p at k
  generalize X.h v = q at k
  cases k with
  | @here z A h x y e =>
    obtain ⟨a,b,rfl⟩ := t.literal h
    exact e.ne (Atomic.Port.lit_eq a b x y)

lemma site_eq (t : LiteralTarget Γ pick) {u v : Site Γ} (h : u.z = v.z) : u = v := by
  obtain ⟨z,A,p,x⟩ := u
  obtain ⟨w,B,q,y⟩ := v
  change z = w at h
  subst w
  cases Option.some.inj (p.symm.trans q)
  obtain ⟨a,b,rfl⟩ := t.literal p
  cases Atomic.Port.lit_eq a b x y
  rfl

def selected (pick : ℕ → Bool) (d : Signing X ι) (i : ι) : Addr :=
  (X.h (d.e (i,pick (d.name i)))).z

lemma formula (t : LiteralTarget Γ pick) (d : Signing X ι) (i : ι) (b : Bool) :
    Γ (X.h (d.e (i,b))).z = some (lit (d.name i) b) := by
  have m := (X.h (d.e (i,b))).live
  obtain ⟨a,s,g⟩ := t.literal m
  rw [g] at m
  let P : Atomic.Port := ⟨Γ,_,a,s,m,X,ι,d⟩
  have k : d.name i = a ∧ b = s := Atomic.Port.root_info (P:=P) (u:=(i,b)) rfl
  exact m.trans (congrArg some (congrArg₂ lit k.1.symm k.2.symm))

lemma selected_card (t : LiteralTarget Γ pick) (d : Signing X ι)
    {z : Addr} {a : ℕ} (m : Γ z = some (lit a (pick a))) :
    Nat.card {i // selected pick d i = z} = hits X z := by
  let P : Atomic.Port := ⟨Γ,z,a,pick a,m,X,ι,d⟩
  have k (i : ι) : selected pick d i = z ↔ P.used i := by
    unfold selected
    change _ ↔ (X.h (d.e (i,pick a))).z = z
    constructor
    · intro h
      have r := t.formula d i (pick (d.name i))
      rw [h,m] at r
      rw [((Formula.lit.inj (Option.some.inj r)).1)]
      exact h
    · intro h
      have r := t.formula d i (pick a)
      rw [h,m] at r
      rw [← (Formula.lit.inj (Option.some.inj r)).1]
      exact h
  exact (Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl ι) k)).trans P.mult_eq

lemma selected_sites (t : LiteralTarget Γ pick) (d : Signing X ι) (g : Signing Y κ)
    {i : ι} {j : κ} (h : selected pick d i = selected pick g j) (b : Bool) :
    X.h (d.e (i,b)) = Y.h (g.e (j,b)) := by
  have m : Γ (selected pick d i) = some (lit (d.name i) (pick (d.name i))) :=
    t.formula d i _
  have n : Γ (selected pick g j) = some (lit (g.name j) (pick (g.name j))) :=
    t.formula g j _
  rw [h] at m
  have a := (Formula.lit.inj (Option.some.inj (m.symm.trans n))).1
  apply t.site_eq
  by_cases k : b = pick (d.name i)
  · unfold selected at h
    rw [k,a]
    rwa [a] at h
  have w : b = !(pick (d.name i)) := by
    cases b <;> cases e : pick (d.name i) <;> simp_all
  have f := t.formula d i b
  have r := t.formula g j b
  rw [← a] at r
  rw [w] at f r ⊢
  exact t.unique f r

lemma match_pairs (t : LiteralTarget Γ pick) (d : Signing X ι) (g : Signing Y κ)
    (m : ∀ z a, Γ z = some (lit a (pick a)) → hits X z = hits Y z) :
    ∃ e : ι ≃ κ, ∀ i, selected pick d i = selected pick g (e i) := by
  have card (z : Addr) :
      Nat.card {i // selected pick d i = z} = Nat.card {j // selected pick g j = z} := by
    by_cases h : ∃ a, Γ z = some (lit a (pick a))
    · obtain ⟨a,r⟩ := h
      rw [t.selected_card d r,t.selected_card g r,m z a r]
    have empty {Z : Annals Γ} {α : Type} [Fintype α] (w : Signing Z α) :
        IsEmpty {i // selected pick w i = z} := by
      constructor
      rintro ⟨i,k⟩
      apply h
      rw [← k]
      exact ⟨_,t.formula w i _⟩
    rw [Nat.card_eq_zero.mpr (.inl (empty d)),Nat.card_eq_zero.mpr (.inl (empty g))]
  have bij (z : Addr) : Nonempty ({i // selected pick d i = z} ≃
      {j // selected pick g j = z}) := by
    apply Fintype.card_eq.mp
    simpa only [Nat.card_eq_fintype_card] using card z
  let b := fun z => Classical.choice (bij z)
  let e := Equiv.ofFiberEquiv b
  exact ⟨e,fun i => (b _ ⟨i,rfl⟩).property.symm⟩

/-- Isomorphism over the original target, including all repeated roots. -/
theorem iso_iff (t : LiteralTarget Γ pick) :
    X.toData.Iso Y.toData ↔ ∀ z a, Γ z = some (lit a (pick a)) → hits X z = hits Y z := by
  refine ⟨fun h z _ _ => iso_hits h z,fun m => ?_⟩
  obtain ⟨d⟩ := signing X
  obtain ⟨g⟩ := signing Y
  let _ := Fintype.ofInjective (fun i => d.e (i,false))
    (fun _ _ h => congrArg Prod.fst (d.e.injective h))
  let _ := Fintype.ofInjective (fun i => g.e (i,false))
    (fun _ _ h => congrArg Prod.fst (g.e.injective h))
  obtain ⟨e,k⟩ := t.match_pairs d g m
  let f := d.e.symm.trans ((Equiv.prodCongr e (Equiv.refl Bool)).trans g.e)
  have atPair (i b) : f (d.e (i,b)) = g.e (e i,b) := by simp [f]
  refine ⟨f,fun u v => iff_of_false (t.no_edge (X:=X) u v) (t.no_edge (X:=Y) _ _),?_,?_⟩
  · intro x y
    obtain ⟨⟨i,b⟩,rfl⟩ := d.e.surjective x
    obtain ⟨⟨j,c⟩,rfl⟩ := d.e.surjective y
    change X.colouring.r _ _ ↔ Y.colouring.r (f _) (f _)
    rw [atPair,atPair,d.colour,g.colour]
    exact e.injective.eq_iff.symm
  · intro x
    obtain ⟨⟨i,b⟩,rfl⟩ := d.e.surjective x
    change Y.h (f _) = X.h _
    rw [atPair]
    exact (t.selected_sites d g (k i) b).symm

end LiteralTarget

end PWS.LKStar.CutTree
