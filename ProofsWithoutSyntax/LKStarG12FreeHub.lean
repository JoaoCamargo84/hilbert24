import ProofsWithoutSyntax.LKStarG12Active
import ProofsWithoutSyntax.LKStarAgreementBetween

/-!
# The free hub

Skew lifting is required at every root. At a pending conjunction only
requirements across its two immediate branches are omitted. In particular
the requirements at conjunctions strictly below a pending root remain.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Outer

open PWS.LKStar.Formula Hughes Hughes.Linking
open Perm (Addr ASeq)

variable {Γ Δ : ASeq} {X : Linking Γ} {Y : Linking Δ} {Z : Linking Γ}
  {D D' : Finset Addr} {M : Set X.ι} {c d : Addr} {s t : State}

def Internal (D : Finset Addr) (u v : Loc) : Prop :=
  ∀ c ∈ D, ∀ b, Under c b u → ¬ Under c (!b) v

def Free (X : Linking Γ) (D : Finset Addr) (M : Set X.ι) : Prop :=
  ∀ ⦃u : Token X.ι⦄, u.1 ∈ M → ∀ ⦃y : Loc⦄, Internal D (X.loc u) y →
    (raw Γ).Adj (X.loc u) y →
    ∃ v, v.1 ∈ M ∧ X.C.Adj u v ∧ ¬ (raw Γ).Adj (X.loc v) y

def freeHub (X : Linking Γ) (D : Finset Addr) : Set X.ι :=
  {i | ∃ M, Free X D M ∧ i ∈ M}

lemma Free.mono (h : Free X D M) (g : D ⊆ D') : Free X D' M :=
  fun _ m _ i a => h m (fun c k => i c (g k)) a

lemma Free.sub (h : Free X D M) : M ⊆ freeHub X D := fun _ m => ⟨M,h,m⟩

theorem free_greatest (X : Linking Γ) (D : Finset Addr) :
    IsGreatest {M | Free X D M} (freeHub X D) := by
  refine ⟨?_,fun _ h => Free.sub h⟩
  change Free X D _
  rintro u ⟨M,h,k⟩ y i a
  obtain ⟨v,m,e,n⟩ := h k i a
  exact ⟨v,h.sub m,e,n⟩

lemma free_of_lifts (h : X.Lifts M) : Free X D M := fun _ m _ _ a => h m a

lemma hub_sub_free (X : Linking Γ) (D : Finset Addr) : X.hub ⊆ freeHub X D :=
  (free_of_lifts X.lifts_hub).sub

@[simp] lemma free_empty (X : Linking Γ) : freeHub X ∅ = X.hub := by
  refine Set.Subset.antisymm (fun i h => ?_) (hub_sub_free _ _)
  obtain ⟨M,l,m⟩ := h
  have k : X.Lifts M := fun _ n _ a => l n (fun c b => (Finset.notMem_empty c b).elim) a
  exact k.sub_hub m

lemma free_side {A B : Formula} {b : Bool} (avoids : ∀ u : Token X.ι, u.1 ∈ M → ¬ Under d (!b) (X.loc u))
    (lift : X.LiftsIn {y | ¬ Under d (!b) y} M) (a : Γ d = some (.conj A B)) :
    Free X {d} M := by
  intro u m y i r
  apply lift m _ r
  intro h
  have e := (side_or a (X.leaf u) (r.1.trans h.1) b).resolve_right (avoids u m)
  exact i d (Finset.mem_singleton_self _) b e h

/-- A discrepancy intrinsic to the late state. -/
def GapAt (X : Linking Γ) (D : Finset Addr) : Prop := ¬ freeHub X D ⊆ X.hub

def Strict (t s : State) : Prop := count s.X < (freeHub t.X t.cuts).ncard

lemma core_count (X : Linking Γ) : count X.core = X.hub.ncard := by
  change Fintype.card X.hub = _
  rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]

theorem strict_of_gap (g : Mend.Below s t) (l : s.X.Lifts Set.univ) (h : GapAt t.X t.cuts) :
    Strict t s := by
  have a : Mend.Sub s.X t.X.core := by
    obtain ⟨_,_,X⟩ := s
    obtain ⟨_,_,Y⟩ := t
    obtain ⟨rfl,_,e⟩ := g
    exact e.core l
  have k : count s.X ≤ count t.X.core := a.card
  rw [core_count] at k
  exact lt_of_le_of_lt k (Set.ncard_lt_ncard ⟨hub_sub_free _ _,h⟩)

theorem strict_final (e : t.cuts = ∅) (h : Strict t s) : count s.X < count t.X.core := by
  unfold Strict at h
  rwa [core_count,← free_empty t.X,← e]

lemma GapAt.iso (h : GapAt X D) (a : X.Iso Z) : GapAt Z D := by
  obtain ⟨e,w,l⟩ := a
  intro sub
  apply h
  rintro i ⟨M,m,k⟩
  have lift : Free Z D (e '' M) := by
    rintro ⟨_,b⟩ ⟨j,n,rfl⟩ y p r
    rw [l (j,b)] at p r
    obtain ⟨v,t,d,g⟩ := m n p r
    exact ⟨(e v.1,v.2),⟨_,t,rfl⟩,(w (j,b) v).mp d,by rw [l v]; exact g⟩
  have back : X.Lifts (e ⁻¹' Z.hub) := by
    intro u n y r
    rw [← l u] at r
    obtain ⟨⟨j,b⟩,o,d,g⟩ := Z.lifts_hub (u:=(e u.1,u.2)) n r
    obtain ⟨j,rfl⟩ := e.surjective j
    rw [l (j,b)] at g
    exact ⟨(j,b),o,(w u (j,b)).mpr d,g⟩
  exact back.sub_hub (sub (lift.sub ⟨i,k,rfl⟩))

/-- Lifting confined to an arbitrary set of roots. -/
def Off (P : Addr → Prop) (X : Linking Γ) (N : Set X.ι) : Prop :=
  X.LiftsIn {y | P y.1} N

def Inside (P : Addr → Prop) (X : Linking Γ) (M : Set X.ι) : Prop :=
  ∀ u : Token X.ι, u.1 ∈ M → P (X.loc u).1

/-- A lifting part at a sibling that cannot be supported even if all
requirements at the active root are waived. -/
def Reserve (P : Addr → Prop) (X : Linking Γ) (d : Addr) : Prop :=
  ∃ M, Inside P X M ∧ Free X {d} M ∧ ∀ N, Off P X N → ¬ M ⊆ N

lemma Reserve.gap {P : Addr → Prop} (r : Reserve P X d) (m : d ∈ D) : GapAt X D := by
  obtain ⟨M,_,f,a⟩ := r
  intro h
  exact a X.hub (fun _ i _ _ z => X.lifts_hub i z)
    ((f.mono (Finset.singleton_subset_iff.mpr m)).sub.trans h)

end PWS.LKStar.G12.Outer
