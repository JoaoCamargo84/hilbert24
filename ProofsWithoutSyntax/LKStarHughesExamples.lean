import ProofsWithoutSyntax.LKStarHughesMixFree
import ProofsWithoutSyntax.LKStarCutGrid

/-!
# Examples

Small Annals proofs made of separate links between literals. They show that
every case of the comparison occurs: extra copies of a Mix-separated pair, the
crossed exception, an unused cut port with early and late collection, and two
unused ports. The two-by-two grid of G8a has two distinct results.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes.Examples

open PWS.LKStar.Formula
open Perm (Addr ASeq)
open Image (Annals rootsOf)
open Linking

/-! ## Separate links -/

/-- The cut ports are [0] and [1]. -/
def lits : ASeq := fun z =>
  if z = [0] ∨ z = [3] then some (lit 0 false) else
  if z = [1] ∨ z = [2] then some (lit 0 true) else
  if z = [4] then some (lit 1 false) else if z = [5] then some (lit 1 true) else
  if z = [6] then some (lit 2 false) else if z = [7] then some (lit 2 true) else none

/-- The literals at the addresses of S. -/
def ctx (S : Finset Addr) : ASeq := fun z => if z ∈ S then lits z else none

lemma ctx_in {S : Finset Addr} {z : Addr} (h : z ∈ S) : ctx S z = lits z := ite_eq_left h

lemma ctx_mem {S : Finset Addr} {z : Addr} (h : ctx S z ≠ none) : z ∈ S := by
  by_contra n
  exact h (ite_eq_right n)

/-- The four links that occur. The first two use a cut port. -/
inductive Kind
  | low | high | spare | other

namespace Kind

def at_ : Kind → Bool → Addr
  | .low, false => [0] | .low, true => [2]
  | .high, false => [3] | .high, true => [1]
  | .spare, false => [4] | .spare, true => [5]
  | .other, false => [6] | .other, true => [7]

def name : Kind → ℕ
  | .low | .high => 0
  | .spare => 1
  | .other => 2

lemma lit_at (k : Kind) (b : Bool) : lits (k.at_ b) = some (lit k.name b) := by
  cases k <;> cases b <;> simp [lits,at_,name]

end Kind

variable {S T : Finset Addr} {κ : Type} [Fintype κ]

/-- One link for every element of κ, without edges. -/
def bars (S : Finset Addr) (t : κ → Kind) (h : ∀ k b, (t k).at_ b ∈ S) : Linking (ctx S) where
  ι := κ
  C := ⊥
  loc := fun u => ((t u.1).at_ u.2,[])
  name := fun k => (t k).name
  leaf := fun u => ⟨_,(ctx_in (h _ _)).trans (Kind.lit_at _ _),by
    rcases u with ⟨k,_|_⟩ <;> rfl⟩
  hom := False.elim
  p4 := fun _ _ _ _ h => h.1
  col := fun _ _ _ h => h
  nice := by
    refine ⟨fun u => ?_,fun U _ m => ?_⟩
    · rw [wire_class,Set.ncard_pair (by simp)]
    · obtain ⟨⟨u,a⟩,all⟩ := m
      obtain ⟨_,⟨_,e⟩,_⟩ := all u a
      exact e

variable {t : κ → Kind} {h : ∀ k b, (t k).at_ b ∈ S} {i j c : Addr} {x : ℕ} {s : Bool}

lemma bars_lifts (K : Set κ) : (bars S t h).Lifts K := by
  intro u _ y a
  exact ((raw_at (l:=((t u.1).at_ u.2,[]))
    ((ctx_in (h u.1 u.2)).trans (Kind.lit_at _ _))).mp a).2.elim

/-- The links as an Annals proof. -/
def proof (S : Finset Addr) (t : κ → Kind) (h : ∀ k b, (t k).at_ b ∈ S) [n : Nonempty κ] :
    Annals (ctx S) := (bars S t h).proof n (bars_lifts Set.univ)

variable [Nonempty κ]

lemma proof_iso : (ofAnnals (proof S t h)).Iso (bars S t h) := ofAnnals_proof _ _ _

/-! ## The invariants of the examples -/

lemma meets_iff : Meets (proof S t h) i ↔ ∃ k b, (t k).at_ b = i := by
  rw [← ofAnnals_reaches,proof_iso.reaches]
  exact ⟨fun ⟨u,_,e⟩ => ⟨u.1,u.2,e⟩,fun ⟨k,b,e⟩ => ⟨(k,b),trivial,e⟩⟩

lemma through_eq :
    (ofAnnals (proof S t h)).through i s = Fintype.card {k // (t k).at_ s = i} := by
  obtain ⟨e,_,b⟩ := proof_iso (S:=S) (t:=t) (h:=h)
  refine Fintype.card_congr (e.subtypeEquiv fun k => ?_)
  change ((ofAnnals (proof S t h)).loc (k,s)).1 = i ↔ ((bars S t h).loc (e k,s)).1 = i
  rw [b (k,s)]

lemma extras_card {Ω : ASeq} (w : Within (ctx S) Ω i) :
    Fintype.card (extras (ofAnnals (proof S t h)) i w).ι =
      Fintype.card {k // ∀ b, (t k).at_ b ≠ i} := by
  have a := (rest_congr (proof_iso (S:=S) (t:=t) (h:=h)) w).core
  refine (a.trans (core_self (rest_lifts.mpr (bars_lifts _)))).card.trans ?_
  exact Fintype.card_congr (Equiv.refl _)

lemma loose_eq :
    (ofAnnals (proof S t h)).loose i s = Fintype.card {k // (t k).at_ s ≠ i} := by
  obtain ⟨e,_,b⟩ := proof_iso (S:=S) (t:=t) (h:=h)
  refine Fintype.card_congr (e.subtypeEquiv fun k => not_congr ?_)
  change ((ofAnnals (proof S t h)).loc (k,s)).1 = i ↔ ((bars S t h).loc (e k,s)).1 = i
  rw [b (k,s)]

lemma links_card : Fintype.card (ofAnnals (proof S t h)).ι = Fintype.card κ := proof_iso.card

/-- The cut of [0] against [1]. The contexts are disjoint. -/
lemma frame {U : Finset Addr} (hS : [0] ∈ S) (hT : [1] ∈ T)
    (d : Disjoint (S.erase [0]) (T.erase [1])) (hU : U = S.erase [0] ∪ T.erase [1]) :
    Compound.Frame (ctx S) (ctx T) (ctx U) [0] [1] (lit 0 false) where
  first := (ctx_in hS).trans (by simp [lits])
  second := (ctx_in hT).trans (by simp [lits,dual])
  left := fun {z} n k => by
    have m := ctx_mem k
    rw [ctx_in m,ctx_in (hU ▸ Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨n,m⟩))]
  right := fun {z} n k => by
    have m := ctx_mem k
    rw [ctx_in m,ctx_in (hU ▸ Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨n,m⟩))]
  apart := fun a b c e => Finset.disjoint_left.mp d (Finset.mem_erase.mpr ⟨a,ctx_mem b⟩)
    (Finset.mem_erase.mpr ⟨c,ctx_mem e⟩)
  cover := fun {z} k => by
    have m := ctx_mem k
    rw [ctx_in m] at k
    rcases Finset.mem_union.mp (hU ▸ m) with m|m <;> obtain ⟨n,m⟩ := Finset.mem_erase.mp m
    · exact .inl ⟨n,by rwa [ctx_in m]⟩
    · exact .inr ⟨n,by rwa [ctx_in m]⟩

lemma ctx_finite : (rootsOf (ctx S)).Finite := S.finite_toSet.subset fun _ m => ctx_mem m

/-! ## Counting links -/

section Sizes

variable {Γ Δ Ω : ASeq} {P : Annals Γ} {Q : Annals Δ} {f : Compound.Frame Γ Δ Ω i j (lit x s)}

/-- The numbers of links of the results. -/
def sizes (R : Annals Ω → Prop) : Set ℕ := {n | ∃ Z, R Z ∧ Fintype.card (ofAnnals Z).ι = n}

lemma sizes_disjoint {R R' : Annals Ω → Prop} (d : Disjoint (sizes R) (sizes R')) :
    ¬ ∃ Z, R Z ∧ R' Z :=
  fun ⟨Z,a,b⟩ => Set.disjoint_left.mp d ⟨Z,a,rfl⟩ ⟨Z,b,rfl⟩

lemma sizes_two {R : Annals Ω → Prop} {U V : Linking Ω}
    (h : ∀ Z, R Z ↔ U.Iso (ofAnnals Z) ∨ V.Iso (ofAnnals Z))
    (a : ∃ Z : Annals Ω, U.Iso (ofAnnals Z)) (b : ∃ Z : Annals Ω, V.Iso (ofAnnals Z)) :
    sizes R = {Fintype.card U.ι,Fintype.card V.ι} := by
  ext n
  constructor
  · rintro ⟨Z,r,rfl⟩
    exact ((h Z).mp r).imp (fun e => e.card.symm) fun e => e.card.symm
  · rintro (rfl|rfl)
    · obtain ⟨Z,e⟩ := a; exact ⟨Z,(h Z).mpr (.inl e),e.card.symm⟩
    · obtain ⟨Z,e⟩ := b; exact ⟨Z,(h Z).mpr (.inr e),e.card.symm⟩

lemma insert_card {X : Linking Γ} {Y : Linking Δ} (g : Facing Γ Δ Ω i j x s) :
    Fintype.card (X.insert Y g).ι =
      X.loose i s + X.through i s * Fintype.card Y.ι := by
  change Fintype.card ({k // k ∉ X.hits i s} ⊕ X.hits i s × Y.ι) = _
  rw [Fintype.card_sum,Fintype.card_prod]
  rfl

/-- Both ports used: Hughes adds the spare links to both orientations of G8a. -/
theorem both_sizes (hP : Meets P i) (hQ : Meets Q j) (h : Clear Ω c) :
    let e := Fintype.card (extras (ofAnnals P) i (frame_facing f).left).ι
    let e' := Fintype.card (extras (ofAnnals Q) j (frame_facing f).right).ι
    let m := (ofAnnals P).through i s
    let n := (ofAnnals Q).through j (!s)
    let one := (ofAnnals P).loose i s + m * Fintype.card (ofAnnals Q).ι
    let two := (ofAnnals Q).loose j (!s) + n * Fintype.card (ofAnnals P).ι
    sizes (Eliminate f P Q) = {one + (m * e + e'),two + (n * e' + e)} ∧
      sizes (Compound.Reduce f P Q) = {one,two} := by
  intro e e' m n one two
  constructor
  · rw [sizes_two (fun Z => both_hit (f:=f) hP hQ h) (first_proof (f:=f) hP hQ)
      (second_proof (f:=f) hP hQ),first_card,first_card,insert_card,insert_card]
  · have live {Θ Λ : ASeq} {k l : Addr} {b : Bool} {U : Annals Θ} {V : Annals Λ}
        (g : Compound.Frame Θ Λ Ω k l (lit x b)) (hU : Meets U k) (hV : Meets V l) :
        ∃ Z : Annals Ω, ((ofAnnals U).insert (ofAnnals V) (frame_facing g)).Iso (ofAnnals Z) :=
      ⟨_,separated_compose g U V fun _ => (port_meets V g.second).mpr hV⟩
    have two' : ∃ Z : Annals Ω,
        ((ofAnnals Q).insert (ofAnnals P) (frame_facing f).swap).Iso (ofAnnals Z) :=
      ⟨_,separated_compose_swap f P Q fun _ => (port_meets P f.first).mpr hP⟩
    rw [sizes_two (fun Z => g8a_iff (f:=f) hP hQ) (live f hP hQ) two',insert_card,insert_card]

/-- One port unused: between one and m + 1 copies of the spare links, and one
copy when garbage is collected first. -/
theorem missed_sizes (hQ : ¬ Meets Q j) (h : Clear Ω c) :
    let e := Fintype.card (extras (ofAnnals P) i (frame_facing f).left).ι +
      Fintype.card (extras (ofAnnals Q) j (frame_facing f).right).ι
    sizes (Eliminate f P Q) = {n | ∃ k ≤ (ofAnnals P).through i s, n = (k + 1) * e} ∧
      sizes (EliminateEarly f P Q) = {e} := by
  intro e
  have no : ¬ (Meets P i ∧ Meets Q j) := fun k => hQ k.2
  have size (k : ℕ) : Fintype.card (copies (Fin (k + 1)) (leftovers f P Q)).ι = (k + 1) * e := by
    rw [copies_card,Fintype.card_fin,leftovers_card]
  constructor
  · ext n
    constructor
    · rintro ⟨Z,r,rfl⟩
      obtain ⟨k,a,b⟩ := (missed_right hQ h).mp r
      exact ⟨k,a,b.card.symm.trans (size k)⟩
    · rintro ⟨k,a,rfl⟩
      obtain ⟨Z,b⟩ := copies_proof (f:=f) no k
      exact ⟨Z,(missed_right hQ h).mpr ⟨k,a,b⟩,b.card.symm.trans (size k)⟩
  · ext n
    constructor
    · rintro ⟨Z,r,rfl⟩
      exact ((missed_early no h).mp r).card.symm.trans leftovers_card
    · rintro rfl
      obtain ⟨Z,b⟩ := copies_proof (f:=f) no 0
      have b := (copies_single _ rfl).symm.trans b
      exact ⟨Z,(missed_early no h).mpr b,b.card.symm.trans leftovers_card⟩

lemma sizes_one {R : Annals Ω → Prop} {U : Linking Ω} (h : ∀ Z, R Z ↔ U.Iso (ofAnnals Z))
    (a : ∃ Z : Annals Ω, U.Iso (ofAnnals Z)) : sizes R = {Fintype.card U.ι} := by
  rw [sizes_two (fun Z => (h Z).trans or_self_iff.symm) a a,Set.pair_eq_singleton]

end Sizes

/-! ## The cases -/

/-- A link at the cut port beside a link that avoids it. -/
def pair : Bool → Kind
  | false => .low
  | true => .spare

def P₁ : Annals (ctx {[0],[2],[4],[5]}) := proof _ pair (by decide)
def P₂ : Annals (ctx {[0],[2]}) := proof _ (fun _ : Unit => .low) (by decide)
def P₃ : Annals (ctx {[0],[4],[5]}) := proof _ (fun _ : Unit => .spare) (by decide)
def Q₁ : Annals (ctx {[1],[3]}) := proof _ (fun _ : Unit => .high) (by decide)
def Q₂ : Annals (ctx {[1],[3]}) := proof _ (fun _ : Bool => .high) (by decide)
def Q₃ : Annals (ctx {[1],[4],[5]}) := proof _ (fun _ : Unit => .spare) (by decide)
def Q₄ : Annals (ctx {[1],[6],[7]}) := proof _ (fun _ : Unit => .other) (by decide)

lemma cut₁ : Compound.Frame (ctx {[0],[2],[4],[5]}) (ctx {[1],[3]}) (ctx {[2],[3],[4],[5]})
    [0] [1] (lit 0 false) := frame (by decide) (by decide) (by decide) (by decide)
lemma cut₂ : Compound.Frame (ctx {[0],[2]}) (ctx {[1],[4],[5]}) (ctx {[2],[4],[5]})
    [0] [1] (lit 0 false) := frame (by decide) (by decide) (by decide) (by decide)
lemma cut₃ : Compound.Frame (ctx {[0],[4],[5]}) (ctx {[1],[6],[7]}) (ctx {[4],[5],[6],[7]})
    [0] [1] (lit 0 false) := frame (by decide) (by decide) (by decide) (by decide)

variable {Ω : ASeq}

lemma P₁_hits : (ofAnnals P₁).through [0] false = 1 := through_eq.trans (by decide)

lemma P₁_loose : (ofAnnals P₁).loose [0] false = 1 := loose_eq.trans (by decide)

lemma P₁_extras (w : Within _ Ω [0]) : Fintype.card (extras (ofAnnals P₁) [0] w).ι = 1 :=
  (extras_card w).trans (by decide)

lemma Q₁_hits : (ofAnnals Q₁).through [1] (!false) = 1 := through_eq.trans (by decide)

lemma Q₁_loose : (ofAnnals Q₁).loose [1] (!false) = 0 := loose_eq.trans (by decide)

lemma Q₁_extras (w : Within _ Ω [1]) : Fintype.card (extras (ofAnnals Q₁) [1] w).ι = 0 :=
  (extras_card w).trans (by decide)

lemma Q₂_hits : (ofAnnals Q₂).through [1] (!false) = 2 := through_eq.trans (by decide)

lemma Q₂_loose : (ofAnnals Q₂).loose [1] (!false) = 0 := loose_eq.trans (by decide)

lemma Q₂_extras (w : Within _ Ω [1]) : Fintype.card (extras (ofAnnals Q₂) [1] w).ι = 0 :=
  (extras_card w).trans (by decide)

lemma P₁_meets : Meets P₁ [0] := meets_iff.mpr ⟨false,false,rfl⟩
lemma Q₁_meets : Meets Q₁ [1] := meets_iff.mpr ⟨(),true,rfl⟩
lemma Q₂_meets : Meets Q₂ [1] := meets_iff.mpr ⟨false,true,rfl⟩

/-- A Mix-separated pair beside the cut link. Hughes's results have an extra
copy of it, and none is a result of G8a. -/
theorem mix_pair : sizes (Eliminate cut₁ P₁ Q₁) = {3} ∧
    sizes (Compound.Reduce cut₁ P₁ Q₁) = {2} := by
  obtain ⟨c,h⟩ := exists_clear (Ω:=ctx _) ctx_finite
  have k := both_sizes (f:=cut₁) P₁_meets Q₁_meets h
  dsimp only at k
  rw [P₁_hits,P₁_loose,P₁_extras,Q₁_hits,Q₁_loose,Q₁_extras,
    show Fintype.card (ofAnnals P₁).ι = 2 from links_card,
    show Fintype.card (ofAnnals Q₁).ι = 1 from links_card] at k
  simpa using k

theorem mix_pair_apart : ¬ ∃ Z, Eliminate cut₁ P₁ Q₁ Z ∧ Compound.Reduce cut₁ P₁ Q₁ Z :=
  sizes_disjoint (by rw [mix_pair.1,mix_pair.2]; simp)

/-- The crossed exception. P₁ has a spare link and Q₂ uses the cut port once
more than P₁. The first result of Hughes is the second of G8a. -/
theorem crossed : Exceptional P₁ Q₂ [0] [1] false := by
  obtain ⟨e,a,b⟩ := proof_iso (S:={[0],[2],[4],[5]}) (t:=pair) (h:=by decide)
  have spare : ¬ Spare Q₂ [1] := by
    unfold Spare
    rw [residual_extras (frame_facing cut₁).right,Q₂_extras]
    exact lt_irrefl 0
  refine ⟨?_,?_,fun u v _ k => (a u v).mp k,spare,.inl P₁_hits⟩
  · by_contra n
    push Not at n
    have := P₁_loose
    unfold loose at this
    rw [Fintype.card_eq_zero_iff.mpr ⟨fun k => k.property (n k.val)⟩] at this
    cases this
  · rw [Q₂_hits,P₁_hits]

theorem crossed_pair : (∃ Z, Eliminate cut₁ P₁ Q₂ Z ∧ Compound.Reduce cut₁ P₁ Q₂ Z) ∧
    sizes (Eliminate cut₁ P₁ Q₂) = {4,5} ∧ sizes (Compound.Reduce cut₁ P₁ Q₂) = {3,4} := by
  obtain ⟨c,h⟩ := exists_clear (Ω:=ctx _) ctx_finite
  refine ⟨(shared_iff P₁_meets Q₂_meets h).mpr (.inr (.inl crossed)),?_⟩
  have k := both_sizes (f:=cut₁) P₁_meets Q₂_meets h
  dsimp only at k
  rw [P₁_hits,P₁_loose,P₁_extras,Q₂_hits,Q₂_loose,Q₂_extras,
    show Fintype.card (ofAnnals P₁).ι = 2 from links_card,
    show Fintype.card (ofAnnals Q₂).ι = 2 from links_card] at k
  simpa using k

/-! ## Unused ports -/

lemma P₂_meets : Meets P₂ [0] := meets_iff.mpr ⟨(),false,rfl⟩
lemma P₃_meets : ¬ Meets P₃ [0] := fun h => by
  obtain ⟨_,b,e⟩ := meets_iff.mp h
  cases b <;> cases e
lemma Q₃_meets : ¬ Meets Q₃ [1] := fun h => by
  obtain ⟨_,b,e⟩ := meets_iff.mp h
  cases b <;> cases e
lemma Q₄_meets : ¬ Meets Q₄ [1] := fun h => by
  obtain ⟨_,b,e⟩ := meets_iff.mp h
  cases b <;> cases e

/-- Only P₂ uses the cut port. Hughes's reduction ends with one or two copies of
Q₃ if garbage waits, and with one copy if it is collected first, as in G8a. -/
theorem unused_port : sizes (Eliminate cut₂ P₂ Q₃) = {1,2} ∧
    sizes (EliminateEarly cut₂ P₂ Q₃) = {1} ∧ sizes (Compound.Reduce cut₂ P₂ Q₃) = {1} := by
  obtain ⟨c,h⟩ := exists_clear (Ω:=ctx _) ctx_finite
  have k := missed_sizes (f:=cut₂) (P:=P₂) Q₃_meets h
  dsimp only at k
  rw [show (ofAnnals P₂).through [0] false = 1 from through_eq.trans (by decide),
    show Fintype.card (extras (ofAnnals P₂) [0] (frame_facing cut₂).left).ι = 0 from
      (extras_card _).trans (by decide),
    show Fintype.card (extras (ofAnnals Q₃) [1] (frame_facing cut₂).right).ι = 1 from
      (extras_card _).trans (by decide)] at k
  refine ⟨k.1.trans ?_,k.2,?_⟩
  · ext n
    constructor
    · rintro ⟨k,a,rfl⟩
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp a with rfl|rfl
      · exact .inl rfl
      · exact .inr rfl
    · rintro (rfl|rfl)
      · exact ⟨0,Nat.zero_le _,rfl⟩
      · exact ⟨1,le_rfl,rfl⟩
  · obtain ⟨Z,z⟩ := Compound.G8a.total (cut₂.atom P₂ Q₃)
    rw [sizes_one (fun Z => g8a_right (f:=cut₂) P₂_meets Q₃_meets)
      ⟨Z,(g8a_right (f:=cut₂) P₂_meets Q₃_meets).mp z⟩,loose_card (s:=!false) cut₂.second,
      show (ofAnnals Q₃).loose [1] (!false) = 1 from loose_eq.trans (by decide)]

/-- No input uses the cut port. Hughes keeps both proofs and G8a one. -/
theorem unused_ports : sizes (Eliminate cut₃ P₃ Q₄) = {2} ∧
    sizes (Compound.Reduce cut₃ P₃ Q₄) = {1} := by
  obtain ⟨c,h⟩ := exists_clear (Ω:=ctx _) ctx_finite
  have k := missed_sizes (f:=cut₃) (P:=P₃) Q₄_meets h
  dsimp only at k
  rw [show (ofAnnals P₃).through [0] false = 0 from through_eq.trans (by decide),
    show Fintype.card (extras (ofAnnals P₃) [0] (frame_facing cut₃).left).ι = 1 from
      (extras_card _).trans (by decide),
    show Fintype.card (extras (ofAnnals Q₄) [1] (frame_facing cut₃).right).ι = 1 from
      (extras_card _).trans (by decide)] at k
  refine ⟨k.1.trans ?_,?_⟩
  · ext n
    constructor
    · rintro ⟨k,a,rfl⟩
      obtain rfl := Nat.le_zero.mp a
      rfl
    · rintro rfl
      exact ⟨0,le_rfl,rfl⟩
  · have one : Fintype.card ((ofAnnals P₃).rest [0] (frame_facing cut₃).left).ι = 1 :=
      (loose_card (s:=false) cut₃.first _).trans (loose_eq.trans (by decide))
    have two : Fintype.card ((ofAnnals Q₄).rest [1] (frame_facing cut₃).right).ι = 1 :=
      (loose_card (s:=!false) cut₃.second _).trans (loose_eq.trans (by decide))
    ext n
    constructor
    · rintro ⟨Z,r,rfl⟩
      rcases (g8a_neither (f:=cut₃) P₃_meets Q₄_meets).mp r with e|e
      · exact e.card.symm.trans one
      · exact e.card.symm.trans two
    · rintro rfl
      obtain ⟨Z,z⟩ := Compound.G8a.total (cut₃.atom P₃ Q₄)
      refine ⟨Z,z,?_⟩
      rcases (g8a_neither (f:=cut₃) P₃_meets Q₄_meets).mp z with e|e
      · exact e.card.symm.trans one
      · exact e.card.symm.trans two

/-! ## The two-by-two grid -/

open Atomic (Grid.input Grid.goal Grid.side Grid.out)

lemma grid_cut : Compound.Frame (Grid.side false).Γ (Grid.side true).Γ Grid.goal [2] [2]
    (lit 0 false) := Compound.ofPorts (Atomic.Grid.frame false)

/-- Both inputs contract the cut literal once. Hughes's results are the two
orientations of G8a, and they differ. -/
theorem grid : (∀ Z, Eliminate grid_cut (Grid.side false).X (Grid.side true).X Z ↔
      Compound.Reduce grid_cut (Grid.side false).X (Grid.side true).X Z) ∧
    Eliminate grid_cut (Grid.side false).X (Grid.side true).X (Grid.out false) ∧
    Eliminate grid_cut (Grid.side false).X (Grid.side true).X (Grid.out true) ∧
    ¬ (Grid.out false).toData.Iso (Grid.out true).toData := by
  have fin : (rootsOf Grid.goal).Finite := by
    refine (Set.toFinite {[0],[1]}).subset fun z m => ?_
    by_contra n
    have a : z ≠ [0] := fun e => n (.inl e)
    have b : z ≠ [1] := fun e => n (.inr e)
    exact m (by simp [Grid.goal,Perm.axOp,a,b])
  obtain ⟨c,h⟩ := exists_clear fin
  have same := mixfree_agreement (f:=grid_cut) (Atomic.Grid.free false) (Atomic.Grid.free true) h
  have ports {Z} (r : Compound.G8a (Atomic.Grid.frame false) Z) :=
    (same Z).mpr ((Compound.arbitrary_ports (Atomic.Grid.frame false)).mpr r)
  exact ⟨same,ports (.inl ⟨Atomic.Grid.ok false,Image.iso_refl _⟩),
    ports (.inr ⟨Atomic.Grid.ok true,Image.iso_refl _⟩),Atomic.Grid.orientations_distinct⟩

end PWS.LKStar.Hughes.Examples
