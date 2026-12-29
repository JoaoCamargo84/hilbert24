import ProofsWithoutSyntax.LKStarG13ProcEarly
import ProofsWithoutSyntax.LKStarG13WholeCut
import ProofsWithoutSyntax.LKStarHughesMixFree

/-!
# G13 I3: a proof without Mix has no proper part

`whole`: let every local tensor test hold and let there be one link more than conjunctions, the exact
count of G7e for proofs without Mix. Then no proper nonempty set of links is a proof on its own.
Unused formulas may occur. With the criterion of `LKStarG13ProcEarly` this decides early collection
for inputs without Mix: it gives the results of G7e iff one of the inputs uses its cut formula.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G13.Proc

open PWS.LKStar.Formula Graph
open Perm (Addr ASeq)
open Hughes
open Hughes.Linking
open Image (Annals localJoins localJoins_empty localJoins_map row hit Covers)

variable {Γ : ASeq} {L M : Linking Γ} {K : Set L.ι}

/-- The conjunctions of a linking, counted as in G6-MF. -/
def joins (L : Linking Γ) : ℕ := ∑ᶠ z, ((Γ z).map fun A => localJoins L.C A (L.rows z)).getD 0

lemma joins_iso (e : L.Iso M) : joins L = joins M := by
  obtain ⟨e,a,l⟩ := e
  let f : Token L.ι ≃ Token M.ι := e.prodCongr (Equiv.refl _)
  refine finsum_congr fun z => ?_
  cases Γ z with
  | none => rfl
  | some A =>
    refine localJoins_map f a fun u s => ?_
    change L.loc u = _ ↔ M.loc (e u.1,u.2) = _
    rw [l]

lemma joins_annals (X : Annals Γ) : joins (ofAnnals X) = Image.joins X := by
  obtain ⟨e,a,_,c⟩ := ofAnnals_data X
  let f : Token (ofAnnals X).ι ≃ X.W := e
  refine finsum_congr fun z => ?_
  cases Γ z with
  | none => rfl
  | some A =>
    refine localJoins_map f a fun u s => ?_
    have h : X.h (f u) = (ofAnnals X).site u := c u
    have k := (ofAnnals X).site_loc u
    change (ofAnnals X).loc u = _ ↔ _
    rw [row,h,← k]
    exact ⟨fun e => ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩,fun e => Prod.ext e.1 e.2⟩

/-- The roots that L uses. -/
def used (L : Linking Γ) : ASeq := fun z => if ∃ u, (L.loc u).1 = z then Γ z else none

lemma used_at (u : Token L.ι) : used L (L.loc u).1 = Γ (L.loc u).1 := ite_eq_left ⟨u,rfl⟩

lemma used_leaf {l : Loc} {a : Atom ℕ} (m : ∃ u, (L.loc u).1 = l.1) :
    Leaf (used L) l a ↔ Leaf Γ l a := by
  have e : used L l.1 = Γ l.1 := ite_eq_left m
  unfold Leaf
  rw [e]

lemma used_raw {l m : Loc} (h : ∃ u, (L.loc u).1 = l.1) :
    (raw (used L)).Adj l m ↔ (raw Γ).Adj l m := by
  have e : used L l.1 = Γ l.1 := ite_eq_left h
  change (_ ∧ _) ↔ (_ ∧ _)
  rw [e]

lemma used_carry (L : Linking Γ) : Carry Γ (used L) {l | ∃ u, (L.loc u).1 = l.1} id where
  leaf m h := (used_leaf m).mpr h
  adj m _ _ _ := used_raw m
  back {l y a} m _ h := by
    have k := (used_raw m).mp h
    obtain ⟨u,e⟩ := m
    exact ⟨y,⟨u,e.trans k.1⟩,k,rfl⟩

/-- L over the roots that it uses. -/
def tight (L : Linking Γ) : Linking (used L) :=
  L.carry Set.univ (used_carry L) fun u _ => ⟨u,rfl⟩

lemma tight_lifts : (tight L).Lifts {k | k.val ∈ K} ↔ L.Lifts K := by
  have e : Subtype.val '' {k : (Set.univ : Set L.ι) | k.val ∈ K} = K :=
    Set.ext fun k => ⟨fun ⟨_,m,e⟩ => e ▸ m,fun m => ⟨⟨k,trivial⟩,m,rfl⟩⟩
  refine carry_lifts.trans (Iff.trans (iff_of_eq (congrArg (L.LiftsIn _) e)) ?_)
  exact ⟨fun h u m y r => h m ⟨u,r.1⟩ r,fun h u m y _ r => h m r⟩

lemma tight_joins : joins (tight L) = joins L := by
  refine finsum_congr fun z => ?_
  let f : Token (tight L).ι ≃ Token L.ι := (Equiv.Set.univ L.ι).prodCongr (Equiv.refl _)
  by_cases h : ∃ u, (L.loc u).1 = z
  · have e : used L z = Γ z := ite_eq_left h
    rw [e]
    cases Γ z with
    | none => rfl
    | some A => exact localJoins_map f (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
  · have e : used L z = none := ite_eq_right h
    rw [e]
    cases Γ z with
    | none => rfl
    | some A =>
      refine (localJoins_empty ?_).symm
      rintro u ⟨p,e⟩
      exact h ⟨u,congrArg Prod.fst e⟩

/-- **A linking with the tensor test and one link more than conjunctions has no proper part.** -/
theorem whole (hi : Perm.Incomp Γ) (l : L.Lifts Set.univ) (t : L.Tight)
    (m : Nat.card L.ι = 1 + joins L) (h : L.Lifts K) (n : K.Nonempty) : K = Set.univ := by
  let T := tight L
  have l' : T.Lifts Set.univ := tight_lifts.mpr l
  have ne : Nonempty T.ι := let ⟨k,_⟩ := n; ⟨⟨k,trivial⟩⟩
  let P := T.proof ne l'
  have i : (ofAnnals P).Iso T := ofAnnals_proof T ne l'
  have inc : Perm.Incomp (used L) := by
    have sub {z} (h : used L z ≠ none) : Γ z ≠ none := by
      unfold used at h
      split_ifs at h with k
      · exact h
      · exact (h rfl).elim
    exact fun y z a b => hi y z (sub a) (sub b)
  have cov : Covers P := by
    intro z a
    have a : ∃ u, (L.loc u).1 = z := by
      by_contra b
      exact a (ite_eq_right b)
    obtain ⟨u,e⟩ := a
    exact (ofAnnals_reaches P z).mp ((i.reaches (i:=z)).mpr ⟨(⟨u.1,trivial⟩,u.2),trivial,e⟩)
  have tst : Image.JoinOK P := by
    refine (joinOK_iff_tight P).mpr (i.symm.tight rfl ?_)
    exact t.carry fun l m n a a' a'' _ _ _ _ _ _ _ _ k => k
  have card : Nat.card T.ι = Nat.card L.ι := Nat.card_congr (Equiv.Set.univ L.ι)
  have cnt : Nat.card P.W = 2 * (1 + Image.joins P + 0) := by
    obtain ⟨e,_⟩ := ofAnnals_data P
    have e : Token (ofAnnals P).ι ≃ P.W := e
    obtain ⟨g,_⟩ := i
    rw [← Nat.card_congr e,← joins_annals,joins_iso ⟨g,‹_›⟩,tight_joins,Nat.card_prod,
      Nat.card_congr g,card,m,Nat.card_eq_fintype_card (α:=Bool),Fintype.card_bool]
    omega
  have s : Atomic.StrongAt P 0 := (Image.strong_image_mixes_iff inc P 0).mpr ⟨cov,tst,cnt⟩
  obtain ⟨g,a,b⟩ := i.symm
  have k := mixfree_whole s ((lifts_equiv a b).mp (tight_lifts.mpr h))
    (let ⟨k,m⟩ := n; ⟨_,⟨k,trivial⟩,m,rfl⟩)
  refine Set.eq_univ_iff_forall.mpr fun k' => ?_
  obtain ⟨q,m,e⟩ : g ⟨k',trivial⟩ ∈ g '' {k | k.val ∈ K} := k ▸ Set.mem_univ _
  have := g.injective e
  subst this
  exact m

end PWS.LKStar.G13.Proc

namespace PWS.LKStar.Units.Structural.G13.Proc

open PWS.LKStar.Units PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Image (shape Annals JoinOK pairs singles joins colour_count)
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)
open PWS.LKStar.Units.Structural.Compound (Frame Blank Reduce falsehood_blank)
open PWS.LKStar.Units.Structural.G13.Dress
open PWS.LKStar.Units.Structural.G13.Whole (Fair)
open PWS.LKStar.Image (localJoins)
open PWS.LKStar.Hughes (Linking)
open PWS.LKStar.G13.Proc (whole Rule)

variable {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula} {X : Annals Γ} {Y : Annals Δ} {Z : Annals Ω}
  {E : Set ℕ} {L : Linking (dressSeq E Γ)} {K : Set L.ι} {r : Rule}

lemma joins_dress {V : Type} {G : SimpleGraph V} (A : Formula) (P : V → Path → Prop) :
    localJoins G (dress A) P = localJoins G (shape A) P := by
  induction A generalizing P with
  | lit | top | bot => rfl
  | conj A B i j =>
    exact congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) (i _) (j _))
  | disj A B i j => exact congrArg₂ (· + ·) (i _) (j _)

/-- The dressed proof has the same conjunctions. -/
theorem joins_worn (h : Worn L X) : LKStar.G13.Proc.joins L = joins X := by
  obtain ⟨w⟩ := h
  let F (c : LKStar.Perm.Addr) : ℕ :=
    ((dressSeq E Γ c).map fun A => localJoins L.C A (L.rows c)).getD 0
  have sup : Function.support F ⊆ Set.range home := by
    intro c m
    by_contra n
    apply m
    change ((dressSeq E Γ c).map fun A => localJoins L.C A (L.rows c)).getD 0 = 0
    cases e : dressSeq E Γ c with
    | none => rfl
    | some A =>
      rcases dress_live (by rw [e]; simp : dressSeq E Γ c ≠ none) with ⟨z,rfl,_⟩|⟨d,o,rfl⟩
      · exact (n ⟨z,rfl⟩).elim
      · obtain rfl : LKStar.Formula.lit 0 true = A := by simpa [dress_spare,o] using e
        rfl
  have h1 : ∑ᶠ c, F c = ∑ᶠ z, F (home z) := by
    rw [← finsum_mem_range (f:=F) (g:=home) (fun _ _ => home_inj.mp),finsum_mem_def,
      Set.indicator_eq_self.mpr sup]
  refine h1.trans (finsum_congr fun z => ?_)
  change ((dressSeq E Γ (home z)).map fun A => localJoins L.C A (L.rows (home z))).getD 0 = _
  rw [dress_home]
  cases Γ z with
  | none => rfl
  | some A => exact (joins_dress A _).trans ((w.transfer z).count _).symm

/-- The dressed proof has one link for every pair and every singleton. -/
theorem card_worn (h : Worn L X) : Nat.card L.ι = pairs X + singles X := by
  obtain ⟨w⟩ := h
  rw [colour_count]
  have col (v v' : X.W) : (w.e.symm v).1.1 = (w.e.symm v').1.1 ↔ X.colouring.r v v' := by
    rw [w.col,w.e.apply_symm_apply,w.e.apply_symm_apply]
  refine (Nat.card_congr (Equiv.ofBijective
    (Quotient.lift (fun v => (w.e.symm v).1.1) fun v v' e => (col v v').mpr e) ⟨?_,?_⟩)).symm
  · intro a b
    refine Quotient.inductionOn₂ a b fun v v' e => Quotient.sound ((col v v').mp e)
  · intro k
    refine ⟨⟦w.e ⟨(k,false),kept_false L k⟩⟧,?_⟩
    change (w.e.symm (w.e _)).1.1 = k
    rw [w.e.symm_apply_apply]

/-- **A proof without Mix has no proper part.** Unused formulas are allowed. -/
theorem part_whole (hi : Perm.Incomp Γ) (w : Worn L X) (j : JoinOK X) (m : Fair X)
    (h : L.Lifts K) (n : K.Nonempty) : K = Set.univ :=
  whole (dress_incomp hi) w.lifts (w.joinOK.mpr j)
    ((card_worn w).trans (m.trans (congrArg (1 + ·) (joins_worn w).symm))) h n

theorem not_spare (hi : Perm.Incomp Γ) (j : JoinOK X) (m : Fair X) (u : Uses X i) :
    ¬ Spare X i := by
  obtain ⟨L,w,_⟩ := dressed (E:={0}) X rfl
  rw [spare_flat w]
  rintro ⟨K,n,l,r⟩
  obtain rfl := part_whole hi w j m l n
  obtain ⟨v,e⟩ := u
  obtain ⟨w⟩ := w
  exact r ⟨(w.e.symm v).1,trivial,by rw [w.loc,w.e.apply_symm_apply,← e]; rfl⟩

/-- **Early collection without Mix.** At a literal, ⊤ or ⊥ the early procedure and G7e have the same
results iff an input uses its cut formula. -/
theorem early_fair (f : Frame Γ Δ Ω i j A) (e : ∃ x s, dress A = .lit x s)
    (fin : Structural.Image.FiniteRoots Ω) (tx : Perm.Incomp Γ) (ty : Perm.Incomp Δ)
    (jx : JoinOK X) (jy : JoinOK Y) (mx : Fair X) (my : Fair Y) :
    (∀ Z, Eliminate true r false f X Y Z ↔ Reduce f X Y Z) ↔ Uses X i ∨ Uses Y j := by
  rw [early_agreement f e fin]
  exact ⟨And.left,fun h => ⟨h,not_spare tx jx mx,not_spare ty jy my⟩⟩

/-! ## The readings of a proof without weakening -/

lemma no_hit (b : ¬ Uses X i) : LKStar.Image.hit (Image.row X.h i) = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun v m => b ⟨v,Image.hit_row.mp m⟩

/-- Every formula that has a vertex in some proof has one here (`Whole.Unused`, hollow reading):
then a literal cut formula is used, and so is ⊤. -/
lemma uses_literal {n : ℕ} {s : Bool} (e : Γ i = some (.lit n s))
    (u : Whole.Unused Compound.Hollow X) : Uses X i := by
  by_contra b
  exact (Whole.plain_none (no_hit b)).mp (u i _ e)

lemma uses_top (e : Γ i = some .top) (u : Whole.Unused Compound.Hollow X) : Uses X i := by
  by_contra b
  exact (Whole.plain_none (no_hit b)).mp (u i _ e)

/-- **I3 for proofs without Mix and without weakening of a formula that a proof can use.** Early
collection gives exactly the results of G7e, at every literal cut and at every cut on ⊤ or ⊥, for
both rules for constants. -/
theorem early_hollow (f : Frame Γ Δ Ω i j A) (e : ∃ x s, dress A = .lit x s)
    (fin : Structural.Image.FiniteRoots Ω) (tx : Perm.Incomp Γ) (ty : Perm.Incomp Δ)
    (jx : JoinOK X) (jy : JoinOK Y) (mx : Fair X) (my : Fair Y)
    (ux : Whole.Unused Compound.Hollow X) (uy : Whole.Unused Compound.Hollow Y) :
    ∀ Z, Eliminate true r false f X Y Z ↔ Reduce f X Y Z := by
  refine (early_fair f e fin tx ty jx jy mx my).mpr ?_
  cases A with
  | lit n s => exact .inl (uses_literal f.first ux)
  | top => exact .inl (uses_top f.first ux)
  | bot => exact .inr (uses_top f.second uy)
  | conj | disj => obtain ⟨_,_,e⟩ := e; cases e

end PWS.LKStar.Units.Structural.G13.Proc
