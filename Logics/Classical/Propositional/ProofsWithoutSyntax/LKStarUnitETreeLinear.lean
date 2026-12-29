import ProofsWithoutSyntax.LKStarUnitETreeDisplay
import ProofsWithoutSyntax.LKStarUnitECompoundLinear

/-! G7e. Fibres after a cut with linear ports, and the smallest proofs.

The bound of the linear calculation is read on the vertex maps. A proof
consisting of one dual pair is determined by its two roots. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.CutTree

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Image (Site Annals JoinOK UnitOK row singles)
open PWS.LKStar.Units.Structural.Wide (Enumerates rank)
open PWS.LKStar.Units.Structural.Compound hiding ends
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val NetAt)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans iso_index)
open Cell

/-! ## Vertices are counted by the leaves of a slot -/

def leaves : Formula → List Path
  | .lit .. | .top => [[]]
  | .bot => []
  | .conj A B | .disj A B => (leaves A).map (false :: ·) ++ (leaves B).map (true :: ·)

lemma card_extract {ι : Type} (A : Formula) (t : Tree ι A) :
    Multiset.card (extract A t).support = ((leaves A).map (Compound.tally A t)).sum := by
  induction A with
  | lit | top => simp [extract,leaves,Compound.tally,Graph.collect,Graph.support,Graph.point]
  | bot => exact Empty.elim t
  | conj A B i j =>
    have key : ∀ s : Multiset (Tree ι A × Tree ι B),
        (s.map fun w => Multiset.card (fork true (extract A w.1) (extract B w.2)).support).sum =
        ((leaves A).map fun π => (s.map fun w => Compound.tally A w.1 π).sum).sum +
        ((leaves B).map fun π => (s.map fun w => Compound.tally B w.2 π).sum).sum := by
      intro s
      induction s using Multiset.induction_on with
      | empty => simp
      | cons w s ih =>
        have a : ((leaves A).map fun π => ((w ::ₘ s).map fun w => Compound.tally A w.1 π).sum).sum =
            ((leaves A).map (Compound.tally A w.1)).sum +
            ((leaves A).map fun π => (s.map fun w => Compound.tally A w.1 π).sum).sum := by
          simp only [Multiset.map_cons,Multiset.sum_cons]
          exact List.sum_map_add ..
        have b : ((leaves B).map fun π => ((w ::ₘ s).map fun w => Compound.tally B w.2 π).sum).sum =
            ((leaves B).map (Compound.tally B w.2)).sum +
            ((leaves B).map fun π => (s.map fun w => Compound.tally B w.2 π).sum).sum := by
          simp only [Multiset.map_cons,Multiset.sum_cons]
          exact List.sum_map_add ..
        rw [a,b,Multiset.map_cons,Multiset.sum_cons,ih,support_fork,Multiset.card_add,i,j]
        exact add_add_add_comm _ _ _ _
    have e : Multiset.card (extract (conj A B) t).support =
        (t.terms.map fun w => Multiset.card
          (fork true (extract A w.1) (extract B w.2)).support).sum := by
      change Multiset.card (Graph.collect _ _).support = _
      simp only [Graph.collect,Graph.support,Multiset.map_bind,Multiset.card_bind,
        Function.comp_def]
    rw [e,key]
    simp [leaves,Compound.tally,Function.comp_def]
  | disj A B i j =>
    have nil : (Graph.empty (ι:=ι)).support = 0 := rfl
    cases t with
    | left a =>
      change Multiset.card (fork false (extract A a) .empty).support = _
      rw [support_fork,nil]
      simp [leaves,Compound.tally,i,Function.comp_def]
    | right b =>
      change Multiset.card (fork false .empty (extract B b)).support = _
      rw [support_fork,nil]
      simp [leaves,Compound.tally,j,Function.comp_def]
    | both a b =>
      change Multiset.card (fork false (extract A a) (extract B b)).support = _
      rw [support_fork]
      simp [leaves,Compound.tally,i,j,Function.comp_def]

lemma card_support (x : Slot) :
    Multiset.card x.draw.support = ((leaves x.ty).map x.tally).sum := by
  cases x with
  | gap A => simp [Cell.draw,Graph.empty,Graph.support,Cell.tally]
  | hit v => exact card_extract _ _

lemma card_below {x y : Slot} (e : x.ty = y.ty) (h : ∀ π, x.tally π ≤ y.tally π) :
    Multiset.card x.draw.support ≤ Multiset.card y.draw.support := by
  rw [card_support,card_support,e]
  exact List.sum_le_sum fun π _ => h π

variable {Γ Δ Ω : ASeq} {X Y : Annals Γ} {zs ws : List Addr} {l m p : Rows} {x y : Slot}
  {z w i j : Addr} {A : Formula}

lemma hits_card (b : View X zs l) (s : Sound l) (k : ℕ) (u : zs[k]? = some z)
    (v : l[k]? = some x) : hits X z = Multiset.card x.draw.support := by
  rw [view_hits b k u v]
  apply Multiset.toFinset_card_of_nodup
  have m : x ∈ l := List.mem_of_getElem? v
  have sub : x.draw.support ≤ Compound.ends l := by
    clear b s u v
    induction l with
    | nil => cases m
    | cons y l ih =>
      rw [ends_cons]
      rcases List.mem_cons.mp m with rfl|m
      · exact Multiset.le_add_right _ _
      · exact (ih m).trans (Multiset.le_add_left _ _)
  exact Multiset.nodup_of_le sub s.nd

lemma Below.at_index (h : Below p l) (k : ℕ) {b : Slot} (v : l[k]? = some b) :
    ∃ a, p[k]? = some a ∧ ∀ π, a.tally π ≤ b.tally π := by
  induction h generalizing k with
  | nil => simp at v
  | cons a _ ih =>
    cases k with
    | zero => cases v; exact ⟨_,rfl,a⟩
    | succ k => exact ih k v

/-- Every presentation of X has a linear slot at i. -/
def LinearPort (X : Annals Γ) (i : Addr) : Prop :=
  ∀ {zs : List Addr} {x : Slot} {l : Rows},
    Enumerates Γ (i :: zs) → View X (i :: zs) (x :: l) → Sound (x :: l) → Linear x

/-- With two linear ports no residual root gains a vertex. -/
theorem linear_hits {X : Annals Γ} {Y : Annals Δ} {Z : Annals Ω} (f : Frame Γ Δ Ω i j A)
    (c : 1 < rank A) (hx : LinearPort X i) (hy : LinearPort Y j) (h : Reduce f X Y Z) :
    (∀ z, z ≠ i → Γ z ≠ none → hits Z z ≤ hits X z) ∧
    (∀ z, z ≠ j → Δ z ≠ none → hits Z z ≤ hits Y z) := by
  have L : Large graphs i j X Y Z := by
    cases A with
    | lit | top | bot => simp [rank] at c
    | conj | disj => exact h
  obtain ⟨zs,ws,x,l,y,m,p,q,e,d,u,s,v,t,k,o⟩ := L
  rw [graph_forest] at k
  have a := (f.tail e u.1).1
  have b := (f.swap.tail d v.1).1
  have r : y.ty = x.ty.dual := by rw [a,b]
  obtain ⟨g₁,g₂,g₃⟩ := calculate_safe k r s t
  obtain ⟨B,C⟩ := linear_calculation k r (hx e u s) (hy d v t)
  have len : zs.length = p.length := by
    have := u.1.length
    have := congrArg List.length g₁
    simp [ctx] at *
    omega
  constructor
  · intro z n k'
    obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp ((tail_enum e z).mpr ⟨n,k'⟩)
    have lt : k < zs.length := (List.getElem?_eq_some_iff.mp hk).1
    have lt' : k < l.length := by have := u.1.length; simp at this; omega
    obtain ⟨a,ha,le⟩ := Below.at_index B k (List.getElem?_eq_getElem lt')
    rw [hits_card o g₃ k (by rw [List.getElem?_append_left lt]; exact hk)
        (by rw [List.getElem?_append_left (len ▸ lt)]; exact ha),
      hits_card u s (k+1) hk (List.getElem?_eq_getElem lt')]
    refine card_below ?_ le
    have := congrArg (fun r => r[k]?) g₁
    simpa [ctx,ha,List.getElem?_eq_getElem lt'] using this
  · intro z n k'
    obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp ((tail_enum d z).mpr ⟨n,k'⟩)
    have lt : k < ws.length := (List.getElem?_eq_some_iff.mp hk).1
    have lt' : k < m.length := by have := v.1.length; simp at this; omega
    obtain ⟨a,ha,le⟩ := Below.at_index C k (List.getElem?_eq_getElem lt')
    rw [hits_card o g₃ (zs.length+k)
        (by rw [List.getElem?_append_right (by omega)]; simpa using hk)
        (by rw [List.getElem?_append_right (by omega),len]; simpa using ha),
      hits_card v t (k+1) hk (List.getElem?_eq_getElem lt')]
    refine card_below ?_ le
    have := congrArg (fun r => r[k]?) g₂
    simpa [ctx,ha,List.getElem?_eq_getElem lt'] using this

/-! ## Two small ports -/

lemma terms_pos {α β : Type} (s : Multiset α) (g : α → Expansion β) :
    Multiset.card s ≤ (s.map fun w => Multiset.card (g w).terms).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons w s ih =>
    have := Multiset.card_pos.mpr (g w).nonempty
    simp only [Multiset.card_cons,Multiset.map_cons,Multiset.sum_cons]
    omega

lemma linear_tensor {a : ℕ} {b : Bool} (e : Γ i = some (conj top (lit a b)))
    (h : hits X i ≤ 2) : LinearPort X i := by
  intro zs x l n v s
  have t : x.ty = conj top (lit a b) := by
    have := (List.cons.inj v.1).1
    exact Option.some.inj (this.symm.trans e)
  rw [hits_card v s 0 rfl rfl,card_support,t] at h
  rcases x with A|⟨A,t'⟩
  · exact fun _ => Nat.zero_le _
  · change A = _ at t
    subst A
    have h : (t'.terms.map fun w => Multiset.card (Expansion.terms (α:=ℕ) w.1)).sum +
        (t'.terms.map fun w => Multiset.card (Expansion.terms (α:=ℕ) w.2)).sum ≤ 2 := by
      simpa [leaves,Cell.tally,Compound.tally] using h
    have o := Multiset.card_pos.mpr t'.nonempty
    have p := terms_pos t'.terms (fun w => (w.1 : Expansion ℕ))
    have q := terms_pos t'.terms (fun w => (w.2 : Expansion ℕ))
    intro π
    rcases π with _|⟨_|_,_|⟨c,π⟩⟩
    · change Multiset.card t'.terms ≤ 1; omega
    · change (t'.terms.map fun w => Multiset.card (Expansion.terms (α:=ℕ) w.1)).sum ≤ 1; omega
    · simp [Cell.tally,Compound.tally]
    · change (t'.terms.map fun w => Multiset.card (Expansion.terms (α:=ℕ) w.2)).sum ≤ 1; omega
    · simp [Cell.tally,Compound.tally]

lemma linear_default {a : ℕ} {b : Bool} (e : Γ i = some (disj bot (lit a b)))
    (h : hits X i ≤ 1) : LinearPort X i := by
  intro zs x l n v s
  have t : x.ty = disj bot (lit a b) := by
    have := (List.cons.inj v.1).1
    exact Option.some.inj (this.symm.trans e)
  rw [hits_card v s 0 rfl rfl,card_support,t] at h
  rcases x with A|⟨A,t'⟩
  · exact fun _ => Nat.zero_le _
  · change A = _ at t
    subst A
    cases t' with
    | left u => exact Empty.elim u
    | both u _ => exact Empty.elim u
    | right u =>
      have h : Multiset.card (Expansion.terms (α:=ℕ) u) ≤ 1 := by
        simpa [leaves,Cell.tally,Compound.tally] using h
      intro π
      rcases π with _|⟨_|_,_|⟨c,π⟩⟩ <;> first | exact h | simp [Cell.tally,Compound.tally]

/-! ## A single dual pair over a target with other unhit roots -/

/-- One vertex at each of two roots and no other vertex. -/
structure At (X : Annals Γ) (z w : Addr) : Prop where
  neg : hits X z = 1
  pos : hits X w = 1
  only : ∀ u, (X.h u).z = z ∨ (X.h u).z = w

lemma At.map (h : At X z w) (e : X.toData.Iso Y.toData) : At Y z w := by
  refine ⟨(iso_hits e z).symm.trans h.neg,(iso_hits e w).symm.trans h.pos,fun u => ?_⟩
  obtain ⟨f,_,_,r⟩ := e
  obtain ⟨u,rfl⟩ := f.surjective u
  rw [show Y.h (f u) = X.h u from r u]
  exact h.only u

lemma lit_site {a : ℕ} {b : Bool} (e : Γ z = some (lit a b)) {u v : Site Γ}
    (h : u.z = z) (k : v.z = z) : u = v := by
  obtain ⟨x,B,m,s⟩ := u
  obtain ⟨y,C,n,t⟩ := v
  change x = z at h
  change y = z at k
  subst x; subst y
  obtain rfl := Option.some.inj (e.symm.trans m)
  cases Option.some.inj (e.symm.trans n)
  cases Atomic.Port.lit_eq a b s t
  rfl

lemma lit_label' {a : ℕ} {b : Bool} (e : Γ z = some (lit a b)) {u : Site Γ} (h : u.z = z) :
    u.label = if b then .neg a else .pos a := by
  obtain ⟨x,B,m,s⟩ := u
  change x = z at h
  subst x
  obtain rfl := Option.some.inj (e.symm.trans m)
  exact Atomic.Port.lit_label a b s

/-- The two roots determine the whole proof. -/
theorem At.iso {a : ℕ} (e : Γ z = some (lit a true)) (g : Γ w = some (lit a false))
    (h : At X z w) (k : At Y z w) : X.toData.Iso Y.toData := by
  have ne : z ≠ w := by rintro rfl; cases e.symm.trans g
  have table {X : Annals Γ} (h : At X z w) : ∃ f : Bool ≃ X.W,
      (X.h (f true)).z = z ∧ (X.h (f false)).z = w ∧
      (∀ b c, ¬ X.C.Adj (f b) (f c)) ∧ ∀ b c, X.colouring.r (f b) (f c) := by
    obtain ⟨⟨x,hx⟩,ux⟩ := Nat.card_eq_one_iff_exists.mp h.neg
    obtain ⟨⟨y,hy⟩,uy⟩ := Nat.card_eq_one_iff_exists.mp h.pos
    have all (u) : u = x ∨ u = y := (h.only u).imp
      (fun m => congrArg Subtype.val (ux ⟨u,m⟩)) (fun m => congrArg Subtype.val (uy ⟨u,m⟩))
    have xy : x ≠ y := by rintro rfl; exact ne (hx.symm.trans hy)
    let f : Bool ≃ X.W := Equiv.ofBijective (fun b => if b then x else y) ⟨by
      rintro (_|_) (_|_) m <;> simp at m <;> first | rfl | exact (xy m).elim | exact (xy m.symm).elim,
      fun u => (all u).elim (fun h => ⟨true,h.symm⟩) (fun h => ⟨false,h.symm⟩)⟩
    have no : ¬ X.C.Adj x y := by
      intro m
      have r := X.isSkewFibration.1 m
      have apart : ∀ u v : Site Γ, (PWS.LKStar.Units.Image.target Γ).Adj u v → u.z = v.z := by
        intro u v m
        cases m with
        | here => rfl
      exact ne (hx.symm.trans ((apart _ _ r).trans hy))
    have col : X.colouring.r x y := by
      have m := lit_label' e hx
      rcases X.axiomatic x with ⟨v,c,o⟩|⟨v,v',n,c,o⟩
      · have : x ∈ PWS.colourClass X.colouring x := X.colouring.refl x
        rw [c] at this
        obtain rfl : x = v := this
        rw [m] at o
        cases o
      · have vx : X.colouring.r x v := by
          change v ∈ PWS.colourClass X.colouring x; rw [c]; exact .inl rfl
        have vy : X.colouring.r x v' := by
          change v' ∈ PWS.colourClass X.colouring x; rw [c]; exact .inr rfl
        rcases all v with rfl|rfl
        · rcases all v' with rfl|rfl
          · exact (n rfl).elim
          · exact vy
        · exact vx
    refine ⟨f,hx,hy,?_,?_⟩
    · rintro (_|_) (_|_)
      · exact X.C.irrefl
      · exact fun m => no m.symm
      · exact no
      · exact X.C.irrefl
    · rintro (_|_) (_|_)
      · exact X.colouring.refl _
      · exact X.colouring.symm col
      · exact col
      · exact X.colouring.refl _
  obtain ⟨p,p₁,p₂,p₃,p₄⟩ := table h
  obtain ⟨q,q₁,q₂,q₃,q₄⟩ := table k
  refine iso_index p q (fun b c => iff_of_false (p₃ b c) (q₃ b c))
    (fun b c => iff_of_true (p₄ b c) (q₄ b c)) ?_
  rintro (_|_)
  · exact lit_site g q₂ p₂
  · exact lit_site e q₁ p₁

end PWS.LKStar.Units.Structural.CutTree
