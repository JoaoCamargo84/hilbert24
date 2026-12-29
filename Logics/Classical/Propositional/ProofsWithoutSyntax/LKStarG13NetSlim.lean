import ProofsWithoutSyntax.LKStarG13NetReach
import ProofsWithoutSyntax.LKStarUnitETwinTest

/-!
# G13 I4: the calculus without contraction of ⊤

Without contraction of ⊤ a proof has no twins: over every ⊤-leaf of every witness there is one wire.
The strategy keeps this, because it copies kingdoms. Every wire of a kingdom lies in the tree that
the kingdom is built around or in a witness inside the kingdom. So a copied wire of ⊤ goes into
another copy of its witness.

`act_plain`: the strategy never makes twins.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.G13.Net

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units PWS.LKStar.Units.Formula
open PWS.LKStar.Units.Structural.Perm (Val andVal ASeq Addr)
open PWS.LKStar.Units.Structural.Compound (Cell Row Rows live ctx panels Sound View)
open PWS.LKStar.Units.Structural.Wide (bag Raw both left right bag_append bag_cons bag_mem Enumerates)
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK Plain)
open PWS.LKStar.McKinley (join Within copy twice spread keep Clean some? number fresh put half Item Next)

variable {ι κ : Type} {A B : Formula} {S : Set ι} {l m : List (Val ι)}

/-! ## Every wire of a kingdom is needed -/

section Kingdom
variable {N T : Type} {Q : N → T → T → Prop} {w : T → T} {I : T → Prop} {part : N → Prop}

lemma first_part {α : Type} (p : α → Prop) : ∀ {r : List α}, (∃ e ∈ r, p e) →
    ∃ a e b, r = a ++ e :: b ∧ p e ∧ ∀ f ∈ a, ¬ p f := by
  intro r
  induction r with
  | nil => rintro ⟨_,h,-⟩; cases h
  | cons x r ih =>
    intro h
    by_cases q : p x
    · exact ⟨[],x,r,rfl,q,by simp⟩
    · obtain ⟨e,m,k⟩ := h
      rcases List.mem_cons.mp m with rfl|m
      · exact (q k).elim
      · obtain ⟨a,e,b,rfl,k,o⟩ := ih ⟨e,m,k⟩
        refine ⟨x :: a,e,b,rfl,k,fun f m => ?_⟩
        rcases List.mem_cons.mp m with rfl|m
        · exact q
        · exact o f m

/-- A path between two ends of a convex part passes a node of the part. -/
lemma loose (V : McKinley.Convex Q w I part) {r : List (Item N T)} (g : McKinley.Good Q r)
    (c : List.IsChain (Next w) r) (o : ∀ e ∈ r, ¬ part e.at_) (h : ∃ e, r.head? = some e ∧ I e.a) :
    ¬ ∃ e, r.getLast? = some e ∧ I e.b := by
  rintro ⟨z,hz,iz⟩
  obtain ⟨a,e,b,rfl,ie,k⟩ := first_part (fun e : Item N T => I e.b) ⟨z,List.mem_of_getLast? hz,iz⟩
  have sub : (a ++ [e]).Sublist (a ++ e :: b) := List.Sublist.append_left (by simp) a
  refine V (a ++ [e]) (g.sub sub) ?_ (fun f m => o f (sub.subset m)) ?_ ⟨e,by simp,ie⟩
  · have c : List.IsChain (Next w) (a ++ [e]) := by
      have : a ++ e :: b = (a ++ [e]) ++ b := by simp
      rw [this] at c
      exact (List.isChain_append.mp c).1
    rename_i c'
    clear sub g o h hz c'
    induction a with
    | nil => exact List.isChain_singleton _
    | cons x a ih =>
      have nx := k x (by simp)
      have ih := ih (fun f m => k f (by simp [m]))
      cases a with
      | nil =>
        obtain ⟨n,-⟩ := List.isChain_cons_cons.mp c
        exact List.isChain_cons_cons.mpr ⟨⟨n,nx⟩,List.isChain_singleton _⟩
      | cons y a =>
        obtain ⟨n,c⟩ := List.isChain_cons_cons.mp c
        exact List.isChain_cons_cons.mpr ⟨⟨n,nx⟩,ih c⟩
  · obtain ⟨f,hf,i⟩ := h
    refine ⟨f,?_,i⟩
    cases a with
    | nil => simpa using hf
    | cons x a => simpa using hf

/-- Every wire of a kingdom lies in its base or in a tensor inside the kingdom. -/
theorem kingdom_inner {L : List (LKStar.Perm.Val ι)} {M : Multiset (Token ι)} {x : ι}
    (h : x ∈ McKinley.kingdom L M) : (∃ u ∈ M, u.1 = x) ∨ ∃ P, McKinley.Tens L P ∧
      Within (McKinley.kingdom L M) (P.1 + P.2) ∧ ∃ u ∈ P.1 + P.2, u.1 = x := by
  set K := McKinley.kingdom L M with hK
  let K' : Set ι := {x | x ∈ K ∧ ((∃ u ∈ M, u.1 = x) ∨ ∃ P, McKinley.Tens L P ∧
    Within K (P.1 + P.2) ∧ ∃ u ∈ P.1 + P.2, u.1 = x)}
  have V : McKinley.Subnet K' L := by
    intro r g c o hd lst
    have V := McKinley.kingdom_subnet (l:=L) M
    refine loose V g (c.imp fun _ _ h => h.1) (fun e m w => o e m fun u q => ?_) ?_ ?_
    · exact ⟨w u q,.inr ⟨_,(g.1 e m).1,w,u,q,rfl⟩⟩
    · obtain ⟨e,a,b⟩ := hd; exact ⟨e,a,b.1⟩
    · obtain ⟨e,a,b⟩ := lst; exact ⟨e,a,b.1⟩
  have W : Within K' M := fun u m => ⟨McKinley.within_kingdom M u m,.inl ⟨u,m,rfl⟩⟩
  exact (McKinley.kingdom_le V W h).2

end Kingdom

/-! ## One wire over every ⊤-leaf -/

/-- Over every ⊤-leaf of every witness there is one wire. -/
def Thin (A : Formula) (t : Tree ι A) : Prop := ∀ p ∈ panels A t, Multiset.card p ≤ 1

def ThinV (v : Val ι) : Prop := Thin v.1 v.2

lemma panel_tops {t : Tree ι A} {p : Multiset ι} (h : p ∈ panels A t) : p ≤ tops A t := by
  induction A with
  | lit => exact h.elim
  | bot => exact nomatch t
  | top => exact le_of_eq h
  | conj A B i j =>
    obtain ⟨w,m,h⟩ := h
    refine le_trans ?_ (Multiset.le_bind (f:=fun w : Tree ι A × Tree ι B => tops A w.1 + tops B w.2) _ m)
    exact h.elim (fun h => (i h).trans (Multiset.le_add_right _ _))
      fun h => (j h).trans (Multiset.le_add_left _ _)
  | disj A B i j =>
    cases t with
    | left t => exact i h
    | right t => exact j h
    | both s t =>
      exact h.elim (fun h => (i h).trans (Multiset.le_add_right _ _))
        fun h => (j h).trans (Multiset.le_add_left _ _)

lemma panels_sub (f : Token ι → Expansion κ) (t : Tree ι A) (p : Multiset κ) :
    p ∈ panels A (sub f A t) ↔ ∃ q ∈ panels A t, p = bump f q := by
  induction A with
  | lit => exact ⟨fun h => h.elim,fun ⟨_,h,_⟩ => h.elim⟩
  | bot => exact nomatch t
  | top => exact ⟨fun h => ⟨_,rfl,h⟩,by rintro ⟨_,rfl,h⟩; exact h⟩
  | conj A B i j =>
    constructor
    · rintro ⟨w,m',h⟩
      obtain ⟨v,m,rfl⟩ := Multiset.mem_map.mp m'
      rcases h with h|h
      · obtain ⟨q,k,e⟩ := (i v.1).mp h; exact ⟨q,⟨v,m,.inl k⟩,e⟩
      · obtain ⟨q,k,e⟩ := (j v.2).mp h; exact ⟨q,⟨v,m,.inr k⟩,e⟩
    · rintro ⟨q,⟨v,m,h⟩,e⟩
      refine ⟨_,Multiset.mem_map_of_mem _ m,?_⟩
      exact h.imp (fun h => (i v.1).mpr ⟨q,h,e⟩) fun h => (j v.2).mpr ⟨q,h,e⟩
  | disj A B i j =>
    cases t with
    | left t => exact i t
    | right t => exact j t
    | both s t =>
      refine Iff.trans (or_congr (i s) (j t)) ?_
      constructor
      · rintro (⟨q,h,e⟩|⟨q,h,e⟩)
        · exact ⟨q,.inl h,e⟩
        · exact ⟨q,.inr h,e⟩
      · rintro ⟨q,h|h,e⟩
        · exact .inl ⟨q,h,e⟩
        · exact .inr ⟨q,h,e⟩

lemma thin_one {p : Multiset ι} {t : Tree ι A} (h : Thin A t) (m : p ∈ panels A t) : ∃ x, p = {x} := by
  obtain ⟨x,hx⟩ := Compound.panel_nonempty m
  exact Multiset.card_eq_one.mp (le_antisymm (h p m) (Multiset.card_pos_iff_exists_mem.mpr ⟨x,hx⟩))

lemma thin_sub {f : Token ι → Expansion κ} {t : Tree ι A} (h : Thin A t)
    (o : ∀ x ∈ tops A t, (f (x,false)).terms.card ≤ 1) : Thin A (sub f A t) := by
  intro p m
  obtain ⟨q,k,rfl⟩ := (panels_sub f t p).mp m
  obtain ⟨x,rfl⟩ := thin_one h k
  unfold bump
  rw [Multiset.singleton_bind]
  exact o x (Multiset.mem_of_le (panel_tops k) (Multiset.mem_singleton_self _))

/-- The wires of ⊤ in S lie in witnesses inside S. -/
def Seated (S : Set ι) (A : Formula) (t : Tree ι A) : Prop :=
  ∀ x ∈ tops A t, x ∈ S → ∃ P, Arms A t P ∧ Within S (P.1 + P.2) ∧ (x,false) ∈ P.1 + P.2

lemma thin_dup {t : Tree ι A} (h : Thin A t) (d : (supp A t).Nodup) (c : Seated S A t) :
    Thin A (dup S A t) := by
  induction A with
  | lit => exact fun _ m => m.elim
  | bot => exact nomatch t
  | top =>
    refine thin_sub h fun x m => ?_
    have n : x ∉ S := fun k => by
      obtain ⟨P,a,-⟩ := c x m k
      exact a
    rw [twice,ite_eq_right n]
    exact le_rfl
  | conj A B i j =>
    rw [supp_conj'] at d
    rintro p ⟨w,m,h'⟩
    obtain ⟨v,mv,m⟩ := Multiset.mem_bind.mp m
    have dv : (supp A v.1 + supp B v.2).Nodup := Multiset.nodup_of_le
      (Multiset.le_bind (f:=fun w : Tree ι A × Tree ι B => supp A w.1 + supp B w.2) _ mv) d
    have h₁ : Thin A v.1 := fun p k => h p ⟨v,mv,.inl k⟩
    have h₂ : Thin B v.2 := fun p k => h p ⟨v,mv,.inr k⟩
    unfold pair at m
    split_ifs at m with q
    · have one (b : Bool) (x : ι) : ((copy b (x,false) : Expansion (ι × Bool)).terms).card ≤ 1 := le_rfl
      rcases Multiset.mem_add.mp m with m|m <;> obtain rfl := Multiset.mem_singleton.mp m
      · exact h'.elim (thin_sub h₁ (fun x _ => one _ x) p) (thin_sub h₂ (fun x _ => one _ x) p)
      · exact h'.elim (thin_sub h₁ (fun x _ => one _ x) p) (thin_sub h₂ (fun x _ => one _ x) p)
    · obtain rfl := Multiset.mem_singleton.mp m
      -- a witness inside S that contains the wire lies in the same arm
      have key {x} (P : McKinley.Arm ι) (a : Arms (conj A B) t P) (w : Within S (P.1 + P.2))
          (k : (x,false) ∈ P.1 + P.2) (z : (x,false) ∈ supp A v.1 + supp B v.2) :
          Arms A v.1 P ∨ Arms B v.2 P := by
        obtain ⟨u',mu',a⟩ := a
        obtain ⟨u,mu,rfl⟩ := Multiset.mem_map.mp mu'
        have le : P.1 + P.2 ≤ supp A u.1 + supp B u.2 := by
          rcases a with rfl|a|a
          · rw [supp_wear,supp_wear]
          · exact ((a.le).trans (le_of_eq (supp_wear A u.1))).trans (Multiset.le_add_right _ _)
          · exact ((a.le).trans (le_of_eq (supp_wear B u.2))).trans (Multiset.le_add_left _ _)
        have same : u = v := by
          by_contra ne
          obtain ⟨r,hr⟩ := Multiset.exists_cons_of_mem mu
          have mv' : v ∈ r := by
            rw [hr] at mv
            exact (Multiset.mem_cons.mp mv).resolve_left fun e => ne e.symm
          rw [hr,Multiset.cons_bind] at d
          exact Multiset.disjoint_left.mp (Multiset.nodup_add.mp d).2.2 (Multiset.mem_of_le le k)
            (Multiset.mem_bind.mpr ⟨v,mv',z⟩)
        subst same
        rcases a with rfl|a|a
        · rw [supp_wear,supp_wear] at w; exact (q w).elim
        · exact .inl a
        · exact .inr a
      have low {P : McKinley.Arm ι} {C} {s : Tree ι C} (a : Arms C s P) : P.1 + P.2 ≤ supp C s :=
        a.le.trans (le_of_eq (supp_wear C s))
      rcases h' with h'|h'
      · refine i h₁ (Multiset.nodup_add.mp dv).1 (fun x mx xS => ?_) p h'
        obtain ⟨P,a,w,k⟩ := c x (Multiset.mem_bind.mpr ⟨v,mv,Multiset.mem_add.mpr (.inl mx)⟩) xS
        refine ⟨P,(key P a w k (Multiset.mem_add.mpr (.inl (tops_mem mx)))).resolve_right fun a => ?_,w,k⟩
        exact Multiset.disjoint_left.mp (Multiset.nodup_add.mp dv).2.2 (tops_mem mx)
          (Multiset.mem_of_le (low a) k)
      · refine j h₂ (Multiset.nodup_add.mp dv).2.1 (fun x mx xS => ?_) p h'
        obtain ⟨P,a,w,k⟩ := c x (Multiset.mem_bind.mpr ⟨v,mv,Multiset.mem_add.mpr (.inr mx)⟩) xS
        refine ⟨P,(key P a w k (Multiset.mem_add.mpr (.inr (tops_mem mx)))).resolve_left fun a => ?_,w,k⟩
        exact Multiset.disjoint_left.mp (Multiset.nodup_add.mp dv).2.2 (Multiset.mem_of_le (low a) k)
          (tops_mem mx)
  | disj A B i j =>
    cases t with
    | left t => rw [supp_left'] at d; exact i h d c
    | right t => rw [supp_right'] at d; exact j h d c
    | both s t =>
      rw [supp_both'] at d
      obtain ⟨d₁,d₂,d₃⟩ := Multiset.nodup_add.mp d
      have low {P : McKinley.Arm ι} {C} {s : Tree ι C} (a : Arms C s P) : P.1 + P.2 ≤ supp C s :=
        a.le.trans (le_of_eq (supp_wear C s))
      rintro p (k|k)
      · refine i (fun p m => h p (.inl m)) d₁ (fun x mx xS => ?_) p k
        obtain ⟨P,a,w,k⟩ := c x (Multiset.mem_add.mpr (.inl mx)) xS
        refine ⟨P,(show Arms A s P ∨ Arms B t P from a).resolve_right fun a => ?_,w,k⟩
        exact Multiset.disjoint_left.mp d₃ (tops_mem mx) (Multiset.mem_of_le (low a) k)
      · refine j (fun p m => h p (.inr m)) d₂ (fun x mx xS => ?_) p k
        obtain ⟨P,a,w,k⟩ := c x (Multiset.mem_add.mpr (.inr mx)) xS
        refine ⟨P,(show Arms A s P ∨ Arms B t P from a).resolve_left fun a => ?_,w,k⟩
        exact Multiset.disjoint_left.mp d₃ (Multiset.mem_of_le (low a) k) (tops_mem mx)

lemma panels_prune {t t' : Tree ι A} (h : prune S A t = some t') {p : Multiset ι}
    (m : p ∈ panels A t') : ∃ q ∈ panels A t, p ≤ q := by
  induction A with
  | lit => exact m.elim
  | bot => exact nomatch t
  | top =>
    obtain rfl : p = _ := m
    refine ⟨_,rfl,?_⟩
    simp only [prune,some?] at h
    split_ifs at h
    cases h
    exact Multiset.filter_le _ _
  | conj A B i j =>
    simp only [prune,some?] at h
    split_ifs at h
    cases h
    obtain ⟨w,m,k⟩ := m
    obtain ⟨v,mv,e⟩ := (Multiset.mem_filterMap _ _).mp m
    obtain ⟨a,ea,e⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨b,eb,rfl⟩ := Option.map_eq_some_iff.mp e
    rcases k with k|k
    · obtain ⟨q,n,le⟩ := i ea k; exact ⟨q,⟨v,mv,.inl n⟩,le⟩
    · obtain ⟨q,n,le⟩ := j eb k; exact ⟨q,⟨v,mv,.inr n⟩,le⟩
  | disj A B i j =>
    cases t with
    | left t =>
      obtain ⟨s,e,rfl⟩ := Option.map_eq_some_iff.mp h
      exact i e m
    | right t =>
      obtain ⟨s,e,rfl⟩ := Option.map_eq_some_iff.mp h
      exact j e m
    | both s t =>
      have h := (prune_both S s t).symm.trans h
      cases a : prune S A s with
      | none =>
        cases b : prune S B t with
        | none => rw [a,b] at h; cases h
        | some b' =>
          rw [a,b] at h
          cases h
          obtain ⟨q,n,le⟩ := j b m; exact ⟨q,.inr n,le⟩
      | some a' =>
        cases b : prune S B t with
        | none =>
          rw [a,b] at h
          cases h
          obtain ⟨q,n,le⟩ := i a m; exact ⟨q,.inl n,le⟩
        | some b' =>
          rw [a,b] at h
          cases h
          rcases m with m|m
          · obtain ⟨q,n,le⟩ := i a m; exact ⟨q,.inl n,le⟩
          · obtain ⟨q,n,le⟩ := j b m; exact ⟨q,.inr n,le⟩

lemma thin_prune {t t' : Tree ι A} (h : Thin A t) (e : prune S A t = some t') : Thin A t' := by
  intro p m
  obtain ⟨q,k,le⟩ := panels_prune e m
  exact (Multiset.card_le_card le).trans (h q k)

/-! ## Nets with one wire over every ⊤-leaf -/

/-- No tree of the net has two wires over one ⊤-leaf. -/
def ThinNet (N : State ι) : Prop := ∀ v ∈ N.vals, ThinV v

lemma thin_and {a b : Val ι} : ThinV (andVal a b) ↔ ThinV a ∧ ThinV b := by
  constructor
  · intro h
    exact ⟨fun p m => h p ⟨_,Multiset.mem_singleton_self _,.inl m⟩,
      fun p m => h p ⟨_,Multiset.mem_singleton_self _,.inr m⟩⟩
  · rintro ⟨h,k⟩ p ⟨w,m,q⟩
    obtain rfl := Multiset.mem_singleton.mp m
    exact q.elim (h p) (k p)

lemma thin_cons {c : Cut ι} {N : State ι} :
    ThinNet (N.cons c) ↔ (ThinV c.left ∧ ThinV c.right) ∧ ThinNet N := by
  unfold ThinNet
  rw [State.vals_cons,List.forall_mem_cons,Cut.val,thin_and]

lemma thin_subV {f : Token ι → Expansion κ} {v : Val ι} (h : ThinV v)
    (o : ∀ x ∈ topsV v, (f (x,false)).terms.card ≤ 1) : ThinV (subV f v) := thin_sub h o

lemma topsV_crown {v : Val ι} (h : v ∈ l) : ∀ x ∈ topsV v, x ∈ crown l := by
  intro x m
  obtain ⟨p,q,rfl⟩ := List.append_of_mem h
  rw [crown_app,crown_cons]
  exact Multiset.mem_add.mpr (.inr (Multiset.mem_add.mpr (.inl m)))

lemma thin_state_sub {f : Token ι → Expansion κ} {N : State ι} (h : ThinNet N)
    (o : ∀ x ∈ crown N.vals, (f (x,false)).terms.card ≤ 1) : ThinNet (N.sub f) := by
  intro v m
  rw [State.vals_sub] at m
  obtain ⟨w,mw,rfl⟩ := List.mem_map.mp m
  exact thin_subV (h w mw) fun x k => o x (topsV_crown mw x k)

lemma thin_state_prune {N : State ι} (h : ThinNet N) : ThinNet (N.prune S) := by
  intro v m
  rw [State.vals_prune] at m
  have old {w v : Val ι} (t : ThinV w) (e : pruneV S w = some v) : ThinV v := by
    obtain ⟨s,e',rfl⟩ := Option.map_eq_some_iff.mp e
    exact thin_prune t e'
  rcases List.mem_append.mp m with m|m
  · obtain ⟨c,mc,e⟩ := List.mem_filterMap.mp m
    obtain ⟨d,e₁,rfl⟩ := Option.map_eq_some_iff.mp e
    obtain ⟨a,ea,e₂⟩ := Option.bind_eq_some_iff.mp e₁
    obtain ⟨b,eb,rfl⟩ := Option.map_eq_some_iff.mp e₂
    obtain ⟨p,q⟩ := thin_and.mp (h _ (List.mem_append_left _ (List.mem_map_of_mem mc)))
    exact thin_and.mpr ⟨old p ea,old q eb⟩
  · obtain ⟨w,mw,e⟩ := List.mem_filterMap.mp m
    exact old (h w (List.mem_append_right _ mw)) e

/-- The wires of ⊤ in S lie in witnesses of the forest inside S. -/
def SeatedL (S : Set ι) (l : List (Val ι)) : Prop := ∀ x ∈ crown l, x ∈ S →
  ∃ P, Tens l P ∧ Within S (P.1 + P.2) ∧ (x,false) ∈ P.1 + P.2

lemma arms_low {P : McKinley.Arm ι} {t : Tree ι A} (a : Arms A t P) : P.1 + P.2 ≤ supp A t :=
  a.le.trans (le_of_eq (supp_wear A t))

/-- In a forest without a repeated wire the witness is in the tree of the wire. -/
lemma seated_at (d : (bag l).Nodup) (h : SeatedL S l) {v : Val ι} (m : v ∈ l) : Seated S v.1 v.2 := by
  intro x mx xS
  obtain ⟨P,⟨w',mw',a⟩,q,k⟩ := h x (topsV_crown m x mx) xS
  obtain ⟨w,mw,rfl⟩ := List.mem_map.mp mw'
  have a : Arms w.1 w.2 P := a
  have hw : (x,false) ∈ w.toks := Multiset.mem_of_le (arms_low a) k
  have hv : (x,false) ∈ v.toks := tops_mem mx
  have same : w = v := by
    obtain ⟨p,q,rfl⟩ := List.append_of_mem m
    rw [bag_append,bag_cons] at d
    obtain ⟨-,d₁,d₂⟩ := Multiset.nodup_add.mp d
    obtain ⟨-,-,d₃⟩ := Multiset.nodup_add.mp d₁
    rcases List.mem_append.mp mw with n|n
    · exact (Multiset.disjoint_left.mp d₂ (bag_mem.mpr ⟨w,n,hw⟩) (Multiset.mem_add.mpr (.inl hv))).elim
    · rcases List.mem_cons.mp n with n|n
      · exact n
      · exact (Multiset.disjoint_left.mp d₃ hv (bag_mem.mpr ⟨w,n,hw⟩)).elim
  subst same
  exact ⟨P,a,q,k⟩

lemma thin_state_dup {N : State ι} (h : ThinNet N) (d : (bag N.vals).Nodup) (c : SeatedL S N.vals) :
    ThinNet (N.dup S) := by
  intro v m
  rw [State.vals_dup] at m
  rcases List.mem_append.mp m with m|m
  · obtain ⟨c',mc,m⟩ := List.mem_flatMap.mp m
    have mem : c'.val ∈ N.vals := List.mem_append_left _ (List.mem_map_of_mem mc)
    have t := h _ mem
    have s := seated_at d c mem
    have nd : (supp c'.val.1 c'.val.2).Nodup := by
      obtain ⟨p,q,e⟩ := List.append_of_mem mem
      rw [e,bag_append,bag_cons] at d
      exact (Multiset.nodup_add.mp (Multiset.nodup_add.mp d).2.1).1
    -- the copies of a cut are the copies of its witness
    have same : ∀ w ∈ (c'.dup S).map Cut.val, ∃ p ∈ (pair S (dup S _) (dup S _)
        (c'.left.2,c'.right.2)).terms, w = andVal ⟨_,p.1⟩ ⟨_,p.2⟩ := by
      intro w mw
      unfold Cut.dup at mw
      have e : c'.val.toks = supp c'.left.1 c'.left.2 + supp c'.right.1 c'.right.2 :=
        toks_and c'.left c'.right
      unfold pair
      rw [e] at mw
      split_ifs at mw ⊢ with q
      · rcases List.mem_cons.mp mw with rfl|mw
        · exact ⟨_,Multiset.mem_add.mpr (.inl (Multiset.mem_singleton_self _)),rfl⟩
        · obtain rfl := List.mem_singleton.mp mw
          exact ⟨_,Multiset.mem_add.mpr (.inr (Multiset.mem_singleton_self _)),rfl⟩
      · obtain rfl := List.mem_singleton.mp mw
        exact ⟨_,Multiset.mem_singleton_self _,rfl⟩
    obtain ⟨p,mp,rfl⟩ := same v m
    have k := thin_dup t nd s
    have inn : p ∈ Expansion.terms (dup S c'.val.1 c'.val.2 : Expansion _) :=
      Multiset.mem_bind.mpr ⟨_,Multiset.mem_singleton_self _,mp⟩
    exact thin_and.mpr ⟨fun q m => k q ⟨p,inn,.inl m⟩,fun q m => k q ⟨p,inn,.inr m⟩⟩
  · obtain ⟨w,mw,rfl⟩ := List.mem_map.mp m
    have mem : w ∈ N.vals := List.mem_append_right _ mw
    have nd : (supp w.1 w.2).Nodup := by
      obtain ⟨p,q,e⟩ := List.append_of_mem mem
      rw [e,bag_append,bag_cons] at d
      exact (Multiset.nodup_add.mp (Multiset.nodup_add.mp d).2.1).1
    exact thin_dup (h w mem) nd (seated_at d c mem)

lemma thin_split {C : Formula} (p : Positive C) (c : Contractible C) {s t : Tree ι C}
    (h : Thin C (contract c s t)) : Thin C s ∧ Thin C t := by
  cases p with
  | atom => exact ⟨fun _ m => m.elim,fun _ m => m.elim⟩
  | tensor =>
    cases c
    constructor
    · rintro p ⟨w,m,k⟩; exact h p ⟨w,Multiset.mem_add.mpr (.inl m),k⟩
    · rintro p ⟨w,m,k⟩; exact h p ⟨w,Multiset.mem_add.mpr (.inr m),k⟩

variable {R R' : Set ℕ} {N M : State ℕ}

/-- **The strategy keeps one wire over every ⊤-leaf.** -/
theorem Move.thin (h : Move R N M R') (g : N.Good) (t : ThinNet N) : ThinNet M := by
  induction h with
  | order p _ ih =>
    refine ih ((Step.order p).good g) fun v m => t v ?_
    exact ((p.map _).append_right _).mem_iff.mpr m
  | @turn x y cs v r _ _ _ _ ih =>
    refine ih (Step.turn.good g) ?_
    have := thin_cons (c:=⟨x,y⟩) (N:=⟨cs,v,r⟩) |>.mp t
    exact thin_cons (c:=⟨y,x⟩) (N:=⟨cs,v,r⟩) |>.mpr ⟨this.1.symm,this.2⟩
  | @logical a b c d cs v r _ _ =>
    obtain ⟨⟨h₁,h₂⟩,h₃⟩ := thin_cons (c:=⟨andVal a b,both c d⟩) (N:=⟨cs,v,r⟩) |>.mp t
    obtain ⟨ha,hb⟩ := thin_and.mp h₁
    have hc : ThinV c := fun p m => h₂ p (.inl m)
    have hd : ThinV d := fun p m => h₂ p (.inr m)
    exact thin_cons (N:=State.cons ⟨b,d⟩ ⟨cs,v,r⟩) |>.mpr ⟨⟨ha,hc⟩,thin_cons.mpr ⟨⟨hb,hd⟩,h₃⟩⟩
  | @yank a x T cs v r _ _ =>
    have t := (thin_cons (N:=⟨cs,v,r⟩) |>.mp t).2
    refine thin_state_sub t fun y m => ?_
    have ne := yank_apart (R:=⟨cs,v,r⟩) g y m
    have : put x true (T : Expansion ℕ) (y,false) = .one y :=
      ite_eq_right fun e => ne (congrArg Prod.fst e)
    exact le_of_eq (congrArg (fun e : Expansion ℕ => e.terms.card) this)
  | @contraction C p c s₁ s₂ t₀ S cs v r eS i top k free =>
    set R₀ : State ℕ := ⟨cs,v,r⟩ with hR
    obtain ⟨⟨h₁,h₂⟩,h₃⟩ := thin_cons (N:=R₀) |>.mp t
    obtain ⟨a₁,a₂⟩ := thin_split p c h₁
    obtain ⟨name,raw⟩ := g.raw
    have nd : (bag (R₀.cons ⟨⟨C,contract c s₁ s₂⟩,t₀⟩).vals).Nodup := raw.distinct
    have nd' := nd
    rw [State.vals_cons,bag_cons,Cut.val,toks_and] at nd'
    obtain ⟨n₁,n₂,n₃⟩ := Multiset.nodup_add.mp nd'
    have w : Within S t₀.toks := eS ▸ within_kingdom _ _
    -- the wires of ⊤ in the kingdom lie in witnesses of the other trees
    have seat : SeatedL S R₀.vals := by
      intro x mx xS
      have mb := crown_mem mx
      have xK : x ∈ McKinley.kingdom ((R₀.cons ⟨⟨C,contract c s₁ s₂⟩,t₀⟩).vals.map wearV) t₀.toks := by
        have := xS
        rw [eS] at this
        exact this
      rcases kingdom_inner xK with ⟨u,mu,e⟩|⟨P,tP,wP,u,mu,e⟩
      · -- the wire would also be in the negative tree
        exfalso
        have ue : u = (x,false) := by
          have ub : u ∈ bag (R₀.cons ⟨⟨C,contract c s₁ s₂⟩,t₀⟩).vals := by
            rw [State.vals_cons,bag_cons,Cut.val,toks_and]
            exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr mu)))
          have nm : ∀ v ∈ (R₀.cons ⟨⟨C,contract c s₁ s₂⟩,t₀⟩).vals, Named name v.1 v.2 := fun v m =>
            (labelled_iff v.1 v.2).mp (raw.labels v m)
          have nx : name x = none := crown_none (fun v m => nm v (List.mem_cons_of_mem _ m)) mx
          have := (none_crown nm ub (by rw [e]; exact nx)).1
          exact Prod.ext e this
        exact Multiset.disjoint_left.mp n₃ (Multiset.mem_add.mpr (.inr (ue ▸ mu))) mb
      · have wP : Within S (P.1 + P.2) := eS ▸ wP
        have tP : Tens (R₀.cons ⟨⟨C,contract c s₁ s₂⟩,t₀⟩).vals P := tP
        rw [State.vals_cons] at tP
        have cases₁ : Arms (Cut.val ⟨⟨C,contract c s₁ s₂⟩,t₀⟩).1 (Cut.val ⟨⟨C,contract c s₁ s₂⟩,t₀⟩).2 P ∨
            Tens R₀.vals P := by
          obtain ⟨z,mz,a⟩ := tP
          rcases List.mem_cons.mp mz with rfl|mz
          · exact .inl a
          · exact .inr ⟨z,mz,a⟩
        have ue : u = (x,false) := by
          have le := (tens_bag (l:=(R₀.cons ⟨⟨C,contract c s₁ s₂⟩,t₀⟩).vals) tP).1
          have ub := Multiset.mem_of_le le mu
          have nm : ∀ v ∈ (R₀.cons ⟨⟨C,contract c s₁ s₂⟩,t₀⟩).vals, Named name v.1 v.2 := fun v m =>
            (labelled_iff v.1 v.2).mp (raw.labels v m)
          have nx : name x = none := crown_none (fun v m => nm v (List.mem_cons_of_mem _ m)) mx
          exact Prod.ext e (none_crown nm ub (by rw [e]; exact nx)).1
        subst ue
        rcases cases₁ with a|a
        · exfalso
          have := Multiset.mem_of_le (arms_low a) mu
          change _ ∈ (Cut.val ⟨⟨C,contract c s₁ s₂⟩,t₀⟩).toks at this
          rw [Cut.val,toks_and] at this
          exact Multiset.disjoint_left.mp n₃ this mb
        · exact ⟨P,a,wP,mu⟩
    have one (b : Bool) (x : ℕ) : ((copy b (x,false) : Expansion (ℕ × Bool)).terms).card ≤ 1 := le_rfl
    have d := thin_state_dup h₃ n₂ seat
    refine thin_state_sub (thin_cons.mpr ⟨⟨thin_subV a₁ fun x _ => one _ x,thin_subV h₂ fun x _ => one _ x⟩,
      thin_cons.mpr ⟨⟨thin_subV a₂ fun x _ => one _ x,thin_subV h₂ fun x _ => one _ x⟩,d⟩⟩) fun x _ => ?_
    exact le_of_eq rfl
  | @weak₁ a b c D S cs v r _ _ _ _ _ _ =>
    obtain ⟨⟨h₁,h₂⟩,h₃⟩ := thin_cons (N:=⟨cs,v,r⟩) |>.mp t
    exact thin_cons.mpr ⟨⟨(thin_and.mp h₁).1,h₂⟩,thin_state_prune h₃⟩
  | @weak₂ a b c D S cs v r _ _ _ _ _ _ =>
    obtain ⟨⟨h₁,h₂⟩,h₃⟩ := thin_cons (N:=⟨cs,v,r⟩) |>.mp t
    exact thin_cons.mpr ⟨⟨(thin_and.mp h₁).2,h₂⟩,thin_state_prune h₃⟩

theorem Act.thin (h : Act N M) (g : N.Good) (t : ThinNet N) : ThinNet M := by
  cases h with
  | void => exact thin_state_prune t
  | move _ h => exact h.thin g t

theorem Run.thin (h : Run N M) (g : N.Good) (t : ThinNet N) : ThinNet M := by
  induction h with
  | refl => exact t
  | tail r s ih => exact s.thin ((Run.steps r).good g) ih

/-! ## Proofs without twins -/

variable {Γ Δ Ω : ASeq} {i j : Addr} {X : Annals Γ} {Y : Annals Δ} {Z : Annals Ω} {zs ws : List Addr}
  {r : Rows}

lemma tops_le {t : Tree ι A} {name : ι → Option ℕ} (h : Named name A t) :
    (tops A t).map (·,false) ≤ supp A t := by
  rw [← filter_tops A t h]; exact Multiset.filter_le _ _

/-- A proof without twins has one wire over every ⊤-leaf in each of its presentations. -/
theorem thin_of_plain (v : View X zs r) (hi : Perm.Incomp Γ) (e : Enumerates Γ zs) (s : Sound r)
    (p : Plain X) : ∀ a ∈ live r, ThinV a := by
  obtain ⟨t,N,d,pic⟩ := v
  obtain ⟨x,dx⟩ := pic.drawn
  obtain ⟨name,raw⟩ := d.ready e.1 (d.incomp t hi) s
  have sub (z a) (h : N z = some a) := d.sub t h
  intro a ma q mq
  have ma' := ma
  rw [← d.active_live] at ma'
  obtain ⟨z,-,o⟩ := List.mem_filterMap.mp ma'
  -- every wire of the family is a vertex, and all of them are twins
  have used {i : ℕ} (m : i ∈ q) : ∃ u, x u = (i,false) := by
    refine (dx.used _).mp ⟨z,?_⟩
    rw [Perm.toksAt_of_some o]
    exact tops_mem (Multiset.mem_of_le (panel_tops mq) m)
  have same {i j : ℕ} (mi : i ∈ q) (mj : j ∈ q) : i = j := by
    obtain ⟨u,hu⟩ := used mi
    obtain ⟨w,hw⟩ := used mj
    have tw := (dx.twin raw.distinct sub o mq (x:=u) (by rw [hu]; exact mi) (by rw [hu]) w).mpr
      ⟨by rw [hw],by rw [hw]; exact mj⟩
    have := p u w tw
    subst this
    exact (Prod.mk.inj (hu.symm.trans hw)).1
  have nd : q.Nodup := by
    obtain ⟨n,rw₁⟩ := s.raw
    have nm : Named n a.1 a.2 := (labelled_iff a.1 a.2).mp (rw₁.labels a ma)
    have d₁ : (supp a.1 a.2).Nodup := by
      obtain ⟨b,c,e⟩ := List.append_of_mem ma
      have d := rw₁.distinct
      rw [e,bag_append,bag_cons] at d
      exact (Multiset.nodup_add.mp (Multiset.nodup_add.mp d).2.1).1
    have d₂ := Multiset.nodup_of_le (tops_le nm) d₁
    exact Multiset.nodup_of_le (panel_tops mq) (Multiset.Nodup.of_map _ d₂)
  by_contra big
  obtain ⟨i,mi⟩ := Compound.panel_nonempty mq
  obtain ⟨q',rfl⟩ := Multiset.exists_cons_of_mem mi
  rw [Multiset.card_cons] at big
  obtain ⟨j,mj⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < Multiset.card q' by omega)
  obtain rfl := same mi (Multiset.mem_cons_of_mem mj)
  exact (Multiset.nodup_cons.mp nd).1 mj

/-- The start net of two proofs without twins. -/
lemma Starts.thin (hΓ : Perm.Incomp Γ) (hΔ : Perm.Incomp Δ) (s : Starts i j X Y zs ws N) (p : Plain X)
    (q : Plain Y) : ThinNet N := by
  obtain ⟨x,y,l,m,e,d,u,v,h,k,o,rfl⟩ := s
  have a := thin_of_plain u hΓ e h p
  have b := thin_of_plain v hΔ d k q
  rcases start_vals x y l m with ⟨a',b',rfl,rfl,eq⟩|⟨-,-,eq⟩
  · intro w mw
    rw [eq] at mw
    rcases List.mem_cons.mp mw with rfl|mw
    · exact thin_and.mpr ⟨a _ List.mem_cons_self,b _ List.mem_cons_self⟩
    · exact (List.mem_append.mp mw).elim (fun n => a w (List.mem_cons_of_mem _ n))
        fun n => b w (List.mem_cons_of_mem _ n)
  · intro w mw
    have mw := eq.mem_iff.mp mw
    rw [Compound.live_app] at mw
    exact (List.mem_append.mp mw).elim (a w) (b w)

/-- **Without contraction of ⊤.** From two proofs without twins the strategy gives only proofs without
twins, so it stays inside the calculus that does not contract ⊤. -/
theorem i4_plain (f : Compound.Frame Γ Δ Ω i j A) (a : Compound.Target Γ) (b : Compound.Target Δ)
    (hi : Perm.Incomp Ω) (hX : JoinOK X ∧ UnitOK X) (hY : JoinOK Y ∧ UnitOK Y)
    (s : Starts i j X Y zs ws N) (h : Run N M) (e : M.cuts = []) (v : live M.voids = [])
    (w : View Z (zs ++ ws) M.roots) : JoinOK Z ∧ UnitOK Z := by
  obtain ⟨g,-,en,t⟩ := s.facts f
  have p : M.vals = live M.roots := by
    rw [State.vals,e,Compound.live_app,v]; rfl
  have g' := (Run.steps h).good g
  have snd : Sound M.roots := ⟨p ▸ g'.raw,p ▸ g'.ne⟩
  have jz := w.join hi en snd
  have th := Run.thin h g (s.thin a.inc b.inc ((Image.unitOK_plain hX.1).mp hX.2)
    ((Image.unitOK_plain hY.1).mp hY.2))
  refine ⟨jz,(Image.unitOK_plain jz).mpr (Compound.plain_rows hi en w snd fun c mc q mq => ?_)⟩
  exact th c (p ▸ mc) q mq

end PWS.LKStar.Units.Structural.G13.Net
