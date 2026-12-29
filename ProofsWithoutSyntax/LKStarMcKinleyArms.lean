import ProofsWithoutSyntax.LKStarMcKinleyAlternate
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Tensors as pairs of supports

A witness of a conjunction is given by the signed wires of its two arms. A forest
with distinct wires has an induced matching iff it has an alternating cycle through
distinct tensors. The reductions of McKinley's section 7 are checked on such cycles.
-/

namespace PWS.LKStar.McKinley

open PWS.LKStar.Formula PWS.LKStar.Image
open Perm (Val)
open Ports (flip)

variable {ι κ : Type} {A B : Formula} {l m : List (Val ι)} {u v : Token ι}

/-- The signed wires of the two arms of a witness. -/
abbrev Arm (ι : Type) := Multiset (Token ι) × Multiset (Token ι)

def supp (A : Formula) (t : Tree ι A) : Multiset (Token ι) := (extract A t).support

@[simp] lemma supp_lit {a : ℕ} {s : Bool} (t : Tree ι (lit a s)) :
    supp (lit a s) t = (Expansion.terms t).map (fun x => (x,s)) := by
  simp [supp,extract,Graph.collect,Graph.support,Graph.point]

@[simp] lemma supp_conj (t : Tree ι (conj A B)) :
    supp (conj A B) t = (Expansion.terms t).bind (fun w => supp A w.1 + supp B w.2) := by
  simp only [supp,extract,Graph.collect,Graph.support,Multiset.map_bind]
  refine Multiset.bind_congr fun w _ => ?_
  exact Graph.support_fork true _ _

@[simp] lemma supp_left (t : Tree ι A) : supp (disj A B) (OrTree.left t) = supp A t := by
  change (Graph.fork false _ _).support = _
  rw [Graph.support_fork,Graph.support_empty,add_zero]; rfl

@[simp] lemma supp_right (t : Tree ι B) : supp (disj A B) (OrTree.right t) = supp B t := by
  change (Graph.fork false _ _).support = _
  rw [Graph.support_fork,Graph.support_empty,zero_add]; rfl

@[simp] lemma supp_both (s : Tree ι A) (t : Tree ι B) :
    supp (disj A B) (OrTree.both s t) = supp A s + supp B t := by
  change (Graph.fork false _ _).support = _
  rw [Graph.support_fork]; rfl

lemma supp_nonempty (t : Tree ι A) : ∃ u, u ∈ supp A t := extract_nonempty _ _

lemma supp_ne (t : Tree ι A) : supp A t ≠ 0 := by
  obtain ⟨u,h⟩ := supp_nonempty t
  rintro e
  simp [e] at h

lemma toks_supp (v : Val ι) : v.toks = supp v.1 v.2 := rfl

/-- The tensors of a tree. -/
def Arms : (A : Formula) → Tree ι A → Arm ι → Prop
  | .lit _ _, _, _ => False
  | .conj A B, t, P => ∃ w ∈ Expansion.terms t,
      P = (supp A w.1,supp B w.2) ∨ Arms A w.1 P ∨ Arms B w.2 P
  | .disj A _, .left t, P => Arms A t P
  | .disj _ B, .right t, P => Arms B t P
  | .disj A B, .both s t, P => Arms A s P ∨ Arms B t P

variable {P Q : Arm ι}

lemma Arms.le {t : Tree ι A} (h : Arms A t P) : P.1 + P.2 ≤ supp A t := by
  induction A with
  | lit => exact h.elim
  | conj A B ih ik =>
    obtain ⟨w,m,h⟩ := h
    rw [supp_conj]
    refine le_trans ?_ (Multiset.le_bind _ m)
    rcases h with rfl|h|h
    · exact le_rfl
    · exact (ih h).trans (Multiset.le_add_right _ _)
    · exact (ik h).trans (Multiset.le_add_left _ _)
  | disj A B ih ik =>
    rcases t with t|t|⟨s,t⟩
    · rw [supp_left]; exact ih h
    · rw [supp_right]; exact ik h
    · rw [supp_both]
      rcases h with h|h
      · exact (ih h).trans (Multiset.le_add_right _ _)
      · exact (ik h).trans (Multiset.le_add_left _ _)

lemma Arms.ne {t : Tree ι A} (h : Arms A t P) : (∃ u, u ∈ P.1) ∧ ∃ u, u ∈ P.2 := by
  induction A with
  | lit => exact h.elim
  | conj A B ih ik =>
    obtain ⟨w,m,rfl|h|h⟩ := h
    · exact ⟨supp_nonempty _,supp_nonempty _⟩
    · exact ih h
    · exact ik h
  | disj A B ih ik =>
    rcases t with t|t|⟨s,t⟩
    · exact ih h
    · exact ik h
    · exact h.elim (ih ·) (ik ·)

/-- One tensor lies inside one arm of the other. -/
def Inner (P Q : Arm ι) : Prop :=
  (∀ u ∈ P.1 + P.2, u ∈ Q.1) ∨ ∀ u ∈ P.1 + P.2, u ∈ Q.2

lemma add_apart {M N : Multiset (Token ι)} (d : (M + N).Nodup) (h : u ∈ M) (k : u ∈ N) : False :=
  Multiset.disjoint_left.mp (Multiset.nodup_add.mp d).2.2 h k

lemma bind_same {α : Type} {s : Multiset α} {f : α → Multiset (Token ι)} (d : (s.bind f).Nodup)
    {a b : α} (ha : a ∈ s) (hb : b ∈ s) (h : u ∈ f a) (k : u ∈ f b) : a = b := by
  by_contra ne
  obtain ⟨t,rfl⟩ := Multiset.exists_cons_of_mem ha
  rw [Multiset.cons_bind] at d
  exact add_apart d h (Multiset.mem_bind.mpr ⟨b,(Multiset.mem_cons.mp hb).resolve_left (Ne.symm ne),k⟩)

/-- Tensors with a common wire are nested. -/
lemma Arms.nested {t : Tree ι A} (d : (supp A t).Nodup) (h : Arms A t P) (k : Arms A t Q)
    (hu : u ∈ P.1 + P.2) (ku : u ∈ Q.1 + Q.2) : P = Q ∨ Inner P Q ∨ Inner Q P := by
  induction A with
  | lit => exact h.elim
  | conj A B ih ik =>
    obtain ⟨w,m,h⟩ := h
    obtain ⟨x,n,k⟩ := k
    rw [supp_conj] at d
    have le {R : Arm ι} {y : Tree ι A × Tree ι B}
        (h : R = (supp A y.1,supp B y.2) ∨ Arms A y.1 R ∨ Arms B y.2 R) :
        R.1 + R.2 ≤ supp A y.1 + supp B y.2 := by
      rcases h with rfl|h|h
      · exact le_rfl
      · exact h.le.trans (Multiset.le_add_right _ _)
      · exact h.le.trans (Multiset.le_add_left _ _)
    obtain rfl := bind_same d m n (Multiset.mem_of_le (le h) hu) (Multiset.mem_of_le (le k) ku)
    have d := Multiset.nodup_of_le (Multiset.le_bind _ m) d
    have dA := Multiset.nodup_of_le (Multiset.le_add_right _ _) d
    have dB := Multiset.nodup_of_le (Multiset.le_add_left _ _) d
    rcases h with rfl|h|h <;> rcases k with rfl|k|k
    · exact .inl rfl
    · exact .inr (.inr (.inl fun u h => Multiset.mem_of_le k.le h))
    · exact .inr (.inr (.inr fun u h => Multiset.mem_of_le k.le h))
    · exact .inr (.inl (.inl fun u k => Multiset.mem_of_le h.le k))
    · exact ih dA h k
    · exact (add_apart d (Multiset.mem_of_le h.le hu) (Multiset.mem_of_le k.le ku)).elim
    · exact .inr (.inl (.inr fun u k => Multiset.mem_of_le h.le k))
    · exact (add_apart d (Multiset.mem_of_le k.le ku) (Multiset.mem_of_le h.le hu)).elim
    · exact ik dB h k
  | disj A B ih ik =>
    rcases t with t|t|⟨s,t⟩
    · rw [supp_left] at d; exact ih d h k
    · rw [supp_right] at d; exact ik d h k
    · rw [supp_both] at d
      have dA := Multiset.nodup_of_le (Multiset.le_add_right _ _) d
      have dB := Multiset.nodup_of_le (Multiset.le_add_left _ _) d
      rcases h with h|h <;> rcases k with k|k
      · exact ih dA h k
      · exact (add_apart d (Multiset.mem_of_le h.le hu) (Multiset.mem_of_le k.le ku)).elim
      · exact (add_apart d (Multiset.mem_of_le k.le ku) (Multiset.mem_of_le h.le hu)).elim
      · exact ik dB h k

lemma edges_iff {t : Tree ι A} : (u,v) ∈ (extract A t).edges ↔
    ∃ P, Arms A t P ∧ u ∈ P.1 ∧ v ∈ P.2 := by
  induction A with
  | lit => simp [extract,Graph.collect,Graph.point,Arms]
  | conj A B ih ik =>
    have e (w : Tree ι A × Tree ι B) :
        (u,v) ∈ (Graph.fork true (extract A w.1) (extract B w.2)).edges ↔
        (∃ P, Arms A w.1 P ∧ u ∈ P.1 ∧ v ∈ P.2) ∨ (∃ P, Arms B w.2 P ∧ u ∈ P.1 ∧ v ∈ P.2) ∨
          u ∈ supp A w.1 ∧ v ∈ supp B w.2 := by
      rw [← ih,← ik]
      simp only [Graph.fork,ite_true,Multiset.mem_add,or_assoc]
      exact or_congr_right (or_congr_right Multiset.mem_product)
    change _ ∈ (Graph.collect _ _).edges ↔ _
    simp only [Graph.collect,Multiset.mem_bind,e,Arms]
    constructor
    · rintro ⟨w,m,⟨P,h,k⟩|⟨P,h,k⟩|h⟩
      · exact ⟨P,⟨w,m,.inr (.inl h)⟩,k⟩
      · exact ⟨P,⟨w,m,.inr (.inr h)⟩,k⟩
      · exact ⟨_,⟨w,m,.inl rfl⟩,h⟩
    · rintro ⟨P,⟨w,m,rfl|h|h⟩,k⟩
      · exact ⟨w,m,.inr (.inr k)⟩
      · exact ⟨w,m,.inl ⟨P,h,k⟩⟩
      · exact ⟨w,m,.inr (.inl ⟨P,h,k⟩)⟩
  | disj A B ih ik =>
    rcases t with t|t|⟨s,t⟩
    · simpa [extract,Graph.fork,Graph.empty,Arms] using ih (t:=t)
    · simpa [extract,Graph.fork,Graph.empty,Arms] using ik (t:=t)
    · simp only [extract,Graph.fork,Arms,Multiset.mem_add,ih,ik]
      simp only [Bool.false_eq_true,ite_false,Multiset.notMem_zero,or_false,or_and_right,exists_or]

/-- The tensors of a forest. -/
def Tens (l : List (Val ι)) (P : Arm ι) : Prop := ∃ v ∈ l, Arms v.1 v.2 P

/-- Two wires in different arms of a tensor. -/
def Side (l : List (Val ι)) (P : Arm ι) (u v : Token ι) : Prop :=
  Tens l P ∧ (u ∈ P.1 ∧ v ∈ P.2 ∨ u ∈ P.2 ∧ v ∈ P.1)

theorem link_iff_side : Link l u v ↔ ∃ P, Side l P u v := by
  constructor
  · rintro ⟨a,m,h|h⟩
    · obtain ⟨P,h,k⟩ := edges_iff.mp h
      exact ⟨P,⟨a,m,h⟩,.inl k⟩
    · obtain ⟨P,h,k⟩ := edges_iff.mp h
      exact ⟨P,⟨a,m,h⟩,.inr k.symm⟩
  · rintro ⟨P,⟨a,m,h⟩,k|k⟩
    · exact ⟨a,m,.inl (edges_iff.mpr ⟨P,h,k⟩)⟩
    · exact ⟨a,m,.inr (edges_iff.mpr ⟨P,h,k.symm⟩)⟩

lemma bag_bind (l : List (Val ι)) : bag l = (l : Multiset (Val ι)).bind Val.toks := by
  simp [bag,Multiset.bind,Multiset.join]

lemma Tens.le (h : Tens l P) : P.1 + P.2 ≤ bag l := by
  obtain ⟨v,m,h⟩ := h
  exact h.le.trans (by rw [bag_bind]; exact Multiset.le_bind _ m)

lemma Tens.apart (d : (bag l).Nodup) (h : Tens l P) (a : u ∈ P.1) (b : u ∈ P.2) : False :=
  add_apart (Multiset.nodup_of_le h.le d) a b

lemma Tens.nested (d : (bag l).Nodup) (h : Tens l P) (k : Tens l Q)
    (hu : u ∈ P.1 + P.2) (ku : u ∈ Q.1 + Q.2) : P = Q ∨ Inner P Q ∨ Inner Q P := by
  obtain ⟨v,m,h⟩ := h
  obtain ⟨w,n,k⟩ := k
  rw [bag_bind] at d
  obtain rfl := bind_same d m n (Multiset.mem_of_le h.le hu) (Multiset.mem_of_le k.le ku)
  exact h.nested (Multiset.nodup_of_le (Multiset.le_bind (f:=Val.toks) _ m) d) k hu ku

theorem sides (d : (bag l).Nodup) : Sides (Side l) (flip (α:=ι)) where
  symm := fun ⟨h,k⟩ => ⟨h,k.elim (fun k => .inr k.symm) fun k => .inl k.symm⟩
  two := by
    rintro P u v x ⟨h,a⟩ ⟨_,b⟩ ⟨_,c⟩
    have := fun x => h.apart d (u:=x)
    grind
  or := by
    rintro P u v x y ⟨h,a⟩ ⟨_,b⟩
    rcases a with a|a <;> rcases b with b|b
    · exact .inr ⟨⟨h,.inl ⟨a.1,b.2⟩⟩,h,.inr ⟨a.2,b.1⟩⟩
    · exact .inl ⟨⟨h,.inl ⟨a.1,b.1⟩⟩,h,.inr ⟨a.2,b.2⟩⟩
    · exact .inl ⟨⟨h,.inr ⟨a.1,b.1⟩⟩,h,.inl ⟨a.2,b.2⟩⟩
    · exact .inr ⟨⟨h,.inr ⟨a.1,b.2⟩⟩,h,.inl ⟨a.2,b.1⟩⟩
  nest := by
    have go {P Q u v x} (h : Tens l P) (a : u ∈ P.1 ∧ v ∈ P.2 ∨ u ∈ P.2 ∧ v ∈ P.1)
        (b : u ∈ Q.1 ∧ x ∈ Q.2 ∨ u ∈ Q.2 ∧ x ∈ Q.1) (i : Inner Q P) : Side l P x v := by
      have ap := fun x => h.apart d (u:=x)
      refine ⟨h,?_⟩
      simp only [Inner,Multiset.mem_add] at i
      rcases i with i|i <;> grind
    rintro P Q u v x ne ⟨h,a⟩ ⟨k,b⟩
    rcases h.nested d k (u:=u) (by simp; grind) (by simp; grind) with e|i|i
    · exact (ne e).elim
    · exact .inr (go k b a i)
    · exact .inl (go h a b i)
  invol := by simp
  free := by simp

section Orbit

variable {N T : Type} {S : N → T → T → Prop} {w : T → T}

/-- An induced matching gives an alternating cycle with distinct tensors. -/
theorem alternating_of_matching (o : Sides S w) {U : Set T} (fin : U.Finite) (ne : U.Nonempty)
    (cl : ∀ u ∈ U, w u ∈ U) (h : ∀ u ∈ U, ∃! v, v ∈ U ∧ ∃ n, S n u v) :
    ∃ l, Alternating S w l := by
  classical
  choose p q r using h
  let mate : U → U := fun u => ⟨p u u.2,(q u u.2).1⟩
  have hm (u : U) : ∃ n, S n u (mate u) := (q u u.2).2
  have um {u v : U} {n} (s : S n u v) : v = mate u := Subtype.ext (r u u.2 v ⟨v.2,n,s⟩)
  have mm (u : U) : mate (mate u) = u := by
    obtain ⟨n,s⟩ := hm u
    exact (um (o.symm s)).symm
  have irr {n x} (k : S n x x) : False := o.two k k k
  have mne (u : U) : mate u ≠ u := by
    intro e
    obtain ⟨n,s⟩ := hm u
    rw [e] at s
    exact irr s
  let W : U → U := fun u => ⟨w u,cl u u.2⟩
  have WW (u : U) : W (W u) = u := Subtype.ext (o.invol u)
  let g : U → U := fun u => W (mate u)
  have gi : Function.Injective g := by
    intro a b e
    have := congrArg W e
    simp only [g,WW] at this
    rw [← mm a,this,mm]
  have refl (k : ℕ) (u : U) : g^[k] u ≠ mate u := by
    induction k using Nat.twoStepInduction generalizing u with
    | zero => exact fun e => mne u e.symm
    | one => exact fun e => o.free (mate u) (congrArg Subtype.val e)
    | more k ih _ =>
      intro e
      rw [Function.iterate_succ_apply'] at e
      have a := congrArg W e
      simp only [g,WW] at a
      have b := congrArg mate a
      rw [mm] at b
      apply ih (g u)
      rw [← Function.iterate_succ_apply]
      exact b
  obtain ⟨x,hx⟩ := ne
  have : Finite U := fin
  let x : U := ⟨x,hx⟩
  have per : x ∈ Function.periodicPts g := gi.mem_periodicPts x
  choose n hn using hm
  let item : U → Item N T := fun u => ⟨n u,u,mate u⟩
  let k := Function.minimalPeriod g x
  have pos : 0 < k := Function.minimalPeriod_pos_of_mem_periodicPts per
  refine ⟨(List.range k).map fun i => item (g^[i] x),?_,⟨?_,?_⟩,?_⟩
  · simp; omega
  · intro e m
    obtain ⟨i,-,rfl⟩ := List.mem_map.mp m
    exact hn _
  · rw [List.map_map]
    refine List.Nodup.map_on ?_ List.nodup_range
    intro i hi j hj e
    simp only [List.mem_range] at hi hj
    have key : g^[i] x = g^[j] x ∨ g^[j] x = mate (g^[i] x) := by
      have a := hn (g^[i] x)
      have b := hn (g^[j] x)
      have e : n (g^[i] x) = n (g^[j] x) := e
      rw [← e] at b
      rcases o.or a b with ⟨c,-⟩|⟨c,-⟩
      · exact .inr (um c)
      · left
        have := um c
        rw [← mm (g^[i] x),← this,mm]
    have go {i j} (le : i ≤ j) (e : g^[j] x = mate (g^[i] x)) : False := by
      obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
      rw [add_comm,Function.iterate_add_apply] at e
      exact refl _ _ e
    rcases key with e|e
    · exact Function.iterate_injOn_Iio_minimalPeriod hi hj e
    · rcases le_total i j with le|le
      · exact (go le e).elim
      · exact (go le (by rw [e,mm])).elim
  · have c := (Function.periodicOrbit_chain' (r:=fun a b => Next w (item a) (item b)) per).mpr
      (fun i => by
        rw [Function.iterate_succ_apply']
        rfl)
    have eq : ((List.range k).map (fun i => item (g^[i] x)) : Cycle (Item N T)) =
        (Function.periodicOrbit g x).map item := by
      rw [Function.periodicOrbit_def,Cycle.map_coe,List.map_map]
      rfl
    rw [eq,Cycle.chain_map]
    exact c

end Orbit

/-- AC-correctness on alternating cycles. -/
theorem nice_iff_cycle (d : (bag l).Nodup) :
    NoMatching l ↔ ∀ c, ¬ Alternating (Side l) (flip (α:=ι)) c := by
  constructor
  · intro h c a
    obtain ⟨U,ne,cl,k⟩ := a.induced (sides d)
    exact h U ne cl (by simpa only [link_iff_side] using k)
  · intro h U ne cl k
    simp only [link_iff_side] at k
    have fin : U.Finite := by
      refine (Multiset.finite_toSet (bag l)).subset fun u m => ?_
      obtain ⟨v,⟨-,P,s⟩,-⟩ := k u m
      exact (link_iff_side.mpr ⟨P,s⟩ : Link l u v).mem.1
    obtain ⟨c,a⟩ := alternating_of_matching (sides d) fin ne cl k
    exact h c a

end PWS.LKStar.McKinley
