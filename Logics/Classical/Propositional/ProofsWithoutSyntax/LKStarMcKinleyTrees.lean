import ProofsWithoutSyntax.LKStarMcKinleyArms
import ProofsWithoutSyntax.LKStarG6MFMass

/-!
# Substitution, duplication and deletion on expansion trees

The three tree operations behind McKinley's reductions, with their supports, their
tensors and their labels.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.McKinley

open PWS.LKStar.Formula PWS.LKStar.Image PWS.LKStar.Graph
open Perm (Val)

variable {ι κ : Type} {A B : Formula} {u v : Token ι} {P : Arm ι} {Q : Arm κ}

/-! ## Labels -/

/-- Every wire of a leaf carries the atom of the leaf. -/
def Named (name : ι → ℕ) : (A : Formula) → Tree ι A → Prop
  | .lit a _, t => ∀ x ∈ Expansion.terms t, name x = a
  | .conj A B, t => ∀ w ∈ Expansion.terms t, Named name A w.1 ∧ Named name B w.2
  | .disj A _, .left t => Named name A t
  | .disj _ B, .right t => Named name B t
  | .disj A B, .both s t => Named name A s ∧ Named name B t

theorem labelled_iff {name : ι → ℕ} (t : Tree ι A) :
    Labelled name ⟨A,t⟩ ↔ Named name A t := by
  induction A with
  | lit a s =>
    constructor
    · intro h x m
      have r : ((x,s),[]) ∈ (graph ⟨lit a s,t⟩).vertices :=
        Multiset.mem_bind.mpr ⟨x,m,by simp [Graph.point]⟩
      cases s
      · exact (Atom.pos.inj (h (x,false) () r)).symm
      · exact (Atom.neg.inj (h (x,true) () r)).symm
    · intro h u w m
      obtain ⟨x,k,n⟩ := Multiset.mem_bind.mp m
      obtain rfl : u = (x,s) := congrArg Prod.fst (Multiset.mem_singleton.mp n)
      have e := h x k
      cases s
      · exact congrArg Atom.pos e.symm
      · exact congrArg Atom.neg e.symm
  | conj A B ih ik =>
    constructor
    · intro h w m
      refine ⟨(ih w.1).mp fun u x r => ?_,(ik w.2).mp fun u x r => ?_⟩
      · exact h u (.inl x) (Multiset.mem_bind.mpr ⟨w,m,left_record.mpr r⟩)
      · exact h u (.inr x) (Multiset.mem_bind.mpr ⟨w,m,right_record.mpr r⟩)
    · intro h u x r
      obtain ⟨w,m,r⟩ := Multiset.mem_bind.mp r
      rcases x with x|x
      · exact (ih w.1).mpr (h w m).1 u x (left_record.mp r)
      · exact (ik w.2).mpr (h w m).2 u x (right_record.mp r)
  | disj A B ih ik =>
    rcases t with t|t|⟨s,t⟩
    · refine Iff.trans ⟨fun h u x r => h u (.inl x) (left_record.mpr r),fun h u x r => ?_⟩ (ih t)
      rcases x with x|x
      · exact h u x (left_record.mp r)
      · exact absurd (right_record.mp r) (by simp [Graph.empty])
    · refine Iff.trans ⟨fun h u x r => h u (.inr x) (right_record.mpr r),fun h u x r => ?_⟩ (ik t)
      rcases x with x|x
      · exact absurd (left_record.mp r) (by simp [Graph.empty])
      · exact h u x (right_record.mp r)
    · refine Iff.trans ⟨fun h => ⟨fun u x r => h u (.inl x) (left_record.mpr r),
        fun u x r => h u (.inr x) (right_record.mpr r)⟩,fun h u x r => ?_⟩ (and_congr (ih s) (ik t))
      rcases x with x|x
      · exact h.1 u x (left_record.mp r)
      · exact h.2 u x (right_record.mp r)

/-! ## Expansions -/

/-- Replace every term by an expansion. -/
def join {α β : Type} (s : Expansion α) (f : α → Expansion β) : Expansion β :=
  ⟨s.terms.bind fun a => (f a).terms,by
    obtain ⟨a,h⟩ := Multiset.exists_mem_of_ne_zero s.nonempty
    obtain ⟨b,k⟩ := Multiset.exists_mem_of_ne_zero (f a).nonempty
    intro e
    exact Multiset.notMem_zero b (e ▸ Multiset.mem_bind.mpr ⟨a,h,k⟩)⟩

/-! ## Substitution of expansions for wires -/

/-- Every signed wire is replaced by the wires of f. -/
def sub (f : Token ι → Expansion κ) : (A : Formula) → Tree ι A → Tree κ A
  | .lit _ s, t => join (t : Expansion ι) fun x => f (x,s)
  | .conj A B, t => Expansion.map (fun w => (sub f A w.1,sub f B w.2)) t
  | .disj A _, .left t => OrTree.left (sub f A t)
  | .disj _ B, .right t => OrTree.right (sub f B t)
  | .disj A B, .both s t => OrTree.both (sub f A s) (sub f B t)

/-- The effect on a set of signed wires. -/
def spread (f : Token ι → Expansion κ) (M : Multiset (Token ι)) : Multiset (Token κ) :=
  M.bind fun u => (f u).terms.map (·,u.2)

variable {f : Token ι → Expansion κ}

@[simp] lemma spread_add (M N : Multiset (Token ι)) :
    spread f (M + N) = spread f M + spread f N := Multiset.add_bind _ _ _

lemma spread_bind {α : Type} (s : Multiset α) (g : α → Multiset (Token ι)) :
    spread f (s.bind g) = s.bind fun a => spread f (g a) := Multiset.bind_assoc

lemma mem_spread {M : Multiset (Token ι)} {y : κ} {s : Bool} :
    (y,s) ∈ spread f M ↔ ∃ x, (x,s) ∈ M ∧ y ∈ (f (x,s)).terms := by
  simp [spread]

lemma supp_sub (t : Tree ι A) : supp A (sub f A t) = spread f (supp A t) := by
  induction A with
  | lit a s =>
    rw [supp_lit,supp_lit]
    simp [sub,join,spread,Multiset.map_bind,Multiset.bind_map]
  | conj A B ih ik =>
    rw [supp_conj,supp_conj,spread_bind]
    change ((Expansion.terms t).map _).bind _ = _
    rw [Multiset.bind_map]
    exact Multiset.bind_congr fun w _ => by rw [ih,ik,spread_add]
  | disj A B ih ik =>
    rcases t with t|t|⟨s,t⟩
    · exact (supp_left _).trans ((ih t).trans (congrArg _ (supp_left t).symm))
    · exact (supp_right _).trans ((ik t).trans (congrArg _ (supp_right t).symm))
    · refine (supp_both _ _).trans ?_
      rw [ih,ik,← spread_add]
      exact congrArg _ (supp_both s t).symm

lemma arms_sub {t : Tree ι A} : Arms A (sub f A t) Q ↔
    ∃ P, Arms A t P ∧ Q = (spread f P.1,spread f P.2) := by
  induction A with
  | lit => simp [Arms]
  | conj A B ih ik =>
    simp only [sub,Arms]
    constructor
    · rintro ⟨w',n,h⟩
      obtain ⟨w,m,rfl⟩ := Multiset.mem_map.mp n
      rcases h with rfl|h|h
      · exact ⟨_,⟨w,m,.inl rfl⟩,by simp only [supp_sub]⟩
      · obtain ⟨P,h,e⟩ := ih.mp h
        exact ⟨P,⟨w,m,.inr (.inl h)⟩,e⟩
      · obtain ⟨P,h,e⟩ := ik.mp h
        exact ⟨P,⟨w,m,.inr (.inr h)⟩,e⟩
    · rintro ⟨P,⟨w,m,h⟩,e⟩
      refine ⟨_,Multiset.mem_map_of_mem _ m,?_⟩
      rcases h with rfl|h|h
      · exact .inl (by simp only [supp_sub,e])
      · exact .inr (.inl (ih.mpr ⟨P,h,e⟩))
      · exact .inr (.inr (ik.mpr ⟨P,h,e⟩))
  | disj A B ih ik =>
    rcases t with t|t|⟨s,t⟩
    · exact ih
    · exact ik
    · exact (or_congr ih ik).trans (by simp only [Arms,or_and_right,exists_or])

lemma named_sub {name : ι → ℕ} {new : κ → ℕ} {t : Tree ι A} (h : Named name A t)
    (k : ∀ u ∈ supp A t, ∀ y ∈ (f u).terms, new y = name u.1) : Named new A (sub f A t) := by
  induction A with
  | lit a s =>
    intro y m
    obtain ⟨x,m,n⟩ := Multiset.mem_bind.mp m
    exact (k (x,s) (by rw [supp_lit]; exact Multiset.mem_map_of_mem _ m) y n).trans (h x m)
  | conj A B ih ik =>
    intro w' n
    obtain ⟨w,m,rfl⟩ := Multiset.mem_map.mp n
    have le : supp A w.1 + supp B w.2 ≤ supp (conj A B) t := by
      rw [supp_conj]; exact Multiset.le_bind _ m
    exact ⟨ih (h w m).1 fun u r => k u (Multiset.mem_of_le le (Multiset.mem_add.mpr (.inl r))),
      ik (h w m).2 fun u r => k u (Multiset.mem_of_le le (Multiset.mem_add.mpr (.inr r)))⟩
  | disj A B ih ik =>
    rcases t with t|t|⟨s,t⟩
    · exact ih h fun u r => k u (by rw [supp_left]; exact r)
    · exact ik h fun u r => k u (by rw [supp_right]; exact r)
    · exact ⟨ih h.1 fun u r => k u (by rw [supp_both]; exact Multiset.mem_add.mpr (.inl r)),
        ik h.2 fun u r => k u (by rw [supp_both]; exact Multiset.mem_add.mpr (.inr r))⟩

/-! ## Duplication of the maximal witnesses inside a set of wires -/

/-- All wires below belong to S. -/
def Within (S : Set ι) (M : Multiset (Token ι)) : Prop := ∀ u ∈ M, u.1 ∈ S

/-- One of the two copies. -/
def copy (b : Bool) (u : Token ι) : Expansion (ι × Bool) := .one (u.1,b)

/-- Two copies of the wires of S, one of the others. -/
def twice (S : Set ι) (u : Token ι) : Expansion (ι × Bool) :=
  if u.1 ∈ S then .plus (copy false u) (copy true u) else copy false u

/-- One witness, or its two copies when all its wires are in S. -/
def pair (S : Set ι) (f : Tree ι A → Tree (ι × Bool) A) (g : Tree ι B → Tree (ι × Bool) B)
    (w : Tree ι A × Tree ι B) : Expansion (Tree (ι × Bool) A × Tree (ι × Bool) B) :=
  if Within S (supp A w.1 + supp B w.2) then
    .plus (.one (sub (copy false) A w.1,sub (copy false) B w.2))
      (.one (sub (copy true) A w.1,sub (copy true) B w.2))
  else .one (f w.1,g w.2)

def dup (S : Set ι) : (A : Formula) → Tree ι A → Tree (ι × Bool) A
  | .lit a s, t => sub (twice S) (.lit a s) t
  | .conj A B, t => join (t : Expansion (Tree ι A × Tree ι B)) (pair S (dup S A) (dup S B))
  | .disj A _, .left t => OrTree.left (dup S A t)
  | .disj _ B, .right t => OrTree.right (dup S B t)
  | .disj A B, .both s t => OrTree.both (dup S A s) (dup S B t)

variable {S : Set ι} {M N : Multiset (Token ι)}

lemma Within.add (h : Within S (M + N)) : Within S M ∧ Within S N :=
  ⟨fun u m => h u (Multiset.mem_add.mpr (.inl m)),fun u m => h u (Multiset.mem_add.mpr (.inr m))⟩

lemma spread_congr {f g : Token ι → Expansion κ} (h : ∀ u ∈ M, f u = g u) :
    spread f M = spread g M := Multiset.bind_congr fun u m => by rw [h u m]

lemma spread_copy (b : Bool) : spread (copy b) M = M.map fun u => ((u.1,b),u.2) := by
  simp [spread,copy,Expansion.one,Multiset.bind_singleton]

lemma spread_twice (h : Within S M) :
    spread (twice S) M = spread (copy false) M + spread (copy true) M := by
  rw [spread_congr (g:=fun u => .plus (copy false u) (copy true u))
    fun u m => by rw [twice,ite_eq_left (h u m)]]
  simp [spread,Expansion.plus]

lemma supp_dup (t : Tree ι A) : supp A (dup S A t) = spread (twice S) (supp A t) := by
  induction A with
  | lit a s => exact supp_sub _
  | conj A B ih ik =>
    rw [supp_conj,supp_conj,spread_bind]
    change ((Expansion.terms t).bind _).bind _ = _
    rw [Multiset.bind_assoc]
    refine Multiset.bind_congr fun w _ => ?_
    by_cases h : Within S (supp A w.1 + supp B w.2)
    · rw [pair,ite_eq_left h,spread_twice h]
      simp only [Expansion.plus,Expansion.one,supp_sub,Multiset.add_bind,Multiset.singleton_bind,
        spread_add]
    · rw [pair,ite_eq_right h]
      simp [Expansion.one,ih,ik]
  | disj A B ih ik =>
    rcases t with t|t|⟨s,t⟩
    · exact (supp_left _).trans ((ih t).trans (congrArg _ (supp_left t).symm))
    · exact (supp_right _).trans ((ik t).trans (congrArg _ (supp_right t).symm))
    · refine (supp_both _ _).trans ?_
      rw [ih,ik,← spread_add]
      exact congrArg _ (supp_both s t).symm

/-- A tensor of the doubled tree is a copy of a tensor inside S, or comes from a tensor
that is not inside S. -/
def Lifted (S : Set ι) (P : Arm ι) (Q : Arm (ι × Bool)) : Prop :=
  (∃ b, Within S (P.1 + P.2) ∧ Q = (spread (copy b) P.1,spread (copy b) P.2)) ∨
    ¬ Within S (P.1 + P.2) ∧ Q = (spread (twice S) P.1,spread (twice S) P.2)

lemma Within.mono (h : Within S M) (le : N ≤ M) : Within S N :=
  fun u m => h u (Multiset.mem_of_le le m)

lemma arms_dup {t : Tree ι A} {Q : Arm (ι × Bool)} (h : Arms A (dup S A t) Q) :
    ∃ P, Arms A t P ∧ Lifted S P Q := by
  induction A with
  | lit => exact h.elim
  | conj A B ih ik =>
    obtain ⟨w',n,h⟩ := h
    obtain ⟨w,m,n⟩ := Multiset.mem_bind.mp n
    by_cases k : Within S (supp A w.1 + supp B w.2)
    · obtain ⟨b,rfl⟩ : ∃ b, w' = (sub (copy b) A w.1,sub (copy b) B w.2) := by
        rw [pair,ite_eq_left k] at n
        rcases Multiset.mem_add.mp n with n|n
        · exact ⟨false,Multiset.mem_singleton.mp n⟩
        · exact ⟨true,Multiset.mem_singleton.mp n⟩
      rcases h with rfl|h|h
      · exact ⟨_,⟨w,m,.inl rfl⟩,.inl ⟨b,k,by simp only [supp_sub]⟩⟩
      · obtain ⟨P,h,e⟩ := arms_sub.mp h
        exact ⟨P,⟨w,m,.inr (.inl h)⟩,.inl ⟨b,k.add.1.mono h.le,e⟩⟩
      · obtain ⟨P,h,e⟩ := arms_sub.mp h
        exact ⟨P,⟨w,m,.inr (.inr h)⟩,.inl ⟨b,k.add.2.mono h.le,e⟩⟩
    · rw [pair,ite_eq_right k] at n
      obtain rfl := Multiset.mem_singleton.mp n
      rcases h with rfl|h|h
      · exact ⟨_,⟨w,m,.inl rfl⟩,.inr ⟨k,by simp only [supp_dup]⟩⟩
      · obtain ⟨P,h,e⟩ := ih h
        exact ⟨P,⟨w,m,.inr (.inl h)⟩,e⟩
      · obtain ⟨P,h,e⟩ := ik h
        exact ⟨P,⟨w,m,.inr (.inr h)⟩,e⟩
  | disj A B ih ik =>
    rcases t with t|t|⟨s,t⟩
    · exact ih h
    · exact ik h
    · rcases h with h|h
      · obtain ⟨P,h,e⟩ := ih h
        exact ⟨P,.inl h,e⟩
      · obtain ⟨P,h,e⟩ := ik h
        exact ⟨P,.inr h,e⟩

lemma named_copy {name : ι → ℕ} {t : Tree ι A} (h : Named name A t) (b : Bool) :
    Named (name ∘ Prod.fst) A (sub (copy b) A t) :=
  named_sub h fun u _ y m => by rw [Multiset.mem_singleton.mp m]; rfl

lemma named_dup {name : ι → ℕ} {t : Tree ι A} (h : Named name A t) :
    Named (name ∘ Prod.fst) A (dup S A t) := by
  induction A with
  | lit a s =>
    refine named_sub h fun u _ y m => ?_
    unfold twice at m
    split_ifs at m
    · rcases Multiset.mem_add.mp m with m|m <;> rw [Multiset.mem_singleton.mp m] <;> rfl
    · rw [Multiset.mem_singleton.mp m]; rfl
  | conj A B ih ik =>
    intro w' n
    obtain ⟨w,m,n⟩ := Multiset.mem_bind.mp n
    unfold pair at n
    split_ifs at n
    · rcases Multiset.mem_add.mp n with n|n <;> rw [Multiset.mem_singleton.mp n] <;>
      exact ⟨named_copy (h w m).1 _,named_copy (h w m).2 _⟩
    · rw [Multiset.mem_singleton.mp n]
      exact ⟨ih (h w m).1,ik (h w m).2⟩
  | disj A B ih ik =>
    rcases t with t|t|⟨s,t⟩
    · exact ih h
    · exact ik h
    · exact ⟨ih h.1,ik h.2⟩

/-! ## Deletion of a set of wires -/

/-- An expansion on a multiset, if there is one. -/
def some? {α : Type} (m : Multiset α) : Option (Expansion α) :=
  if h : m ≠ 0 then some ⟨m,h⟩ else none

/-- Delete all subtrees on S. An arm that vanishes takes its witness with it. -/
def prune (S : Set ι) : (A : Formula) → Tree ι A → Option (Tree ι A)
  | .lit _ _, t => some? ((Expansion.terms t).filter (· ∉ S))
  | .conj A B, t => some? ((Expansion.terms t).filterMap fun w =>
      (prune S A w.1).bind fun a => (prune S B w.2).map fun b => (a,b))
  | .disj A _, .left t => (prune S A t).map OrTree.left
  | .disj _ B, .right t => (prune S B t).map OrTree.right
  | .disj A B, .both s t => match prune S A s,prune S B t with
      | some a,some b => some (OrTree.both a b)
      | some a,none => some (OrTree.left a)
      | none,some b => some (OrTree.right b)
      | none,none => none

/-- The wires of a tree that may be absent. -/
def left? (A : Formula) (t : Option (Tree ι A)) : Multiset (Token ι) := t.elim 0 (supp A)

/-- The wires outside S. -/
def keep (S : Set ι) (M : Multiset (Token ι)) : Multiset (Token ι) := M.filter (·.1 ∉ S)

/-- Both arms of a witness disappear, or both survive. -/
def Clean (S : Set ι) (P : Arm ι) : Prop := Within S P.1 ↔ Within S P.2

lemma keep_zero : keep S M = 0 ↔ Within S M := by
  simp [keep,Multiset.filter_eq_nil,Within]

lemma left_none {t : Option (Tree ι A)} : left? A t = 0 ↔ t = none := by
  cases t with
  | none => simp [left?]
  | some t => simpa [left?] using supp_ne t

lemma bind_filterMap {α β γ : Type} (s : Multiset α) (g : α → Option β) (h : β → Multiset γ) :
    (s.filterMap g).bind h = s.bind fun a => (g a).elim 0 h := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.cons_bind,← ih]
    cases e : g a with
    | none => rw [Multiset.filterMap_cons_none _ _ e]; simp
    | some b => rw [Multiset.filterMap_cons_some _ _ _ e,Multiset.cons_bind]; rfl

lemma left_some {α : Type} (m : Multiset α) (h : α → Multiset (Token ι)) :
    (some? m).elim 0 (fun t => t.terms.bind h) = m.bind h := by
  unfold some?
  split_ifs with e
  · rfl
  · rw [not_not.mp e]; rfl

lemma supp_prune {t : Tree ι A} (c : ∀ P, Arms A t P → Clean S P) :
    left? A (prune S A t) = keep S (supp A t) := by
  induction A with
  | lit a s =>
    have := left_some ((Expansion.terms t).filter (· ∉ S)) (fun x => {((x,s) : Token ι)})
    rw [supp_lit,keep,Multiset.filter_map]
    refine Eq.trans ?_ (this.trans (Multiset.bind_singleton _ _))
    change Option.elim _ _ _ = _
    congr 1
    funext t
    rw [supp_lit,Multiset.bind_singleton]
  | conj A B ih ik =>
    have := left_some ((Expansion.terms t).filterMap fun w =>
      (prune S A w.1).bind fun a => (prune S B w.2).map fun b => (a,b))
      (fun w => supp A w.1 + supp B w.2)
    refine Eq.trans ?_ (this.trans ?_)
    · change Option.elim _ _ _ = _
      congr 1
      funext t
      exact supp_conj t
    rw [bind_filterMap,supp_conj,keep,Multiset.filter_bind]
    refine Multiset.bind_congr fun w m => ?_
    have a := ih (t:=w.1) fun P h => c P ⟨w,m,.inr (.inl h)⟩
    have b := ik (t:=w.2) fun P h => c P ⟨w,m,.inr (.inr h)⟩
    have k := c _ ⟨w,m,.inl rfl⟩
    rw [Clean,← keep_zero,← keep_zero] at k
    simp only [← a,← b,left_none] at k
    rw [Multiset.filter_add]
    change _ = keep S _ + keep S _
    rw [← a,← b]
    cases p : prune S A w.1 with
    | none => rw [k.mp p]; simp [left?]
    | some x =>
      cases q : prune S B w.2 with
      | none => rw [k.mpr q] at p; cases p
      | some y => simp [left?]
  | disj A B ih ik =>
    rcases t with t|t|⟨s,t⟩
    · refine Eq.trans ?_ ((ih c).trans (congrArg _ (supp_left t).symm))
      change Option.elim (Option.map _ _) _ _ = Option.elim _ _ _
      cases prune S A t with
      | none => rfl
      | some t => exact supp_left t
    · refine Eq.trans ?_ ((ik c).trans (congrArg _ (supp_right t).symm))
      change Option.elim (Option.map _ _) _ _ = Option.elim _ _ _
      cases prune S B t with
      | none => rfl
      | some t => exact supp_right t
    · have a := ih (t:=s) fun P h => c P (.inl h)
      have b := ik (t:=t) fun P h => c P (.inr h)
      refine Eq.trans ?_ (congrArg _ (supp_both s t).symm)
      rw [keep,Multiset.filter_add]
      change _ = keep S _ + keep S _
      rw [← a,← b]
      change Option.elim (prune S (disj A B) (OrTree.both s t)) _ _ = _
      simp only [prune]
      cases prune S A s <;> cases prune S B t
      · rfl
      · exact (supp_right _).trans (zero_add _).symm
      · exact (supp_left _).trans (add_zero _).symm
      · exact supp_both _ _

lemma arms_prune {t t' : Tree ι A} (c : ∀ P, Arms A t P → Clean S P)
    (e : prune S A t = some t') {Q : Arm ι} (h : Arms A t' Q) :
    ∃ P, Arms A t P ∧ Q = (keep S P.1,keep S P.2) := by
  induction A with
  | lit => exact h.elim
  | conj A B ih ik =>
    simp only [prune,some?] at e
    split_ifs at e
    cases e
    obtain ⟨w',n,h⟩ := h
    obtain ⟨w,m,n⟩ := (Multiset.mem_filterMap _ _).mp n
    obtain ⟨x,p,n⟩ := Option.bind_eq_some_iff.mp n
    obtain ⟨y,q,rfl⟩ := Option.map_eq_some_iff.mp n
    have ca : ∀ P, Arms A w.1 P → Clean S P := fun P h => c P ⟨w,m,.inr (.inl h)⟩
    have cb : ∀ P, Arms B w.2 P → Clean S P := fun P h => c P ⟨w,m,.inr (.inr h)⟩
    rcases h with rfl|h|h
    · refine ⟨_,⟨w,m,.inl rfl⟩,?_⟩
      rw [← supp_prune ca,← supp_prune cb,p,q]
      rfl
    · obtain ⟨P,h,e⟩ := ih ca p h
      exact ⟨P,⟨w,m,.inr (.inl h)⟩,e⟩
    · obtain ⟨P,h,e⟩ := ik cb q h
      exact ⟨P,⟨w,m,.inr (.inr h)⟩,e⟩
  | disj A B ih ik =>
    rcases t with t|t|⟨s,t⟩
    · obtain ⟨x,p,rfl⟩ := Option.map_eq_some_iff.mp e
      exact ih c p h
    · obtain ⟨x,p,rfl⟩ := Option.map_eq_some_iff.mp e
      exact ik c p h
    · have ca : ∀ P, Arms A s P → Clean S P := fun P h => c P (.inl h)
      have cb : ∀ P, Arms B t P → Clean S P := fun P h => c P (.inr h)
      have a {x} (p : prune S A s = some x) (h : Arms A x Q) :
          ∃ P, Arms (disj A B) (OrTree.both s t) P ∧ Q = (keep S P.1,keep S P.2) := by
        obtain ⟨P,h,e⟩ := ih ca p h
        exact ⟨P,.inl h,e⟩
      have b {x} (p : prune S B t = some x) (h : Arms B x Q) :
          ∃ P, Arms (disj A B) (OrTree.both s t) P ∧ Q = (keep S P.1,keep S P.2) := by
        obtain ⟨P,h,e⟩ := ik cb p h
        exact ⟨P,.inr h,e⟩
      simp only [prune] at e
      cases p : prune S A s <;> cases q : prune S B t <;> rw [p,q] at e <;> cases e
      · exact b q h
      · exact a p h
      · exact h.elim (a p) (b q)

lemma named_prune {name : ι → ℕ} {t t' : Tree ι A} (n : Named name A t)
    (e : prune S A t = some t') : Named name A t' := by
  induction A with
  | lit =>
    simp only [prune,some?] at e
    split_ifs at e
    cases e
    exact fun x m => n x (Multiset.mem_filter.mp m).1
  | conj A B ih ik =>
    simp only [prune,some?] at e
    split_ifs at e
    cases e
    intro w' k
    obtain ⟨w,m,k⟩ := (Multiset.mem_filterMap _ _).mp k
    obtain ⟨x,p,k⟩ := Option.bind_eq_some_iff.mp k
    obtain ⟨y,q,rfl⟩ := Option.map_eq_some_iff.mp k
    exact ⟨ih (n w m).1 p,ik (n w m).2 q⟩
  | disj A B ih ik =>
    rcases t with t|t|⟨s,t⟩
    · obtain ⟨x,p,rfl⟩ := Option.map_eq_some_iff.mp e
      exact ih n p
    · obtain ⟨x,p,rfl⟩ := Option.map_eq_some_iff.mp e
      exact ik n p
    · simp only [prune] at e
      cases p : prune S A s <;> cases q : prune S B t <;> rw [p,q] at e <;> cases e
      · exact ik n.2 q
      · exact ih n.1 p
      · exact ⟨ih n.1 p,ik n.2 q⟩

/-- Without wires of S nothing changes. -/
lemma prune_apart {t : Tree ι A} (h : ∀ u ∈ supp A t, u.1 ∉ S) : prune S A t = some t := by
  have some_terms {α : Type} (t : Expansion α) : some? t.terms = some t := by
    simp [some?,t.nonempty]
  induction A with
  | lit a s =>
    rw [supp_lit] at h
    refine Eq.trans (congrArg some? ?_) (some_terms (t : Expansion ι))
    exact Multiset.filter_eq_self.mpr fun x m => h (x,s) (Multiset.mem_map_of_mem _ m)
  | conj A B ih ik =>
    rw [supp_conj] at h
    refine Eq.trans (congrArg some? ?_) (some_terms (t : Expansion (Tree ι A × Tree ι B)))
    have congr {α β : Type} (s : Multiset α) {g h : α → Option β} (e : ∀ a ∈ s, g a = h a) :
        s.filterMap g = s.filterMap h := by
      induction s using Quotient.inductionOn with
      | _ l => exact congrArg _ (List.filterMap_congr e)
    refine (congr _ (h:=some) fun w m => ?_).trans (Multiset.filterMap_some _)
    have k := fun u m' => h u (Multiset.mem_bind.mpr ⟨w,m,m'⟩)
    rw [ih fun u m => k u (Multiset.mem_add.mpr (.inl m)),
      ik fun u m => k u (Multiset.mem_add.mpr (.inr m))]
    rfl
  | disj A B ih ik =>
    rcases t with t|t|⟨s,t⟩
    · exact congrArg (Option.map _) (ih fun u m => h u (by rw [supp_left]; exact m))
    · exact congrArg (Option.map _) (ik fun u m => h u (by rw [supp_right]; exact m))
    · have a := ih (t:=s) fun u m => h u (by rw [supp_both]; exact Multiset.mem_add.mpr (.inl m))
      have b := ik (t:=t) fun u m => h u (by rw [supp_both]; exact Multiset.mem_add.mpr (.inr m))
      simp only [prune,a,b]

end PWS.LKStar.McKinley
