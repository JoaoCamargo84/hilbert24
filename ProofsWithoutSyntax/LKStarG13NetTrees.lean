import ProofsWithoutSyntax.LKStarMcKinleyLemma60
import ProofsWithoutSyntax.LKStarMcKinleyReach
import ProofsWithoutSyntax.LKStarG13Dress
import ProofsWithoutSyntax.LKStarUnitECompoundRealize

/-!
# G13 I4: expansion trees with ⊤ and ⊥

The three tree operations behind McKinley's reductions, for trees with constants. A witness of ⊤ is a
wire with one end, and ⊥ has no witness. So a substitution, a doubling or a deletion treats the wire of
a ⊤ like the end of a link.

`wear` reads such a tree as a tree without constants: ⊤ becomes a literal and nothing else changes.
All three operations commute with it.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.G13.Net

set_option linter.concreteInstances false

open PWS.LKStar.Units PWS.LKStar.Units.Formula
open PWS.LKStar.Units.Structural.Perm (Val)
open PWS.LKStar.Units.Structural.G13.Dress (dress)
open PWS.LKStar.McKinley (join Within copy twice spread keep Clean some?)
open PWS.LKStar.Hughes (terms_ext)

variable {ι κ : Type} {A B : Formula} {S : Set ι} {name : ι → Option ℕ}

/-! ## The operations -/

/-- Every signed wire is replaced by the wires of f. -/
def sub (f : Token ι → Expansion κ) : (A : Formula) → Tree ι A → Tree κ A
  | .top, t => join (t : Expansion ι) fun x => f (x,false)
  | .bot, t => nomatch t
  | .lit _ s, t => join (t : Expansion ι) fun x => f (x,s)
  | .conj A B, t => Expansion.map (fun w => (sub f A w.1,sub f B w.2)) t
  | .disj A _, .left t => OrTree.left (sub f A t)
  | .disj _ B, .right t => OrTree.right (sub f B t)
  | .disj A B, .both s t => OrTree.both (sub f A s) (sub f B t)

/-- The signed wires of a tree. -/
def supp (A : Formula) (t : Tree ι A) : Multiset (Token ι) := (extract A t).support

/-- One witness, or its two copies when all its wires are in S. -/
def pair (S : Set ι) (f : Tree ι A → Tree (ι × Bool) A) (g : Tree ι B → Tree (ι × Bool) B)
    (w : Tree ι A × Tree ι B) : Expansion (Tree (ι × Bool) A × Tree (ι × Bool) B) :=
  if Within S (supp A w.1 + supp B w.2) then
    .plus (.one (sub (copy false) A w.1,sub (copy false) B w.2))
      (.one (sub (copy true) A w.1,sub (copy true) B w.2))
  else .one (f w.1,g w.2)

/-- Every maximal witness inside S is copied, and every wire of S at a literal or at ⊤. -/
def dup (S : Set ι) : (A : Formula) → Tree ι A → Tree (ι × Bool) A
  | .top, t => sub (twice S) .top t
  | .bot, t => nomatch t
  | .lit a s, t => sub (twice S) (.lit a s) t
  | .conj A B, t => join (t : Expansion (Tree ι A × Tree ι B)) (pair S (dup S A) (dup S B))
  | .disj A _, .left t => OrTree.left (dup S A t)
  | .disj _ B, .right t => OrTree.right (dup S B t)
  | .disj A B, .both s t => OrTree.both (dup S A s) (dup S B t)

/-- Delete all subtrees on S. An arm that vanishes takes its witness with it. -/
def prune (S : Set ι) : (A : Formula) → Tree ι A → Option (Tree ι A)
  | .top, t => some? ((Expansion.terms (t : Expansion ι)).filter (· ∉ S))
  | .bot, t => nomatch t
  | .lit _ _, t => some? ((Expansion.terms (t : Expansion ι)).filter (· ∉ S))
  | .conj A B, t => some? ((Expansion.terms (t : Expansion (Tree ι A × Tree ι B))).filterMap fun w =>
      (prune S A w.1).bind fun a => (prune S B w.2).map fun b => (a,b))
  | .disj A _, .left t => (prune S A t).map OrTree.left
  | .disj _ B, .right t => (prune S B t).map OrTree.right
  | .disj A B, .both s t => match prune S A s,prune S B t with
      | some a,some b => some (OrTree.both a b)
      | some a,none => some (OrTree.left a)
      | none,some b => some (OrTree.right b)
      | none,none => none

/-! ## Reading a tree without constants -/

/-- The same tree, with ⊤ as a literal. -/
def wear : (A : Formula) → Tree ι A → LKStar.Tree ι (dress A)
  | .top, t => (t : Expansion ι)
  | .bot, t => nomatch t
  | .lit _ _, t => (t : Expansion ι)
  | .conj A B, t => Expansion.map (fun w => (wear A w.1,wear B w.2)) t
  | .disj A _, .left t => OrTree.left (wear A t)
  | .disj _ B, .right t => OrTree.right (wear B t)
  | .disj A B, .both s t => OrTree.both (wear A s) (wear B t)

lemma wear_inj (A : Formula) : Function.Injective (wear (ι:=ι) A) := by
  induction A with
  | top | lit => exact fun s t h => h
  | bot => exact fun s => nomatch s
  | conj A B i j =>
    intro s t h
    have k := congrArg Expansion.terms h
    exact terms_ext (Multiset.map_injective (fun v w e => by
      obtain ⟨a,b⟩ := Prod.mk.inj e
      exact Prod.ext (i a) (j b)) k)
  | disj A B i j =>
    intro s t h
    cases s with
    | left s =>
      cases t with
      | left t => exact congrArg OrTree.left (i (OrTree.left.inj h))
      | right t => exact nomatch h
      | both t u => exact nomatch h
    | right s =>
      cases t with
      | right t => exact congrArg OrTree.right (j (OrTree.right.inj h))
      | left t => exact nomatch h
      | both t u => exact nomatch h
    | both s s' =>
      cases t with
      | both t u =>
        obtain ⟨a,b⟩ := OrTree.both.inj h
        exact congrArg₂ OrTree.both (i a) (j b)
      | left t => exact nomatch h
      | right t => exact nomatch h

/-- The graph of a tree does not change. -/
lemma extract_wear (A : Formula) (t : Tree ι A) : LKStar.extract (dress A) (wear A t) = extract A t := by
  induction A with
  | top | lit => rfl
  | bot => exact nomatch t
  | conj A B i j =>
    change Graph.collect (Multiset.map _ _) _ = Graph.collect _ _
    simp only [Graph.collect,Multiset.bind_map,i,j]
  | disj A B i j =>
    cases t with
    | left t => exact congrArg (Graph.fork false · .empty) (i t)
    | right t => exact congrArg (Graph.fork false .empty) (j t)
    | both s t => exact congrArg₂ (Graph.fork false) (i s) (j t)

lemma supp_wear (A : Formula) (t : Tree ι A) : McKinley.supp (dress A) (wear A t) = supp A t :=
  congrArg Graph.support (extract_wear A t)

lemma supp_nonempty (t : Tree ι A) : ∃ u, u ∈ supp A t := by
  rw [← supp_wear]; exact McKinley.supp_nonempty _

lemma map_join {α β γ : Type} (s : Expansion α) (f : α → Expansion β) (g : β → γ) :
    Expansion.map g (join s f) = join s fun a => Expansion.map g (f a) :=
  terms_ext (Multiset.map_bind _ _ _)

lemma join_map {α β γ : Type} (s : Expansion α) (f : α → β) (g : β → Expansion γ) :
    join (Expansion.map f s) g = join s fun a => g (f a) :=
  terms_ext (Multiset.bind_map _ _ _)

/-- Substitution. -/
lemma wear_sub (f : Token ι → Expansion κ) (A : Formula) (t : Tree ι A) :
    wear A (sub f A t) = McKinley.sub f (dress A) (wear A t) := by
  induction A with
  | top | lit => rfl
  | bot => exact nomatch t
  | conj A B i j =>
    refine terms_ext ?_
    change Multiset.map _ (Multiset.map _ _) = Multiset.map _ (Multiset.map _ _)
    rw [Multiset.map_map,Multiset.map_map]
    exact Multiset.map_congr rfl fun w _ => Prod.ext (i w.1) (j w.2)
  | disj A B i j =>
    cases t with
    | left t => exact congrArg OrTree.left (i t)
    | right t => exact congrArg OrTree.right (j t)
    | both s t => exact congrArg₂ OrTree.both (i s) (j t)

/-- Doubling. -/
lemma wear_dup (S : Set ι) (A : Formula) (t : Tree ι A) :
    wear A (dup S A t) = McKinley.dup S (dress A) (wear A t) := by
  induction A with
  | top | lit => rfl
  | bot => exact nomatch t
  | conj A B i j =>
    refine (map_join (t : Expansion (Tree ι A × Tree ι B)) _ _).trans
      (Eq.trans ?_ (join_map (t : Expansion (Tree ι A × Tree ι B)) _ _).symm)
    refine congrArg (join (t : Expansion (Tree ι A × Tree ι B))) (funext fun w => ?_)
    unfold pair McKinley.pair
    rw [supp_wear,supp_wear]
    split_ifs
    · refine terms_ext ?_
      change Multiset.map _ ({_} + {_}) = {_} + {_}
      rw [Multiset.map_add,Multiset.map_singleton,Multiset.map_singleton]
      simp only [wear_sub]
    · refine terms_ext ?_
      change Multiset.map _ {_} = {_}
      rw [Multiset.map_singleton]
      simp only [i,j]
  | disj A B i j =>
    cases t with
    | left t => exact congrArg OrTree.left (i t)
    | right t => exact congrArg OrTree.right (j t)
    | both s t => exact congrArg₂ OrTree.both (i s) (j t)

lemma some_map {α β : Type} (f : α → β) (m : Multiset α) :
    (some? m).map (Expansion.map f) = some? (m.map f) := by
  unfold some?
  by_cases h : m = 0
  · subst h; simp
  · rw [dite_eq_left h,dite_eq_left (by simpa using h)]; rfl

/-- The parts of a disjunction that are left. -/
def both? {α β : Type} (a : Option α) (b : Option β) : Option (OrTree α β) :=
  a.elim (b.map OrTree.right) fun x => some (b.elim (OrTree.left x) (OrTree.both x))

lemma prune_both (S : Set ι) (s : Tree ι A) (t : Tree ι B) :
    prune S (disj A B) (OrTree.both s t) = both? (prune S A s) (prune S B t) := by
  simp only [prune]
  cases prune S A s <;> cases prune S B t <;> rfl

lemma prune_both' {A B : LKStar.Formula} (S : Set ι) (s : LKStar.Tree ι A) (t : LKStar.Tree ι B) :
    McKinley.prune S (.disj A B) (OrTree.both s t) =
      both? (McKinley.prune S A s) (McKinley.prune S B t) := by
  simp only [McKinley.prune]
  cases McKinley.prune S A s <;> cases McKinley.prune S B t <;> rfl

lemma filterMap_eq {α β : Type} (f g : α → Option β) (h : ∀ a, f a = g a) (m : Multiset α) :
    m.filterMap f = m.filterMap g := congrArg (Multiset.filterMap · m) (funext h)

/-- Deletion. -/
lemma wear_prune (S : Set ι) (A : Formula) (t : Tree ι A) :
    (prune S A t).map (wear A) = McKinley.prune S (dress A) (wear A t) := by
  induction A with
  | top | lit => exact congrFun Option.map_id _
  | bot => exact nomatch t
  | conj A B i j =>
    change Expansion (Tree ι A × Tree ι B) at t
    refine (some_map (fun w : Tree ι A × Tree ι B => (wear A w.1,wear B w.2)) _).trans ?_
    refine congrArg some? ((Multiset.map_filterMap _ _ _).trans (Eq.trans ?_
      (Multiset.filterMap_map _ _ _).symm))
    refine filterMap_eq _ _ (fun w => ?_) _
    simp only [Function.comp_apply,← i,← j]
    cases prune S A w.1 with
    | none => rfl
    | some a => cases prune S B w.2 <;> rfl
  | disj A B i j =>
    cases t with
    | left t =>
      have key (a : Option (Tree ι A)) : Option.map (wear (disj A B)) (a.map OrTree.left) =
          (a.map (wear A)).map OrTree.left := by cases a <;> rfl
      exact (key _).trans (congrArg (Option.map OrTree.left) (i t))
    | right t =>
      have key (a : Option (Tree ι B)) : Option.map (wear (disj A B)) (a.map OrTree.right) =
          (a.map (wear B)).map OrTree.right := by cases a <;> rfl
      exact (key _).trans (congrArg (Option.map OrTree.right) (j t))
    | both s t =>
      have key (a : Option (Tree ι A)) (b : Option (Tree ι B)) :
          Option.map (wear (disj A B)) (both? a b) = both? (a.map (wear A)) (b.map (wear B)) := by
        cases a <;> cases b <;> rfl
      refine Eq.trans ?_ ((key (prune S A s) (prune S B t)).trans ?_)
      · exact congrArg _ (prune_both S s t)
      · rw [i s,j t]; exact (prune_both' S _ _).symm

/-! ## The wires of the ⊤-axioms -/

def tops : (A : Formula) → Tree ι A → Multiset ι
  | .top, t => Expansion.terms (t : Expansion ι)
  | .bot, t => nomatch t
  | .lit _ _, _ => 0
  | .conj A B, t => (Expansion.terms (t : Expansion (Tree ι A × Tree ι B))).bind fun w =>
      tops A w.1 + tops B w.2
  | .disj A _, .left t => tops A t
  | .disj _ B, .right t => tops B t
  | .disj A B, .both s t => tops A s + tops B t

/-- Every wire carries the variable of its leaf, and a wire of ⊤ carries none. -/
def Named (name : ι → Option ℕ) : (A : Formula) → Tree ι A → Prop
  | .top, t => ∀ x ∈ Expansion.terms (t : Expansion ι), name x = none
  | .bot, t => nomatch t
  | .lit a _, t => ∀ x ∈ Expansion.terms (t : Expansion ι), name x = some a
  | .conj A B, t => ∀ w ∈ Expansion.terms (t : Expansion (Tree ι A × Tree ι B)),
      Named name A w.1 ∧ Named name B w.2
  | .disj A _, .left t => Named name A t
  | .disj _ B, .right t => Named name B t
  | .disj A B, .both s t => Named name A s ∧ Named name B t

/-- The variables after dressing. -/
def code (name : ι → Option ℕ) (i : ι) : ℕ := (name i).elim 0 (· + 1)

lemma code_none {i : ι} : code name i = 0 ↔ name i = none := by
  unfold code; cases name i <;> simp

lemma code_some {i : ι} {a : ℕ} : code name i = a + 1 ↔ name i = some a := by
  unfold code; cases name i <;> simp

lemma named_wear (A : Formula) (t : Tree ι A) :
    McKinley.Named (code name) (dress A) (wear A t) ↔ Named name A t := by
  induction A with
  | top => exact forall₂_congr fun _ _ => code_none
  | lit => exact forall₂_congr fun _ _ => code_some
  | bot => exact nomatch t
  | conj A B i j =>
    change (∀ w ∈ Multiset.map _ _, _) ↔ _
    simp only [Multiset.mem_map,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂]
    exact forall₂_congr fun w _ => and_congr (i w.1) (j w.2)
  | disj A B i j =>
    cases t with
    | left t => exact i t
    | right t => exact j t
    | both s t => exact and_congr (i s) (j t)

/-! ## The ⊤-wires under the operations -/

/-- The new wires in place of a set of ⊤-wires. -/
def bump (f : Token ι → Expansion κ) (E : Multiset ι) : Multiset κ :=
  E.bind fun x => (f (x,false)).terms

@[simp] lemma bump_add (f : Token ι → Expansion κ) (E F : Multiset ι) :
    bump f (E + F) = bump f E + bump f F := Multiset.add_bind _ _ _

lemma bump_congr {f g : Token ι → Expansion κ} {E : Multiset ι}
    (h : ∀ x ∈ E, f (x,false) = g (x,false)) : bump f E = bump g E :=
  Multiset.bind_congr fun x m => by rw [h x m]

lemma supp_conj' (t : Tree ι (.conj A B)) : supp (.conj A B) t =
    (Expansion.terms (t : Expansion (Tree ι A × Tree ι B))).bind fun w => supp A w.1 + supp B w.2 := by
  rw [← supp_wear]
  refine (McKinley.supp_conj _).trans ((Multiset.bind_map _ _ _).trans ?_)
  exact Multiset.bind_congr fun w _ => by rw [supp_wear,supp_wear]

lemma supp_left' (t : Tree ι A) : supp (.disj A B) (OrTree.left t) = supp A t :=
  (supp_wear (.disj A B) (OrTree.left t)).symm.trans ((McKinley.supp_left _).trans (supp_wear A t))

lemma supp_right' (t : Tree ι B) : supp (.disj A B) (OrTree.right t) = supp B t :=
  (supp_wear (.disj A B) (OrTree.right t)).symm.trans ((McKinley.supp_right _).trans (supp_wear B t))

lemma supp_both' (s : Tree ι A) (t : Tree ι B) :
    supp (.disj A B) (OrTree.both s t) = supp A s + supp B t :=
  (supp_wear (.disj A B) (OrTree.both s t)).symm.trans ((McKinley.supp_both _ _).trans
    (congrArg₂ (· + ·) (supp_wear A s) (supp_wear B t)))

lemma supp_top (t : Tree ι .top) : supp .top t = (Expansion.terms (t : Expansion ι)).map (·,false) :=
  (supp_wear .top t).symm.trans (McKinley.supp_lit _)

lemma supp_literal {a : ℕ} {s : Bool} (t : Tree ι (.lit a s)) :
    supp (.lit a s) t = (Expansion.terms (t : Expansion ι)).map (·,s) :=
  (supp_wear (.lit a s) t).symm.trans (McKinley.supp_lit _)

/-- With names, the ⊤-wires are the wires without a variable. -/
lemma filter_tops (A : Formula) (t : Tree ι A) (h : Named name A t) :
    (supp A t).filter (fun u => name u.1 = none) = (tops A t).map (·,false) := by
  induction A with
  | top =>
    rw [supp_top]
    refine Multiset.filter_eq_self.mpr fun u m => ?_
    obtain ⟨x,k,rfl⟩ := Multiset.mem_map.mp m
    exact h x k
  | lit a s =>
    rw [supp_literal]
    refine Multiset.filter_eq_nil.mpr fun u m => ?_
    obtain ⟨x,k,rfl⟩ := Multiset.mem_map.mp m
    have := h x k
    simp [this]
  | bot => exact nomatch t
  | conj A B i j =>
    rw [supp_conj',Multiset.filter_bind,tops,Multiset.map_bind]
    refine Multiset.bind_congr fun w m => ?_
    rw [Multiset.filter_add,i _ (h w m).1,j _ (h w m).2,Multiset.map_add]
  | disj A B i j =>
    cases t with
    | left t => rw [supp_left']; exact i t h
    | right t => rw [supp_right']; exact j t h
    | both s t =>
      rw [supp_both',Multiset.filter_add,i s h.1,j t h.2]
      exact (Multiset.map_add _ _ _).symm

lemma tops_mem {t : Tree ι A} {x : ι} (h : x ∈ tops A t) : (x,false) ∈ supp A t := by
  induction A with
  | top => rw [supp_top]; exact Multiset.mem_map_of_mem _ h
  | lit => exact absurd h (Multiset.notMem_zero _)
  | bot => exact nomatch t
  | conj A B i j =>
    obtain ⟨w,m,h⟩ := Multiset.mem_bind.mp h
    rw [supp_conj']
    refine Multiset.mem_bind.mpr ⟨w,m,Multiset.mem_add.mpr ?_⟩
    exact (Multiset.mem_add.mp h).imp i j
  | disj A B i j =>
    cases t with
    | left t => rw [supp_left']; exact i h
    | right t => rw [supp_right']; exact j h
    | both s t =>
      rw [supp_both']
      exact Multiset.mem_add.mpr ((Multiset.mem_add.mp h).imp i j)

lemma tops_sub (f : Token ι → Expansion κ) (A : Formula) (t : Tree ι A) :
    tops A (sub f A t) = bump f (tops A t) := by
  induction A with
  | top => rfl
  | lit => exact (Multiset.zero_bind _).symm
  | bot => exact nomatch t
  | conj A B i j =>
    change (Multiset.map _ _).bind _ = Multiset.bind (Multiset.bind _ _) _
    rw [Multiset.bind_map,Multiset.bind_assoc]
    refine Multiset.bind_congr fun w _ => ?_
    rw [i,j]; exact (bump_add f _ _).symm
  | disj A B i j =>
    cases t with
    | left t => exact i t
    | right t => exact j t
    | both s t => exact (congrArg₂ (· + ·) (i s) (j t)).trans (bump_add f _ _).symm

lemma bump_twice {E : Multiset ι} (h : ∀ x ∈ E, x ∈ S) :
    bump (twice S) E = bump (copy false) E + bump (copy true) E := by
  have : bump (twice S) E = E.bind fun x => {(x,false)} + {(x,true)} := by
    refine Multiset.bind_congr fun x m => ?_
    rw [twice,ite_eq_left (h x m)]; rfl
  rw [this,Multiset.bind_add]
  rfl

lemma bump_once {E : Multiset ι} (h : ∀ x ∈ E, x ∉ S) : bump (twice S) E = bump (copy false) E :=
  bump_congr fun x m => by rw [twice,ite_eq_right (h x m)]

lemma tops_dup (S : Set ι) (A : Formula) (t : Tree ι A) :
    tops A (dup S A t) = bump (twice S) (tops A t) := by
  induction A with
  | top => rfl
  | lit => exact (Multiset.zero_bind _).symm
  | bot => exact nomatch t
  | conj A B i j =>
    change (Multiset.bind _ _).bind _ = Multiset.bind (Multiset.bind _ _) _
    rw [Multiset.bind_assoc,Multiset.bind_assoc]
    refine Multiset.bind_congr fun w _ => ?_
    change _ = bump _ _
    by_cases h : Within S (supp A w.1 + supp B w.2)
    · rw [pair,ite_eq_left h]
      have k : ∀ x ∈ tops A w.1 + tops B w.2, x ∈ S := fun x m =>
        h (x,false) (Multiset.mem_add.mpr ((Multiset.mem_add.mp m).imp tops_mem tops_mem))
      change Multiset.bind ({_} + {_}) _ = _
      rw [bump_twice k,Multiset.add_bind,Multiset.singleton_bind,Multiset.singleton_bind]
      simp only [tops_sub,bump_add]
    · rw [pair,ite_eq_right h]
      change Multiset.bind {_} _ = _
      rw [Multiset.singleton_bind,bump_add,i,j]
  | disj A B i j =>
    cases t with
    | left t => exact i t
    | right t => exact j t
    | both s t => exact (congrArg₂ (· + ·) (i s) (j t)).trans (bump_add _ _ _).symm

/-- The ⊤-wires of a tree that may be absent. -/
def tops? (A : Formula) (t : Option (Tree ι A)) : Multiset ι := t.elim 0 (tops A)

/-- The tensors of a tree with constants. -/
def Arms (A : Formula) (t : Tree ι A) (P : McKinley.Arm ι) : Prop :=
  McKinley.Arms (dress A) (wear A t) P

lemma prune_none {t : Tree ι A} (c : ∀ P, Arms A t P → Clean S P) :
    prune S A t = none ↔ Within S (supp A t) := by
  have h := McKinley.supp_prune (S:=S) (t:=wear A t) c
  rw [← wear_prune,supp_wear] at h
  rw [← McKinley.keep_zero,← h,McKinley.left_none,Option.map_eq_none_iff]

lemma tops_prune {t : Tree ι A} (c : ∀ P, Arms A t P → Clean S P) :
    tops? A (prune S A t) = (tops A t).filter (· ∉ S) := by
  have bound {α : Type} (m : Multiset α) (h : α → Multiset ι) :
      (some? m).elim 0 (fun t => t.terms.bind h) = m.bind h := by
    unfold some?
    split_ifs with e
    · rfl
    · rw [not_not.mp e]; rfl
  induction A with
  | top =>
    change (some? _).elim 0 (fun t => t.terms) = _
    unfold some?
    split_ifs with e
    · rfl
    · exact (not_not.mp e).symm
  | lit =>
    change Option.elim _ 0 (fun _ => 0) = Multiset.filter _ 0
    cases prune S _ t <;> rfl
  | bot => exact nomatch t
  | conj A B i j =>
    refine (bound _ _).trans ?_
    rw [McKinley.bind_filterMap]
    refine Eq.trans ?_ (Multiset.filter_bind _ _ _).symm
    refine Multiset.bind_congr fun w m => ?_
    have up {P} (h : Arms A w.1 P ∨ Arms B w.2 P) : Arms (.conj A B) t P :=
      ⟨(wear A w.1,wear B w.2),Multiset.mem_map_of_mem _ m,.inr h⟩
    have ca := fun P h => c P (up (.inl h))
    have cb := fun P h => c P (up (.inr h))
    have k := c _ (show Arms (.conj A B) t _ from
      ⟨(wear A w.1,wear B w.2),Multiset.mem_map_of_mem _ m,.inl rfl⟩)
    have k : Within S (supp A w.1) ↔ Within S (supp B w.2) := by
      rw [← supp_wear,← supp_wear]; exact k
    have a := i ca
    have b := j cb
    rw [← prune_none ca,← prune_none cb] at k
    rw [Multiset.filter_add,← a,← b]
    cases p : prune S A w.1 with
    | none => rw [k.mp p]; rfl
    | some x =>
      cases q : prune S B w.2 with
      | none => rw [k.mpr q] at p; cases p
      | some y => rfl
  | disj A B i j =>
    cases t with
    | left t =>
      refine Eq.trans ?_ (i c)
      change Option.elim (Option.map _ _) _ _ = Option.elim _ _ _
      cases prune S A t <;> rfl
    | right t =>
      refine Eq.trans ?_ (j c)
      change Option.elim (Option.map _ _) _ _ = Option.elim _ _ _
      cases prune S B t <;> rfl
    | both s t =>
      have a := i (t:=s) fun P h => c P (.inl h)
      have b := j (t:=t) fun P h => c P (.inr h)
      refine Eq.trans ?_ (((congrArg₂ (· + ·) a b)).trans (Multiset.filter_add _ _ _).symm)
      rw [prune_both]
      cases prune S A s <;> cases prune S B t
      · rfl
      · exact (zero_add _).symm
      · exact (add_zero _).symm
      · rfl

end PWS.LKStar.Units.Structural.G13.Net
