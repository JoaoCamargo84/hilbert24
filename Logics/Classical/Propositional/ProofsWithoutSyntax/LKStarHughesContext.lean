import ProofsWithoutSyntax.LKStarHughesBlocks
import ProofsWithoutSyntax.LKStarHughesLinear

/-!
# Early collection and G8b

The cut formula is p ∨ ¬p. The left proof is its axiom. The right proof joins both
leaves of the cut formula to one disjunction and that disjunction to a third
axiom. There is no Mix, and every leaf of the cut formula is used once on both
sides. If garbage is collected before every step, each result has three links,
because the compound step doubles the third axiom. Every result of G8b has two.

The last section compares the example of `delay` with G8b.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes.Examples

open PWS.LKStar.Formula
open Perm (Addr ASeq)
open Image (Annals)
open Atomic (StrongAt)
open Linking

/-! ## The targets

The context consists of a formula A and of ¬p.
-/

section Targets

variable (A : Formula)

/-- The formulas of all roots that occur in a run. -/
def form (z : Addr) : Formula :=
  if z = [1] ∨ z = [1,4] then conj (lit 0 true) (lit 0 false)
  else if z = [0,4] then conj (lit 0 false) (lit 0 true)
  else if z = [2] then A
  else if z = [4] then conj (disj (lit 0 false) (lit 0 true)) (conj (lit 0 true) (lit 0 false))
  else lit 0 true

/-- A, ¬p -/
def joined : ASeq := fun z => if z = [2] ∨ z = [3] then some (form A z) else none

/-- ¬p ∧ p, A, ¬p -/
def user : ASeq := fun z => if z = [1] ∨ z = [2] ∨ z = [3] then some (form A z) else none

variable {A}

lemma user_live {z : Addr} (h : user A z ≠ none) : z = [1] ∨ z = [2] ∨ z = [3] := by
  by_contra n
  exact h (ite_eq_right n)

lemma joined_live {z : Addr} (h : joined A z ≠ none) : z = [2] ∨ z = [3] := by
  by_contra n
  exact h (ite_eq_right n)

lemma user_forms : Forms (user A) (form A) := by
  intro z B h
  unfold user at h
  split_ifs at h
  exact (Option.some.inj h).symm

lemma joined_forms : Forms (joined A) (form A) := by
  intro z B h
  unfold joined at h
  split_ifs at h
  exact (Option.some.inj h).symm

lemma joined_eq {z : Addr} (n : z ≠ [1]) : joined A z = user A z := by
  unfold joined user
  simp [n]

variable (A) in
lemma cut₆ :
    Compound.Frame middle (user A) (joined A) [0] [1] (disj (lit 0 false) (lit 0 true)) where
  first := middle_at
  second := rfl
  left := fun {z} n h => (h (ite_eq_right n)).elim
  right := fun {z} n _ => joined_eq n
  apart := fun {z} n h => (h (ite_eq_right n)).elim
  cover := fun {z} h => .inr <| by
    have n : z ≠ [1] := by rintro rfl; exact h rfl
    exact ⟨n,by rwa [← joined_eq n]⟩

variable (A) in
lemma clear₆ : Clear (joined A) [4] := by
  intro z h e
  rcases joined_live h with rfl|rfl <;> exact absurd e (by decide)

lemma middle_target : Compound.Target middle :=
  ⟨incomp_digits fun _ h => ⟨0,by_contra fun n => h (ite_eq_right n)⟩,
    (Set.finite_singleton [0]).subset fun _ h => by_contra fun n => h (ite_eq_right n)⟩

lemma user_target : Compound.Target (user A) :=
  ⟨incomp_digits fun z h => by rcases user_live h with rfl|rfl|rfl <;> exact ⟨_,rfl⟩,
    (Set.toFinite {[1],[2],[3]}).subset fun _ h => user_live h⟩

lemma joined_target : Compound.Target (joined A) :=
  ⟨incomp_digits fun z h => by rcases joined_live h with rfl|rfl <;> exact ⟨_,rfl⟩,
    (Set.toFinite {[2],[3]}).subset fun _ h => joined_live h⟩

/-- The number of Mix rules of a proof with a given table. -/
lemma user_strong {κ : Type} [Fintype κ] {Q : Annals (user A)} {T : Table κ}
    (h : (ofAnnals Q).Shows T) (reps : Addr → Path → List (Token κ))
    (good : ∀ z ∈ ({[1],[2],[3]} : Finset Addr),
      T.Grouped z (reps z) (form A z) [] ∧ ∃ u, (T.loc u).1 = z) (k : ℕ) :
    StrongAt Q k ↔ Fintype.card κ =
      1 + (∑ z ∈ ({[1],[2],[3]} : Finset Addr), groups (reps z) (form A z) []) + k := by
  refine h.strong user_target.inc _ (fun z n => ?_) (fun z m => ?_) reps good k
  · rcases user_live n with rfl|rfl|rfl <;> decide
  · refine ite_eq_left ?_
    simpa using m

lemma joined_strong {κ : Type} [Fintype κ] {Z : Annals (joined A)} {T : Table κ}
    (h : (ofAnnals Z).Shows T) (reps : Addr → Path → List (Token κ))
    (good : ∀ z ∈ ({[2],[3]} : Finset Addr),
      T.Grouped z (reps z) (form A z) [] ∧ ∃ u, (T.loc u).1 = z) (k : ℕ) :
    StrongAt Z k ↔ Fintype.card κ =
      1 + (∑ z ∈ ({[2],[3]} : Finset Addr), groups (reps z) (form A z) []) + k := by
  refine h.strong joined_target.inc _ (fun z n => ?_) (fun z m => ?_) reps good k
  · rcases joined_live n with rfl|rfl <;> decide
  · refine ite_eq_left ?_
    simpa using m

end Targets

/-! ## The rounds of a run -/

section Rounds

variable {A : Formula} {S S' : State} {κ : Type} {T : Table κ} {e : Bool}

/-- The axiom of p ∨ ¬p. -/
def T₅ : Table Unit := ⟨fun u => ([0],[u.2]),fun _ _ => false⟩

lemma P₅_shows : (ofAnnals P₅).Shows T₅ :=
  Shows.iso ⟨Equiv.refl _,fun _ _ => iff_of_false (fun h => h) Bool.false_ne_true,fun _ => rfl⟩
    (ofAnnals_proof one _ one_lifts).symm

/-- The two cuts after the compound step. -/
abbrev halves : Finset Addr := {child [4] false,child [4] true}

lemma halves_erase : halves.erase (child [4] e) = {child [4] !e} := by cases e <;> rfl

lemma form_child : form A (child [4] e) = conj (lit 0 e) (lit 0 !e) := by
  cases e <;> rfl

lemma round₁ (h : Hub (form A) {[4]} T S) (r : Round S S') {μ : Type}
    {φ : μ → κ × Option Bool} {gone : List (κ × Option Bool)}
    (l : (T.compound [4]).Clean (form A) (T.Part [4] false) φ gone) :
    Hub (form A) halves ((T.compound [4]).pick φ) S' := by
  obtain ⟨c,m,Y,i,r⟩ := h.round r
  obtain rfl := Finset.mem_singleton.mp m
  exact h.or i r m rfl rfl rfl (fun d m n => (n (Finset.mem_singleton.mp m)).elim) l

lemma round₂ [DecidableEq κ] (h : Hub (form A) halves T S) (r : Round S S') : ∃ e side : Bool,
    ∀ {μ : Type} {φ : μ → κ ⊕ κ × κ} {gone : List (κ ⊕ κ × κ)},
      (T.literal (child [4] e)).Clean (form A) (T.Slot (child [4] e) (cond side (!e) e)) φ gone →
        Hub (form A) {child [4] !e} ((T.literal (child [4] e)).pick φ) S' := by
  obtain ⟨c,m,Y,i,r⟩ := h.round r
  obtain ⟨e,rfl⟩ : ∃ e, c = child [4] e := by
    rw [Finset.mem_insert,Finset.mem_singleton] at m
    exact m.elim (fun e => ⟨_,e⟩) fun e => ⟨_,e⟩
  obtain ⟨side,g⟩ := h.literal i r m form_child
  exact ⟨e,side,fun l => halves_erase ▸ g l⟩

lemma round₃ [DecidableEq κ] (h : Hub (form A) {child [4] e} T S) (r : Round S S') :
    ∃ side : Bool, ∀ {μ : Type} {φ : μ → κ ⊕ κ × κ} {gone : List (κ ⊕ κ × κ)},
      (T.literal (child [4] e)).Clean (form A) (T.Slot (child [4] e) (cond side (!e) e)) φ gone →
        Hub (form A) ∅ ((T.literal (child [4] e)).pick φ) S' := by
  obtain ⟨c,m,Y,i,r⟩ := h.round r
  obtain rfl := Finset.mem_singleton.mp m
  obtain ⟨side,g⟩ := h.literal i r m form_child
  exact ⟨side,fun l => Finset.erase_singleton (child [4] e) ▸ g l⟩

lemma round_end (h : Hub (form A) ∅ T S) : ¬ Round S S' := by
  intro r
  obtain ⟨c,m,_⟩ := h.round r
  exact Finset.notMem_empty c m

end Rounds

/-! ## The first example -/

/-- (¬p ∨ p) ∧ p -/
abbrev A₆ : Formula := conj (disj (lit 0 true) (lit 0 false)) (lit 0 false)

/-- Link e joins the conjunct e of the cut formula to a literal of the disjunction,
and link none is the third axiom. -/
def T₆ : Table (Option Bool) where
  loc
    | (some e,b) => if b = e then ([2],[false,!e]) else ([1],[e])
    | (none,b) => if b then ([3],[]) else ([2],[true])
  adj
    | (some e,b),(some f,c) => b != e && c != f && e != f
    | (some e,b),(none,c) => b == e && !c
    | (none,b),(some f,c) => !b && c == f
    | (none,_),(none,_) => false

lemma T₆_fits : T₆.Fits (form A₆) (fun _ => 0) (fun k => k.elim 0 fun _ => 1) where
  leaf := by rintro ⟨_|_|_,_|_⟩ <;> rfl
  symm := by decide
  hom := by decide
  p4 := by decide
  col := by decide
  nice := by decide

lemma T₆_form : ∀ u, user A₆ (T₆.loc u).1 = some (form A₆ (T₆.loc u).1) := by
  intro u
  exact ite_eq_left (by revert u; decide)

def three : Linking (user A₆) := Table.linking T₆_fits T₆_form

lemma T₆_live : ∀ k, ¬ T₆.Bad (form A₆) (fun _ => True) k := by decide

lemma three_lifts : three.Lifts Set.univ :=
  (Table.linking_shows T₆_fits T₆_form).lifts user_forms T₆_live

/-- The proof that uses the cut formula. -/
def Q₆ : Annals (user A₆) := three.proof ⟨(none : Option Bool)⟩ three_lifts

lemma Q₆_shows : (ofAnnals Q₆).Shows T₆ :=
  (Table.linking_shows T₆_fits T₆_form).iso (ofAnnals_proof three _ three_lifts).symm

lemma Q₆_meets : Meets Q₆ [1] := (ofAnnals_reaches Q₆ [1]).mp
  ((ofAnnals_proof three _ three_lifts).reaches.mpr ⟨(some false,true),trivial,rfl⟩)

/-! ## The tables of its rounds -/

/-- The encoding: the link of P₅ and the three links of Q₆. -/
def U₀ : Table (Unit ⊕ Option Bool) := T₅.encode T₆ [0] [1] [4]

/-- The links after the compound step: the link of P₅, and for each new cut e the link
(false,e) of Q₆ at this cut and a copy (true,e) of the third axiom. -/
abbrev Num₇ := Unit ⊕ Bool × Bool

def U₁ : Table Num₇ where
  loc
    | (.inl _,s) => (child [4] s,[false])
    | (.inr (false,e),s) => if s = e then ([2],[false,!e]) else (child [4] e,[true])
    | (.inr (true,_),s) => if s then ([3],[]) else ([2],[true])
  adj
    | (.inl _,s),(.inr (false,e),t) => s == e && t != e
    | (.inr (false,e),t),(.inl _,s) => s == e && t != e
    | (.inr (false,e),s),(.inr (true,f),t) => e == f && s == e && !t
    | (.inr (true,f),t),(.inr (false,e),s) => e == f && s == e && !t
    | _,_ => false

def pass₁ : Num₇ → (Unit ⊕ Option Bool) × Option Bool
  | .inl _ => (.inl (),none)
  | .inr (false,e) => (.inr (some e),some e)
  | .inr (true,e) => (.inr none,some e)

/-- After the literal step at the cut e. The link (false,e) now joins the other cut
to the context, whichever side was inserted. -/
def U₂ (e : Bool) : Table (Bool × Bool) where
  loc
    | ((false,b),s) => if s = b then ([2],[false,!b]) else (child [4] !e,[b != e])
    | ((true,_),s) => if s then ([3],[]) else ([2],[true])
  adj
    | ((false,b),s),((false,c),t) => b != c && s != b && t != c
    | ((false,b),s),((true,c),t) => b == c && s == b && !t
    | ((true,c),t),((false,b),s) => b == c && s == b && !t
    | ((true,_),_),((true,_),_) => false

def pass₂ (e side : Bool) (k : Bool × Bool) : Num₇ ⊕ Num₇ × Num₇ :=
  if side then if k.2 = e then if k.1 then .inl (.inr k) else .inr (.inr (false,e),.inl ())
    else .inr (.inr (false,e),.inr k)
  else if k.2 = e then .inr (.inl (),.inr k) else .inl (.inr k)

/-- The garbage of that step, the last one first. -/
def waste₂ (e side : Bool) : List (Num₇ ⊕ Num₇ × Num₇) :=
  if side then [.inl (.inr (true,!e)),.inr (.inr (false,e),.inr (true,e)),.inl (.inr (false,!e))]
  else [.inr (.inl (),.inr (true,!e)),.inr (.inl (),.inr (false,!e)),.inl (.inr (true,e))]

/-- The result: the axiom of ¬p ∨ p, and a copy of the third axiom at each of its ends. -/
def U₃ : Table (Option Bool) where
  loc
    | (none,s) => ([2],[false,!s])
    | (some _,s) => if s then ([3],[]) else ([2],[true])
  adj
    | (none,s),(some b,t) => s == b && !t
    | (some b,t),(none,s) => s == b && !t
    | _,_ => false

def pass₃ (h : Bool) : Option Bool → (Bool × Bool) ⊕ (Bool × Bool) × (Bool × Bool)
  | none => .inr ((false,h),(false,!h))
  | some b => if b = h then .inl (true,h) else .inr ((false,h),(true,!h))

def waste₃ (h : Bool) : List ((Bool × Bool) ⊕ (Bool × Bool) × (Bool × Bool)) :=
  [.inl (true,!h),.inr ((false,h),(true,h))]

lemma clean₁ : (U₀.compound [4]).Clean (form A₆) (U₀.Part [4] false) pass₁ [(.inr none,none)] := by
  decide

lemma same₁ : ((U₀.compound [4]).pick pass₁).Same U₁ := by decide

set_option synthInstance.maxSize 512 in
lemma clean₂ : ∀ e side, (U₁.literal (child [4] e)).Clean (form A₆)
    (U₁.Slot (child [4] e) (cond side (!e) e)) (pass₂ e side) (waste₂ e side) := by decide

lemma same₂ : ∀ e side, ((U₁.literal (child [4] e)).pick (pass₂ e side)).Same (U₂ e) := by decide

lemma clean₃ : ∀ e side : Bool, ((U₂ e).literal (child [4] !e)).Clean (form A₆)
    ((U₂ e).Slot (child [4] !e) (cond side (!!e) (!e))) (pass₃ (cond side (!e) e))
      (waste₃ (cond side (!e) e)) := by decide

lemma same₃ : ∀ e side : Bool, (((U₂ e).literal (child [4] !e)).pick
    (pass₃ (cond side (!e) e))).Same U₃ := by decide

/-! ## All early runs -/

/-- If garbage is collected before every step there is only one result. -/
theorem early₆ {Z : Annals (joined A₆)} (h : EliminateEarly (cut₆ A₆) P₅ Q₆ Z) :
    (ofAnnals Z).Shows U₃ := by
  have first : Hub (form A₆) {[4]} U₀ (start (cut₆ A₆) (clear₆ A₆) (ofAnnals P₅) (ofAnnals Q₆)) :=
    Hub.start _ P₅_shows Q₆_shows (iff_of_true P₅_meets Q₆_meets) joined_forms rfl
  have all (S : State) (r : Relation.ReflTransGen Round
      (start (cut₆ A₆) (clear₆ A₆) (ofAnnals P₅) (ofAnnals Q₆)) S) :
      Hub (form A₆) {[4]} U₀ S ∨ Hub (form A₆) halves U₁ S ∨
        (∃ e, Hub (form A₆) {child [4] !e} (U₂ e) S) ∨ Hub (form A₆) ∅ U₃ S := by
    induction r with
    | refl => exact .inl first
    | tail _ r ih =>
      rcases ih with h|h|⟨e,h⟩|h
      · exact .inr (.inl ((round₁ h r clean₁).same same₁))
      · obtain ⟨e,side,g⟩ := round₂ h r
        exact .inr (.inr (.inl ⟨e,(g (clean₂ e side)).same (same₂ e side)⟩))
      · obtain ⟨side,g⟩ := round₃ h r
        exact .inr (.inr (.inr ((g (clean₃ e side)).same (same₃ e side))))
      · exact (round_end h r).elim
  obtain ⟨t,r,n,i⟩ := ((eliminateEarly_iff (clear₆ A₆)).mp h).rounds
  rcases all t r with h|h|⟨e,h⟩|h
  · rw [h.cuts] at n; exact (Finset.singleton_ne_empty _ n).elim
  · rw [h.cuts] at n; exact (Finset.insert_ne_empty _ _ n).elim
  · rw [h.cuts] at n; exact (Finset.singleton_ne_empty _ n).elim
  · exact h.table.iso i

/-! ## Mix rules -/

/-- One end of every component. -/
def ends₆ (z : Addr) (_ : Path) : List (Token (Option Bool)) :=
  if z = [1] then [(some false,true)] else [(none,false)]

lemma T₆_grouped : ∀ z ∈ ({[1],[2],[3]} : Finset Addr),
    T₆.Grouped z (ends₆ z) (form A₆ z) [] ∧ ∃ u, (T₆.loc u).1 = z := by decide

lemma Q₆_free : StrongAt Q₆ 0 := (user_strong Q₆_shows ends₆ T₆_grouped 0).mpr (by decide)

/-- The two components in the result. -/
def endsU (_ : Addr) (_ : Path) : List (Token (Option Bool)) :=
  [(some false,false),(some true,false)]

lemma U₃_grouped : ∀ z ∈ ({[2],[3]} : Finset Addr),
    U₃.Grouped z (endsU z) (form A₆ z) [] ∧ ∃ u, (U₃.loc u).1 = z := by decide

lemma early₆_free {Z : Annals (joined A₆)} (h : EliminateEarly (cut₆ A₆) P₅ Q₆ Z) :
    StrongAt Z 0 := (joined_strong (early₆ h) endsU U₃_grouped 0).mpr (by decide)

/-! ## The results of G8b -/

lemma proof_row {Γ : ASeq} (X : Linking Γ) (n : Nonempty X.ι) (l : X.Lifts Set.univ) {z : Addr}
    {u : Token X.ι} {s : Path} : Image.row (X.proof n l).h z u s ↔ X.loc u = (z,s) := by
  rw [← X.site_loc]
  exact Prod.mk_inj.symm

lemma P₅_single : Single P₅ [0] := by
  refine single_or middle_at ?_ ⟨((),false),(proof_row one _ _).mpr rfl⟩
    ⟨((),true),(proof_row one _ _).mpr rfl⟩
  have e (w : P₅.W) : (P₅.h w).z = [0] := congrArg Prod.fst (one.site_loc w)
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv e)]
  exact Nat.card_eq_fintype_card (α:=Token Unit)

lemma Q₆_single : Single Q₆ [1] := by
  refine single_and (n:=0) (s:=true) (k:=0) (r:=false) rfl ?_
  have e (w : Token (Option Bool)) : (Q₆.h w).z = [1] ↔ (T₆.loc w).1 = [1] :=
    iff_of_eq (congrArg (· = [1]) (congrArg Prod.fst (three.site_loc w)))
  refine (Nat.card_congr (Equiv.subtypeEquivRight e)).trans ?_
  rw [Nat.card_eq_fintype_card]
  decide

/-- The result of G8b exists and has two links. -/
lemma reduce₆ : sizes (Compound.Reduce (cut₆ A₆) P₅ Q₆) = {2} := by
  refine sizes_const (fun Z h => ?_) (Compound.reduce_total (cut₆ A₆) middle_target user_target
    joined_target.inc ((strong_links middle_target.inc P₅ 0).mp P₅_free).2.1
      ((strong_links user_target.inc Q₆ 0).mp Q₆_free).2.1)
  have c := single_tokens (cut₆ A₆) P₅_single Q₆_single h
  rw [links_half,links_half,links_half,P₅_shows.card,Q₆_shows.card] at c
  change 2 * _ + 2 * 2 = 2 * 1 + 2 * 3 at c
  omega

/-- If garbage is collected before every step, Hughes's results need not be among
those of G8b. Both proofs use every leaf of the cut formula once. -/
theorem context : sizes (EliminateEarly (cut₆ A₆) P₅ Q₆) = {3} ∧
    sizes (Compound.Reduce (cut₆ A₆) P₅ Q₆) = {2} :=
  ⟨sizes_const (fun _ h => (early₆ h).card)
    (eliminateEarly_total (cut₆ A₆) joined_target.fin P₅ Q₆),reduce₆⟩

theorem context_apart : ¬ ∃ Z, EliminateEarly (cut₆ A₆) P₅ Q₆ Z ∧
    Compound.Reduce (cut₆ A₆) P₅ Q₆ Z :=
  sizes_disjoint (by rw [context.1,context.2]; simp)

/-- Neither the two proofs nor the results with early collection need a Mix rule. -/
theorem context_mix : StrongAt P₅ 0 ∧ StrongAt Q₆ 0 ∧
    ∀ Z, EliminateEarly (cut₆ A₆) P₅ Q₆ Z → StrongAt Z 0 :=
  ⟨P₅_free,Q₆_free,fun _ => early₆_free⟩

/-! ## The example of `delay`

Over p, ¬p a proof is determined by its number of links. So the results of `delay` can
be compared with those of G8b by counting.
-/

lemma result_iso {Z Z' : Annals result}
    (e : Fintype.card (ofAnnals Z).ι = Fintype.card (ofAnnals Z').ι) :
    Z.toData.Iso Z'.toData := by
  have free (Z : Annals result) (u v) : ¬ (ofAnnals Z).C.Adj u v := by
    intro a
    obtain ⟨F,h,_⟩ := (ofAnnals Z).leaf u
    obtain ⟨_,_,rfl⟩ := result_literal _ F h
    exact ((raw_at h).mp ((ofAnnals Z).hom a)).2
  have at_ (Z : Annals result) (u) : (ofAnnals Z).loc u = (goal u.2,[]) := by
    refine Prod.ext (result_loc _ u) ?_
    obtain ⟨F,h,k⟩ := (ofAnnals Z).leaf u
    obtain ⟨_,_,rfl⟩ := result_literal _ F h
    cases p : ((ofAnnals Z).loc u).2 with
    | nil => rfl
    | cons => rw [p] at k; exact k.elim
  exact ofAnnals_iso.mp ⟨Fintype.equivOfCardEq e,fun u v => iff_of_false (free Z u v) (free Z' _ _),
    fun u => (at_ Z' _).trans (at_ Z u).symm⟩

lemma same_sizes {R R' : Annals result → Prop}
    (c : ∀ Z Z', Z.toData.Iso Z'.toData → R Z → R Z')
    (c' : ∀ Z Z', Z.toData.Iso Z'.toData → R' Z → R' Z') (h : sizes R = sizes R') (Z) :
    R Z ↔ R' Z := by
  constructor
  · intro r
    obtain ⟨Z',r',e⟩ : Fintype.card (ofAnnals Z).ι ∈ sizes R' := h ▸ ⟨Z,r,rfl⟩
    exact c' _ _ (result_iso e) r'
  · intro r
    obtain ⟨Z',r',e⟩ : Fintype.card (ofAnnals Z).ι ∈ sizes R := h ▸ ⟨Z,r,rfl⟩
    exact c _ _ (result_iso e) r'

lemma Q₅_single : Single Q₅ [1] := by
  refine single_and (n:=0) (s:=true) (k:=0) (r:=false) client_at ?_
  have e (w : Token Bool) : (Q₅.h w).z = [1] ↔ w.2 ≠ w.1 := by
    have h : (Q₅.h w).z = (two.loc w).1 := congrArg Prod.fst (two.site_loc w)
    rw [h]
    clear h
    revert w; decide
  refine (Nat.card_congr (Equiv.subtypeEquivRight e)).trans ?_
  rw [Nat.card_eq_fintype_card]
  decide

lemma result_target : Compound.Target result :=
  ⟨incomp_digits fun _ h => by obtain ⟨_,rfl⟩ := result_root h; exact ⟨_,rfl⟩,result_finite⟩

lemma client_target : Compound.Target client := by
  have live {z : Addr} (h : client z ≠ none) : z = [1] ∨ ∃ b, z = goal b := by
    by_cases n : z = [1]
    · exact .inl n
    · exact .inr (result_root (by rwa [client,ite_eq_right n] at h))
  refine ⟨incomp_digits fun z h => ?_,(Set.toFinite {[1],[2],[3]}).subset fun z h => ?_⟩
  · rcases live h with rfl|⟨_,rfl⟩ <;> exact ⟨_,rfl⟩
  · rcases live h with rfl|⟨_|_,rfl⟩
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)

lemma reduce₅ : sizes (Compound.Reduce cut₅ P₅ Q₅) = {1} := by
  refine sizes_const (fun Z h => ?_) (Compound.reduce_total cut₅ middle_target client_target
    result_target.inc ((strong_links middle_target.inc P₅ 0).mp P₅_free).2.1
      ((strong_links client_target.inc Q₅ 0).mp Q₅_free).2.1)
  have c := single_tokens cut₅ P₅_single Q₅_single h
  have q : Fintype.card (ofAnnals Q₅).ι = 2 := (ofAnnals_proof two _ two_lifts).card
  rw [links_half,links_half,links_half,P₅_shows.card,q] at c
  change 2 * _ + 2 * 2 = 2 * 1 + 2 * 2 at c
  omega

/-- In the example of `delay` early collection has exactly the results of G8b, and late
collection has none of them. -/
theorem delay_reduce :
    (∀ Z, EliminateEarly cut₅ P₅ Q₅ Z ↔ Compound.Reduce cut₅ P₅ Q₅ Z) ∧
      ¬ ∃ Z, EliminateLate cut₅ P₅ Q₅ Z ∧ Compound.Reduce cut₅ P₅ Q₅ Z := by
  have r {Γ : ASeq} (P : Annals Γ) : P.toData.Iso P.toData := ofAnnals_iso.mp (Iso.refl _)
  exact ⟨same_sizes (fun _ _ e => (eliminateEarly_congr (r _) (r _) e).mp)
    (fun _ _ e => (Compound.reduce_congr (r _) (r _) e).mp) (delay.1.trans reduce₅.symm),
      sizes_disjoint (by rw [delay.2,reduce₅]; simp)⟩

end PWS.LKStar.Hughes.Examples
