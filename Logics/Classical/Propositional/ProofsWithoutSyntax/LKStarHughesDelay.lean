import ProofsWithoutSyntax.LKStarHughesTable
import ProofsWithoutSyntax.LKStarHughesExamples

/-!
# Garbage at a compound cut

The cut formula is p ∨ ¬p. The left proof is its axiom, and the right proof
derives p and ¬p from it. There is no Mix, and every leaf of the cut formula is
used exactly once on both sides. Collecting garbage before every step leaves
one link. Collecting only at the end leaves two parallel links in every order, and
then every result needs a Mix.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes.Examples

open PWS.LKStar.Formula
open Perm (Addr ASeq)
open Image (Annals)
open Linking
open Graph (litLabel)

/-! ## The two proofs -/

/-- The place of the literal of sign b in the conclusion. -/
def goal (b : Bool) : Addr := [if b then 3 else 2]

/-- p ∨ ¬p -/
def middle : ASeq := fun z => if z = [0] then some (disj (lit 0 false) (lit 0 true)) else none

/-- p, ¬p -/
def result : ASeq := fun z =>
  if z = [2] then some (lit 0 false) else if z = [3] then some (lit 0 true) else none

/-- ¬p ∧ p, p, ¬p -/
def client : ASeq := fun z => if z = [1] then some (conj (lit 0 true) (lit 0 false)) else result z

lemma middle_at : middle [0] = some (disj (lit 0 false) (lit 0 true)) := by simp [middle]

lemma result_at (b : Bool) : result (goal b) = some (lit 0 b) := by
  cases b <;> simp [result,goal]

lemma client_at : client [1] = some (conj (lit 0 true) (lit 0 false)) := by simp [client]

lemma client_goal (b : Bool) : client (goal b) = some (lit 0 b) := by
  cases b <;> simp [client,result,goal]

lemma nice_of_free {κ : Type} {C : SimpleGraph (Token κ)}
    (h : ∀ k, ∃ b, ∀ v, ¬ C.Adj (k,b) v) : IsNice C (wireColour κ) := by
  refine ⟨fun u => ?_,fun U all m => ?_⟩
  · rw [wire_class,Set.ncard_pair (by simp)]
  · obtain ⟨⟨u,a⟩,m⟩ := m
    obtain ⟨b,n⟩ := h u.1
    obtain ⟨_,⟨_,e⟩,_⟩ := m (u.1,b) ((all u a).2 (show u.1 = (u.1,b).1 from rfl))
    exact n _ e

/-- One link between the two leaves of the cut formula. -/
def one : Linking middle where
  ι := Unit
  C := ⊥
  loc := fun u => ([0],[u.2])
  name := fun _ => 0
  leaf := fun u => ⟨_,middle_at,by rcases u with ⟨_,_|_⟩ <;> rfl⟩
  hom := False.elim
  p4 := fun _ _ _ _ h => h.1
  col := fun _ _ _ h => h
  nice := nice_of_free fun _ => ⟨false,fun _ h => h⟩

/-- Link e joins the conjunct e of the cut formula to the literal of sign e, and
the ends in the cut formula are adjacent. -/
def two : Linking client where
  ι := Bool
  C := ⟨fun u v => u.1 ≠ u.2 ∧ v.1 ≠ v.2 ∧ u.1 ≠ v.1,
    ⟨fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩⟩,⟨fun _ h => h.2.2 rfl⟩⟩
  loc := fun u => if u.2 = u.1 then (goal u.1,[]) else ([1],[u.1])
  name := fun _ => 0
  leaf := by
    rintro ⟨_|_,_|_⟩
    · exact ⟨_,client_goal false,rfl⟩
    · exact ⟨_,client_at,rfl⟩
    · exact ⟨_,client_at,rfl⟩
    · exact ⟨_,client_goal true,rfl⟩
  hom := by
    rintro ⟨u,a⟩ ⟨v,b⟩ ⟨h,k,n⟩
    change u ≠ a at h; change v ≠ b at k; change u ≠ v at n
    rw [ite_eq_right (Ne.symm h),ite_eq_right (Ne.symm k)]
    refine (raw_at (l:=([1],[u])) client_at).mpr ⟨rfl,?_⟩
    cases u <;> cases v <;> first | exact (n rfl).elim | exact ⟨⟨_,rfl⟩,_,rfl⟩
  p4 := by
    rintro ⟨u,a⟩ ⟨v,b⟩ ⟨w,c⟩ ⟨z,d⟩ ⟨h,k,m,_,n,_⟩
    refine n ⟨h.1,m.2.1,fun e => ?_⟩
    have x := h.2.2; have y := k.2.2; have t := m.2.2
    cases u <;> cases v <;> cases w <;> cases z <;> simp_all
  col := fun u v h m => m.2.2 h
  nice := nice_of_free fun k => ⟨k,fun _ h => h.1 rfl⟩

lemma one_lifts : one.Lifts Set.univ := by
  rintro ⟨_,b⟩ _ ⟨z,q⟩ r
  have h := ((raw_at (l:=([0],[b])) middle_at).mp r).2
  cases b <;> rcases q with _|⟨_|_,q⟩ <;> exact h.elim

lemma result_literal (z : Addr) (F : Formula) (h : result z = some F) : ∃ x s, F = lit x s := by
  unfold result at h
  split_ifs at h <;> cases h <;> exact ⟨_,_,rfl⟩

lemma client_plain : Plain client {[1]} := by
  refine ⟨fun z m => ⟨0,true,?_⟩,fun z n F e => result_literal z F ?_⟩
  · rw [Finset.mem_singleton.mp m]; exact client_at
  · rw [Finset.mem_singleton] at n
    rwa [client,ite_eq_right n] at e

lemma two_lifts : two.Lifts Set.univ := by
  refine lifts_iff.mpr fun e _ f => ?_
  obtain ⟨b,m,n⟩ := (two.fails_plain client_plain e).mp f
  have m := Finset.mem_singleton.mp m
  by_cases h : b = e
  · rw [show two.loc (e,b) = (goal e,[]) from ite_eq_left h] at m
    cases e <;> cases m
  · exact n (!e,e) ⟨Ne.symm h,by cases e <;> simp,by cases e <;> simp⟩

/-- The axiom of the cut formula. -/
def P₅ : Annals middle := one.proof ⟨()⟩ one_lifts

/-- The proof that uses the cut formula. -/
def Q₅ : Annals client := two.proof ⟨false⟩ two_lifts

lemma cut₅ : Compound.Frame middle client result [0] [1] (disj (lit 0 false) (lit 0 true)) where
  first := middle_at
  second := client_at
  left := fun {z} n h => (h (ite_eq_right n)).elim
  right := fun {z} n _ => (ite_eq_right n).symm
  apart := fun {z} n h => (h (ite_eq_right n)).elim
  cover := fun {z} h => .inr <| by
    have n : z ≠ [1] := by rintro rfl; exact h rfl
    exact ⟨n,by rwa [client,ite_eq_right n]⟩

lemma clear₅ : Clear result [4] := by
  intro z h e
  unfold result at h
  split_ifs at h with a b
  · subst a; exact absurd e (by decide)
  · subst b; exact absurd e (by decide)
  · exact h rfl

/-! ## The tables of a run -/

abbrev Num := Unit ⊕ Bool

/-- The encoding: the link of P₅ and the two links of Q₅. -/
def T₀ : Table Num where
  loc
    | (.inl _,b) => ([4],[false,b])
    | (.inr e,b) => if b = e then (goal e,[]) else ([4],[true,e])
  adj
    | (.inl _,_),(.inl _,_) => false
    | (.inl _,_),(.inr e,b) => b != e
    | (.inr e,b),(.inl _,_) => b != e
    | (.inr e,b),(.inr e',b') => e != b && e' != b' && e != e'

/-- Every link goes to one part. -/
def parts (k : Num) : Num × Option Bool := (k,k.elim (fun _ => none) some)

/-- After the compound step. The cuts are p ⩓ ¬p and ¬p ⩓ p. -/
def T₁ : Table Num := (T₀.compound [4]).pick parts

/-- After the step at the cut e: a link none across the other cut, and two
copies of the link !e. The copy some true has lost its edge. -/
def turn (e side : Bool) : Option Bool → Num ⊕ Num × Num
  | none => bif side then .inr (.inr e,.inl ()) else .inr (.inl (),.inr e)
  | some b => if b = side then .inl (.inr !e) else .inr (bif side then .inr e else .inl (),.inr !e)

def T₂ (e side : Bool) : Table (Option Bool) := (T₁.literal (child [4] e)).pick (turn e side)

/-- The same without garbage. -/
def T₃ (e side : Bool) : Table Bool := (T₂ e side).pick fun b => if b then some false else none

lemma parts_all : ∀ q, T₀.Part [4] false q ↔ ∃ m, parts m = q := by decide

lemma turn_injective : ∀ e side, Function.Injective (turn e side) := by decide

lemma turn_all : ∀ e side q, T₁.Slot (child [4] e) (cond side (!e) e) q ↔
    ∃ m, turn e side m = q := by decide

lemma T₂_card : ∀ e side side' : Bool, Fintype.card
    {q // (T₂ e side).Slot (child [4] !e) (cond side' (!!e) (!e)) q} = 2 := by decide

lemma T₃_card : ∀ e side side' : Bool, Fintype.card
    {q // (T₃ e side).Slot (child [4] !e) (cond side' (!!e) (!e)) q} = 1 := by decide

lemma T₁_edges : ∀ k b, (T₁.loc (k,b)).1 = child [4] false ∨ (T₁.loc (k,b)).1 = child [4] true →
    ∃ v, T₁.adj (k,b) v = true := by decide

lemma T₂_edges : ∀ e side k, (∃ b, ((T₂ e side).loc (k,b)).1 = child [4] !e ∧
    ∀ v, (T₂ e side).adj (k,b) v = false) ↔ k = some true := by decide

lemma T₃_edges : ∀ e side k, ¬ ∃ b, ((T₃ e side).loc (k,b)).1 = child [4] !e ∧
    ∀ v, (T₃ e side).adj (k,b) v = false := by decide

/-! ## All runs -/

variable {S S' : State} {κ : Type}

lemma start_shows : ((ofAnnals P₅).encode (ofAnnals Q₅) cut₅ clear₅).Shows T₀ := by
  refine Shows.iso ?_ (conjoin_congr _ _ (ofAnnals_proof one _ one_lifts).symm
    (ofAnnals_proof two _ two_lifts).symm)
  refine ⟨Equiv.refl _,?_,?_⟩
  · rintro ⟨_|u,a⟩ ⟨_|v,b⟩
    · exact iff_of_false (fun h => h) Bool.false_ne_true
    · refine (and_iff_right rfl).trans ?_
      change (two.loc (v,b)).1 = [1] ↔ (b != v) = true
      cases v <;> cases b <;> simp [two,goal]
    · refine (and_iff_right rfl).trans ?_
      change (two.loc (u,a)).1 = [1] ↔ (a != u) = true
      cases u <;> cases a <;> simp [two,goal]
    · change (u ≠ a ∧ v ≠ b ∧ u ≠ v) ↔ (u != a && v != b && u != v) = true
      cases u <;> cases a <;> cases v <;> cases b <;> simp
  · rintro ⟨_|u,a⟩
    · exact plant_at [0] [4] false [a]
    · change plant [1] [4] true (two.loc (u,a)) = _
      by_cases h : a = u
      · rw [show two.loc (u,a) = (goal u,[]) from ite_eq_left h,
          plant_off (by cases u <;> decide)]
        exact (ite_eq_left h).symm
      · rw [show two.loc (u,a) = ([1],[u]) from ite_eq_right h,plant_at]
        exact (ite_eq_right h).symm

/-- The state after the compound step. -/
structure Split (S : State) : Prop where
  cuts : S.cuts = {child [4] false,child [4] true}
  root : ∀ b, S.Γ (child [4] b) = some (conj (lit 0 b) (lit 0 !b))
  table : S.X.Shows T₁

/-- The state after the literal step at the cut e. -/
structure Turned (e : Bool) (T : Table κ) (S : State) : Prop where
  cuts : S.cuts = {child [4] !e}
  root : S.Γ (child [4] !e) = some (conj (lit 0 !e) (lit 0 !!e))
  table : S.X.Shows T

lemma child_ne (e : Bool) : child [4] e ≠ child [4] !e := by cases e <;> decide

lemma step₁ (h : S.X.Shows T₀) (m : S.cuts = {[4]})
    (k : S.Γ [4] = some (conj (disj (lit 0 false) (lit 0 true)) (conj (lit 0 true) (lit 0 false))))
    (r : Reduce S S') : Split S' := by
  obtain ⟨c,n,r⟩ := r
  obtain rfl : c = [4] := by rw [m] at n; exact Finset.mem_singleton.mp n
  obtain ⟨a,b,d⟩ := r.shows_or (A:=lit 0 false) (B:=lit 0 true) h k
    (fun _ _ e => congrArg Prod.fst e) parts_all
  refine ⟨?_,fun b => ?_,d⟩
  · rw [b,m]; rfl
  · rw [a]; cases b
    · exact split_low
    · exact split_high

lemma step₂ (h : Split S) (r : Reduce S S') : ∃ e side, Turned e (T₂ e side) S' := by
  obtain ⟨c,n,r⟩ := r
  obtain ⟨e,rfl⟩ : ∃ e, c = child [4] e := by
    rw [h.cuts,Finset.mem_insert,Finset.mem_singleton] at n
    exact n.elim (fun e => ⟨_,e⟩) fun e => ⟨_,e⟩
  obtain ⟨a,b,side,d⟩ := r.shows_literal h.table (h.root e)
  refine ⟨e,side,?_,?_,d (turn_injective e side) (turn_all e side)⟩
  · rw [b,h.cuts]; cases e <;> rfl
  · rw [a,Function.update_of_ne (child_ne e).symm]; exact h.root _

lemma step₃ [DecidableEq κ] [Fintype κ] {e : Bool} {T : Table κ} {n : ℕ} (h : Turned e T S)
    (all : ∀ side : Bool, Fintype.card
      {q // T.Slot (child [4] !e) (cond side (!!e) (!e)) q} = n)
    (r : Reduce S S') : S'.cuts = ∅ ∧ Fintype.card S'.X.ι = n := by
  obtain ⟨c,m,r⟩ := r
  obtain rfl : c = child [4] !e := by rw [h.cuts] at m; exact Finset.mem_singleton.mp m
  obtain ⟨_,b,side,d⟩ := r.shows_literal h.table h.root
  refine ⟨by rw [b,h.cuts]; simp,?_⟩
  have e := d Subtype.val_injective fun q => ⟨fun k => ⟨⟨q,k⟩,rfl⟩,fun ⟨m,k⟩ => k ▸ m.property⟩
  exact e.card.trans (all side)

/-- Without pending cuts all roots are literals, and nothing is garbage. -/
lemma plain_end (rest : S.rest = result) {K : Finset Addr} (m : S.cuts = K)
    (cut : ∀ c ∈ K, ∃ x s, S.Γ c = some (conj (lit x s) (lit x (!s)))) : Plain S.Γ K := by
  refine ⟨cut,fun z n F e => result_literal z F ?_⟩
  rw [← rest]
  exact (ite_eq_right (m ▸ n)).trans e

lemma clean_end (rest : S.rest = result) (m : S.cuts = ∅) : S.X.Lifts Set.univ :=
  lifts_iff.mpr fun i _ f => by
    obtain ⟨_,n,_⟩ := (S.X.fails_plain (plain_end rest m (fun _ n => by simp at n)) i).mp f
    simp at n

/-- The state ⟨P₅ ⩓ Q₅⟩. -/
def begin₅ : State := start cut₅ clear₅ (ofAnnals P₅) (ofAnnals Q₅)

lemma P₅_meets : Meets P₅ [0] := (ofAnnals_reaches P₅ [0]).mp
  ((ofAnnals_proof one _ one_lifts).reaches.mpr ⟨((),false),trivial,rfl⟩)

lemma Q₅_meets : Meets Q₅ [1] := (ofAnnals_reaches Q₅ [1]).mp
  ((ofAnnals_proof two _ two_lifts).reaches.mpr ⟨(false,true),trivial,rfl⟩)

lemma begin_clean : begin₅.X.Lifts Set.univ := by
  obtain ⟨W,e⟩ := (encoding_proof (f:=cut₅) clear₅ P₅ Q₅).mpr (iff_of_true P₅_meets Q₅_meets)
  exact e.lifts.mp (ofAnnals_lifts W)

lemma begin_root : begin₅.Γ [4] = some (conj (disj (lit 0 false) (lit 0 true))
    (conj (lit 0 true) (lit 0 false))) :=
  cut_at (Ω:=result) (c:=[4]) (A:=disj (lit 0 false) (lit 0 true))

lemma begin_step (r : Reduce begin₅ S) : Split S := step₁ start_shows rfl begin_root r

lemma split_clean (rest : S.rest = result) (h : Split S) : S.X.Lifts Set.univ :=
  lifts_iff.mpr fun i _ f => by
    have p : Plain S.Γ {child [4] false,child [4] true} := plain_end rest h.cuts fun c m => by
      rw [Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with rfl|rfl
      · exact ⟨0,false,h.root false⟩
      · exact ⟨0,true,h.root true⟩
    obtain ⟨k,rfl⟩ := h.table.choose.surjective i
    obtain ⟨b,m,n⟩ := (h.table.fails p k).mp f
    rw [Finset.mem_insert,Finset.mem_singleton] at m
    obtain ⟨v,e⟩ := T₁_edges k b m
    rw [n v] at e; cases e

lemma turned_fails {e : Bool} {T : Table κ} (rest : S.rest = result) (h : Turned e T S) (k : κ) :
    S.X.Fails Set.univ (h.table.choose k) ↔
      ∃ b, (T.loc (k,b)).1 = child [4] !e ∧ ∀ v, T.adj (k,b) v = false := by
  have p : Plain S.Γ {child [4] !e} := plain_end rest h.cuts fun c m => by
    rw [Finset.mem_singleton.mp m]; exact ⟨0,!e,h.root⟩
  rw [h.table.fails p]
  simp only [Finset.mem_singleton]

/-- Garbage collection deletes the copy without an edge. -/
lemma turned_collect {e side : Bool} (rest : S.rest = result) (h : Turned e (T₂ e side) S)
    (r : Collects S S') : Turned e (T₃ e side) S' := by
  obtain ⟨out,cuts,i,f,iso⟩ := r
  obtain ⟨k,rfl⟩ := h.table.choose.surjective i
  obtain rfl := (T₂_edges e side k).mp ((turned_fails rest h k).mp f)
  refine ⟨cuts.trans h.cuts,by rw [out]; exact h.root,Shows.iso (Shows.keep h.table ?_ ?_ ?_) iso⟩
  · decide
  · intro j m
    obtain ⟨n,rfl⟩ := h.table.choose.surjective j
    rcases n with _|_|_
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩
    · exact (m rfl).elim
  · intro m q
    have := h.table.choose.injective (Set.mem_singleton_iff.mp q)
    cases m <;> cases this

lemma no_garbage (l : S.X.Lifts Set.univ) (r : Collects S S') : False :=
  let ⟨_,_,i,f,_⟩ := r
  lifts_iff.mp l i trivial f

lemma late_runs (r : Relation.ReflTransGen Reduce begin₅ S) : S = begin₅ ∨ Split S ∨
    (∃ e side, Turned e (T₂ e side) S) ∨ S.cuts = ∅ ∧ Fintype.card S.X.ι = 2 := by
  induction r with
  | refl => exact .inl rfl
  | tail _ r ih =>
    rcases ih with rfl|h|⟨e,side,h⟩|h
    · exact .inr (.inl (begin_step r))
    · exact .inr (.inr (.inl (step₂ h r)))
    · exact .inr (.inr (.inr (step₃ h (T₂_card e side) r)))
    · obtain ⟨c,m,_⟩ := r
      rw [h.1] at m; simp at m

lemma early_runs (r : Relation.ReflTransGen Eager begin₅ S) : S.Ok ∧ S.rest = result ∧
    (S = begin₅ ∨ Split S ∨ (∃ e side, Turned e (T₂ e side) S) ∨
      (∃ e side, Turned e (T₃ e side) S) ∨ S.cuts = ∅ ∧ Fintype.card S.X.ι = 1) := by
  induction r with
  | refl => exact ⟨start_ok clear₅,start_rest clear₅,.inl rfl⟩
  | tail _ r ih =>
    obtain ⟨o,rest,ih⟩ := ih
    have p := Step.ok r.step o
    refine ⟨p.1,p.2.trans rest,?_⟩
    rcases ih with rfl|h|⟨e,side,h⟩|⟨e,side,h⟩|h
    · rcases r with r|⟨_,r⟩
      · exact (no_garbage begin_clean r).elim
      · exact .inr (.inl (begin_step r))
    · rcases r with r|⟨_,r⟩
      · exact (no_garbage (split_clean rest h) r).elim
      · exact .inr (.inr (.inl (step₂ h r)))
    · rcases r with r|⟨l,_⟩
      · exact .inr (.inr (.inr (.inl ⟨e,side,turned_collect rest h r⟩)))
      · exact (lifts_iff.mp l _ trivial ((turned_fails rest h (some true)).mpr
          ((T₂_edges e side _).mpr rfl))).elim
    · rcases r with r|⟨_,r⟩
      · obtain ⟨_,_,i,f,_⟩ := r
        obtain ⟨k,rfl⟩ := h.table.choose.surjective i
        exact (T₃_edges e side k ((turned_fails rest h k).mp f)).elim
      · exact .inr (.inr (.inr (.inr (step₃ h (T₃_card e side) r))))
    · rcases r with r|⟨_,c,m,_⟩
      · exact (no_garbage (clean_end rest h.1) r).elim
      · rw [h.1] at m; simp at m

lemma sizes_const {Ω : ASeq} {R : Annals Ω → Prop} {n : ℕ}
    (h : ∀ Z, R Z → Fintype.card (ofAnnals Z).ι = n) (e : ∃ Z, R Z) : sizes R = {n} := by
  ext m
  constructor
  · rintro ⟨Z,r,rfl⟩; exact h Z r
  · rintro rfl
    obtain ⟨Z,r⟩ := e
    exact ⟨Z,r,h Z r⟩

lemma result_finite : (Image.rootsOf result).Finite :=
  (Set.toFinite {[2],[3]}).subset fun z h => by
    change result z ≠ none at h
    unfold result at h
    split_ifs at h with a b
    · exact .inl a
    · exact .inr b
    · exact (h rfl).elim

/-- The time of collection matters at a compound cut, for proofs without Mix
that use every leaf of the cut formula once. No result is shared. -/
theorem delay : sizes (EliminateEarly cut₅ P₅ Q₅) = {1} ∧
    sizes (EliminateLate cut₅ P₅ Q₅) = {2} := by
  constructor
  · refine sizes_const (fun Z h => ?_) (eliminateEarly_total cut₅ result_finite P₅ Q₅)
    obtain ⟨t,r,⟨m,l⟩,i⟩ := (eliminateEarly_iff clear₅).mp h
    obtain ⟨_,_,k⟩ := early_runs r
    refine i.card.symm.trans ?_
    rcases k with rfl|k|⟨_,_,k⟩|⟨_,_,k⟩|k
    · exact absurd m (Finset.singleton_ne_empty _)
    · rw [k.cuts] at m; simp at m
    · rw [k.cuts] at m; simp at m
    · rw [k.cuts] at m; simp at m
    · exact k.2
  · refine sizes_const (fun Z h => ?_) (eliminateLate_total cut₅ result_finite P₅ Q₅)
    obtain ⟨t,r,m,i⟩ := (eliminateLate_iff clear₅).mp h
    have rest := (Run.sound (Relation.ReflTransGen.mono (p:=Step) (fun _ _ => Or.inl) _ _ r)
      (start_ok clear₅) (start_lax clear₅ P₅ Q₅)).2.1.trans (start_rest clear₅)
    refine i.card.symm.trans ((core_self (clean_end rest m)).card.trans ?_)
    rcases late_runs r with rfl|k|⟨_,_,k⟩|k
    · exact absurd m (Finset.singleton_ne_empty _)
    · rw [k.cuts] at m; simp at m
    · rw [k.cuts] at m; simp at m
    · exact k.2

theorem delay_apart : ¬ ∃ Z, EliminateEarly cut₅ P₅ Q₅ Z ∧ EliminateLate cut₅ P₅ Q₅ Z :=
  sizes_disjoint (by rw [delay.1,delay.2]; simp)

/-! ## Mix -/

open Atomic (StrongAt)

lemma incomp_digits {Γ : ASeq} (h : ∀ z, Γ z ≠ none → ∃ n, z = [n]) : Perm.Incomp Γ := by
  intro x y a b e
  obtain ⟨n,rfl⟩ := h x a
  obtain ⟨m,rfl⟩ := h y b
  exact e.eq_of_length rfl

lemma links_half {Ω : ASeq} (Z : Annals Ω) : Nat.card Z.W = 2 * Fintype.card (ofAnnals Z).ι := by
  obtain ⟨φ,_⟩ := ofAnnals_data Z
  change Token (ofAnnals Z).ι ≃ Z.W at φ
  rw [← Nat.card_congr φ,Nat.card_prod,Nat.card_eq_fintype_card,mul_comm]
  simp

lemma strong_links {Ω : ASeq} (inc : Perm.Incomp Ω) (Z : Annals Ω) (k : ℕ) : StrongAt Z k ↔
    Image.Covers Z ∧ Image.JoinOK Z ∧ Fintype.card (ofAnnals Z).ι = 1 + Image.joins Z + k := by
  refine (Image.strong_image_mixes_iff inc Z k).trans (and_congr_right fun _ => and_congr_right
    fun _ => ?_)
  rw [links_half]
  exact ⟨fun h => Nat.eq_of_mul_eq_mul_left two_pos h,fun h => congrArg _ h⟩

lemma spot_sign {x : ℕ} {s : Bool} {p : Path} {κ : Type} {n : κ → ℕ} {i : κ} {b : Bool}
    (h : Spot (lit x s) p (litLabel n (i,b))) : b = s := by
  cases p with
  | nil => cases s <;> cases b <;> first | rfl | simp [Spot,litLabel] at h
  | cons => exact h.elim

lemma result_loc (X : Linking result) (u : Token X.ι) : (X.loc u).1 = goal u.2 := by
  obtain ⟨F,h,k⟩ := X.leaf u
  unfold result at h
  split_ifs at h with p q <;> cases h
  · rw [spot_sign k]; exact p
  · rw [spot_sign k]; exact q

lemma result_root {z : Addr} (h : result z ≠ none) : ∃ b, z = goal b := by
  unfold result at h
  split_ifs at h with p q
  · exact ⟨false,p⟩
  · exact ⟨true,q⟩
  · exact (h rfl).elim

/-- A proof of p, ¬p with n + 1 links needs exactly n Mix rules. -/
lemma result_strong (Z : Annals result) (k : ℕ) :
    StrongAt Z k ↔ Fintype.card (ofAnnals Z).ι = 1 + k := by
  have inc : Perm.Incomp result := incomp_digits fun z h => by
    obtain ⟨b,rfl⟩ := result_root h
    exact ⟨_,rfl⟩
  have none (z : Addr) (G : SimpleGraph Z.W) (P) :
      ((result z).map fun A => Image.localJoins G A P).getD 0 = 0 := by
    cases h : result z with
    | none => rfl
    | some F => obtain ⟨_,_,rfl⟩ := result_literal z F h; rfl
  have j : Image.joins Z = 0 := finsum_eq_zero_of_forall_eq_zero fun z => none z _ _
  rw [strong_links inc,j]
  refine ⟨fun h => h.2.2,fun h => ⟨fun z e => ?_,fun z F e => ?_,h⟩⟩
  · obtain ⟨b,rfl⟩ := result_root e
    obtain ⟨i⟩ := ofAnnals_live Z
    exact (ofAnnals_reaches Z _).mp ⟨(i,b),trivial,result_loc _ (i,b)⟩
  · obtain ⟨_,_,rfl⟩ := result_literal z F e; trivial

lemma P₅_free : StrongAt P₅ 0 := by
  refine (strong_links (incomp_digits fun z h => ?_) P₅ 0).mpr ⟨fun z h => ?_,fun z F h => ?_,?_⟩
  · exact ⟨0,by_contra fun n => h (ite_eq_right n)⟩
  · obtain rfl : z = [0] := by_contra fun n => h (ite_eq_right n)
    exact P₅_meets
  · obtain rfl : z = [0] := by_contra fun n => by simp [middle,n] at h
    cases middle_at.symm.trans h
    exact ⟨trivial,trivial⟩
  · have j : Image.joins P₅ = 0 := finsum_eq_zero_of_forall_eq_zero fun z => by
      by_cases n : z = [0]
      · subst n; rw [middle_at]; rfl
      · rw [show middle z = none from ite_eq_right n]; rfl
    rw [j]
    exact (ofAnnals_proof one _ one_lifts).card

lemma two_row {z : Addr} {u : Token Bool} {s : Path} :
    Image.row Q₅.h z u s ↔ two.loc u = (z,s) := by
  have e := two.site_loc u
  change (two.site u).z = z ∧ (two.site u).path = s ↔ _
  rw [← e]
  exact Prod.mk_inj.symm

lemma two_cut {u : Token Bool} {s : Path} (h : two.loc u = ([1],s)) : u.2 ≠ u.1 ∧ s = [u.1] := by
  by_cases n : u.2 = u.1
  · rw [show two.loc u = (goal u.1,[]) from ite_eq_left n] at h
    rcases u with ⟨_|_,_⟩ <;> cases h
  · rw [show two.loc u = ([1],[u.1]) from ite_eq_right n] at h
    exact ⟨n,(congrArg Prod.snd h).symm⟩

lemma two_at {u : Token Bool} (n : u.2 ≠ u.1) : two.loc u = ([1],[u.1]) := ite_eq_right n

lemma two_join : Image.Join Q₅.C (Image.row Q₅.h [1]) := by
  constructor
  · rintro b (u : Token Bool) ⟨s,m⟩
    obtain ⟨n,e⟩ := two_cut (two_row.mp m)
    have : b = u.1 := (List.cons.inj e).1
    subst this
    have n' : (!(!u.1)) ≠ (!u.1) := by simp
    exact ⟨(!u.1,!(!u.1)),⟨[],two_row.mpr (two_at n')⟩,n.symm,n'.symm,by simp⟩
  · rintro (u : Token Bool) ⟨s,m⟩ (v : Token Bool) ⟨t,k⟩ _
    obtain ⟨n,e⟩ := two_cut (two_row.mp m)
    obtain ⟨n',e'⟩ := two_cut (two_row.mp k)
    refine ⟨n.symm,n'.symm,fun q => ?_⟩
    rw [← (List.cons.inj e).1,← (List.cons.inj e').1] at q
    cases q

lemma client_root {z : Addr} (h : client z ≠ none) : z = [1] ∨ ∃ b, z = goal b := by
  by_cases n : z = [1]
  · exact .inl n
  · exact .inr (result_root (by rwa [client,ite_eq_right n] at h))

lemma Q₅_free : StrongAt Q₅ 0 := by
  refine (strong_links (incomp_digits fun z h => ?_) Q₅ 0).mpr ⟨fun z h => ?_,fun z F h => ?_,?_⟩
  · rcases client_root h with rfl|⟨_,rfl⟩ <;> exact ⟨_,rfl⟩
  · rcases client_root h with rfl|⟨b,rfl⟩
    · exact Q₅_meets
    · have e : two.loc (b,b) = (goal b,[]) := ite_eq_left rfl
      exact ⟨(b,b),(two_row.mpr e).1⟩
  · by_cases n : z = [1]
    · subst n
      cases client_at.symm.trans h
      exact ⟨two_join,trivial,trivial⟩
    · obtain ⟨_,_,rfl⟩ := client_plain.2 z (by simpa using n) F h
      trivial
  · have j : Image.joins Q₅ = 1 := by
      refine (finsum_eq_single _ [1] fun z n => ?_).trans ?_
      · cases h : client z with
        | none => rfl
        | some F =>
          obtain ⟨_,_,rfl⟩ := client_plain.2 z (by simpa using n) F h
          rfl
      · rw [client_at]
        refine Image.blocks_one ⟨(false,true),[false],two_row.mpr (two_at (by simp))⟩ ?_
        rintro (u : Token Bool) ⟨s,m⟩ (v : Token Bool) ⟨t,k⟩
        obtain ⟨n,-⟩ := two_cut (two_row.mp m)
        obtain ⟨n',-⟩ := two_cut (two_row.mp k)
        by_cases e : u.1 = v.1
        · obtain rfl : u = v := Prod.ext e (by
            rcases u with ⟨_|_,_|_⟩ <;> rcases v with ⟨_|_,_|_⟩ <;> simp_all)
          exact Image.Together.refl _ _ _
        · exact fun S c a => c ⟨s,m⟩ ⟨t,k⟩ ⟨n.symm,n'.symm,e⟩ a
    rw [j]
    exact (ofAnnals_proof two _ two_lifts).card

/-- Both inputs are Mix-free. So is every result if garbage is collected before each
step, but every result needs one Mix if garbage is collected at the end. -/
theorem delay_mix : StrongAt P₅ 0 ∧ StrongAt Q₅ 0 ∧
    (∀ Z, EliminateEarly cut₅ P₅ Q₅ Z → StrongAt Z 0) ∧
      ∀ Z, EliminateLate cut₅ P₅ Q₅ Z → StrongAt Z 1 ∧ ¬ StrongAt Z 0 := by
  have size {R : Annals result → Prop} {n : ℕ} (e : sizes R = {n}) {Z} (r : R Z) :
      Fintype.card (ofAnnals Z).ι = n := by
    have : Fintype.card (ofAnnals Z).ι ∈ sizes R := ⟨Z,r,rfl⟩
    rw [e] at this
    exact this
  refine ⟨P₅_free,Q₅_free,fun Z r => (result_strong Z 0).mpr (size delay.1 r),fun Z r => ?_⟩
  rw [result_strong,result_strong,size delay.2 r]
  exact ⟨rfl,by simp⟩

end PWS.LKStar.Hughes.Examples
