import ProofsWithoutSyntax.LKStarHughesRename

/-!
# The rewriting system

A state is a coupling with a finite set of pending cut roots. One step
reduces a cut root or deletes one couple at which skew lifting fails.
Theorems 6.3 and 6.4 say that no sequence of steps is infinite.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Image (Annals)
open Perm (Addr ASeq)

/-! ## Hughes's measure -/

/-- The number of connectives. -/
def size : Formula → ℕ
  | .lit _ _ => 0
  | .conj A B => size A + size B + 1
  | .disj A B => size A + size B + 1

/-- The number of ∧, and of ∨ below some ∧. The other ∨ are outermost. -/
def rank : Formula → ℕ
  | .lit _ _ => 0
  | .conj A B => size A + size B + 1
  | .disj A B => rank A + rank B

def cost (F : Option Formula) : ℕ := F.elim 0 rank

lemma size_dual (A : Formula) : size A.dual = size A := by
  induction A <;> simp [Formula.dual,size, *]

/-- A cut on A weighs one more than twice the connectives of A. -/
lemma rank_cut (A : Formula) : rank (conj A A.dual) = 2 * size A + 1 := by
  simp [rank,size_dual]; ring

/-! ## States -/

structure State where
  Γ : ASeq
  cuts : Finset Addr
  X : Linking Γ

namespace State

/-- Every pending root is a cut and has no other root below it. -/
structure Ok (s : State) : Prop where
  cut : ∀ c ∈ s.cuts, ∃ A, s.Γ c = some (conj A A.dual)
  clear : ∀ c ∈ s.cuts, ∀ z, s.Γ z ≠ none → c <:+ z → z = c

/-- The target without the pending cuts. -/
def rest (s : State) : ASeq := fun z => if z ∈ s.cuts then none else s.Γ z

def weight (s : State) : ℕ := ∑ c ∈ s.cuts, cost (s.Γ c)

variable {s t : State} {c z : Addr}

lemma Ok.live (o : s.Ok) (m : c ∈ s.cuts) : s.Γ c ≠ none := by
  obtain ⟨A,e⟩ := o.cut c m
  rw [e]; simp

lemma Ok.fresh (o : s.Ok) (m : c ∈ s.cuts) : Fresh s.Γ c := by
  constructor <;> by_contra n
  · have := o.clear c m _ n (List.suffix_cons _ _); simp at this
  · have := o.clear c m _ n (List.suffix_cons _ _); simp at this

/-- Pairwise incomparable roots are enough. -/
lemma ok_of_incomp (h : ∀ c ∈ s.cuts, ∃ A, s.Γ c = some (conj A A.dual))
    (inc : Perm.Incomp s.Γ) : s.Ok :=
  ⟨h,fun c m z n e => by
    obtain ⟨A,k⟩ := h c m
    exact (inc _ _ (by rw [k]; simp) n e).symm⟩

lemma rest_empty (h : s.cuts = ∅) : s.rest = s.Γ := by
  funext z; simp [rest,h]

end State

open State

/-! ## Steps -/

/-- Reduction of the cut root c. The coupling is given up to isomorphism. -/
inductive Cut (s : State) (c : Addr) (t : State) : Prop
  | orAnd (A B : Formula) (f : Fresh s.Γ c)
      (h : s.Γ c = some (conj (disj A B) (conj A.dual B.dual)))
      (out : t.Γ = split s.Γ c (conj A A.dual) (conj B B.dual))
      (cuts : t.cuts = insert (0 :: c) (insert (1 :: c) (s.cuts.erase c)))
      (iso : (s.X.reduceOr f h).Iso t.X)
  | andOr (A B : Formula) (f : Fresh s.Γ c)
      (h : s.Γ c = some (conj (conj A B) (disj A.dual B.dual)))
      (out : t.Γ = split s.Γ c (conj A A.dual) (conj B B.dual))
      (cuts : t.cuts = insert (0 :: c) (insert (1 :: c) (s.cuts.erase c)))
      (iso : (s.X.reduceAnd f h).Iso t.X)
  | literal (x : ℕ) (b side : Bool) (h : s.Γ c = some (conj (lit x b) (lit x (!b))))
      (out : t.Γ = Function.update s.Γ c none) (cuts : t.cuts = s.cuts.erase c)
      (iso : (s.X.literal h side).Iso t.X)

/-- One reduction step, at any pending cut. -/
def Reduce (s t : State) : Prop := ∃ c ∈ s.cuts, Cut s c t

/-- One garbage collection step. -/
def Collects (s t : State) : Prop :=
  t.Γ = s.Γ ∧ t.cuts = s.cuts ∧ ∃ i, s.X.Fails Set.univ i ∧ (s.X.keep {i}ᶜ).Iso t.X

def Step (s t : State) : Prop := Reduce s t ∨ Collects s t

variable {s t : State} {c z : Addr} {A B : Formula} {Ω : ASeq}

/-- Every pending cut can be reduced next. -/
theorem progress (o : s.Ok) (m : c ∈ s.cuts) : ∃ t, Cut s c t := by
  obtain ⟨A,h⟩ := o.cut c m
  cases A with
  | lit x b => exact ⟨⟨_,_,s.X.literal h false⟩,.literal x b false h rfl rfl (Linking.Iso.refl _)⟩
  | disj A B =>
    exact ⟨⟨_,_,s.X.reduceOr (o.fresh m) h⟩,.orAnd A B (o.fresh m) h rfl rfl (Linking.Iso.refl _)⟩
  | conj A B =>
    exact ⟨⟨_,_,s.X.reduceAnd (o.fresh m) h⟩,.andOr A B (o.fresh m) h rfl rfl
      (Linking.Iso.refl _)⟩

/-- Hughes's Lemmas 6.1 and 6.2: a step keeps the coupling lax. -/
theorem Cut.lax (h : Cut s c t) (l : s.X.Lax) : t.X.Lax := by
  obtain ⟨Θ,K,Y⟩ := t
  cases h with
  | orAnd A B f h out _ iso =>
    cases out; exact iso.lax.mp (Linking.reduceOr_lax l f h)
  | andOr A B f h out _ iso =>
    cases out; exact iso.lax.mp (Linking.reduceAnd_lax l f h)
  | literal x b side h out _ iso =>
    cases out; exact iso.lax.mp (Linking.literal_lax l h side)

lemma Collects.core (h : Collects s t) : s.X.core.Iso t.X.core := by
  obtain ⟨Θ,K,Y⟩ := t
  obtain ⟨out,_,i,f,iso⟩ := h
  cases out
  refine Linking.Iso.trans (Linking.Iso.symm (Linking.keep_core fun j m => ?_)) iso.core
  rintro rfl
  exact Linking.lifts_iff.mp s.X.lifts_hub j m (f.mono (Set.subset_univ _))

theorem Collects.lax (h : Collects s t) (l : s.X.Lax) : t.X.Lax := by
  obtain ⟨e,_⟩ := h.core
  obtain ⟨i,m⟩ := l
  exact ⟨_,(e ⟨i,m⟩).property⟩

theorem Step.lax (h : Step s t) (l : s.X.Lax) : t.X.Lax :=
  h.elim (fun ⟨_,_,h⟩ => h.lax l) (fun h => h.lax l)

/-! ## Well-formed states -/

lemma compound_ok (o : s.Ok) (m : c ∈ s.cuts)
    (out : t.Γ = split s.Γ c (conj A A.dual) (conj B B.dual))
    (cuts : t.cuts = insert (0 :: c) (insert (1 :: c) (s.cuts.erase c))) :
    t.Ok ∧ t.rest = s.rest := by
  have f := o.fresh m
  have old {d} (k : d ∈ s.cuts.erase c) : d ≠ c ∧ d ∈ s.cuts ∧ d ≠ 0 :: c ∧ d ≠ 1 :: c :=
    ⟨Finset.ne_of_mem_erase k,Finset.mem_of_mem_erase k,f.off (o.live (Finset.mem_of_mem_erase k))⟩
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro d k
    rw [cuts,Finset.mem_insert,Finset.mem_insert] at k
    rw [out]
    rcases k with rfl|rfl|k
    · exact ⟨A,split_low⟩
    · exact ⟨B,split_high⟩
    · obtain ⟨a,b,e⟩ := old k
      rw [split_off a e]
      exact o.cut d b
  · intro d k z n e
    rw [cuts,Finset.mem_insert,Finset.mem_insert] at k
    rw [out] at n
    have up {a : ℕ} (e : a :: c <:+ z) (n : s.Γ z ≠ none) : z = c :=
      o.clear c m z n ((List.suffix_cons a c).trans e)
    have side {a b : ℕ} (e : a :: c <:+ b :: c) : b :: c = a :: c :=
      (e.eq_of_length (by simp)).symm
    rcases k with rfl|rfl|k <;> rcases Linking.split_live n with rfl|rfl|⟨p,q⟩
    · rfl
    · exact side e
    · exact (p (up e q)).elim
    · exact side e
    · rfl
    · exact (p (up e q)).elim
    · obtain ⟨a,b,u,v⟩ := old k
      rcases List.suffix_cons_iff.mp e with r|r
      · exact (u r).elim
      · exact (a (o.clear d b c (o.live m) r).symm).elim
    · obtain ⟨a,b,u,v⟩ := old k
      rcases List.suffix_cons_iff.mp e with r|r
      · exact (v r).elim
      · exact (a (o.clear d b c (o.live m) r).symm).elim
    · exact o.clear d (old k).2.1 z q e
  · funext z
    unfold rest
    rw [cuts,out]
    by_cases a : z = c
    · subst a; simp [m]
    by_cases b : z = 0 :: c
    · subst b; simp [f.low]
    by_cases d : z = 1 :: c
    · subst d; simp [f.high]
    simp [a,b,d,split]

lemma literal_ok (o : s.Ok) (m : c ∈ s.cuts) (out : t.Γ = Function.update s.Γ c none)
    (cuts : t.cuts = s.cuts.erase c) : t.Ok ∧ t.rest = s.rest := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro d k
    rw [cuts,Finset.mem_erase] at k
    rw [out,Function.update_of_ne k.1]
    exact o.cut d k.2
  · intro d k z n e
    rw [cuts,Finset.mem_erase] at k
    rw [out] at n
    by_cases a : z = c
    · subst a; simp at n
    · rw [Function.update_of_ne a] at n
      exact o.clear d k.2 z n e
  · funext z
    unfold rest
    rw [cuts,out]
    by_cases a : z = c
    · subst a; simp [m]
    · simp [a]

theorem Cut.ok (h : Cut s c t) (o : s.Ok) (m : c ∈ s.cuts) : t.Ok ∧ t.rest = s.rest := by
  cases h with
  | orAnd A B f h out cuts _ => exact compound_ok o m out cuts
  | andOr A B f h out cuts _ => exact compound_ok o m out cuts
  | literal x b side h out cuts _ => exact literal_ok o m out cuts

theorem Collects.ok (h : Collects s t) (o : s.Ok) : t.Ok ∧ t.rest = s.rest := by
  obtain ⟨Θ,K,Y⟩ := t
  obtain ⟨out,cuts,_⟩ := h
  cases out
  cases cuts
  exact ⟨⟨o.cut,o.clear⟩,rfl⟩

/-- A step keeps states well formed and never touches the other roots. -/
theorem Step.ok (h : Step s t) (o : s.Ok) : t.Ok ∧ t.rest = s.rest :=
  h.elim (fun ⟨_,m,h⟩ => h.ok o m) (fun h => h.ok o)

/-! ## Termination -/

lemma compound_weight (o : s.Ok) (m : c ∈ s.cuts) (h : cost (s.Γ c) = 2 * size A + 2 * size B + 3)
    (out : t.Γ = split s.Γ c (conj A A.dual) (conj B B.dual))
    (cuts : t.cuts = insert (0 :: c) (insert (1 :: c) (s.cuts.erase c))) :
    t.weight + 1 = s.weight := by
  have f := o.fresh m
  have old {d} (k : d ∈ s.cuts.erase c) : d ≠ c ∧ d ≠ 0 :: c ∧ d ≠ 1 :: c :=
    ⟨Finset.ne_of_mem_erase k,f.off (o.live (Finset.mem_of_mem_erase k))⟩
  have a : (0 :: c) ∉ insert (1 :: c) (s.cuts.erase c) := by
    intro k
    rcases Finset.mem_insert.mp k with e|k
    · simp at e
    · exact (old k).2.1 rfl
  have b : (1 :: c) ∉ s.cuts.erase c := fun k => (old k).2.2 rfl
  have same : ∑ d ∈ s.cuts.erase c, cost (t.Γ d) = ∑ d ∈ s.cuts.erase c, cost (s.Γ d) := by
    refine Finset.sum_congr rfl fun d k => ?_
    rw [out,split_off (old k).1 (old k).2]
  have low : cost (t.Γ (0 :: c)) = 2 * size A + 1 := by rw [out,split_low]; exact rank_cut A
  have high : cost (t.Γ (1 :: c)) = 2 * size B + 1 := by rw [out,split_high]; exact rank_cut B
  have whole := Finset.add_sum_erase s.cuts (fun d => cost (s.Γ d)) m
  unfold weight
  rw [cuts,Finset.sum_insert a,Finset.sum_insert b,same,low,high,← whole,h]
  ring

/-- Every reduction step lowers Hughes's number by exactly one. -/
theorem Cut.weight (h : Cut s c t) (o : s.Ok) (m : c ∈ s.cuts) : t.weight + 1 = s.weight := by
  cases h with
  | orAnd A B f h out cuts _ =>
    refine compound_weight o m ?_ out cuts
    rw [h]; simp [cost,rank,size,size_dual]; ring
  | andOr A B f h out cuts _ =>
    refine compound_weight o m ?_ out cuts
    rw [h]; simp [cost,rank,size,size_dual]; ring
  | literal x b side h out cuts _ =>
    have whole := Finset.add_sum_erase s.cuts (fun d => cost (s.Γ d)) m
    have same : ∑ d ∈ s.cuts.erase c, cost (t.Γ d) = ∑ d ∈ s.cuts.erase c, cost (s.Γ d) := by
      refine Finset.sum_congr rfl fun d k => ?_
      rw [out,Function.update_of_ne (Finset.ne_of_mem_erase k)]
    unfold State.weight
    rw [cuts,same,← whole,h]
    simp [cost,rank,size]; ring

/-- A collection step keeps the weight and removes one couple. -/
theorem Collects.count (h : Collects s t) :
    t.weight = s.weight ∧ Nat.card t.X.ι + 1 = Nat.card s.X.ι := by
  obtain ⟨Θ,K,Y⟩ := t
  obtain ⟨out,cuts,i,_,iso⟩ := h
  cases out
  cases cuts
  refine ⟨rfl,?_⟩
  obtain ⟨e,_⟩ := iso
  rw [← Nat.card_congr e]
  change Nat.card ({i}ᶜ : Set s.X.ι) + 1 = _
  have := Set.ncard_add_ncard_compl ({i} : Set s.X.ι)
  rw [Set.ncard_singleton] at this
  rw [Nat.card_coe_set_eq]
  omega

/-- Theorem 6.3: reduction terminates. -/
theorem reduction_terminates : WellFounded fun t s : State => s.Ok ∧ Reduce s t := by
  refine Subrelation.wf (r:=InvImage (· < ·) State.weight) ?_ (InvImage.wf _ Nat.lt_wfRel.wf)
  rintro t s ⟨o,c,m,h⟩
  have := h.weight o m
  change t.weight < s.weight
  omega

/-- Theorem 6.4: reduction terminates with garbage collection interleaved
arbitrarily. -/
theorem terminates : WellFounded fun t s : State => s.Ok ∧ Step s t := by
  refine Subrelation.wf (r:=InvImage (Prod.Lex (· < ·) (· < ·))
    fun s : State => (s.weight,Nat.card s.X.ι)) ?_
    (InvImage.wf _ (Nat.lt_wfRel.wf.prod_lex Nat.lt_wfRel.wf))
  rintro t s ⟨o,⟨c,m,h⟩|h⟩
  · refine Prod.Lex.left _ _ ?_
    have := h.weight o m
    omega
  · obtain ⟨a,b⟩ := h.count
    change Prod.Lex _ _ (t.weight,Nat.card t.X.ι) _
    rw [a]
    exact Prod.Lex.right _ (by omega)

/-! ## Normal forms -/

/-- Every sequence of steps in any order. -/
abbrev Run : State → State → Prop := Relation.ReflTransGen Step

/-- No cut is pending and every couple lifts. -/
def Final (s : State) : Prop := s.cuts = ∅ ∧ s.X.Lifts Set.univ

theorem normal_iff (o : s.Ok) : (∀ t, ¬ Step s t) ↔ Final s := by
  constructor
  · intro h
    have none : s.cuts = ∅ := by
      by_contra n
      obtain ⟨c,m⟩ := Finset.nonempty_iff_ne_empty.mpr n
      obtain ⟨t,k⟩ := progress o m
      exact h t (.inl ⟨c,m,k⟩)
    refine ⟨none,Linking.lifts_iff.mpr fun i _ f => ?_⟩
    exact h ⟨s.Γ,s.cuts,s.X.keep {i}ᶜ⟩ (.inr ⟨rfl,rfl,i,f,Linking.Iso.refl _⟩)
  · rintro ⟨a,b⟩ t (⟨c,m,_⟩|⟨_,_,i,f,_⟩)
    · rw [a] at m; exact absurd m (Finset.notMem_empty c)
    · exact Linking.lifts_iff.mp b i (Set.mem_univ i) f

theorem Run.sound (r : Run s t) (o : s.Ok) (l : s.X.Lax) :
    t.Ok ∧ t.rest = s.rest ∧ t.X.Lax := by
  induction r with
  | refl => exact ⟨o,rfl,l⟩
  | tail _ h ih =>
    obtain ⟨a,b,d⟩ := ih
    obtain ⟨a',b'⟩ := h.ok a
    exact ⟨a',b'.trans b,h.lax d⟩

/-- Z is a normal form of s. -/
def Outcome (s : State) (Z : Annals Ω) : Prop :=
  ∃ t, Run s t ∧ Final t ∧ t.X.Iso (ofAnnals Z)

/-- A maximal run from a lax combinatorial proof ends with an Annals proof
over the target without the cuts. -/
theorem maximal_run (o : s.Ok) (l : s.X.Lax) (e : s.rest = Ω) (r : Run s t)
    (stop : ∀ u, ¬ Step t u) : ∃ Z : Annals Ω, t.X.Iso (ofAnnals Z) ∧ Outcome s Z := by
  obtain ⟨a,b,d⟩ := r.sound o l
  have k := (normal_iff a).mp stop
  obtain rfl : t.Γ = Ω := (rest_empty k.1).symm.trans (b.trans e)
  obtain ⟨i,_⟩ := d
  have w := Linking.Iso.symm (ofAnnals_proof t.X ⟨i⟩ k.2)
  exact ⟨t.X.proof ⟨i⟩ k.2,w,t,r,k,w⟩

/-- Every run extends to a maximal one. -/
theorem run_extends (o : s.Ok) : ∃ t, Run s t ∧ Final t := by
  induction s using terminates.induction with
  | _ s ih =>
  by_cases h : ∀ t, ¬ Step s t
  · exact ⟨s,.refl,(normal_iff o).mp h⟩
  · push Not at h
    obtain ⟨t,h⟩ := h
    obtain ⟨u,r,f⟩ := ih t ⟨o,h⟩ (h.ok o).1
    exact ⟨u,.head h r,f⟩

/-- Every lax combinatorial proof with cuts has a normal form. -/
theorem normalizes (o : s.Ok) (l : s.X.Lax) (e : s.rest = Ω) : ∃ Z : Annals Ω, Outcome s Z := by
  obtain ⟨t,r,f⟩ := run_extends o
  obtain ⟨Z,_,h⟩ := maximal_run o l e r ((normal_iff (r.sound o l).1).mpr f)
  exact ⟨Z,h⟩

/-! ## Collecting only at the end -/

/-- Garbage collection alone takes any state to its hub. -/
theorem collect_run (s : State) : ∃ t, Relation.ReflTransGen Collects s t ∧ t.Γ = s.Γ ∧
    t.cuts = s.cuts ∧ t.X.Lifts Set.univ ∧ s.X.core.Iso t.X := by
  have go (n : ℕ) : ∀ s : State, Nat.card s.X.ι = n → ∃ t, Relation.ReflTransGen Collects s t ∧
      t.Γ = s.Γ ∧ t.cuts = s.cuts ∧ t.X.Lifts Set.univ ∧ s.X.core.Iso t.X := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro s e
    by_cases h : s.X.Lifts Set.univ
    · exact ⟨s,.refl,rfl,rfl,h,Linking.core_self h⟩
    · rw [Linking.lifts_iff] at h
      push Not at h
      obtain ⟨i,_,f⟩ := h
      have k : Collects s ⟨s.Γ,s.cuts,s.X.keep {i}ᶜ⟩ := ⟨rfl,rfl,i,f,Linking.Iso.refl _⟩
      have less : Nat.card (s.X.keep {i}ᶜ).ι < n := e ▸ Nat.lt_of_succ_le k.count.2.le
      obtain ⟨t,r,a,b,d,g⟩ := ih _ less ⟨s.Γ,s.cuts,s.X.keep {i}ᶜ⟩ rfl
      exact ⟨t,.head k r,a,b,d,Linking.Iso.trans k.core g⟩
  exact go _ s rfl

/-- Reduce all cuts first and take the hub at the end. -/
def Late (s : State) (Z : Annals Ω) : Prop :=
  ∃ t, Relation.ReflTransGen Reduce s t ∧ t.cuts = ∅ ∧ t.X.core.Iso (ofAnnals Z)

theorem Late.outcome {Z : Annals Ω} (h : Late s Z) : Outcome s Z := by
  obtain ⟨t,r,e,i⟩ := h
  obtain ⟨u,k,_,b,l,j⟩ := collect_run t
  refine ⟨u,.trans (Relation.ReflTransGen.mono (p:=Step) (fun _ _ => Or.inl) _ _ r)
    (Relation.ReflTransGen.mono (p:=Step) (fun _ _ => Or.inr) _ _ k),⟨b.trans e,l⟩,?_⟩
  exact Linking.Iso.trans (Linking.Iso.symm j) i

end PWS.LKStar.Hughes
