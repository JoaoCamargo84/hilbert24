import ProofsWithoutSyntax.LKStarUnitEShade

/-! G7e. Pruning after a damaged tensor, without the wires over truth.

Pruning keeps the greatest balanced set of wires away from the lost slot.
Here it is computed from the literal wires alone. A truth leaf below no
damaged tensor always survives. So the pruned rows have the same shade for
all multiplicities over truth, and blanking truth leaves outside tensors
commutes with pruning. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Compound

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val NetAt)
open Cell

variable {ι κ : Type} {A B : Formula} {S T K : Set ι} {x y z : Cell ι} {u : Token ι}

/-! ## Restriction as a function -/

def wrap {α : Type} (s : Multiset α) : Option (Expansion α) :=
  if h : s ≠ 0 then some ⟨s,h⟩ else none

def couple {α β : Type} : Option α → Option β → Option (OrTree α β)
  | none,none => none
  | some a,none => some (.left a)
  | none,some b => some (.right b)
  | some a,some b => some (.both a b)

/-- Keep the literal wires in S and the truth wires in T. A tensor copy with
an empty side is dropped. -/
def trimTree (S T : Set ι) : (A : Formula) → Tree ι A → Option (Tree ι A)
  | .lit ..,s => wrap ((Expansion.terms (α:=ι) s).filter (· ∈ S))
  | .top,s => wrap ((Expansion.terms (α:=ι) s).filter (· ∈ T))
  | .bot,s => nomatch s
  | .conj A B,s => wrap ((Expansion.terms (α:=Tree ι A × Tree ι B) s).filterMap fun t =>
      (trimTree S T A t.1).bind fun a => (trimTree S T B t.2).map fun b => (a,b))
  | .disj A _,.left a => (trimTree S T A a).map .left
  | .disj _ B,.right b => (trimTree S T B b).map .right
  | .disj A B,.both a b => couple (trimTree S T A a) (trimTree S T B b)

def ofOption (A : Formula) (r : Option (Tree ι A)) : Cell ι := r.elim (gap A) fun t => hit ⟨A,t⟩

def trim (S T : Set ι) : Cell ι → Cell ι
  | gap A => gap A
  | hit v => ofOption v.1 (trimTree S T v.1 v.2)

@[simp] lemma trim_gap (A : Formula) : trim S T (gap A) = gap A := rfl

@[simp] lemma trim_ty (S T : Set ι) (x : Cell ι) : (trim S T x).ty = x.ty := by
  rcases x with A|⟨A,s⟩
  · rfl
  · change (ofOption A _).ty = A
    cases trimTree S T A s <;> rfl

@[simp] lemma trim_par (S T : Set ι) (x y : Cell ι) :
    trim S T (par x y) = par (trim S T x) (trim S T y) := by
  rcases x with A|⟨A,s⟩ <;> rcases y with B|⟨B,t⟩
  · rfl
  · change ofOption _ ((trimTree S T B t).map _) = par (gap A) (ofOption B _)
    cases trimTree S T B t <;> rfl
  · change ofOption _ ((trimTree S T A s).map _) = par (ofOption A _) (gap B)
    cases trimTree S T A s <;> rfl
  · change ofOption (disj A B) (couple (trimTree S T A s) (trimTree S T B t)) =
      par (ofOption A _) (ofOption B _)
    cases trimTree S T A s <;> cases trimTree S T B t <;> rfl

lemma trim_and_hit {a b c d : Val ι} (h : trim S T (hit a) = hit c) (k : trim S T (hit b) = hit d) :
    trim S T (hit (Perm.andVal a b)) = hit (Perm.andVal c d) := by
  obtain ⟨A,s⟩ := a
  obtain ⟨B,t⟩ := b
  change ofOption A _ = _ at h
  change ofOption B _ = _ at k
  cases e : trimTree S T A s with
  | none => rw [e] at h; cases h
  | some s' =>
    cases g : trimTree S T B t with
    | none => rw [g] at k; cases k
    | some t' =>
      rw [e] at h; rw [g] at k
      cases h; cases k
      change ofOption (conj A B) (wrap _) = _
      have : (Expansion.terms (Expansion.one (s,t))).filterMap (fun t =>
          (trimTree S T A t.1).bind fun a => (trimTree S T B t.2).map fun b => (a,b)) =
          {(s',t')} := by
        simp [Expansion.one,← Multiset.cons_zero,e,g]
      simp only [Perm.andVal]
      rw [this]
      simp only [wrap,Multiset.singleton_ne_zero,ne_eq,not_false_eq_true,dite_true]
      rfl

lemma trim_and_gap {a b : Val ι} (h : trim S T (hit a) = gap a.1 ∨ trim S T (hit b) = gap b.1) :
    trim S T (hit (Perm.andVal a b)) = gap (conj a.1 b.1) := by
  obtain ⟨A,s⟩ := a
  obtain ⟨B,t⟩ := b
  have none_of {C : Formula} {r : Option (Tree ι C)} (h : ofOption C r = gap C) : r = none := by
    cases r with
    | none => rfl
    | some => cases h
  change ofOption (conj A B) (wrap _) = _
  have : (Expansion.terms (Expansion.one (s,t))).filterMap (fun t =>
      (trimTree S T A t.1).bind fun a => (trimTree S T B t.2).map fun b => (a,b)) = 0 := by
    rcases h with h|h
    · simp [Expansion.one,← Multiset.cons_zero,none_of h]
    · simp [Expansion.one,← Multiset.cons_zero,none_of h]
  simp only [Perm.andVal]
  rw [this]
  simp only [wrap,ne_eq,not_true_eq_false,dite_false]
  rfl

lemma trim_cases (S T : Set ι) (a : Val ι) :
    trim S T (hit a) = gap a.1 ∨ ∃ b, trim S T (hit a) = hit b := by
  have := trim_ty S T (hit a)
  cases h : trim S T (hit a) with
  | gap A => rw [h] at this; exact .inl (congrArg gap this)
  | hit b => exact .inr ⟨b,rfl⟩

private lemma wrap_add {α : Type} {C : Formula} {mk : Expansion α → Cell ι}
    (h : ∀ s t, AddCell (mk s) (mk t) (mk (s.plus t))) (ty : ∀ s, (mk s).ty = C)
    (s t : Multiset α) : AddCell ((wrap s).elim (gap C) mk) ((wrap t).elim (gap C) mk)
      ((wrap (s + t)).elim (gap C) mk) := by
  by_cases a : s = 0
  · subst a
    rw [zero_add]
    by_cases b : t = 0
    · subst b; simpa [wrap] using add_gap C
    · have := AddCell.left (mk ⟨t,b⟩)
      rw [ty] at this
      simpa [wrap,b] using this
  · by_cases b : t = 0
    · subst b
      rw [add_zero]
      have := AddCell.right (mk ⟨s,a⟩)
      rw [ty] at this
      simpa [wrap,a] using this
    · have c : s + t ≠ 0 := by simp [a]
      simpa [wrap,a,b,c] using! h ⟨s,a⟩ ⟨t,b⟩

private lemma trim_plus (A : Formula) (n : ∀ B C, A ≠ disj B C) (s t : Tree ι A) :
    AddCell (Compound.trim S T (hit ⟨A,s⟩)) (Compound.trim S T (hit ⟨A,t⟩))
      (Compound.trim S T (hit ⟨A,Atomic.glue A s t⟩)) := by
  cases A with
  | bot => exact Empty.elim s
  | disj B C => exact (n B C rfl).elim
  | lit a b =>
    have h := wrap_add (C:=lit a b) (mk:=fun s => hit (ι:=ι) ⟨lit a b,s⟩)
      (fun s t => .plus (lit a b) s t)
      (fun _ => rfl) ((Expansion.terms (α:=ι) s).filter (· ∈ S))
      ((Expansion.terms (α:=ι) t).filter (· ∈ S))
    rw [← Multiset.filter_add] at h
    exact h
  | top =>
    have h := wrap_add (C:=top) (mk:=fun s => hit (ι:=ι) ⟨top,s⟩)
      (fun s t => .plus top s t)
      (fun _ => rfl) ((Expansion.terms (α:=ι) s).filter (· ∈ T))
      ((Expansion.terms (α:=ι) t).filter (· ∈ T))
    rw [← Multiset.filter_add] at h
    exact h
  | conj A B =>
    let g : Tree ι A × Tree ι B → Option (Tree ι A × Tree ι B) := fun t =>
      (trimTree S T A t.1).bind fun a => (trimTree S T B t.2).map fun b => (a,b)
    have h := wrap_add (C:=conj A B) (mk:=fun s => hit (ι:=ι) ⟨conj A B,s⟩)
      (fun s t => .plus (conj A B) s t) (fun _ => rfl)
      ((Expansion.terms (α:=Tree ι A × Tree ι B) s).filterMap g)
      ((Expansion.terms (α:=Tree ι A × Tree ι B) t).filterMap g)
    rw [← Multiset.filterMap_add] at h
    exact h

theorem AddCell.trim (h : AddCell x y z) (S T : Set ι) :
    AddCell (Compound.trim S T x) (Compound.trim S T y) (Compound.trim S T z) := by
  generalize e : x.ty = C
  induction C generalizing x y z with
  | disj A B i j =>
    obtain ⟨x₁,x₂,y₁,y₂,z₁,z₂,rfl,rfl,rfl,⟨a,b⟩,u,v⟩ := h.open e
    rw [trim_par,trim_par,trim_par]
    exact (i u a).pair (j v b)
  | lit | top | bot | conj =>
    cases h with
    | left => have := AddCell.left (Compound.trim S T y); rwa [trim_ty] at this
    | right => have := AddCell.right (Compound.trim S T x); rwa [trim_ty] at this
    | plus _ s t =>
      refine trim_plus _ (fun B C h => ?_) s t
      cases h.symm.trans e

lemma trim_and (S T : Set ι) (a b : Val ι) :
    (∃ c d, trim S T (hit a) = hit c ∧ trim S T (hit b) = hit d ∧
      trim S T (hit (Perm.andVal a b)) = hit (Perm.andVal c d)) ∨
    ((trim S T (hit a) = gap a.1 ∨ trim S T (hit b) = gap b.1) ∧
      trim S T (hit (Perm.andVal a b)) = gap (conj a.1 b.1)) := by
  rcases trim_cases S T a with h|⟨c,h⟩
  · exact .inr ⟨.inl h,trim_and_gap (.inl h)⟩
  rcases trim_cases S T b with k|⟨d,k⟩
  · exact .inr ⟨.inr k,trim_and_gap (.inr k)⟩
  exact .inl ⟨c,d,h,k,trim_and_hit h k⟩

/-! ## Signed wires -/

lemma ink_par (x y : Cell ι) : (par x y).draw.support = x.draw.support + y.draw.support := by
  rw [par_draw,support_fork]

lemma ink_and (a b : Val ι) : (hit (Perm.andVal a b)).draw.support =
    (hit a).draw.support + (hit b).draw.support := toks_and a b

lemma AddCell.ink (h : AddCell x y z) : z.draw.support = x.draw.support + y.draw.support := by
  rw [h.draw,support_merge]

lemma ink_lit (a : ℕ) (b : Bool) (s : Tree ι (lit a b)) :
    (hit ⟨lit a b,s⟩).draw.support = (Expansion.terms (α:=ι) s).map (·,b) := by
  simp [Cell.draw,graph,extract,collect,support,point,Multiset.bind_singleton]

lemma ink_top (s : Tree ι top) :
    (hit ⟨top,s⟩).draw.support = (Expansion.terms (α:=ι) s).map (·,false) := by
  simp [Cell.draw,graph,extract,collect,support,point,Multiset.bind_singleton]

lemma ink_live (a : Val ι) : ∃ u, u ∈ (hit a).draw.support := extract_nonempty a.1 a.2

/-- The signed wires at literal leaves. -/
def litTree : (A : Formula) → Tree ι A → Multiset (Token ι)
  | .lit _ b,s => (Expansion.terms (α:=ι) s).map (·,b)
  | .top,_ => 0
  | .bot,s => nomatch s
  | .conj A B,s => (Expansion.terms (α:=Tree ι A × Tree ι B) s).bind fun t =>
      litTree A t.1 + litTree B t.2
  | .disj A _,.left a => litTree A a
  | .disj _ B,.right b => litTree B b
  | .disj A B,.both a b => litTree A a + litTree B b

def Cell.lits : Cell ι → Multiset (Token ι)
  | gap _ => 0
  | hit v => litTree v.1 v.2

@[simp] lemma lits_gap (A : Formula) : (gap (ι:=ι) A).lits = 0 := rfl

@[simp] lemma lits_par (x y : Cell ι) : (par x y).lits = x.lits + y.lits := by
  cases x <;> cases y <;> simp [par,Cell.lits,left,right,both,litTree]

@[simp] lemma lits_and (a b : Val ι) :
    (hit (Perm.andVal a b)).lits = (hit a).lits + (hit b).lits := by
  simp [Cell.lits,Perm.andVal,litTree,Expansion.one]

lemma lits_glue (A : Formula) (s t : Tree ι A) :
    litTree A (Atomic.glue A s t) = litTree A s + litTree A t := by
  induction A with
  | lit => exact Multiset.map_add ..
  | top => rfl
  | bot => exact Empty.elim s
  | conj => exact Multiset.add_bind ..
  | disj A B i j => cases s <;> cases t <;> simp only [litTree,Atomic.glue,i,j] <;> ac_rfl

lemma AddCell.lits (h : AddCell x y z) : z.lits = x.lits + y.lits := by
  cases h with
  | left => simp
  | right => simp
  | plus A s t => exact lits_glue A s t

@[simp] lemma lits_wipe (σ : Mask) (x : Cell ι) : (wipe σ x).lits = x.lits := by
  induction x using cell_induct generalizing σ with
  | gap | lit | tensor | add => rfl
  | top s => rw [wipe_top]; split <;> rfl
  | par x y i j => rw [wipe_par,lits_par,lits_par,i,j]

@[simp] lemma lits_shade (f : ι → ℕ) (x : Cell ι) :
    (shade f x).lits = x.lits.map (Prod.map f id) := by
  rcases x with A|⟨A,s⟩
  · rfl
  change litTree A (dye f A s) = (litTree A s).map _
  induction A with
  | lit a b => simp [litTree,dye,Expansion.map,Multiset.map_map]
  | top => rfl
  | bot => exact Empty.elim s
  | conj A B i j =>
    simp only [litTree,dye,Expansion.map,Multiset.map_bind,Multiset.bind_map,i,j,Multiset.map_add]
  | disj A B i j => cases s <;> simp only [litTree,dye,i,j,Multiset.map_add]

lemma lits_ink {x : Cell ι} (h : u ∈ x.lits) : u ∈ x.draw.support := by
  induction x using cell_induct with
  | gap => simp at h
  | lit a b s => rw [ink_lit]; exact h
  | top => simp [Cell.lits,litTree] at h
  | par x y i j =>
    rw [ink_par]; rw [lits_par] at h
    exact Multiset.mem_add.mpr ((Multiset.mem_add.mp h).imp i j)
  | tensor a b i j =>
    rw [ink_and]; rw [lits_and] at h
    exact Multiset.mem_add.mpr ((Multiset.mem_add.mp h).imp i j)
  | add A B s t i j =>
    have a := AddCell.plus _ s t
    rw [a.ink]; rw [a.lits] at h
    exact Multiset.mem_add.mpr ((Multiset.mem_add.mp h).imp i j)

private lemma wrap_measure {α β : Type} {C : Formula} {mk : Expansion α → Cell ι}
    (F : Cell ι → Multiset β) {g : α → β} (z : F (gap C) = 0)
    (h : ∀ s, F (mk s) = s.terms.map g) (s : Multiset α) :
    F ((wrap s).elim (gap C) mk) = s.map g := by
  by_cases a : s = 0
  · subst a; simpa [wrap] using z
  · simpa [wrap,a] using h ⟨s,a⟩

lemma ink_trim_lit (a : ℕ) (b : Bool) (s : Tree ι (lit a b)) :
    (trim S T (hit ⟨lit a b,s⟩)).draw.support =
      ((Expansion.terms (α:=ι) s).filter (· ∈ S)).map (·,b) :=
  wrap_measure (C:=lit a b) (mk:=fun s => hit (ι:=ι) ⟨lit a b,s⟩) (fun x => x.draw.support) rfl
    (fun s => ink_lit a b s) _

lemma ink_trim_top (s : Tree ι top) :
    (trim S T (hit ⟨top,s⟩)).draw.support =
      ((Expansion.terms (α:=ι) s).filter (· ∈ T)).map (·,false) :=
  wrap_measure (C:=top) (mk:=fun s => hit (ι:=ι) ⟨top,s⟩) (fun x => x.draw.support) rfl
    (fun s => ink_top s) _

lemma lits_trim_lit (a : ℕ) (b : Bool) (s : Tree ι (lit a b)) :
    (trim S T (hit ⟨lit a b,s⟩)).lits =
      ((Expansion.terms (α:=ι) s).filter (· ∈ S)).map (·,b) :=
  wrap_measure (C:=lit a b) (mk:=fun s => hit (ι:=ι) ⟨lit a b,s⟩) Cell.lits rfl
    (fun _ => rfl) _

lemma lits_top {x : Cell ι} (h : x.ty = top) : x.lits = 0 := by
  rcases x with A|⟨A,s⟩
  · rfl
  · change A = _ at h
    subst h; rfl

lemma ink_trim (h : u ∈ (trim S T x).draw.support) : u ∈ x.draw.support := by
  induction x using cell_induct with
  | gap => exact h
  | lit a b s =>
    rw [ink_trim_lit] at h; rw [ink_lit]
    obtain ⟨i,m,rfl⟩ := Multiset.mem_map.mp h
    exact Multiset.mem_map_of_mem _ (Multiset.mem_filter.mp m).1
  | top s =>
    rw [ink_trim_top] at h; rw [ink_top]
    obtain ⟨i,m,rfl⟩ := Multiset.mem_map.mp h
    exact Multiset.mem_map_of_mem (·,false) (Multiset.mem_filter.mp m).1
  | par x y i j =>
    rw [trim_par,ink_par] at h; rw [ink_par]
    exact Multiset.mem_add.mpr ((Multiset.mem_add.mp h).imp i j)
  | tensor a b i j =>
    rw [ink_and]
    rcases trim_and S T a b with ⟨c,d,e,g,k⟩|⟨_,k⟩
    · rw [k,ink_and,← e,← g] at h
      exact Multiset.mem_add.mpr ((Multiset.mem_add.mp h).imp i j)
    · rw [k] at h; exact (Multiset.notMem_zero _ h).elim
  | add A B s t i j =>
    have a := AddCell.plus _ s t
    rw [(a.trim S T).ink] at h; rw [a.ink]
    exact Multiset.mem_add.mpr ((Multiset.mem_add.mp h).imp i j)

lemma lits_trim (h : u ∈ (trim S T x).lits) : u ∈ x.lits ∧ u.1 ∈ S := by
  induction x using cell_induct with
  | gap => simp at h
  | lit a b s =>
    rw [lits_trim_lit] at h
    obtain ⟨i,m,rfl⟩ := Multiset.mem_map.mp h
    exact ⟨Multiset.mem_map_of_mem _ (Multiset.mem_filter.mp m).1,(Multiset.mem_filter.mp m).2⟩
  | top s => rw [lits_top (trim_ty _ _ _)] at h; exact (Multiset.notMem_zero _ h).elim
  | par x y i j =>
    rw [trim_par,lits_par] at h; rw [lits_par]
    rcases Multiset.mem_add.mp h with h|h
    · exact ⟨Multiset.mem_add.mpr (.inl (i h).1),(i h).2⟩
    · exact ⟨Multiset.mem_add.mpr (.inr (j h).1),(j h).2⟩
  | tensor a b i j =>
    rw [lits_and]
    rcases trim_and S T a b with ⟨c,d,e,g,k⟩|⟨_,k⟩
    · rw [k,lits_and,← e,← g] at h
      rcases Multiset.mem_add.mp h with h|h
      · exact ⟨Multiset.mem_add.mpr (.inl (i h).1),(i h).2⟩
      · exact ⟨Multiset.mem_add.mpr (.inr (j h).1),(j h).2⟩
    · rw [k] at h; exact (Multiset.notMem_zero _ h).elim
  | add A B s t i j =>
    have a := AddCell.plus _ s t
    rw [(a.trim S T).lits] at h; rw [a.lits]
    rcases Multiset.mem_add.mp h with h|h
    · exact ⟨Multiset.mem_add.mpr (.inl (i h).1),(i h).2⟩
    · exact ⟨Multiset.mem_add.mpr (.inr (j h).1),(j h).2⟩

/-! ## Balanced sets of wires -/

lemma touch_iff {g : Graph ι} : touches K g ↔ ∃ u ∈ g.support, u.1 ∈ K := by
  simp only [touches,Active,keep_token]

lemma demands_sum (A : Formula) (s t : Tree ι A) :
    demands A (Atomic.glue A s t) = demands A s ∪ demands A t := by
  induction A with
  | top | lit => simp [demands]
  | bot => exact nomatch s
  | conj =>
    ext u
    simp only [Atomic.glue,demands,Expansion.plus,Set.mem_ofPred_eq,Set.mem_union,
      Multiset.mem_add]
    grind
  | disj A B i j =>
    cases s <;> cases t <;> simp only [Atomic.glue,demands,i,j] <;>
      ext <;> simp only [Set.mem_union] <;> tauto

lemma balanced_sum (h : AddCell x y z) : Balanced K z ↔ Balanced K x ∧ Balanced K y := by
  have e : z.need = x.need ∪ y.need := by
    cases h with
    | left | right => simp [Cell.need]
    | plus => exact demands_sum ..
  simp only [Balanced,e,Set.forall_mem_union]

lemma balanced_par (x y : Cell ι) : Balanced K (par x y) ↔ Balanced K x ∧ Balanced K y := by
  have e : (par x y).need = x.need ∪ y.need := by
    cases x <;> cases y <;> simp [par,Cell.need,demands,left,right,both]
  simp only [Balanced,e,Set.forall_mem_union]

lemma balanced_tensor (a b : Val ι) : Balanced K (hit (Perm.andVal a b)) ↔
    Balanced K (hit a) ∧ Balanced K (hit b) ∧
      ((∃ u ∈ (hit a).draw.support, u.1 ∈ K) ↔ ∃ u ∈ (hit b).draw.support, u.1 ∈ K) := by
  have e : (hit (Perm.andVal a b)).need =
      {(graph a,graph b)} ∪ (hit a).need ∪ (hit b).need := by
    ext p
    simp [Perm.andVal,Expansion.one,Cell.need,demands,graph,or_assoc]
  simp only [Balanced,e,Set.forall_mem_union,Set.forall_mem_singleton,touch_iff,Cell.draw]
  exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨b,c,a⟩,fun ⟨b,c,a⟩ => ⟨⟨a,b⟩,c⟩⟩

lemma balanced_off (h : ∀ u ∈ x.draw.support, u.1 ∉ K) : Balanced K x := by
  induction x using cell_induct with
  | gap | lit | top => exact fun _ m => m.elim
  | par x y i j =>
    rw [ink_par] at h
    exact (balanced_par x y).mpr ⟨i fun u m => h u (Multiset.mem_add.mpr (.inl m)),
      j fun u m => h u (Multiset.mem_add.mpr (.inr m))⟩
  | tensor a b i j =>
    rw [ink_and] at h
    have l := fun u m => h u (Multiset.mem_add.mpr (.inl m))
    have r := fun u m => h u (Multiset.mem_add.mpr (.inr m))
    exact (balanced_tensor a b).mpr ⟨i l,j r,iff_of_false (fun ⟨u,m,k⟩ => l u m k)
      (fun ⟨u,m,k⟩ => r u m k)⟩
  | add A B s t i j =>
    have a := AddCell.plus _ s t
    rw [a.ink] at h
    exact (balanced_sum a).mpr ⟨i fun u m => h u (Multiset.mem_add.mpr (.inl m)),
      j fun u m => h u (Multiset.mem_add.mpr (.inr m))⟩

lemma trim_atom (a : ℕ) (b : Bool) (i : ι) : trim S T (hit (atom a b i)) =
    if i ∈ S then hit (atom a b i) else gap (lit a b) := by
  change (wrap (Multiset.filter (· ∈ S) {i})).elim (gap (lit a b))
    (fun t => hit ⟨lit a b,t⟩) = _
  rw [Multiset.filter_singleton]
  split
  · simp [wrap,atom,Expansion.one]
  · simp [wrap]

lemma trim_truth (i : ι) : trim S T (hit (truth i)) =
    if i ∈ T then hit (truth i) else gap top := by
  change (wrap (Multiset.filter (· ∈ T) {i})).elim (gap top) (fun t => hit ⟨top,t⟩) = _
  rw [Multiset.filter_singleton]
  split
  · simp [wrap,truth,Expansion.one]
  · simp [wrap]

/-- A restriction to a balanced set is computed by the same recursion. -/
theorem slice_trim (h : Slice K x y) : y = trim K K x := by
  induction h with
  | gap => rfl
  | lit a b i => exact (trim_atom a b i).symm
  | one i => exact (trim_truth i).symm
  | par _ _ i j => rw [trim_par,← i,← j]
  | tensor _ _ i j => exact (trim_and_hit i.symm j.symm).symm
  | drop _ _ i _ => exact (trim_and_gap (.inl i.symm)).symm
  | plus a b _ _ i j => exact b.unique (by rw [i,j]; exact a.trim K K)

lemma wrap_terms {α : Type} (s : Expansion α) : wrap s.terms = some s := by
  unfold wrap
  exact dite_eq_left_of_eq_true (eq_true s.nonempty)

lemma trim_top_of {s : Tree ι top} (h : ∀ i ∈ Expansion.terms (α:=ι) s, i ∈ T) :
    trim S T (hit ⟨top,s⟩) = hit ⟨top,s⟩ := by
  change (wrap (Multiset.filter (· ∈ T) (Expansion.terms (α:=ι) s))).elim (gap top)
    (fun t => hit ⟨top,t⟩) = _
  rw [Multiset.filter_eq_self.mpr h]
  exact congrArg (fun r => r.elim (gap top) fun t => hit ⟨top,t⟩) (wrap_terms (α:=ι) s)

@[simp] lemma trim_top (s : Tree ι top) : trim S Set.univ (hit ⟨top,s⟩) = hit ⟨top,s⟩ :=
  trim_top_of fun i _ => Set.mem_univ i

/-- A touched slot survives a balanced restriction, even without its truth
wires. -/
lemma trim_live (b : Balanced K x) (t : ∃ u ∈ x.draw.support, u.1 ∈ K) :
    ∃ u, u ∈ (trim K Set.univ x).draw.support := by
  induction x using cell_induct with
  | gap => obtain ⟨_,m,_⟩ := t; exact (Multiset.notMem_zero _ m).elim
  | lit a c s =>
    obtain ⟨u,m,k⟩ := t
    rw [ink_lit] at m
    obtain ⟨i,n,rfl⟩ := Multiset.mem_map.mp m
    rw [ink_trim_lit]
    exact ⟨_,Multiset.mem_map_of_mem _ (Multiset.mem_filter.mpr ⟨n,k⟩)⟩
  | top s =>
    obtain ⟨u,m,k⟩ := t
    rw [trim_top]; exact ⟨u,m⟩
  | par x y i j =>
    obtain ⟨bx,cy⟩ := (balanced_par x y).mp b
    obtain ⟨u,m,k⟩ := t
    rw [ink_par] at m
    rw [trim_par,ink_par]
    rcases Multiset.mem_add.mp m with m|m
    · obtain ⟨v,n⟩ := i bx ⟨u,m,k⟩; exact ⟨v,Multiset.mem_add.mpr (.inl n)⟩
    · obtain ⟨v,n⟩ := j cy ⟨u,m,k⟩; exact ⟨v,Multiset.mem_add.mpr (.inr n)⟩
  | tensor a c i j =>
    obtain ⟨bx,cy,e⟩ := (balanced_tensor a c).mp b
    have both : (∃ u ∈ (hit a).draw.support, u.1 ∈ K) ∧ ∃ u ∈ (hit c).draw.support, u.1 ∈ K := by
      obtain ⟨u,m,k⟩ := t
      rw [ink_and] at m
      rcases Multiset.mem_add.mp m with m|m
      · exact ⟨⟨u,m,k⟩,e.mp ⟨u,m,k⟩⟩
      · exact ⟨e.mpr ⟨u,m,k⟩,⟨u,m,k⟩⟩
    obtain ⟨v,n⟩ := i bx both.1
    obtain ⟨w,o⟩ := j cy both.2
    rcases trim_and K Set.univ a c with ⟨p,q,g,h,r⟩|⟨h,_⟩
    · rw [r,ink_and,← g]; exact ⟨v,Multiset.mem_add.mpr (.inl n)⟩
    · rcases h with h|h
      · rw [h] at n; exact (Multiset.notMem_zero _ n).elim
      · rw [h] at o; exact (Multiset.notMem_zero _ o).elim
  | add A B s t' i j =>
    have a := AddCell.plus _ s t'
    obtain ⟨bx,cy⟩ := (balanced_sum a).mp b
    obtain ⟨u,m,k⟩ := t
    rw [a.ink] at m
    rw [(a.trim K Set.univ).ink]
    rcases Multiset.mem_add.mp m with m|m
    · obtain ⟨v,n⟩ := i bx ⟨u,m,k⟩; exact ⟨v,Multiset.mem_add.mpr (.inl n)⟩
    · obtain ⟨v,n⟩ := j cy ⟨u,m,k⟩; exact ⟨v,Multiset.mem_add.mpr (.inr n)⟩

/-- A balanced restriction keeps every end of its literal wires. -/
lemma trim_keeps (b : Balanced K x) (m : u ∈ x.lits) (k : u.1 ∈ K) :
    u ∈ (trim K Set.univ x).lits := by
  induction x using cell_induct with
  | gap => simp at m
  | lit a c s =>
    obtain ⟨i,n,rfl⟩ := Multiset.mem_map.mp m
    rw [lits_trim_lit]
    exact Multiset.mem_map_of_mem _ (Multiset.mem_filter.mpr ⟨n,k⟩)
  | top s => rw [lits_top rfl] at m; exact (Multiset.notMem_zero _ m).elim
  | par x y i j =>
    obtain ⟨bx,cy⟩ := (balanced_par x y).mp b
    rw [lits_par] at m
    rw [trim_par,lits_par]
    exact Multiset.mem_add.mpr ((Multiset.mem_add.mp m).imp (i bx) (j cy))
  | tensor a c i j =>
    obtain ⟨bx,cy,e⟩ := (balanced_tensor a c).mp b
    rw [lits_and] at m
    have both : (∃ u ∈ (hit a).draw.support, u.1 ∈ K) ∧ ∃ u ∈ (hit c).draw.support, u.1 ∈ K := by
      rcases Multiset.mem_add.mp m with m|m
      · exact ⟨⟨u,lits_ink m,k⟩,e.mp ⟨u,lits_ink m,k⟩⟩
      · exact ⟨e.mpr ⟨u,lits_ink m,k⟩,⟨u,lits_ink m,k⟩⟩
    obtain ⟨v,n⟩ := trim_live bx both.1
    obtain ⟨w,o⟩ := trim_live cy both.2
    rcases trim_and K Set.univ a c with ⟨p,q,g,h,r⟩|⟨h,_⟩
    · rw [r,lits_and,← g,← h]
      exact Multiset.mem_add.mpr ((Multiset.mem_add.mp m).imp (i bx) (j cy))
    · rcases h with h|h
      · rw [h] at n; exact (Multiset.notMem_zero _ n).elim
      · rw [h] at o; exact (Multiset.notMem_zero _ o).elim
  | add A B s t i j =>
    have a := AddCell.plus _ s t
    obtain ⟨bx,cy⟩ := (balanced_sum a).mp b
    rw [a.lits] at m
    rw [(a.trim K Set.univ).lits]
    exact Multiset.mem_add.mpr ((Multiset.mem_add.mp m).imp (i bx) (j cy))

/-- If no truth wire outside K remains then both restrictions agree. -/
lemma trim_same (h : ∀ u ∈ (trim K Set.univ x).draw.support, u.1 ∈ K) :
    trim K K x = trim K Set.univ x := by
  have grow {x : Cell ι} {u} (m : u ∈ (trim K K x).draw.support) :
      u ∈ (trim K Set.univ x).draw.support := by
    induction x using cell_induct generalizing u with
    | gap => exact m
    | lit a b s => rw [ink_trim_lit] at m ⊢; exact m
    | top s => rw [trim_top]; exact ink_trim m
    | par x y i j =>
      rw [trim_par,ink_par] at m ⊢
      exact Multiset.mem_add.mpr ((Multiset.mem_add.mp m).imp i j)
    | tensor a b i j =>
      rcases trim_and K K a b with ⟨c,d,e,g,k⟩|⟨_,k⟩
      · obtain ⟨v,n⟩ := ink_live c
        obtain ⟨w,o⟩ := ink_live d
        rw [e] at i; rw [g] at j
        have iv := i n
        have jw := j o
        rw [k,ink_and] at m
        rcases trim_and K Set.univ a b with ⟨c',d',e',g',k'⟩|⟨h',_⟩
        · rw [k',ink_and,← e',← g']
          exact Multiset.mem_add.mpr ((Multiset.mem_add.mp m).imp i j)
        · rcases h' with h'|h'
          · rw [h'] at iv; exact (Multiset.notMem_zero _ iv).elim
          · rw [h'] at jw; exact (Multiset.notMem_zero _ jw).elim
      · rw [k] at m; exact (Multiset.notMem_zero _ m).elim
    | add A B s t i j =>
      have a := AddCell.plus _ s t
      rw [(a.trim K K).ink] at m
      rw [(a.trim K Set.univ).ink]
      exact Multiset.mem_add.mpr ((Multiset.mem_add.mp m).imp i j)
  induction x using cell_induct with
  | gap | lit => rfl
  | top s =>
    rw [trim_top] at h ⊢
    exact trim_top_of fun i m =>
      h (i,false) (by rw [ink_top]; exact Multiset.mem_map_of_mem (·,false) m)
  | par x y i j =>
    rw [trim_par,ink_par] at h
    rw [trim_par,trim_par,i fun u m => h u (Multiset.mem_add.mpr (.inl m)),
      j fun u m => h u (Multiset.mem_add.mpr (.inr m))]
  | tensor a b i j =>
    rcases trim_and K Set.univ a b with ⟨c,d,e,g,k⟩|⟨n,k⟩
    · rw [k,ink_and,← e,← g] at h
      rw [k]
      exact trim_and_hit ((i fun u m => h u (Multiset.mem_add.mpr (.inl m))).trans e)
        ((j fun u m => h u (Multiset.mem_add.mpr (.inr m))).trans g)
    · rw [k]
      refine trim_and_gap (n.imp (fun n => ?_) fun n => ?_)
      · rcases trim_cases K K a with e|⟨c,e⟩
        · exact e
        obtain ⟨u,m⟩ := ink_live c
        rw [← e] at m
        have m := grow m
        rw [n] at m; exact (Multiset.notMem_zero _ m).elim
      · rcases trim_cases K K b with e|⟨c,e⟩
        · exact e
        obtain ⟨u,m⟩ := ink_live c
        rw [← e] at m
        have m := grow m
        rw [n] at m; exact (Multiset.notMem_zero _ m).elim
  | add A B s t i j =>
    have a := AddCell.plus _ s t
    rw [(a.trim K Set.univ).ink] at h
    refine (a.trim K K).unique ?_
    rw [i fun u m => h u (Multiset.mem_add.mpr (.inl m)),
      j fun u m => h u (Multiset.mem_add.mpr (.inr m))]
    exact a.trim K Set.univ

/-- The wires left by a restriction to literal wires form a balanced set. -/
lemma balanced_trim (nd : x.draw.support.Nodup)
    (h : ∀ u ∈ (trim S Set.univ x).draw.support, u.1 ∈ K)
    (g : ∀ u ∈ x.draw.support, u.1 ∈ K → u ∈ (trim S Set.univ x).draw.support) :
    Balanced K x := by
  induction x using cell_induct with
  | gap | lit | top => exact fun _ m => m.elim
  | par x y i j =>
    rw [ink_par] at nd g; rw [trim_par,ink_par] at h g
    obtain ⟨n₁,n₂,d⟩ := Multiset.nodup_add.mp nd
    refine (balanced_par x y).mpr ⟨i n₁ (fun u m => h u (Multiset.mem_add.mpr (.inl m))) ?_,
      j n₂ (fun u m => h u (Multiset.mem_add.mpr (.inr m))) ?_⟩
    · intro u m k
      rcases Multiset.mem_add.mp (g u (Multiset.mem_add.mpr (.inl m)) k) with r|r
      · exact r
      · exact (Multiset.disjoint_left.mp d m (ink_trim r)).elim
    · intro u m k
      rcases Multiset.mem_add.mp (g u (Multiset.mem_add.mpr (.inr m)) k) with r|r
      · exact (Multiset.disjoint_left.mp d (ink_trim r) m).elim
      · exact r
  | tensor a b i j =>
    rw [ink_and] at nd g
    obtain ⟨n₁,n₂,d⟩ := Multiset.nodup_add.mp nd
    rcases trim_and S Set.univ a b with ⟨c,e,p,q,k⟩|⟨_,k⟩
    · rw [k,ink_and,← p,← q] at h g
      obtain ⟨v,mv⟩ := ink_live c
      obtain ⟨w,mw⟩ := ink_live e
      rw [← p] at mv; rw [← q] at mw
      refine (balanced_tensor a b).mpr
        ⟨i n₁ (fun u m => h u (Multiset.mem_add.mpr (.inl m))) ?_,
        j n₂ (fun u m => h u (Multiset.mem_add.mpr (.inr m))) ?_,iff_of_true
          ⟨v,ink_trim mv,h v (Multiset.mem_add.mpr (.inl mv))⟩
          ⟨w,ink_trim mw,h w (Multiset.mem_add.mpr (.inr mw))⟩⟩
      · intro u m k
        rcases Multiset.mem_add.mp (g u (Multiset.mem_add.mpr (.inl m)) k) with r|r
        · exact r
        · exact (Multiset.disjoint_left.mp d m (ink_trim r)).elim
      · intro u m k
        rcases Multiset.mem_add.mp (g u (Multiset.mem_add.mpr (.inr m)) k) with r|r
        · exact (Multiset.disjoint_left.mp d (ink_trim r) m).elim
        · exact r
    · refine balanced_off fun u m o => ?_
      rw [ink_and] at m
      have := g u m o
      rw [k] at this
      exact Multiset.notMem_zero _ this
  | add A B s t i j =>
    have a := AddCell.plus _ s t
    rw [a.ink] at nd g; rw [(a.trim S Set.univ).ink] at h g
    obtain ⟨n₁,n₂,d⟩ := Multiset.nodup_add.mp nd
    refine (balanced_sum a).mpr ⟨i n₁ (fun u m => h u (Multiset.mem_add.mpr (.inl m))) ?_,
      j n₂ (fun u m => h u (Multiset.mem_add.mpr (.inr m))) ?_⟩
    · intro u m k
      rcases Multiset.mem_add.mp (g u (Multiset.mem_add.mpr (.inl m)) k) with r|r
      · exact r
      · exact (Multiset.disjoint_left.mp d m (ink_trim r)).elim
    · intro u m k
      rcases Multiset.mem_add.mp (g u (Multiset.mem_add.mpr (.inr m)) k) with r|r
      · exact (Multiset.disjoint_left.mp d (ink_trim r) m).elim
      · exact r

end PWS.LKStar.Units.Structural.Compound
