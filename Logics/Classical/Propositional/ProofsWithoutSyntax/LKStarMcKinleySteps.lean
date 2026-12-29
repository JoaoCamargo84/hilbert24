import ProofsWithoutSyntax.LKStarMcKinleyNets

/-!
# Nets with cuts and McKinley's basic reductions

A state has a list of cuts and one cell for every root of the fixed conclusion. A root
that disappears leaves an empty cell. The step relation contains Propositions 56, 57,
58 and 59. Every step from an AC-correct typed forest gives an AC-correct typed forest,
keeps the conclusion, and its type is a closure of the old type.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.McKinley

open PWS.LKStar.Formula PWS.LKStar.Image PWS.LKStar.Graph
open PWS.LKStar.Compound (Cell Row Sound live ends ctx tag)
open Perm (Val andVal)

variable {ι κ : Type} {A B : Formula} {S : Set ι} {l m : List (Val ι)}

/-- A cut tree: two expansion trees over dual formulas. -/
structure Cut (ι : Type) where
  left : Val ι
  right : Val ι

/-- A cut counts as a conjunctive witness. -/
def Cut.val (c : Cut ι) : Val ι := andVal c.left c.right
def Cut.Fits (c : Cut ι) : Prop := c.right.1 = c.left.1.dual
def Cut.map (f : Val ι → Val κ) (c : Cut ι) : Cut κ := ⟨f c.left,f c.right⟩

/-- A typed forest with cuts over a fixed list of roots. -/
structure State (ι : Type) where
  cuts : List (Cut ι)
  roots : Row ι

def State.vals (N : State ι) : List (Val ι) := N.cuts.map Cut.val ++ live N.roots

/-- The type: the formulas of the roots that are present. -/
def State.type (N : State ι) : Seq := tys (live N.roots)

/-- An AC-correct typed forest with cuts. -/
structure State.Good (N : State ι) : Prop where
  fits : ∀ c ∈ N.cuts, c.Fits
  raw : ∃ name, Raw name N.vals
  ne : N.vals ≠ []

/-- The correctness part is McKinley's criterion with cuts as unswitched nodes. -/
theorem State.good_iff {N : State ι} : N.Good ↔ (∀ c ∈ N.cuts, c.Fits) ∧ N.vals ≠ [] ∧
    ∃ name, (bag N.vals).Nodup ∧ Paired N.vals ∧ (∀ v ∈ N.vals, Named name v.1 v.2) ∧
      ACCorrect N.vals := by
  constructor
  · rintro ⟨a,⟨n,h⟩,b⟩
    exact ⟨a,b,n,h.distinct,h.paired,fun _ m => h.named m,
      (correct_iff_nice h.distinct h.paired).mpr h.nice⟩
  · rintro ⟨a,b,n,d,p,k,c⟩
    exact ⟨a,⟨n,raw_of d k p ((correct_iff_nice d p).mp c)⟩,b⟩

/-- A state without cuts is an expansion net on its nonempty roots. -/
theorem State.Good.sound {r : Row ι} (h : State.Good ⟨[],r⟩) : Sound r := ⟨h.raw,h.ne⟩

/-! ## Maps on cells -/

def cell (f : Val ι → Option (Val κ)) : Cell ι → Cell κ
  | .gap A => .gap A
  | .hit v => (f v).elim (.gap v.1) .hit

lemma live_cell (f : Val ι → Option (Val κ)) (r : Row ι) :
    live (r.map (cell f)) = (live r).filterMap f := by
  induction r with
  | nil => rfl
  | cons c r ih =>
    cases c with
    | gap => exact ih
    | hit v =>
      cases e : f v with
      | none =>
        have : cell f (.hit v) = .gap v.1 := by simp [cell,e]
        rw [List.map_cons,this,Compound.live_gap,Compound.live_hit,List.filterMap_cons_none e,ih]
      | some w =>
        have : cell f (.hit v) = .hit w := by simp [cell,e]
        rw [List.map_cons,this,Compound.live_hit,Compound.live_hit,List.filterMap_cons_some e,ih]

lemma ctx_cell {f : Val ι → Option (Val κ)} (h : ∀ v w, f v = some w → w.1 = v.1) (r : Row ι) :
    ctx (r.map (cell f)) = ctx r := by
  induction r with
  | nil => rfl
  | cons c r ih =>
    rw [List.map_cons,Compound.ctx_cons,Compound.ctx_cons,ih]
    congr 1
    cases c with
    | gap => rfl
    | hit v =>
      cases e : f v with
      | none => simp [cell,e,Cell.ty]
      | some w => simpa [cell,e,Cell.ty] using h v w e

lemma type_cell {f : Val ι → Option (Val κ)} (h : ∀ v w, f v = some w → w.1 = v.1) (r : Row ι) :
    (tys (live (r.map (cell f)))).Sublist (tys (live r)) := by
  rw [live_cell]
  induction live r with
  | nil => simp [tys]
  | cons v l ih =>
    cases e : f v with
    | none => rw [List.filterMap_cons_none e]; exact ih.trans (List.sublist_cons_self _ _)
    | some w =>
      rw [List.filterMap_cons_some e]
      change (w.1 :: _).Sublist (v.1 :: _)
      rw [h v w e]
      exact ih.cons_cons _

lemma type_full {f : Val ι → Val κ} (h : ∀ v, (f v).1 = v.1) (r : Row ι) :
    tys (live (r.map (cell (some ∘ f)))) = tys (live r) := by
  rw [live_cell,List.filterMap_eq_map,tys,List.map_map]
  exact List.map_congr_left fun v _ => h v

/-! ## The operations on trees with their types -/

def dupV (S : Set ι) (v : Val ι) : Val (ι × Bool) := ⟨v.1,dup S v.1 v.2⟩
def pruneV (S : Set ι) (v : Val ι) : Option (Val ι) := (prune S v.1 v.2).map (Sigma.mk v.1)

/-- A cut inside S is copied. Otherwise its two trees are doubled. -/
def Cut.dup (S : Set ι) (c : Cut ι) : List (Cut (ι × Bool)) :=
  if Within S c.val.toks then [c.map (subV (copy false)),c.map (subV (copy true))]
  else [c.map (dupV S)]

/-- A cut disappears with one of its trees. -/
def Cut.prune (S : Set ι) (c : Cut ι) : Option (Cut ι) :=
  (pruneV S c.left).bind fun a => (pruneV S c.right).map fun b => ⟨a,b⟩

lemma pruneV_type (v w : Val ι) (h : pruneV S v = some w) : w.1 = v.1 := by
  obtain ⟨t,-,rfl⟩ := Option.map_eq_some_iff.mp h
  rfl

/-! ### Substitution -/

lemma toks_sub {f : Token ι → Expansion κ} (v : Val ι) : (subV f v).toks = spread f v.toks :=
  supp_sub _

lemma toks_dup (v : Val ι) : (dupV S v).toks = spread (twice S) v.toks := supp_dup _

lemma spread_zero {f : Token ι → Expansion κ} : spread f 0 = 0 := rfl

lemma bag_flat {f : Token ι → Expansion κ} {g : Val ι → List (Val κ)}
    (h : ∀ v ∈ l, bag (g v) = spread f v.toks) : bag (l.flatMap g) = spread f (bag l) := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    rw [List.flatMap_cons,bag_append,h v (by simp),ih fun v m => h v (by simp [m]),bag_cons,
      spread_add]

lemma subV_and {f : Token ι → Expansion κ} (v w : Val ι) :
    subV f (andVal v w) = andVal (subV f v) (subV f w) := by
  refine Sigma.ext rfl (heq_of_eq ?_)
  change Expansion.map _ (Expansion.one _) = Expansion.one _
  simp [Expansion.map,Expansion.one,subV]

/-- Substitution on a state. -/
def State.sub (f : Token ι → Expansion κ) (N : State ι) : State κ :=
  ⟨N.cuts.map (Cut.map (subV f)),N.roots.map (cell (some ∘ subV f))⟩

lemma State.vals_sub (f : Token ι → Expansion κ) (N : State ι) :
    (N.sub f).vals = N.vals.map (subV f) := by
  simp only [vals,State.sub,List.map_append,List.map_map,live_cell,List.filterMap_eq_map]
  congr 1

lemma tens_sub {f : Token ι → Expansion κ} {Q : Arm κ} : Tens (l.map (subV f)) Q ↔
    ∃ P, Tens l P ∧ Q = (spread f P.1,spread f P.2) := by
  constructor
  · rintro ⟨w,n,h⟩
    obtain ⟨v,m,rfl⟩ := List.mem_map.mp n
    obtain ⟨P,h,e⟩ := arms_sub.mp h
    exact ⟨P,⟨v,m,h⟩,e⟩
  · rintro ⟨P,⟨v,m,h⟩,e⟩
    exact ⟨_,List.mem_map_of_mem m,arms_sub.mpr ⟨P,h,e⟩⟩

lemma bag_sub {f : Token ι → Expansion κ} : bag (l.map (subV f)) = spread f (bag l) := by
  rw [List.map_eq_flatMap]
  exact bag_flat fun v _ => by simp [toks_sub]

/-! ### Duplication -/

def State.dup (S : Set ι) (N : State ι) : State (ι × Bool) :=
  ⟨N.cuts.flatMap (Cut.dup S),N.roots.map (cell (some ∘ dupV S))⟩

lemma cut_dup_bag (c : Cut ι) :
    bag ((c.dup S).map Cut.val) = spread (twice S) c.val.toks := by
  unfold Cut.dup
  split_ifs with h
  · rw [spread_twice h]
    simp only [List.map_cons,List.map_nil,bag_cons,bag_nil,Cut.val,Cut.map,toks_and,toks_sub,
      spread_add,add_zero]
  · simp only [List.map_cons,List.map_nil,bag_cons,bag_nil,Cut.val,Cut.map,toks_and,toks_dup,
      spread_add,add_zero]

lemma cut_dup_tens (c : Cut ι) {Q : Arm (ι × Bool)} (h : Tens ((c.dup S).map Cut.val) Q) :
    ∃ P, Arms c.val.1 c.val.2 P ∧ Lifted S P Q := by
  unfold Cut.dup at h
  split_ifs at h with k
  · obtain ⟨b,h⟩ : ∃ b, Arms (c.map (subV (copy b))).val.1 (c.map (subV (copy b))).val.2 Q := by
      simp only [List.map_cons,List.map_nil,tens_cons] at h
      rcases h with h|h|⟨_,h,-⟩
      · exact ⟨false,h⟩
      · exact ⟨true,h⟩
      · cases h
    have h : Arms (subV (copy b) c.val).1 (subV (copy b) c.val).2 Q := by
      unfold Cut.val at h ⊢
      rw [subV_and]; exact h
    obtain ⟨P,h,e⟩ := arms_sub.mp h
    exact ⟨P,h,.inl ⟨b,k.mono h.le,e⟩⟩
  · simp only [List.map_cons,List.map_nil,tens_cons] at h
    rcases h with h|⟨_,h,-⟩
    swap
    · cases h
    rcases arms_and.mp h with rfl|h|h
    · refine ⟨_,arms_and.mpr (.inl rfl),.inr ⟨?_,?_⟩⟩
      · simpa only [Cut.val,toks_and] using k
      · exact Prod.ext (toks_dup _) (toks_dup _)
    · obtain ⟨P,h,e⟩ := arms_dup h
      exact ⟨P,arms_and.mpr (.inr (.inl h)),e⟩
    · obtain ⟨P,h,e⟩ := arms_dup h
      exact ⟨P,arms_and.mpr (.inr (.inr h)),e⟩

lemma vals_dup (N : State ι) : (N.dup S).vals =
    N.cuts.flatMap (fun c => (c.dup S).map Cut.val) ++ (live N.roots).map (dupV S) := by
  simp only [State.vals,State.dup,List.map_flatMap,live_cell,List.filterMap_eq_map]

lemma bag_dup (N : State ι) : bag (N.dup S).vals = spread (twice S) (bag N.vals) := by
  rw [vals_dup,bag_append,State.vals,bag_append,spread_add]
  congr 1
  · induction N.cuts with
    | nil => rfl
    | cons c cs ih =>
      rw [List.flatMap_cons,bag_append,cut_dup_bag,ih,List.map_cons,bag_cons,spread_add]
  · rw [List.map_eq_flatMap]
    exact bag_flat fun v _ => by simp [toks_dup]

lemma tens_dup (N : State ι) {Q : Arm (ι × Bool)} (h : Tens (N.dup S).vals Q) :
    ∃ P, Tens N.vals P ∧ Lifted S P Q := by
  rw [vals_dup] at h
  obtain ⟨v,m,h⟩ := h
  rcases List.mem_append.mp m with m|m
  · obtain ⟨c,mc,m⟩ := List.mem_flatMap.mp m
    obtain ⟨P,k,e⟩ := cut_dup_tens c ⟨v,m,h⟩
    exact ⟨P,⟨_,List.mem_append_left _ (List.mem_map_of_mem mc),k⟩,e⟩
  · obtain ⟨w,mw,rfl⟩ := List.mem_map.mp m
    obtain ⟨P,k,e⟩ := arms_dup h
    exact ⟨P,⟨_,List.mem_append_right _ mw,k⟩,e⟩

lemma named_dupS {name : ι → ℕ} {N : State ι} (h : ∀ v ∈ N.vals, Named name v.1 v.2) :
    ∀ v ∈ (N.dup S).vals, Named (name ∘ Prod.fst) v.1 v.2 := by
  intro v m
  rw [vals_dup] at m
  rcases List.mem_append.mp m with m|m
  · obtain ⟨c,mc,m₁⟩ := List.mem_flatMap.mp m
    have k := named_and.mp (h _ (List.mem_append_left _ (List.mem_map_of_mem mc)))
    obtain ⟨d,m₂,rfl⟩ := List.mem_map.mp m₁
    clear m m₁
    unfold Cut.dup at m₂
    split_ifs at m₂
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at m₂
      rcases m₂ with rfl|rfl <;> exact named_and.mpr ⟨named_copy k.1 _,named_copy k.2 _⟩
    · obtain rfl := List.mem_singleton.mp m₂
      exact named_and.mpr ⟨named_dup k.1,named_dup k.2⟩
  · obtain ⟨w,mw,rfl⟩ := List.mem_map.mp m
    exact named_dup (h w (List.mem_append_right _ mw))

/-! ### Deletion -/

def State.prune (S : Set ι) (N : State ι) : State ι :=
  ⟨N.cuts.filterMap (Cut.prune S),N.roots.map (cell (pruneV S))⟩

lemma toks_prune {v : Val ι} (c : ∀ P, Arms v.1 v.2 P → Clean S P) :
    (pruneV S v).elim 0 Perm.Val.toks = keep S v.toks := by
  rw [toks_supp,← supp_prune c]
  unfold pruneV left?
  cases prune S v.1 v.2 <;> rfl

lemma prune_none {v : Val ι} (c : ∀ P, Arms v.1 v.2 P → Clean S P) :
    pruneV S v = none ↔ Within S v.toks := by
  rw [← keep_zero,toks_supp,← supp_prune c,left_none]
  simp [pruneV]

lemma cut_prune_toks {c : Cut ι} (h : ∀ P, Arms c.val.1 c.val.2 P → Clean S P) :
    (c.prune S).elim 0 (fun d => d.val.toks) = keep S c.val.toks := by
  have a := fun P k => h P (arms_and.mpr (.inr (.inl k)))
  have b := fun P k => h P (arms_and.mpr (.inr (.inr k)))
  have k : Within S c.left.toks ↔ Within S c.right.toks := h _ (arms_and.mpr (.inl rfl))
  rw [← prune_none a,← prune_none b] at k
  have e : keep S c.val.toks = keep S c.left.toks + keep S c.right.toks := by
    rw [Cut.val,toks_and]; exact Multiset.filter_add _ _ _
  rw [e,← toks_prune a,← toks_prune b]
  unfold Cut.prune
  cases p : pruneV S c.left with
  | none => rw [k.mp p]; rfl
  | some x =>
    cases q : pruneV S c.right with
    | none => rw [k.mpr q] at p; cases p
    | some y => exact toks_and x y

lemma vals_prune (N : State ι) : (N.prune S).vals =
    N.cuts.filterMap (fun c => (c.prune S).map Cut.val) ++ (live N.roots).filterMap (pruneV S) := by
  simp only [State.vals,State.prune,List.map_filterMap,live_cell]

lemma bag_filterMap {α : Type} (l : List α) (g : α → Option (Val ι)) (h : α → Multiset (Token ι))
    (e : ∀ a ∈ l, (g a).elim 0 Perm.Val.toks = keep S (h a)) :
    bag (l.filterMap g) = keep S (l.map h).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e₁ := e a (by simp)
    have ih := ih fun a m => e a (by simp [m])
    rw [List.map_cons,List.sum_cons]
    have k : keep S (h a + (l.map h).sum) = keep S (h a) + keep S (l.map h).sum :=
      Multiset.filter_add _ _ _
    rw [k,← e₁,← ih]
    cases p : g a with
    | none => rw [List.filterMap_cons_none p]; exact (zero_add _).symm
    | some v => rw [List.filterMap_cons_some p]; rfl

lemma bag_prune {N : State ι} (c : ∀ P, Tens N.vals P → Clean S P) :
    bag (N.prune S).vals = keep S (bag N.vals) := by
  have e : keep S (bag N.vals) = keep S (bag (N.cuts.map Cut.val)) + keep S (bag (live N.roots)) := by
    rw [State.vals,bag_append]; exact Multiset.filter_add _ _ _
  rw [vals_prune,bag_append,e]
  congr 1
  · rw [bag_filterMap (S:=S) N.cuts _ (fun c => c.val.toks) fun d m => ?_]
    · rw [bag,List.map_map]; rfl
    · rw [← cut_prune_toks fun P h => c P ⟨_,List.mem_append_left _ (List.mem_map_of_mem m),h⟩]
      cases d.prune S <;> rfl
  · exact bag_filterMap _ _ _ fun v m => toks_prune fun P h => c P ⟨v,List.mem_append_right _ m,h⟩

lemma arms_pruneV {v w : Val ι} (c : ∀ P, Arms v.1 v.2 P → Clean S P) (e : pruneV S v = some w)
    {Q : Arm ι} (h : Arms w.1 w.2 Q) : ∃ P, Arms v.1 v.2 P ∧ Q = (keep S P.1,keep S P.2) := by
  obtain ⟨t,p,rfl⟩ := Option.map_eq_some_iff.mp e
  exact arms_prune c p h

lemma toks_pruneV {v w : Val ι} (c : ∀ P, Arms v.1 v.2 P → Clean S P) (e : pruneV S v = some w) :
    w.toks = keep S v.toks := by
  have := toks_prune c
  rw [e] at this
  exact this

lemma tens_prune {N : State ι} (c : ∀ P, Tens N.vals P → Clean S P) {Q : Arm ι}
    (h : Tens (N.prune S).vals Q) : ∃ P, Tens N.vals P ∧ Q = (keep S P.1,keep S P.2) := by
  rw [vals_prune] at h
  obtain ⟨v,m,h⟩ := h
  rcases List.mem_append.mp m with m|m
  · obtain ⟨d,md,m⟩ := List.mem_filterMap.mp m
    obtain ⟨e,m₁,rfl⟩ := Option.map_eq_some_iff.mp m
    obtain ⟨x,p,m₂⟩ := Option.bind_eq_some_iff.mp m₁
    obtain ⟨y,q,rfl⟩ := Option.map_eq_some_iff.mp m₂
    have up {P} (k : Arms d.val.1 d.val.2 P) : Tens N.vals P :=
      ⟨_,List.mem_append_left _ (List.mem_map_of_mem md),k⟩
    have a := fun P k => c P (up (arms_and.mpr (.inr (.inl k))))
    have b := fun P k => c P (up (arms_and.mpr (.inr (.inr k))))
    rcases arms_and.mp h with rfl|h|h
    · exact ⟨_,up (arms_and.mpr (.inl rfl)),Prod.ext (toks_pruneV a p) (toks_pruneV b q)⟩
    · obtain ⟨P,k,e⟩ := arms_pruneV a p h
      exact ⟨P,up (arms_and.mpr (.inr (.inl k))),e⟩
    · obtain ⟨P,k,e⟩ := arms_pruneV b q h
      exact ⟨P,up (arms_and.mpr (.inr (.inr k))),e⟩
  · obtain ⟨w,mw,m⟩ := List.mem_filterMap.mp m
    obtain ⟨P,k,e⟩ := arms_pruneV (fun P k => c P ⟨w,List.mem_append_right _ mw,k⟩) m h
    exact ⟨P,⟨w,List.mem_append_right _ mw,k⟩,e⟩

lemma named_pruneS {name : ι → ℕ} {N : State ι} (h : ∀ v ∈ N.vals, Named name v.1 v.2) :
    ∀ v ∈ (N.prune S).vals, Named name v.1 v.2 := by
  have go {v w : Val ι} (n : Named name v.1 v.2) (e : pruneV S v = some w) : Named name w.1 w.2 := by
    obtain ⟨t,p,rfl⟩ := Option.map_eq_some_iff.mp e
    exact named_prune n p
  intro v m
  rw [vals_prune] at m
  rcases List.mem_append.mp m with m|m
  · obtain ⟨d,md,m⟩ := List.mem_filterMap.mp m
    obtain ⟨e,m₁,rfl⟩ := Option.map_eq_some_iff.mp m
    obtain ⟨x,p,m₂⟩ := Option.bind_eq_some_iff.mp m₁
    obtain ⟨y,q,rfl⟩ := Option.map_eq_some_iff.mp m₂
    have k := named_and.mp (h _ (List.mem_append_left _ (List.mem_map_of_mem md)))
    exact named_and.mpr ⟨go k.1 p,go k.2 q⟩
  · obtain ⟨w,mw,m⟩ := List.mem_filterMap.mp m
    exact go (h w (List.mem_append_right _ mw)) m

/-! ## The steps -/

/-- The positive term of a cut has the type of a negated atom or a conjunction. -/
inductive Positive : Formula → Prop
  | atom {a} : Positive (lit a true)
  | tensor {C D : Formula} : Positive (conj C D)

/-- Fresh numbers for the two copies of a wire. -/
def fresh (i : ℕ × Bool) : ℕ := 2 * i.1 + i.2.toNat

lemma fresh_inj : Function.Injective fresh := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  cases b <;> cases d <;> simp [fresh] at h ⊢ <;> omega

def number (u : Token (ℕ × Bool)) : Expansion ℕ := .one (fresh u.1)

/-- McKinley's basic reductions on a net with cuts. The first two rules only change the
order of the cuts and the order of the two trees of a cut. -/
inductive Step : State ℕ → State ℕ → Prop
  | order {cs ds r} (h : cs.Perm ds) : Step ⟨cs,r⟩ ⟨ds,r⟩
  | turn {x y cs r} : Step ⟨⟨x,y⟩ :: cs,r⟩ ⟨⟨y,x⟩ :: cs,r⟩
  /-- Proposition 56. -/
  | logical {a b c d cs r} :
      Step ⟨⟨andVal a b,both c d⟩ :: cs,r⟩ ⟨⟨a,c⟩ :: ⟨b,d⟩ :: cs,r⟩
  /-- Proposition 57. -/
  | yank {a x T cs r} : Step ⟨⟨⟨lit a true,(Expansion.one x : Expansion ℕ)⟩,⟨lit a false,T⟩⟩ :: cs,r⟩
      (State.sub (put x true T) ⟨cs,r⟩)
  /-- Proposition 58. The subnet on the wires of S has t as a root, and its other
  roots are the maximal witnesses and cuts inside S. -/
  | contraction {C : Formula} (_ : Positive C) (c : Contractible C) (s₁ s₂ : Tree ℕ C) (t : Val ℕ) (S : Set ℕ)
      {cs r} (h : Within S t.toks) (k : ∀ u ∈ supp C s₁ + supp C s₂, u.1 ∉ S)
      (V : Subnet S (State.vals ⟨⟨⟨C,contract c s₁ s₂⟩,t⟩ :: cs,r⟩)) :
      Step ⟨⟨⟨C,contract c s₁ s₂⟩,t⟩ :: cs,r⟩ (State.sub number
        ⟨⟨subV (copy false) ⟨C,s₁⟩,subV (copy false) t⟩ ::
          ⟨subV (copy false) ⟨C,s₂⟩,subV (copy true) t⟩ :: cs.flatMap (Cut.dup S),
          r.map (cell (some ∘ dupV S))⟩)
  /-- Proposition 59. The set S contains the wires of the tree that meets the default
  weakening, and every other witness and cut disappears as a whole or keeps both sides. -/
  | weak₁ (a b c : Val ℕ) (D : Formula) (S : Set ℕ) {cs r} (h : Within S b.toks)
      (k : ∀ u ∈ a.toks + c.toks, u.1 ∉ S) (n : ∀ P, Tens (State.vals ⟨cs,r⟩) P → Clean S P) :
      Step ⟨⟨andVal a b,left c D⟩ :: cs,r⟩ ⟨⟨a,c⟩ :: cs.filterMap (Cut.prune S),
        r.map (cell (pruneV S))⟩
  | weak₂ (a b d : Val ℕ) (C : Formula) (S : Set ℕ) {cs r} (h : Within S a.toks)
      (k : ∀ u ∈ b.toks + d.toks, u.1 ∉ S) (n : ∀ P, Tens (State.vals ⟨cs,r⟩) P → Clean S P) :
      Step ⟨⟨andVal a b,right C d⟩ :: cs,r⟩ ⟨⟨b,d⟩ :: cs.filterMap (Cut.prune S),
        r.map (cell (pruneV S))⟩

/-- The conclusion over all roots does not change. -/
theorem Step.conclusion {N M : State ℕ} (h : Step N M) : ctx M.roots = ctx N.roots := by
  cases h with
  | order | turn | logical => rfl
  | yank => exact ctx_cell (fun v w e => by cases e; rfl) _
  | contraction =>
    refine (ctx_cell (fun v w e => by cases e; rfl) _).trans (ctx_cell (fun v w e => ?_) _)
    cases e; rfl
  | weak₁ | weak₂ => exact ctx_cell pruneV_type _

lemma sublist_of_eq {α : Type} {a b : List α} (h : a = b) : a.Sublist b := h ▸ List.Sublist.refl _

/-- The type of the result is a closure: some roots may disappear. -/
theorem Step.closure {N M : State ℕ} (h : Step N M) : M.type.Sublist N.type := by
  cases h with
  | order | turn | logical => exact List.Sublist.refl _
  | @yank _ x T _ r =>
    have e := type_full (f:=subV (put x true T)) (fun _ => rfl) r
    exact sublist_of_eq e
  | @contraction _ _ _ _ _ _ S _ r =>
    have e := (type_full (f:=subV number) (fun _ => rfl) _).trans
      (type_full (f:=dupV S) (fun _ => rfl) r)
    exact sublist_of_eq e
  | weak₁ | weak₂ => exact type_cell pruneV_type _

lemma sub_number (v : Val (ℕ × Bool)) : subV number v = v.rename fresh := by
  have (A) (t : Tree (ℕ × Bool) A) : sub number A t = Tree.rename fresh A t := by
    induction A with
    | lit =>
      simp only [sub,join,Tree.rename,Expansion.map,number,Expansion.one]
      congr 1
      exact Multiset.bind_singleton _ _
    | conj A B ih ik => simp only [sub,Tree.rename,ih,ik]; rfl
    | disj A B ih ik => rcases t with t|t|⟨s,t⟩ <;> simp only [sub,Tree.rename,ih,ik] <;> rfl
  exact congrArg (Sigma.mk v.1) (this v.1 v.2)

lemma raw_number {l : List (Val (ℕ × Bool))} (h : ∃ name, Raw name l) (ne : l ≠ []) :
    ∃ name, Raw name (l.map (subV number)) := by
  have lv {ι : Type} (l : List (Val ι)) : live (l.map Cell.hit) = l := by
    induction l with
    | nil => rfl
    | cons v l ih => exact congrArg _ ih
  have s : Sound (l.map Cell.hit) := ⟨by rwa [lv],by rwa [lv]⟩
  have := (s.tagged fresh_inj).raw
  rw [Compound.live_tag,lv] at this
  simpa only [funext sub_number] using this

lemma fits_dual {a b : Val ι} (h : (⟨a,b⟩ : Cut ι).Fits) : (⟨b,a⟩ : Cut ι).Fits := by
  unfold Cut.Fits at h ⊢
  rw [h,dual_dual]

lemma vals_cons {c : Cut ι} {cs r} : State.vals ⟨c :: cs,r⟩ = c.val :: State.vals ⟨cs,r⟩ := rfl

/-- Propositions 56 to 59: every step keeps typed AC-correct forests. -/
theorem Step.good {N M : State ℕ} (h : Step N M) (g : N.Good) : M.Good := by
  obtain ⟨fit,⟨name,raw⟩,ne⟩ := g
  cases h with
  | order p =>
    refine ⟨fun c m => fit c (p.mem_iff.mpr m),⟨name,raw.perm ((p.map _).append_right _)⟩,?_⟩
    intro e
    exact ne (List.perm_nil.mp (e ▸ (p.map _).append_right _))
  | turn =>
    refine ⟨?_,⟨name,turn_raw raw⟩,by simp [vals_cons]⟩
    intro c m
    rcases List.mem_cons.mp m with rfl|m
    · exact fits_dual (fit _ (by simp))
    · exact fit c (by simp [m])
  | logical =>
    refine ⟨?_,⟨name,logical_raw raw⟩,by simp [vals_cons]⟩
    have k := fit _ List.mem_cons_self
    obtain ⟨p,q⟩ := Formula.disj.inj k
    intro c m
    rcases List.mem_cons.mp m with rfl|m
    · exact p
    rcases List.mem_cons.mp m with rfl|m
    · exact q
    · exact fit c (by simp [m])
  | @yank a x T cs r =>
    rw [vals_cons] at raw
    have both := named_and.mp (raw.named (x:=andVal ⟨lit a true,(Expansion.one x : Expansion ℕ)⟩
      ⟨lit a false,T⟩) List.mem_cons_self)
    have fitT : ∀ y ∈ Expansion.terms T, name y = a := both.2
    have fitx : name x = a := both.1 x (Multiset.mem_singleton_self _)
    have R : Raw name (State.sub (put x true T) ⟨cs,r⟩).vals := by
      rw [State.vals_sub]
      refine yank_raw (s:=true) raw bag_sub (fun Q => tens_sub) ?_
      intro v m
      obtain ⟨w,m',rfl⟩ := List.mem_map.mp m
      refine named_sub (raw.named (List.mem_cons_of_mem _ m')) fun u _ y k => ?_
      rcases put_cases k with ⟨rfl,k₁⟩|rfl
      · rw [fitT y k₁,fitx]
      · rfl
    refine ⟨?_,⟨name,R⟩,?_⟩
    · intro c m
      obtain ⟨d,m',rfl⟩ := List.mem_map.mp m
      exact fit d (by simp [m'])
    · rw [State.vals_sub]
      intro e
      have e := List.map_eq_nil_iff.mp e
      have k := other_end (s:=true) (T:=T) raw
      rw [e] at k
      simp at k
  | @contraction A p c s₁ s₂ t S cs r h k V =>
    rw [vals_cons] at raw V
    have R := contraction_raw c raw h k V (bag_dup (S:=S) ⟨cs,r⟩) (fun Q => tens_dup ⟨cs,r⟩)
      (named_dupS fun v m => raw.named (List.mem_cons_of_mem _ m))
    refine ⟨?_,?_,?_⟩
    · intro d' m'
      obtain ⟨d,m,rfl⟩ := List.mem_map.mp m'
      have k := fit _ List.mem_cons_self
      rcases List.mem_cons.mp m with rfl|m
      · exact k
      rcases List.mem_cons.mp m with rfl|m
      · exact k
      obtain ⟨e,me,m⟩ := List.mem_flatMap.mp m
      have k := fit e (by simp [me])
      unfold Cut.dup at m
      split_ifs at m
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
        rcases m with rfl|rfl <;> exact k
      · obtain rfl := List.mem_singleton.mp m
        exact k
    · rw [State.vals_sub]
      exact raw_number ⟨_,R⟩ (by simp [vals_cons])
    · rw [State.vals_sub]; simp [vals_cons]
  | @weak₁ a b c B S cs r h k n =>
    have away {M : Multiset (Token ℕ)} (h : ∀ u ∈ M, u.1 ∉ S) : keep S M = M :=
      Multiset.filter_eq_self.mpr h
    have ka := away fun u m => k u (Multiset.mem_add.mpr (.inl m))
    have kc := away fun u m => k u (Multiset.mem_add.mpr (.inr m))
    have kb : keep S b.toks = 0 := keep_zero.mpr h
    have add (M N : Multiset (Token ℕ)) : keep S (M + N) = keep S M + keep S N :=
      Multiset.filter_add _ _ _
    rw [vals_cons] at raw
    refine ⟨?_,⟨name,delete_raw (S:=S) raw ?_ ?_ ?_⟩,by simp [vals_cons]⟩
    · intro d m
      rcases List.mem_cons.mp m with rfl|m
      · exact (Formula.disj.inj (fit _ List.mem_cons_self)).1
      obtain ⟨e,me,m⟩ := List.mem_filterMap.mp m
      obtain ⟨x,p,m⟩ := Option.bind_eq_some_iff.mp m
      obtain ⟨y,q,rfl⟩ := Option.map_eq_some_iff.mp m
      have k := fit e (by simp [me])
      unfold Cut.Fits at k ⊢
      rw [pruneV_type _ _ p,pruneV_type _ _ q,k]
    · rw [vals_cons,bag_cons,bag_cons,add]
      refine congrArg₂ _ ?_ (bag_prune (N:=⟨cs,r⟩) n)
      simp only [Cut.val,toks_and,toks_left,add,ka,kb,kc,add_zero]
    · intro Q q
      rw [vals_cons,tens_cons] at q
      simp only [Cut.val] at q
      have self {v : Val ℕ} (hv : ∀ u ∈ v.toks, u.1 ∉ S) (q : Arms v.1 v.2 Q) :
          Q = (keep S Q.1,keep S Q.2) :=
        Prod.ext (away fun u m => hv u (Multiset.mem_of_le q.le (by simp [m]))).symm
          (away fun u m => hv u (Multiset.mem_of_le q.le (by simp [m]))).symm
      rcases q with q|q
      · rcases arms_and.mp q with rfl|q|q
        · refine ⟨((andVal a b).toks,(left c B).toks),
            by rw [tens_cons]; exact .inl (arms_and.mpr (.inl rfl)),?_⟩
          simp only [toks_and,toks_left,add,ka,kb,kc,add_zero]
        · exact ⟨Q,by rw [tens_cons]; exact .inl (arms_and.mpr (.inr (.inl (arms_and.mpr
            (.inr (.inl q)))))),self (fun u m => k u (Multiset.mem_add.mpr (.inl m))) q⟩
        · exact ⟨Q,by rw [tens_cons]; exact .inl (arms_and.mpr (.inr (.inr q))),
            self (fun u m => k u (Multiset.mem_add.mpr (.inr m))) q⟩
      · obtain ⟨P,p,e⟩ := tens_prune (N:=⟨cs,r⟩) n q
        exact ⟨P,by rw [tens_cons]; exact .inr p,e⟩
    · intro v m
      have q := named_and.mp (raw.named List.mem_cons_self)
      rcases List.mem_cons.mp m with rfl|m
      · exact named_and.mpr ⟨(named_and.mp q.1).1,q.2⟩
      · exact named_pruneS (N:=⟨cs,r⟩) (fun v m => raw.named (List.mem_cons_of_mem _ m)) v m
  | @weak₂ a b c B S cs r h k n =>
    have away {M : Multiset (Token ℕ)} (h : ∀ u ∈ M, u.1 ∉ S) : keep S M = M :=
      Multiset.filter_eq_self.mpr h
    have ka := away fun u m => k u (Multiset.mem_add.mpr (.inl m))
    have kc := away fun u m => k u (Multiset.mem_add.mpr (.inr m))
    have kb : keep S a.toks = 0 := keep_zero.mpr h
    have add (M N : Multiset (Token ℕ)) : keep S (M + N) = keep S M + keep S N :=
      Multiset.filter_add _ _ _
    rw [vals_cons] at raw
    refine ⟨?_,⟨name,delete_raw (S:=S) raw ?_ ?_ ?_⟩,by simp [vals_cons]⟩
    · intro d m
      rcases List.mem_cons.mp m with rfl|m
      · exact (Formula.disj.inj (fit _ List.mem_cons_self)).2
      obtain ⟨e,me,m⟩ := List.mem_filterMap.mp m
      obtain ⟨x,p,m⟩ := Option.bind_eq_some_iff.mp m
      obtain ⟨y,q,rfl⟩ := Option.map_eq_some_iff.mp m
      have k := fit e (by simp [me])
      unfold Cut.Fits at k ⊢
      rw [pruneV_type _ _ p,pruneV_type _ _ q,k]
    · rw [vals_cons,bag_cons,bag_cons,add]
      refine congrArg₂ _ ?_ (bag_prune (N:=⟨cs,r⟩) n)
      simp only [Cut.val,toks_and,toks_right,add,ka,kb,kc,zero_add]
    · intro Q q
      rw [vals_cons,tens_cons] at q
      simp only [Cut.val] at q
      have self {v : Val ℕ} (hv : ∀ u ∈ v.toks, u.1 ∉ S) (q : Arms v.1 v.2 Q) :
          Q = (keep S Q.1,keep S Q.2) :=
        Prod.ext (away fun u m => hv u (Multiset.mem_of_le q.le (by simp [m]))).symm
          (away fun u m => hv u (Multiset.mem_of_le q.le (by simp [m]))).symm
      rcases q with q|q
      · rcases arms_and.mp q with rfl|q|q
        · refine ⟨((andVal a b).toks,(right B c).toks),
            by rw [tens_cons]; exact .inl (arms_and.mpr (.inl rfl)),?_⟩
          simp only [toks_and,toks_right,add,ka,kb,kc,zero_add]
        · exact ⟨Q,by rw [tens_cons]; exact .inl (arms_and.mpr (.inr (.inl (arms_and.mpr
            (.inr (.inr q)))))),self (fun u m => k u (Multiset.mem_add.mpr (.inl m))) q⟩
        · exact ⟨Q,by rw [tens_cons]; exact .inl (arms_and.mpr (.inr (.inr q))),
            self (fun u m => k u (Multiset.mem_add.mpr (.inr m))) q⟩
      · obtain ⟨P,p,e⟩ := tens_prune (N:=⟨cs,r⟩) n q
        exact ⟨P,by rw [tens_cons]; exact .inr p,e⟩
    · intro v m
      have q := named_and.mp (raw.named List.mem_cons_self)
      rcases List.mem_cons.mp m with rfl|m
      · exact named_and.mpr ⟨(named_and.mp q.1).2,q.2⟩
      · exact named_pruneS (N:=⟨cs,r⟩) (fun v m => raw.named (List.mem_cons_of_mem _ m)) v m

/-- Any sequence of basic reductions. -/
abbrev Steps := Relation.ReflTransGen Step

theorem Steps.good {N M : State ℕ} (h : Steps N M) (g : N.Good) : M.Good := by
  induction h with
  | refl => exact g
  | tail _ s ih => exact s.good ih

theorem Steps.conclusion {N M : State ℕ} (h : Steps N M) : ctx M.roots = ctx N.roots := by
  induction h with
  | refl => rfl
  | tail _ s ih => exact s.conclusion.trans ih

theorem Steps.closure {N M : State ℕ} (h : Steps N M) : M.type.Sublist N.type := by
  induction h with
  | refl => exact List.Sublist.refl _
  | tail _ s ih => exact s.closure.trans ih

end PWS.LKStar.McKinley
