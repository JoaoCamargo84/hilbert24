import ProofsWithoutSyntax.LKStarG13NetState
import Mathlib.Tactic.Abel

/-!
# G13 I4: McKinley's reductions with ⊤ and ⊥

The rule for constants.

* A witness of ⊤ is a wire with one end. A contraction copies it and a weakening deletes it together
  with the subnet that contains it. No reduction acts on it alone.
* ⊥ has no witness. So a cut of ⊤ against ⊥ has only the tree over ⊤, because ⊥ was introduced by
  weakening. Such a void cut disappears with a set of wires that contains its tree and that every
  other witness and cut avoids on both sides or meets on both sides completely.

`Step.good`: every step keeps correct typed forests. `Step.conclusion` and `Step.closure`: the
conclusion does not change, and some roots may lose their tree.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.G13.Net

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units PWS.LKStar.Units.Formula
open PWS.LKStar.Units.Structural.Perm (Val andVal)
open PWS.LKStar.Units.Structural.Compound (Cell Row live ctx)
open PWS.LKStar.Units.Structural.Wide (bag Raw Paired NoMatching Link Labelled bag_append bag_cons
  bag_nil bag_mem both left right)
open PWS.LKStar.Units.Structural.G13.Dress (dress dress_dual dress_inj)
open PWS.LKStar.McKinley (join Within copy twice spread keep Clean some? number fresh put)

variable {ι κ : Type} {A B : Formula} {S : Set ι} {name : ι → Option ℕ} {l m : List (Val ι)}

/-! ## Maps on rows -/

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
    (Wide.tys (live (r.map (cell f)))).Sublist (Wide.tys (live r)) := by
  rw [live_cell]
  induction live r with
  | nil => simp [Wide.tys]
  | cons v l ih =>
    cases e : f v with
    | none => rw [List.filterMap_cons_none e]; exact ih.trans (List.sublist_cons_self _ _)
    | some w =>
      rw [List.filterMap_cons_some e]
      change (w.1 :: _).Sublist (v.1 :: _)
      rw [h v w e]
      exact ih.cons_cons _

/-- Maps on rows commute with dressing. -/
lemma wear_cell {f : Val ι → Option (Val κ)}
    {g : LKStar.Perm.Val ι → Option (LKStar.Perm.Val κ)} (h : ∀ v, (f v).map wearV = g (wearV v))
    (c : Cell ι) : wearCell (cell f c) = McKinley.cell g (wearCell c) := by
  cases c with
  | gap => rfl
  | hit v =>
    have h := h v
    change wearCell ((f v).elim _ _) = (g (wearV v)).elim _ _
    rw [← h]
    cases f v <;> rfl

lemma wear_row {f : Val ι → Option (Val κ)}
    {g : LKStar.Perm.Val ι → Option (LKStar.Perm.Val κ)} (h : ∀ v, (f v).map wearV = g (wearV v))
    (r : Row ι) : (r.map (cell f)).map wearCell = (r.map wearCell).map (McKinley.cell g) := by
  rw [List.map_map,List.map_map]
  exact List.map_congr_left fun c _ => wear_cell h c

/-! ## The operations on states -/

namespace State

/-- Substitution. -/
def sub (f : Token ι → Expansion κ) (N : State ι) : State κ :=
  ⟨N.cuts.map (Cut.map (subV f)),N.voids.map (cell (some ∘ subV f)),
    N.roots.map (cell (some ∘ subV f))⟩

/-- Duplication of the maximal witnesses and cuts inside S. -/
def dup (S : Set ι) (N : State ι) : State (ι × Bool) :=
  ⟨N.cuts.flatMap (Cut.dup S),N.voids.map (cell (some ∘ dupV S)),
    N.roots.map (cell (some ∘ dupV S))⟩

/-- Deletion of S. -/
def prune (S : Set ι) (N : State ι) : State ι :=
  ⟨N.cuts.filterMap (Cut.prune S),N.voids.map (cell (pruneV S)),N.roots.map (cell (pruneV S))⟩

/-- One more cut. -/
def cons (c : Cut ι) (N : State ι) : State ι := ⟨c :: N.cuts,N.voids,N.roots⟩

lemma vals_cons (c : Cut ι) (N : State ι) : (N.cons c).vals = c.val :: N.vals := rfl

lemma vals_sub (f : Token ι → Expansion κ) (N : State ι) :
    (N.sub f).vals = N.vals.map (subV f) := by
  have e (c : Cut ι) : (c.map (subV f)).val = subV f c.val := by
    apply wearV_inj
    rw [wearV_sub]
    unfold Cut.val
    rw [wearV_and,wearV_and,McKinley.subV_and]
    exact congrArg₂ _ (wearV_sub f _) (wearV_sub f _)
  simp only [vals,sub,List.map_map,← List.map_append,live_cell,
    List.filterMap_eq_map]
  rw [List.map_append,List.map_map]
  exact congrArg (· ++ _) (List.map_congr_left fun c _ => e c)

lemma vals_dup (N : State ι) : (N.dup S).vals =
    N.cuts.flatMap (fun c => (c.dup S).map Cut.val) ++ (live (N.voids ++ N.roots)).map (dupV S) := by
  simp only [vals,dup,List.map_flatMap,← List.map_append,live_cell,List.filterMap_eq_map]

lemma vals_prune (N : State ι) : (N.prune S).vals =
    N.cuts.filterMap (fun c => (c.prune S).map Cut.val) ++
      (live (N.voids ++ N.roots)).filterMap (pruneV S) := by
  simp only [vals,prune,List.map_filterMap,← List.map_append,live_cell]

end State

/-! ## The wires of ⊤ -/

lemma topsV_sub (f : Token ι → Expansion κ) (v : Val ι) : topsV (subV f v) = bump f (topsV v) :=
  tops_sub f v.1 v.2

lemma topsV_dup (v : Val ι) : topsV (dupV S v) = bump (twice S) (topsV v) := tops_dup S v.1 v.2

lemma crown_sub (f : Token ι → Expansion κ) (l : List (Val ι)) :
    crown (l.map (subV f)) = bump f (crown l) := by
  induction l with
  | nil => exact (Multiset.zero_bind _).symm
  | cons v l ih => rw [List.map_cons,crown_cons,crown_cons,bump_add,ih,topsV_sub]

lemma crown_cut_dup (c : Cut ι) : crown ((c.dup S).map Cut.val) = bump (twice S) (topsV c.val) := by
  unfold Cut.dup
  split_ifs with h
  · have k : ∀ x ∈ topsV c.val, x ∈ S := fun x m => h (x,false) (tops_mem m)
    rw [bump_twice k]
    simp only [List.map_cons,List.map_nil,crown_cons,crown_nil,Cut.val,Cut.map,tops_and,topsV_sub,
      bump_add,add_zero]
  · simp only [List.map_cons,List.map_nil,crown_cons,crown_nil,Cut.val,Cut.map,tops_and,topsV_dup,
      bump_add,add_zero]

lemma crown_dup (N : State ι) : crown (N.dup S).vals = bump (twice S) (crown N.vals) := by
  rw [State.vals_dup,crown_app,State.vals,crown_app,bump_add]
  congr 1
  · induction N.cuts with
    | nil => exact (Multiset.zero_bind _).symm
    | cons c cs ih =>
      rw [List.flatMap_cons,crown_app,crown_cut_dup,ih,List.map_cons,crown_cons,bump_add]
  · induction live (N.voids ++ N.roots) with
    | nil => exact (Multiset.zero_bind _).symm
    | cons v l ih => rw [List.map_cons,crown_cons,crown_cons,bump_add,ih,topsV_dup]

lemma topsV_prune {v : Val ι} (c : ∀ P, Arms v.1 v.2 P → Clean S P) :
    (pruneV S v).elim 0 topsV = (topsV v).filter (· ∉ S) := by
  refine Eq.trans ?_ (tops_prune c)
  unfold pruneV tops?
  cases prune S v.1 v.2 <;> rfl

lemma pruneV_none {v : Val ι} (c : ∀ P, Arms v.1 v.2 P → Clean S P) :
    pruneV S v = none ↔ Within S v.toks := by
  rw [toks_supp,← prune_none c]
  simp [pruneV]

lemma arms_and {x y : Val ι} {P : McKinley.Arm ι} : Arms (andVal x y).1 (andVal x y).2 P ↔
    P = (x.toks,y.toks) ∨ Arms x.1 x.2 P ∨ Arms y.1 y.2 P := by
  have e := wearV_and x y
  have : Arms (andVal x y).1 (andVal x y).2 P ↔
      McKinley.Arms (LKStar.Perm.andVal (wearV x) (wearV y)).1
        (LKStar.Perm.andVal (wearV x) (wearV y)).2 P := by rw [← e]; rfl
  rw [this,McKinley.arms_and,toks_wear,toks_wear]
  rfl

lemma crown_cut_prune {c : Cut ι} (h : ∀ P, Arms c.val.1 c.val.2 P → Clean S P) :
    (c.prune S).elim 0 (fun d => topsV d.val) = (topsV c.val).filter (· ∉ S) := by
  have a := fun P k => h P (arms_and.mpr (.inr (.inl k)))
  have b := fun P k => h P (arms_and.mpr (.inr (.inr k)))
  have k : Within S c.left.toks ↔ Within S c.right.toks := h _ (arms_and.mpr (.inl rfl))
  rw [← pruneV_none a,← pruneV_none b] at k
  unfold Cut.prune Cut.val
  rw [tops_and,Multiset.filter_add,← topsV_prune a,← topsV_prune b]
  cases p : pruneV S c.left with
  | none => rw [k.mp p]; rfl
  | some x =>
    cases q : pruneV S c.right with
    | none => rw [k.mpr q] at p; cases p
    | some y => exact tops_and x y

lemma crown_filterMap {α : Type} (l : List α) (g : α → Option (Val ι)) (h : α → Multiset ι)
    (e : ∀ a ∈ l, (g a).elim 0 topsV = (h a).filter (· ∉ S)) :
    crown (l.filterMap g) = ((l.map h).sum).filter (· ∉ S) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e₁ := e a (by simp)
    have ih := ih fun a m => e a (by simp [m])
    rw [List.map_cons,List.sum_cons,Multiset.filter_add,← e₁,← ih]
    cases p : g a with
    | none => rw [List.filterMap_cons_none p]; exact (zero_add _).symm
    | some v => rw [List.filterMap_cons_some p]; rfl

lemma crown_prune {N : State ι} (c : ∀ P, Tens N.vals P → Clean S P) :
    crown (N.prune S).vals = (crown N.vals).filter (· ∉ S) := by
  have up {v : Val ι} (m : v ∈ N.vals) {P} (h : Arms v.1 v.2 P) : Tens N.vals P :=
    ⟨wearV v,List.mem_map_of_mem m,h⟩
  rw [State.vals_prune,crown_app,State.vals,crown_app,Multiset.filter_add]
  congr 1
  · rw [crown_filterMap (S:=S) N.cuts _ (fun c => topsV c.val) fun d m => ?_]
    · rw [crown,List.map_map]; rfl
    · rw [← crown_cut_prune fun P h =>
        c P (up (List.mem_append_left _ (List.mem_map_of_mem m)) h)]
      cases d.prune S <;> rfl
  · exact crown_filterMap _ _ _ fun v m => topsV_prune fun P h => c P (up (List.mem_append_right _ m) h)

/-! ## The spare root -/

lemma spare_map {f : LKStar.Perm.Val ι → Option (LKStar.Perm.Val κ)} {g : Multiset ι → Multiset κ}
    (z : g 0 = 0) (h : ∀ (E : Multiset ι) (e : E ≠ 0), (f ⟨.lit 0 true,(⟨E,e⟩ : Expansion ι)⟩) =
      if k : g E ≠ 0 then some ⟨.lit 0 true,(⟨g E,k⟩ : Expansion κ)⟩ else none) (E : Multiset ι) :
    McKinley.cell f (spare E) = spare (g E) := by
  unfold spare
  split_ifs with a b b
  · change (f _).elim _ _ = _
    rw [h E a,dite_eq_left b]; rfl
  · change (f _).elim _ _ = _
    rw [h E a,dite_eq_right b]; rfl
  · rw [not_not.mp a] at b; exact (b z).elim
  · rfl

lemma spare_sub {f : Token ι → Expansion κ} {E : Multiset ι}
    (h : ∀ x ∈ E, f (x,true) = f (x,false)) :
    McKinley.cell (some ∘ McKinley.subV f) (spare E) = spare (bump f E) := by
  have : bump f E = E.bind fun x => (f (x,true)).terms :=
    Multiset.bind_congr fun x m => by rw [h x m]
  rw [this]
  refine spare_map (g:=fun E => E.bind fun x => (f (x,true)).terms) (Multiset.zero_bind _) ?_ E
  intro E e
  have k : (E.bind fun x => (f (x,true)).terms) ≠ 0 :=
    (join (⟨E,e⟩ : Expansion ι) fun x => f (x,true)).nonempty
  rw [dite_eq_left k]
  rfl

lemma spare_dup {E : Multiset ι} :
    McKinley.cell (some ∘ McKinley.dupV S) (spare E) = spare (bump (twice S) E) := by
  have : McKinley.cell (some ∘ McKinley.dupV S) (spare E) =
      McKinley.cell (some ∘ McKinley.subV (twice S)) (spare E) := by
    unfold spare
    split_ifs <;> rfl
  rw [this]
  exact spare_sub fun x _ => rfl

lemma spare_prune {E : Multiset ι} :
    McKinley.cell (McKinley.pruneV S) (spare E) = spare (E.filter (· ∉ S)) := by
  refine spare_map (g:=fun E => E.filter (· ∉ S)) (Multiset.filter_zero _) ?_ E
  intro E e
  change Option.map _ (some? _) = _
  unfold some?
  by_cases k : E.filter (· ∉ S) = 0
  · rw [dite_eq_right (not_not.mpr k),dite_eq_right (not_not.mpr k)]; rfl
  · rw [dite_eq_left k,dite_eq_left k]; rfl

/-! ## Dressing commutes with the operations -/

lemma dress_row {f : Val ι → Option (Val κ)}
    {g : LKStar.Perm.Val ι → Option (LKStar.Perm.Val κ)} (h : ∀ v, (f v).map wearV = g (wearV v))
    {E : Multiset ι} {E' : Multiset κ} (s : McKinley.cell g (spare E) = spare E') (v r : Row ι) :
    (v.map (cell f) ++ r.map (cell f)).map wearCell ++ [spare E'] =
      ((v ++ r).map wearCell ++ [spare E]).map (McKinley.cell g) := by
  rw [← s,← List.map_append,wear_row h]
  exact (List.map_append (l₂:=[spare E])).symm

namespace State

/-- The net without constants, with a given set of wires at the spare root. -/
def over (N : State ι) (E : Multiset ι) : McKinley.State ι :=
  ⟨N.cuts.map Cut.wear,(N.voids ++ N.roots).map wearCell ++ [spare E]⟩

lemma over_crown (N : State ι) : N.over (crown N.vals) = N.dress := rfl

lemma over_vals (N : State ι) (E : Multiset ι) :
    (N.over E).vals = N.vals.map wearV ++ LKStar.Compound.live [spare E] := by
  change (N.cuts.map Cut.wear).map McKinley.Cut.val ++ LKStar.Compound.live (_ ++ [_]) = _
  rw [LKStar.Compound.live_app,live_wear,vals,List.map_append,List.append_assoc,List.map_map,
    List.map_map]
  exact congrArg (· ++ _) (List.map_congr_left fun c _ => c.wear_val)

lemma tens_over {N : State ι} {E : Multiset ι} {P : McKinley.Arm ι} :
    McKinley.Tens (N.over E).vals P ↔ Tens N.vals P := by
  rw [over_vals]
  constructor
  · rintro ⟨v,m,h⟩
    rcases List.mem_append.mp m with m|m
    · exact ⟨v,m,h⟩
    · exact (tens_spare ⟨v,m,h⟩).elim
  · rintro ⟨v,m,h⟩
    exact ⟨v,List.mem_append_left _ m,h⟩

lemma over_sub {f : Token ι → Expansion κ} (N : State ι) {E : Multiset ι}
    (h : ∀ x ∈ E, f (x,true) = f (x,false)) :
    McKinley.State.sub f (N.over E) = (N.sub f).over (bump f E) := by
  refine congrArg₂ McKinley.State.mk ?_ ?_
  · change (N.cuts.map _).map _ = (N.cuts.map _).map _
    rw [List.map_map,List.map_map]
    exact List.map_congr_left fun c _ => by
      simp only [Function.comp_apply,Cut.wear,Cut.map,McKinley.Cut.map,wearV_sub]
  · exact (dress_row (f:=some ∘ subV f) (g:=some ∘ McKinley.subV f)
      (fun v => congrArg some (wearV_sub f v)) (spare_sub h) _ _).symm

lemma over_dup (N : State ι) (E : Multiset ι) :
    (⟨(N.over E).cuts.flatMap (McKinley.Cut.dup S),
      (N.over E).roots.map (McKinley.cell (some ∘ McKinley.dupV S))⟩ : McKinley.State (ι × Bool)) =
      (N.dup S).over (bump (twice S) E) := by
  refine congrArg₂ McKinley.State.mk ?_ ?_
  · change (N.cuts.map _).flatMap _ = (N.cuts.flatMap _).map _
    rw [List.map_flatMap,List.flatMap_map]
    exact List.flatMap_congr fun c _ => c.wear_dup.symm
  · exact (dress_row (f:=some ∘ dupV S) (g:=some ∘ McKinley.dupV S)
      (fun v => congrArg some (wearV_dup v)) spare_dup _ _).symm

lemma over_prune (N : State ι) (E : Multiset ι) :
    (N.over E).prune S = (N.prune S).over (E.filter (· ∉ S)) := by
  refine congrArg₂ McKinley.State.mk ?_ ?_
  · change (N.cuts.map _).filterMap _ = (N.cuts.filterMap _).map _
    rw [List.map_filterMap,List.filterMap_map]
    exact List.filterMap_congr fun c _ => c.wear_prune.symm
  · exact (dress_row (fun v => wearV_prune v) spare_prune _ _).symm

lemma dress_prune {N : State ι} (c : ∀ P, Tens N.vals P → Clean S P) :
    (N.prune S).dress = N.dress.prune S := by
  rw [← over_crown,← over_crown,over_prune,crown_prune c]

end State

/-! ## The reductions -/

/-- The positive formulas with a witness. -/
inductive Positive : Formula → Prop
  | atom {a} : Positive (lit a true)
  | tensor {C D : Formula} : Positive (conj C D)

/-- McKinley's basic reductions for nets with constants. The first two rules only change the order
of the cuts and the order of the two trees of a cut. -/
inductive Step : State ℕ → State ℕ → Prop
  | order {cs ds v r} (h : cs.Perm ds) : Step ⟨cs,v,r⟩ ⟨ds,v,r⟩
  | turn {x y cs v r} : Step ⟨⟨x,y⟩ :: cs,v,r⟩ ⟨⟨y,x⟩ :: cs,v,r⟩
  /-- Proposition 56. -/
  | logical {a b c d cs v r} :
      Step ⟨⟨andVal a b,both c d⟩ :: cs,v,r⟩ ⟨⟨a,c⟩ :: ⟨b,d⟩ :: cs,v,r⟩
  /-- Proposition 57. -/
  | yank {a x T cs v r} : Step ⟨⟨⟨lit a true,(Expansion.one x : Expansion ℕ)⟩,⟨lit a false,T⟩⟩ :: cs,v,r⟩
      (State.sub (put x true T) ⟨cs,v,r⟩)
  /-- Proposition 58. The wires of ⊤ inside S are copied with S. -/
  | contraction {C : Formula} (p : Positive C) (c : Contractible C) (s₁ s₂ : Tree ℕ C) (t : Val ℕ)
      (S : Set ℕ) {cs v r} (h : Within S t.toks) (k : ∀ u ∈ supp C s₁ + supp C s₂, u.1 ∉ S)
      (V : Subnet S (State.vals ⟨⟨⟨C,contract c s₁ s₂⟩,t⟩ :: cs,v,r⟩)) :
      Step ⟨⟨⟨C,contract c s₁ s₂⟩,t⟩ :: cs,v,r⟩ (State.sub number
        (((State.dup S ⟨cs,v,r⟩).cons ⟨subV (copy false) ⟨C,s₂⟩,subV (copy true) t⟩).cons
          ⟨subV (copy false) ⟨C,s₁⟩,subV (copy false) t⟩))
  /-- Proposition 59. The wires of ⊤ inside S are deleted with S. -/
  | weak₁ (a b c : Val ℕ) (D : Formula) (S : Set ℕ) {cs v r} (h : Within S b.toks)
      (k : ∀ u ∈ a.toks + c.toks, u.1 ∉ S) (n : ∀ P, Tens (State.vals ⟨cs,v,r⟩) P → Clean S P) :
      Step ⟨⟨andVal a b,left c D⟩ :: cs,v,r⟩ ((State.prune S ⟨cs,v,r⟩).cons ⟨a,c⟩)
  | weak₂ (a b d : Val ℕ) (C : Formula) (S : Set ℕ) {cs v r} (h : Within S a.toks)
      (k : ∀ u ∈ b.toks + d.toks, u.1 ∉ S) (n : ∀ P, Tens (State.vals ⟨cs,v,r⟩) P → Clean S P) :
      Step ⟨⟨andVal a b,right C d⟩ :: cs,v,r⟩ ((State.prune S ⟨cs,v,r⟩).cons ⟨b,d⟩)
  /-- **The rule for ⊥.** The void cuts disappear with a set of wires that contains their trees. -/
  | void (S : Set ℕ) {N : State ℕ} (ne : live N.voids ≠ []) (w : ∀ t ∈ live N.voids, Within S t.toks)
      (n : ∀ P, Tens N.vals P → Clean S P) (k : ∃ u ∈ bag N.vals, u.1 ∉ S) : Step N (N.prune S)

/-- The conclusion over all roots does not change. -/
theorem Step.conclusion {N M : State ℕ} (h : Step N M) : ctx M.roots = ctx N.roots := by
  cases h with
  | order | turn | logical => rfl
  | yank => exact ctx_cell (fun v w e => by cases e; rfl) _
  | contraction =>
    refine (ctx_cell (fun v w e => by cases e; rfl) _).trans (ctx_cell (fun v w e => ?_) _)
    cases e; rfl
  | weak₁ | weak₂ | void => exact ctx_cell pruneV_type _

/-- The type of the result is a closure: some roots may lose their tree. -/
theorem Step.closure {N M : State ℕ} (h : Step N M) : M.type.Sublist N.type := by
  cases h with
  | order | turn | logical => exact List.Sublist.refl _
  | yank => exact type_cell (fun v w e => by cases e; rfl) _
  | contraction =>
    refine (type_cell (fun v w e => by cases e; rfl) _).trans (type_cell (fun v w e => ?_) _)
    cases e; rfl
  | weak₁ | weak₂ | void => exact type_cell pruneV_type _

/-! ## The reductions without constants -/

lemma wearV_both (c d : Val ι) : wearV (both c d) = LKStar.Image.both (wearV c) (wearV d) := rfl
lemma wearV_left (c : Val ι) (D : Formula) :
    wearV (left c D) = LKStar.Image.left (wearV c) (dress D) := rfl
lemma wearV_right (d : Val ι) (C : Formula) :
    wearV (right C d) = LKStar.Image.right (dress C) (wearV d) := rfl

lemma tops_both (c d : Val ι) : topsV (both c d) = topsV c + topsV d := rfl

lemma positive_dress {C : Formula} (p : Positive C) : McKinley.Positive (dress C) := by
  cases p with
  | atom => exact .atom
  | tensor => exact .tensor

/-- A contracted positive tree is a sum on both sides. -/
lemma contract_wear {C : Formula} (p : Positive C) (c : Contractible C) :
    ∃ c' : LKStar.Contractible (dress C), ∀ s t : Tree ι C,
      wear C (contract c s t) = LKStar.contract c' (wear C s) (wear C t) := by
  cases p with
  | atom => cases c with | atom => exact ⟨.atom,fun _ _ => rfl⟩
  | tensor =>
    cases c with
    | tensor => exact ⟨.tensor,fun _ _ => PWS.LKStar.Hughes.terms_ext (Multiset.map_add _ _ _)⟩

lemma tops_contract {C : Formula} (p : Positive C) (c : Contractible C) (s t : Tree ι C) :
    tops C (contract c s t) = tops C s + tops C t := by
  cases p with
  | atom => cases c; rfl
  | tensor => cases c; exact Multiset.add_bind _ _ _

lemma dress_cons (c : Cut ι) (N : State ι) {E : Multiset ι}
    (e : E = topsV c.left + topsV c.right + crown N.vals) :
    (N.cons c).dress = ⟨c.wear :: (N.over E).cuts,(N.over E).roots⟩ := by
  have : crown (N.cons c).vals = E := by
    rw [State.vals_cons,crown_cons,Cut.val,tops_and,e]
  rw [← this]; rfl

lemma wear_and (a b c : Val ι) : Cut.wear ⟨andVal a b,c⟩ =
    (⟨LKStar.Perm.andVal (wearV a) (wearV b),wearV c⟩ : McKinley.Cut ι) :=
  congrArg (McKinley.Cut.mk · _) (wearV_and a b)

/-- A net without constants with a first cut and the wires E at the spare root. -/
def State.first (R : State ι) (E : Multiset ι) (c : McKinley.Cut ι) : McKinley.State ι :=
  ⟨c :: (R.over E).cuts,(R.over E).roots⟩

lemma dress_turn (x y : Val ι) (R : State ι) : ∃ E,
    (R.cons ⟨x,y⟩).dress = R.first E ⟨wearV x,wearV y⟩ ∧
    (R.cons ⟨y,x⟩).dress = R.first E ⟨wearV y,wearV x⟩ :=
  ⟨_,dress_cons ⟨x,y⟩ R rfl,dress_cons ⟨y,x⟩ R (by rw [add_comm (topsV x)])⟩

lemma dress_logical (a b c d : Val ι) (R : State ι) : ∃ E,
    (R.cons ⟨andVal a b,both c d⟩).dress = R.first E ⟨LKStar.Perm.andVal (wearV a) (wearV b),
      LKStar.Image.both (wearV c) (wearV d)⟩ ∧
    ((R.cons ⟨b,d⟩).cons ⟨a,c⟩).dress =
      ⟨⟨wearV a,wearV c⟩ :: ⟨wearV b,wearV d⟩ :: (R.over E).cuts,(R.over E).roots⟩ := by
  have p := dress_cons ⟨andVal a b,both c d⟩ R rfl
  rw [wear_and] at p
  refine ⟨_,p,dress_cons ⟨a,c⟩ (R.cons ⟨b,d⟩) ?_⟩
  rw [State.vals_cons,crown_cons,Cut.val,tops_and,tops_and,tops_both]
  abel

lemma dress_yank {a x : ℕ} {T : Expansion ℕ} {R : State ℕ} (nx : ∀ y ∈ crown R.vals, y ≠ x) :
    (R.cons ⟨⟨lit a true,(Expansion.one x : Expansion ℕ)⟩,⟨lit a false,T⟩⟩).dress =
      R.first (crown R.vals) ⟨⟨.lit (a + 1) true,(Expansion.one x : Expansion ℕ)⟩,
        ⟨.lit (a + 1) false,T⟩⟩ ∧
    (R.sub (put x true T)).dress = McKinley.State.sub (put x true T) (R.over (crown R.vals)) := by
  refine ⟨dress_cons _ R ?_,?_⟩
  · change _ = 0 + 0 + _
    rw [zero_add,zero_add]
  · rw [State.over_sub,← State.over_crown,State.vals_sub,crown_sub]
    intro y m
    have one {b : Bool} : put x true (T : Expansion ℕ) (y,b) = .one y :=
      ite_eq_right fun e => nx y m (congrArg Prod.fst e)
    exact one.trans one.symm

/-- The net after a contraction. -/
def State.split (R : State ℕ) (S : Set ℕ) {C : Formula} (s₁ s₂ : Tree ℕ C) (t : Val ℕ) : State ℕ :=
  State.sub number (((R.dup S).cons ⟨subV (copy false) ⟨C,s₂⟩,subV (copy true) t⟩).cons
    ⟨subV (copy false) ⟨C,s₁⟩,subV (copy false) t⟩)

lemma dress_split {S : Set ℕ} {C : Formula} (p : Positive C) (c : Contractible C) (s₁ s₂ : Tree ℕ C)
    (t : Val ℕ) (R : State ℕ) : ∃ (E : Multiset ℕ) (c' : LKStar.Contractible (dress C)),
    (R.cons ⟨⟨C,contract c s₁ s₂⟩,t⟩).dress =
      R.first E ⟨⟨dress C,LKStar.contract c' (wear C s₁) (wear C s₂)⟩,wearV t⟩ ∧
    (Within S t.toks → (∀ u ∈ supp C s₁ + supp C s₂, u.1 ∉ S) → (R.split S s₁ s₂ t).dress =
      McKinley.State.sub number
        ⟨⟨McKinley.subV (copy false) ⟨dress C,wear C s₁⟩,McKinley.subV (copy false) (wearV t)⟩ ::
          ⟨McKinley.subV (copy false) ⟨dress C,wear C s₂⟩,McKinley.subV (copy true) (wearV t)⟩ ::
          (R.over E).cuts.flatMap (McKinley.Cut.dup S),
          (R.over E).roots.map (McKinley.cell (some ∘ McKinley.dupV S))⟩) := by
  obtain ⟨c',ec⟩ := contract_wear (ι:=ℕ) p c
  have a := dress_cons ⟨⟨C,contract c s₁ s₂⟩,t⟩ R rfl
  set E := topsV ⟨C,contract c s₁ s₂⟩ + topsV t + crown R.vals with hE
  have w : Cut.wear ⟨⟨C,contract c s₁ s₂⟩,t⟩ =
      (⟨⟨dress C,LKStar.contract c' (wear C s₁) (wear C s₂)⟩,wearV t⟩ : McKinley.Cut ℕ) := by
    unfold Cut.wear wearV; simp only [ec]
  rw [w] at a
  refine ⟨E,c',a,fun h k => ?_⟩
  have out : ∀ x ∈ tops C s₁ + tops C s₂, x ∉ S := fun x m =>
    k (x,false) (Multiset.mem_add.mpr ((Multiset.mem_add.mp m).imp tops_mem tops_mem))
  have inn : ∀ x ∈ topsV t, x ∈ S := fun x m => h (x,false) (tops_mem m)
  have tot : bump (twice S) E =
      topsV (subV (copy false) ⟨C,s₁⟩) + topsV (subV (copy false) t) +
        (topsV (subV (copy false) ⟨C,s₂⟩) + topsV (subV (copy true) t) + crown (R.dup S).vals) := by
    have z : topsV (⟨C,contract c s₁ s₂⟩ : Val ℕ) = tops C s₁ + tops C s₂ := tops_contract p c s₁ s₂
    rw [hE,z,bump_add,bump_add,bump_once out,bump_twice inn,bump_add,crown_dup]
    simp only [topsV_sub]
    change bump _ (topsV ⟨C,s₁⟩) + bump _ (topsV ⟨C,s₂⟩) + _ + _ = _
    abel
  have b := dress_cons ⟨subV (copy false) ⟨C,s₁⟩,subV (copy false) t⟩
    ((R.dup S).cons ⟨subV (copy false) ⟨C,s₂⟩,subV (copy true) t⟩) (E:=bump (twice S) E) (by
      rw [State.vals_cons,crown_cons,Cut.val,tops_and]; exact tot)
  have d := State.over_dup (S:=S) R E
  have f : McKinley.State.sub number (State.dress (((R.dup S).cons
        ⟨subV (copy false) ⟨C,s₂⟩,subV (copy true) t⟩).cons
          ⟨subV (copy false) ⟨C,s₁⟩,subV (copy false) t⟩)) = (R.split S s₁ s₂ t).dress := by
    rw [← State.over_crown,State.over_sub _ fun _ _ => rfl,← crown_sub,← State.vals_sub]
    rfl
  rw [← f,b]
  refine congrArg (McKinley.State.sub number)
    (congrArg₂ McKinley.State.mk ?_ (congrArg McKinley.State.roots d).symm)
  refine congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ (congrArg McKinley.State.cuts d).symm)
  · exact congrArg₂ McKinley.Cut.mk (wearV_sub _ _) (wearV_sub _ _)
  · exact congrArg₂ McKinley.Cut.mk (wearV_sub _ _) (wearV_sub _ _)

lemma dress_weak₁ (a b c : Val ι) (D : Formula) (R : State ι) : ∃ E,
    (R.cons ⟨andVal a b,left c D⟩).dress = R.first E ⟨LKStar.Perm.andVal (wearV a) (wearV b),
      LKStar.Image.left (wearV c) (dress D)⟩ ∧
    (Within S b.toks → (∀ u ∈ a.toks + c.toks, u.1 ∉ S) → (∀ P, Tens R.vals P → Clean S P) →
      ((R.prune S).cons ⟨a,c⟩).dress = ⟨⟨wearV a,wearV c⟩ :: (R.over E).cuts.filterMap (McKinley.Cut.prune S),
        (R.over E).roots.map (McKinley.cell (McKinley.pruneV S))⟩) := by
  have p := dress_cons ⟨andVal a b,left c D⟩ R rfl
  rw [wear_and] at p
  refine ⟨_,p,fun h k n => ?_⟩
  set E := topsV (andVal a b) + topsV (left c D) + crown R.vals with hE
  have ia : ∀ x ∈ topsV a + topsV c, x ∉ S := fun x m =>
    k (x,false) (Multiset.mem_add.mpr ((Multiset.mem_add.mp m).imp tops_mem tops_mem))
  have ib : ∀ x ∈ topsV b, x ∈ S := fun x m => h (x,false) (tops_mem m)
  have tot : E.filter (· ∉ S) = topsV a + topsV c + crown (R.prune S).vals := by
    have e₁ : (topsV a + topsV c).filter (· ∉ S) = topsV a + topsV c := Multiset.filter_eq_self.mpr ia
    have e₂ : (topsV b).filter (· ∉ S) = 0 :=
      Multiset.filter_eq_nil.mpr fun x m => not_not.mpr (ib x m)
    have e₃ : topsV (left c D) = topsV c := rfl
    rw [Multiset.filter_add] at e₁
    rw [hE,tops_and,e₃,crown_prune n,Multiset.filter_add,Multiset.filter_add,Multiset.filter_add,
      e₂,add_zero,e₁]
  rw [dress_cons ⟨a,c⟩ (R.prune S) (E:=E.filter (· ∉ S)) tot,← State.over_prune (S:=S) R E]
  rfl

lemma dress_weak₂ (a b c : Val ι) (D : Formula) (R : State ι) : ∃ E,
    (R.cons ⟨andVal a b,right D c⟩).dress = R.first E ⟨LKStar.Perm.andVal (wearV a) (wearV b),
      LKStar.Image.right (dress D) (wearV c)⟩ ∧
    (Within S a.toks → (∀ u ∈ b.toks + c.toks, u.1 ∉ S) → (∀ P, Tens R.vals P → Clean S P) →
      ((R.prune S).cons ⟨b,c⟩).dress = ⟨⟨wearV b,wearV c⟩ :: (R.over E).cuts.filterMap (McKinley.Cut.prune S),
        (R.over E).roots.map (McKinley.cell (McKinley.pruneV S))⟩) := by
  have p := dress_cons ⟨andVal a b,right D c⟩ R rfl
  rw [wear_and] at p
  refine ⟨_,p,fun h k n => ?_⟩
  set E := topsV (andVal a b) + topsV (right D c) + crown R.vals with hE
  have ia : ∀ x ∈ topsV b + topsV c, x ∉ S := fun x m =>
    k (x,false) (Multiset.mem_add.mpr ((Multiset.mem_add.mp m).imp tops_mem tops_mem))
  have ib : ∀ x ∈ topsV a, x ∈ S := fun x m => h (x,false) (tops_mem m)
  have tot : E.filter (· ∉ S) = topsV b + topsV c + crown (R.prune S).vals := by
    have e₁ : (topsV b + topsV c).filter (· ∉ S) = topsV b + topsV c := Multiset.filter_eq_self.mpr ia
    have e₂ : (topsV a).filter (· ∉ S) = 0 :=
      Multiset.filter_eq_nil.mpr fun x m => not_not.mpr (ib x m)
    have e₃ : topsV (right D c) = topsV c := rfl
    rw [Multiset.filter_add] at e₁
    rw [hE,tops_and,e₃,crown_prune n,Multiset.filter_add,Multiset.filter_add,Multiset.filter_add,
      e₂,zero_add,e₁]
  rw [dress_cons ⟨b,c⟩ (R.prune S) (E:=E.filter (· ∉ S)) tot,← State.over_prune (S:=S) R E]
  rfl

/-- The wire of the positive literal is no wire of ⊤. -/
lemma yank_apart {a x : ℕ} {T : Expansion ℕ} {R : State ℕ}
    (g : (R.cons ⟨⟨lit a true,(Expansion.one x : Expansion ℕ)⟩,⟨lit a false,T⟩⟩).Good) :
    ∀ y ∈ crown R.vals, y ≠ x := by
  obtain ⟨name,raw⟩ := g.raw
  have nm : ∀ w ∈ (R.cons ⟨⟨lit a true,(Expansion.one x : Expansion ℕ)⟩,⟨lit a false,T⟩⟩).vals,
      Named name w.1 w.2 := fun w m => (labelled_iff w.1 w.2).mp (raw.labels w m)
  have fx : name x = some a := by
    have := nm _ List.mem_cons_self
    exact (this _ (Multiset.mem_singleton_self _)).1 x (Multiset.mem_singleton_self _)
  intro y m e
  have k := crown_none (fun v m => nm v (List.mem_cons_of_mem _ m)) m
  rw [e,fx] at k; cases k

lemma supp_split {C : Formula} (s₁ s₂ : Tree ι C) :
    McKinley.supp (dress C) (wear C s₁) + McKinley.supp (dress C) (wear C s₂) =
      supp C s₁ + supp C s₂ := by rw [supp_wear,supp_wear]

/-- **Every step on cuts is a step without constants.** -/
theorem Step.simulates {N M : State ℕ} (h : Step N M) (g : N.Good) :
    McKinley.Step N.dress M.dress ∨ ∃ S, M = N.prune S ∧ (∀ P, Tens N.vals P → Clean S P) ∧
      ∃ u ∈ bag N.vals, u.1 ∉ S := by
  cases h with
  | @order cs ds v r p =>
    refine .inl ?_
    have e : crown (State.vals ⟨cs,v,r⟩) = crown (State.vals ⟨ds,v,r⟩) :=
      crown_perm ((p.map _).append_right _)
    rw [← State.over_crown,← State.over_crown,e]
    exact .order (p.map _)
  | @turn x y cs v r =>
    obtain ⟨E,p,q⟩ := dress_turn x y ⟨cs,v,r⟩
    exact .inl ((iff_of_eq (congrArg₂ McKinley.Step p q)).mpr .turn)
  | @logical a b c d cs v r =>
    obtain ⟨E,p,q⟩ := dress_logical a b c d ⟨cs,v,r⟩
    exact .inl ((iff_of_eq (congrArg₂ McKinley.Step p q)).mpr .logical)
  | @yank a x T cs v r =>
    obtain ⟨p,q⟩ := dress_yank (a:=a) (T:=T) (R:=⟨cs,v,r⟩) (yank_apart (R:=⟨cs,v,r⟩) g)
    exact .inl ((iff_of_eq (congrArg₂ McKinley.Step p q)).mpr .yank)
  | @contraction C p c s₁ s₂ t S cs v r h k V =>
    obtain ⟨E,c',a,b⟩ := dress_split (S:=S) p c s₁ s₂ t ⟨cs,v,r⟩
    refine .inl ((iff_of_eq (congrArg₂ McKinley.Step a (b h k))).mpr ?_)
    refine .contraction (positive_dress p) c' (wear C s₁) (wear C s₂) (wearV t) S
      (by rw [toks_wear]; exact h) (fun u m => k u (supp_split s₁ s₂ ▸ m)) ?_
    have q := subnet_full.mpr V
    rw [← State.dress_vals] at q
    exact (iff_of_eq (congrArg (fun N => McKinley.Subnet S (McKinley.State.vals N)) a)).mp q
  | @weak₁ a b c D S cs v r h k n =>
    obtain ⟨E,p,q⟩ := dress_weak₁ (S:=S) a b c D ⟨cs,v,r⟩
    refine .inl ((iff_of_eq (congrArg₂ McKinley.Step p (q h k n))).mpr ?_)
    exact .weak₁ (wearV a) (wearV b) (wearV c) (dress D) S (by rw [toks_wear]; exact h)
      (by rw [toks_wear,toks_wear]; exact k) fun P t => n P (State.tens_over.mp t)
  | @weak₂ a b c D S cs v r h k n =>
    obtain ⟨E,p,q⟩ := dress_weak₂ (S:=S) a b c D ⟨cs,v,r⟩
    refine .inl ((iff_of_eq (congrArg₂ McKinley.Step p (q h k n))).mpr ?_)
    exact .weak₂ (wearV a) (wearV b) (wearV c) (dress D) S (by rw [toks_wear]; exact h)
      (by rw [toks_wear,toks_wear]; exact k) fun P t => n P (State.tens_over.mp t)
  | void S ne w n k => exact .inr ⟨S,rfl,n,k⟩

/-- Deleting a clean set of wires keeps a correct net if something is left. -/
theorem State.Good.erase {N : State ℕ} {S : Set ℕ} (g : N.Good)
    (n : ∀ P, Tens N.vals P → Clean S P) (k : ∃ u ∈ bag N.vals, u.1 ∉ S) : (N.prune S).Good := by
  have g' := State.good_dress.mpr g
  obtain ⟨name,raw⟩ := g'.raw
  have n' : ∀ P, McKinley.Tens N.dress.vals P → Clean S P := fun P t => n P (State.tens_over.mp t)
  have e := State.dress_prune n
  have b := McKinley.bag_prune n'
  refine State.good_dress.mp ?_
  rw [e]
  refine ⟨?_,⟨name,McKinley.delete_raw raw b (fun Q q => McKinley.tens_prune n' q)
    (McKinley.named_pruneS fun v m => raw.named m)⟩,?_⟩
  · intro d m
    obtain ⟨c,mc,q⟩ := List.mem_filterMap.mp m
    obtain ⟨x,p,q₁⟩ := Option.bind_eq_some_iff.mp q
    obtain ⟨y,q₂,rfl⟩ := Option.map_eq_some_iff.mp q₁
    have k := g'.fits c mc
    unfold McKinley.Cut.Fits at k ⊢
    rw [McKinley.pruneV_type _ _ p,McKinley.pruneV_type _ _ q₂,k]
  · intro z
    obtain ⟨u,m,o⟩ := k
    have : u ∈ LKStar.Image.bag (McKinley.State.prune S N.dress).vals := by
      rw [b,State.dress_vals,bag_full]
      exact Multiset.mem_filter.mpr ⟨Multiset.mem_add.mpr (.inl m),o⟩
    rw [z] at this
    exact Multiset.notMem_zero _ this

/-- **Every reduction keeps correct typed forests with constants.** -/
theorem Step.good {N M : State ℕ} (h : Step N M) (g : N.Good) : M.Good := by
  rcases h.simulates g with s|⟨S,rfl,n,k⟩
  · exact State.good_dress.mp (s.good (State.good_dress.mpr g))
  · exact g.erase n k

/-- Any sequence of reductions. -/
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

end PWS.LKStar.Units.Structural.G13.Net
