import ProofsWithoutSyntax.LKStarHughesFull

/-!
# What cannot grow in G8b

`Fit x y` says that the tree y has nothing that x lacks: a leaf has at most as many wires, and
every witness of y fits one of x. Some calculations of G8b keep the trees of a root
within this bound. This is used for Example 15 of McKinley.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.McKinley

open PWS.LKStar.Formula PWS.LKStar.Graph
open PWS.LKStar.Image hiding ends Rows hit blanks
open PWS.LKStar.Compound
open PWS.LKStar.Hughes (asked add_unique fold_left fold_right route_asked tag_blanks add_gap)
open Perm (Val Addr)
open Compound.Cell

variable {A B : Formula} {x y z u v a b c x' y' z' : Slot} {l m p q d e f k : Rows} {w t : Marks}
  {R : Compound.Cut} {n : ℕ}

/-! ## Names -/

lemma tree_rename_twice {ι κ μ : Type} (f : ι → κ) (g : κ → μ) (A : Formula) (t : Tree ι A) :
    Tree.rename g A (Tree.rename f A t) = Tree.rename (g ∘ f) A t := by
  induction A with
  | lit => exact Hughes.terms_ext (Multiset.map_map ..)
  | conj A B i j =>
    refine Hughes.terms_ext ((Multiset.map_map ..).trans (Multiset.map_congr rfl fun w _ => ?_))
    exact Prod.ext (i w.1) (j w.2)
  | disj A B i j =>
    cases t with
    | left s => exact congrArg OrTree.left (i s)
    | right s => exact congrArg OrTree.right (j s)
    | both s u => exact congrArg₂ OrTree.both (i s) (j u)

lemma rename_twice {ι κ μ : Type} (f : ι → κ) (g : κ → μ) (x : Cell ι) :
    (x.rename f).rename g = x.rename (g ∘ f) := by
  cases x with
  | gap => rfl
  | hit v => exact congrArg hit (congrArg (Sigma.mk v.1) (tree_rename_twice f g v.1 v.2))

/-! ## Trees -/

/-- No positive literal occurs. -/
def Low : Formula → Prop
  | .lit _ s => s = false
  | .conj A B => Low A ∧ Low B
  | .disj A B => Low A ∧ Low B

/-- t has nothing that s lacks. -/
def FitTree : (A : Formula) → Tree ℕ A → Tree ℕ A → Prop
  | .lit _ _, s, t => (Expansion.terms t).card ≤ (Expansion.terms s).card
  | .conj A B, s, t => (∀ w ∈ Expansion.terms t, ∃ v ∈ Expansion.terms s,
      FitTree A v.1 w.1 ∧ FitTree B v.2 w.2) ∧
        (Low (conj A B) → (Expansion.terms t).card ≤ (Expansion.terms s).card)
  | .disj A _, .left s, .left t => FitTree A s t
  | .disj _ B, .right s, .right t => FitTree B s t
  | .disj A _, .both s _, .left t => FitTree A s t
  | .disj _ B, .both _ s, .right t => FitTree B s t
  | .disj A B, .both s u, .both t v => FitTree A s t ∧ FitTree B u v
  | .disj _ _, _, _ => False

lemma fitTree_refl (A : Formula) (t : Tree ℕ A) : FitTree A t t := by
  induction A with
  | lit => exact le_rfl
  | conj A B i j => exact ⟨fun w m => ⟨w,m,i _,j _⟩,fun _ => le_rfl⟩
  | disj A B i j =>
    cases t with
    | left s => exact i s
    | right s => exact j s
    | both s u => exact ⟨i s,j u⟩

lemma fitTree_trans {s t r : Tree ℕ A} (h : FitTree A s t) (k : FitTree A t r) : FitTree A s r := by
  induction A with
  | lit => exact le_trans k h
  | conj A B i j =>
    refine ⟨fun w m => ?_,fun o => (k.2 o).trans (h.2 o)⟩
    obtain ⟨v,n,a,b⟩ := k.1 w m
    obtain ⟨u,o,c,d⟩ := h.1 v n
    exact ⟨u,o,i c a,j d b⟩
  | disj A B i j =>
    cases s <;> cases t <;> try exact h.elim
    all_goals cases r <;> try exact k.elim
    · exact i h k
    · exact j h k
    · exact i h k
    · exact j h k
    · exact i h.1 k
    · exact j h.2 k
    · exact ⟨i h.1 k.1,j h.2 k.2⟩

lemma fitTree_rename {s t : Tree ℕ A} (g : ℕ → ℕ) (h : FitTree A s t) :
    FitTree A s (Tree.rename g A t) := by
  induction A with
  | lit => exact (Multiset.card_map _ _).le.trans h
  | conj A B i j =>
    refine ⟨fun w m => ?_,fun o => (Multiset.card_map _ _).le.trans (h.2 o)⟩
    obtain ⟨w',m',rfl⟩ := Multiset.mem_map.mp m
    obtain ⟨v,n,a,b⟩ := h.1 w' m'
    exact ⟨v,n,i a,j b⟩
  | disj A B i j =>
    cases s <;> cases t <;> try exact h.elim
    · exact i h
    · exact j h
    · exact i h
    · exact j h
    · exact ⟨i h.1,j h.2⟩

lemma fitTree_named (g : ℕ → ℕ) (t : Tree ℕ A) : FitTree A (Tree.rename g A t) t := by
  induction A with
  | lit => exact (Multiset.card_map _ _).ge
  | conj A B i j =>
    exact ⟨fun w m => ⟨_,Multiset.mem_map_of_mem _ m,i w.1,j w.2⟩,
      fun _ => (Multiset.card_map _ _).ge⟩
  | disj A B i j =>
    cases t with
    | left s => exact i s
    | right s => exact j s
    | both s u => exact ⟨i s,j u⟩

lemma fitTree_left (A : Formula) (s t : Tree ℕ A) : FitTree A (Atomic.glue A s t) s := by
  induction A with
  | lit => exact (Nat.le_add_right _ _).trans (Multiset.card_add _ _).ge
  | conj A B i j =>
    exact ⟨fun w m => ⟨w,Multiset.mem_add.mpr (.inl m),fitTree_refl _ _,fitTree_refl _ _⟩,
      fun _ => (Nat.le_add_right _ _).trans (Multiset.card_add _ _).ge⟩
  | disj A B i j =>
    cases s <;> cases t
    · exact i _ _
    · exact fitTree_refl A _
    · exact i _ _
    · exact fitTree_refl B _
    · exact j _ _
    · exact j _ _
    · exact ⟨i _ _,fitTree_refl B _⟩
    · exact ⟨fitTree_refl A _,j _ _⟩
    · exact ⟨i _ _,j _ _⟩

lemma fitTree_right (A : Formula) (s t : Tree ℕ A) : FitTree A (Atomic.glue A s t) t := by
  induction A with
  | lit => exact (Nat.le_add_left _ _).trans (Multiset.card_add _ _).ge
  | conj A B i j =>
    exact ⟨fun w m => ⟨w,Multiset.mem_add.mpr (.inr m),fitTree_refl _ _,fitTree_refl _ _⟩,
      fun _ => (Nat.le_add_left _ _).trans (Multiset.card_add _ _).ge⟩
  | disj A B i j =>
    cases s <;> cases t
    · exact i _ _
    · exact fitTree_refl B _
    · exact ⟨i _ _,fitTree_refl B _⟩
    · exact fitTree_refl A _
    · exact j _ _
    · exact ⟨fitTree_refl A _,j _ _⟩
    · exact i _ _
    · exact j _ _
    · exact ⟨i _ _,j _ _⟩

lemma fitTree_glue {s s' t t' : Tree ℕ A} (h : FitTree A s s') (k : FitTree A t t') :
    FitTree A (Atomic.glue A s t) (Atomic.glue A s' t') := by
  induction A with
  | lit =>
    change (Multiset.card (_ + _)) ≤ Multiset.card (_ + _)
    rw [Multiset.card_add,Multiset.card_add]
    exact Nat.add_le_add h k
  | conj A B i j =>
    refine ⟨fun w m => ?_,fun o => ?_⟩
    · rcases Multiset.mem_add.mp m with m|m
      · obtain ⟨v,n,a⟩ := h.1 w m; exact ⟨v,Multiset.mem_add.mpr (.inl n),a⟩
      · obtain ⟨v,n,a⟩ := k.1 w m; exact ⟨v,Multiset.mem_add.mpr (.inr n),a⟩
    · change (Multiset.card (_ + _)) ≤ Multiset.card (_ + _)
      rw [Multiset.card_add,Multiset.card_add]
      exact Nat.add_le_add (h.2 o) (k.2 o)
  | disj A B i j =>
    have la (s t r) (h : FitTree A s r) : FitTree A (Atomic.glue A s t) r :=
      fitTree_trans (fitTree_left A s t) h
    have ra (s t r) (h : FitTree A t r) : FitTree A (Atomic.glue A s t) r :=
      fitTree_trans (fitTree_right A s t) h
    have lb (s t r) (h : FitTree B s r) : FitTree B (Atomic.glue B s t) r :=
      fitTree_trans (fitTree_left B s t) h
    have rb (s t r) (h : FitTree B t r) : FitTree B (Atomic.glue B s t) r :=
      fitTree_trans (fitTree_right B s t) h
    cases s <;> cases s' <;> try exact h.elim
    all_goals cases t <;> cases t' <;> try exact k.elim
    all_goals simp only [Atomic.glue,FitTree] at h k ⊢
    all_goals first
      | exact i h k | exact j h k
      | exact ⟨h,k⟩ | exact ⟨k,h⟩
      | exact ⟨i h k.1,k.2⟩ | exact ⟨k.1,j h k.2⟩
      | exact ⟨i h.1 k,h.2⟩ | exact ⟨h.1,j h.2 k⟩
      | exact ⟨i h.1 k.1,j h.2 k.2⟩
      | exact ⟨la _ _ _ h,k⟩ | exact ⟨k,lb _ _ _ h⟩ | exact ⟨h,rb _ _ _ k⟩ | exact ⟨ra _ _ _ k,h⟩
      | exact ⟨i h k.1,rb _ _ _ k.2⟩ | exact ⟨ra _ _ _ k.1,j h k.2⟩
      | exact ⟨la _ _ _ h,rb _ _ _ k⟩ | exact ⟨ra _ _ _ k,lb _ _ _ h⟩
      | exact ⟨i h.1 k,lb _ _ _ h.2⟩ | exact ⟨la _ _ _ h.1,j h.2 k⟩

/-! ## Slots -/

inductive Fit : Slot → Slot → Prop
  | off (x : Slot) : Fit x (gap x.ty)
  | on {A : Formula} {s t : Tree ℕ A} (h : FitTree A s t) : Fit (hit ⟨A,s⟩) (hit ⟨A,t⟩)

lemma Fit.refl (x : Slot) : Fit x x := by
  cases x with
  | gap A => exact .off (gap A)
  | hit v => exact .on (fitTree_refl _ _)

lemma Fit.ty (h : Fit x y) : y.ty = x.ty := by cases h <;> rfl

lemma Fit.empty (e : y = gap x.ty) : Fit x y := e ▸ .off x

lemma Fit.trans (h : Fit x y) (k : Fit y z) : Fit x z := by
  cases k with
  | off => exact .empty (congrArg gap h.ty)
  | on k => cases h with | on h => exact .on (fitTree_trans h k)

lemma Fit.rename (g : ℕ → ℕ) (h : Fit x y) : Fit x (y.rename g) := by
  cases h with
  | off => exact .off x
  | on h => exact .on (fitTree_rename g h)

lemma Fit.of_gap (h : Fit (gap A) y) : y = gap A := by cases h; rfl

lemma Fit.par (h : Fit x x') (k : Fit y y') : Fit (par x y) (par x' y') := by
  cases h with
  | off =>
    cases k with
    | off => exact .empty (congrArg gap (par_ty x y).symm)
    | on k => cases x <;> exact .on (A:=disj _ _) k
  | on h =>
    cases k with
    | off => cases y <;> exact .on (A:=disj _ _) h
    | on k => exact .on (A:=disj _ _) ⟨h,k⟩

lemma fit_join {v w v' w' : Val ℕ} (h : Fit (hit v) (hit v')) (k : Fit (hit w) (hit w')) :
    Fit (hit (Perm.andVal v w)) (hit (Perm.andVal v' w')) := by
  cases h with | on h =>
  cases k with | on k =>
  refine .on (A:=conj _ _) ⟨fun r m => ?_,fun _ => le_rfl⟩
  obtain rfl := Multiset.mem_singleton.mp m
  exact ⟨_,Multiset.mem_singleton_self _,h,k⟩

lemma add_fits (h : AddCell x y z) : Fit z x ∧ Fit z y := by
  cases h with
  | left => exact ⟨.off _,.refl _⟩
  | right => exact ⟨.refl _,.off _⟩
  | plus A s t => exact ⟨.on (fitTree_left A s t),.on (fitTree_right A s t)⟩

lemma Fit.add (h : Fit x x') (k : Fit y y') (i : AddCell x y z) (j : AddCell x' y' z') :
    Fit z z' := by
  cases h with
  | off =>
    have e : x.ty = y'.ty := i.types.1.trans k.ty.symm
    rw [e] at j
    obtain rfl := add_unique j (.left y')
    exact (add_fits i).2.trans k
  | @on A s s' h =>
    cases k with
    | off =>
      have e : y.ty = (hit ⟨A,s'⟩ : Slot).ty := i.types.1.symm
      rw [e] at j
      obtain rfl := add_unique j (.right (hit ⟨A,s'⟩))
      exact (add_fits i).1.trans (.on h)
    | @on B t t' k =>
      obtain rfl : A = B := i.types.1
      obtain rfl := add_unique i (.plus A s t)
      obtain rfl := add_unique j (.plus A s' t')
      exact .on (fitTree_glue h k)

/-- Contraction of two copies stays within the bound: every leaf lies below a conjunction with
a positive literal. -/
def Covered : Formula → Prop
  | .lit _ _ => False
  | .conj A B => ¬ Low (conj A B)
  | .disj A B => Covered A ∧ Covered B

lemma fitTree_double (o : Covered A) {s t t' : Tree ℕ A} (h : FitTree A s t) (k : FitTree A s t') :
    FitTree A s (Atomic.glue A t t') := by
  induction A with
  | lit => exact o.elim
  | conj A B i j => exact ⟨fun w m => (Multiset.mem_add.mp m).elim (h.1 w) (k.1 w),fun n => (o n).elim⟩
  | disj A B i j =>
    cases s <;> cases t <;> try exact h.elim
    all_goals cases t' <;> try exact k.elim
    all_goals simp only [Atomic.glue,FitTree] at h k ⊢
    all_goals first
      | exact i o.1 h k | exact j o.2 h k | exact ⟨h,k⟩ | exact ⟨k,h⟩
      | exact ⟨i o.1 h k.1,k.2⟩ | exact ⟨k.1,j o.2 h k.2⟩
      | exact ⟨i o.1 h.1 k,h.2⟩ | exact ⟨h.1,j o.2 h.2 k⟩
      | exact ⟨i o.1 h.1 k.1,j o.2 h.2 k.2⟩

def Stable (x : Slot) : Prop := x = gap x.ty ∨ Covered x.ty

lemma Fit.double (o : Stable x) (h : Fit x y) (k : Fit x y') (j : AddCell y y' z) : Fit x z := by
  cases h with
  | off =>
    rw [← k.ty] at j
    obtain rfl := add_unique j (.left y')
    exact k
  | @on A s t h =>
    cases k with
    | off =>
      obtain rfl := add_unique j (.right (hit ⟨A,t⟩))
      exact .on h
    | @on _ _ t' k =>
      obtain rfl := add_unique j (.plus A t t')
      exact .on (fitTree_double (o.resolve_left (by intro e; cases e)) h k)

/-! ## Rows -/

abbrev Fitted (l m : Rows) : Prop := List.Forall₂ Fit l m

/-- The bound for the stable slots only. -/
abbrev Loose (l m : Rows) : Prop := List.Forall₂ (fun x y => y.ty = x.ty ∧ (Stable x → Fit x y)) l m

lemma fits_refl (l : Rows) : Fitted l l := List.forall₂_same.mpr fun x _ => Fit.refl x

lemma Fitted.trans (h : Fitted l m) (k : Fitted m p) : Fitted l p := by
  induction h generalizing p with
  | nil => exact k
  | cons a _ ih => cases k with | cons b k => exact .cons (a.trans b) (ih k)

lemma Fitted.loose (h : Fitted l m) : Loose l m := h.imp fun _ _ a => ⟨a.ty,fun _ => a⟩

lemma Stable.fit (o : Stable x) (h : Fit x y) : Stable y := by
  rcases o with o|o
  · rw [o] at h
    exact .inl (by rw [h.of_gap]; rfl)
  · exact .inr (h.ty ▸ o)

lemma Loose.trans (h : Loose l m) (k : Loose m p) : Loose l p := by
  induction h generalizing p with
  | nil => exact k
  | cons a _ ih =>
    cases k with
    | cons b k => exact .cons ⟨b.1.trans a.1,fun o => (a.2 o).trans (b.2 (o.fit (a.2 o)))⟩ (ih k)

lemma Fitted.tagged (g : ℕ → ℕ) (h : Fitted l m) : Fitted l (tag g m) := by
  induction h with
  | nil => exact .nil
  | cons a _ ih => exact .cons (a.rename g) ih

lemma Loose.tagged (g : ℕ → ℕ) (h : Loose l m) : Loose l (tag g m) := by
  induction h with
  | nil => exact .nil
  | @cons x y _ _ a _ ih =>
    exact .cons ⟨(by cases y <;> rfl : (y.rename g).ty = y.ty).trans a.1,fun o => (a.2 o).rename g⟩ ih

lemma parts {P : Slot → Slot → Prop} (h : List.Forall₂ P (l ++ m) (p ++ q))
    (e : p.length = l.length) : List.Forall₂ P l p ∧ List.Forall₂ P m q := by
  induction l generalizing p with
  | nil => obtain rfl := List.length_eq_zero_iff.mp e; exact ⟨.nil,h⟩
  | cons x l ih =>
    cases p with
    | nil => cases e
    | cons y p =>
      cases h with
      | cons a h =>
        obtain ⟨i,j⟩ := ih h (Nat.succ.inj e)
        exact ⟨.cons a i,j⟩

lemma fits_app (h : Fitted l m) (k : Fitted p q) : Fitted (l ++ p) (m ++ q) := List.rel_append h k

lemma Fitted.ctx (h : Fitted l m) : ctx m = ctx l := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg₂ List.cons a.ty ih

lemma Loose.ctx (h : Loose l m) : ctx m = ctx l := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg₂ List.cons a.1 ih

lemma fits_blanks (l : Rows) : Fitted l (blanks (ctx l)) := by
  induction l with
  | nil => exact .nil
  | cons x l ih => exact .cons (.off x) ih

lemma fits_of_blanks {Δ : Seq} (h : Fitted (blanks Δ) m) : m = blanks Δ := by
  induction Δ generalizing m with
  | nil => cases h; rfl
  | cons A Δ ih =>
    cases h with
    | cons a h => rw [a.of_gap]; exact congrArg _ (ih h)

lemma Loose.double (h : Loose l m) (k : Loose l p) (j : Fold m p q) : Loose l q := by
  induction h generalizing p q with
  | nil => cases k; cases j; exact .nil
  | cons a _ ih =>
    cases k with
    | cons b k => cases j with
      | cons c j => exact .cons ⟨c.types.2.trans a.1,fun o => (a.2 o).double o (b.2 o) c⟩ (ih k j)

lemma len_eq (h : ctx p = ctx l) : p.length = l.length := by
  simpa [Compound.ctx] using congrArg List.length h

/-! ## Rows bounded at some slots only -/

abbrev Rel (σ : Slot → Prop) (l m : Rows) : Prop :=
  List.Forall₂ (fun x y => y.ty = x.ty ∧ (σ x → Fit x y)) l m

variable {σ φ : Slot → Prop}

lemma Fitted.rel (h : Fitted l m) : Rel σ l m := h.imp fun _ _ a => ⟨a.ty,fun _ => a⟩

lemma Rel.fitted (h : Rel σ l m) (k : ∀ x, σ x) : Fitted l m := h.imp fun x _ a => a.2 (k x)

lemma Rel.mono (h : Rel φ l m) (k : ∀ x, σ x → φ x) : Rel σ l m :=
  h.imp fun x _ a => ⟨a.1,fun s => a.2 (k x s)⟩

lemma Rel.refl (l : Rows) : Rel σ l l := (fits_refl l).rel

lemma Rel.ctx (h : Rel σ l m) : ctx m = ctx l := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg₂ List.cons a.1 ih

/-- Bounded slots stay bounded. -/
def Closed (σ : Slot → Prop) : Prop := ∀ x y, σ x → Fit x y → σ y

lemma Rel.trans (c : Closed σ) (h : Rel σ l m) (k : Rel σ m p) : Rel σ l p := by
  induction h generalizing p with
  | nil => exact k
  | cons a _ ih =>
    cases k with
    | cons b k => exact .cons ⟨b.1.trans a.1,fun o => (a.2 o).trans (b.2 (c _ _ o (a.2 o)))⟩ (ih k)

lemma Rel.tagged (g : ℕ → ℕ) (h : Rel σ l m) : Rel σ l (tag g m) := by
  induction h with
  | nil => exact .nil
  | @cons x y _ _ a _ ih =>
    exact .cons ⟨(by cases y <;> rfl : (y.rename g).ty = y.ty).trans a.1,fun o => (a.2 o).rename g⟩ ih

/-- Two copies at a slot of φ stay within the bound. -/
def Doubles (φ : Slot → Prop) : Prop :=
  ∀ x y y' z, φ x → Fit x y → Fit x y' → AddCell y y' z → Fit x z

lemma Rel.double (c : Doubles φ) (h : Rel φ l m) (k : Rel φ l p) (j : Fold m p q) : Rel φ l q := by
  induction h generalizing p q with
  | nil => cases k; cases j; exact .nil
  | cons a _ ih =>
    cases k with
    | cons b k => cases j with
      | cons e j => exact .cons ⟨e.types.2.trans a.1,fun o => c _ _ _ _ o (a.2 o) (b.2 o) e⟩ (ih k j)

lemma rel_blanks (l : Rows) : Rel σ l (blanks (Compound.ctx l)) := (fits_blanks l).rel

lemma rel_of_blanks {Δ : Seq} (c : ∀ A, σ (gap A)) (h : Rel σ (blanks Δ) m) : m = blanks Δ := by
  induction Δ generalizing m with
  | nil => cases h; rfl
  | cons A Δ ih =>
    cases h with
    | cons a h => rw [(a.2 (c A)).of_gap]; exact congrArg _ (ih h)

lemma stable_closed : Closed Stable := fun _ _ => Stable.fit
lemma stable_doubles : Doubles Stable := fun _ _ _ _ => Fit.double

/-- The blank slots. -/
def Void (x : Slot) : Prop := x = gap x.ty

lemma void_closed : Closed Void := fun x y a h => by
  unfold Void at a ⊢
  rw [a] at h
  rw [h.of_gap]; rfl

lemma void_stable (h : Void x) : Stable x := .inl h
lemma void_doubles : Doubles Void := fun _ _ _ _ o h k => Fit.double (void_stable o) h k
lemma void_gap (A : Formula) : Void (gap A) := rfl
lemma not_void {v : Val ℕ} : ¬ Void (hit v) := fun h => by cases h

lemma void_par (h : Void (par x y)) : Void x ∧ Void y := by
  cases x <;> cases y <;> first | exact ⟨rfl,rfl⟩ | exact (not_void h).elim

lemma void_add (i : AddCell x y z) (h : Void z) : Void x ∧ Void y := by
  unfold Void at h
  rw [h] at i
  obtain ⟨a,b⟩ := add_gap i
  rw [a,b]; exact ⟨rfl,rfl⟩

/-! ## Tight trees -/

/-- No leaf has two wires, and without positive literals there is one witness. -/
def TightTree : (A : Formula) → Tree ℕ A → Prop
  | .lit _ _, t => (Expansion.terms t).card ≤ 1
  | .conj A B, t => (∀ w ∈ Expansion.terms t, TightTree A w.1 ∧ TightTree B w.2) ∧
      (Low (conj A B) → (Expansion.terms t).card ≤ 1)
  | .disj A _, .left s => TightTree A s
  | .disj _ B, .right s => TightTree B s
  | .disj A B, .both s t => TightTree A s ∧ TightTree B t

lemma tightTree_fit {s t : Tree ℕ A} (h : FitTree A s t) (k : TightTree A s) : TightTree A t := by
  induction A with
  | lit => exact le_trans h k
  | conj A B i j =>
    refine ⟨fun w m => ?_,fun o => (h.2 o).trans (k.2 o)⟩
    obtain ⟨v,n,a,b⟩ := h.1 w m
    exact ⟨i a (k.1 v n).1,j b (k.1 v n).2⟩
  | disj A B i j =>
    cases s <;> cases t <;> try exact h.elim
    · exact i h k
    · exact j h k
    · exact i h k.1
    · exact j h k.2
    · exact ⟨i h.1 k.1,j h.2 k.2⟩

def Tight : Slot → Prop
  | gap _ => True
  | hit v => TightTree v.1 v.2

lemma Tight.fit (k : Tight x) (h : Fit x y) : Tight y := by
  cases h with
  | off => trivial
  | on h => exact tightTree_fit h k

lemma Tight.add (h : Tight z) (i : AddCell x y z) : Tight x ∧ Tight y :=
  ⟨h.fit (add_fits i).1,h.fit (add_fits i).2⟩

lemma Tight.par (h : Tight (par x y)) : Tight x ∧ Tight y := by
  cases x <;> cases y
  · exact ⟨trivial,trivial⟩
  · exact ⟨trivial,h⟩
  · exact ⟨h,trivial⟩
  · exact h

lemma Tight.join {v w : Val ℕ} (h : Tight (hit (Perm.andVal v w))) : Tight (hit v) ∧ Tight (hit w) :=
  h.1 (v.2,w.2) (Multiset.mem_singleton_self _)

end PWS.LKStar.McKinley
