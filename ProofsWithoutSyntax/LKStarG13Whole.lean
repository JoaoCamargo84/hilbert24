import ProofsWithoutSyntax.LKStarUnitECompoundMeasure
import ProofsWithoutSyntax.LKStarUnitEFollow

/-!
# G13 I2: expansion trees with units and their unused parts

`WholeTree H A t` says that every disjunct which t does not use has the property H. With H false
no default rule occurs in t. With H the hollow formulas (`Compound.Hollow`), a default rule adds
only formulas without a vertex in any proof.

`Like x y` says that two slots have the same disjuncts in use. `gain` is twice the number of wires
minus twice the number of tensors. It is 2 for the proofs without Mix.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.G13.Whole

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural PWS.LKStar.Units.Structural.Compound
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val)
open PWS.LKStar.Units.Structural.Wide (tensorCount left right both graph_and mass)
open PWS.LKStar.Units.Structural.Atomic (glue)
open PWS.LKStar.Units.Structural.Compound.Cell

variable {ι : Type} {H : Formula → Prop} {x y z u v x' y' z' : Slot}
  {l m p q d e f k : Rows} {w t : Marks} {A B : Formula} {R : Compound.Cut}

/-! ## Trees -/

/-- Every disjunct that is not used has the property H. -/
def WholeTree (H : Formula → Prop) : (A : Formula) → Tree ι A → Prop
  | .lit _ _, _ => True
  | .top, _ => True
  | .bot, _ => True
  | .conj A B, s => ∀ w ∈ s.terms, WholeTree H A w.1 ∧ WholeTree H B w.2
  | .disj A B, .left s => WholeTree H A s ∧ H B
  | .disj A B, .right t => H A ∧ WholeTree H B t
  | .disj A B, .both s t => WholeTree H A s ∧ WholeTree H B t

/-- The same disjuncts are in use, and every pair at a conjunction of t is like one of s. -/
def LikeTree : (A : Formula) → Tree ℕ A → Tree ℕ A → Prop
  | .lit _ _, _, _ => True
  | .top, _, _ => True
  | .bot, _, _ => True
  | .conj A B, s, t => ∀ w ∈ t.terms, ∃ v ∈ s.terms, LikeTree A v.1 w.1 ∧ LikeTree B v.2 w.2
  | .disj A _, .left s, .left t => LikeTree A s t
  | .disj _ B, .right s, .right t => LikeTree B s t
  | .disj A B, .both s u, .both t v => LikeTree A s t ∧ LikeTree B u v
  | .disj _ _, _, _ => False

lemma likeTree_refl (A : Formula) (t : Tree ℕ A) : LikeTree A t t := by
  induction A with
  | lit | top | bot => trivial
  | conj A B i j => exact fun w m => ⟨w,m,i _,j _⟩
  | disj A B i j =>
    cases t with
    | left s => exact i s
    | right s => exact j s
    | both s u => exact ⟨i s,j u⟩

lemma likeTree_trans {s t r : Tree ℕ A} (h : LikeTree A s t) (k : LikeTree A t r) :
    LikeTree A s r := by
  induction A with
  | lit | top | bot => trivial
  | conj A B i j =>
    intro w m
    obtain ⟨v,n,a,b⟩ := k w m
    obtain ⟨u,o,c,d⟩ := h v n
    exact ⟨u,o,i c a,j d b⟩
  | disj A B i j =>
    cases s <;> cases t <;> try exact h.elim
    all_goals cases r <;> try exact k.elim
    · exact i h k
    · exact j h k
    · exact ⟨i h.1 k.1,j h.2 k.2⟩

lemma likeTree_rename {s t : Tree ℕ A} (g : ℕ → ℕ) (h : LikeTree A s t) :
    LikeTree A s (Tree.rename g A t) := by
  induction A with
  | lit | top | bot => trivial
  | conj A B i j =>
    intro w m
    obtain ⟨w',m',rfl⟩ := Multiset.mem_map.mp m
    obtain ⟨v,n,a,b⟩ := h w' m'
    exact ⟨v,n,i a,j b⟩
  | disj A B i j =>
    cases s <;> cases t <;> try exact h.elim
    · exact i h
    · exact j h
    · exact ⟨i h.1,j h.2⟩

lemma likeTree_glue {s s' t t' : Tree ℕ A} (h : LikeTree A s s') (k : LikeTree A t t') :
    LikeTree A (glue A s t) (glue A s' t') := by
  induction A with
  | lit | top | bot => trivial
  | conj A B i j =>
    intro w m
    rcases Multiset.mem_add.mp m with m|m
    · obtain ⟨v,n,a⟩ := h w m; exact ⟨v,Multiset.mem_add.mpr (.inl n),a⟩
    · obtain ⟨v,n,a⟩ := k w m; exact ⟨v,Multiset.mem_add.mpr (.inr n),a⟩
  | disj A B i j =>
    cases s <;> cases s' <;> try exact h.elim
    all_goals cases t <;> cases t' <;> try exact k.elim
    · exact i h k
    · exact ⟨h,k⟩
    · exact ⟨i h k.1,k.2⟩
    · exact ⟨k,h⟩
    · exact j h k
    · exact ⟨k.1,j h k.2⟩
    · exact ⟨i h.1 k,h.2⟩
    · exact ⟨h.1,j h.2 k⟩
    · exact ⟨i h.1 k.1,j h.2 k.2⟩

lemma likeTree_double {s t t' : Tree ℕ A} (h : LikeTree A s t) (k : LikeTree A s t') :
    LikeTree A s (glue A t t') := by
  induction A with
  | lit | top | bot => trivial
  | conj A B i j =>
    intro w m
    exact (Multiset.mem_add.mp m).elim (h w) (k w)
  | disj A B i j =>
    cases s <;> cases t <;> try exact h.elim
    all_goals cases t' <;> try exact k.elim
    · exact i h k
    · exact j h k
    · exact ⟨i h.1 k.1,j h.2 k.2⟩

lemma likeTree_whole {s t : Tree ℕ A} (h : LikeTree A s t) (k : WholeTree H A s) :
    WholeTree H A t := by
  induction A with
  | lit | top | bot => trivial
  | conj A B i j =>
    intro w m
    obtain ⟨v,n,a,b⟩ := h w m
    exact ⟨i a (k v n).1,j b (k v n).2⟩
  | disj A B i j =>
    cases s <;> cases t <;> first
      | exact h.elim
      | exact ⟨i h k.1,k.2⟩
      | exact ⟨k.1,j h k.2⟩
      | exact ⟨i h.1 k.1,j h.2 k.2⟩

lemma whole_rename {κ : Type} (g : ι → κ) {A : Formula} (t : Tree ι A) :
    WholeTree H A (Tree.rename g A t) ↔ WholeTree H A t := by
  induction A with
  | lit | top | bot => exact Iff.rfl
  | conj A B i j =>
    change (∀ w ∈ Multiset.map _ t.terms,_) ↔ _
    rw [Multiset.forall_mem_map_iff]
    exact forall₂_congr fun w _ => and_congr (i w.1) (j w.2)
  | disj A B i j =>
    cases t with
    | left s => exact and_congr_left fun _ => i s
    | right s => exact and_congr_right fun _ => j s
    | both s u => exact and_congr (i s) (j u)

/-! ## Slots -/

inductive Like : Slot → Slot → Prop
  | off (A : Formula) : Like (gap A) (gap A)
  | on {A : Formula} {s t : Tree ℕ A} (h : LikeTree A s t) : Like (hit ⟨A,s⟩) (hit ⟨A,t⟩)

/-- Everything in the slot that is not used has the property H. -/
def Filled (H : Formula → Prop) : Slot → Prop
  | gap A => H A
  | hit v => WholeTree H v.1 v.2

lemma Like.refl (x : Slot) : Like x x := by
  cases x with
  | gap A => exact .off A
  | hit v => exact .on (likeTree_refl _ _)

lemma Like.trans (h : Like x y) (k : Like y z) : Like x z := by
  cases h with
  | off A => exact k
  | on h => cases k with | on k => exact .on (likeTree_trans h k)

lemma Like.rename (g : ℕ → ℕ) (h : Like x y) : Like x (y.rename g) := by
  cases h with
  | off A => exact .off A
  | on h => exact .on (likeTree_rename g h)

lemma Like.ty (h : Like x y) : y.ty = x.ty := by cases h <;> rfl

lemma Like.filled (h : Like x y) (k : Filled H x) : Filled H y := by
  cases h with
  | off A => exact k
  | on h => exact likeTree_whole h k

lemma Like.par (h : Like x x') (k : Like y y') : Like (par x y) (par x' y') := by
  cases h with
  | off A =>
    cases k with
    | off B => exact .off _
    | on k => exact .on (A:=disj _ _) k
  | on h =>
    cases k with
    | off B => exact .on (A:=disj _ _) h
    | on k => exact .on (A:=disj _ _) ⟨h,k⟩

lemma Like.join {v w v' w' : Val ℕ} (h : Like (hit v) (hit v')) (k : Like (hit w) (hit w')) :
    Like (hit (Perm.andVal v w)) (hit (Perm.andVal v' w')) := by
  cases h with | on h =>
  cases k with | on k =>
  refine .on (A:=conj _ _) fun r m => ?_
  obtain rfl := Multiset.mem_singleton.mp m
  exact ⟨_,Multiset.mem_singleton_self _,h,k⟩

lemma Like.add (h : Like x x') (k : Like y y') (i : AddCell x y z) (j : AddCell x' y' z') :
    Like z z' := by
  cases h with
  | off A =>
    have hy : A = y.ty := i.types.1
    subst hy
    obtain rfl := i.unique (.left y)
    have hy : z.ty = y'.ty := k.ty.symm
    rw [hy] at j
    obtain rfl := j.unique (.left y')
    exact k
  | @on A s s' h =>
    cases k with
    | off B =>
      obtain rfl : A = B := i.types.1
      obtain rfl := i.unique (.right (hit ⟨A,s⟩))
      obtain rfl := j.unique (.right (hit ⟨A,s'⟩))
      exact .on h
    | @on B t t' k =>
      obtain rfl : A = B := i.types.1
      obtain rfl := i.unique (.plus A s t)
      obtain rfl := j.unique (.plus A s' t')
      exact .on (likeTree_glue h k)

lemma Like.double (h : Like x y) (k : Like x y') (j : AddCell y y' z) : Like x z := by
  cases h with
  | off A =>
    cases k
    obtain rfl := j.unique (.left (gap A))
    exact .off A
  | @on A s t h =>
    cases k with
    | @on _ _ t' k =>
      obtain rfl := j.unique (.plus A t t')
      exact .on (likeTree_double h k)

lemma filled_and {v w : Val ℕ} (h : Filled H (hit (Perm.andVal v w))) :
    Filled H (hit v) ∧ Filled H (hit w) := h (v.2,w.2) (Multiset.mem_singleton_self _)

lemma filled_plus (o : Positive A) {s t : Tree ℕ A} (h : WholeTree H A (glue A s t)) :
    WholeTree H A s ∧ WholeTree H A t := by
  cases A with
  | lit | top | bot => exact ⟨trivial,trivial⟩
  | conj A B =>
    exact ⟨fun w m => h w (Multiset.mem_add.mpr (.inl m)),
      fun w m => h w (Multiset.mem_add.mpr (.inr m))⟩
  | disj A B => exact o.elim

/-! ## Lists -/

abbrev Likes (l m : Rows) : Prop := List.Forall₂ Like l m

lemma likes_refl (l : Rows) : Likes l l := List.forall₂_same.mpr fun x _ => Like.refl x

lemma Likes.trans (h : Likes l m) (k : Likes m p) : Likes l p := by
  induction h generalizing p with
  | nil => exact k
  | cons a _ ih => cases k with | cons b k => exact .cons (a.trans b) (ih k)

lemma Likes.tagged (g : ℕ → ℕ) (h : Likes l m) : Likes l (tag g m) := by
  induction h with
  | nil => exact .nil
  | cons a _ ih => exact .cons (a.rename g) ih

lemma Likes.app (h : Likes l m) (k : Likes p q) : Likes (l ++ p) (m ++ q) := by
  induction h with
  | nil => exact k
  | cons a _ ih => exact .cons a ih

lemma Likes.parts (h : Likes (l ++ m) (p ++ q)) (e : p.length = l.length) :
    Likes l p ∧ Likes m q := by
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

lemma Likes.ctx (h : Likes l m) : ctx m = ctx l := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg₂ List.cons a.ty ih

lemma likes_blanks {Δ : Seq} (h : Likes (blanks Δ) m) : m = blanks Δ := by
  induction Δ generalizing m with
  | nil => cases h; rfl
  | cons A Δ ih =>
    cases h with
    | cons a h => cases a; exact congrArg _ (ih h)

lemma Likes.double (h : Likes l m) (k : Likes l p) (j : Fold m p q) : Likes l q := by
  induction h generalizing p q with
  | nil => cases k; cases j; exact .nil
  | cons a _ ih =>
    cases k with
    | cons b k => cases j with | cons c j => exact .cons (a.double b c) (ih k j)

lemma Likes.filled (h : Likes l m) (k : ∀ x ∈ l, Filled H x) : ∀ x ∈ m, Filled H x := by
  induction h with
  | nil => exact fun _ m => by cases m
  | cons a _ ih =>
    intro z n
    rcases List.mem_cons.mp n with rfl|n
    · exact a.filled (k _ (List.mem_cons_self ..))
    · exact ih (fun x m => k x (List.mem_cons_of_mem _ m)) z n

/-! ## Marks -/

/-- The marked slots. -/
def asked (w : Marks) : Rows := w.filterMap fun t => if t.2 then some t.1 else none

@[simp] lemma asked_false : asked ((x,false) :: w) = asked w := rfl
@[simp] lemma asked_true : asked ((x,true) :: w) = x :: asked w := rfl
@[simp] lemma asked_app : asked (w ++ t) = asked w ++ asked t := List.filterMap_append
@[simp] lemma asked_quiet : asked (quiet l) = [] := by
  induction l with
  | nil => rfl
  | cons x l ih => exact ih

lemma route_asked (r : Route w t l m) : (live (asked w)).Perm (live (asked t)) := by
  obtain ⟨a,b,p,f,rfl,rfl,rfl,rfl⟩ := r
  exact ((p.map _).filterMap _).filterMap _

lemma route_input (h : Route w t l m) : (input w).Perm (input t) := by
  obtain ⟨a,b,p,_,rfl,rfl,_⟩ := h
  exact (p.map _).map _

lemma tickets_like {a : List Ticket} (d : ∀ p ∈ a, Fits p) :
    Likes (stay (a.map Prod.fst)) (a.filterMap Prod.snd) ↔
      ∀ p ∈ a, ∀ y, p.2 = some y → Like p.1.1 y := by
  induction a with
  | nil => exact iff_of_true .nil (fun _ m => by cases m)
  | cons p a ih =>
    obtain ⟨e,f⟩ := List.forall_mem_cons.mp d
    rw [List.forall_mem_cons,← ih f]
    rcases p with ⟨⟨x,b⟩,_|y⟩
    · obtain rfl : b = true := e
      exact ⟨fun h => ⟨fun _ k => (by cases k),h⟩,fun h => h.2⟩
    · obtain ⟨rfl,_⟩ : b = false ∧ y.ty = x.ty := e
      change Likes (x :: _) (y :: _) ↔ _
      rw [Likes,List.forall₂_cons]
      exact and_congr_left' ⟨fun h z k => Option.some.inj k ▸ h,fun h => h y rfl⟩

lemma route_like (r : Route w t l m) (h : Likes (stay w) l) : Likes (stay t) m := by
  obtain ⟨a,b,p,f,rfl,rfl,rfl,rfl⟩ := r
  exact (tickets_like fun x m => f x (p.mem_iff.mpr m)).mpr
    fun x m => (tickets_like f).mp h x (p.mem_iff.mpr m)

lemma rejoin_live {v v' : Val ℕ} (h : Rejoin (hit v) l d (hit v') m e z p k) :
    z = hit (Perm.andVal (v.rename even) (v'.rename odd)) ∧ p = tag even l ++ tag odd m ∧
      Fold (tag even d) (tag odd e) k := by
  obtain ⟨a,b,c,g,s,ha,hb,hc,hg,rfl,t⟩ := h
  generalize hr : a ++ b ++ (c ++ g) = r at s
  have len {l m : Rows} (h : ctx l = ctx m) (f : ℕ → ℕ) : l.length = (tag f m).length := by
    have := congrArg List.length h
    simpa [ctx,tag] using this
  change Spin (hit (v.rename even)) _ (hit (v'.rename odd)) _ z r at s
  cases s
  have one := List.append_inj hr (by
    rw [List.length_append,List.length_append,len ha even,len hb even])
  have two := List.append_inj one.1 (len ha even)
  have three := List.append_inj one.2 (len hc odd)
  rw [two.1,three.1]
  rw [two.2,three.2] at t
  exact ⟨rfl,rfl,t⟩

/-! ## Copies -/

/-- Copies of the context f, possibly none. -/
def Copies (f d : Rows) : Prop := d = blanks (ctx f) ∨ Likes f d

lemma Copies.tagged (g : ℕ → ℕ) (h : Copies f d) : Copies f (tag g d) :=
  h.imp (fun h => by rw [h,tag_blanks]) fun h => h.tagged g

lemma Copies.like (h : Copies f d) (k : Likes d e) : Copies f e := by
  rcases h with rfl|h
  · exact .inl (likes_blanks k)
  · exact .inr (h.trans k)

lemma fold_blank_left (h : Fold (blanks (ctx d)) d k) : k = d := h.unique (fold_left d)
lemma fold_blank_right (h : Fold d (blanks (ctx d)) k) : k = d := h.unique (fold_right d)

lemma Copies.right (h : Copies f d) (k : Likes f e) (j : Fold d e p) : Likes f p := by
  rcases h with rfl|h
  · rw [← k.ctx] at j
    exact fold_blank_left j ▸ k
  · exact h.double k j

lemma Copies.left (h : Likes f d) (k : Copies f e) (j : Fold d e p) : Likes f p := by
  rcases k with rfl|k
  · rw [← h.ctx] at j
    exact fold_blank_right j ▸ h
  · exact h.double k j

lemma Copies.fold (h : Copies f d) (k : Copies f e) (j : Fold d e p) : Copies f p := by
  rcases h with rfl|h
  · rcases k with rfl|k
    · have j : Fold (blanks (ctx (blanks (ι:=ℕ) (ctx f)))) (blanks (ctx f)) p := by
        rwa [ctx_blanks]
      exact .inl (fold_blank_left j)
    · exact .inr (Copies.right (.inl rfl) k j)
  · exact .inr (Copies.left h k j)

/-! ## The number of Mix rules -/

/-- The singletons of a tree. -/
def tops : (A : Formula) → Tree ι A → ℕ
  | .lit _ _, _ => 0
  | .top, s => s.terms.card
  | .bot, _ => 0
  | .conj A B, s => (s.terms.map fun w => tops A w.1 + tops B w.2).sum
  | .disj A _, .left s => tops A s
  | .disj _ B, .right t => tops B t
  | .disj A B, .both s t => tops A s + tops B t

lemma tops_rename (g : ℕ → ℕ) (A : Formula) (t : Tree ℕ A) :
    tops A (Tree.rename g A t) = tops A t := by
  induction A with
  | lit | bot => rfl
  | top => exact Multiset.card_map _ _
  | conj A B i j =>
    change ((Multiset.map _ t.terms).map _).sum = _
    rw [Multiset.map_map]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun w _ => ?_)
    exact congrArg₂ (· + ·) (i w.1) (j w.2)
  | disj A B i j =>
    cases t with
    | left s => exact i s
    | right s => exact j s
    | both s u => exact congrArg₂ (· + ·) (i s) (j u)

lemma tensors_rename (g : ℕ → ℕ) (A : Formula) (t : Tree ℕ A) :
    tensorCount A (Tree.rename g A t) = tensorCount A t := by
  induction A with
  | lit | top => rfl
  | bot => exact Empty.elim t
  | conj A B i j =>
    change ((Multiset.map _ t.terms).map _).sum = _
    rw [Multiset.map_map]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun w _ => ?_)
    exact congrArg (1 + ·) (congrArg₂ (· + ·) (i w.1) (j w.2))
  | disj A B i j =>
    cases t with
    | left s => exact i s
    | right s => exact j s
    | both s u => exact congrArg₂ (· + ·) (i s) (j u)

lemma tops_glue (A : Formula) (s t : Tree ℕ A) :
    tops A (glue A s t) = tops A s + tops A t := by
  induction A with
  | lit => rfl
  | bot => exact Empty.elim s
  | top => exact Multiset.card_add _ _
  | conj A B i j =>
    change (Multiset.map _ (s.terms + t.terms)).sum = _
    rw [Multiset.map_add,Multiset.sum_add]; rfl
  | disj A B i j =>
    cases s <;> cases t <;> simp only [glue,tops,i,j] <;> omega

lemma tensors_glue (A : Formula) (s t : Tree ℕ A) :
    tensorCount A (glue A s t) = tensorCount A s + tensorCount A t := by
  induction A with
  | lit | top => rfl
  | bot => exact Empty.elim s
  | conj A B i j =>
    change (Multiset.map _ (s.terms + t.terms)).sum = _
    rw [Multiset.map_add,Multiset.sum_add]; rfl
  | disj A B i j =>
    cases s <;> cases t <;> simp only [glue,tensorCount,i,j] <;> omega

def topsOf : Option (Val ℕ) → ℕ
  | some v => tops v.1 v.2
  | none => 0

/-- Ends and singletons of one slot, minus twice its tensors. -/
def worth (x : Slot) : ℤ := x.draw.support.card + topsOf x.val - 2 * mass x.val

/-- Twice the number of wires minus twice the number of tensors. -/
def gain : Rows → ℤ
  | [] => 0
  | x :: l => worth x + gain l

@[simp] lemma gain_nil : gain [] = 0 := rfl
@[simp] lemma gain_cons : gain (x :: l) = worth x + gain l := rfl

@[simp] lemma gain_app : gain (l ++ m) = gain l + gain m := by
  induction l with
  | nil => simp
  | cons x l ih => rw [List.cons_append,gain_cons,ih,gain_cons]; ring

lemma gain_perm (h : l.Perm m) : gain l = gain m := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [gain_cons,gain_cons,ih]
  | swap x y l => simp only [gain_cons]; ring
  | trans _ _ i j => exact i.trans j

@[simp] lemma worth_gap (A : Formula) : worth (gap A) = 0 := by
  simp [worth,Cell.draw,Graph.empty,support,Cell.val,mass,topsOf]

lemma gain_blanks (Δ : Seq) : gain (blanks Δ) = 0 := by
  induction Δ with
  | nil => rfl
  | cons A Δ ih =>
    change gain (gap A :: blanks Δ) = 0
    rw [gain_cons,ih,worth_gap]; rfl

@[simp] lemma worth_rename (g : ℕ → ℕ) (x : Slot) : worth (x.rename g) = worth x := by
  unfold worth
  rw [rename_draw]
  cases x with
  | gap A => simp [Cell.draw,Graph.empty,support,Graph.rename,Cell.rename,Cell.val]
  | hit v =>
    have a : mass ((Cell.hit v).rename g).val = mass (Cell.hit v).val := tensors_rename g v.1 v.2
    have b : topsOf ((Cell.hit v).rename g).val = topsOf (Cell.hit v).val := tops_rename g v.1 v.2
    rw [a,b]
    simp [support,Graph.rename]

@[simp] lemma gain_tag (g : ℕ → ℕ) (l : Rows) : gain (tag g l) = gain l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change gain (x.rename g :: tag g l) = _
    rw [gain_cons,gain_cons,ih,worth_rename]

@[simp] lemma worth_par (x y : Slot) : worth (par x y) = worth x + worth y := by
  have a : mass (par x y).val = mass x.val + mass y.val := by
    cases x <;> cases y <;> simp [par,Cell.val,mass,left,right,both,tensorCount]
  have b : topsOf (par x y).val = topsOf x.val + topsOf y.val := by
    cases x <;> cases y <;> simp [par,Cell.val,topsOf,left,right,both,tops]
  unfold worth
  rw [par_draw,support_fork,Multiset.card_add,a,b]
  push_cast; ring

lemma worth_join (v w : Val ℕ) :
    worth (hit (Perm.andVal v w)) = worth (hit v) + worth (hit w) - 2 := by
  have m : mass (hit (Perm.andVal v w)).val = 1 + (mass (hit v).val + mass (hit w).val) := by
    change tensorCount (conj v.1 w.1) (Expansion.one (v.2,w.2) : Expansion _) = _
    simp [tensorCount,Expansion.one,Cell.val,mass]
  have n : topsOf (hit (Perm.andVal v w)).val = topsOf (hit v).val + topsOf (hit w).val := by
    change tops (conj v.1 w.1) (Expansion.one (v.2,w.2) : Expansion _) = _
    simp [tops,Expansion.one,Cell.val,topsOf]
  unfold worth
  rw [m,n]
  change (((Wide.graph (Perm.andVal v w)).support.card : ℕ) : ℤ) + _ - _ = _
  rw [graph_and,support_fork,Multiset.card_add]
  change _ = ((Wide.graph v).support.card : ℤ) + _ - _ + ((Wide.graph w).support.card + _ - _) - 2
  push_cast; ring

lemma worth_add (h : AddCell x y z) : worth z = worth x + worth y := by
  have m : mass z.val = mass x.val + mass y.val := by
    cases h with
    | left y => exact (Nat.zero_add _).symm
    | right x => rfl
    | plus A s t => exact tensors_glue A s t
  have n : topsOf z.val = topsOf x.val + topsOf y.val := by
    cases h with
    | left y => exact (Nat.zero_add _).symm
    | right x => rfl
    | plus A s t => exact tops_glue A s t
  unfold worth
  rw [h.draw,support_merge,Multiset.card_add,m,n]
  push_cast; ring

lemma gain_fold (h : Fold l m p) : gain p = gain l + gain m := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [gain_cons,gain_cons,gain_cons,ih,worth_add a]; ring

end PWS.LKStar.Units.Structural.G13.Whole
