import ProofsWithoutSyntax.LKStarHughesNames
import ProofsWithoutSyntax.LKStarCompoundCertificate

/-!
# Ports without default rules

If no default rule occurs in the expansion trees of the two ports, no root loses its
expansion tree in the calculation of G8b. Then a cut of two Mix-free proofs has only
Mix-free results, also when ports or contexts are copied.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula Graph Compound
open Image hiding hit blanks
open Perm (Addr ASeq Val)
open Compound.Cell

variable {x y z u v x' y' u' z' : Slot} {l m p q d e f k a b g : Rows} {w t : Marks}
  {A : Formula} {R : Compound.Cut}

/-! ## Trees without default rules -/

/-- Every disjunction in the tree has both parts. -/
def FullTree : (A : Formula) → Tree ℕ A → Prop
  | .lit _ _, _ => True
  | .conj A B, s => ∀ w ∈ s.terms, FullTree A w.1 ∧ FullTree B w.2
  | .disj A B, .both s t => FullTree A s ∧ FullTree B t
  | .disj _ _, _ => False

/-- The disjunctions of t have the same parts as in s, and every pair at a conjunction of t
is like one of s. -/
def LikeTree : (A : Formula) → Tree ℕ A → Tree ℕ A → Prop
  | .lit _ _, _, _ => True
  | .conj A B, s, t => ∀ w ∈ t.terms, ∃ v ∈ s.terms, LikeTree A v.1 w.1 ∧ LikeTree B v.2 w.2
  | .disj A _, .left s, .left t => LikeTree A s t
  | .disj _ B, .right s, .right t => LikeTree B s t
  | .disj A B, .both s u, .both t v => LikeTree A s t ∧ LikeTree B u v
  | .disj _ _, _, _ => False

lemma likeTree_refl (A : Formula) (t : Tree ℕ A) : LikeTree A t t := by
  induction A with
  | lit => trivial
  | conj A B i j => exact fun w m => ⟨w,m,i _,j _⟩
  | disj A B i j =>
    cases t with
    | left s => exact i s
    | right s => exact j s
    | both s u => exact ⟨i s,j u⟩

lemma likeTree_trans {s t r : Tree ℕ A} (h : LikeTree A s t) (k : LikeTree A t r) :
    LikeTree A s r := by
  induction A with
  | lit => trivial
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
  | lit => trivial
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
    LikeTree A (Atomic.glue A s t) (Atomic.glue A s' t') := by
  induction A with
  | lit => trivial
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
    LikeTree A s (Atomic.glue A t t') := by
  induction A with
  | lit => trivial
  | conj A B i j =>
    intro w m
    exact (Multiset.mem_add.mp m).elim (h w) (k w)
  | disj A B i j =>
    cases s <;> cases t <;> try exact h.elim
    all_goals cases t' <;> try exact k.elim
    · exact i h k
    · exact j h k
    · exact ⟨i h.1 k.1,j h.2 k.2⟩

lemma likeTree_full {s t : Tree ℕ A} (h : LikeTree A s t) (k : FullTree A s) : FullTree A t := by
  induction A with
  | lit => trivial
  | conj A B i j =>
    intro w m
    obtain ⟨v,n,a,b⟩ := h w m
    exact ⟨i a (k v n).1,j b (k v n).2⟩
  | disj A B i j =>
    cases s <;> cases t <;> first | exact h.elim | exact k.elim | exact ⟨i h.1 k.1,j h.2 k.2⟩

/-! ## The same for slots -/

inductive Like : Slot → Slot → Prop
  | off (A : Formula) : Like (gap A) (gap A)
  | on {A : Formula} {s t : Tree ℕ A} (h : LikeTree A s t) : Like (hit ⟨A,s⟩) (hit ⟨A,t⟩)

/-- A slot in use, without a default rule. -/
def Filled : Slot → Prop
  | gap _ => False
  | hit v => FullTree v.1 v.2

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

lemma Like.filled (h : Like x y) (k : Filled x) : Filled y := by
  cases h with
  | off A => exact k
  | on h => exact likeTree_full h k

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
    obtain rfl := add_unique i (.left y)
    have hy : z.ty = y'.ty := k.ty.symm
    rw [hy] at j
    obtain rfl := add_unique j (.left y')
    exact k
  | @on A s s' h =>
    cases k with
    | off B =>
      obtain rfl : A = B := i.types.1
      obtain rfl := add_unique i (.right (hit ⟨A,s⟩))
      obtain rfl := add_unique j (.right (hit ⟨A,s'⟩))
      exact .on h
    | @on B t t' k =>
      obtain rfl : A = B := i.types.1
      obtain rfl := add_unique i (.plus A s t)
      obtain rfl := add_unique j (.plus A s' t')
      exact .on (likeTree_glue h k)

lemma Like.double (h : Like x y) (k : Like x y') (j : AddCell y y' z) : Like x z := by
  cases h with
  | off A =>
    cases k
    obtain rfl := add_unique j (.left (gap A))
    exact .off A
  | @on A s t h =>
    cases k with
    | @on _ _ t' k =>
      obtain rfl := add_unique j (.plus A t t')
      exact .on (likeTree_double h k)

lemma filled_par (h : Filled (par x y)) : Filled x ∧ Filled y := by
  cases x <;> cases y <;> first | exact h.elim | exact h

lemma filled_and {v w : Val ℕ} (h : Filled (hit (Perm.andVal v w))) :
    Filled (hit v) ∧ Filled (hit w) := h (v.2,w.2) (Multiset.mem_singleton_self _)

lemma filled_plus (o : Positive A) {s t : Tree ℕ A} (h : FullTree A (Atomic.glue A s t)) :
    FullTree A s ∧ FullTree A t := by
  cases A with
  | lit => exact ⟨trivial,trivial⟩
  | conj A B =>
    exact ⟨fun w m => h w (Multiset.mem_add.mpr (.inl m)),
      fun w m => h w (Multiset.mem_add.mpr (.inr m))⟩
  | disj A B => exact o.elim

lemma Filled.hit (h : Filled x) : ∃ v, x = Cell.hit v := by
  cases x with
  | gap A => exact h.elim
  | hit v => exact ⟨v,rfl⟩

/-! ## The same for lists -/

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

/-- Copies of the context f, possibly none. -/
def Copies (f d : Rows) : Prop := d = blanks (ctx f) ∨ Likes f d

lemma Copies.tagged (g : ℕ → ℕ) (h : Copies f d) : Copies f (tag g d) :=
  h.imp (fun h => by rw [h,tag_blanks]) fun h => h.tagged g

lemma Copies.like (h : Copies f d) (k : Likes d e) : Copies f e := by
  rcases h with rfl|h
  · exact .inl (likes_blanks k)
  · exact .inr (h.trans k)

lemma Copies.right (h : Copies f d) (k : Likes f e) (j : Fold d e p) : Likes f p := by
  rcases h with rfl|h
  · rw [← k.ctx] at j
    exact fold_left j ▸ k
  · exact h.double k j

lemma Copies.left (h : Likes f d) (k : Copies f e) (j : Fold d e p) : Likes f p := by
  rcases k with rfl|k
  · rw [← h.ctx] at j
    exact fold_right j ▸ h
  · exact h.double k j

lemma Copies.fold (h : Copies f d) (k : Copies f e) (j : Fold d e p) : Copies f p := by
  rcases h with rfl|h
  · rcases k with rfl|k
    · have j : Fold (blanks (ctx (blanks (ι:=ℕ) (ctx f)))) (blanks (ctx f)) p := by
        rwa [ctx_blanks]
      exact .inl (fold_left j)
    · exact .inr (Copies.right (.inl rfl) k j)
  · exact .inr (Copies.left h k j)

/-! ## The number of Mix rules -/

/-- Twice the number of links without the conjunctions. For a proof this is two more than
twice the number of its Mix rules. -/
def gain (l : Rows) : ℤ := (Compound.ends l).card - 2 * Compound.weight l

def worth (x : Slot) : ℤ := x.draw.support.card - 2 * mass x.val

@[simp] lemma gain_nil : gain [] = 0 := by simp [gain,Compound.ends,live,bag,Compound.weight]

@[simp] lemma gain_cons : gain (x :: l) = worth x + gain l := by
  simp only [gain,worth,ends_cons,Multiset.card_add,Compound.weight,List.map_cons,List.sum_cons]
  push_cast; ring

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
  simp [worth,Cell.draw,Graph.empty,support,Cell.val,mass]

lemma gain_blanks (Δ : Seq) : gain (blanks Δ) = 0 := by
  induction Δ with
  | nil => exact gain_nil
  | cons A Δ ih =>
    change gain (gap A :: blanks Δ) = 0
    rw [gain_cons,ih,worth_gap]; rfl

lemma tensors_rename (g : ℕ → ℕ) (A : Formula) (t : Tree ℕ A) :
    tensorCount A (Tree.rename g A t) = tensorCount A t := by
  induction A with
  | lit => rfl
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

@[simp] lemma worth_rename (g : ℕ → ℕ) (x : Slot) : worth (x.rename g) = worth x := by
  unfold worth
  rw [rename_draw]
  cases x with
  | gap A => simp [Cell.draw,Graph.empty,support,Graph.rename,Cell.rename,Cell.val]
  | hit v =>
    have : mass ((Cell.hit v).rename g).val = mass (Cell.hit v).val := tensors_rename g v.1 v.2
    rw [this]
    simp [support,Graph.rename]

@[simp] lemma gain_tag (g : ℕ → ℕ) (l : Rows) : gain (tag g l) = gain l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change gain (x.rename g :: tag g l) = _
    rw [gain_cons,gain_cons,ih,worth_rename]

@[simp] lemma worth_par (x y : Slot) : worth (par x y) = worth x + worth y := by
  have : mass (par x y).val = mass x.val + mass y.val := by
    cases x <;> cases y <;> simp [par,Cell.val,mass,Image.left,Image.right,Image.both,tensorCount]
  unfold worth
  rw [par_draw,support_fork,Multiset.card_add,this]
  push_cast; ring

lemma worth_join (v w : Val ℕ) :
    worth (hit (Perm.andVal v w)) = worth (hit v) + worth (hit w) - 2 := by
  have m : mass (hit (Perm.andVal v w)).val = 1 + (mass (hit v).val + mass (hit w).val) := by
    change tensorCount (conj v.1 w.1) (Expansion.one (v.2,w.2) : Expansion _) = _
    simp [tensorCount,Expansion.one,Cell.val,mass]
  unfold worth
  rw [m]
  change (((Image.graph (Perm.andVal v w)).support.card : ℕ) : ℤ) - _ = _
  rw [graph_and,support_fork,Multiset.card_add]
  change _ = ((Image.graph v).support.card : ℤ) - _ + ((Image.graph w).support.card - _) - 2
  push_cast; ring

lemma tensors_glue (A : Formula) (s t : Tree ℕ A) :
    tensorCount A (Atomic.glue A s t) = tensorCount A s + tensorCount A t := by
  induction A with
  | lit => rfl
  | conj A B i j =>
    change (Multiset.map _ (s.terms + t.terms)).sum = _
    rw [Multiset.map_add,Multiset.sum_add]; rfl
  | disj A B i j =>
    cases s <;> cases t <;> simp only [Atomic.glue,tensorCount,i,j] <;> omega

lemma worth_add (h : AddCell x y z) : worth z = worth x + worth y := by
  have m : mass z.val = mass x.val + mass y.val := by
    cases h with
    | left y => exact (Nat.zero_add _).symm
    | right x => rfl
    | plus A s t => exact tensors_glue A s t
  unfold worth
  rw [h.draw,support_merge,Multiset.card_add,m]
  push_cast; ring

lemma worth_atom (n i : ℕ) (s : Bool) : worth (hit (atom n s i)) = 1 := by
  have : (hit (atom n s i)).draw.support.card = 1 := by
    change (Image.graph (atom n s i)).support.card = 1
    rw [graph_atom]; rfl
  unfold worth
  rw [this]; rfl

lemma gain_fold (h : Fold l m p) : gain p = gain l + gain m := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [gain_cons,gain_cons,gain_cons,ih,worth_add a]; ring

/-- A proof has at least one link more than conjunctions. -/
lemma gain_low (h : Sweep forest R A z f w l d) : 2 ≤ gain (input w) := by
  have pair (n i : ℕ) (r s : Bool) : 2 ≤ gain (input [(forest.point n false i,r),
      (forest.point n true i,s)]) := by
    change 2 ≤ gain [hit (atom n false i),hit (atom n true i)]
    rw [gain_cons,gain_cons,worth_atom,worth_atom,gain_nil]; norm_num
  induction h with
  | ax n i => exact pair n i _ _
  | plugL i e => exact pair _ i _ _
  | plugR i e => exact pair _ i _ _
  | perm r _ ih => rwa [← gain_perm (route_input r)]
  | gap B _ ih => rw [input_cons,gain_cons,worth_gap]; simpa using ih
  | par _ ih =>
    simp only [input_cons,gain_cons] at ih ⊢
    change 2 ≤ worth (par _ _) + _
    rw [worth_par]; omega
  | sum i _ _ ih | split i _ ih =>
    simp only [input_cons,gain_cons] at ih ⊢
    rw [worth_add i]; omega
  | mix _ _ _ i j => rw [input_app,gain_app]; omega
  | tensor _ _ _ i j | fire _ _ _ _ i j =>
    simp only [input_cons,gain_cons,input_app,gain_app] at i j ⊢
    change 2 ≤ worth (hit (Perm.andVal _ _)) + _
    rw [worth_join]; omega

/-! ## Cuts of full ports -/

/-- Full ports without Mix: every root keeps a tree like the old one, and no Mix arises. -/
def Thrifty (R : Compound.Cut) : Prop := ∀ {x l y m p q}, R x l y m p q → y.ty = x.ty.dual →
  Filled x → Filled y → Compound.Sound (x :: l) → Compound.Sound (y :: m) →
    gain (x :: l) = 2 → gain (y :: m) = 2 → Likes l p ∧ Likes m q ∧ gain (p ++ q) = 2

lemma Thrifty.chain (s : Thrifty R) (safe : Safe R) (h : Chain R x l y m u v d p q e)
    (a : u.ty = x.ty.dual) (b : v.ty = y.ty.dual) (hx : Filled x) (hy : Filled y)
    (hu : Filled u) (hv : Filled v) (i : Compound.Sound (x :: l)) (j : Compound.Sound (y :: m))
    (k : Compound.Sound (u :: v :: d)) (gx : gain (x :: l) = 2) (gy : gain (y :: m) = 2)
    (gu : gain (u :: v :: d) = 2) :
    Likes l p ∧ Likes m q ∧ Likes d e ∧ gain (p ++ q ++ e) = 2 := by
  obtain ⟨f,w,t,g,r,hp⟩ := h
  obtain ⟨L,M,G⟩ := s g a hx hu i k gx gu
  cases M with | cons n M =>
  have so := (safe g a i k).2.2
  obtain ⟨N,O,H⟩ := s r (n.ty.trans b) hy (n.filled hv) j (so.perm List.perm_middle) gy
    ((gain_perm List.perm_middle).symm.trans G)
  have len : p.length = f.length := by
    rw [← L.length_eq]
    simpa [ctx] using congrArg List.length hp
  obtain ⟨O,P⟩ := O.parts len
  refine ⟨Likes.trans L O,N,Likes.trans M P,?_⟩
  simp only [gain_app] at H ⊢
  omega

lemma Thrifty.orders (s : Thrifty R) (safe : Safe R) (h : Orders R x l y m u v d p q e)
    (a : u.ty = x.ty.dual) (b : v.ty = y.ty.dual) (hx : Filled x) (hy : Filled y)
    (hu : Filled u) (hv : Filled v) (i : Compound.Sound (x :: l)) (j : Compound.Sound (y :: m))
    (k : Compound.Sound (u :: v :: d)) (gx : gain (x :: l) = 2) (gy : gain (y :: m) = 2)
    (gu : gain (u :: v :: d) = 2) :
    Likes l p ∧ Likes m q ∧ Likes d e ∧ gain (p ++ q ++ e) = 2 := by
  rcases h with h|h
  · exact s.chain safe h a b hx hy hu hv i j k gx gy gu
  · obtain ⟨L,M,N,G⟩ := s.chain safe h b a hy hx hv hu j i (k.perm (.swap ..)) gy gx
      ((gain_perm (.swap ..)).trans gu)
    refine ⟨M,L,N,?_⟩
    simp only [gain_app] at G ⊢
    omega

lemma Thrifty.principal (s : Thrifty R) (safe : Safe R) (h : Principal R x l d y m e z f p k)
    (a : z.ty = (conj x.ty y.ty).dual) (hx : Filled x) (hy : Filled y) (hz : Filled z)
    (hd : Copies f d) (he : Copies f e) (i : Compound.Sound (x :: (l ++ d)))
    (j : Compound.Sound (y :: (m ++ e))) (t : Compound.Sound (z :: f))
    (gx : gain (x :: (l ++ d)) = 2) (gy : gain (y :: (m ++ e)) = 2) (gz : gain (z :: f) = 2) :
    Likes (l ++ m) p ∧ Likes f k ∧ gain (p ++ k) = 2 := by
  obtain ⟨u,v,p,q,b,c,r,g,rfl,h,hp,hq,rfl,F,G⟩ := h
  obtain ⟨hu,hv⟩ := filled_par hz
  rw [par_ty,dual] at a
  obtain ⟨a₁,a₂⟩ := disj.inj a
  obtain ⟨L,M,N,H⟩ := s.orders safe h a₁ a₂ hx hy hu hv i j t.openPar gx gy (by
    rw [gain_cons,worth_par] at gz
    rw [gain_cons,gain_cons]; omega)
  have len {l p : Rows} (h : ctx p = ctx l) : p.length = l.length := by
    simpa [ctx] using congrArg List.length h
  obtain ⟨L₁,L₂⟩ := L.parts (len hp)
  obtain ⟨M₁,M₂⟩ := M.parts (len hq)
  refine ⟨L₁.app M₁,((hd.like L₂).fold (he.like M₂) F).right N G,?_⟩
  simp only [gain_app,gain_fold G,gain_fold F] at H ⊢
  omega

lemma sweep_full (h : Sweep forest R A z f w l d) (o : Positive A) (s : Thrifty R)
    (safe : Safe R) (zt : z.ty = A.dual) (zw : Filled z) (zs : Compound.Sound (z :: f))
    (gz : gain (z :: f) = 2) (n : ∀ v ∈ live (asked w), v.1 = A ∧ Filled (hit v))
    (gw : gain (input w) = 2) :
    Likes (stay w) l ∧ (live (asked w) ≠ [] → Likes f d) ∧ gain (l ++ d) = 2 := by
  have point {c i : ℕ} {r : Bool} (e : lit c (!r) = A) : Like (hit (atom c r i)) z := by
    subst e
    obtain ⟨⟨B,t⟩,rfl⟩ := zw.hit
    obtain rfl : B = lit c r := by
      have : B = (lit c (!r)).dual := zt
      rw [this,dual,Bool.not_not]
    exact .on trivial
  have copies {w l d} (h : Sweep forest R A z f w l d) (k : live (asked w) ≠ [] → Likes f d) :
      Copies f d := by
    by_cases e : live (asked w) = []
    · exact .inl (sweep_quiet h e).2
    · exact .inr (k e)
  induction h with
  | ax a i =>
    refine ⟨likes_refl _,fun h => (h rfl).elim,?_⟩
    rw [gain_app,gain_blanks,add_zero]; exact gw
  | plugL i e => exact ⟨.cons (point e) .nil,fun _ => likes_refl _,gz⟩
  | plugR i e => exact ⟨.cons (point e) .nil,fun _ => likes_refl _,gz⟩
  | perm r _ ih =>
    have p := route_asked r
    obtain ⟨L,M,G⟩ := ih (fun v m => n v (p.mem_iff.mp m)) (by rwa [gain_perm (route_input r)])
    refine ⟨route_like r L,fun h => M fun e => h (List.Perm.eq_nil (e ▸ p.symm)),?_⟩
    rw [gain_app] at G ⊢
    rwa [← gain_perm r.spec.1]
  | gap B _ ih =>
    obtain ⟨L,M,G⟩ := ih n (by rw [input_cons,gain_cons,worth_gap] at gw; omega)
    refine ⟨.cons (.off B) L,M,?_⟩
    rw [List.cons_append,gain_cons,worth_gap]; omega
  | @par x y a b w l d _ ih =>
    obtain ⟨L,M,G⟩ := ih n (by
      rw [input_cons,gain_cons] at gw
      change worth (par x y) + _ = 2 at gw
      rw [worth_par] at gw
      rw [input_cons,input_cons,gain_cons,gain_cons]; omega)
    cases L with | cons i L =>
    cases L with | cons j L =>
    refine ⟨.cons (i.par j) L,M,?_⟩
    change gain (par a b :: (l ++ d)) = 2
    simp only [List.cons_append,gain_cons,worth_par] at G ⊢
    omega
  | @sum x y u a b c w l d g g' _ ih =>
    obtain ⟨L,M,G⟩ := ih n (by
      rw [input_cons,gain_cons,worth_add g] at gw
      rw [input_cons,input_cons,gain_cons,gain_cons]; omega)
    cases L with | cons i L =>
    cases L with | cons j L =>
    refine ⟨.cons (i.add j g g') L,M,?_⟩
    simp only [List.cons_append,gain_cons,worth_add g'] at G ⊢
    omega
  | @split x y u w l d g _ ih =>
    have key : (∀ v ∈ live (x :: y :: asked w), v.1 = A ∧ Filled (hit v)) ∧
        (live (u :: asked w) ≠ [] → live (x :: y :: asked w) ≠ []) := by
      change ∀ v ∈ live (u :: asked w), _ at n
      cases g with
      | left y => exact ⟨n,id⟩
      | right x => cases x <;> exact ⟨n,id⟩
      | plus B s t =>
        have k := n ⟨B,_⟩ (List.mem_cons_self ..)
        obtain rfl : B = A := k.1
        obtain ⟨a,b⟩ := filled_plus o k.2
        refine ⟨fun v m => ?_,fun _ h => by cases h⟩
        rcases List.mem_cons.mp m with rfl|m
        · exact ⟨rfl,a⟩
        rcases List.mem_cons.mp m with rfl|m
        · exact ⟨rfl,b⟩
        · exact n v (List.mem_cons_of_mem _ m)
    obtain ⟨L,M,G⟩ := ih key.1 (by
      rw [input_cons,gain_cons,worth_add g] at gw
      rw [input_cons,input_cons,gain_cons,gain_cons]; omega)
    exact ⟨L,fun h => M (key.2 h),G⟩
  | mix h h' _ _ _ =>
    have := gain_low h
    have := gain_low h'
    rw [input_app,gain_app] at gw
    omega
  | @tensor b c x y u w t l m d e p k h h' g i j =>
    change ∀ v ∈ live (asked (w ++ t)), _ at n
    rw [asked_app,live_app] at n
    rw [input_cons,input_app,gain_cons,gain_app] at gw
    change worth (hit (Perm.andVal b c)) + _ = 2 at gw
    rw [worth_join] at gw
    have lo := gain_low h
    have lo' := gain_low h'
    rw [input_cons,gain_cons] at lo lo'
    obtain ⟨L,M,G⟩ := i (fun v m => n v (List.mem_append_left _ m))
      (by rw [input_cons,gain_cons]; omega)
    obtain ⟨L',M',G'⟩ := j (fun v m => n v (List.mem_append_right _ m))
      (by rw [input_cons,gain_cons]; omega)
    have cd := copies h M
    have ce := copies h' M'
    cases L with | cons a L =>
    cases L' with | cons a' L' =>
    obtain ⟨b',rfl⟩ : ∃ v, x = hit v := by cases a; exact ⟨_,rfl⟩
    obtain ⟨c',rfl⟩ : ∃ v, y = hit v := by cases a'; exact ⟨_,rfl⟩
    obtain ⟨rfl,rfl,F⟩ := rejoin_live g
    refine ⟨.cons ((a.rename even).join (a'.rename odd)) ?_,fun q => ?_,?_⟩
    · change Likes (stay (w ++ t)) _
      rw [stay_app]
      exact Likes.app (Likes.tagged even L) (Likes.tagged odd L')
    · change live (asked (w ++ t)) ≠ [] at q
      rw [asked_app,live_app] at q
      by_cases r : live (asked w) = []
      · rw [r,List.nil_append] at q
        exact (cd.tagged even).right ((M' q).tagged odd) F
      · exact Copies.left ((M r).tagged even) (ce.tagged odd) F
    · have e₁ := worth_rename even (hit b')
      have e₂ := worth_rename odd (hit c')
      change worth (hit (b'.rename even)) = _ at e₁
      change worth (hit (c'.rename odd)) = _ at e₂
      simp only [List.cons_append,gain_cons,gain_app,gain_fold F,gain_tag] at G G' ⊢
      rw [worth_join,e₁,e₂]
      omega
  | @fire b c x y w t l m d e p k eq h h' g i j =>
    change ∀ v ∈ Perm.andVal b c :: live (asked (w ++ t)), _ at n
    obtain ⟨n₀,n⟩ := List.forall_mem_cons.mp n
    rw [asked_app,live_app] at n
    rw [input_cons,input_app,gain_cons,gain_app] at gw
    change worth (hit (Perm.andVal b c)) + _ = 2 at gw
    rw [worth_join] at gw
    have lo := gain_low h
    have lo' := gain_low h'
    rw [input_cons,gain_cons] at lo lo'
    obtain ⟨L,M,G⟩ := i (fun v m => n v (List.mem_append_left _ m))
      (by rw [input_cons,gain_cons]; omega)
    obtain ⟨L',M',G'⟩ := j (fun v m => n v (List.mem_append_right _ m))
      (by rw [input_cons,gain_cons]; omega)
    have cd := copies h M
    have ce := copies h' M'
    have so := (h.safe safe zt zs).2.2
    have so' := (h'.safe safe zt zs).2.2
    cases L with | cons a L =>
    cases L' with | cons a' L' =>
    obtain ⟨fb,fc⟩ := filled_and n₀.2
    obtain ⟨N,O,H⟩ := s.principal safe g (by rw [zt,a.ty,a'.ty,← eq]; rfl) (a.filled fb)
      (a'.filled fc) zw cd ce so so' zs G G' gz
    refine ⟨?_,fun _ => O,H⟩
    change Likes (stay (w ++ t)) _
    rw [stay_app]
    exact Likes.trans (Likes.app L L') N

lemma Thrifty.receive (s : Thrifty R) (safe : Safe R) : Thrifty (Receive forest R) := by
  rintro x l y m p q ⟨o,h⟩ e hx hy i j gx gy
  obtain ⟨v,rfl⟩ := hx.hit
  have k := sweep_full h o s safe e hy j gy
    (by
      rw [asked_true,asked_quiet]
      intro w m
      obtain rfl := List.mem_singleton.mp m
      exact ⟨rfl,hx⟩)
    (by rw [input_cons,input_quiet]; exact gx)
  rw [stay_true,stay_quiet,asked_true,asked_quiet] at k
  exact ⟨k.1,k.2.1 (by intro h; cases h),k.2.2⟩

lemma Thrifty.round (s : Thrifty R) (safe : Safe R) : Thrifty (Round forest R) := by
  intro x l y m p q h e hx hy i j gx gy
  cases h with
  | erase g => cases g <;> [exact hx.elim; exact hy.elim]
  | left _ _ g => exact s.receive safe g e hx hy i j gx gy
  | right _ _ g =>
    obtain ⟨L,M,G⟩ := s.receive safe g (turn e) hy hx j i gy gx
    exact ⟨M,L,(gain_perm List.perm_append_comm).trans G⟩

/-- A cut of two Mix-free proofs whose ports have no default rule: every root keeps a tree
like the old one, and the result is Mix-free. -/
theorem full_calculate (h : Calculate forest x l y m p q) (e : y.ty = x.ty.dual)
    (hx : Filled x) (hy : Filled y) (i : Compound.Sound (x :: l)) (j : Compound.Sound (y :: m))
    (gx : gain (x :: l) = 2) (gy : gain (y :: m) = 2) :
    Likes l p ∧ Likes m q ∧ gain (p ++ q) = 2 := by
  have all (n : ℕ) : Thrifty (run forest n) := by
    induction n with
    | zero => intro _ _ _ _ _ _ h; exact False.elim h
    | succ n ih => exact ih.round (run_correct n).1
  exact all _ h e hx hy i j gx gy

end PWS.LKStar.Hughes
