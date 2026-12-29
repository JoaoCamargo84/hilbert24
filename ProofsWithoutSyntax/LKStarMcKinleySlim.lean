import ProofsWithoutSyntax.LKStarMcKinleyBound
import ProofsWithoutSyntax.LKStarMcKinleySmaller

/-!
# All runs on the net of Example 15

In every run of McKinley's reductions on the net of Example 15 the only contraction has to
copy the witness over (p ∨ p) ∧ (q ∧ p) as a whole. Hence no positive leaf of a root ever
gets a second wire, whatever subnets are chosen and in whatever order the cuts are taken.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.McKinley

open PWS.LKStar.Formula PWS.LKStar.Graph
open PWS.LKStar.Image hiding ends Rows hit blanks
open PWS.LKStar.Compound (Cell Row Rows Sound live ends)
open Perm (Val andVal andVal_inj)

variable {ι κ : Type} {A B : Formula} {S : Set ι} {b : Prop}

/-! ## Slim trees -/

/-- Positive leaves have one wire. For b, conjunctions also have one witness. -/
def Slim (b : Prop) : (A : Formula) → Tree ι A → Prop
  | .lit _ s, t => s = true → (Expansion.terms t).card = 1
  | .conj A B, t => (∀ w ∈ Expansion.terms t, Slim b A w.1 ∧ Slim b B w.2) ∧
      (b → (Expansion.terms t).card = 1)
  | .disj A _, .left s => Slim b A s
  | .disj _ B, .right s => Slim b B s
  | .disj A B, .both s t => Slim b A s ∧ Slim b B t

lemma Slim.weaken {t : Tree ι A} (h : Slim b A t) : Slim False A t := by
  induction A with
  | lit => exact h
  | conj A B i j => exact ⟨fun w m => ⟨i (h.1 w m).1,j (h.1 w m).2⟩,False.elim⟩
  | disj A B i j =>
    cases t with
    | left s => exact i h
    | right s => exact j h
    | both s u => exact ⟨i h.1,j h.2⟩

lemma slim_low (h : Low A) (t : Tree ι A) : Slim False A t := by
  induction A with
  | lit a s => intro e; cases h.symm.trans e
  | conj A B i j => exact ⟨fun w _ => ⟨i h.1 _,j h.2 _⟩,False.elim⟩
  | disj A B i j =>
    cases t with
    | left s => exact i h.1 s
    | right s => exact j h.2 s
    | both s u => exact ⟨i h.1 s,j h.2 u⟩

lemma slim_sub {f : Token ι → Expansion κ} (hf : ∀ i, (f (i,true)).terms.card = 1)
    {t : Tree ι A} (h : Slim b A t) : Slim b A (sub f A t) := by
  induction A with
  | lit a s =>
    rintro rfl
    obtain ⟨i,e⟩ := Multiset.card_eq_one.mp (h rfl)
    change (Multiset.bind _ _).card = 1
    rw [e,Multiset.singleton_bind]; exact hf i
  | conj A B i j =>
    refine ⟨fun w m => ?_,fun k => (Multiset.card_map _ _).trans (h.2 k)⟩
    obtain ⟨v,n,rfl⟩ := Multiset.mem_map.mp m
    exact ⟨i (h.1 v n).1,j (h.1 v n).2⟩
  | disj A B i j =>
    cases t with
    | left s => exact i h
    | right s => exact j h
    | both s u => exact ⟨i h.1,j h.2⟩

lemma some_terms {α : Type} {m : Multiset α} {t : Expansion α} (h : some? m = some t) :
    t.terms = m := by
  unfold some? at h
  split at h
  · cases Option.some.inj h; rfl
  · cases h

lemma one_le {α : Type} {t : Expansion α} (h : t.terms.card ≤ 1) : t.terms.card = 1 :=
  le_antisymm h (Multiset.card_pos.mpr t.nonempty)

lemma slim_prune {t t' : Tree ι A} (h : Slim b A t) (e : prune S A t = some t') : Slim b A t' := by
  induction A with
  | lit a s =>
    intro k
    refine one_le (t:=(t' : Expansion ι)) ?_
    rw [some_terms e]
    exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans (h k).le
  | conj A B i j =>
    have T := some_terms (t:=(t' : Expansion (Tree ι A × Tree ι B))) e
    refine ⟨fun w m => ?_,fun k => one_le (t:=(t' : Expansion (Tree ι A × Tree ι B))) ?_⟩
    · have m : w ∈ (t' : Expansion (Tree ι A × Tree ι B)).terms := m
      rw [T] at m
      obtain ⟨v,n,q⟩ := (Multiset.mem_filterMap _ _).mp m
      obtain ⟨x,p,q⟩ := Option.bind_eq_some_iff.mp q
      obtain ⟨y,r,rfl⟩ := Option.map_eq_some_iff.mp q
      exact ⟨i (h.1 v n).1 p,j (h.1 v n).2 r⟩
    · obtain ⟨x,hx⟩ := Multiset.card_eq_one.mp (h.2 k)
      rw [T,hx]
      rw [← Multiset.coe_singleton,Multiset.filterMap_coe,Multiset.coe_card]
      exact List.length_filterMap_le _ _
  | disj A B i j =>
    cases t with
    | left s => obtain ⟨x,p,rfl⟩ := Option.map_eq_some_iff.mp e; exact i h p
    | right s => obtain ⟨x,p,rfl⟩ := Option.map_eq_some_iff.mp e; exact j h p
    | both s u =>
      simp only [prune] at e
      split at e <;> cases e
      · rename_i p q; exact ⟨i h.1 p,j h.2 q⟩
      · rename_i p q; exact i h.1 p
      · rename_i p q; exact j h.2 q

/-- A conjunction inside S is copied witness by witness. -/
lemma slim_dup {t : Tree ι (conj A B)} (h : Slim False (conj A B) t) (w : Within S (supp _ t)) :
    Slim False (conj A B) (dup S (conj A B) t) := by
  refine ⟨fun x m => ?_,False.elim⟩
  obtain ⟨v,n,m⟩ := Multiset.mem_bind.mp m
  have c (b : Bool) (i : ι) : (copy b (i,true)).terms.card = 1 := Multiset.card_singleton _
  have k : Within S (supp A v.1 + supp B v.2) := fun u hu =>
    w u (by rw [supp_conj]; exact Multiset.mem_bind.mpr ⟨v,n,hu⟩)
  unfold pair at m
  rw [ite_eq_left k] at m
  obtain ⟨a,b⟩ := h.1 v n
  rcases Multiset.mem_add.mp m with m|m <;> cases Multiset.mem_singleton.mp m <;>
    exact ⟨slim_sub (c _) a,slim_sub (c _) b⟩

def SlimV (b : Prop) (v : Val ι) : Prop := Slim b v.1 v.2

lemma slim_and {v w : Val ι} : SlimV b (andVal v w) ↔ SlimV b v ∧ SlimV b w := by
  refine ⟨fun h => h.1 _ (Multiset.mem_singleton_self _),fun h => ⟨fun x m => ?_,fun _ => rfl⟩⟩
  cases Multiset.mem_singleton.mp m
  exact h

lemma slim_atom (a : ℕ) (s : Bool) (i : ι) : SlimV b (atom a s i) := fun _ => rfl

lemma slim_neg (a : ℕ) (T : Expansion ι) : SlimV b (⟨lit a false,T⟩ : Val ι) := fun e => nomatch e

lemma put_one {x : ℕ} {T : Expansion ℕ} (i : ℕ) : (put x true T (i,true)).terms.card = 1 := by
  rw [put,ite_eq_right (by simp)]; rfl

lemma number_one (i : ℕ × Bool) : (number (i,true)).terms.card = 1 := rfl
lemma copy_one (b : Bool) (i : ι) : (copy b (i,true)).terms.card = 1 := rfl

/-! ## After the contraction -/

/-- All cuts have one witness at every conjunction, and all positive leaves have one wire. -/
def Settled (N : State ι) : Prop :=
  (∀ c ∈ N.cuts, SlimV True c.left ∧ SlimV True c.right) ∧ ∀ v ∈ live N.roots, SlimV False v

lemma not_contracted {C : Formula} {c : Contractible C} {s₁ s₂ : Tree ℕ C} (p : Positive C)
    (h : Slim True C (contract c s₁ s₂)) : False := by
  cases p with
  | atom =>
    cases c
    have := h rfl
    have a := Multiset.card_pos.mpr (Expansion.nonempty (s₁ : Expansion ℕ))
    have b := Multiset.card_pos.mpr (Expansion.nonempty (s₂ : Expansion ℕ))
    change (Expansion.terms (s₁ : Expansion ℕ) + Expansion.terms (s₂ : Expansion ℕ)).card = 1 at this
    rw [Multiset.card_add] at this
    omega
  | @tensor C D =>
    cases c
    have := h.2 trivial
    have a := Multiset.card_pos.mpr (Expansion.nonempty (s₁ : Expansion (Tree ℕ C × Tree ℕ D)))
    have b := Multiset.card_pos.mpr (Expansion.nonempty (s₂ : Expansion (Tree ℕ C × Tree ℕ D)))
    change (Expansion.terms (s₁ : Expansion (Tree ℕ C × Tree ℕ D)) +
      Expansion.terms (s₂ : Expansion (Tree ℕ C × Tree ℕ D))).card = 1 at this
    rw [Multiset.card_add] at this
    omega

lemma live_sub {f : Token ι → Expansion κ} {r : Row ι} {v : Val κ}
    (m : v ∈ live (r.map (cell (some ∘ subV f)))) : ∃ w ∈ live r, v = subV f w := by
  rw [live_cell,List.filterMap_eq_map] at m
  obtain ⟨w,m₁,rfl⟩ := List.mem_map.mp m
  exact ⟨w,m₁,rfl⟩

lemma settled_prune {cs : List (Cut ℕ)} {r : Row ℕ} {S : Set ℕ} (h : Settled ⟨cs,r⟩) :
    Settled ⟨cs.filterMap (Cut.prune S),r.map (cell (pruneV S))⟩ := by
  have go {b : Prop} {v w : Val ℕ} (h : SlimV b v) (e : pruneV S v = some w) : SlimV b w := by
    obtain ⟨t,p,rfl⟩ := Option.map_eq_some_iff.mp e
    exact slim_prune h p
  constructor
  · intro d m
    obtain ⟨e,me,m⟩ := List.mem_filterMap.mp m
    obtain ⟨x,p,m⟩ := Option.bind_eq_some_iff.mp m
    obtain ⟨y,q,rfl⟩ := Option.map_eq_some_iff.mp m
    exact ⟨go (h.1 e me).1 p,go (h.1 e me).2 q⟩
  · intro v m
    have m : v ∈ live (r.map (cell (pruneV S))) := m
    rw [live_cell] at m
    obtain ⟨w,mw,m⟩ := List.mem_filterMap.mp m
    exact go (h.2 w mw) m

lemma settled_sub {f : Token ι → Expansion κ} (hf : ∀ i, (f (i,true)).terms.card = 1)
    {N : State ι} (h : Settled N) : Settled (N.sub f) := by
  constructor
  · intro d m
    obtain ⟨c,m₁,rfl⟩ := List.mem_map.mp m
    exact ⟨slim_sub hf (h.1 c m₁).1,slim_sub hf (h.1 c m₁).2⟩
  · intro v m
    obtain ⟨w,m₁,rfl⟩ := live_sub m
    exact slim_sub hf (h.2 w m₁)

lemma settled_step {N M : State ℕ} (h : Settled N) (s : Step N M) : Settled M := by
  cases s with
  | order p => exact ⟨fun c m => h.1 c (p.mem_iff.mpr m),h.2⟩
  | turn =>
    obtain ⟨a,k⟩ := List.forall_mem_cons.mp h.1
    exact ⟨List.forall_mem_cons.mpr ⟨a.symm,k⟩,h.2⟩
  | logical =>
    obtain ⟨⟨a,b⟩,k⟩ := List.forall_mem_cons.mp h.1
    obtain ⟨a₁,a₂⟩ := slim_and.mp a
    exact ⟨List.forall_mem_cons.mpr ⟨⟨a₁,b.1⟩,List.forall_mem_cons.mpr ⟨⟨a₂,b.2⟩,k⟩⟩,h.2⟩
  | yank => exact settled_sub put_one ⟨(List.forall_mem_cons.mp h.1).2,h.2⟩
  | contraction p => exact (not_contracted p (List.forall_mem_cons.mp h.1).1.1).elim
  | weak₁ _ _ _ _ S =>
    obtain ⟨⟨a,b⟩,k⟩ := List.forall_mem_cons.mp h.1
    have q := settled_prune (S:=S) ⟨k,h.2⟩
    exact ⟨List.forall_mem_cons.mpr ⟨⟨(slim_and.mp a).1,b⟩,q.1⟩,q.2⟩
  | weak₂ _ _ _ _ S =>
    obtain ⟨⟨a,b⟩,k⟩ := List.forall_mem_cons.mp h.1
    have q := settled_prune (S:=S) ⟨k,h.2⟩
    exact ⟨List.forall_mem_cons.mpr ⟨⟨(slim_and.mp a).2,b⟩,q.1⟩,q.2⟩

/-! ## Before the contraction -/

/-- The witness over (p ∨ p) ∧ (q ∧ p). -/
def dee (o n m z : ℕ) : Val ℕ :=
  andVal (both (atom 0 true o) (atom 0 true n)) (andVal (atom 1 true m) (atom 0 true z))

lemma both_inj {v w v' w' : Val ι} (h : both v w = both v' w') : v = v' ∧ w = w' := by
  obtain ⟨A,s⟩ := v
  obtain ⟨B,t⟩ := w
  obtain ⟨A',s'⟩ := v'
  obtain ⟨B',t'⟩ := w'
  cases congrArg Sigma.fst h
  cases eq_of_heq (Sigma.mk.inj h).2
  exact ⟨rfl,rfl⟩

lemma left_both {c v w : Val ι} {D : Formula} (h : Image.left c D = both v w) : False := by
  obtain ⟨A,s⟩ := c
  obtain ⟨B,t⟩ := v
  obtain ⟨C,u⟩ := w
  cases congrArg Sigma.fst h
  cases eq_of_heq (Sigma.mk.inj h).2

lemma right_both {d v w : Val ι} {C : Formula} (h : Image.right C d = both v w) : False := by
  obtain ⟨A,s⟩ := d
  obtain ⟨B,t⟩ := v
  obtain ⟨C,u⟩ := w
  cases congrArg Sigma.fst h
  cases eq_of_heq (Sigma.mk.inj h).2

lemma toks_or {v w : Val ι} : (both v w).toks = v.toks + w.toks := supp_both _ _

lemma toks_dee (o n m z : ℕ) : (dee o n m z).toks =
    {(o,true)} + {(n,true)} + ({(m,true)} + {(z,true)}) := by
  rw [dee,toks_and,toks_and,toks_or,Smaller.toks_atom,Smaller.toks_atom,Smaller.toks_atom,
    Smaller.toks_atom]

lemma slim_dee (o n m z : ℕ) : SlimV b (dee o n m z) :=
  slim_and.mpr ⟨⟨slim_atom _ _ _,slim_atom _ _ _⟩,slim_and.mpr ⟨slim_atom _ _ _,slim_atom _ _ _⟩⟩

/-- A subnet with the wires o and m also contains z. A path goes from o through the outer
conjunction to m. -/
theorem forced {S : Set ℕ} {l : List (Val ℕ)} {o n m z : ℕ} (V : Subnet S l)
    (d : dee o n m z ∈ l) (ho : o ∈ S) (hm : m ∈ S) : z ∈ S := by
  by_contra k
  let P : Arm ℕ := (Perm.Val.toks (both (atom 0 true o) (atom 0 true n)),
    Perm.Val.toks (andVal (atom 1 true m) (atom 0 true z)))
  have t : Tens l P := ⟨_,d,arms_and.mpr (.inl rfl)⟩
  have e₁ : (o,true) ∈ P.1 := (by rw [toks_or,Smaller.toks_atom]; simp :
    (o,true) ∈ Perm.Val.toks (both (atom 0 true o) (atom 0 true n)))
  have e₂ : (m,true) ∈ P.2 := (by rw [toks_and,Smaller.toks_atom]; simp :
    (m,true) ∈ Perm.Val.toks (andVal (atom 1 true m) (atom 0 true z)))
  have e₃ : (z,true) ∈ P.2 := (by rw [toks_and,Smaller.toks_atom,Smaller.toks_atom]; simp :
    (z,true) ∈ Perm.Val.toks (andVal (atom 1 true m) (atom 0 true z)))
  refine V [⟨P,(o,true),(m,true)⟩] ⟨?_,by simp⟩ (List.isChain_singleton _) ?_
    ⟨_,rfl,ho⟩ ⟨_,rfl,hm⟩
  · intro e he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨t,.inl ⟨e₁,e₂⟩⟩
  · intro e he w
    obtain rfl := List.mem_singleton.mp he
    exact k (w (z,true) (Multiset.mem_add.mpr (.inr e₃)))

/-- The roots: everything but D is negative. -/
def Outside (D : Val ℕ) (r : Row ℕ) : Prop := D ∈ live r ∧ ∀ v ∈ live r, Low v.1 ∨ v = D

/-- The contracted cut: two witnesses against the tree with the wires o and m. -/
def Main (o n m : ℕ) (c : Cut ℕ) : Prop := ∃ (A B C D : Formula) (s : Tree ℕ (conj A B))
  (t : Tree ℕ (disj C D)), (c = ⟨⟨_,s⟩,⟨_,t⟩⟩ ∨ c = ⟨⟨_,t⟩,⟨_,s⟩⟩) ∧
    (Expansion.terms s).card = 2 ∧ (∀ w ∈ Expansion.terms s, Slim True A w.1 ∧ Slim True B w.2) ∧
    Slim True _ t ∧ (o,false) ∈ supp _ t ∧ (n,false) ∈ supp _ t ∧ (m,false) ∈ supp _ t

/-- The other cut. -/
def Spare (y z : ℕ) (c : Cut ℕ) : Prop :=
  c = ⟨atom 0 true y,atom 0 false z⟩ ∨ c = ⟨atom 0 false z,atom 0 true y⟩

def Early (o n m y z : ℕ) (N : State ℕ) : Prop := ∃ c cs, N.cuts.Perm (c :: cs) ∧ Main o n m c ∧
  (cs = [] ∨ ∃ d, cs = [d] ∧ Spare y z d) ∧ Outside (dee o n m z) N.roots

lemma heads {α : Type} {P : α → Prop} {a c : α} {l cs : List α} (h : (a :: l).Perm (c :: cs))
    (k : cs = [] ∨ ∃ d, cs = [d] ∧ P d) : a = c ∧ l = cs ∨ P a ∧ l = [c] := by
  rcases k with rfl|⟨d,rfl,k⟩
  · obtain ⟨rfl,rfl⟩ := List.cons.inj (List.perm_singleton.mp h)
    exact .inl ⟨rfl,rfl⟩
  · have m := h.subset (List.mem_cons_self ..)
    rcases List.mem_cons.mp m with rfl|m
    · exact .inl ⟨rfl,List.perm_singleton.mp (List.Perm.cons_inv h)⟩
    · obtain rfl := List.mem_singleton.mp m
      exact .inr ⟨k,List.perm_singleton.mp (List.Perm.cons_inv (h.trans (.swap ..)))⟩

lemma main_turn {o n m : ℕ} {x y : Val ℕ} (h : Main o n m ⟨x,y⟩) : Main o n m ⟨y,x⟩ := by
  obtain ⟨A,B,C,D,s,t,e,k⟩ := h
  refine ⟨A,B,C,D,s,t,?_,k⟩
  rcases e with e|e <;> obtain ⟨rfl,rfl⟩ := Cut.mk.inj e
  · exact .inr rfl
  · exact .inl rfl

lemma spare_turn {y z : ℕ} {u v : Val ℕ} (h : Spare y z ⟨u,v⟩) : Spare y z ⟨v,u⟩ := by
  rcases h with e|e <;> obtain ⟨rfl,rfl⟩ := Cut.mk.inj e
  · exact .inr rfl
  · exact .inl rfl

/-- When z is copied, the other cut is copied or its positive wire stays single. -/
lemma spare_dup {S : Set ℕ} {y z : ℕ} {d : Cut ℕ} {e : Cut (ℕ × Bool)} (hz : z ∈ S)
    (h : Spare y z d) (k : e ∈ d.dup S) : SlimV True e.left ∧ SlimV True e.right := by
  have neg (T : Tree (ℕ × Bool) (lit 0 false)) : Slim True (lit 0 false) T := fun e => nomatch e
  have go (n : ¬ Within S d.val.toks) : SlimV True (dupV S (atom 0 true y)) ∧
      SlimV True (dupV S (atom 0 false z)) := by
    refine ⟨fun _ => ?_,neg _⟩
    have ny : y ∉ S := fun hy => n (by
      rcases h with rfl|rfl <;> rw [Cut.val,toks_and,Smaller.toks_atom,Smaller.toks_atom] <;>
        intro u hu <;> simp only [Multiset.mem_add,Multiset.mem_singleton] at hu <;>
        rcases hu with rfl|rfl <;> assumption)
    have e : (twice S (y,true)).terms.card = 1 := by rw [twice,ite_eq_right ny]; rfl
    exact (congrArg Multiset.card (Multiset.singleton_bind y fun x =>
      (twice S (x,true)).terms)).trans e
  unfold Cut.dup at k
  split_ifs at k with w
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at k
    have c (b : Bool) := slim_sub (copy_one b) (slim_atom (b:=True) 0 true y)
    rcases h with rfl|rfl <;> rcases k with rfl|rfl
    · exact ⟨c false,neg _⟩
    · exact ⟨c true,neg _⟩
    · exact ⟨neg _,c false⟩
    · exact ⟨neg _,c true⟩
  · obtain rfl := List.mem_singleton.mp k
    have g := go w
    rcases h with rfl|rfl
    · exact g
    · exact g.symm

lemma dee_sub {o n m y z : ℕ} {T : Expansion ℕ} :
    subV (put y true T) (dee o n m z) = dee o n m z := by
  have a (c i : ℕ) : subV (put y true T) (atom c true i) = atom c true i :=
    Smaller.put_atom (by simp)
  have e (v w : Val ℕ) : subV (put y true T) (both v w) = both (subV (put y true T) v)
    (subV (put y true T) w) := rfl
  rw [dee,subV_and,subV_and,e,a,a,a,a]

lemma outside_sub {o n m y z : ℕ} {T : Expansion ℕ} {r : Row ℕ} (h : Outside (dee o n m z) r) :
    Outside (dee o n m z) (r.map (cell (some ∘ subV (put y true T)))) := by
  constructor
  · rw [live_cell,List.filterMap_eq_map]
    exact List.mem_map.mpr ⟨_,h.1,dee_sub⟩
  · intro v k
    obtain ⟨w,k₁,rfl⟩ := live_sub k
    rcases h.2 w k₁ with k|rfl
    · exact .inl k
    · exact .inr dee_sub

lemma early_step {o n m y z : ℕ} {N M : State ℕ} (oy : o ≠ y) (ny : n ≠ y) (my : m ≠ y)
    (h : Early o n m y z N) (s : Step N M) : Early o n m y z M ∨ Settled M := by
  obtain ⟨c,cs,p,hc,hs,hr⟩ := h
  cases s with
  | order q => exact .inl ⟨c,cs,q.symm.trans p,hc,hs,hr⟩
  | @turn x₁ x₂ cs' r =>
    left
    rcases heads p hs with ⟨rfl,rfl⟩|⟨k,rfl⟩
    · exact ⟨_,_,.refl _,main_turn hc,hs,hr⟩
    · exact ⟨_,_,.swap ..,hc,.inr ⟨_,rfl,spare_turn k⟩,hr⟩
  | @logical a b c' d cs' r =>
    exfalso
    rcases heads p hs with ⟨rfl,rfl⟩|⟨k|k,rfl⟩
    · obtain ⟨A,B,C,D,s,t,e|e,two,-⟩ := hc <;> obtain ⟨e₁,e₂⟩ := Cut.mk.inj e
      · cases e₁; cases two
      · cases congrArg Sigma.fst e₁
    · cases congrArg Sigma.fst (Cut.mk.inj k).1
    · cases congrArg Sigma.fst (Cut.mk.inj k).1
  | @yank a x T cs' r =>
    left
    rcases heads p hs with ⟨rfl,rfl⟩|⟨k|k,rfl⟩
    · obtain ⟨A,B,C,D,s,t,e|e,-⟩ := hc <;> cases congrArg Sigma.fst (Cut.mk.inj e).1
    · obtain ⟨e₁,e₂⟩ := Cut.mk.inj k
      cases congrArg Sigma.fst e₁
      have ex : (Expansion.one x : Expansion ℕ) = Expansion.one y := eq_of_heq (Sigma.mk.inj e₁).2
      obtain rfl : x = y := Multiset.singleton_inj.mp (congrArg Expansion.terms ex)
      refine ⟨_,[],.refl _,?_,.inl rfl,outside_sub hr⟩
      obtain ⟨A,B,C,D,s,t,e,two,hs,ht,h₁,h₀,h₂⟩ := hc
      refine ⟨A,B,C,D,sub (put x true T) _ s,sub (put x true T) _ t,?_,?_,?_,
        slim_sub put_one ht,?_,?_,?_⟩
      · rcases e with rfl|rfl
        · exact .inl rfl
        · exact .inr rfl
      · exact (Multiset.card_map _ _).trans two
      · intro w k
        obtain ⟨v,k₁,rfl⟩ := Multiset.mem_map.mp k
        exact ⟨slim_sub put_one (hs v k₁).1,slim_sub put_one (hs v k₁).2⟩
      · rw [supp_sub]
        exact mem_put.mpr (.inl ⟨h₁,fun e => oy (congrArg Prod.fst e)⟩)
      · rw [supp_sub]
        exact mem_put.mpr (.inl ⟨h₀,fun e => ny (congrArg Prod.fst e)⟩)
      · rw [supp_sub]
        exact mem_put.mpr (.inl ⟨h₂,fun e => my (congrArg Prod.fst e)⟩)
    · cases congrArg Sigma.fst (Cut.mk.inj k).1
  | @contraction C pos ct s₁ s₂ t S cs' r w away V =>
    right
    rcases heads p hs with ⟨rfl,rfl⟩|⟨k|k,rfl⟩
    · obtain ⟨A,B,C',D,s,t',e|e,two,hw,ht,h₁,h₀,h₂⟩ := hc
      swap
      · cases congrArg Sigma.fst (Cut.mk.inj e).1
        cases pos
      obtain ⟨e₁,rfl⟩ := Cut.mk.inj e
      cases congrArg Sigma.fst e₁
      cases ct
      obtain rfl := eq_of_heq (Sigma.mk.inj e₁).2
      have o₁ : o ∈ S := w _ h₁
      have o₀ : n ∈ S := w _ h₀
      have o₂ : m ∈ S := w _ h₂
      have o₃ : z ∈ S := forced V (List.mem_cons_of_mem _ (List.mem_append_right _ hr.1)) o₁ o₂
      have two : (Expansion.terms (s₁ : Expansion (Tree ℕ A × Tree ℕ B)) +
        Expansion.terms (s₂ : Expansion (Tree ℕ A × Tree ℕ B))).card = 2 := two
      rw [Multiset.card_add] at two
      have a₁ := Multiset.card_pos.mpr (Expansion.nonempty (s₁ : Expansion (Tree ℕ A × Tree ℕ B)))
      have a₂ := Multiset.card_pos.mpr (Expansion.nonempty (s₂ : Expansion (Tree ℕ A × Tree ℕ B)))
      have p₁ : SlimV True (⟨conj A B,s₁⟩ : Val ℕ) :=
        ⟨fun x k => hw x (Multiset.mem_add.mpr (.inl k)),fun _ => (by omega :
          (Expansion.terms (s₁ : Expansion (Tree ℕ A × Tree ℕ B))).card = 1)⟩
      have p₂ : SlimV True (⟨conj A B,s₂⟩ : Val ℕ) :=
        ⟨fun x k => hw x (Multiset.mem_add.mpr (.inr k)),fun _ => (by omega :
          (Expansion.terms (s₂ : Expansion (Tree ℕ A × Tree ℕ B))).card = 1)⟩
      refine settled_sub number_one ⟨?_,?_⟩
      · refine List.forall_mem_cons.mpr ⟨⟨slim_sub (copy_one _) p₁,slim_sub (copy_one _) ht⟩,
          List.forall_mem_cons.mpr ⟨⟨slim_sub (copy_one _) p₂,slim_sub (copy_one _) ht⟩,?_⟩⟩
        intro e k
        obtain ⟨d,hd,k₁⟩ := List.mem_flatMap.mp k
        rcases hs with rfl|⟨d',rfl,sp⟩
        · cases hd
        obtain rfl := List.mem_singleton.mp hd
        exact spare_dup o₃ sp k₁
      · intro v k
        have k : v ∈ live (r.map (cell (some ∘ dupV S))) := k
        rw [live_cell,List.filterMap_eq_map] at k
        obtain ⟨x,k₁,rfl⟩ := List.mem_map.mp k
        rcases hr.2 x k₁ with low|rfl
        · exact slim_low low _
        · refine slim_dup (slim_dee o n m z) ?_
          change Within S (Perm.Val.toks (dee o n m z))
          rw [toks_dee]
          intro u hu
          simp only [Multiset.mem_add,Multiset.mem_singleton] at hu
          rcases hu with (rfl|rfl)|rfl|rfl <;> assumption
    · obtain ⟨e₁,-⟩ := Cut.mk.inj k
      cases congrArg Sigma.fst e₁
      have e := eq_of_heq (Sigma.mk.inj e₁).2
      exact (not_contracted pos (by rw [e]; exact fun _ => rfl)).elim
    · cases congrArg Sigma.fst (Cut.mk.inj k).1
      cases pos
  | weak₁ | weak₂ =>
    exfalso
    rcases heads p hs with ⟨rfl,rfl⟩|⟨k|k,rfl⟩
    · obtain ⟨A,B,C,D,s,t,e|e,two,-⟩ := hc <;> obtain ⟨e₁,e₂⟩ := Cut.mk.inj e
      · cases e₁; cases two
      · cases congrArg Sigma.fst e₁
    · cases congrArg Sigma.fst (Cut.mk.inj k).1
    · cases congrArg Sigma.fst (Cut.mk.inj k).1

/-! ## The start -/

/-- The cut of Example 15, in one of its two orders. -/
def Initial (o n m y z : ℕ) (N : State ℕ) : Prop := ∃ v t : Val ℕ, Main o n m ⟨v,t⟩ ∧
  (N.cuts = [⟨andVal v (atom 0 true y),both t (atom 0 false z)⟩] ∨
    N.cuts = [⟨both t (atom 0 false z),andVal v (atom 0 true y)⟩]) ∧
  Outside (dee o n m z) N.roots

lemma initial_step {o n m y z : ℕ} {N M : State ℕ} (h : Initial o n m y z N) (s : Step N M) :
    Initial o n m y z M ∨ Early o n m y z M := by
  obtain ⟨v,t,hm,c,r⟩ := h
  cases s with
  | order p =>
    refine .inl ⟨v,t,hm,?_,r⟩
    exact c.imp (fun c => List.perm_singleton.mp (p.symm.trans (.of_eq c)))
      (fun c => List.perm_singleton.mp (p.symm.trans (.of_eq c)))
  | turn =>
    refine .inl ⟨v,t,hm,?_,r⟩
    rcases c with c|c <;> obtain ⟨c₀,rfl⟩ := List.cons.inj c <;> obtain ⟨rfl,rfl⟩ := Cut.mk.inj c₀
    · exact .inr rfl
    · exact .inl rfl
  | logical =>
    right
    rcases c with c|c <;> obtain ⟨c₀,rfl⟩ := List.cons.inj c <;> obtain ⟨c₁,c₂⟩ := Cut.mk.inj c₀
    · obtain ⟨rfl,rfl⟩ := andVal_inj c₁
      obtain ⟨rfl,rfl⟩ := both_inj c₂
      exact ⟨_,_,.refl _,hm,.inr ⟨_,rfl,.inl rfl⟩,r⟩
    · cases congrArg Sigma.fst c₁
  | yank =>
    rcases c with c|c <;> obtain ⟨c₀,rfl⟩ := List.cons.inj c <;>
      cases congrArg Sigma.fst (Cut.mk.inj c₀).1
  | contraction p ct s₁ s₂ =>
    rcases c with c|c <;> obtain ⟨c₀,rfl⟩ := List.cons.inj c <;>
      have c := (Cut.mk.inj c₀).1
    · cases congrArg Sigma.fst c
      cases ct
      have e := congrArg (fun s => (Expansion.terms s).card) (eq_of_heq (Sigma.mk.inj c).2)
      have a := Multiset.card_pos.mpr (Expansion.nonempty
        (s₁ : Expansion (Tree ℕ v.1 × Tree ℕ (lit 0 true))))
      have b := Multiset.card_pos.mpr (Expansion.nonempty
        (s₂ : Expansion (Tree ℕ v.1 × Tree ℕ (lit 0 true))))
      have e : (Expansion.terms (s₁ : Expansion (Tree ℕ v.1 × Tree ℕ (lit 0 true))) +
        Expansion.terms (s₂ : Expansion (Tree ℕ v.1 × Tree ℕ (lit 0 true)))).card = 1 := e
      rw [Multiset.card_add] at e
      omega
    · cases congrArg Sigma.fst c
      cases p
  | weak₁ | weak₂ =>
    rcases c with c|c <;> obtain ⟨c₀,rfl⟩ := List.cons.inj c <;> obtain ⟨c₁,c₂⟩ := Cut.mk.inj c₀
    · first | exact (left_both c₂).elim | exact (right_both c₂).elim
    · cases congrArg Sigma.fst c₁

/-- In a cut-free net that some run reaches, all positive leaves of the roots have one wire. -/
theorem all_runs {o n m y z : ℕ} {N : State ℕ} {r : Row ℕ} (oy : o ≠ y) (ny : n ≠ y) (my : m ≠ y)
    (h : Initial o n m y z N) (s : Steps N ⟨[],r⟩) : ∀ v ∈ live r, SlimV False v := by
  have key : Initial o n m y z ⟨[],r⟩ ∨ Early o n m y z ⟨[],r⟩ ∨ Settled (⟨[],r⟩ : State ℕ) := by
    refine Relation.ReflTransGen.head_induction_on
      (motive:=fun N _ => (Initial o n m y z N ∨ Early o n m y z N ∨ Settled N) →
        Initial o n m y z ⟨[],r⟩ ∨ Early o n m y z ⟨[],r⟩ ∨ Settled (⟨[],r⟩ : State ℕ))
      s id (fun a _ ih h => ih ?_) (.inl h)
    rcases h with h|h|h
    · exact (initial_step h a).imp id .inl
    · exact .inr (early_step oy ny my h a)
    · exact .inr (.inr (settled_step h a))
  rcases key with ⟨_,_,_,c|c,_⟩|⟨_,_,p,_⟩|h
  · cases c
  · cases c
  · cases List.nil_perm.mp p
  · exact h.2

end PWS.LKStar.McKinley
