import ProofsWithoutSyntax.LKStarMcKinleyShape
import Mathlib.Data.Set.Finite.List

/-!
# The nodes of a typed forest

The forest of McKinley's Definition 26 for a typed forest of `LKStar.lean`. Its nodes
are the expansions, the disjunction nodes and the witnesses. A node is named
by the path of its formula, by whether it is a witness, and by the signed wires
below it. With distinct wires these data tell all nodes apart.
-/

namespace PWS.LKStar.McKinley

open PWS.LKStar.Formula PWS.LKStar.Image
open Perm (Val)
open Relation

variable {ι : Type}

/-- The name of a node. -/
@[ext] structure Node (ι : Type) where
  site : Path
  wit : Bool
  toks : Multiset (Token ι)

/-- A subtree and the path of its formula. -/
structure Place (ι : Type) where
  A : Formula
  site : Path
  t : Tree ι A

namespace Place

def toks (x : Place ι) : Multiset (Token ι) := (extract x.A x.t).support

/-- The expansion or disjunction node of the subtree. -/
def node (x : Place ι) : Node ι := ⟨x.site,false,x.toks⟩

/-- The places directly below x, each with the node above it. A conjunction reaches them
through a witness. -/
inductive Under : Place ι → Node ι → Place ι → Prop
  | first {A B p t w} (h : w ∈ Expansion.terms t) :
      Under ⟨conj A B,p,t⟩ ⟨p,true,(witnessGraph A B w).support⟩ ⟨A,p ++ [false],w.1⟩
  | second {A B p t w} (h : w ∈ Expansion.terms t) :
      Under ⟨conj A B,p,t⟩ ⟨p,true,(witnessGraph A B w).support⟩ ⟨B,p ++ [true],w.2⟩
  | left {A B p s} : Under ⟨disj A B,p,OrTree.left s⟩
      (node ⟨disj A B,p,OrTree.left s⟩) ⟨A,p ++ [false],s⟩
  | right {A B p s} : Under ⟨disj A B,p,OrTree.right s⟩
      (node ⟨disj A B,p,OrTree.right s⟩) ⟨B,p ++ [true],s⟩
  | both₀ {A B p s s'} : Under ⟨disj A B,p,OrTree.both s s'⟩
      (node ⟨disj A B,p,OrTree.both s s'⟩) ⟨A,p ++ [false],s⟩
  | both₁ {A B p s s'} : Under ⟨disj A B,p,OrTree.both s s'⟩
      (node ⟨disj A B,p,OrTree.both s s'⟩) ⟨B,p ++ [true],s'⟩

/-- The witnesses of an expansion, as nodes. -/
inductive Expands : Place ι → Node ι → Prop
  | wire {a s p t x} (h : x ∈ Expansion.terms t) : Expands ⟨lit a s,p,t⟩ ⟨p,true,{(x,s)}⟩
  | tensor {A B p t w} (h : w ∈ Expansion.terms t) :
      Expands ⟨conj A B,p,t⟩ ⟨p,true,(witnessGraph A B w).support⟩

variable {x y z : Place ι} {m n : Node ι} {u v : Token ι}

lemma Under.step (h : Under x m y) : (m = x.node ∨ Expands x m) ∧
    y.site.length = x.site.length + 1 ∧ m.site = x.site ∧ y.toks ≤ m.toks ∧ m.toks ≤ x.toks ∧
      (∀ a s, x.A ≠ lit a s) := by
  cases h with
  | first h | second h =>
    refine ⟨.inr (.tensor h),by simp,rfl,?_,?_,by simp⟩
    · change _ ≤ Graph.support (Graph.fork ..)
      rw [Graph.support_fork]
      first | exact Multiset.le_add_right _ _ | exact Multiset.le_add_left _ _
    · obtain ⟨r,e⟩ := Multiset.exists_cons_of_mem h
      change _ ≤ (Graph.collect _ (witnessGraph _ _)).support
      rw [e,Graph.collect_cons,Graph.support_merge]
      exact Multiset.le_add_right _ _
  | left | right | both₀ | both₁ =>
    refine ⟨.inl rfl,by simp,rfl,?_,le_rfl,by simp⟩
    change _ ≤ Graph.support (Graph.fork ..)
    rw [Graph.support_fork]
    first | exact Multiset.le_add_right _ _ | exact Multiset.le_add_left _ _

lemma Expands.step (h : Expands x m) : m.site = x.site ∧ m.wit = true ∧ m.toks ≤ x.toks ∧
    ∃ u, u ∈ m.toks := by
  cases h with
  | wire h =>
    refine ⟨rfl,rfl,?_,_,Multiset.mem_singleton_self _⟩
    exact Multiset.singleton_le.mpr (Graph.mem_support_collect.mpr
      ⟨_,h,by simp [Graph.support,Graph.point]⟩)
  | tensor h => exact ⟨rfl,rfl,(Under.first (p:=[]) h).step.2.2.2.2.1,witness_nonempty _⟩

lemma nonempty (x : Place ι) : ∃ u, u ∈ x.toks := extract_nonempty _ _

/-- With distinct wires, a wire fixes the place below x and the node above that place. -/
lemma Under.unique (d : x.toks.Nodup) (h : Under x m y) (h' : Under x n z) (a : u ∈ y.toks)
    (b : u ∈ z.toks) : m = n ∧ y = z := by
  have key {A B : Formula} {t : Expansion (Tree ι A × Tree ι B)} {w w'}
      (d : (Graph.collect t.terms (witnessGraph A B)).support.Nodup) (h : w ∈ t.terms)
      (h' : w' ∈ t.terms) (a : u ∈ (witnessGraph A B w).support)
      (b : u ∈ (witnessGraph A B w').support) : w = w' ∧ (witnessGraph A B w).support.Nodup := by
    obtain ⟨r,e⟩ := Multiset.exists_cons_of_mem h
    rw [e,Graph.collect_cons,Graph.support_merge] at d
    refine ⟨?_,(Multiset.nodup_add.mp d).1⟩
    rw [e,Multiset.mem_cons] at h'
    refine (h'.resolve_right fun q => ?_).symm
    exact Multiset.disjoint_left.mp (Multiset.nodup_add.mp d).2.2 a
      (Graph.mem_support_collect.mpr ⟨w',q,b⟩)
  have split {b : Bool} {g k : Graph ι} (d : (Graph.fork b g k).support.Nodup) (a : u ∈ g.support)
      (b : u ∈ k.support) : False := by
    rw [Graph.support_fork] at d
    exact Multiset.disjoint_left.mp (Multiset.nodup_add.mp d).2.2 a b
  have a' := Multiset.mem_of_le h.step.2.2.2.1 a
  have b' := Multiset.mem_of_le h'.step.2.2.2.1 b
  cases h with
  | first h =>
    cases h' with
    | first h' => obtain ⟨rfl,_⟩ := key d h h' a' b'; exact ⟨rfl,rfl⟩
    | second h' => obtain ⟨rfl,e⟩ := key d h h' a' b'; exact (split e a b).elim
  | second h =>
    cases h' with
    | first h' => obtain ⟨rfl,e⟩ := key d h h' a' b'; exact (split e b a).elim
    | second h' => obtain ⟨rfl,_⟩ := key d h h' a' b'; exact ⟨rfl,rfl⟩
  | left => cases h'; exact ⟨rfl,rfl⟩
  | right => cases h'; exact ⟨rfl,rfl⟩
  | both₀ =>
    cases h' with
    | both₀ => exact ⟨rfl,rfl⟩
    | both₁ => exact (split d a b).elim
  | both₁ =>
    cases h' with
    | both₁ => exact ⟨rfl,rfl⟩
    | both₀ => exact (split d b a).elim

lemma Expands.unique (d : x.toks.Nodup) (h : Expands x m) (h' : Expands x n) (a : u ∈ m.toks)
    (b : u ∈ n.toks) : m = n := by
  cases h with
  | wire h =>
    cases h' with
    | wire h' => rw [← Multiset.mem_singleton.mp a,← Multiset.mem_singleton.mp b]
  | tensor h =>
    cases h' with
    | tensor h' =>
      rcases Multiset.mem_add.mp (Graph.support_fork _ _ _ ▸ a) with c|c
      · rcases Multiset.mem_add.mp (Graph.support_fork _ _ _ ▸ b) with e|e
        · exact (Under.unique (z:=⟨_,_,_⟩) d (.first h) (.first h') c e).1
        · exact (Under.unique (z:=⟨_,_,_⟩) d (.first h) (.second h') c e).1
      · rcases Multiset.mem_add.mp (Graph.support_fork _ _ _ ▸ b) with e|e
        · exact (Under.unique (z:=⟨_,_,_⟩) d (.second h) (.first h') c e).1
        · exact (Under.unique (z:=⟨_,_,_⟩) d (.second h) (.second h') c e).1

end Place

open Place

/-- The places of a forest. -/
inductive Occurs (l : List (Val ι)) : Place ι → Prop
  | root {v} (h : v ∈ l) : Occurs l ⟨v.1,[],v.2⟩
  | under {x m y} (h : Occurs l x) (u : Under x m y) : Occurs l y

/-- The successor relation of Definition 26. Expansions lead to their witnesses,
tensor witnesses to their two parts, and disjunction nodes to the parts present. -/
inductive Arc (l : List (Val ι)) : Node ι → Node ι → Prop
  | witness {x n} (h : Occurs l x) (w : Expands x n) : Arc l x.node n
  | under {x m y} (h : Occurs l x) (u : Under x m y) : Arc l m y.node

variable {l : List (Val ι)} {x y : Place ι} {m n k : Node ι} {u v : Token ι}

lemma Occurs.le (h : Occurs l x) : ∃ v ∈ l, x.toks ≤ v.toks := by
  induction h with
  | root h => exact ⟨_,h,le_rfl⟩
  | under _ u ih =>
    obtain ⟨v,m,h⟩ := ih
    exact ⟨v,m,(u.step.2.2.2.1.trans u.step.2.2.2.2.1).trans h⟩

lemma toks_le {v : Val ι} (h : v ∈ l) : v.toks ≤ bag l := by
  obtain ⟨a,b,rfl⟩ := List.append_of_mem h
  simp only [bag_append,bag_cons]
  exact (Multiset.le_add_right _ _).trans (Multiset.le_add_left _ _)

lemma Occurs.bag (h : Occurs l x) : x.toks ≤ bag l := by
  obtain ⟨v,m,h⟩ := h.le
  exact h.trans (toks_le m)

lemma root_unique (d : (bag l).Nodup) {v w : Val ι} (h : v ∈ l) (h' : w ∈ l)
    (a : u ∈ v.toks) (b : u ∈ w.toks) : v = w := by
  obtain ⟨p,q,rfl⟩ := List.append_of_mem h
  simp only [bag_append,bag_cons] at d
  have d₁ := (Multiset.nodup_add.mp d).2.2
  have d₂ := (Multiset.nodup_add.mp (Multiset.nodup_add.mp d).2.1).2.2
  rcases List.mem_append.mp h' with m|m
  · exact (Multiset.disjoint_left.mp d₁ (bag_mem.mpr ⟨w,m,b⟩)
      (Multiset.mem_add.mpr (.inl a))).elim
  · rcases List.mem_cons.mp m with e|m
    · exact e.symm
    · exact (Multiset.disjoint_left.mp d₂ a (bag_mem.mpr ⟨w,m,b⟩)).elim

/-- A wire and a depth fix a place. -/
lemma Occurs.unique (d : (Image.bag l).Nodup) (h : Occurs l x) (h' : Occurs l y)
    (a : u ∈ x.toks) (b : u ∈ y.toks) (e : x.site.length = y.site.length) : x = y := by
  induction h generalizing y with
  | root h =>
    cases h' with
    | root h' => obtain rfl := root_unique d h h' a b; rfl
    | under _ q => rw [q.step.2.1] at e; cases e
  | @under x m z h p ih =>
    cases h' with
    | root h' => rw [p.step.2.1] at e; cases e
    | @under x' m' _ h' q =>
      have := ih h' (Multiset.mem_of_le (p.step.2.2.2.1.trans p.step.2.2.2.2.1) a)
        (Multiset.mem_of_le (q.step.2.2.2.1.trans q.step.2.2.2.2.1) b)
        (by have := p.step.2.1; have := q.step.2.1; omega)
      subst this
      exact (p.unique (Multiset.nodup_of_le h.bag d) q a b).2

/-- Above every place on a wire there is one of every smaller depth, and it branches. -/
lemma Occurs.above (h : Occurs l x) (a : u ∈ x.toks) {k : ℕ} (le : k < x.site.length) :
    ∃ y, Occurs l y ∧ u ∈ y.toks ∧ y.site.length = k ∧ ∀ b s, y.A ≠ lit b s := by
  induction h with
  | root => cases le
  | @under x m z h p ih =>
    have a := Multiset.mem_of_le (p.step.2.2.2.1.trans p.step.2.2.2.2.1) a
    by_cases e : k = x.site.length
    · exact ⟨x,h,a,e.symm,p.step.2.2.2.2.2⟩
    · exact ih a (by have := p.step.2.1; omega)

/-! ## The shape of a forest -/

def Node.depth (n : Node ι) : ℕ := 2 * n.site.length + n.wit.toNat

lemma Arc.deep (h : Arc l m n) : m.depth < n.depth := by
  cases h with
  | witness _ w => simp [Node.depth,w.step.1,w.step.2.1,Place.node]
  | under _ u =>
    have := u.step
    simp only [Node.depth,Place.node,this.2.1,this.2.2.1]
    have : m.wit.toNat ≤ 1 := Bool.toNat_le _
    simp; omega

lemma Arc.le (h : Arc l m n) : n.toks ≤ m.toks ∧ m.toks ≤ bag l ∧ ∃ u, u ∈ n.toks := by
  cases h with
  | witness h w => exact ⟨w.step.2.2.1,h.bag,w.step.2.2.2⟩
  | under h u => exact ⟨u.step.2.2.2.1,u.step.2.2.2.2.1.trans h.bag,Place.nonempty _⟩

lemma Arc.one (d : (bag l).Nodup) (h : Arc l m k) (h' : Arc l n k) : m = n := by
  obtain ⟨u,a⟩ := h.le.2.2
  cases h with
  | @witness x _ h w =>
    generalize e : k = k' at h'
    cases h' with
    | @witness y _ h' w' =>
      subst e
      exact congrArg Place.node (h.unique d h' (Multiset.mem_of_le w.step.2.2.1 a)
        (Multiset.mem_of_le w'.step.2.2.1 a) (by rw [← w.step.1,← w'.step.1]))
    | under h' p => rw [e] at w; cases w.step.2.1
  | @under x _ y h p =>
    generalize e : y.node = k' at h'
    cases h' with
    | witness h' w' => rw [← e] at w'; cases w'.step.2.1
    | @under x' _ y' h' q =>
      have a' : u ∈ y'.toks := by
        have g : y.toks = y'.toks := congrArg Node.toks e
        exact g ▸ a
      have s : y.site = y'.site := congrArg Node.site e
      have := h.unique d h' (Multiset.mem_of_le (p.step.2.2.2.1.trans p.step.2.2.2.2.1) a)
        (Multiset.mem_of_le (q.step.2.2.2.1.trans q.step.2.2.2.2.1) a')
        (by have := p.step.2.1; have := q.step.2.1; rw [s] at *; omega)
      subst this
      exact (p.unique (Multiset.nodup_of_le h.bag d) q a a').1

/-- The node of a wire end: the atomic witness (x). -/
def IsLeaf (l : List (Val ι)) (u : Token ι) (n : Node ι) : Prop :=
  ∃ a s p t, Occurs l ⟨lit a s,p,t⟩ ∧ u.1 ∈ Expansion.terms t ∧ u.2 = s ∧ n = ⟨p,true,{u}⟩

lemma IsLeaf.unique (d : (bag l).Nodup) (h : IsLeaf l u m) (h' : IsLeaf l u n) : m = n := by
  obtain ⟨a,s,p,t,h,hu,rfl,rfl⟩ := h
  obtain ⟨a',s',p',t',h',hu',e,rfl⟩ := h'
  have mem {a p} {t : Tree ι (lit a u.2)} (hu : u.1 ∈ Expansion.terms t) :
      u ∈ Place.toks ⟨lit a u.2,p,t⟩ :=
    Graph.mem_support_collect.mpr ⟨_,hu,by simp [Graph.support,Graph.point]⟩
  subst e
  have m := mem (p:=p) hu
  have m' := mem (p:=p') hu'
  have : p.length = p'.length := by
    by_contra ne
    rcases Nat.lt_or_gt_of_ne ne with c|c
    · obtain ⟨y,hy,b,e,f⟩ := h'.above m' c
      have := h.unique d hy m b e.symm
      exact f _ _ (by rw [← this])
    · obtain ⟨y,hy,b,e,f⟩ := h.above m c
      have := h'.unique d hy m' b e.symm
      exact f _ _ (by rw [← this])
  have := h.unique d h' m m' this
  cases this
  rfl

lemma IsLeaf.stop (d : (bag l).Nodup) (h : IsLeaf l u m) : ¬ Arc l m n := by
  obtain ⟨a,s,p,t,h,hu,rfl,rfl⟩ := h
  intro r
  generalize e : (⟨p,true,{u}⟩ : Node ι) = k at r
  have mem : u ∈ Place.toks ⟨lit a u.2,p,t⟩ :=
    Graph.mem_support_collect.mpr ⟨_,hu,by simp [Graph.support,Graph.point]⟩
  cases r with
  | witness => cases congrArg Node.wit e
  | @under x _ y h' q =>
    have := h.unique d h' mem (Multiset.mem_of_le q.step.2.2.2.2.1 (by rw [← e]; simp))
      (by rw [← q.step.2.2.1,← e])
    exact q.step.2.2.2.2.2 _ _ (by rw [← this])

lemma IsLeaf.hung (h : IsLeaf l u n) : ∃ m, Arc l m n := by
  obtain ⟨a,s,p,t,h,hu,rfl,rfl⟩ := h
  exact ⟨_,.witness h (.wire hu)⟩

/-- Every place reaches the ends of its wires. -/
lemma Occurs.reach (h : Occurs l x) (a : u ∈ x.toks) :
    ∃ n, IsLeaf l u n ∧ ReflTransGen (Arc l) x.node n := by
  obtain ⟨A,p,t⟩ := x
  induction A generalizing p with
  | lit b s =>
    obtain ⟨c,hc,q⟩ := Graph.mem_support_collect.mp a
    have e : u = (c,s) := by simpa [Graph.support,Graph.point] using q
    subst e
    exact ⟨_,⟨b,s,p,t,h,hc,rfl,rfl⟩,.single (.witness h (.wire hc))⟩
  | conj A B ih ik =>
    obtain ⟨w,hw,q⟩ := Graph.mem_support_collect.mp a
    rw [Graph.support_fork,Multiset.mem_add] at q
    rcases q with q|q
    · obtain ⟨n,i,r⟩ := ih _ _ (h.under (.first hw)) q
      exact ⟨n,i,.head (.witness h (.tensor hw)) (.head (.under h (.first hw)) r)⟩
    · obtain ⟨n,i,r⟩ := ik _ _ (h.under (.second hw)) q
      exact ⟨n,i,.head (.witness h (.tensor hw)) (.head (.under h (.second hw)) r)⟩
  | disj A B ih ik =>
    rcases t with s|s|⟨s,s'⟩
    · obtain ⟨n,i,r⟩ := ih _ _ (h.under .left) (by simpa [Place.toks,extract] using a)
      exact ⟨n,i,.head (.under h .left) r⟩
    · obtain ⟨n,i,r⟩ := ik _ _ (h.under .right) (by simpa [Place.toks,extract] using a)
      exact ⟨n,i,.head (.under h .right) r⟩
    · change u ∈ (Graph.fork ..).support at a
      rw [Graph.support_fork,Multiset.mem_add] at a
      rcases a with q|q
      · obtain ⟨n,i,r⟩ := ih _ _ (h.under .both₀) q
        exact ⟨n,i,.head (.under h .both₀) r⟩
      · obtain ⟨n,i,r⟩ := ik _ _ (h.under .both₁) q
        exact ⟨n,i,.head (.under h .both₁) r⟩

lemma below_toks (h : ReflTransGen (Arc l) m n) : n.toks ≤ m.toks := by
  induction h with
  | refl => exact le_rfl
  | tail _ a ih => exact a.le.1.trans ih

lemma exists_leaf (h : u ∈ bag l) : ∃ n, IsLeaf l u n := by
  obtain ⟨v,m,a⟩ := bag_mem.mp h
  obtain ⟨n,i,_⟩ := (Occurs.root m).reach a
  exact ⟨n,i⟩

/-- The nodes have bounded depth and carry wires of the forest. -/
lemma nodes_finite (l : List (Val ι)) : {n | ∃ m, Arc l m n ∨ Arc l n m}.Finite := by
  let ht : Formula → ℕ := fun A => sizeOf A
  have bound : ∃ B, ∀ x, Occurs l x → x.site.length + ht x.A ≤ B := by
    have r : ∃ B, ∀ v ∈ l, ht v.1 ≤ B := by
      refine ⟨(l.map fun v => ht v.1).sum,fun v m => ?_⟩
      exact List.single_le_sum (by simp) _ (List.mem_map.mpr ⟨v,m,rfl⟩)
    obtain ⟨B,b⟩ := r
    refine ⟨B,fun x h => ?_⟩
    induction h with
    | root h => simpa using b _ h
    | under _ q ih => cases q <;> simp [ht] at ih ⊢ <;> omega
  obtain ⟨B,b⟩ := bound
  let S : Set (Path × Bool × Multiset (Token ι)) :=
    {p | p.length ≤ B} ×ˢ (Set.univ ×ˢ {t | t ≤ bag l})
  have f : S.Finite := (List.finite_length_le Bool B).prod (Set.finite_univ.prod
    ((bag l).powerset.finite_toSet.subset fun _ h => Multiset.mem_powerset.mpr h))
  refine (f.image fun p => (⟨p.1,p.2.1,p.2.2⟩ : Node ι)).subset ?_
  have site {m n} (h : Arc l m n) : m.site.length ≤ B ∧ n.site.length ≤ B := by
    cases h with
    | @witness x _ h w =>
      have := b x h
      rw [w.step.1]
      exact ⟨by change x.site.length ≤ B; omega,by omega⟩
    | @under x _ y h q =>
      have := b x h
      have := b y (h.under q)
      rw [q.step.2.2.1]
      exact ⟨by omega,by change y.site.length ≤ B; omega⟩
  rintro n ⟨m,h|h⟩
  · exact ⟨(n.site,n.wit,n.toks),⟨(site h).2,Set.mem_univ _,h.le.1.trans h.le.2.1⟩,rfl⟩
  · exact ⟨(n.site,n.wit,n.toks),⟨(site h).1,Set.mem_univ _,h.le.2.1⟩,rfl⟩

/-! ## Tensors and edges -/

/-- A pair of wire ends on different sides of a tensor witness, left first. -/
def Cross (l : List (Val ι)) (u v : Token ι) : Prop :=
  ∃ (A B : Formula) (p : Path) (t : Tree ι (conj A B)) (w : Tree ι A × Tree ι B),
    Occurs l ⟨conj A B,p,t⟩ ∧ w ∈ Expansion.terms t ∧
      u ∈ (extract A w.1).support ∧ v ∈ (extract B w.2).support

/-- A tensor witness has two successors. -/
lemma Place.Under.kids (d : (bag l).Nodup) (h : Occurs l x) (q : Under x m y) (t : m.wit = true) :
    ∃ (A B : Formula) (p : Path) (s : Tree ι (conj A B)) (w : Tree ι A × Tree ι B),
      Occurs l ⟨conj A B,p,s⟩ ∧ w ∈ Expansion.terms s ∧ m = ⟨p,true,(witnessGraph A B w).support⟩ ∧
      ∀ z, Arc l m z → z = Place.node ⟨A,p ++ [false],w.1⟩ ∨
        z = Place.node ⟨B,p ++ [true],w.2⟩ := by
  have main {A B p} {s : Tree ι (conj A B)} {w} (h : Occurs l ⟨conj A B,p,s⟩)
      (hw : w ∈ Expansion.terms s) {z} (a : Arc l ⟨p,true,(witnessGraph A B w).support⟩ z) :
      z = Place.node ⟨A,p ++ [false],w.1⟩ ∨ z = Place.node ⟨B,p ++ [true],w.2⟩ := by
    generalize e : (⟨p,true,(witnessGraph A B w).support⟩ : Node ι) = k at a
    cases a with
    | witness => cases congrArg Node.wit e
    | @under x' _ y' h' q' =>
      obtain ⟨u,c⟩ := y'.nonempty
      have c' := Multiset.mem_of_le q'.step.2.2.2.1 c
      have inside : u ∈ (witnessGraph A B w).support := by rw [← e] at c'; exact c'
      have c'' := Multiset.mem_of_le q'.step.2.2.2.2.1 c'
      have up := Multiset.mem_of_le (Under.first (p:=p) hw).step.2.2.2.2.1 inside
      have := h.unique d h' up c'' (by rw [← q'.step.2.2.1,← e])
      subst this
      have nd := Multiset.nodup_of_le h.bag d
      rcases Multiset.mem_add.mp (Graph.support_fork _ _ _ ▸ inside) with i|i
      · exact .inl (congrArg Place.node (Under.unique nd (.first hw) q' i c).2).symm
      · exact .inr (congrArg Place.node (Under.unique nd (.second hw) q' i c).2).symm
  cases q with
  | first hw | second hw => exact ⟨_,_,_,_,_,h,hw,rfl,fun z a => main h hw a⟩
  | left | right | both₀ | both₁ => cases t

lemma Arc.kids (d : (bag l).Nodup) (h : Arc l m n) (t : m.wit = true) :
    ∃ (A B : Formula) (p : Path) (s : Tree ι (conj A B)) (w : Tree ι A × Tree ι B),
      Occurs l ⟨conj A B,p,s⟩ ∧ w ∈ Expansion.terms s ∧ m = ⟨p,true,(witnessGraph A B w).support⟩ ∧
      ∀ z, Arc l m z → z = Place.node ⟨A,p ++ [false],w.1⟩ ∨
        z = Place.node ⟨B,p ++ [true],w.2⟩ := by
  cases h with
  | witness => cases t
  | under h q => exact q.kids d h t

lemma cross_iff (d : (bag l).Nodup) : Cross l u v ∨ Cross l v u ↔ ∃ n x y, n.wit = true ∧ x ≠ y ∧
    Arc l n x ∧ Arc l n y ∧ u ∈ x.toks ∧ v ∈ y.toks := by
  constructor
  · have ne {A B : Formula} {p} {s : Tree ι A} {s' : Tree ι B} :
        Place.node ⟨A,p ++ [false],s⟩ ≠ Place.node ⟨B,p ++ [true],s'⟩ := by
      intro e
      simpa [Place.node] using congrArg Node.site e
    rintro (⟨A,B,p,t,w,h,hw,a,b⟩|⟨A,B,p,t,w,h,hw,a,b⟩)
    · exact ⟨_,_,_,rfl,ne,.under h (.first hw),.under h (.second hw),a,b⟩
    · exact ⟨_,_,_,rfl,ne.symm,.under h (.second hw),.under h (.first hw),b,a⟩
  · rintro ⟨n,x,y,t,ne,a,b,hu,hv⟩
    obtain ⟨A,B,p,s,w,h,hw,rfl,all⟩ := a.kids d t
    rcases all x a with rfl|rfl <;> rcases all y b with rfl|rfl
    · exact (ne rfl).elim
    · exact .inl ⟨A,B,p,s,w,h,hw,hu,hv⟩
    · exact .inr ⟨A,B,p,s,w,h,hw,hv,hu⟩
    · exact (ne rfl).elim

/-- The edges of the extraction are the pairs separated by a tensor witness. -/
lemma cross_edge : Cross l u v ↔ ∃ a ∈ l, (u,v) ∈ (graph a).edges := by
  constructor
  · rintro ⟨A,B,p,t,w,h,hw,a,b⟩
    have top : (u,v) ∈ (extract (conj A B) t).edges := by
      refine Multiset.mem_bind.mpr ⟨w,hw,Multiset.mem_add.mpr (.inr ?_)⟩
      exact Multiset.mem_product.mpr ⟨a,b⟩
    have up : ∀ x : Place ι, Occurs l x → (u,v) ∈ (extract x.A x.t).edges →
        ∃ a ∈ l, (u,v) ∈ (graph a).edges := by
      intro x h
      induction h with
      | root h => exact fun e => ⟨_,h,e⟩
      | under _ q ih =>
        intro e
        apply ih
        cases q with
        | first hw =>
          refine Multiset.mem_bind.mpr ⟨_,hw,?_⟩
          exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl e)))
        | second hw =>
          refine Multiset.mem_bind.mpr ⟨_,hw,?_⟩
          exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr e)))
        | left | both₀ => exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl e)))
        | right | both₁ => exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr e)))
    exact up _ h top
  · rintro ⟨a,m,e⟩
    have down : ∀ (A : Formula) (p : Path) (t : Tree ι A), Occurs l ⟨A,p,t⟩ →
        (u,v) ∈ (extract A t).edges → Cross l u v := by
      intro A
      induction A with
      | lit b s =>
        intro p t _ e
        obtain ⟨c,_,q⟩ := Multiset.mem_bind.mp e
        exact (Multiset.notMem_zero _ q).elim
      | conj A B ih ik =>
        intro p t h e
        obtain ⟨w,hw,q⟩ := Multiset.mem_bind.mp e
        rcases Multiset.mem_add.mp q with q|q
        · rcases Multiset.mem_add.mp q with q|q
          · exact ih _ _ (h.under (.first hw)) q
          · exact ik _ _ (h.under (.second hw)) q
        · have := Multiset.mem_product.mp q
          exact ⟨A,B,p,t,w,h,hw,this.1,this.2⟩
      | disj A B ih ik =>
        intro p t h e
        have part {g k : Graph ι} (e : (u,v) ∈ (Graph.fork false g k).edges) :
            (u,v) ∈ g.edges ∨ (u,v) ∈ k.edges := by
          rcases Multiset.mem_add.mp e with q|q
          · exact Multiset.mem_add.mp q
          · exact (Multiset.notMem_zero _ q).elim
        rcases t with s|s|⟨s,s'⟩ <;> rcases part e with q|q
        · exact ih _ _ (h.under .left) q
        · exact (Multiset.notMem_zero _ q).elim
        · exact (Multiset.notMem_zero _ q).elim
        · exact ik _ _ (h.under .right) q
        · exact ih _ _ (h.under .both₀) q
        · exact ik _ _ (h.under .both₁) q
    exact down _ _ _ (.root m) e

theorem link_iff (d : (bag l).Nodup) : Link l u v ↔ ∃ n x y, n.wit = true ∧ x ≠ y ∧
    Arc l n x ∧ Arc l n y ∧ u ∈ x.toks ∧ v ∈ y.toks := by
  rw [← cross_iff d,cross_edge,cross_edge]
  constructor
  · rintro ⟨a,m,e|e⟩
    · exact .inl ⟨a,m,e⟩
    · exact .inr ⟨a,m,e⟩
  · rintro (⟨a,m,e⟩|⟨a,m,e⟩)
    · exact ⟨a,m,.inl e⟩
    · exact ⟨a,m,.inr e⟩

lemma Arc.live (h : Arc l m n) : (∃ u, IsLeaf l u n) ∨ ∃ k, Arc l n k := by
  cases h with
  | witness h w =>
    cases w with
    | wire hx => exact .inl ⟨_,_,_,_,_,h,hx,rfl,rfl⟩
    | tensor hw => exact .inr ⟨_,.under h (.first hw)⟩
  | @under x _ y h q =>
    right
    have h := h.under q
    obtain ⟨A,p,t⟩ := y
    cases A with
    | lit a s =>
      obtain ⟨c,hc⟩ := Multiset.exists_mem_of_ne_zero t.nonempty
      exact ⟨_,.witness h (.wire hc)⟩
    | conj A B =>
      obtain ⟨w,hw⟩ := Multiset.exists_mem_of_ne_zero t.nonempty
      exact ⟨_,.witness h (.tensor hw)⟩
    | disj A B =>
      rcases t with s|s|⟨s,s'⟩
      · exact ⟨_,.under h .left⟩
      · exact ⟨_,.under h .right⟩
      · exact ⟨_,.under h .both₀⟩

lemma IsLeaf.mem (h : IsLeaf l u n) : u ∈ bag l := by
  obtain ⟨m,a⟩ := h.hung
  obtain ⟨_,_,_,_,_,_,_,rfl⟩ := h
  exact Multiset.mem_of_le (a.le.1.trans a.le.2.1) (Multiset.mem_singleton_self u)

lemma IsLeaf.toks (h : IsLeaf l u n) : n.toks = {u} := by
  obtain ⟨_,_,_,_,_,_,_,rfl⟩ := h
  rfl

/-- The wires recorded at a node are those of the leaves below it. -/
lemma Arc.below (d : (bag l).Nodup) (h : Arc l m n) (i : IsLeaf l u k) :
    ReflTransGen (Arc l) n k ↔ u ∈ n.toks := by
  constructor
  · exact fun r => Multiset.mem_of_le (below_toks r) (by rw [i.toks]; simp)
  · intro a
    have go {y} (h : Occurs l y) (a : u ∈ y.toks) : ReflTransGen (Arc l) y.node k := by
      obtain ⟨k',i',r⟩ := h.reach a
      exact i.unique d i' ▸ r
    cases h with
    | under h q => exact go (h.under q) a
    | witness h w =>
      cases w with
      | wire hx =>
        obtain rfl := Multiset.mem_singleton.mp a
        exact (i.unique d ⟨_,_,_,_,h,hx,rfl,rfl⟩) ▸ .refl
      | tensor hw =>
        rcases Multiset.mem_add.mp (Graph.support_fork _ _ _ ▸ a) with q|q
        · exact .head (.under h (.first hw)) (go (h.under (.first hw)) q)
        · exact .head (.under h (.second hw)) (go (h.under (.second hw)) q)

end PWS.LKStar.McKinley
