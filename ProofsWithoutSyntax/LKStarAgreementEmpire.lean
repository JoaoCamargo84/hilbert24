import ProofsWithoutSyntax.LKStarMcKinleyDef32
import ProofsWithoutSyntax.LKStarMcKinleyEmpire
import ProofsWithoutSyntax.LKStarMcKinleySteps

/-!
# McKinley's contiguous empire

`Contiguous l x` is ce(x) of Definition 43, as a set of nodes. Its wires satisfy the
conditions of the two weakening steps, so these steps contain the ones of Proposition 59.
The proof uses that ce(x) is the smallest set with its closure rules. Another set with these
rules is given by the wires that `exists_delete` finds.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.McKinley

open PWS.LKStar.Formula PWS.LKStar.Image PWS.LKStar.Graph
open Perm (Val andVal)
open Relation

variable {ι : Type} {l : List (Val ι)} {S : Set ι} {x y n m : Node ι} {u : Token ι} {P Q : Arm ι}
  {name : ι → ℕ}

/-- Definition 43. The smallest substructure with x that is closed under the following rules. A
tensor belongs to it if one successor does, and any other node if all successors do. The
last rule adds a node with one successor inside if a switching path from x enters it
from below. No rule is used at the node above x. -/
inductive Contiguous (l : List (Val ι)) (x : Node ι) : Node ι → Prop
  | self : Contiguous l x x
  | down {m n : Node ι} (a : Arc l m n) (h : Contiguous l x m) : Contiguous l x n
  | wire {u : Token ι} {m n : Node ι} (a : IsLeaf l u m) (b : IsLeaf l (Ports.flip u) n) (h : Contiguous l x m) :
      Contiguous l x n
  | tensor {n y : Node ι} (t : n.wit = true) (a : Arc l n y) (h : Contiguous l x y)
      (o : ∀ z, Arc l n z → z ≠ x) : Contiguous l x n
  | all {n y : Node ι} (t : n.wit = false) (a : Arc l n y) (h : ∀ z, Arc l n z → Contiguous l x z)
      (o : ∀ z, Arc l n z → z ≠ x) : Contiguous l x n
  | enter {n y : Node ι} (t : n.wit = false) (a : Arc l n y) (h : Contiguous l x y)
      (o : ∀ z, Arc l n z → z ≠ x) (σ : Node ι → Node ι) (c : Switching l σ)
      (p : (switchGraph l σ).Walk x n) (hp : p.IsPath) (q : ∀ z, Arc l n z → z ∉ p.support) :
      Contiguous l x n

/-- The wires of the contiguous empire. -/
def empire (l : List (Val ι)) (x : Node ι) : Set ι := wiresOf l {n | Contiguous l x n}

lemma contiguous_sub : Substructure l {n | Contiguous l x n} := ⟨.down,.wire⟩

lemma reaches_leaf (d : (bag l).Nodup) (h : Arc l n y) (m : u ∈ n.toks) {k : Node ι}
    (i : IsLeaf l u k) : ReflTransGen (Arc l) n k := by
  have go {y : Place ι} (h : Occurs l y) (a : u ∈ y.toks) : ReflTransGen (Arc l) y.node k := by
    obtain ⟨k',i',r⟩ := h.reach a
    exact i.unique d i' ▸ r
  cases h with
  | witness h w => exact go h m
  | under h q =>
    rcases q.step.1 with rfl|w
    · exact go h m
    · exact ((Arc.witness h w).below d i).mpr m

/-- Every wire of a node with a successor lies over a successor. -/
lemma child_with (d : (bag l).Nodup) (h : Arc l n y) (m : u ∈ n.toks) :
    ∃ z, Arc l n z ∧ u ∈ z.toks := by
  obtain ⟨k,i⟩ := exists_leaf (Multiset.mem_of_le h.le.2.1 m)
  rcases (reaches_leaf d h m i).cases_head with rfl|⟨z,a,r⟩
  · exact (i.stop d h).elim
  · exact ⟨z,a,(a.below d i).mp r⟩

lemma matches_unique (d : (bag l).Nodup) (p : Paired l) (h : Matches l n P)
    (k : Matches l m Q) (e : Q = P ∨ Q = P.swap) : n = m := by
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ : (∃ u, u ∈ P.1) ∧ ∃ v, v ∈ P.2 := by
    obtain ⟨_,_,a⟩ := h.1; exact a.ne
  let u' : {u // u ∈ bag l} := ⟨u,Multiset.mem_of_le h.1.le (Multiset.mem_add.mpr (.inl hu))⟩
  let v' : {u // u ∈ bag l} := ⟨v,Multiset.mem_of_le h.1.le (Multiset.mem_add.mpr (.inr hv))⟩
  refine same_tensor (shape d p).sides (a:=u') (b:=v') ((sep_iff d p h).mpr ⟨h.1,.inl ⟨hu,hv⟩⟩)
    ((sep_iff d p k).mpr ⟨k.1,?_⟩)
  rcases e with rfl|rfl
  · exact .inl ⟨hu,hv⟩
  · exact .inr ⟨hu,hv⟩

lemma raw_correct (h : Raw name l) : ACCorrect l := (correct_iff_nice h.distinct h.paired).mpr h.nice

/-- Definition 43 gives nothing outside the wires S that `exists_delete` finds. -/
theorem contiguous_le (h : Raw name l) (t : Arc l n x) (hm : Matches l n Q)
    (e : Q = P ∨ Q = P.swap) (ex : x.toks = P.2) (D : Deletes l P S) (c : Contiguous l x y) :
    y ∈ nodesOf l S := by
  have d := h.distinct
  have pr := h.paired
  have cor := raw_correct h
  have sub : Substructure l (nodesOf l S) := nodesOf_sub S
  have net := (subnet_iff_def32 d pr cor S).mp D.subnet
  have hx : x ∈ nodesOf l S := ⟨⟨n,.inl t⟩,by rw [ex]; exact D.gone⟩
  have root : IsRoot l (nodesOf l S) x := by
    refine ⟨hx,fun m a g => ?_⟩
    obtain rfl := Arc.one d a t
    obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ : (∃ u, u ∈ Q.1) ∧ ∃ v, v ∈ Q.2 := by
      obtain ⟨_,_,a⟩ := hm.1; exact a.ne
    have out : ∃ u ∈ P.1, u ∈ Q.1 + Q.2 := by
      rcases e with rfl|rfl
      · exact ⟨u,hu,Multiset.mem_add.mpr (.inl hu)⟩
      · exact ⟨v,hv,Multiset.mem_add.mpr (.inr hv)⟩
    obtain ⟨w,hw,k⟩ := out
    exact D.stays w hw (g.2 w (hm.2.1 ▸ k))
  induction c with
  | self => exact hx
  | down a _ ih => exact sub.down a ih
  | wire a b _ ih => exact sub.wire a b ih
  | @tensor n' y w a _ o ih =>
    refine ⟨⟨y,.inr a⟩,?_⟩
    obtain ⟨A,B,p,s,z,occ,mem,rfl,all⟩ := a.kids d w
    have m' := matches_of d occ mem
    have ne : n ≠ ⟨p,true,(witnessGraph A B z).support⟩ := fun k => o x (k ▸ t) rfl
    have cl := D.clean _ m'.1
      (fun k => ne (matches_unique d pr hm m' (by
        rcases e with rfl|rfl
        · exact .inl k
        · exact .inr (k.trans (Prod.swap_swap _).symm))))
      (fun k => ne (matches_unique d pr hm m' (by
        rcases e with rfl|rfl
        · exact .inr k
        · exact .inl k)))
    rw [m'.2.1]
    have both : Within S (supp A z.1) ∧ Within S (supp B z.2) := by
      rcases all y a with rfl|rfl
      · exact ⟨ih.2,cl.mp ih.2⟩
      · exact ⟨cl.mpr ih.2,ih.2⟩
    exact fun u hu => (Multiset.mem_add.mp hu).elim (both.1 u) (both.2 u)
  | @all n' y w a _ o ih =>
    refine ⟨⟨y,.inr a⟩,fun u hu => ?_⟩
    obtain ⟨z,b,k⟩ := child_with d a hu
    exact (ih z b).2 u k
  | @enter n' y w a _ o σ c p hp q ih =>
    by_contra g
    let τ := Function.update σ n' y
    have sw : Switching l τ := by
      intro m k hm b
      by_cases r : m = n'
      · subst r; rw [show τ m = y from Function.update_self ..]; exact a
      · rw [show τ m = σ m from Function.update_of_ne r ..]; exact c hm b
    have keep {m k} (hm : m ∈ p.support) (hk : k ∈ p.support) (b : Arc l m k)
        (v : m.wit = true ∨ k = σ m) : m.wit = true ∨ k = τ m := by
      by_cases r : m = n'
      · subst r; exact (q k b hk).elim
      · rwa [show τ m = σ m from Function.update_of_ne r ..]
    have ed : ∀ e ∈ p.edges, e ∈ (switchGraph l τ).edgeSet := by
      intro e he
      induction e using Sym2.ind with
      | h m k =>
      have hm := p.fst_mem_support_of_mem_edges he
      have hk := p.snd_mem_support_of_mem_edges he
      rcases p.adj_of_mem_edges he with v|v|v
      · exact .inl ⟨v.1,keep hm hk v.1 v.2⟩
      · exact .inr (.inl ⟨v.1,keep hk hm v.1 v.2⟩)
      · exact .inr (.inr v)
    have last : (switchGraph l τ).Adj n' y :=
      .inl ⟨a,.inr (by simp only [τ,Function.update_self])⟩
    have path : ((p.transfer _ ed).concat last).IsPath := by
      refine (hp.transfer ed).concat ?_ last
      rw [SimpleGraph.Walk.support_transfer]
      exact q y a
    refine g (net.paths τ sw x y root ⟨ih,fun m b k => ?_⟩ _ path n' ?_)
    · obtain rfl := Arc.one d b a
      exact g k
    · rw [SimpleGraph.Walk.support_concat,SimpleGraph.Walk.support_transfer]
      exact List.mem_append_left _ p.end_mem_support

lemma Contiguous.node (h : Contiguous l x y) (t : Arc l n x) : ∃ m, Arc l m y ∨ Arc l y m := by
  cases h with
  | self => exact ⟨_,.inl t⟩
  | down a => exact ⟨_,.inl a⟩
  | wire _ b => exact b.hung.imp fun _ => .inl
  | tensor _ a | all _ a | enter _ a => exact ⟨_,.inr a⟩

/-- All wires over a node of the empire belong to it. -/
lemma Contiguous.within (d : (bag l).Nodup) (h : Contiguous l x y) (t : Arc l n x) :
    Within (empire l x) y.toks := by
  intro u hu
  obtain ⟨m,a⟩ := h.node t
  have mem : u ∈ bag l := by
    rcases a with a|a
    · exact Multiset.mem_of_le (a.le.1.trans a.le.2.1) hu
    · exact Multiset.mem_of_le a.le.2.1 hu
  obtain ⟨k,i⟩ := exists_leaf mem
  have r : ReflTransGen (Arc l) y k := by
    rcases a with a|a
    · exact (a.below d i).mpr hu
    · exact reaches_leaf d a hu i
  refine ⟨u.2,k,i,?_⟩
  change Contiguous l x k
  clear a mem i hu
  induction r with
  | refl => exact h
  | tail _ a ih => exact .down a ih

/-- A node that is not above x belongs to the empire if its wires do. -/
lemma contiguous_full (d : (bag l).Nodup) (p : Paired l) (hy : ∃ m, Arc l m y ∨ Arc l y m)
    (w : Within (empire l x) y.toks) (no : ¬ ReflTransGen (Arc l) y x) : Contiguous l x y := by
  obtain ⟨B,hB⟩ := ((nodes_finite l).image Node.depth).bddAbove
  have bound {y : Node ι} (hy : ∃ m, Arc l m y ∨ Arc l y m) : y.depth ≤ B := hB ⟨y,hy,rfl⟩
  generalize hk : B - y.depth = k
  induction k using Nat.strong_induction_on generalizing y with
  | _ k ih =>
    have next : (∃ u, IsLeaf l u y) ∨ ∃ z, Arc l y z := by
      obtain ⟨m,a|a⟩ := hy
      · exact a.live
      · exact .inr ⟨m,a⟩
    rcases next with ⟨u,i⟩|⟨z,a⟩
    · exact (mem_wiresOf d p contiguous_sub i).mp (w u (by rw [i.toks]; simp))
    have kid {z} (a : Arc l y z) : Contiguous l x z := by
      have le := bound ⟨y,.inl a⟩
      have lt := a.deep
      exact ih (B - z.depth) (by omega) ⟨y,.inl a⟩
        (fun u hu => w u (Multiset.mem_of_le a.le.1 hu)) (fun r => no (.head a r)) rfl
    have other (z) (a : Arc l y z) : z ≠ x := fun e => no (e ▸ .single a)
    cases t : y.wit with
    | true => exact .tensor t a (kid a) other
    | false => exact .all t a (fun _ => kid) other

/-- The empire contains the wires of x and none of the trees beside it. It contains both arms
or neither of every tensor that is not above x. -/
theorem empire_deletes (h : Raw name l) (t : Arc l n x) (hm : Matches l n Q)
    (e : Q = P ∨ Q = P.swap) (ex : x.toks = P.2) :
    Within (empire l x) P.2 ∧ (∀ u ∈ P.1, u.1 ∉ empire l x) ∧
      (∀ R, Tens l R ∨ Tens l R.swap → (∀ u ∈ P.1 + P.2, u ∈ R.1) → ∀ u ∈ R.2, u.1 ∉ empire l x) ∧
      ∀ R, Tens l R → ¬ P.2 ≤ R.1 → ¬ P.2 ≤ R.2 → Clean (empire l x) R := by
  have d := h.distinct
  have pr := h.paired
  obtain ⟨S,D⟩ := exists_delete h P (by
    rcases e with rfl|rfl
    · exact .inl hm.1
    · exact .inr hm.1)
  have le {i : ι} (k : i ∈ empire l x) : i ∈ S := by
    obtain ⟨s,m,i',c⟩ := k
    exact (contiguous_le h t hm e ex D c).2 (i,s) (by rw [i'.toks]; simp)
  refine ⟨ex ▸ Contiguous.within d .self t,fun u hu k => D.stays u hu (le k),
    fun R r a u hu k => D.above R r a u hu (le k),fun R r n₁ n₂ => ?_⟩
  obtain ⟨v,m,a⟩ := r
  obtain ⟨A,B,p,s,w,occ,mem,rfl⟩ := arms_occur v.1 [] v.2 (.root m) a
  have a₁ := Arc.under occ (.first mem)
  have a₂ := Arc.under occ (.second mem)
  have no {z : Node ι} (c : ¬ P.2 ≤ z.toks) : ¬ ReflTransGen (Arc l) z x :=
    fun r => c (ex ▸ below_toks r)
  have other (z) (a : Arc l ⟨p,true,(witnessGraph A B w).support⟩ z) : z ≠ x := by
    rintro rfl
    obtain ⟨A',B',p',s',w',_,_,q,all⟩ := a₁.kids d rfl
    have sites := congrArg Node.site q
    -- a successor of this tensor has the wires of one of its arms
    have z₁ := all _ a₁
    have z₂ := all _ a₂
    have ne : Place.node ⟨A,p ++ [false],w.1⟩ ≠ Place.node ⟨B,p ++ [true],w.2⟩ := fun e => by
      simpa [Place.node] using congrArg Node.site e
    have key : z = Place.node ⟨A,p ++ [false],w.1⟩ ∨ z = Place.node ⟨B,p ++ [true],w.2⟩ := by
      have z₀ := all _ a
      grind
    rcases key with rfl|rfl
    · exact n₁ ex.ge
    · exact n₂ ex.ge
  constructor
  · intro w₁
    have c := contiguous_full d pr ⟨_,.inl a₁⟩ w₁ (no n₁)
    exact Contiguous.within d (.down a₂ (.tensor rfl a₁ c other)) t
  · intro w₂
    have c := contiguous_full d pr ⟨_,.inl a₂⟩ w₂ (no n₂)
    exact Contiguous.within d (.down a₁ (.tensor rfl a₂ c other)) t

/-! ## The weakening steps -/

/-- The contiguous empire of the second tree of the conjunction in the first cut. -/
def discard₂ (N : State ℕ) (b : Val ℕ) : Set ℕ := empire N.vals ⟨[false,true],false,b.toks⟩
/-- The contiguous empire of the first tree of the conjunction in the first cut. -/
def discard₁ (N : State ℕ) (a : Val ℕ) : Set ℕ := empire N.vals ⟨[false,false],false,a.toks⟩

lemma apart_rest {v b : Val ℕ} {l : List (Val ℕ)} (d : (bag (v :: l)).Nodup) (le : b.toks ≤ v.toks)
    {R : Arm ℕ} (r : Tens l R) : ¬ b.toks ≤ R.1 ∧ ¬ b.toks ≤ R.2 := by
  obtain ⟨u,hu⟩ := supp_nonempty b.2
  have no (k : u ∈ R.1 + R.2) : False :=
    Multiset.disjoint_left.mp (Multiset.nodup_add.mp (by rwa [bag_cons] at d)).2.2
      (Multiset.mem_of_le le hu) (Multiset.mem_of_le r.le k)
  exact ⟨fun k => no (Multiset.mem_add.mpr (.inl (Multiset.mem_of_le k hu))),
    fun k => no (Multiset.mem_add.mpr (.inr (Multiset.mem_of_le k hu)))⟩

/-- Proposition 59 with the contiguous empire of the discarded tree, for t ∨ ∗. -/
theorem empire_weak₁ {a b c : Val ℕ} {D : Formula} {cs : List (Cut ℕ)} {r : Compound.Row ℕ}
    (h : State.Good ⟨⟨andVal a b,left c D⟩ :: cs,r⟩) :
    let S := discard₂ ⟨⟨andVal a b,left c D⟩ :: cs,r⟩ b
    Within S b.toks ∧ (∀ u ∈ a.toks + c.toks, u.1 ∉ S) ∧
      (∀ P, Tens (State.vals ⟨cs,r⟩) P → Clean S P) ∧
      Step ⟨⟨andVal a b,left c D⟩ :: cs,r⟩
        ⟨⟨a,c⟩ :: cs.filterMap (Cut.prune S),r.map (cell (pruneV S))⟩ := by
  intro S
  obtain ⟨name,raw⟩ := h.raw
  let v : Val ℕ := andVal (andVal a b) (left c D)
  have root : Occurs (State.vals ⟨⟨andVal a b,left c D⟩ :: cs,r⟩) ⟨v.1,[],v.2⟩ :=
    .root (List.mem_cons_self ..)
  have inner := root.under (.first (Multiset.mem_singleton_self _))
  have arc := Arc.under inner (.second (Multiset.mem_singleton_self _))
  have hm := matches_of raw.distinct inner (Multiset.mem_singleton_self _)
  obtain ⟨g,k,above,clean⟩ := empire_deletes (P:=(a.toks,b.toks)) raw arc hm (.inl rfl) rfl
  have k' : ∀ u ∈ c.toks, u.1 ∉ S := by
    refine fun u hu => above ((andVal a b).toks,(left c D).toks) (.inl ?_) ?_ u ?_
    · exact ⟨v,List.mem_cons_self ..,arms_and.mpr (.inl rfl)⟩
    · intro u hu
      change u ∈ (andVal a b).toks
      rwa [toks_and]
    · exact Multiset.mem_of_le (supp_left (B:=D) c.2).ge hu
  have out : ∀ u ∈ a.toks + c.toks, u.1 ∉ S :=
    fun u hu => (Multiset.mem_add.mp hu).elim (k u) (k' u)
  have cl : ∀ P, Tens (State.vals ⟨cs,r⟩) P → Clean S P := by
    intro R t
    have le : b.toks ≤ v.toks := by
      rw [toks_and,toks_and]
      exact (Multiset.le_add_left ..).trans (Multiset.le_add_right ..)
    obtain ⟨n₁,n₂⟩ := apart_rest (l:=State.vals ⟨cs,r⟩) raw.distinct le t
    exact clean R (tens_cons.mpr (.inr t)) n₁ n₂
  exact ⟨g,out,cl,.weak₁ a b c D S g out cl⟩

/-- The same for ∗ ∨ t. -/
theorem empire_weak₂ {a b e : Val ℕ} {C : Formula} {cs : List (Cut ℕ)} {r : Compound.Row ℕ}
    (h : State.Good ⟨⟨andVal a b,right C e⟩ :: cs,r⟩) :
    let S := discard₁ ⟨⟨andVal a b,right C e⟩ :: cs,r⟩ a
    Within S a.toks ∧ (∀ u ∈ b.toks + e.toks, u.1 ∉ S) ∧
      (∀ P, Tens (State.vals ⟨cs,r⟩) P → Clean S P) ∧
      Step ⟨⟨andVal a b,right C e⟩ :: cs,r⟩
        ⟨⟨b,e⟩ :: cs.filterMap (Cut.prune S),r.map (cell (pruneV S))⟩ := by
  intro S
  obtain ⟨name,raw⟩ := h.raw
  let v : Val ℕ := andVal (andVal a b) (right C e)
  have root : Occurs (State.vals ⟨⟨andVal a b,right C e⟩ :: cs,r⟩) ⟨v.1,[],v.2⟩ :=
    .root (List.mem_cons_self ..)
  have inner := root.under (.first (Multiset.mem_singleton_self _))
  have arc := Arc.under inner (.first (Multiset.mem_singleton_self _))
  have hm := matches_of raw.distinct inner (Multiset.mem_singleton_self _)
  obtain ⟨g,k,above,clean⟩ := empire_deletes (P:=(b.toks,a.toks)) raw arc hm (.inr rfl) rfl
  have k' : ∀ u ∈ e.toks, u.1 ∉ S := by
    refine fun u hu => above ((andVal a b).toks,(right C e).toks) (.inl ?_) ?_ u ?_
    · exact ⟨v,List.mem_cons_self ..,arms_and.mpr (.inl rfl)⟩
    · intro u hu
      change u ∈ (andVal a b).toks
      rwa [toks_and,add_comm]
    · exact Multiset.mem_of_le (supp_right (A:=C) e.2).ge hu
  have out : ∀ u ∈ b.toks + e.toks, u.1 ∉ S :=
    fun u hu => (Multiset.mem_add.mp hu).elim (k u) (k' u)
  have cl : ∀ P, Tens (State.vals ⟨cs,r⟩) P → Clean S P := by
    intro R t
    have le : a.toks ≤ v.toks := by
      rw [toks_and,toks_and]
      exact (Multiset.le_add_right ..).trans (Multiset.le_add_right ..)
    obtain ⟨n₁,n₂⟩ := apart_rest (l:=State.vals ⟨cs,r⟩) raw.distinct le t
    exact clean R (tens_cons.mpr (.inr t)) n₁ n₂
  exact ⟨g,out,cl,.weak₂ a b e C S g out cl⟩

end PWS.LKStar.McKinley
