import ProofsWithoutSyntax.LKStarMcKinleyAlternate
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Switchings of a forest with paired leaves

An abstract form of McKinley's Definition 26. Every node except the tensors
keeps one successor. All switchings are acyclic iff no nonempty set of paired
leaves carries an induced matching of separated leaves.
-/

namespace PWS.LKStar.McKinley

open Relation

/-- A finite forest. The leaves are indexed by T, and w pairs them. -/
structure Shape (V T : Type) where
  arc : V → V → Prop
  tens : V → Prop
  leaf : T → V
  depth : V → ℕ
  w : T → T
  one : ∀ {m m' n}, arc m n → arc m' n → m = m'
  deep : ∀ {m n}, arc m n → depth m < depth n
  stop : ∀ {u n}, ¬ arc (leaf u) n
  inj : Function.Injective leaf
  live : ∀ {m n}, arc m n → (∃ u, n = leaf u) ∨ ∃ k, arc n k
  hung : ∀ u, ∃ m, arc m (leaf u)
  two : ∀ {m x y z}, tens m → arc m x → arc m y → arc m z → x = y ∨ x = z ∨ y = z
  fin : {n | ∃ m, arc m n ∨ arc n m}.Finite
  invol : ∀ u, w (w u) = u
  free : ∀ u, w u ≠ u

namespace Shape

variable {V T : Type} (X : Shape V T)

abbrev Below := ReflTransGen X.arc

/-- The leaves u and v lie below different successors of the tensor n. -/
def Sep (n : V) (u v : T) : Prop :=
  X.tens n ∧ ∃ x y, x ≠ y ∧ X.arc n x ∧ X.arc n y ∧ X.Below x (X.leaf u) ∧ X.Below y (X.leaf v)

/-- A choice of one successor for every node that is not a tensor. -/
def Choice (σ : V → V) : Prop := ∀ ⦃m n⦄, ¬ X.tens m → X.arc m n → X.arc m (σ m)

/-- The arcs kept by a switching. -/
def Kept (σ : V → V) (m n : V) : Prop := X.arc m n ∧ (X.tens m ∨ n = σ m)

/-- The graph of a switching: the kept arcs and the pairs of leaves. -/
def graph (σ : V → V) : SimpleGraph V where
  Adj m n := X.Kept σ m n ∨ X.Kept σ n m ∨ ∃ u, m = X.leaf u ∧ n = X.leaf (X.w u)
  symm := ⟨by
    rintro m n (h|h|⟨u,rfl,rfl⟩)
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr ⟨X.w u,rfl,by rw [X.invol]⟩)⟩
  loopless := ⟨by
    rintro m (h|h|⟨u,e,k⟩)
    · exact (X.deep h.1).false
    · exact (X.deep h.1).false
    · exact X.free u (X.inj (k.symm.trans e))⟩

/-- Every switching gives an acyclic graph. -/
def Correct : Prop := ∀ σ, X.Choice σ → (X.graph σ).IsAcyclic

variable {X} {σ : V → V} {m n k x y : V} {u v t : T}

lemma below_depth (h : X.Below m n) : X.depth m ≤ X.depth n := by
  induction h with
  | refl => exact le_rfl
  | tail _ a ih => exact ih.trans (X.deep a).le

lemma below_leaf (h : X.Below (X.leaf u) n) : n = X.leaf u := by
  rcases h.cases_head with e|⟨c,a,_⟩
  · exact e.symm
  · exact (X.stop a).elim

lemma total (h : X.Below m k) (h' : X.Below n k) : X.Below m n ∨ X.Below n m := by
  have := ReflTransGen.total_of_right_unique (r:=Function.swap X.arc)
    (fun _ _ _ a b => X.one a b) h.swap h'.swap
  exact (this.imp (fun h => h.swap) fun h => h.swap).symm

/-- Different successors have no common leaf. -/
lemma same (a : X.arc m x) (b : X.arc m y) (h : X.Below x k) (h' : X.Below y k) : x = y := by
  have up {x y} (a : X.arc m x) (b : X.arc m y) (h : X.Below x y) : x = y := by
    rcases h.cases_tail with e|⟨c,p,q⟩
    · exact e.symm
    · obtain rfl := X.one q b
      exact absurd (below_depth p) (not_le.mpr (X.deep a))
  exact (total h h').elim (up a b) fun h => (up b a h).symm

lemma strict (h : X.Below m k) (h' : X.Below n k) (ne : m ≠ n) :
    (∃ x, X.arc m x ∧ X.Below x n) ∨ ∃ x, X.arc n x ∧ X.Below x m := by
  rcases total h h' with p|p <;> rcases p.cases_head with e|q
  · exact (ne e).elim
  · exact .inl q
  · exact (ne e.symm).elim
  · exact .inr q

theorem sides : Sides X.Sep X.w where
  symm := fun ⟨t,x,y,n,a,b,c,d⟩ => ⟨t,y,x,n.symm,b,a,d,c⟩
  two := by
    rintro n u v z ⟨t,x,y,ne,a,b,c,d⟩ ⟨_,x',y',ne',a',b',c',d'⟩ ⟨_,x'',y'',ne'',a'',b'',c'',d''⟩
    obtain rfl := same b a' d c'
    obtain rfl := same a a'' c c''
    obtain rfl := same b' b'' d' d''
    rcases X.two t a b b' with e|e|e
    · exact ne e
    · exact ne'' e
    · exact ne' e
  or := by
    rintro n u v p q ⟨t,x,y,ne,a,b,c,d⟩ ⟨_,x',y',ne',a',b',c',d'⟩
    rcases X.two t a b a' with e|e|e
    · exact (ne e).elim
    · subst e
      refine .inr ⟨⟨t,x,y',ne',a,b',c,d'⟩,t,y,x,ne.symm,b,a,d,c'⟩
    · subst e
      rcases X.two t a b b' with e|e|e
      · exact (ne e).elim
      · subst e
        exact .inl ⟨⟨t,x,y,ne,a,b,c,c'⟩,t,y,x,ne.symm,b,a,d,d'⟩
      · exact (ne' e).elim
  nest := by
    rintro n m u v z ne ⟨t,x,y,h,a,b,c,d⟩ ⟨t',x',y',h',a',b',c',d'⟩
    rcases strict (.head a c) (.head a' c') ne with ⟨p,q,r⟩|⟨p,q,r⟩
    · obtain rfl := same q a (r.trans (.head a' c')) c
      exact .inl ⟨t,p,y,h,a,b,r.trans (.head b' d'),d⟩
    · obtain rfl := same q a' (r.trans (.head a c)) c'
      exact .inr ⟨t',p,y',h',a',b',r.trans (.head b d),d'⟩
  invol := X.invol
  free := X.free

/-! ## From a cycle to an alternating list -/

section Forward

/-- Connected downwards in the switched forest. -/
abbrev Down (X : Shape V T) (σ : V → V) := ReflTransGen (X.Kept σ)

lemma Down.below (h : X.Down σ m n) : X.Below m n :=
  ReflTransGen.mono (fun _ _ a => a.1) _ _ h

/-- Two different leaves below one node of the switched forest are separated. -/
lemma parted (h : X.Down σ m (X.leaf u)) (h' : X.Down σ m (X.leaf v)) (ne : u ≠ v) :
    ∃ n x y, X.tens n ∧ x ≠ y ∧ X.arc n x ∧ X.arc n y ∧
      X.Down σ x (X.leaf u) ∧ X.Down σ y (X.leaf v) := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact (ne (X.inj (below_leaf h'.below)).symm).elim
  | @head m x a p ih =>
    rcases h'.cases_head with e|⟨y,b,q⟩
    · subst e; exact (X.stop a.1).elim
    · by_cases e : x = y
      · exact ih (e ▸ q)
      · refine ⟨m,x,y,?_,e,a.1,b.1,p,q⟩
        rcases a.2 with t|c
        · exact t
        · exact b.2.resolve_right fun d => e (c.trans d.symm)

/-- A separated pair in the switched forest. -/
def Turn (X : Shape V T) (σ : V → V) (e : Item V T) : Prop :=
  X.tens e.at_ ∧ ∃ x y, x ≠ y ∧ X.arc e.at_ x ∧ X.arc e.at_ y ∧
    X.Down σ x (X.leaf e.a) ∧ X.Down σ y (X.leaf e.b)

lemma Turn.sep {e : Item V T} (h : X.Turn σ e) : X.Sep e.at_ e.a e.b := by
  obtain ⟨t,x,y,n,a,b,c,d⟩ := h
  exact ⟨t,x,y,n,a,b,c.below,d.below⟩

/-- A list of turns that comes back to its first tensor closes, whichever side
it comes back on. -/
lemma returns {i : Item V T} {s : List (Item V T)} (l : ∀ e ∈ i :: s, X.Turn σ e)
    (nd : ((i :: s).map Item.at_).Nodup) {r : Item V T} (hr : X.Turn σ r)
    (c : List.IsChain (Next X.w) (i :: s ++ [r])) (back : r.at_ = i.at_) :
    ∃ l, Alternating X.Sep X.w l := by
  have o := X.sides
  induction len : s.length using Nat.strong_induction_on generalizing i s r with
  | _ q ih =>
  subst len
  have good : Good X.Sep (i :: s) := ⟨fun e m => (l e m).sep,nd⟩
  have gs : Good X.Sep s := good.sub (List.sublist_cons_self _ _)
  have fresh : i.at_ ∉ s.map Item.at_ := (List.nodup_cons.mp nd).1
  obtain ⟨t,x,y,ne,ax,ay,dx,dy⟩ := l i (by simp)
  obtain ⟨t',x',y',ne',ax',ay',dx',dy'⟩ := hr
  by_cases e : x' = y
  swap
  · exact ⟨_,close c gs ⟨t,x',y,e,back ▸ ax',ay,dx'.below,dy.below⟩ fresh⟩
  subst e
  by_cases e : i.b = r.a
  · rcases s with _|⟨f,s⟩
    · have := (List.isChain_cons_cons.mp c).1
      exact (X.free i.b (this.trans e.symm)).elim
    have hf := (l f (by simp)).sep
    have first : X.w i.b = f.a := (List.isChain_cons_cons.mp c).1
    rcases s.eq_nil_or_concat with rfl|⟨m,z,rfl⟩
    · have last : X.w f.b = r.a :=
        (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp c).2).1
      have : f.b = f.a := by rw [← first,e,← last,X.invol]
      rw [this] at hf
      exact (o.two hf hf hf).elim
    · have c' : List.IsChain (Next X.w) (f :: m ++ [z]) := by
        refine c.infix ⟨[i],[r],by simp⟩
      have last : X.w z.b = r.a := by
        have : List.IsChain (Next X.w) [z,r] := c.infix ⟨i :: f :: m,[],by simp⟩
        exact (List.isChain_cons_cons.mp this).1
      have eq : z.b = f.a := by rw [← first,e,← last,X.invol]
      have hz := (l z (by simp)).sep
      have nd' := nd
      simp only [List.map_append,List.map_cons,List.map_nil,List.nodup_append,List.nodup_cons,
        List.mem_append,List.mem_cons,List.concat_eq_append] at nd'
      have gm : Good X.Sep m := gs.sub (by simp)
      rcases o.nest (n:=f.at_) (m:=z.at_) (by grind) hf (eq ▸ o.symm hz) with p|p
      · exact ⟨_,close c' gm p (by grind)⟩
      · exact ⟨_,close c' gm (o.symm p) (by grind)⟩
  · obtain ⟨n,p,q,tn,pq,ap,aq,dp,dq⟩ := parted dy dx' e
    by_cases f : n ∈ s.map Item.at_
    swap
    · exact ⟨_,close c gs ⟨tn,q,p,pq.symm,aq,ap,dq.below,dp.below⟩ f⟩
    obtain ⟨k,a,b,rfl,rfl⟩ := Alternating.split_at f
    refine ih b.length (by simp; omega) (i:=k) (s:=b) (r:=⟨k.at_,r.a,i.b⟩)
      (fun e m => l e (by simp at m ⊢; tauto)) ?_ ⟨tn,q,p,pq.symm,aq,ap,dq,dp⟩ ?_ rfl rfl
    · exact nd.sublist (((List.sublist_append_right a _).cons i).map _)
    · have h : List.IsChain (Next X.w) (k :: b ++ [r]) := c.infix ⟨i :: a,[],by simp⟩
      rw [List.isChain_append] at h ⊢
      exact ⟨h.1,List.isChain_singleton _,by simpa [Next] using h.2.2⟩

/-- An endless walk through the switched forest gives an alternating cycle. -/
theorem endless (e : ℕ → Item V T) (h : ∀ n, X.Turn σ (e n)) (c : ∀ n, Next X.w (e n) (e (n+1))) :
    ∃ l, Alternating X.Sep X.w l := by
  have rep : ∃ n, ∃ m < n, (e m).at_ = (e n).at_ := by
    by_contra no
    push Not at no
    have inj : Function.Injective fun n => (e n).at_ := by
      intro a b k
      rcases lt_trichotomy a b with l|l|l
      · exact (no b a l k).elim
      · exact l
      · exact (no a b l k.symm).elim
    refine Set.infinite_range_of_injective inj (X.fin.subset ?_)
    rintro _ ⟨n,rfl⟩
    obtain ⟨_,x,_,_,a,_⟩ := h n
    exact ⟨x,.inr a⟩
  classical
  obtain ⟨m,lt,back⟩ := Nat.find_spec rep
  have least {k} (l : k < Nat.find rep) : ¬ ∃ m < k, (e m).at_ = (e k).at_ := Nat.find_min rep l
  generalize Nat.find rep = n at lt back least
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_lt lt
  have key : ∀ d m, List.IsChain (Next X.w) ((List.range' m (d+1)).map e) := by
    intro d m
    rw [List.isChain_map]
    refine (List.isChain_range' m (d+1) 1).imp ?_
    rintro a _ rfl
    exact c a
  have full : (List.range' m (d+1+1)).map e =
      e m :: (List.range' (m+1) d).map e ++ [e (m+d+1)] := by
    rw [List.range'_succ,List.range'_concat]
    simp; congr 1; omega
  refine returns (σ:=σ) (i:=e m) (s:=(List.range' (m+1) d).map e) (r:=e (m+d+1)) ?_ ?_ (h _)
    (full ▸ key (d+1) m) back.symm
  · simp only [List.mem_cons,List.mem_map]
    rintro _ (rfl|⟨k,_,rfl⟩) <;> exact h _
  · have : (e m :: (List.range' (m+1) d).map e) = (List.range' m (d+1)).map e := by
      rw [List.range'_succ]; rfl
    rw [this,List.map_map]
    refine List.Nodup.map_on ?_ (List.nodup_range' )
    intro a ha b hb k
    simp only [List.mem_range'_1] at ha hb
    rcases lt_trichotomy a b with l|l|l
    · exact (least (by omega) ⟨a,l,k⟩).elim
    · exact l
    · exact (least (by omega) ⟨b,l,k.symm⟩).elim

/-- Every node of S has two neighbours in S. -/
def Closed (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ n ∈ S, ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ G.Adj n x ∧ G.Adj n y

/-- From a node of S one can go down to a leaf of S, unless it is entered from there. -/
lemma descend {S : Set V} (h : Closed (X.graph σ) S) (m : n ∈ S) :
    ∃ u, X.Down σ n (X.leaf u) ∧ X.leaf u ∈ S := by
  have bound : ∃ B, ∀ {m n}, X.arc m n → X.depth n ≤ B := by
    obtain ⟨B,b⟩ := (X.fin.image X.depth).bddAbove
    exact ⟨B,fun {m n} a => b ⟨n,⟨m,.inl a⟩,rfl⟩⟩
  obtain ⟨B,b⟩ := bound
  induction q : B - X.depth n using Nat.strong_induction_on generalizing n with
  | _ q ih =>
  subst q
  by_cases l : ∃ u, n = X.leaf u
  · obtain ⟨u,rfl⟩ := l
    exact ⟨u,.refl,m⟩
  -- one of the two neighbours is a successor
  have : ∃ c ∈ S, X.Kept σ n c := by
    obtain ⟨x,hx,y,hy,ne,p,r⟩ := h n m
    rcases p with p|p|⟨u,e,_⟩
    · exact ⟨x,hx,p⟩
    · rcases r with r|r|⟨u,e,_⟩
      · exact ⟨y,hy,r⟩
      · exact (ne (X.one p.1 r.1)).elim
      · exact (l ⟨u,e⟩).elim
    · exact (l ⟨u,e⟩).elim
  obtain ⟨c,hc,k⟩ := this
  obtain ⟨u,p,r⟩ := ih _ (by have := X.deep k.1; have := b k.1; omega) hc rfl
  exact ⟨u,.head k p,r⟩

/-- From a leaf of S one can go up to a tensor and down on its other side. -/
lemma turn {S : Set V} (h : Closed (X.graph σ) S) (m : X.leaf u ∈ S) :
    ∃ e : Item V T, X.Turn σ e ∧ e.a = u ∧ X.leaf (X.w e.b) ∈ S := by
  have other {b} (q : X.leaf b ∈ S) : X.leaf (X.w b) ∈ S ∧ ∃ p ∈ S, X.Kept σ p (X.leaf b) := by
    have near {x} (a : (X.graph σ).Adj (X.leaf b) x) :
        x = X.leaf (X.w b) ∨ X.Kept σ x (X.leaf b) := by
      rcases a with a|a|⟨u,e,rfl⟩
      · exact (X.stop a.1).elim
      · exact .inr a
      · exact .inl (by rw [X.inj e])
    obtain ⟨x,hx,y,hy,ne,p,r⟩ := h _ q
    rcases near p with rfl|p <;> rcases near r with rfl|r
    · exact (ne rfl).elim
    · exact ⟨hx,y,hy,r⟩
    · exact ⟨hy,x,hx,p⟩
    · exact (ne (X.one p.1 r.1)).elim
  have up : ∀ d n, X.depth n = d → n ∈ S → ∀ c, X.Kept σ n c → X.Down σ c (X.leaf u) →
      ∃ e : Item V T, X.Turn σ e ∧ e.a = u ∧ X.leaf (X.w e.b) ∈ S := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
    rintro n rfl hn c k q
    have nl {u} : n ≠ X.leaf u := by rintro rfl; exact X.stop k.1
    have : (∃ p ∈ S, X.Kept σ p n) ∨ ∃ c' ∈ S, c ≠ c' ∧ X.Kept σ n c' := by
      obtain ⟨x,hx,y,hy,ne,p,r⟩ := h n hn
      rcases p with p|p|⟨u,e,_⟩
      · rcases r with r|r|⟨u,e,_⟩
        · by_cases e : c = x
          · exact .inr ⟨y,hy,e ▸ ne,r⟩
          · exact .inr ⟨x,hx,e,p⟩
        · exact .inl ⟨y,hy,r⟩
        · exact (nl e).elim
      · exact .inl ⟨x,hx,p⟩
      · exact (nl e).elim
    rcases this with ⟨p,hp,a⟩|⟨c',hc,ne,a⟩
    · exact ih _ (X.deep a.1) p rfl hp n a (.head k q)
    · obtain ⟨b,r,z⟩ := descend h hc
      refine ⟨⟨n,u,b⟩,⟨?_,c,c',ne,k.1,a.1,q,r⟩,rfl,(other z).1⟩
      rcases k.2 with t|e
      · exact t
      · exact a.2.resolve_right fun f => ne (e.trans f.symm)
  obtain ⟨-,p,hp,k⟩ := other m
  exact up _ p rfl hp _ k .refl

theorem alternating_of_closed {S : Set V} (h : Closed (X.graph σ) S) (ne : S.Nonempty) :
    ∃ l, Alternating X.Sep X.w l := by
  obtain ⟨n,m⟩ := ne
  obtain ⟨u,_,hu⟩ := descend h m
  choose f p q r using fun u : {u // X.leaf u ∈ S} => turn h u.property
  let next (u : {u // X.leaf u ∈ S}) : {u // X.leaf u ∈ S} := ⟨X.w (f u).b,r u⟩
  refine endless (σ:=σ) (fun n => f (next^[n] ⟨u,hu⟩)) (fun _ => p _) fun n => ?_
  unfold Next
  rw [q,Function.iterate_succ_apply']

/-- The nodes of a cycle. -/
lemma closed_of_cycle {G : SimpleGraph V} {c : V} {p : G.Walk c c} (h : p.IsCycle) :
    Closed G {n | n ∈ p.support} := by
  intro n m
  have two := h.ncard_neighborSet_toSubgraph_eq_two m
  obtain ⟨x,y,ne,e⟩ := Set.ncard_eq_two.mp two
  have near {x} (k : x ∈ p.toSubgraph.neighborSet n) : x ∈ p.support ∧ G.Adj n x :=
    ⟨p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert k.symm),k.adj_sub⟩
  have hx := near (x:=x) (by rw [e]; simp)
  have hy := near (x:=y) (by rw [e]; simp)
  exact ⟨x,hx.1,y,hy.1,ne,hx.2,hy.2⟩

end Forward

/-! ## From an induced matching to a cycle -/

/-- A finite nonempty set in which every node has two neighbours is not acyclic. -/
lemma cyclic {G : SimpleGraph V} {S : Set V} (f : S.Finite) (ne : S.Nonempty)
    (h : Closed G S) : ¬ G.IsAcyclic := by
  classical
  intro a
  have fin := f.fintype
  have a := a.induce S
  obtain ⟨n,m⟩ := ne
  let C := (G.induce S).connectedComponentMk ⟨n,m⟩
  have t := a.isTree_connectedComponent C
  have near (v : C) : ∃ x y : C, x ≠ y ∧ C.toSimpleGraph.Adj v x ∧ C.toSimpleGraph.Adj v y := by
    obtain ⟨⟨v,hv⟩,k⟩ := v
    obtain ⟨x,hx,y,hy,ne,p,q⟩ := h v hv
    have go {x} (hx : x ∈ S) (p : G.Adj v x) : (⟨x,hx⟩ : S) ∈ C := by
      have : (G.induce S).Adj ⟨v,hv⟩ ⟨x,hx⟩ := p
      exact (SimpleGraph.ConnectedComponent.mem_supp_congr_adj C this).mp k
    exact ⟨⟨⟨x,hx⟩,go hx p⟩,⟨⟨y,hy⟩,go hy q⟩,fun e => ne (congrArg (·.1.1) e),p,q⟩
  have : Nontrivial C := by
    obtain ⟨x,y,ne,_⟩ := near ⟨⟨n,m⟩,rfl⟩
    exact ⟨x,y,ne⟩
  obtain ⟨v,hv⟩ := t.exists_vert_degree_one_of_nontrivial
  obtain ⟨x,y,ne,p,q⟩ := near v
  rw [SimpleGraph.degree,Finset.card_eq_one] at hv
  obtain ⟨z,hz⟩ := hv
  have hx := (SimpleGraph.mem_neighborFinset _ _ _).mpr p
  have hy := (SimpleGraph.mem_neighborFinset _ _ _).mpr q
  rw [hz,Finset.mem_singleton] at hx hy
  exact ne (hx.trans hy.symm)

theorem not_correct_of_matching {U : Set T} (ne : U.Nonempty) (cl : ∀ u ∈ U, X.w u ∈ U)
    (m : ∀ u ∈ U, ∃! v, v ∈ U ∧ ∃ n, X.Sep n u v) : ¬ X.Correct := by
  classical
  have o := X.sides
  -- below its tensor, a node sees one token of U
  have single {u v z n c d} (hu : u ∈ U) (hv : v ∈ U) (hz : z ∈ U) (t : X.tens n)
      (cd : c ≠ d) (ac : X.arc n c) (ad : X.arc n d) (a : X.Below c (X.leaf u))
      (b : X.Below d (X.leaf v)) (k : X.Below c (X.leaf z)) : z = u :=
    (m v hv).unique ⟨hz,n,t,d,c,cd.symm,ad,ac,b,k⟩ ⟨hu,n,t,d,c,cd.symm,ad,ac,b,a⟩
  let Sees (n : V) : Prop := ∃ u ∈ U, X.Below n (X.leaf u)
  let σ : V → V := fun n =>
    if h : ∃ x, X.arc n x ∧ Sees x then h.choose else if h : ∃ x, X.arc n x then h.choose else n
  have choice : X.Choice σ := by
    intro n x _ a
    by_cases h : ∃ x, X.arc n x ∧ Sees x
    · simpa only [σ,dite_eq_left h] using h.choose_spec.1
    · have h' : ∃ x, X.arc n x := ⟨x,a⟩
      simpa only [σ,dite_eq_right h,dite_eq_left h'] using h'.choose_spec
  let S : Set V := {k | ∃ n c d u v, X.tens n ∧ c ≠ d ∧ X.arc n c ∧ X.arc n d ∧ u ∈ U ∧ v ∈ U ∧
    X.Below c (X.leaf u) ∧ X.Below d (X.leaf v) ∧
      (k = n ∨ X.Below c k ∧ X.Below k (X.leaf u))}
  have fin : S.Finite := by
    refine X.fin.subset ?_
    rintro k ⟨n,c,d,u,v,t,cd,ac,ad,hu,hv,a,b,rfl|⟨p,-⟩⟩
    · exact ⟨c,.inr ac⟩
    · rcases p.cases_tail with e|⟨z,_,q⟩
      · subst e; exact ⟨n,.inl ac⟩
      · exact ⟨z,.inl q⟩
  refine fun h => cyclic fin ?_ ?_ (h σ choice)
  · obtain ⟨u,hu⟩ := ne
    obtain ⟨v,⟨hv,n,t,c,d,cd,ac,ad,a,b⟩,_⟩ := m u hu
    exact ⟨n,n,c,d,u,v,t,cd,ac,ad,hu,hv,a,b,.inl rfl⟩
  · rintro k ⟨n,c,d,u,v,t,cd,ac,ad,hu,hv,a,b,rfl|⟨p,q⟩⟩
    · exact ⟨c,⟨k,c,d,u,v,t,cd,ac,ad,hu,hv,a,b,.inr ⟨.refl,a⟩⟩,
        d,⟨k,d,c,v,u,t,cd.symm,ad,ac,hv,hu,b,a,.inr ⟨.refl,b⟩⟩,cd,
        .inl ⟨ac,.inl t⟩,.inl ⟨ad,.inl t⟩⟩
    · have keep {k x} (p : X.Below c k) (e : X.arc k x) (q : X.Below x (X.leaf u)) :
          X.Kept σ k x := by
        refine ⟨e,.inr ?_⟩
        have h : ∃ x, X.arc k x ∧ Sees x := ⟨x,e,u,hu,q⟩
        simp only [σ,dite_eq_left h]
        obtain ⟨e',z,hz,r⟩ := h.choose_spec
        have : z = u := single hu hv hz t cd ac ad a b (p.trans (.head e' r))
        exact same e e' q (this ▸ r)
      obtain ⟨x,hx,kx⟩ : ∃ x ∈ S, X.Kept σ x k := by
        rcases p.cases_tail with e|⟨z,p',e⟩
        · subst e
          exact ⟨n,⟨n,k,d,u,v,t,cd,ac,ad,hu,hv,a,b,.inl rfl⟩,ac,.inl t⟩
        · exact ⟨z,⟨n,c,d,u,v,t,cd,ac,ad,hu,hv,a,b,.inr ⟨p',.head e q⟩⟩,keep p' e q⟩
      rcases q.cases_head with e|⟨y,e,r⟩
      · subst e
        obtain ⟨v',⟨hv',n',t',c',d',cd',ac',ad',a',b'⟩,_⟩ := m _ (cl u hu)
        refine ⟨x,hx,X.leaf (X.w u),⟨n',c',d',X.w u,v',t',cd',ac',ad',cl u hu,hv',a',b',
          .inr ⟨a',.refl⟩⟩,?_,.inr (.inl kx),.inr (.inr ⟨u,rfl,rfl⟩)⟩
        rintro rfl
        exact X.stop kx.1
      · refine ⟨x,hx,y,⟨n,c,d,u,v,t,cd,ac,ad,hu,hv,a,b,.inr ⟨p.tail e,r⟩⟩,?_,
          .inr (.inl kx),.inl (keep p e r)⟩
        rintro rfl
        have := X.deep kx.1
        have := X.deep e
        omega

/-- A shape is correct iff no set of paired leaves carries an induced matching. -/
theorem correct_iff : X.Correct ↔ ∀ U : Set T, U.Nonempty → (∀ u ∈ U, X.w u ∈ U) →
    ¬ ∀ u ∈ U, ∃! v, v ∈ U ∧ ∃ n, X.Sep n u v := by
  refine ⟨fun c U ne cl m => not_correct_of_matching ne cl m c,fun h σ _ => ?_⟩
  intro c p k
  obtain ⟨l,a⟩ := alternating_of_closed (closed_of_cycle k) ⟨c,p.start_mem_support⟩
  obtain ⟨U,ne,cl,m⟩ := a.induced X.sides
  exact h U ne cl m

end Shape

end PWS.LKStar.McKinley
