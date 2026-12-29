import ProofsWithoutSyntax.LKStarNBuild
noncomputable section
open scoped Classical
namespace PWS.LKStar.Weak.Full
open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Graph

variable {ι κ : Type} {t p q : FPT} {Γ : ASeq} {x y z : Addr} {A B F : Formula} {r : URule}


/-! ## One introduction for each strict ancestor of a token -/

variable {f : t.Wire → ι} {d : Trail ι} {g : Graph ι} {c s l : Path} {u v : Token ι}

lemma Traced.depth (a : Traced t f d A g) (m : (u,s) ∈ g.vertices) :
    (d u).length = s.length ∧ A.LeafPath s := by
  induction a generalizing s with
  | empty => simp [Graph.empty] at m
  | point eq =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Multiset.mem_singleton.mp m)
    exact ⟨by rw [eq]; rfl, trivial⟩
  | merge _ _ _ _ _ il ir => exact (Multiset.mem_add.mp m).elim il ir
  | @fork _ b _ _ _ _ _ _ _ _ _ _ _ _ _ left right il ir =>
    cases s with
    | nil => simp [Graph.fork] at m
    | cons bit s =>
      cases bit
      · have mm := left_record.mp m
        obtain ⟨eq,leaf⟩ := il mm
        rw [left u (mem_support.mpr ⟨_,mm⟩),List.length_cons,eq]
        exact ⟨rfl,by cases b <;> exact leaf⟩
      · have mm := right_record.mp m
        obtain ⟨eq,leaf⟩ := ir mm
        rw [right u (mem_support.mpr ⟨_,mm⟩),List.length_cons,eq]
        exact ⟨rfl,by cases b <;> exact leaf⟩

lemma parent_sub_left (b : Bool) : (parentFm b A B).sub (false :: s) = A.sub s := by
  cases b <;> rfl

lemma parent_sub_right (b : Bool) : (parentFm b A B).sub (true :: s) = B.sub s := by
  cases b <;> rfl

/-- The occurrence on the trace at depth `c.length` actually introduced
the subformula there and already carried the indicated token. -/
def Origin (t : FPT) (f : t.Wire → ι) (d : Trail ι) (A : Formula)
    (u : Token ι) (c s : Path) (e : Intro ι) : Prop :=
  (d u)[c.length]? = some e ∧ ∃ b F G, A.sub c = some F ∧
    Introduces t f e b F G ∧ (u,s) ∈ G.vertices

lemma Traced.creator {bit : Bool} (a : Traced t f d A g)
    (m : (u,c ++ bit :: l) ∈ g.vertices) : ∃ e, Origin t f d A u c (bit :: l) e := by
  induction a generalizing c with
  | empty => simp [Graph.empty] at m
  | point => simp [Graph.point] at m
  | merge _ _ _ _ _ il ir => exact (Multiset.mem_add.mp m).elim il ir
  | @fork _ b _ _ _ _ _ _ e _ _ _ _ _ k left right il ir =>
    cases c with
    | nil =>
      refine ⟨e,?_,b,_,_,by cases b <;> rfl,k,m⟩
      have su := mem_support.mpr ⟨_,m⟩
      rw [support_fork] at su
      rcases Multiset.mem_add.mp su with h | h
      · rw [left u h]; rfl
      · rw [right u h]; rfl
    | cons a c =>
      cases a
      · have mm := left_record.mp m
        obtain ⟨e',idx,b',F,G,sub,k',vtx⟩ := il mm
        refine ⟨e',?_,b',F,G,?_,k',vtx⟩
        · rw [left u (mem_support.mpr ⟨_,mm⟩),List.length_cons,List.getElem?_cons_succ]
          exact idx
        · rw [parent_sub_left,sub]
      · have mm := right_record.mp m
        obtain ⟨e',idx,b',F,G,sub,k',vtx⟩ := ir mm
        refine ⟨e',?_,b',F,G,?_,k',vtx⟩
        · rw [right u (mem_support.mpr ⟨_,mm⟩),List.length_cons,List.getElem?_cons_succ]
          exact idx
        · rw [parent_sub_right,sub]

/-- Lemma T, including the unique creator at every proper prefix of the leaf. -/
theorem lemmaT (h : FGood t) (ha : t.Atomic) {g : Graph t.Wire}
    (hz : t.concl z = some A) (hg : Ilax t z = some g)
    {u : Token t.Wire} (m : (u,s) ∈ g.vertices) :
    (trail t id u).length = s.length ∧ A.LeafPath s ∧
    ∀ c bit l, s = c ++ bit :: l → ∃! e, Origin t id (trail t id) A u c (bit :: l) e := by
  have a := traced h ha Function.injective_id hz hg
  obtain ⟨eq,leaf⟩ := a.depth m
  refine ⟨eq,leaf,?_⟩
  rintro c bit l rfl
  obtain ⟨e,r⟩ := a.creator m
  exact ⟨e,r,fun _ he => Option.some.inj (he.1.symm.trans r.1)⟩

/-! ## The edge and both endpoint traces have a common origin -/

/-- The paths in the first two records split at their longest common prefix
`c`. The same inference occurs at that depth on both computed traces. -/
def SharedOrigin (t : FPT) (f : t.Wire → ι) (d : Trail ι) (A : Formula) (g : Graph ι)
    (u v : Token ι) : Prop :=
  ∃ (c l r : Path) (B D : Formula) (e : Intro ι) (G : Graph ι),
    (u,c ++ false :: l) ∈ g.vertices ∧ (v,c ++ true :: r) ∈ g.vertices ∧
    A.sub c = some (.conj B D) ∧ (d u)[c.length]? = some e ∧ (d v)[c.length]? = some e ∧
    Introduces t f e true (.conj B D) G ∧ (u,false :: l) ∈ G.vertices ∧
    (v,true :: r) ∈ G.vertices ∧ (u,v) ∈ G.edges

theorem Traced.edge (a : Traced t f d A g) (m : (u,v) ∈ g.edges) :
    SharedOrigin t f d A g u v := by
  induction a with
  | empty => simp [Graph.empty] at m
  | point => simp [Graph.point] at m
  | merge _ _ _ _ _ il ir =>
    rcases Multiset.mem_add.mp m with m | m
    · obtain ⟨c,l,r,B,D,e,G,mu,mv,k⟩ := il m
      exact ⟨c,l,r,B,D,e,G,Multiset.mem_add.mpr (.inl mu),Multiset.mem_add.mpr (.inl mv),k⟩
    · obtain ⟨c,l,r,B,D,e,G,mu,mv,k⟩ := ir m
      exact ⟨c,l,r,B,D,e,G,Multiset.mem_add.mpr (.inr mu),Multiset.mem_add.mpr (.inr mv),k⟩
  | @fork _ b A B _ _ _ _ e _ _ _ _ _ k left right il ir =>
    have orig := m
    simp only [Graph.fork,Multiset.mem_add] at m
    rcases m with (m|m)|m
    · obtain ⟨c,l,r,D,E,e',G,mu,mv,sub,a,b',tail⟩ := il m
      refine ⟨false :: c,l,r,D,E,e',G,left_record.mpr mu,left_record.mpr mv,
        (parent_sub_left _).trans sub,?_,?_,tail⟩
      · rw [left u (mem_support.mpr ⟨_,mu⟩),List.length_cons,List.getElem?_cons_succ]
        exact a
      · rw [left v (mem_support.mpr ⟨_,mv⟩),List.length_cons,List.getElem?_cons_succ]
        exact b'
    · obtain ⟨c,l,r,D,E,e',G,mu,mv,sub,a,b',tail⟩ := ir m
      refine ⟨true :: c,l,r,D,E,e',G,right_record.mpr mu,right_record.mpr mv,
        (parent_sub_right _).trans sub,?_,?_,tail⟩
      · rw [right u (mem_support.mpr ⟨_,mu⟩),List.length_cons,List.getElem?_cons_succ]
        exact a
      · rw [right v (mem_support.mpr ⟨_,mv⟩),List.length_cons,List.getElem?_cons_succ]
        exact b'
    · cases b
      · simp at m
      obtain ⟨su,sv⟩ := Multiset.mem_product.mp m
      obtain ⟨l,mu⟩ := mem_support.mp su
      obtain ⟨r,mv⟩ := mem_support.mp sv
      refine ⟨[],l,r,A,B,e,_,left_record.mpr mu,right_record.mpr mv,rfl,?_,?_,k,
        left_record.mpr mu,right_record.mpr mv,orig⟩
      · rw [left u su]; rfl
      · rw [right v sv]; rfl

/-- Lemma Ed for the oriented edge records in the actual drawing. -/
theorem lemmaEd_ilax (h : FGood t) (ha : t.Atomic) {g : Graph t.Wire}
    (hz : t.concl z = some A) (hg : Ilax t z = some g)
    {u v : Token t.Wire} (m : (u,v) ∈ g.edges) :
    SharedOrigin t id (trail t id) A g u v :=
  (traced h ha Function.injective_id hz hg).edge m

/-- The edge statement for undirected adjacency. -/
theorem linked_origin (h : FGood t) (ha : t.Atomic) {g : Graph t.Wire}
    (hz : t.concl z = some A) (hg : Ilax t z = some g)
    {u v : Token t.Wire} (m : g.Linked u v) :
    SharedOrigin t id (trail t id) A g u v ∨ SharedOrigin t id (trail t id) A g v u :=
  Or.imp (lemmaEd_ilax h ha hz hg) (lemmaEd_ilax h ha hz hg) m

theorem SharedOrigin.ne_path (h : FGood t) (i : Function.Injective f)
    (hg : lax t f z = some g) (m : SharedOrigin t f d A g u v)
    (mu : (u,s) ∈ g.vertices) (mv : (v,s) ∈ g.vertices) : False := by
  obtain ⟨c,l,r,_,_,_,_,mu',mv',_⟩ := m
  have eq := (recUnique h i hg mu' mu).trans (recUnique h i hg mv mv')
  simp at eq

/-- Full cliques contain exactly one token per leaf. -/
theorem FullClique.unique_leaf {K : Set (Token ι)} (k : FullClique g F c K)
    (h : FGood t) (ha : t.Atomic) (i : Function.Injective f)
    (hz : t.concl z = some A) (hg : lax t f z = some g) (leaf : F.LeafPath l) :
    ∃! u, u ∈ K ∧ (u,c ++ l) ∈ g.vertices := by
  obtain ⟨u,hu,mu⟩ := k.1 l leaf
  refine ⟨u,⟨hu,mu⟩,?_⟩
  rintro v ⟨hv,mv⟩
  by_contra n
  have a := traced h ha i hz hg
  rcases k.2.2 v hv u hu n with m|m
  · exact (a.edge m).ne_path h i hg mv mu
  · exact (a.edge m).ne_path h i hg mu mv

/-! ## All members of a full clique have one and the same creator -/

variable {K : Set (Token ι)}

theorem Traced.clique (a : Traced t f d A g)
    (sub : A.sub c = some F) (pureF : F.PureConj) (k : FullClique g F c K) :
    ∃ e G, Introduces t f e true F G ∧ FullClique G F [] K ∧
      ∀ u ∈ K, (d u)[c.length]? = some e := by
  induction a generalizing c with
  | empty =>
    obtain ⟨_,_,_,_,m⟩ := k.nonempty
    simp [Graph.empty] at m
  | point =>
    obtain ⟨_,_,l,hl,m⟩ := k.nonempty
    simp [Graph.point,pureF.leaf_ne_nil hl] at m
  | merge _ _ cl cr sep il ir =>
    exact (clique_merge k cl cr sep).elim (il sub) (ir sub)
  | @fork _ b A B _ _ _ _ e _ _ cl cr sep rule left right il ir =>
    cases c with
    | nil =>
      have eq : parentFm b A B = F := by
        cases b <;> exact Option.some.inj sub
      subst F
      cases b
      · exact absurd rfl pureF.ne_disj
      refine ⟨e,_,rule,k,?_⟩
      intro u hu
      obtain ⟨_,_,m⟩ := k.2.1 u hu
      have su := mem_support.mpr ⟨_,m⟩
      rw [support_fork] at su
      rcases Multiset.mem_add.mp su with m|m
      · rw [left u m]; rfl
      · rw [right u m]; rfl
    | cons bit c =>
      have kk := clique_fork b bit k cl cr sep
      cases bit
      · rw [parent_sub_left] at sub
        obtain ⟨e',G,tag,k',same⟩ := il sub kk
        refine ⟨e',G,tag,k',?_⟩
        intro u hu
        obtain ⟨_,_,m⟩ := kk.2.1 u hu
        rw [left u (mem_support.mpr ⟨_,m⟩), List.length_cons,List.getElem?_cons_succ]
        exact same u hu
      · rw [parent_sub_right] at sub
        obtain ⟨e',G,tag,k',same⟩ := ir sub kk
        refine ⟨e',G,tag,k',?_⟩
        intro u hu
        obtain ⟨_,_,m⟩ := kk.2.1 u hu
        rw [right u (mem_support.mpr ⟨_,m⟩), List.length_cons,List.getElem?_cons_succ]
        exact same u hu

/-- Lemma O. One inference at the prescribed depth carries the whole clique
in the original names, including all edges. -/
theorem lemmaO_ilax (h : FGood t) (ha : t.Atomic) {g : Graph t.Wire}
    (hz : t.concl z = some A) (hg : Ilax t z = some g)
    (sub : A.sub c = some F) (pureF : F.PureConj) {K : Set (Token t.Wire)}
    (k : FullClique g F c K) :
    ∃ e G, Introduces t id e true F G ∧ FullClique G F [] K ∧
      ∀ u ∈ K, (trail t id u)[c.length]? = some e :=
  (traced h ha Function.injective_id hz hg).clique sub pureF k

/-- Lemma Λ for the actual wire type and hub of the proof. -/
theorem lemmaΛ_ilax (h : FGood t) {g : Graph t.Wire} {K : Set (Token t.Wire)}
    (hz : t.concl z = some A) (hg : Ilax t z = some g) (hs : A.sub c = some F)
    (anc : ∀ (c₁ : Path) (b : Bool) (c₂ : Path), c₁ ++ b :: c₂ = c →
      ∃ D E, A.sub c₁ = some (.disj D E))
    (k : FullClique g F c K)
    (partner : ∀ u ∈ K, ∃ z' n b g', t.concl z' = some (.lit n b) ∧ Ilax t z' = some g' ∧
      (u.1, !u.2) ∈ g'.support) :
    ∀ u ∈ K, u.1 ∈ Hub t.concl (Ilax t) ∅ :=
  lemmaΛ h Function.injective_id hz hg hs anc k partner

/-! ## Recovering an intrinsic clique in the subtree before any wire naming -/

/-- Reflect a clique through an injective renaming. In particular, its
edges were all present on the wires of the smaller derivation. -/
theorem FullClique.pullback {j : κ → ι} {G : Graph κ}
    (k : FullClique (Graph.rename j G) F c K) (i : Function.Injective j) :
    ∃ K₀, FullClique G F c K₀ ∧ Prod.map j id '' K₀ = K := by
  let a : Token κ → Token ι := Prod.map j id
  have inj : Function.Injective a := by
    rintro ⟨x,b⟩ ⟨y,d⟩ h
    obtain ⟨m,n⟩ := Prod.mk.inj h
    exact Prod.ext (i m) n
  have vert {w : Token ι} {p : Path} (m : (w,p) ∈ (Graph.rename j G).vertices) :
      ∃ u, a u = w ∧ (u,p) ∈ G.vertices := by
    obtain ⟨⟨u,l⟩,h,e⟩ := Multiset.mem_map.mp m
    obtain ⟨eu,el⟩ := Prod.mk.inj e
    exact ⟨u,eu,(show l = p from el) ▸ h⟩
  have edge {u v : Token κ} (m : (a u,a v) ∈ (Graph.rename j G).edges) :
      (u,v) ∈ G.edges := by
    obtain ⟨⟨u',v'⟩,h,e⟩ := Multiset.mem_map.mp m
    obtain ⟨eu,ev⟩ := Prod.mk.inj e
    rw [← inj eu,← inj ev]
    exact h
  refine ⟨a ⁻¹' K,⟨?_,?_,?_⟩,Set.Subset.antisymm (Set.image_preimage_subset a K) ?_⟩
  · intro l leaf
    obtain ⟨u,hu,m⟩ := k.1 l leaf
    obtain ⟨w,rfl,mw⟩ := vert m
    exact ⟨w,hu,mw⟩
  · intro u hu
    obtain ⟨l,leaf,m⟩ := k.2.1 (a u) hu
    obtain ⟨w,e,mw⟩ := vert m
    exact ⟨l,leaf,inj e ▸ mw⟩
  · intro u hu v hv n
    exact Or.imp edge edge (k.2.2 (a u) hu (a v) hv (mt (@inj u v) n))
  · intro u hu
    obtain ⟨_,_,m⟩ := k.2.1 u hu
    obtain ⟨w,rfl,_⟩ := vert m
    exact ⟨w,hu,rfl⟩

/-- The literal `Ilax` conclusion of Lemma O, with the exact inclusion
of its wires into the surrounding proof. -/
theorem lemmaO_subproof (h : FGood t) (ha : t.Atomic) {g : Graph t.Wire}
    (hz : t.concl z = some A) (hg : Ilax t z = some g)
    (sub : A.sub c = some F) (pureF : F.PureConj) {K : Set (Token t.Wire)}
    (k : FullClique g F c K) :
    ∃ (C : Context) (y : Addr) (p q : FPT) (eq : t = C.plug (.and y p q)), ∃ G K₀,
      (FPT.and y p q).concl y = some F ∧ Ilax (.and y p q) y = some G ∧
      FullClique G F [] K₀ ∧
      Prod.map (C.holeLab (p := .and y p q) (eq ▸ (id : t.Wire → t.Wire) : (C.plug (.and y p q)).Wire → t.Wire))
        id '' K₀ = K := by
  obtain ⟨⟨a,j,y⟩,G,⟨n,r,m,b⟩,k',_⟩ := lemmaO_ilax h ha hz hg sub pureF k
  change Nested t id a j at n
  change ∃ p q, a = .and y p q at r
  change lax a j y = some G at b
  have i := n.injective Function.injective_id
  have maps : (Ilax a y).map (Graph.rename j) = some G :=
    (lax_comp a id j y).symm.trans b
  obtain ⟨G₀,g₀,rfl⟩ := Option.map_eq_some_iff.mp maps
  obtain ⟨K₀,k₀,e⟩ := k'.pullback i
  obtain ⟨p,q,rfl⟩ := r
  obtain ⟨C,eq,rfl⟩ := n
  exact ⟨C,y,p,q,eq,G₀,K₀,m,g₀,k₀,e⟩

end PWS.LKStar.Weak.Full
