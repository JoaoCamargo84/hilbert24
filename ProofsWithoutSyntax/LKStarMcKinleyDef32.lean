import ProofsWithoutSyntax.LKStarMcKinleyPaths
import ProofsWithoutSyntax.LKStarMcKinleyCorrect
import ProofsWithoutSyntax.LKStarMcKinleyNets

/-!
# McKinley's Definition 32

A subnet in his sense is a substructure that contains every switching path between two of
its roots. On AC-correct forests this is the condition Subnet used for the
contraction and weakening steps.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.McKinley

open PWS.LKStar.Formula PWS.LKStar.Image PWS.LKStar.Graph
open Perm (Val)

variable {ι : Type} {l : List (Val ι)} {S : Set ι} {G : Set (Node ι)}

/-- Definition 31: closed under successors and axiom links. A default part has no node
here, so it is never missing. -/
structure Substructure (l : List (Val ι)) (G : Set (Node ι)) : Prop where
  down : ∀ {m n}, Arc l m n → m ∈ G → n ∈ G
  wire : ∀ {u m n}, IsLeaf l u m → IsLeaf l (Ports.flip u) n → m ∈ G → n ∈ G

/-- A node of G without a predecessor in G. -/
def IsRoot (l : List (Val ι)) (G : Set (Node ι)) (n : Node ι) : Prop :=
  n ∈ G ∧ ∀ m, Arc l m n → m ∉ G

/-- Definition 32. Every switching path between two roots of the substructure lies in it. -/
structure Def32 (l : List (Val ι)) (G : Set (Node ι)) : Prop where
  sub : Substructure l G
  paths : ∀ σ, Switching l σ → ∀ X Y, IsRoot l G X → IsRoot l G Y →
    ∀ p : (switchGraph l σ).Walk X Y, p.IsPath → ∀ n ∈ p.support, n ∈ G

/-- The wires of a set of nodes. -/
def wiresOf (l : List (Val ι)) (G : Set (Node ι)) : Set ι := {i | ∃ s n, IsLeaf l (i,s) n ∧ n ∈ G}

/-- The nodes all of whose wires are in S. -/
def nodesOf (l : List (Val ι)) (S : Set ι) : Set (Node ι) :=
  {n | (∃ m, Arc l m n ∨ Arc l n m) ∧ Within S n.toks}

/-! ## Tensor nodes and arms -/

lemma Convex.map {N T N' T' : Type} {S : N → T → T → Prop} {S' : N' → T' → T' → Prop}
    {w : T → T} {w' : T' → T'} {I : T → Prop} {I' : T' → Prop} {part : N → Prop} {part' : N' → Prop}
    (f : N → N') (ρ : T → T') (h : Convex S' w' I' part')
    (sep : ∀ {n a b}, S n a b → S' (f n) (ρ a) (ρ b))
    (inj : ∀ {n a b m x y}, S n a b → S m x y → f n = f m → n = m)
    (hp : ∀ {n a b}, S n a b → part' (f n) → part n)
    (hi : ∀ {n a b}, S n a b → (I a ↔ I' (ρ a)) ∧ (I b ↔ I' (ρ b)))
    (hw : ∀ {n a b}, S n a b → ρ (w b) = w' (ρ b)) : Convex S w I part := by
  rintro l g c o ⟨e,he,ie⟩ ⟨z,hz,iz⟩
  refine h (l.map fun e => ⟨f e.at_,ρ e.a,ρ e.b⟩) ⟨?_,?_⟩ ?_ ?_ ⟨_,by rw [List.head?_map,he]; rfl,?_⟩
    ⟨_,by rw [List.getLast?_map,hz]; rfl,?_⟩
  · intro _ m
    obtain ⟨e,m₁,rfl⟩ := List.mem_map.mp m
    exact sep (g.1 e m₁)
  · rw [List.map_map]
    refine List.Nodup.map_on (fun e m k n q => ?_) (List.Nodup.of_map _ g.2)
    exact List.inj_on_of_nodup_map g.2 m n (inj (g.1 e m) (g.1 k n) q)
  · rw [List.isChain_map]
    refine c.imp_of_mem_imp ?_
    intro a b ma _ h
    refine ⟨?_,fun k => h.2 ((hi (g.1 a ma)).2.mpr k)⟩
    change w' (ρ a.b) = ρ b.a
    rw [← hw (g.1 a ma),h.1]
  · intro _ m
    obtain ⟨e,m₁,rfl⟩ := List.mem_map.mp m
    exact fun k => o e m₁ (hp (g.1 e m₁) k)
  · exact (hi (g.1 e (List.mem_of_mem_head? he))).1.mp ie
  · exact (hi (g.1 z (List.mem_of_mem_getLast? hz))).2.mp iz

lemma arms_occur {P : Arm ι} : ∀ (A : Formula) (p : Path) (t : Tree ι A), Occurs l ⟨A,p,t⟩ →
    Arms A t P → ∃ (A B : Formula) (p : Path) (s : Tree ι (conj A B)) (w : Tree ι A × Tree ι B),
      Occurs l ⟨conj A B,p,s⟩ ∧ w ∈ Expansion.terms s ∧ P = (supp A w.1,supp B w.2) := by
  intro A
  induction A with
  | lit => intro _ _ _ a; exact a.elim
  | conj A B ih ik =>
    rintro p t h ⟨w,m,e|a|a⟩
    · exact ⟨A,B,p,t,w,h,m,e⟩
    · exact ih _ _ (h.under (.first m)) a
    · exact ik _ _ (h.under (.second m)) a
  | disj A B ih ik =>
    rintro p (s|s|⟨s,s'⟩) h a
    · exact ih _ _ (h.under .left) a
    · exact ik _ _ (h.under .right) a
    · rcases a with a|a
      · exact ih _ _ (h.under .both₀) a
      · exact ik _ _ (h.under .both₁) a

lemma occur_tens {P : Arm ι} {x : Place ι} (h : Occurs l x) : Arms x.A x.t P → Tens l P := by
  induction h with
  | root m => exact fun a => ⟨_,m,a⟩
  | under _ q ih =>
    intro a
    apply ih
    cases q with
    | first m => exact ⟨_,m,.inr (.inl a)⟩
    | second m => exact ⟨_,m,.inr (.inr a)⟩
    | left | right => exact a
    | both₀ => exact .inl a
    | both₁ => exact .inr a

/-- The node n is the tensor with the arms P. -/
def Matches (l : List (Val ι)) (n : Node ι) (P : Arm ι) : Prop :=
  Tens l P ∧ n.toks = P.1 + P.2 ∧ n.wit = true ∧ (∃ x, Arc l n x) ∧
    ∀ u v, (∃ x y, x ≠ y ∧ Arc l n x ∧ Arc l n y ∧ u ∈ x.toks ∧ v ∈ y.toks) ↔
      (u ∈ P.1 ∧ v ∈ P.2 ∨ u ∈ P.2 ∧ v ∈ P.1)

lemma matches_of (d : (bag l).Nodup) {A B : Formula} {p : Path} {s : Tree ι (conj A B)}
    {w : Tree ι A × Tree ι B} (h : Occurs l ⟨conj A B,p,s⟩) (m : w ∈ Expansion.terms s) :
    Matches l ⟨p,true,(witnessGraph A B w).support⟩ (supp A w.1,supp B w.2) := by
  have a₁ := Arc.under h (.first m)
  have a₂ := Arc.under h (.second m)
  have ne : Place.node ⟨A,p ++ [false],w.1⟩ ≠ Place.node ⟨B,p ++ [true],w.2⟩ := by
    intro e
    simpa [Place.node] using congrArg Node.site e
  refine ⟨occur_tens h ⟨w,m,.inl rfl⟩,Graph.support_fork _ _ _,rfl,⟨_,a₁⟩,fun u v => ⟨?_,?_⟩⟩
  · rintro ⟨x,y,n,a,b,hu,hv⟩
    obtain ⟨A',B',p',s',w',h',m',e,all⟩ := a₁.kids d rfl
    -- the two known successors are the only ones
    have z₁ := all _ a₁
    have z₂ := all _ a₂
    have kids {z} (c : Arc l ⟨p,true,(witnessGraph A B w).support⟩ z) : z = Place.node ⟨A,p ++ [false],w.1⟩ ∨
        z = Place.node ⟨B,p ++ [true],w.2⟩ := by
      rcases all z c with r|r <;> rcases z₁ with q|q <;> rcases z₂ with q'|q'
      · exact (ne (q.trans q'.symm)).elim
      · exact .inl (r.trans q.symm)
      · exact .inr (r.trans q'.symm)
      · exact (ne (q.trans q'.symm)).elim
      · exact (ne (q.trans q'.symm)).elim
      · exact .inr (r.trans q'.symm)
      · exact .inl (r.trans q.symm)
      · exact (ne (q.trans q'.symm)).elim
    rcases kids a with rfl|rfl <;> rcases kids b with rfl|rfl
    · exact (n rfl).elim
    · exact .inl ⟨hu,hv⟩
    · exact .inr ⟨hu,hv⟩
    · exact (n rfl).elim
  · rintro (⟨a,b⟩|⟨a,b⟩)
    · exact ⟨_,_,ne,a₁,a₂,a,b⟩
    · exact ⟨_,_,ne.symm,a₂,a₁,a,b⟩

lemma node_arm (d : (bag l).Nodup) {n x : Node ι} (t : n.wit = true) (a : Arc l n x) :
    ∃ P, Matches l n P := by
  obtain ⟨A,B,p,s,w,h,m,rfl,-⟩ := a.kids d t
  exact ⟨_,matches_of d h m⟩

lemma arm_node (d : (bag l).Nodup) {P : Arm ι} (h : Tens l P) : ∃ n, Matches l n P := by
  obtain ⟨v,m,a⟩ := h
  obtain ⟨A,B,p,s,w,h,m,rfl⟩ := arms_occur v.1 [] v.2 (.root m) a
  exact ⟨_,matches_of d h m⟩

lemma sep_iff (d : (bag l).Nodup) (p : Paired l) {n : Node ι} {P : Arm ι} (h : Matches l n P)
    {u v : {u // u ∈ bag l}} : (shape d p).Sep n u v ↔ Side l P u.1 v.1 := by
  refine Iff.trans ?_ ((h.2.2.2.2 u.1 v.1).trans ⟨fun k => ⟨h.1,k⟩,fun k => k.2⟩)
  constructor
  · rintro ⟨_,x,y,ne,a,b,hu,hv⟩
    exact ⟨x,y,ne,a,b,(a.below d (shape_leaf d p u)).mp hu,(b.below d (shape_leaf d p v)).mp hv⟩
  · rintro ⟨x,y,ne,a,b,hu,hv⟩
    exact ⟨h.2.2.1,x,y,ne,a,b,(a.below d (shape_leaf d p u)).mpr hu,
      (b.below d (shape_leaf d p v)).mpr hv⟩

/-- Two tensors that separate the same two leaves are equal. -/
lemma same_tensor {N T : Type} {S : N → T → T → Prop} {w : T → T} (o : Sides S w) {n m : N} {a b : T}
    (h : S n a b) (k : S m a b) : n = m := by
  by_contra ne
  rcases o.nest ne h k with p|p <;> exact o.two p p p

/-! ## The comparison -/

lemma Substructure.part (d : (bag l).Nodup) (p : Paired l) (h : Substructure l G) :
    (shape d p).Part G :=
  ⟨h.down,fun {u} => h.wire (shape_leaf d p u) (shape_leaf d p ((shape d p).w u))⟩

lemma inside_shape (d : (bag l).Nodup) (pr : Paired l) : (shape d pr).Inside G ↔
    ∀ σ, Switching l σ → ∀ X Y, IsRoot l G X → IsRoot l G Y →
      ∀ p : (switchGraph l σ).Walk X Y, p.IsPath → ∀ n ∈ p.support, n ∈ G := by
  refine forall_congr' fun σ => imp_congr ?_ (by rw [shape_graph]; exact Iff.rfl)
  exact ⟨fun h m n t a => h (by change ¬ m.wit = true; simp [t]) a,
    fun h m n t a => h (Bool.eq_false_iff.mpr t) a⟩

lemma mem_wiresOf (d : (bag l).Nodup) (p : Paired l) (h : Substructure l G) {u : Token ι} {n : Node ι}
    (i : IsLeaf l u n) : u.1 ∈ wiresOf l G ↔ n ∈ G := by
  constructor
  · rintro ⟨s,m,k,g⟩
    rcases Ports.same_pair (u.1,s) u rfl with e|e
    · rw [e] at k; exact i.unique d k ▸ g
    · refine h.wire k ?_ g
      rw [e,Ports.flip_flip]; exact i
  · exact fun g => ⟨u.2,n,i,g⟩

/-- Definition 32 for a substructure G: its wires form a subnet, and G contains every tensor
all of whose wires it contains. -/
theorem def32_iff (d : (bag l).Nodup) (p : Paired l) (c : ACCorrect l) (h : Substructure l G) :
    Def32 l G ↔ Subnet (wiresOf l G) l ∧
      ∀ n x, n.wit = true → Arc l n x → Within (wiresOf l G) n.toks → n ∈ G := by
  have P := h.part d p
  have co := (shape_correct d p).mpr c
  have o := (shape d p).sides
  have o' := sides d
  have eq : Def32 l G ↔ Convex (shape d p).Sep (shape d p).w (fun u => (shape d p).leaf u ∈ G)
      (· ∈ G) := by
    rw [← Shape.inside_iff co P,inside_shape]
    exact ⟨fun k => k.paths,fun k => ⟨h,k⟩⟩
  have lf (u : {u // u ∈ bag l}) : (shape d p).leaf u ∈ G ↔ u.1.1 ∈ wiresOf l G :=
    (mem_wiresOf d p h (shape_leaf d p u)).symm
  -- the wires of a node of G
  have inner {n : Node ι} {Q : Arm ι} (m : Matches l n Q) (g : n ∈ G) :
      Within (wiresOf l G) (Q.1 + Q.2) := by
    obtain ⟨⟨u₀,h₀⟩,⟨v₀,k₀⟩⟩ : (∃ u, u ∈ Q.1) ∧ ∃ v, v ∈ Q.2 := by
      obtain ⟨_,_,a⟩ := m.1; exact a.ne
    intro u hu
    have ub := Multiset.mem_of_le m.1.le hu
    have : ∃ x, Arc l n x ∧ u ∈ x.toks := by
      rcases Multiset.mem_add.mp hu with k|k
      · obtain ⟨x,y,_,a,_,b,_⟩ := (m.2.2.2.2 u v₀).mpr (.inl ⟨k,k₀⟩); exact ⟨x,a,b⟩
      · obtain ⟨x,y,_,a,_,b,_⟩ := (m.2.2.2.2 u u₀).mpr (.inr ⟨k,h₀⟩); exact ⟨x,a,b⟩
    obtain ⟨x,a,b⟩ := this
    have := (a.below d (shape_leaf d p ⟨u,ub⟩)).mpr b
    exact (lf ⟨u,ub⟩).mp (P.below this (h.down a g))
  constructor
  · intro k
    have k := eq.mp k
    constructor
    · by_cases ne : ∃ u, u ∈ bag l
      swap
      · rintro q g - - ⟨e,he,-⟩
        obtain ⟨t,s⟩ := g.1 e (List.mem_of_mem_head? he)
        exact fun _ => ne ⟨e.a,Multiset.mem_of_le t.le (Multiset.mem_add.mpr (s.imp And.left And.left))⟩
      obtain ⟨u₀,h₀⟩ := ne
      let f : Arm ι → Node ι := fun Q => if t : Tens l Q then (arm_node d t).choose else ⟨[],true,0⟩
      have hf {Q} (t : Tens l Q) : Matches l (f Q) Q := by
        simp only [f,dite_eq_left t]; exact (arm_node d t).choose_spec
      let ρ : Token ι → {u // u ∈ bag l} := fun u => if m : u ∈ bag l then ⟨u,m⟩ else ⟨u₀,h₀⟩
      have hρ {u} (m : u ∈ bag l) : (ρ u).1 = u := by simp only [ρ,dite_eq_left m]
      have mem {Q a b} (s : Side l Q a b) : a ∈ bag l ∧ b ∈ bag l :=
        link_bag (link_iff_side.mpr ⟨Q,s⟩)
      refine Convex.map f ρ k ?_ ?_ ?_ ?_ ?_
      · intro Q a b s
        rw [sep_iff d p (hf s.1),hρ (mem s).1,hρ (mem s).2]; exact s
      · intro Q a b Q' x y s s' e
        have m := hf s.1
        have m' := hf s'.1
        rw [← e] at m'
        refine same_tensor o' s ⟨s'.1,?_⟩
        exact (m'.2.2.2.2 a b).mp ((m.2.2.2.2 a b).mpr s.2)
      · exact fun s g => inner (hf s.1) g
      · intro Q a b s
        simp only [lf,hρ (mem s).1,hρ (mem s).2,and_self]
      · intro Q a b s
        apply Subtype.ext
        rw [hρ (p _ (mem s).2)]
        change _ = Ports.flip (ρ b).1
        rw [hρ (mem s).2]
    · intro n x t a w
      by_contra g
      obtain ⟨Q,m⟩ := node_arm d t a
      obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ : (∃ u, u ∈ Q.1) ∧ ∃ v, v ∈ Q.2 := by
        obtain ⟨_,_,a⟩ := m.1; exact a.ne
      have mu : u ∈ Q.1 + Q.2 := Multiset.mem_add.mpr (.inl hu)
      have mv : v ∈ Q.1 + Q.2 := Multiset.mem_add.mpr (.inr hv)
      let u' : {u // u ∈ bag l} := ⟨u,Multiset.mem_of_le m.1.le mu⟩
      let v' : {u // u ∈ bag l} := ⟨v,Multiset.mem_of_le m.1.le mv⟩
      refine k [⟨n,u',v'⟩] ⟨?_,by simp⟩ (List.isChain_singleton _) ?_
        ⟨_,rfl,(lf u').mpr (w u (m.2.1 ▸ mu))⟩ ⟨_,rfl,(lf v').mpr (w v (m.2.1 ▸ mv))⟩
      · intro e i
        obtain rfl := List.mem_singleton.mp i
        exact (sep_iff d p m).mpr ⟨m.1,.inl ⟨hu,hv⟩⟩
      · intro e i
        obtain rfl := List.mem_singleton.mp i
        exact g
  · rintro ⟨k,full⟩
    refine eq.mpr ?_
    have ma {n} (h : ∃ u v, (shape d p).Sep n u v) : ∃ P, Matches l n P := by
      obtain ⟨u,v,t,x,_,_,a,_⟩ := h
      exact node_arm d t a
    let f : Node ι → Arm ι := fun n => if t : ∃ u v, (shape d p).Sep n u v then (ma t).choose else (0,0)
    have hf {n u v} (t : (shape d p).Sep n u v) : Matches l n (f n) := by
      have t : ∃ u v, (shape d p).Sep n u v := ⟨u,v,t⟩
      simp only [f,dite_eq_left t]; exact (ma t).choose_spec
    refine Convex.map f Subtype.val k ?_ ?_ ?_ ?_ ?_
    · exact fun s => (sep_iff d p (hf s)).mp s
    · intro n a b m x y s s' e
      refine same_tensor o s ((sep_iff d p (hf s')).mpr ?_)
      rw [← e]; exact (sep_iff d p (hf s)).mp s
    · intro n a b s w
      have m := hf s
      obtain ⟨x,a⟩ := m.2.2.2.1
      exact full n x m.2.2.1 a (by rw [m.2.1]; exact w)
    · exact fun _ => ⟨lf _,lf _⟩
    · exact fun _ => rfl

lemma leaf_toks {u : Token ι} {n : Node ι} (h : IsLeaf l u n) : n.toks = {u} := h.toks

lemma nodesOf_sub (S : Set ι) : Substructure l (nodesOf l S) where
  down := fun {m n} a g => ⟨⟨m,.inl a⟩,fun u h => g.2 u (Multiset.mem_of_le a.le.1 h)⟩
  wire := fun {u m n} h k g => by
    refine ⟨k.hung.imp fun _ => .inl,fun v m => ?_⟩
    rw [leaf_toks k,Multiset.mem_singleton] at m
    rw [m]
    exact g.2 u (by rw [leaf_toks h]; exact Multiset.mem_singleton_self u)

lemma wiresOf_nodesOf {u : Token ι} (m : u ∈ bag l) (d : (bag l).Nodup) (p : Paired l) :
    u.1 ∈ wiresOf l (nodesOf l S) ↔ u.1 ∈ S := by
  obtain ⟨n,i⟩ := exists_leaf m
  rw [mem_wiresOf d p (nodesOf_sub S) i]
  constructor
  · exact fun g => g.2 u (by rw [leaf_toks i]; exact Multiset.mem_singleton_self u)
  · refine fun h => ⟨i.hung.imp fun _ => .inl,fun v m => ?_⟩
    rw [leaf_toks i,Multiset.mem_singleton] at m
    rw [m]; exact h

/-- A set of wires is a subnet iff the nodes on it are a subnet in McKinley's sense. -/
theorem subnet_iff_def32 (d : (bag l).Nodup) (p : Paired l) (c : ACCorrect l) (S : Set ι) :
    Subnet S l ↔ Def32 l (nodesOf l S) := by
  have w {u} (m : u ∈ bag l) := wiresOf_nodesOf (S:=S) m d p
  have mem {Q a b} (s : Side l Q a b) : a ∈ bag l ∧ b ∈ bag l := link_bag (link_iff_side.mpr ⟨Q,s⟩)
  have wt {Q : Arm ι} (t : Tens l Q) : Within (wiresOf l (nodesOf l S)) (Q.1 + Q.2) ↔
      Within S (Q.1 + Q.2) :=
    forall₂_congr fun u m => w (Multiset.mem_of_le t.le m)
  have e : Subnet S l ↔ Subnet (wiresOf l (nodesOf l S)) l := by
    constructor <;> intro k
    · exact Convex.map id id k (fun s => s) (fun _ _ e => e) (fun s h => (wt s.1).mpr h)
        (fun s => ⟨w (mem s).1,w (mem s).2⟩) fun _ => rfl
    · exact Convex.map id id k (fun s => s) (fun _ _ e => e) (fun s h => (wt s.1).mp h)
        (fun s => ⟨(w (mem s).1).symm,(w (mem s).2).symm⟩) fun _ => rfl
  rw [def32_iff d p c (nodesOf_sub S),e]
  refine (and_iff_left_of_imp fun _ n x _ a h => ⟨⟨x,.inr a⟩,fun u m => ?_⟩).symm
  exact (w (Multiset.mem_of_le a.le.2.1 m)).mp (h u m)

/-- The same for the nets of an expansion proof. -/
theorem subnet_iff_def32' {Γ : Seq} {n : Net ι Γ} {name : ι → ℕ} (h : Annotated name n)
    (c : IsExpansionNet n) (S : Set ι) :
    Subnet S (vals n) ↔ Def32 (vals n) (nodesOf (vals n) S) :=
  subnet_iff_def32 h.distinct (fun _ _ => h.all _) ((theorem49 h).mp c) S

end PWS.LKStar.McKinley
