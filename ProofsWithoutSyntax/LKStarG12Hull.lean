import ProofsWithoutSyntax.LKStarG12Kingdom
import ProofsWithoutSyntax.LKStarG12Statements

/-!
# a8 · McKinley's Proposition 48

`hull x` is the largest closed set that has x as a root and that is reached from x inside itself. Every
switching path between two of its nodes stays in it (`convex`). So it is closed under the rules of
Definition 43, and `fills` shows that these rules generate it.
-/

namespace PWS.LKStar.McKinley.Shape

open Relation

variable {V T : Type} {X : Shape V T} {G H B Q s : Set V} {a b c g m n t x y z : V} {k : Bool}
  {σ : V → V}

lemma Run.child (h : Run X a b s true) : ∃ c ∈ s, X.arc b c := by
  cases h with
  | step h e f =>
    cases e with
    | up e => exact ⟨_,.inr h.mem_end,e⟩

/-- G is closed, x is a root, and G is reached from x. -/
structure Fine (X : Shape V T) (x : V) (G : Set V) : Prop where
  part : X.Part G
  root : X.Root G x
  reach : ∀ y ∈ G, X.Reach G x y

/-- The union of these sets. -/
def hull (X : Shape V T) (x : V) : Set V := {y | ∃ G, X.Fine x G ∧ y ∈ G}

/-- The other ends of the wires can be added. -/
lemma close (hx : x ∈ B) (d : ∀ {m n}, X.arc m n → m ∈ B → n ∈ B) (r : ∀ y ∈ B, X.Reach B x y)
    (o : ∀ m, X.arc m x → m ∉ B) :
    X.Fine x (B ∪ {v | ∃ u, X.leaf u ∈ B ∧ v = X.leaf (X.w u)}) := by
  refine ⟨⟨?_,?_⟩,⟨.inl hx,?_⟩,?_⟩
  · rintro m n e (h|⟨u,_,rfl⟩)
    · exact .inl (d e h)
    · exact (X.stop e).elim
  · rintro u (h|⟨v,h,e⟩)
    · exact .inr ⟨u,h,rfl⟩
    · obtain rfl := X.inj e
      exact .inl (by rwa [X.invol])
  · rintro m e (h|⟨u,_,rfl⟩)
    · exact o m e h
    · exact X.stop e
  · rintro y (h|⟨u,h,rfl⟩)
    · exact (r y h).mono Set.subset_union_left
    · obtain ⟨s,k,q,i⟩ := r _ h
      by_cases f : X.leaf (X.w u) ∈ s
      · exact (r _ (i f)).mono Set.subset_union_left
      · refine ⟨_,false,.step q (.link u rfl rfl) f,?_⟩
        rintro z (rfl|m)
        · exact .inr ⟨u,h,rfl⟩
        · exact .inl (i m)

lemma fine_hull (X : Shape V T) (x : V) : X.Fine x (X.hull x) := by
  have base : ∃ G, X.Fine x G := by
    refine ⟨_,close (B:={z | X.Below x z}) .refl (fun e h => h.tail e) ?_ fun m e h => ?_⟩
    · intro y h
      suffices ∃ s, Run X x y s false ∧ ∀ v ∈ s, X.Below x v ∧ X.Below v y by
        obtain ⟨s,q,o⟩ := this
        exact ⟨s,_,q,fun z m => (o z m).1⟩
      induction h with
      | refl => exact ⟨_,.start,by rintro v rfl; exact ⟨.refl,.refl⟩⟩
      | @tail y z h e ih =>
        obtain ⟨s,q,o⟩ := ih
        refine ⟨_,.step q (.down e (.inr rfl)) fun f => ?_,?_⟩
        · have := below_depth (o z f).2
          have := X.deep e; omega
        · rintro v (rfl|m)
          · exact ⟨h.tail e,.refl⟩
          · exact ⟨(o v m).1,(o v m).2.tail e⟩
    · have := below_depth h
      have := X.deep e; omega
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · rintro m n e ⟨G,h,i⟩; exact ⟨G,h,h.part.down e i⟩
  · rintro u ⟨G,h,i⟩; exact ⟨G,h,h.part.wire i⟩
  · obtain ⟨G,h⟩ := base; exact ⟨G,h,h.root.1⟩
  · rintro m e ⟨G,h,i⟩; exact h.root.2 m e i
  · rintro y ⟨G,h,i⟩; exact (h.reach y i).mono fun z m => ⟨G,h,m⟩

/-- A run to t whose next step may go down, with a node that is neither x nor above x. -/
def Good' (X : Shape V T) (x : V) (B : Set V) (t : V) (s : Set V) : Prop :=
  ∃ k, Run X x t s k ∧ (X.tens t ∨ k = false) ∧ s ⊆ X.hull x ∪ B ∧
    ∃ v ∈ s, v ≠ x ∧ ¬ X.arc v x

/-- Nodes that can be reached so belong to the hull. -/
theorem absorb (ok : X.Correct) (h : ∀ t ∈ Q, ∃ s, X.Good' x Q t s) : Q ⊆ X.hull x := by
  have H := fine_hull X x
  let B : Set V := {z | ∃ t ∈ Q, X.Below t z}
  have run {z} (hz : z ∈ B) : z ∈ X.hull x ∨ ∃ s, X.Good' x B z s ∧
      ∀ v ∈ s, v ∈ X.hull x ∨ v ∈ Q ∨ X.Below v z := by
    have start {t} (m : t ∈ Q) : ∃ s, X.Good' x B t s ∧
        ∀ v ∈ s, v ∈ X.hull x ∨ v ∈ Q ∨ X.Below v t := by
      obtain ⟨s,k,q,w,o,v⟩ := h t m
      exact ⟨s,⟨k,q,w,o.trans (Set.union_subset_union_right _ fun z m => ⟨z,m,.refl⟩),v⟩,
        fun v m => (o m).imp_right .inl⟩
    obtain ⟨t,m,b⟩ := hz
    induction b with
    | refl => exact .inr (start m)
    | @tail z z' b e ih =>
      by_cases i : z' ∈ X.hull x
      · exact .inl i
      by_cases j : z' ∈ Q
      · exact .inr (start j)
      rcases ih with ih|⟨s,⟨k,q,w,o,v,hv,nv⟩,p⟩
      · exact (i (H.part.down e ih)).elim
      refine .inr ⟨_,⟨false,.step q (.down e w) fun f => ?_,.inr rfl,?_,v,.inr hv,nv⟩,?_⟩
      · rcases p z' f with f|f|f
        · exact i f
        · exact j f
        · have := below_depth f
          have := X.deep e; omega
      · exact Set.insert_subset (.inr ⟨t,m,b.tail e⟩) o
      · rintro v (rfl|m)
        · exact .inr (.inr .refl)
        · exact (p v m).imp_right (.imp_right fun b => b.tail e)
  have fine := close (X:=X) (x:=x) (B:=X.hull x ∪ B) (.inl H.root.1) (by
      rintro m n e (h|⟨t,m',b⟩)
      · exact .inl (H.part.down e h)
      · exact .inr ⟨t,m',b.tail e⟩) (by
      intro y hy
      by_cases i : y ∈ X.hull x
      · exact (H.reach y i).mono Set.subset_union_left
      rcases run (hy.resolve_left i) with h|⟨s,⟨k,q,_,o,_⟩,_⟩
      · exact (i h).elim
      · exact ⟨s,k,q,o⟩) (by
      intro m e hm
      have i := H.root.2 m e
      rcases run (hm.resolve_left i) with h|⟨s,⟨k,q,w,_,v,hv,n,n'⟩,_⟩
      · exact i h
      · exact q.no_cycle ok e w hv n fun f => n' (f ▸ e))
  exact fun t m => ⟨_,fine,.inl (.inr ⟨t,m,.refl⟩)⟩

/-- A tensor with a successor in the hull belongs to it unless it lies above x. -/
theorem hull_tensor (ok : X.Correct) (hy : y ∈ X.hull x) (w : X.tens n) (e : X.arc n y)
    (o : ¬ X.arc n x) : n ∈ X.hull x := by
  by_contra no
  refine no (absorb (x:=x) ok (Q:={n}) ?_ rfl)
  intro t ht
  rw [show t = n from ht]
  have H := fine_hull X x
  obtain ⟨s,k,q,i⟩ := H.reach y hy
  exact ⟨_,true,.step q (.up e) fun f => no (i f),.inl w,
    Set.insert_subset (.inr rfl) (i.trans Set.subset_union_left),n,.inl rfl,
      fun f => no (f ▸ H.root.1),o⟩

/-- From x through the hull to g, up to m, and along a path outside the hull. -/
lemma outward {q : (X.graph σ).Walk m t} (hq : q.IsPath) (o : ∀ z ∈ q.support, z ∉ X.hull x)
    (hg : g ∈ X.hull x) (e : X.Kept σ m g) : ∃ s k, Run X x t s k ∧
      s ⊆ X.hull x ∪ {z | z ∈ q.support} ∧ m ∈ s ∧
        (k = true → ¬ X.tens t → t = m ∨ σ t ∈ q.support) := by
  obtain ⟨s,k,r,i⟩ := (fine_hull X x).reach g hg
  have hm := o m q.start_mem_support
  have r' : Run X x m (insert m s) true := .step r (.up e.1) fun f => hm (i f)
  obtain ⟨k',r₂,j⟩ := r'.extend hq (by
    rintro z hz n (f|f)
    · exact n f
    · exact o z hz (i f)) fun _ w => .inr (e.2.resolve_left w ▸ r.mem_end)
  refine ⟨_,k',r₂,?_,.inl (.inl rfl),fun a b => (j a b).imp_left And.left⟩
  rintro z ((rfl|f)|f)
  · exact .inr q.start_mem_support
  · exact .inl (i f)
  · exact .inr f

/-- Such a path cannot end above x. -/
lemma not_above (ok : X.Correct) {q : (X.graph σ).Walk m t} (hq : q.IsPath)
    (o : ∀ z ∈ q.support, z ∉ X.hull x) (hg : g ∈ X.hull x) (e : X.Kept σ m g)
    (hy : y ∈ X.hull x) (e' : X.Kept σ t y) (n : g ≠ y) : ¬ X.arc t x := by
  intro a
  have H := fine_hull X x
  by_cases f : t = m
  · subst f
    have w := tens_of_two e e' n
    have key {y} (hy : y ∈ X.hull x) (e : X.arc t y) (ny : y ≠ x) : False := by
      obtain ⟨s,k,r,i⟩ := H.reach y hy
      have ht := o t q.start_mem_support
      exact (Run.step r (.up e) fun f => ht (i f)).no_cycle ok a (.inl w) (d:=y) (.inr r.mem_end) ny
        fun f => ht (f ▸ hy)
    by_cases gx : g = x
    · exact key hy e'.1 fun f => n (gx.trans f.symm)
    · exact key hg e.1 gx
  · obtain ⟨s,k,r,i,hm,j⟩ := outward hq o hg e
    refine r.no_cycle ok a ?_ hm (fun h => o m q.start_mem_support (h ▸ H.root.1)) (Ne.symm f)
    by_contra h
    push Not at h
    rcases j (by simpa using h.2) h.1 with h'|h'
    · exact f h'
    · exact o _ h' (e'.2.resolve_left h.1 ▸ hy)

/-- Switching paths between nodes of the hull stay in it. -/
theorem convex (ok : X.Correct) (cσ : X.Choice σ) (ha : a ∈ X.hull x) (hb : b ∈ X.hull x)
    (p : (X.graph σ).Walk a b) (hp : p.IsPath) : ∀ z ∈ p.support, z ∈ X.hull x := by
  classical
  by_contra no
  push Not at no
  have H := fine_hull X x
  have P := H.part
  obtain ⟨g₁,m,k,g,q,qp,o,h₁,hg,ne,e,f⟩ := excursion p hp ha hb no
  have k₁ : X.Kept σ m g₁ := by
    have := o m q.start_mem_support
    rcases e with e|e|⟨u,rfl,rfl⟩
    · exact (this (P.down e.1 h₁)).elim
    · exact e
    · exact (this (P.wire h₁)).elim
  have k₂ : X.Kept σ k g := by
    have := o k q.end_mem_support
    rcases f with f|f|⟨u,rfl,rfl⟩
    · exact f
    · exact (this (P.down f.1 hg)).elim
    · exact (this (X.invol u ▸ P.wire hg)).elim
  have nk : ¬ X.arc k x := not_above ok qp o h₁ k₁ hg k₂ ne
  have nm : ¬ X.arc m x := not_above ok qp.reverse (by simpa using o) hg k₂ h₁ k₁ ne.symm
  have out {z} (h : z ∈ q.support) : z ≠ x := fun f => o z h (f ▸ H.root.1)
  refine o m q.start_mem_support (absorb ok (Q:={z | z ∈ q.support}) ?_ q.start_mem_support)
  intro t ht
  -- t is reached from both ends, once from above
  let q₁ := q.takeUntil t ht
  let q₂ := (q.dropUntil t ht).reverse
  have i₁ {z} (h : z ∈ q₁.support) : z ∈ q.support := q.support_takeUntil_subset_support ht h
  have i₂ {z} (h : z ∈ q₂.support) : z ∈ q.support := by
    rw [SimpleGraph.Walk.support_reverse,List.mem_reverse] at h
    exact q.support_dropUntil_subset_support ht h
  obtain ⟨s₁,b₁,r₁,j₁,m₁,l₁⟩ := outward (qp.takeUntil ht) (fun z h => o z (i₁ h)) h₁ k₁
  obtain ⟨s₂,b₂,r₂,j₂,m₂,l₂⟩ := outward (qp.dropUntil ht).reverse (fun z h => o z (i₂ h)) hg k₂
  have c₁ (w : X.tens t ∨ b₁ = false) : ∃ s, X.Good' x {z | z ∈ q.support} t s :=
    ⟨s₁,b₁,r₁,w,j₁.trans (Set.union_subset_union_right _ fun z h => i₁ h),m,m₁,
      out q.start_mem_support,nm⟩
  have c₂ (w : X.tens t ∨ b₂ = false) : ∃ s, X.Good' x {z | z ∈ q.support} t s :=
    ⟨s₂,b₂,r₂,w,j₂.trans (Set.union_subset_union_right _ fun z h => i₂ h),k,m₂,
      out q.end_mem_support,nk⟩
  by_cases w : X.tens t
  · exact c₁ (.inl w)
  cases b₁ with
  | false => exact c₁ (.inr rfl)
  | true =>
  cases b₂ with
  | false => exact c₂ (.inr rfl)
  | true =>
  exfalso
  obtain ⟨c,-,ac⟩ := r₁.child
  have arc := cσ w ac
  rcases l₁ rfl w with e₁|e₁
  · subst e₁
    have s := k₁.2.resolve_left w
    rcases l₂ rfl w with e₂|e₂
    · subst e₂; exact ne (s.trans (k₂.2.resolve_left w).symm)
    · exact o _ (i₂ e₂) (s ▸ h₁)
  · rcases l₂ rfl w with e₂|e₂
    · subst e₂; exact o _ (i₁ e₁) (k₂.2.resolve_left w ▸ hg)
    · have nd := qp.support_nodup
      rw [← q.take_spec ht,SimpleGraph.Walk.support_append] at nd
      rw [SimpleGraph.Walk.support_reverse,List.mem_reverse,
        SimpleGraph.Walk.mem_support_iff] at e₂
      rcases e₂ with e₂|e₂
      · exact (X.deep (e₂ ▸ arc)).false
      · exact List.disjoint_of_nodup_append nd e₁ e₂

lemma hull_all (hn : ∀ z, X.arc n z → z ∈ X.hull x) (e : X.arc n y) (w : ¬ X.tens n)
    (o : ¬ X.arc n x) (ok : X.Correct) : n ∈ X.hull x := by
  by_contra no
  have H := fine_hull X x
  obtain ⟨s,k,q,i⟩ := H.reach y (hn y e)
  -- all successors are inside, so nothing new lies below n
  have fine := close (X:=X) (x:=x) (B:=insert n (X.hull x)) (.inr H.root.1) (by
      rintro m z e' (rfl|h)
      · exact .inr (hn z e')
      · exact .inr (H.part.down e' h)) (by
      rintro z (rfl|h)
      · exact ⟨_,true,.step q (.up e) fun f => no (i f),Set.insert_subset_insert i⟩
      · exact (H.reach z h).mono (Set.subset_insert _ _)) (by
      rintro m e' (rfl|h)
      · exact o e'
      · exact H.root.2 m e' h)
  exact no ⟨_,fine,.inl (.inl rfl)⟩

lemma hull_enter (ok : X.Correct) (hy : y ∈ X.hull x) (e : X.arc n y) (w : ¬ X.tens n)
    (cσ : X.Choice σ) (p : (X.graph σ).Walk x n) (hp : p.IsPath)
    (o : ∀ z, X.arc n z → z ∉ p.support) : n ∈ X.hull x := by
  classical
  obtain ⟨k,r,j⟩ := Run.of_walk hp
  have k0 : k = false := by
    by_contra h
    exact o _ (cσ w e) (j (by simpa using h) w)
  subst k0
  obtain ⟨τ,cτ,g⟩ := (Run.step r (.down e (.inr rfl)) (o y e)).walk
  obtain ⟨p',hp',hs⟩ := g τ cτ fun _ _ _ _ => rfl
  exact convex ok cτ (fine_hull X x).root.1 hy p' hp' n ((hs n).mpr (.inr p.end_mem_support))

end PWS.LKStar.McKinley.Shape

namespace PWS.LKStar.G12

open McKinley Perm Image
open McKinley.Shape

variable {ι : Type} {l : List (Val ι)} {x y n : Node ι}

lemma shape_full (d : (bag l).Nodup) (p : Paired l) : (shape d p).Full := by
  intro n y t a
  obtain ⟨A,B,q,s,w,h,m,rfl,-⟩ := Arc.kids d a t
  have a₁ := Arc.under h (.first m)
  have a₂ := Arc.under h (.second m)
  have ne : Place.node ⟨A,q ++ [false],w.1⟩ ≠ Place.node ⟨B,q ++ [true],w.2⟩ := by
    intro e
    simpa [Place.node] using congrArg Node.site e
  by_cases f : Place.node ⟨A,q ++ [false],w.1⟩ = y
  · exact ⟨_,fun g => ne (f.trans g.symm),a₂⟩
  · exact ⟨_,f,a₁⟩

lemma choice_iff (d : (bag l).Nodup) (p : Paired l) {σ : Node ι → Node ι} :
    (shape d p).Choice σ ↔ Switching l σ :=
  ⟨fun h m n t a => h (by change ¬ m.wit = true; simp [t]) a,
    fun h m n t a => h (Bool.eq_false_iff.mpr t) a⟩

lemma leaf_iff (d : (bag l).Nodup) (p : Paired l) {u : Token ι} (i : IsLeaf l u n) :
    (shape d p).leaf ⟨u,i.mem⟩ = n := (shape_leaf d p ⟨u,i.mem⟩).unique d i

/-- Definition 43 gives the hull. -/
theorem contiguous_eq (d : (bag l).Nodup) (p : Paired l) (c : ACCorrect l) :
    {n | Contiguous l x n} = (shape d p).hull x := by
  have ok := (shape_correct d p).mpr c
  have H := fine_hull (shape d p) x
  apply Set.Subset.antisymm
  · intro n h
    induction h with
    | self => exact H.root.1
    | down a _ ih => exact H.part.down a ih
    | @wire u m n a b _ ih =>
      have h₁ : (shape d p).leaf ⟨u,a.mem⟩ ∈ (shape d p).hull x := by
        rw [leaf_iff d p a]; exact ih
      have h₂ := H.part.wire h₁
      have h₃ : (shape d p).leaf ((shape d p).w ⟨u,a.mem⟩) = n := leaf_iff d p b
      rw [h₃] at h₂
      exact h₂
    | tensor t a _ o ih => exact hull_tensor ok ih t a fun e => o x e rfl
    | all t a _ o ih => exact hull_all ih a (by change ¬ _ = true; simp [t]) (fun e => o x e rfl) ok
    | enter t a _ o σ cσ q hq e ih =>
      revert q
      rw [← shape_graph d p]
      intro q hq e
      exact hull_enter ok ih a (by change ¬ _ = true; simp [t]) ((choice_iff d p).mpr cσ) q hq e
  · have S : (shape d p).Setup ((shape d p).hull x) {x} ∅ := by
      refine ⟨((nodes_finite l).insert x).subset ?_,H.part,?_,fun v hv => ⟨x,.inl rfl,H.reach v hv⟩⟩
      · intro v hv
        obtain ⟨s,k,q,_⟩ := H.reach v hv
        cases q with
        | start => exact .inl rfl
        | step q e _ =>
          cases e with
          | down e => exact .inr ⟨_,.inl e⟩
          | up e => exact .inr ⟨_,.inr e⟩
          | link u _ f => subst f; exact .inr (((shape d p).hung _).imp fun _ => .inl)
      · rintro a (rfl|h)
        · exact H.root
        · exact h.elim
    have other {n} (hn : n ∈ (shape d p).hull x) (z) (a : Arc l n z) : z ≠ x := by
      rintro rfl; exact H.root.2 n a hn
    refine fills ok (shape_full d p) S ⟨?_,?_,?_,?_,?_,?_⟩
    · rintro _ rfl; exact .self
    · exact fun _ h e => .down e h
    · exact fun {u} _ h => .wire (shape_leaf d p u) (shape_leaf d p ((shape d p).w u)) h
    · exact fun hn w e h => .tensor w e h (other hn)
    · intro n y hn e h
      by_cases w : n.wit = true
      · exact .tensor w e (h y e) (other hn)
      · exact .all (by simpa using w) e h (other hn)
    · intro n y a s k hn w e h ha q _ o
      obtain rfl : a = x := by simpa using ha
      obtain ⟨σ,cσ,g⟩ := q.walk
      obtain ⟨p',hp,hs⟩ := g σ cσ fun _ _ _ _ => rfl
      have o' : ∀ z, Arc l n z → z ∉ p'.support := fun z e m => o z e ((hs z).mp m)
      revert p'
      rw [shape_graph]
      intro p' hp _ o'
      exact .enter (Bool.eq_false_iff.mpr w) e h (other hn) σ ((choice_iff d p).mp cσ) p' hp o'

/-- a8. McKinley's Proposition 48. -/
theorem a8 : Qa8 := by
  intro ι l x d p c hx
  have ok := (shape_correct d p).mpr c
  have H := fine_hull (shape d p) x
  have eq := contiguous_eq (x:=x) d p c
  constructor
  · refine ⟨⟨contiguous_sub,?_⟩,?_,?_,?_⟩
    · intro σ cσ a b ha hb
      rw [← shape_graph d p,eq]
      rw [eq] at ha hb
      exact fun q hq => convex ok ((choice_iff d p).mpr cσ) ha.1 hb.1 q hq
    · intro n h
      cases (show Contiguous l x n from h) with
      | self => exact hx
      | down a => exact ⟨_,.inl a⟩
      | wire _ b => exact b.hung.imp fun _ => .inl
      | tensor _ a | all _ a | enter _ a => exact ⟨_,.inr a⟩
    · rw [eq]; exact H.root
    · intro y hy _
      rw [eq] at hy ⊢
      obtain ⟨s,k,q,i⟩ := H.reach y hy
      obtain ⟨σ,cσ,g⟩ := q.walk
      obtain ⟨p',hp,hs⟩ := g σ cσ fun _ _ _ _ => rfl
      refine ⟨σ,(choice_iff d p).mp cσ,?_⟩
      rw [← shape_graph d p]
      exact ⟨p',hp,fun z m => i ((hs z).mp m)⟩
  · intro G K
    rw [eq]
    intro y hy
    refine ⟨G,⟨K.net.sub.part d p,K.root,fun y hy => ?_⟩,hy⟩
    by_cases f : y = x
    · subst f; exact Reach.self hy
    obtain ⟨σ,cσ,h⟩ := K.near y hy f
    rw [← shape_graph d p] at h
    obtain ⟨q,hq,i⟩ := h
    obtain ⟨k,r,-⟩ := Run.of_walk hq
    exact ⟨_,k,r,i⟩

end PWS.LKStar.G12
