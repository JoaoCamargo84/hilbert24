import ProofsWithoutSyntax.LKStarG6Test

namespace PWS.LKStar.Image

open PWS.LKStar.Formula Graph

variable {ι : Type} {A B : Formula} {name : ι → ℕ}
  {G : SimpleGraph (Token ι)} {P Q : Token ι → Path → Prop}
  {g k : Graph ι} {u v : Token ι} {s : Path} {b : Bool}

def recs (g : Graph ι) (x : Token ι) (s : Path) := (x,s) ∈ g.vertices

@[simp] lemma hit_recs : u ∈ hit (recs g) ↔ u ∈ g.support := mem_support.symm

lemma recs_merge (g k : Graph ι) : recs (merge g k) = combine (recs g) (recs k) := by
  funext x s
  exact propext Multiset.mem_add

@[simp] lemma down_left : down (recs (fork b g k)) false = recs g := by
  funext x s
  exact propext left_record

@[simp] lemma down_right : down (recs (fork b g k)) true = recs k := by
  funext x s
  exact propext right_record

lemma closed_link (cg : g.Closed) (r : g.Linked u v) : u ∈ g.support ∧ v ∈ g.support :=
  r.elim (fun h => cg h) (fun h => (cg h).symm)

/-- An induced piece of a graph, with each token recorded just once. -/
structure Piece (G : SimpleGraph (Token ι)) (g : Graph ι) : Prop where
  nd : g.support.Nodup
  adj : ∀ ⦃u v⦄, u ∈ g.support → v ∈ g.support → (g.Linked u v ↔ G.Adj u v)

lemma piece_empty (G : SimpleGraph (Token ι)) : Piece G Graph.empty := by
  constructor <;> simp

def Touch (b : Bool) (g k : Graph ι) (u v : Token ι) : Prop :=
  b = true ∧ ((u ∈ g.support ∧ v ∈ k.support) ∨ (v ∈ g.support ∧ u ∈ k.support))

/-- The two summands of a merge or fork and their cross edges. -/
structure Parts (G : SimpleGraph (Token ι)) (g k : Graph ι) (b : Bool) : Prop where
  left : Piece G g
  right : Piece G k
  disjoint : Disjoint g.support k.support
  across : ∀ ⦃u v⦄, u ∈ g.support → v ∈ k.support → (G.Adj u v ↔ b = true)

lemma parts_iff {w : Graph ι} (cg : g.Closed) (ck : k.Closed)
    (d : w.support = g.support + k.support)
    (e : ∀ u v, w.Linked u v ↔ g.Linked u v ∨ k.Linked u v ∨ Touch b g k u v) :
    Piece G w ↔ Parts G g k b := by
  have cross (s : Disjoint g.support k.support) (u v : Token ι)
      (m : u ∈ g.support) (n : v ∈ k.support) : w.Linked u v ↔ b = true := by
    have x := Multiset.disjoint_left.mp s m
    have y := Multiset.disjoint_left.mp s.symm n
    have l : ¬ g.Linked u v := fun r => y (closed_link cg r).2
    have r : ¬ k.Linked u v := fun r => x (closed_link ck r).1
    simp [e,l,r,Touch,m,n]
  have a (s : Disjoint g.support k.support) (u v : Token ι)
      (m : u ∈ g.support) (n : v ∈ g.support) : w.Linked u v ↔ g.Linked u v := by
    have x := Multiset.disjoint_left.mp s m
    have y := Multiset.disjoint_left.mp s n
    have l : ¬ k.Linked u v := fun r => x (closed_link ck r).1
    simp [e,l,Touch,x,y]
  have z (s : Disjoint g.support k.support) (u v : Token ι)
      (m : u ∈ k.support) (n : v ∈ k.support) : w.Linked u v ↔ k.Linked u v := by
    have x := Multiset.disjoint_left.mp s.symm m
    have y := Multiset.disjoint_left.mp s.symm n
    have l : ¬ g.Linked u v := fun r => x (closed_link cg r).1
    simp [e,l,Touch,x,y]
  have L {u} (m : u ∈ g.support) : u ∈ w.support := d.symm ▸ Multiset.mem_add.mpr (.inl m)
  have R {u} (m : u ∈ k.support) : u ∈ w.support := d.symm ▸ Multiset.mem_add.mpr (.inr m)
  constructor
  · intro h
    have t := h.nd
    rw [d,Multiset.nodup_add] at t
    obtain ⟨ng,nk,s⟩ := t
    exact ⟨⟨ng,fun u v m n => (a s u v m n).symm.trans (h.adj (L m) (L n))⟩,
      ⟨nk,fun u v m n => (z s u v m n).symm.trans (h.adj (R m) (R n))⟩,s,
      fun u v m n => (h.adj (L m) (R n)).symm.trans (cross s u v m n)⟩
  · rintro ⟨l,r,s,c⟩
    refine ⟨by rw [d]; exact Multiset.nodup_add.mpr ⟨l.nd,r.nd,s⟩,?_⟩
    intro u v m n
    rw [d, Multiset.mem_add] at m n
    rcases m with m|m <;> rcases n with n|n
    · exact (a s u v m n).trans (l.adj m n)
    · exact (cross s u v m n).trans (c m n).symm
    · rw [show w.Linked u v ↔ w.Linked v u from or_comm, G.adj_comm]
      exact (cross s v u n m).trans (c n m).symm
    · exact (z s u v m n).trans (r.adj m n)

lemma piece_fork (cg : g.Closed) (ck : k.Closed) :
    Piece G (fork b g k) ↔ Parts G g k b :=
  parts_iff cg ck (support_fork b g k) (fun _ _ => linked_fork)

lemma piece_merge (cg : g.Closed) (ck : k.Closed) :
    Piece G (merge g k) ↔ Parts G g k false :=
  parts_iff cg ck (support_merge g k) (fun _ _ => by simp [linked_merge,Touch])

lemma test_merge (parts : Parts G g k false) (a : Test G A (recs g)) (b : Test G A (recs k)) :
    Test G A (recs (merge g k)) := by
  rw [recs_merge]
  apply a.combine b
  · intro u hu v hv e
    exact Bool.false_ne_true ((parts.across (hit_recs.mp hu) (hit_recs.mp hv)).mp e)
  · intro u hu hv
    exact Multiset.disjoint_left.mp parts.disjoint (hit_recs.mp hu) (hit_recs.mp hv)

lemma test_tensor (parts : Parts G g k true) (ne : g.Active) (nk : k.Active)
    (a : Test G A (recs g)) (b : Test G B (recs k)) :
    Test G (.conj A B) (recs (fork true g k)) := by
  rw [Test,down_left,down_right]
  refine ⟨⟨?_,?_⟩,a,b⟩
  · rintro (_|_) x mx
    · obtain ⟨y,my⟩ := nk
      simp only [down_left,hit_recs] at mx
      exact ⟨y,by simpa using my,(parts.across mx my).mpr rfl⟩
    · obtain ⟨y,my⟩ := ne
      simp only [down_right,hit_recs] at mx
      exact ⟨y,by simpa using my,((parts.across my mx).mpr rfl).symm⟩
  · simp only [down_left,down_right,hit_recs]
    exact fun _ m _ n _ => (parts.across m n).mpr rfl

lemma test_empty (A : Formula) (G : SimpleGraph (Token ι)) :
    Test G A (recs Graph.empty) :=
  Test.empty (by simp)

lemma test_collect {α : Type} {f : α → Graph ι} (cf : ∀ a, (f a).Closed)
    (t : ∀ a, Piece G (f a) → Test G A (recs (f a))) {s : Multiset α}
    (w : Piece G (collect s f)) : Test G A (recs (collect s f)) := by
  induction s using Multiset.induction_on with
  | empty => simpa [collect,Graph.empty] using test_empty A G
  | cons a s ih =>
    rw [collect_cons] at w ⊢
    have u := (piece_merge (cf a) (Closed.collect cf)).mp w
    exact test_merge u (t a u.left) (ih u.right)

/-- Necessity of the test for an arbitrary raw tree inducing its
part of the input graph. The statement also covers nested expansions. -/
theorem test_extract {t : Tree ι A} (p : Piece G (extract A t)) :
    Test G A (recs (extract A t)) := by
  induction A with
  | lit => trivial
  | disj A B ih ik =>
    cases t with
    | left a =>
      rw [extract] at p ⊢
      have l := (piece_fork (extract_closed A a) closed_empty).mp p
      rw [Test,down_left,down_right]
      exact ⟨ih l.left,test_empty B G⟩
    | right b =>
      rw [extract] at p ⊢
      have l := (piece_fork closed_empty (extract_closed B b)).mp p
      rw [Test,down_left,down_right]
      exact ⟨test_empty A G,ik l.right⟩
    | both a b =>
      rw [extract] at p ⊢
      have l := (piece_fork (extract_closed A a) (extract_closed B b)).mp p
      rw [Test,down_left,down_right]
      exact ⟨ih l.left,ik l.right⟩
  | conj A B ih ik =>
    rw [extract] at p ⊢
    apply test_collect (α := Tree ι A × Tree ι B) (fun w => (extract_closed A w.1).fork (extract_closed B w.2) true) _ p
    rintro ⟨a,b⟩ h
    have q := (piece_fork (extract_closed A a) (extract_closed B b)).mp h
    exact test_tensor q (extract_nonempty A a) (extract_nonempty B b) (ih q.left) (ik q.right)

/-- Exact recovery of all records and of induced undirected adjacency. -/
structure Represents (G : SimpleGraph (Token ι)) (P : Token ι → Path → Prop)
    (g : Graph ι) : Prop where
  eq : recs g = P
  piece : Piece G g

lemma Represents.mem (r : Represents G P g) : u ∈ g.support ↔ u ∈ hit P := by
  rw [← r.eq,hit_recs]

lemma Represents.join (r : Represents G P g) (q : Represents G Q k)
    (cg : g.Closed) (ck : k.Closed) (d : ∀ u ∈ hit P, u ∉ hit Q)
    (e : ∀ u ∈ hit P, ∀ v ∈ hit Q, ¬ G.Adj u v) :
    Represents G (combine P Q) (g.merge k) := by
  refine ⟨by rw [recs_merge,r.eq,q.eq],(piece_merge cg ck).mpr ⟨r.piece,q.piece,?_,?_⟩⟩
  · exact Multiset.disjoint_left.mpr (fun a b => d _ (r.mem.mp a) (q.mem.mp b))
  · intro x y hx hy
    simp [e x (r.mem.mp hx) y (q.mem.mp hy)]

lemma Represents.fork (r : Represents G (down P false) g) (q : Represents G (down P true) k)
    (cg : g.Closed) (ck : k.Closed) (no : ∀ x, ¬ P x [])
    (d : ∀ u ∈ hit (down P false), u ∉ hit (down P true))
    (e : ∀ u ∈ hit (down P false), ∀ v ∈ hit (down P true), G.Adj u v ↔ b = true) :
    Represents G P (Graph.fork b g k) := by
  refine ⟨?_,(piece_fork cg ck).mpr ⟨r.piece,q.piece,?_,?_⟩⟩
  · funext x s
    cases s with
    | nil =>
      simp [recs,Graph.fork,Multiset.mem_map,no]
    | cons j s =>
      cases j
      · exact propext (left_record.trans (iff_of_eq (congrFun (congrFun r.eq x) s)))
      · exact propext (right_record.trans (iff_of_eq (congrFun (congrFun q.eq x) s)))
  · exact Multiset.disjoint_left.mpr (fun a b => d _ (r.mem.mp a) (q.mem.mp b))
  · exact fun _ _ a b => e _ (r.mem.mp a) _ (q.mem.mp b)

end PWS.LKStar.Image
