import ProofsWithoutSyntax.LKStarG6Address

namespace PWS.LKStar.Image

open PWS.LKStar.Formula Graph

variable {V ι : Type} {A B : Formula}
  {G : SimpleGraph V} {P Q : V → Path → Prop} {D S : Set V} {x y : V}

/-!
## A graph criterion on leaf occurrences

`P x s` records a vertex x at path s relative to the current formula.
Vertices outside that occurrence have no record. The recursion never
inspects a proof tree or an expansion tree.
-/

/-- Vertices represented in this occurrence. -/
def hit (P : V → Path → Prop) := {x | ∃ s, P x s}
def down (P : V → Path → Prop) (b : Bool) (x : V) (s : Path) := P x (b :: s)
def keepOn (P : V → Path → Prop) (S : Set V) (x : V) (s : Path) := x ∈ S ∧ P x s
def combine (P Q : V → Path → Prop) (x : V) (s : Path) := P x s ∨ Q x s

@[simp] lemma hit_keep : x ∈ hit (keepOn P S) ↔ x ∈ S ∧ x ∈ hit P := by
  simp [hit,keepOn]

@[simp] lemma hit_combine : x ∈ hit (combine P Q) ↔ x ∈ hit P ∨ x ∈ hit Q := by
  simp [hit,combine,exists_or]

lemma hit_down {b : Bool} (m : x ∈ hit (down P b)) : x ∈ hit P := by
  obtain ⟨s,h⟩ := m
  exact ⟨b :: s,h⟩

/-- No edge of the induced subgraph on D leaves S. -/
def ClosedIn (G : SimpleGraph V) (D S : Set V) :=
  ∀ ⦃x y⦄, x ∈ D → y ∈ D → G.Adj x y → x ∈ S → y ∈ S

lemma ClosedIn.mono (h : ClosedIn G D S) {U : Set V} (d : U ⊆ D) : ClosedIn G U S :=
  fun _ _ a b => h (d a) (d b)

lemma ClosedIn.compl (h : ClosedIn G D S) : ClosedIn G D Sᶜ :=
  fun _ _ a b e n w => n (h b a e.symm w)

/-- Connected in the induced subgraph. Only queried at vertices in D. -/
def Together (G : SimpleGraph V) (D : Set V) (x y : V) :=
  ∀ S : Set V, ClosedIn G D S → x ∈ S → y ∈ S

lemma Together.refl (G : SimpleGraph V) (D : Set V) (x : V) : Together G D x x :=
  fun _ _ a => a

lemma Together.symm (h : Together G D x y) : Together G D y x := by
  intro S k m
  by_contra n
  exact h Sᶜ k.compl n m

lemma Together.trans {z : V} (h : Together G D x y) (k : Together G D y z) :
    Together G D x z := fun S c u => k S c (h S c u)

lemma Together.mono (h : Together G D x y) {U : Set V} (d : D ⊆ U) :
    Together G U x y := fun S c => h S (c.mono d)

lemma Together.restrict (h : Together G D x y) (m : x ∈ S) (c : ClosedIn G D S) :
    Together G (D ∩ S) x y := by
  intro B k a
  have closed : ClosedIn G D (S ∩ B) := by
    rintro u v hu hv e ⟨s,b⟩
    have z := c hu hv e s
    exact ⟨z,k ⟨hu,s⟩ ⟨hv,z⟩ e b⟩
  exact (h _ closed ⟨m,a⟩).2

/-- Equivalence to connectivity by finite paths, including isolated vertices. -/
lemma together_iff :
    Together G D x y ↔ Relation.EqvGen (fun u v => u ∈ D ∧ v ∈ D ∧ G.Adj u v) x y := by
  constructor
  · intro h
    apply h {v | Relation.EqvGen (fun u v => u ∈ D ∧ v ∈ D ∧ G.Adj u v) x v}
      _ (.refl _)
    exact fun u v hu hv e p => Relation.EqvGen.trans _ _ _ p (.rel _ _ ⟨hu,hv,e⟩)
  · intro h
    induction h with
    | rel _ _ e => exact fun _ k => k e.1 e.2.1 e.2.2
    | refl => exact Together.refl _ _ _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ i j => exact i.trans j

/-- Every component meets both sides and is complete across them.
The first clause checks a neighbour on the opposite side for every vertex. -/
structure Join (G : SimpleGraph V) (P : V → Path → Prop) : Prop where
  crosses : ∀ b, ∀ x ∈ hit (down P b), ∃ y ∈ hit (down P (!b)), G.Adj x y
  full : ∀ x ∈ hit (down P false), ∀ y ∈ hit (down P true),
    Together G (hit P) x y → G.Adj x y

def Test (G : SimpleGraph V) : Formula → (V → Path → Prop) → Prop
  | .lit .., _ => True
  | .conj A B, P => Join G P ∧ Test G A (down P false) ∧ Test G B (down P true)
  | .disj A B, P => Test G A (down P false) ∧ Test G B (down P true)

lemma Join.keep (j : Join G P) (c : ClosedIn G (hit P) S) : Join G (keepOn P S) := by
  constructor
  · intro b x m
    change x ∈ hit (keepOn (down P b) S) at m
    obtain ⟨sx,mx⟩ := hit_keep.mp m
    obtain ⟨y,n,e⟩ := j.crosses b x mx
    exact ⟨y,hit_keep.mpr ⟨c (hit_down mx) (hit_down n) e sx,n⟩,e⟩
  · intro x m y n r
    exact j.full x (hit_keep.mp m).2 y (hit_keep.mp n).2
      (r.mono (fun _ h => (hit_keep.mp h).2))

lemma Test.keep (t : Test G A P) (c : ClosedIn G (hit P) S) : Test G A (keepOn P S) := by
  induction A generalizing P with
  | lit => trivial
  | conj _ _ i j =>
    rw [Test] at t ⊢
    exact ⟨t.1.keep c,i t.2.1 (c.mono (fun _ => hit_down)),j t.2.2 (c.mono (fun _ => hit_down))⟩
  | disj _ _ i j =>
    rw [Test] at t ⊢
    exact ⟨i t.1 (c.mono (fun _ => hit_down)),j t.2 (c.mono (fun _ => hit_down))⟩

lemma Test.empty (e : ∀ x, x ∉ hit P) : Test G A P := by
  induction A generalizing P with
  | lit => trivial
  | conj _ _ i j =>
    rw [Test]
    exact ⟨⟨fun _ x m => (e x (hit_down m)).elim,fun x m => (e x (hit_down m)).elim⟩,
      i (P := down P false) (fun x m => e x (hit_down m)),
      j (P := down P true) (fun x m => e x (hit_down m))⟩
  | disj _ _ i j =>
    rw [Test]
    exact ⟨i (P := down P false) (fun x m => e x (hit_down m)),
      j (P := down P true) (fun x m => e x (hit_down m))⟩

lemma Join.combine (a : Join G P) (b : Join G Q)
    (d : ∀ u ∈ hit P, ∀ v ∈ hit Q, ¬ G.Adj u v)
    (n : ∀ u ∈ hit P, u ∉ hit Q) : Join G (Image.combine P Q) := by
  have cp : ClosedIn G (hit (Image.combine P Q)) (hit P) := by
    intro u v _ hv e m
    exact (hit_combine.mp hv).resolve_right (fun h => d _ m _ h e)
  have cq : ClosedIn G (hit (Image.combine P Q)) (hit Q) := by
    intro u v _ hv e m
    exact (hit_combine.mp hv).resolve_left (fun h => d _ h _ m e.symm)
  have cut {T : Set V} {u v : V} (m : u ∈ T)
      (c : ClosedIn G (hit (Image.combine P Q)) T)
      (r : Together G (hit (Image.combine P Q)) u v) : Together G T u v :=
    (r.restrict m c).mono Set.inter_subset_right
  constructor
  · intro s u m
    change u ∈ hit (Image.combine (down P s) (down Q s)) at m
    change ∃ v ∈ hit (Image.combine (down P (!s)) (down Q (!s))), G.Adj u v
    rcases hit_combine.mp m with h|h
    · obtain ⟨v,hv,e⟩ := a.crosses s u h
      exact ⟨v,hit_combine.mpr (.inl hv),e⟩
    · obtain ⟨v,hv,e⟩ := b.crosses s u h
      exact ⟨v,hit_combine.mpr (.inr hv),e⟩
  · intro u m v k r
    change u ∈ hit (Image.combine (down P false) (down Q false)) at m
    change v ∈ hit (Image.combine (down P true) (down Q true)) at k
    rcases hit_combine.mp m with h|h <;> rcases hit_combine.mp k with l|l
    · exact a.full u h v l (cut (hit_down h) cp r)
    · exact (n v (r _ cp (hit_down h)) (hit_down l)).elim
    · exact (n v (hit_down l) (r _ cq (hit_down h))).elim
    · exact b.full u h v l (cut (hit_down h) cq r)

lemma Test.combine (a : Test G A P) (b : Test G A Q)
    (d : ∀ u ∈ hit P, ∀ v ∈ hit Q, ¬ G.Adj u v)
    (n : ∀ u ∈ hit P, u ∉ hit Q) : Test G A (Image.combine P Q) := by
  induction A generalizing P Q with
  | lit => trivial
  | conj _ _ i j =>
    rw [Test] at a b ⊢
    exact ⟨a.1.combine b.1 d n,
      i a.2.1 b.2.1 (fun u m v k => d u (hit_down m) v (hit_down k))
        (fun u m k => n u (hit_down m) (hit_down k)),
      j a.2.2 b.2.2 (fun u m v k => d u (hit_down m) v (hit_down k))
        (fun u m k => n u (hit_down m) (hit_down k))⟩
  | disj _ _ i j =>
    rw [Test] at a b ⊢
    exact ⟨i a.1 b.1 (fun u m v k => d u (hit_down m) v (hit_down k))
        (fun u m k => n u (hit_down m) (hit_down k)),
      j a.2 b.2 (fun u m v k => d u (hit_down m) v (hit_down k))
        (fun u m k => n u (hit_down m) (hit_down k))⟩

section Relabel
variable {W : Type} {H : SimpleGraph W} {F : W → Path → Prop}
  (e : V ≃ W) (a : ∀ x y, G.Adj x y ↔ H.Adj (e x) (e y))
  (p : ∀ x s, P x s ↔ F (e x) s)

include p in
lemma hit_map (x) : x ∈ hit P ↔ e x ∈ hit F :=
  exists_congr (p x)

include a p in
lemma Together.back (h : Together H (hit F) (e x) (e y)) : Together G (hit P) x y := by
  intro S c m
  have k : ClosedIn H (hit F) (e '' S) := by
    intro u v
    obtain ⟨x,rfl⟩ := e.surjective u
    obtain ⟨y,rfl⟩ := e.surjective v
    rw [← hit_map e p x,← hit_map e p y,← a,e.injective.mem_set_image,e.injective.mem_set_image]
    exact fun b d r => c b d r
  exact e.injective.mem_set_image.mp (h _ k (Set.mem_image_of_mem _ m))

include a p in
lemma Join.map (j : Join G P) : Join H F := by
  have side (b : Bool) (x) : x ∈ hit (down P b) ↔ e x ∈ hit (down F b) :=
    exists_congr fun s => p x (b :: s)
  constructor
  · intro b x m
    obtain ⟨u,rfl⟩ := e.surjective x
    obtain ⟨v,k,r⟩ := j.crosses b u ((side b u).mpr m)
    exact ⟨e v,(side _ _).mp k,(a _ _).mp r⟩
  · intro x m y n k
    obtain ⟨u,rfl⟩ := e.surjective x
    obtain ⟨v,rfl⟩ := e.surjective y
    exact (a u v).mp (j.full u ((side _ _).mpr m) v ((side _ _).mpr n) (k.back e a p))

include a p in
theorem Test.map (t : Test G A P) : Test H A F := by
  induction A generalizing P F with
  | lit => trivial
  | conj _ _ i j =>
    rw [Test] at t ⊢
    exact ⟨t.1.map e a p,i (fun x s => p x (false :: s)) t.2.1,
      j (fun x s => p x (true :: s)) t.2.2⟩
  | disj _ _ i j =>
    rw [Test] at t ⊢
    exact ⟨i (fun x s => p x (false :: s)) t.1,
      j (fun x s => p x (true :: s)) t.2⟩

end Relabel

end PWS.LKStar.Image
