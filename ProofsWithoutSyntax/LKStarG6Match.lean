import ProofsWithoutSyntax.Basic

/-!
# A matched bridge

A port is one of the two ends of a prescribed matching edge. A second
matching differs from the prescribed one on a union of pairs. We prove
the bridge lemma directly in this language, by shrinking an odd cycle.
-/

namespace PWS.LKStar.Ports

open Set

variable {α : Type*}

abbrev Port (α : Type*) := α × Bool

def flip (x : Port α) : Port α := (x.1, !x.2)

@[simp] theorem flip_flip (x : Port α) : flip (flip x) = x := by simp [flip]
@[simp] theorem flip_fst (x : Port α) : (flip x).1 = x.1 := rfl
@[simp] theorem flip_ne (x : Port α) : flip x ≠ x := by
  rcases x with ⟨i,_|_⟩ <;> simp [flip]

theorem same_pair (x y : Port α) (h : x.1 = y.1) : x = y ∨ x = flip y := by
  rcases x with ⟨i,_|_⟩ <;> rcases y with ⟨j,_|_⟩ <;> simp_all [flip]

def ends (S : Set α) : Set (Port α) := {x | x.1 ∈ S}

@[simp] lemma mem_ends {S : Set α} {x : Port α} : x ∈ ends S ↔ x.1 ∈ S := Iff.rfl

lemma ends_insert (x : Port α) (S : Set α) :
    ends (insert x.1 S) = insert x (insert (flip x) (ends S)) := by
  ext y
  simp only [mem_ends, mem_insert_iff]
  have := @same_pair _ y x
  grind [flip_fst]

/-- A perfect matching using the specified links on exactly the selected ports. -/
def Matched (R : Port α → Port α → Prop) (U : Set (Port α)) : Prop :=
  ∃ f : Port α → Port α, ∀ x ∈ U, f x ∈ U ∧ f (f x) = x ∧ f x ≠ x ∧ R x (f x)

variable {R : Port α → Port α → Prop} {A S T : Set α} {b x y t : Port α}
  {U V : Set (Port α)}

lemma Matched.empty : Matched R ∅ := ⟨id, by simp⟩

lemma Matched.union (p : Matched R U) (q : Matched R V) (d : ∀ z ∈ U, z ∉ V) :
    Matched R (U ∪ V) := by
  classical
  obtain ⟨f,hf⟩ := p
  obtain ⟨g,hg⟩ := q
  refine ⟨fun z => if z ∈ U then f z else g z, ?_⟩
  rintro z (hz | hz)
  · obtain ⟨m,e,n,l⟩ := hf z hz
    simp [hz,m,e,n,l]
  · obtain ⟨m,e,n,l⟩ := hg z hz
    have a : z ∉ U := fun h => d z h hz
    have c : g z ∉ U := fun h => d _ h m
    simp [a,c,m,e,n,l]

lemma Matched.edge (rs : ∀ ⦃u v⦄, R u v → R v u) (r : R x y) (ne : x ≠ y) :
    Matched R {x,y} := by
  classical
  refine ⟨fun z => if z = x then y else x, ?_⟩
  rintro z (rfl|h)
  · simp [ne.symm,r]
  · obtain rfl := mem_singleton_iff.mp h
    simp [ne.symm,ne,rs r]

/-- Start with an exposed port, then repeatedly follow a link and a
prescribed matching edge to a fresh pair. The set lists the added pairs. -/
inductive Chain (R : Port α → Port α → Prop) : Port α → Set α → Port α → Prop
  | nil (b : Port α) : Chain R b ∅ b
  | step {b : Port α} {S : Set α} {t y : Port α} (p : Chain R b S t) (fresh : y.1 ∉ S)
      (link : R t (flip y)) : Chain R b (insert y.1 S) y

namespace Chain

lemma terminal (p : Chain R b S t) : t ∈ insert b (ends S) := by
  cases p with
  | nil => simp
  | step => simp

lemma prepend (p : Chain R b S t) (fresh : b.1 ∉ S) (r : R x (flip b)) :
    Chain R x (insert b.1 S) t := by
  induction p generalizing x with
  | nil => exact step (nil _) (by simp) r
  | @step S t y p hy e ih =>
    simp only [mem_insert_iff,not_or] at fresh
    rw [Set.insert_comm]
    exact step (ih fresh.2 r) (by simp [hy,Ne.symm fresh.1]) e

/-- Match every port along the alternating path except its exposed end. -/
lemma gap (p : Chain R b S t) (rs : ∀ ⦃u v⦄, R u v → R v u) (hb : b.1 ∉ S) :
    Matched R ((insert b (ends S)) \ {t}) := by
  induction p with
  | nil => simpa [ends] using (Matched.empty (R := R))
  | @step S t y p hy r ih =>
    simp only [mem_insert_iff,not_or] at hb
    have ht := p.terminal
    have hty : t.1 ≠ y.1 := by
      simp only [mem_insert_iff,mem_ends] at ht
      grind
    have e := Matched.edge rs r (show t ≠ flip y by grind [flip_fst])
    have eq : insert b (ends (insert y.1 S)) \ {y} =
        ((insert b (ends S)) \ {t}) ∪ {t,flip y} := by
      rw [ends_insert y]
      ext v
      simp only [mem_insert_iff,mem_sdiff,mem_singleton_iff,mem_union,mem_ends] at *
      have := flip_ne y
      grind
    rw [eq]
    apply (ih hb.2).union e
    simp only [mem_sdiff,mem_insert_iff,mem_singleton_iff,mem_ends]
    grind [flip_fst]

/-- A suffix, starting at either the initial port or an added pair. -/
lemma suffix (p : Chain R b S t) (hb : b.1 ∉ S) {i : α} (hi : i ∈ insert b.1 S) :
    ∃ (z : Port α) (V : Set α), z.1 = i ∧ V ⊆ S ∧ i ∉ V ∧ Chain R z V t := by
  induction p with
  | nil =>
    simp only [mem_insert_iff,notMem_empty,or_false] at hi
    exact ⟨b,∅,hi.symm,Subset.rfl,by simp,nil b⟩
  | @step S t y p hy r ih =>
    by_cases eq : i = y.1
    · exact ⟨y,∅,eq.symm,empty_subset _,by simp,nil y⟩
    simp only [mem_insert_iff] at hi hb
    obtain ⟨z,V,hz,d,n,q⟩ := ih (fun h => hb (.inr h)) (by simp only [mem_insert_iff]; tauto)
    refine ⟨z,insert y.1 V,hz,insert_subset_insert d,by simp [eq,n],step q ?_ r⟩
    exact fun h => hy (d h)

/-- Reach either side of an added pair, going forward or backward. -/
lemma two_ways (p : Chain R b S t) (rs : ∀ ⦃u v⦄, R u v → R v u) {i : α} (hi : i ∈ S) :
    ∃ z : Port α, z.1 = i ∧ (∃ V ⊆ S, Chain R b V z) ∧
      ∀ w, R t w → ∃ V ⊆ S, Chain R w V (flip z) := by
  induction p with
  | nil => contradiction
  | @step S t y p hy r ih =>
    rcases mem_insert_iff.mp hi with rfl|hi
    · refine ⟨y,rfl,⟨_,Subset.rfl,step p hy r⟩,fun w h =>
        ⟨insert y.1 ∅,insert_subset (mem_insert _ _) (empty_subset _),
          step (y := flip y) (nil w) (by simp) ?_⟩⟩
      simpa using rs h
    obtain ⟨z,hz,⟨V,d,q⟩,u⟩ := ih hi
    obtain ⟨W,f,s⟩ := u (flip y) r
    refine ⟨z,hz,⟨V,d.trans (subset_insert _ _),q⟩,fun w h =>
      ⟨insert y.1 W,insert_subset_insert f,?_⟩⟩
    apply s.prepend (x := w)
    · exact fun m => hy (f m)
    · simpa using rs h

end Chain

/-- No collection of prescribed pairs can be re-matched by the links alone. -/
def Free (A : Set α) (R : Port α → Port α → Prop) : Prop :=
  ∀ T ⊆ A, T.Nonempty → ¬ Matched R (ends T)

/-- A boolean cut crossed by just one prescribed pair and by no link. -/
def Split (A : Set α) (R : Port α → Port α → Prop) : Prop :=
  ∃ i ∈ A, ∃ c : Port α → Bool,
    c (i,false) ≠ c (i,true) ∧
    (∀ j ∈ A, j ≠ i → c (j,false) = c (j,true)) ∧
    ∀ x ∈ ends A, ∀ y ∈ ends A, R x y → c x = c y

/-- An odd cycle based at b can expose any desired port. The pairs not
needed in a particular exposure retain their prescribed matching. -/
structure Blossom (R : Port α → Port α → Prop) (b : Port α) (S : Set α) : Prop where
  outside : b.1 ∉ S
  ne : S.Nonempty
  expose : ∀ x ∈ insert b (ends S), ∃ V ⊆ S, x ∈ insert b (ends V) ∧
    Matched R ((insert b (ends V)) \ {x})

lemma Chain.blossom (p : Chain R b S t) (rs : ∀ ⦃u v⦄, R u v → R v u)
    (h : b.1 ∉ S) (n : t ≠ b) (r : R t b) : Blossom R b S := by
  refine ⟨h,⟨t.1,(mem_insert_iff.mp p.terminal).resolve_left n⟩,?_⟩
  rintro x (rfl|m)
  · exact ⟨∅,empty_subset _,mem_insert _ _,(nil _).gap rs (by simp)⟩
  obtain ⟨z,hz,⟨V,d,q⟩,u⟩ := p.two_ways rs (i := x.1) m
  rcases same_pair x z hz.symm with e|e
  · subst x
    exact ⟨V,d,q.terminal,q.gap rs (fun i => h (d i))⟩
  · subst x
    obtain ⟨W,f,v⟩ := u b r
    exact ⟨W,f,v.terminal,v.gap rs (fun i => h (f i))⟩

lemma Chain.no_close (p : Chain R b S t) (rs : ∀ ⦃u v⦄, R u v → R v u)
    (h : b.1 ∉ S) (fr : Free A R) (a : b.1 ∈ A) (d : S ⊆ A) : ¬ R t (flip b) := by
  intro r
  have ht := p.terminal
  have ne : t ≠ flip b := by
    intro e
    rw [e] at ht
    simp [h] at ht
  apply fr (insert b.1 S) (insert_subset a d) ⟨_,mem_insert _ _⟩
  have eq : ends (insert b.1 S) = ((insert b (ends S)) \ {t}) ∪ {t,flip b} := by
    rw [ends_insert b]
    ext v
    simp only [mem_sdiff,mem_union,mem_insert_iff,mem_singleton_iff] at *
    grind
  rw [eq]
  apply (p.gap rs h).union (Matched.edge rs r ne)
  simp only [mem_insert_iff,mem_sdiff,mem_ends,mem_singleton_iff]
  have := flip_ne b
  grind [flip_fst]

/-- Collapse an odd cycle to its base. Loops are harmless since matching
partners must be distinct. -/
def shrink (R : Port α → Port α → Prop) (b : Port α) (S : Set α)
    (x y : Port α) : Prop :=
  R x y ∨ (x = b ∧ ∃ z ∈ ends S, R z y) ∨ (y = b ∧ ∃ z ∈ ends S, R x z)

lemma shrink_symm (rs : ∀ ⦃u v⦄, R u v → R v u) :
    ∀ ⦃u v⦄, shrink R b S u v → shrink R b S v u := by
  rintro u v (r|⟨h,z,m,r⟩|⟨h,z,m,r⟩)
  · exact .inl (rs r)
  · exact .inr (.inr ⟨h,z,m,rs r⟩)
  · exact .inr (.inl ⟨h,z,m,rs r⟩)

lemma Blossom.free (p : Blossom R b S) (rs : ∀ ⦃u v⦄, R u v → R v u)
    (fr : Free A R) (d : S ⊆ A) : Free (A \ S) (shrink R b S) := by
  rintro T hT ne ⟨f,hf⟩
  have sub : T ⊆ A := fun _ m => (hT m).1
  have sep (i) (m : i ∈ T) : i ∉ S := (hT m).2
  have away {u : Port α} (m : u ∈ ends T) (e : u ≠ b) (g : f u ≠ b) :
      R u (f u) := by
    have h := (hf u m).2.2.2
    simpa [shrink,e,g] using h
  by_cases mb : b ∈ ends T
  · obtain ⟨my,eq,ny,link⟩ := hf b mb
    have l : ∃ x ∈ insert b (ends S), R x (f b) := by
      rcases link with r|⟨_,x,m,r⟩|⟨h,_⟩
      · exact ⟨b,mem_insert _ _,r⟩
      · exact ⟨x,mem_insert_of_mem b m,r⟩
      · exact (ny h).elim
    obtain ⟨x,mx,r⟩ := l
    obtain ⟨V,hV,xV,matchV⟩ := p.expose x mx
    have apart (i) (m : i ∈ T) : i ∉ V := fun z => sep i m (hV z)
    have yV : f b ∉ insert b (ends V) :=
      fun m => apart _ my ((mem_insert_iff.mp m).resolve_left ny)
    have rem : Matched R (ends T \ {b,f b}) := by
      refine ⟨f,fun u m => ?_⟩
      obtain ⟨mem,inv,neq,_⟩ := hf u m.1
      have ub : u ≠ b := fun e => m.2 (Or.inl e)
      have uy : u ≠ f b := fun e => m.2 (Or.inr e)
      have fb : f u ≠ b := fun e => uy (inv.symm.trans (congrArg f e))
      have fy : f u ≠ f b := fun e => ub (inv.symm.trans ((congrArg f e).trans eq))
      exact ⟨⟨mem,by simp [fb,fy]⟩,inv,neq,away m.1 ub fb⟩
    have m1 := Matched.edge rs r (show x ≠ f b from fun e => yV (e ▸ xV))
    have m2 := matchV.union m1 (by
      rintro u ⟨hu,hux⟩ (rfl|e)
      · exact hux rfl
      · exact yV ((mem_singleton_iff.mp e) ▸ hu))
    have m3 := rem.union m2 (by
      rintro u ⟨hu,h⟩ k
      have nv : u ∉ insert b (ends V) := by
        rintro (rfl|m)
        · exact h (Or.inl rfl)
        · exact apart _ hu m
      rcases k with ⟨k,_⟩ | rfl | e
      · exact nv k
      · exact nv xV
      · exact h (.inr e))
    apply fr (T ∪ V) (union_subset sub (hV.trans d)) (ne.mono subset_union_left)
    convert m3 using 1
    ext u
    simp only [mem_insert_iff,mem_union,mem_sdiff,mem_singleton_iff,mem_ends] at *
    grind
  · apply fr T sub ne
    refine ⟨f,fun x m => ?_⟩
    obtain ⟨g,i,n,_⟩ := hf x m
    exact ⟨g,i,n,away m (fun e => mb (e ▸ m)) (fun e => mb (e ▸ g))⟩

lemma Blossom.expand (p : Blossom R b S) (s : Split (A \ S) (shrink R b S)) (a : b.1 ∈ A) :
    Split A R := by
  classical
  obtain ⟨i,hi,c,n,m,l⟩ := s
  let f : Port α → Port α := fun x => if x.1 ∈ S then b else x
  have ok (x : Port α) (h : x ∈ ends A) : f x ∈ ends (A \ S) := by
    dsimp [f]
    split
    · exact ⟨a,p.outside⟩
    · exact ⟨h,by assumption⟩
  refine ⟨i,hi.1,c ∘ f,by simpa [f,hi.2] using n,?_,?_⟩
  · intro j hj ne
    by_cases k : j ∈ S
    · simp [f,k]
    · simpa [f,k] using m j ⟨hj,k⟩ ne
  · intro x hx y hy r
    by_cases j : x.1 ∈ S
    · by_cases k : y.1 ∈ S
      · simp [f,j,k]
      apply l _ (ok x hx) _ (ok y hy)
      simp only [f,j,k]
      exact .inr (.inl ⟨rfl,x,j,r⟩)
    apply l _ (ok x hx) _ (ok y hy)
    by_cases k : y.1 ∈ S
    · simp only [f,j,k]
      exact .inr (.inr ⟨rfl,y,k,r⟩)
    simp only [f,j,k]
    exact .inl r

lemma no_isolated (h : ¬ Split A R) (rs : ∀ ⦃u v⦄, R u v → R v u) (m : t ∈ ends A) :
    ∃ v ∈ ends A, v ≠ t ∧ R t v := by
  classical
  by_contra e
  apply h
  refine ⟨t.1,m,fun x => decide (x = t),?_,?_,?_⟩
  · rcases t with ⟨i,_|_⟩ <;> simp
  · rintro j _ ne
    have a (u : Bool) : (j,u) ≠ t := fun g => ne (congrArg Prod.fst g)
    simp [a]
  · rintro x hx y hy r
    by_cases a : x = t
    · subst x
      have g : y = t := by
        by_contra n
        exact e ⟨y,hy,n,r⟩
      rw [g]
    have g : y ≠ t := fun eq => e ⟨x,hx,a,eq ▸ rs r⟩
    simp [a,g]

/-- A maximal chain either has an isolated exposed port, closes up
to a second matching, or ends at a blossom. -/
lemma find_blossom (fin : A.Finite) (ne : A.Nonempty)
    (rs : ∀ ⦃u v⦄, R u v → R v u) (fr : Free A R) (h : ¬ Split A R) :
    ∃ b ∈ ends A, ∃ S ⊆ A, Blossom R b S := by
  let D : Set (Set α) := {U | U ⊆ A ∧
    ∃ (b : Port α) (S : Set α) (t : Port α), U = insert b.1 S ∧ b.1 ∉ S ∧ Chain R b S t}
  have f : D.Finite := fin.powerset.subset (fun _ m => m.1)
  have d : D.Nonempty := by
    obtain ⟨i,hi⟩ := ne
    exact ⟨insert i ∅,insert_subset hi (empty_subset _),(i,false),∅,_,rfl,by simp,Chain.nil _⟩
  obtain ⟨U,⟨a,b,S,t,rfl,hb,p⟩,maxi⟩ := f.exists_maximal d
  have mt : t ∈ ends A := a (by
    rcases mem_insert_iff.mp p.terminal with rfl|g
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ g)
  obtain ⟨v,mv,n,r⟩ := no_isolated h rs mt
  have hv : v.1 ∈ insert b.1 S := by
    by_contra k
    simp only [mem_insert_iff,not_or] at k
    let W := insert b.1 (insert v.1 S)
    have mw : W ∈ D := by
      refine ⟨?_,b,_,flip v,rfl,by simp [hb,Ne.symm k.1],?_⟩
      · unfold W
        rw [Set.insert_comm]
        exact insert_subset mv a
      · exact p.step (y := flip v) k.2 (by simpa using r)
    exact k.2 ((mem_insert_iff.mp (maxi mw (insert_subset_insert (subset_insert _ _))
      (mem_insert_of_mem _ (mem_insert _ _)))).resolve_left k.1)
  obtain ⟨z,V,hz,d,j,q⟩ := p.suffix hb hv
  have av : V ⊆ A := d.trans ((subset_insert _ _).trans a)
  rcases same_pair v z hz.symm with e|e
  · subst v
    exact ⟨z,mv,V,av,q.blossom rs j n.symm r⟩
  · subst v
    exact (q.no_close rs j fr mv av r).elim

/-- Finite matching splitting lemma. A unique perfect matching has
a matched bridge, without any connectedness assumption. -/
theorem matching_split {A : Set α} {R : Port α → Port α → Prop}
    (fin : A.Finite) (ne : A.Nonempty)
    (rs : ∀ ⦃u v⦄, R u v → R v u) (fr : Free A R) : Split A R := by
  by_contra h
  obtain ⟨b,m,S,d,p⟩ := find_blossom fin ne rs fr h
  have lt : (A \ S).ncard < A.ncard := by
    apply Set.ncard_lt_ncard _ fin
    exact ⟨sdiff_subset,fun k => by
      obtain ⟨i,mi⟩ := p.ne
      exact (k (d mi)).2 mi⟩
  have s := matching_split (A := A \ S) (R := shrink R b S) fin.sdiff ⟨b.1,m,p.outside⟩ (shrink_symm rs) (p.free rs fr d)
  exact h (p.expand s m)
termination_by A.ncard
decreasing_by exact lt

end PWS.LKStar.Ports
