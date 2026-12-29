import ProofsWithoutSyntax.LKStarG12Sheet

/-!
# b4 · Routes between lists of rows

The program names roots by numbers and moves them by functions on numbers. A list of labelled
drawings records where each row goes. Rows with the same label are contracted, and a pair of
labels with different paths is joined by a disjunction.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Program.Check

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar (Path Token Graph)
open PWS.LKStar.Graph (Linked merge fork mem_support support_merge linked_merge linked_fork support_fork)
open PWS.LKStar.Units (Formula)
open PWS.LKStar.Units.Structural.Compound (Cell Rows Slot ctx blanks live ends Sound AddCell Fold par par_draw
  Marks Mark Route Ticket Fits stay quiet)
open PWS.LKStar.Units.Structural.Derivation (Figure Drawn Named inks links recs inks_app links_app recs_app)

variable {g h : Sheet} {l m : Rows} {A : Figure ℕ} {G H : Graph ℕ} {x y z : Slot}

/-! ## Labelled drawings -/

/-- A drawing with the root to which it goes and the path at which it is put there. -/
abbrev Mail := (ℕ ⊕ ℕ) × Path × Graph ℕ

/-- G is a part of H. -/
def Under (G H : Graph ℕ) : Prop :=
  (∀ u ∈ G.support, u ∈ H.support) ∧ ∀ u v, G.Linked u v → H.Linked u v

lemma Under.refl (G : Graph ℕ) : Under G G := ⟨fun _ h => h,fun _ _ h => h⟩

lemma Under.trans {K : Graph ℕ} (a : Under G H) (b : Under H K) : Under G K :=
  ⟨fun u h => b.1 u (a.1 u h),fun u v h => b.2 u v (a.2 u v h)⟩

lemma Under.add (h : AddCell x y z) : Under x.draw z.draw ∧ Under y.draw z.draw := by
  rw [h.draw]
  refine ⟨⟨fun u m => ?_,fun u v m => linked_merge.mpr (.inl m)⟩,
    ⟨fun u m => ?_,fun u v m => linked_merge.mpr (.inr m)⟩⟩
  · rw [support_merge]; exact Multiset.mem_add.mpr (.inl m)
  · rw [support_merge]; exact Multiset.mem_add.mpr (.inr m)

lemma Under.par (x y : Slot) : Under x.draw (Compound.par x y).draw ∧
    Under y.draw (Compound.par x y).draw := by
  rw [par_draw]
  refine ⟨⟨fun u m => ?_,fun u v m => linked_fork.mpr (.inl m)⟩,
    ⟨fun u m => ?_,fun u v m => linked_fork.mpr (.inr (.inl m))⟩⟩
  · rw [support_fork]; exact Multiset.mem_add.mpr (.inl m)
  · rw [support_fork]; exact Multiset.mem_add.mpr (.inr m)

/-- Every part of H comes from drawings with the label a. -/
def Made (Z : List Mail) (a : ℕ ⊕ ℕ) (H : Graph ℕ) : Prop :=
  (∀ u s, (u,s) ∈ H.vertices → ∃ ρ G t, (a,ρ,G) ∈ Z ∧ (u,t) ∈ G.vertices ∧ ρ ++ t = s) ∧
  ∀ u v, H.Linked u v → ∃ ρ G, (a,ρ,G) ∈ Z ∧ G.Linked u v

variable {Z Y : List Mail} {a : ℕ ⊕ ℕ}

lemma Made.one (h : (a,[],G) ∈ Z) : Made Z a G :=
  ⟨fun u s m => ⟨[],G,s,h,m,rfl⟩,fun _ _ m => ⟨[],G,h,m⟩⟩

lemma Made.mono (h : Made Z a H) (s : ∀ e ∈ Z, e ∈ Y) : Made Y a H :=
  ⟨fun u t m => let ⟨ρ,G,t,m,k,e⟩ := h.1 u t m; ⟨ρ,G,t,s _ m,k,e⟩,
    fun u v m => let ⟨ρ,G,m,k⟩ := h.2 u v m; ⟨ρ,G,s _ m,k⟩⟩

lemma Made.gap (B : Formula) : Made Z a (Cell.gap B : Slot).draw :=
  ⟨fun u s m => (Multiset.notMem_zero _ m).elim,
    fun u v m => (m.elim (Multiset.notMem_zero _) (Multiset.notMem_zero _)).elim⟩

lemma Made.blank (h : x.val = none) : Made Z a x.draw := by
  cases x with
  | gap B => exact .gap B
  | hit => cases h

lemma Made.add (h : AddCell x y z) (i : Made Z a x.draw) (j : Made Z a y.draw) : Made Z a z.draw := by
  rw [h.draw]
  constructor
  · intro u s m
    rcases Multiset.mem_add.mp m with m|m
    · exact i.1 u s m
    · exact j.1 u s m
  · intro u v m
    rcases linked_merge.mp m with m|m
    · exact i.2 u v m
    · exact j.2 u v m

lemma Made.par (i : (a,[false],x.draw) ∈ Z) (j : (a,[true],y.draw) ∈ Z) :
    Made Z a (Compound.par x y).draw := by
  rw [par_draw]
  constructor
  · intro u s m
    rcases PWS.LKStar.Units.Structural.Derivation.fork_record m with ⟨t,e,w⟩|⟨t,e,w⟩
    · exact ⟨_,_,t,i,w,e.symm⟩
    · exact ⟨_,_,t,j,w,e.symm⟩
  · intro u v m
    rcases linked_fork.mp m with m|m|⟨h,_⟩
    · exact ⟨_,_,i,m⟩
    · exact ⟨_,_,j,m⟩
    · cases h

/-- The place of a label. K are the first roots of the target, and the others follow. -/
def spotOf (K : List ℕ) : ℕ ⊕ ℕ → ℕ
  | .inl t => K.idxOf t
  | .inr i => K.length + i

variable {K : List ℕ} {R : ℕ → Slot} {D : Rows} {k : ℕ × Path → ℕ × Path}

/-- One lemma for all routes of the program. -/
theorem drawn_gather (d : Drawn A (Z.map fun e => e.2.2)) (nd : K.Nodup)
    (hk : ∀ n a ρ G s, Z[n]? = some (a,ρ,G) → k (n,s) = (spotOf K a,ρ ++ s))
    (kin : ∀ t ρ G, (.inl t,ρ,G) ∈ Z → t ∈ K ∧ Under G (R t).draw)
    (kout : ∀ t ∈ K, Made Z (.inl t) (R t).draw)
    (cin : ∀ i ρ G, (.inr i,ρ,G) ∈ Z → ∃ x, D[i]? = some x ∧ Under G x.draw)
    (cout : ∀ i x, D[i]? = some x → Made Z (.inr i) x.draw) :
    Drawn (A.move k) ((K.map R ++ D).map Cell.draw) := by
  have into (a ρ G) (m : (a,ρ,G) ∈ Z) : ∃ x ∈ K.map R ++ D, Under G x.draw := by
    cases a with
    | inl t =>
      obtain ⟨i,j⟩ := kin t ρ G m
      exact ⟨R t,List.mem_append_left _ (List.mem_map_of_mem i),j⟩
    | inr i =>
      obtain ⟨x,e,j⟩ := cin i ρ G m
      exact ⟨x,List.mem_append_right _ (List.mem_of_getElem? e),j⟩
  have back (n : ℕ) (x : Slot) (e : (K.map R ++ D)[n]? = some x) :
      ∃ a, spotOf K a = n ∧ Made Z a x.draw := by
    rcases Nat.lt_or_ge n K.length with q|q
    · rw [List.getElem?_append_left (by simpa using q),List.getElem?_map,
        List.getElem?_eq_getElem q] at e
      obtain rfl := Option.some.inj e
      exact ⟨.inl K[n],nd.idxOf_getElem _ q,kout _ (List.getElem_mem q)⟩
    · rw [List.getElem?_append_right (by simpa using q)] at e
      refine ⟨.inr (n - (K.map R).length),?_,cout _ _ e⟩
      change K.length + (n - (K.map R).length) = n
      rw [List.length_map]; omega
  refine d.change k (fun u => ⟨?_,?_⟩) (fun u v => ⟨?_,?_⟩) ?_
  · rintro ⟨G,m,i⟩
    obtain ⟨⟨a,ρ,G⟩,w,rfl⟩ := List.mem_map.mp m
    obtain ⟨x,j,o⟩ := into a ρ G w
    exact ⟨x.draw,List.mem_map_of_mem j,o.1 u i⟩
  · rintro ⟨H,m,i⟩
    obtain ⟨x,w,rfl⟩ := List.mem_map.mp m
    obtain ⟨n,e⟩ := List.mem_iff_getElem?.mp w
    obtain ⟨a,_,o⟩ := back n x e
    obtain ⟨s,i⟩ := mem_support.mp i
    obtain ⟨ρ,G,t,m,j,_⟩ := o.1 u s i
    exact ⟨G,List.mem_map_of_mem (f:=fun e : Mail => e.2.2) m,mem_support.mpr ⟨t,j⟩⟩
  · rintro ⟨G,m,i⟩
    obtain ⟨⟨a,ρ,G⟩,w,rfl⟩ := List.mem_map.mp m
    obtain ⟨x,j,o⟩ := into a ρ G w
    exact ⟨x.draw,List.mem_map_of_mem j,o.2 u v i⟩
  · rintro ⟨H,m,i⟩
    obtain ⟨x,w,rfl⟩ := List.mem_map.mp m
    obtain ⟨n,e⟩ := List.mem_iff_getElem?.mp w
    obtain ⟨a,_,o⟩ := back n x e
    obtain ⟨ρ,G,m,j⟩ := o.2 u v i
    exact ⟨G,List.mem_map_of_mem (f:=fun e : Mail => e.2.2) m,j⟩
  · rintro u ⟨n,s⟩ ⟨H,m,i⟩
    obtain ⟨x,w,rfl⟩ := Option.map_eq_some_iff.mp ((List.getElem?_map ..).symm.trans m)
    obtain ⟨a,q,o⟩ := back n x w
    obtain ⟨ρ,G,t,m,j,e⟩ := o.1 u s i
    obtain ⟨j',m⟩ := List.mem_iff_getElem?.mp m
    refine ⟨(j',t),⟨G,?_,j⟩,?_⟩
    · rw [List.getElem?_map,m]; rfl
    · rw [hk _ _ _ _ t m,q,e]

/-! ## Blocks of rows -/

/-- The rows U of one premise followed by its copy of the context. Row t goes to the root a t of the
conclusion, at the path ρ t. -/
def block (U : List ℕ) (a : ℕ → ℕ) (ρ : ℕ → Path) (R : ℕ → Slot) (D : Rows) : List Mail :=
  U.map (fun t => (.inl (a t),ρ t,(R t).draw)) ++ D.zipIdx.map fun p => (.inr p.2,[],p.1.draw)

section
variable {U : List ℕ} {a : ℕ → ℕ} {ρ : ℕ → Path} {σ : Path} {e : ℕ ⊕ ℕ}

lemma block_draw (U : List ℕ) (a : ℕ → ℕ) (ρ : ℕ → Path) (R : ℕ → Slot) (D : Rows) :
    ((block U a ρ R D).map fun e => e.2.2) = (U.map R ++ D).map Cell.draw := by
  rw [block,List.map_append,List.map_append,List.map_map,List.map_map,List.map_map]
  congr 1
  conv_rhs => rw [← List.zipIdx_map_fst 0 D,List.map_map]
  rfl

@[simp] lemma block_length : (block U a ρ R D).length = U.length + D.length := by simp [block]

lemma block_left {t : ℕ} : (.inl t,σ,G) ∈ block U a ρ R D ↔
    ∃ i ∈ U, a i = t ∧ ρ i = σ ∧ (R i).draw = G := by
  simp only [block,List.mem_append,List.mem_map,Prod.mk.injEq,Sum.inl.injEq,reduceCtorEq,false_and,
    and_false,exists_false,or_false]

lemma block_right {i : ℕ} : (.inr i,σ,G) ∈ block U a ρ R D ↔ σ = [] ∧ ∃ x, D[i]? = some x ∧ G = x.draw := by
  simp only [block,List.mem_append,List.mem_map,Prod.mk.injEq,Sum.inr.injEq,reduceCtorEq,false_and,
    and_false,exists_false,false_or]
  constructor
  · rintro ⟨⟨x,j⟩,m,rfl,rfl,rfl⟩
    exact ⟨rfl,x,List.mem_zipIdx_iff_getElem?.mp m,rfl⟩
  · rintro ⟨rfl,x,m,rfl⟩
    exact ⟨(x,i),List.mem_zipIdx_iff_getElem?.mpr m,rfl,rfl,rfl⟩

/-- The row at position n of a block. -/
lemma block_at {n : ℕ} (h : (block U a ρ R D)[n]? = some (e,σ,G)) :
    (∃ t, U[n]? = some t ∧ e = .inl (a t) ∧ σ = ρ t) ∨
      (U[n]? = none ∧ U.length ≤ n ∧ e = .inr (n - U.length) ∧ σ = []) := by
  rcases Nat.lt_or_ge n U.length with q|q
  · rw [block,List.getElem?_append_left (by simpa using q),List.getElem?_map,
      List.getElem?_eq_getElem q] at h
    obtain ⟨rfl,rfl,_⟩ : .inl (a U[n]) = e ∧ ρ U[n] = σ ∧ (R U[n]).draw = G := by simpa using h
    exact .inl ⟨_,List.getElem?_eq_getElem q,rfl,rfl⟩
  · rw [block,List.getElem?_append_right (by simpa using q),List.getElem?_map,List.length_map] at h
    obtain ⟨⟨x,j⟩,h',h⟩ := Option.map_eq_some_iff.mp h
    rw [List.getElem?_zipIdx] at h'
    obtain ⟨x',_,h'⟩ := Option.map_eq_some_iff.mp h'
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h'
    obtain ⟨rfl,rfl,_⟩ : .inr (0 + (n - U.length)) = e ∧ [] = σ ∧ x'.draw = G := by simpa using h
    exact .inr ⟨List.getElem?_eq_none q,q,by simp,rfl⟩

/-- The function `place` of the program sends each row of a block to its label. -/
lemma place_block {n : ℕ} (h : (block U id (fun _ => []) R D)[n]? = some (e,σ,G)) :
    place K U n = (spotOf K e,[]) ∧ σ = [] := by
  unfold place
  rcases block_at h with ⟨t,q,rfl,rfl⟩|⟨q,_,rfl,rfl⟩ <;> rw [q] <;> exact ⟨rfl,rfl⟩

end

lemma append_block {o : ℕ} (h : (Z ++ Y)[o]? = some (a,[],G)) :
    (o < Z.length ∧ Z[o]? = some (a,[],G)) ∨
    (Z.length ≤ o ∧ Y[o - Z.length]? = some (a,[],G)) := by
  rcases Nat.lt_or_ge o Z.length with q|q
  · rw [List.getElem?_append_left q] at h; exact .inl ⟨q,h⟩
  · rw [List.getElem?_append_right q] at h; exact .inr ⟨q,h⟩

/-! ## Contexts -/

lemma fold_get {p q r : Rows} (h : Fold p q r) {i : ℕ} {z : Slot} (e : r[i]? = some z) :
    ∃ x y, p[i]? = some x ∧ q[i]? = some y ∧ AddCell x y z := by
  induction h generalizing i with
  | nil => simp at e
  | cons a _ ih =>
    cases i with
    | zero => obtain rfl := Option.some.inj e; exact ⟨_,_,rfl,rfl,a⟩
    | succ i => exact ih (by simpa using e)

lemma fold_get' {p q r : Rows} (h : Fold p q r) {i : ℕ} {x y : Slot} (e : p[i]? = some x)
    (f : q[i]? = some y) : ∃ z, r[i]? = some z ∧ AddCell x y z := by
  induction h generalizing i with
  | nil => simp at e
  | cons a _ ih =>
    cases i with
    | zero =>
      obtain rfl := Option.some.inj e
      obtain rfl := Option.some.inj f
      exact ⟨_,rfl,a⟩
    | succ i => exact ih (by simpa using e) (by simpa using f)

lemma fold_length {p q r : Rows} (h : Fold p q r) : p.length = r.length ∧ q.length = r.length := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | cons _ _ ih => simp [ih.1,ih.2]

/-! ## Rows by number -/

/-- The row of p that belongs to the number k in the list U. -/
def look (U : List ℕ) (p : Rows) (k : ℕ) : Slot := p.getD (U.idxOf k) (.gap .bot)

lemma look_map {U : List ℕ} {p : Rows} (n : U.Nodup) (h : U.length = p.length) :
    U.map (look U p) = p := by
  apply List.ext_getElem (by simpa using h)
  intro i a b
  rw [List.getElem_map,look,n.idxOf_getElem]
  simp [b]

/-- Rearrange marked rows that are given by numbers. -/
lemma route_index {I J : List ℕ} (e : I.Perm J) (c : ℕ → Slot) (b : ℕ → Bool) (R : ℕ → Slot)
    (ty : ∀ k ∈ I, b k = false → (R k).ty = (c k).ty) :
    Route (I.map fun k => (c k,b k)) (J.map fun k => (c k,b k))
      ((I.filter fun k => !b k).map R) ((J.filter fun k => !b k).map R) := by
  let T : ℕ → Ticket := fun k => ((c k,b k),if b k then none else some (R k))
  have res (L : List ℕ) : (L.map T).filterMap Prod.snd = (L.filter fun k => !b k).map R := by
    induction L with
    | nil => rfl
    | cons k L i =>
      cases h : b k
      · simp [T,h,i]
      · simp [T,h,i]
  refine ⟨I.map T,J.map T,e.map T,?_,?_,?_,res I,res J⟩
  · intro p m
    obtain ⟨k,w,rfl⟩ := List.mem_map.mp m
    cases h : b k
    · have e : T k = ((c k,false),some (R k)) := by simp [T,h]
      rw [e]
      exact ⟨rfl,ty k w h⟩
    · have e : T k = ((c k,true),none) := by simp [T,h]
      rw [e]
      exact rfl
  · rw [List.map_map]; rfl
  · rw [List.map_map]; rfl

end PWS.LKStar.Units.Structural.Program.Check
