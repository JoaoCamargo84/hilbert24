import ProofsWithoutSyntax.LKStarG12Joins

/-!
# b4 · Vertices without skew lifts

`settle` removes vertices until every one has its lifts. What remains is the core of the figure, the
greatest part that satisfies the lifting condition.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Program.Check

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar (Path Token Graph)
open PWS.LKStar.Units (Formula Seq fmPath fmPath_injective toFm)
open PWS.LKStar.Graph (mem_support)
open PWS.LKStar.Units.Structural.Compound (Cell Rows Slot ctx Sound)
open PWS.LKStar.Units.Structural.Gentzen (typed_row)
open PWS.LKStar.Units.Structural.Derivation (Figure Drawn)
open PWS.LKStar.Units.Structural.Derivation.Figure (Near Lifts safe safe_lifts safe_greatest)

variable {g g' : Sheet} {A : Formula} {L L' : Seq} {u v : Name}

/-! ## Leaves -/

lemma leaves_iff {σ : Path} : σ ∈ Sheet.leaves A ↔ ∃ a : (toFm A).toGraph.V, fmPath A a = σ := by
  induction A generalizing σ with
  | top | bot =>
    change σ ∈ [[]] ↔ _
    rw [List.mem_singleton]
    exact ⟨fun h => ⟨(),h.symm⟩,fun ⟨_,h⟩ => h.symm⟩
  | lit a b =>
    change σ ∈ [[]] ↔ _
    rw [List.mem_singleton]
    cases b <;> exact ⟨fun h => ⟨(),h.symm⟩,fun ⟨_,h⟩ => h.symm⟩
  | conj A B i j | disj A B i j =>
    change σ ∈ (Sheet.leaves A).map (false :: ·) ++ (Sheet.leaves B).map (true :: ·) ↔ _
    rw [List.mem_append,List.mem_map,List.mem_map]
    constructor
    · rintro (⟨τ,m,rfl⟩|⟨τ,m,rfl⟩)
      · obtain ⟨a,rfl⟩ := i.mp m; exact ⟨.inl a,rfl⟩
      · obtain ⟨a,rfl⟩ := j.mp m; exact ⟨.inr a,rfl⟩
    · rintro ⟨a|a,rfl⟩
      · exact .inl ⟨_,i.mpr ⟨a,rfl⟩,rfl⟩
      · exact .inr ⟨_,j.mpr ⟨a,rfl⟩,rfl⟩

lemma joined_iff (a b : (toFm A).toGraph.V) :
    Sheet.joined A (fmPath A a) (fmPath A b) = true ↔ (toFm A).toGraph.G.Adj a b := by
  induction A with
  | top | bot => exact iff_of_false (by simp [Sheet.joined]) (fun h => h.ne (Subsingleton.elim (α:=Unit) _ _))
  | lit n s =>
    cases s <;> exact iff_of_false (by simp [Sheet.joined]) (fun h => h.ne (Subsingleton.elim (α:=Unit) _ _))
  | conj A B i j =>
    rcases a with a|a <;> rcases b with b|b
    · exact i a b
    · exact iff_of_true rfl trivial
    · exact iff_of_true rfl trivial
    · exact j a b
  | disj A B i j =>
    rcases a with a|a <;> rcases b with b|b
    · exact i a b
    · exact iff_of_false (by intro h; cases h) id
    · exact iff_of_false (by intro h; cases h) id
    · exact j a b

/-! ## Lost vertices -/

/-- Every vertex lies at a leaf of its formula, edges stay over one root, and mates are mutual. -/
structure Placed (g : Sheet) : Prop where
  path : ∀ u ∈ g.vs, ∃ A, g.seq[g.root u]? = some A ∧ ∃ a, fmPath A a = (g.site u).2
  near : ∀ u ∈ g.vs, ∀ v ∈ g.vs, g.adj u v = true → g.root u = g.root v
  back : ∀ u ∈ g.vs, ∀ v, g.mate u = some v → v ∈ g.vs ∧ g.mate v = some u
  other : ∀ u ∈ g.vs, ∀ v, g.mate u = some v → v ≠ u

lemma lost_iff (pl : Placed g) (m : u ∈ g.vs) : g.lost u = true ↔ ∃ t, Near g.seq (g.site u) t ∧
    ∀ v ∈ g.vs, g.adj u v = true → Near g.seq (g.site v) t := by
  obtain ⟨A,e,a,ha⟩ := pl.path u m
  have hh : g.lost u = (Sheet.leaves A).any fun z => Sheet.joined A (g.site u).2 z &&
      g.vs.all fun v => !g.adj u v || Sheet.joined A (g.site v).2 z := by
    unfold Sheet.lost; rw [e]
  rw [hh,List.any_eq_true]
  simp only [Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true']
  constructor
  · rintro ⟨z,mz,j,all⟩
    obtain ⟨b,rfl⟩ := leaves_iff.mp mz
    rw [← ha] at j
    refine ⟨(g.root u,fmPath A b),⟨rfl,A,e,a,b,ha,rfl,(joined_iff a b).mp j⟩,fun v mv av => ?_⟩
    have r := pl.near u m v mv av
    obtain ⟨B,e',c,hc⟩ := pl.path v mv
    obtain rfl : A = B := by rw [← r,e] at e'; exact Option.some.inj e'
    have k := (all v mv).resolve_left (by simp [av])
    rw [← hc] at k
    exact ⟨r.symm,A,e',c,b,hc,rfl,(joined_iff c b).mp k⟩
  · rintro ⟨t,⟨r,B,e',a',b,ha',hb,ad⟩,all⟩
    obtain rfl : A = B := Option.some.inj (e.symm.trans e')
    refine ⟨t.2,leaves_iff.mpr ⟨b,hb⟩,?_,fun v mv => ?_⟩
    · rw [← ha',← hb]; exact (joined_iff a' b).mpr ad
    · by_cases av : g.adj u v = true
      · right
        obtain ⟨r',C,e₂,c,b',hc,hb',ad'⟩ := all v mv av
        have q := pl.near u m v mv av
        obtain rfl : A = C := by
          change g.seq[g.root v]? = _ at e₂
          rw [← q,e] at e₂; exact Option.some.inj e₂
        rw [← hc,← hb']; exact (joined_iff c b').mpr ad'
      · exact .inl (by simpa using av)

/-- What `settle` leaves is the greatest part with all lifts. -/
theorem settle_safe (pl : Placed g) {n : ℕ} (h : Sheet.settle n g = some g') :
    ∃ vs, g' = { g with vs := vs } ∧ (∀ u ∈ vs, u ∈ g.vs) ∧
      ∀ u (m : u ∈ g.vs), u ∈ vs ↔ (⟨u,m⟩ : (fig g).V) ∈ safe g.seq (fig g) := by
  suffices ∀ (n : ℕ) (vs : List Name), Sheet.settle n { g with vs := vs } = some g' →
      (∀ u ∈ vs, u ∈ g.vs) → (∀ u ∈ vs, ∀ v, g.mate u = some v → v ∈ vs) →
      (∀ u (m : u ∈ g.vs), (⟨u,m⟩ : (fig g).V) ∈ safe g.seq (fig g) → u ∈ vs) →
      ∃ vs, g' = { g with vs := vs } ∧ (∀ u ∈ vs, u ∈ g.vs) ∧
        ∀ u (m : u ∈ g.vs), u ∈ vs ↔ (⟨u,m⟩ : (fig g).V) ∈ safe g.seq (fig g) from
    this n g.vs h (fun _ m => m) (fun u m v e => (pl.back u m v e).1) (fun _ m _ => m)
  clear h
  have sl := safe_lifts g.seq (fig g)
  intro n
  induction n with
  | zero => intro vs h; cases h
  | succ n ih =>
    intro vs h sub mates big
    have pl₀ : Placed { g with vs := vs } := ⟨fun u m => pl.path u (sub u m),
      fun u m v k => pl.near u (sub u m) v (sub v k),
      fun u m v e => ⟨mates u m v e,(pl.back u (sub u m) v e).2⟩,
      fun u m v e => pl.other u (sub u m) v e⟩
    have lost (u) (m : u ∈ vs) := lost_iff (g:={ g with vs := vs }) pl₀ m
    unfold Sheet.settle at h
    split_ifs at h with any
    · refine ih _ h (fun u m => sub u (List.mem_filter.mp m).1) ?_ ?_
      · intro u m v e
        obtain ⟨m,k⟩ := List.mem_filter.mp m
        have b := (pl.back u (sub u m) v e).2
        refine List.mem_filter.mpr ⟨mates u m v e,?_⟩
        simp only [Sheet.gone,e,b,Bool.not_or,Bool.and_eq_true,Bool.not_eq_true'] at k ⊢
        exact ⟨k.2,k.1⟩
      · intro u m s
        have none (u) (m : u ∈ g.vs) (s : (⟨u,m⟩ : (fig g).V) ∈ safe g.seq (fig g)) :
            Sheet.lost { g with vs := vs } u = false := by
          by_contra k
          obtain ⟨t,a,b⟩ := (lost u (big u m s)).mp (by simpa using k)
          obtain ⟨v,i,j,o⟩ := sl.2 ⟨u,m⟩ s t a
          exact o (b v.1 (big v.1 v.2 i) j)
        refine List.mem_filter.mpr ⟨big u m s,?_⟩
        simp only [Sheet.gone,Bool.not_or,Bool.and_eq_true,Bool.not_eq_true']
        refine ⟨none u m s,?_⟩
        cases e : g.mate u with
        | none => rfl
        | some v => exact none v (pl.back u m v e).1 (sl.1 ⟨u,m⟩ s ⟨v,_⟩ (.inr e))
    · obtain rfl := Option.some.inj h
      refine ⟨vs,rfl,sub,fun u m => ⟨fun k => ?_,big u m⟩⟩
      have li : Lifts g.seq (fig g) {x | x.1 ∈ vs} := by
        constructor
        · rintro ⟨u,m⟩ k ⟨v,m'⟩ (e|e)
          · obtain rfl : u = v := e
            exact k
          · exact mates u k v e
        · rintro ⟨u,m⟩ k t a
          by_contra no
          refine any (List.any_eq_true.mpr ⟨u,k,?_⟩)
          have : Sheet.lost { g with vs := vs } u = true := (lost u k).mpr ⟨t,a,fun v mv av => by
            by_contra o
            exact no ⟨⟨v,sub v mv⟩,mv,av,o⟩⟩
          simp only [Sheet.gone,this,Bool.true_or]
      exact safe_greatest li k

/-- The sheet that `settle` returns is the core of its input. -/
theorem settle_core (pl : Placed g) {n : ℕ} (h : Sheet.settle n g = some g') :
    g'.seq = g.seq ∧ Closed g' ∧ ((fig g).core g.seq).Iso (fig g') := by
  obtain ⟨vs,rfl,sub,m⟩ := settle_safe pl h
  have sl := safe_lifts g.seq (fig g)
  refine ⟨rfl,fun u i v e => ?_,?_⟩
  · obtain ⟨a,b⟩ := pl.back u (sub u i) v e
    refine ⟨(m v a).mpr (sl.1 _ ((m u (sub u i)).mp i) ⟨v,a⟩ (.inr e)),?_⟩
    exact pl.other u (sub u i) v e
  · refine ⟨Equiv.ofBijective (fun u => ⟨u.1.1,(m u.1.1 u.1.2).mpr u.2⟩) ⟨fun u v e => ?_,fun u => ?_⟩,
      fun u v => .rfl,fun u v => .rfl,fun u => rfl⟩
    · exact Subtype.ext (Subtype.ext (congrArg (fun u : {u // u ∈ vs} => u.1) e))
    · exact ⟨⟨⟨u.1,sub u.1 u.2⟩,(m u.1 (sub u.1 u.2)).mp u.2⟩,rfl⟩

/-! ## Figures with vertices at leaves -/

/-- The vertices lie at leaves of L, edges stay over one root, and colours are symmetric. -/
structure Seated (L : Seq) (A : Figure ℕ) : Prop where
  leaf : ∀ u, ∃ C, L[(A.spot u).1]? = some C ∧ ∃ a, fmPath C a = (A.spot u).2
  near : ∀ u v, A.adj u v → (A.spot u).1 = (A.spot v).1
  symm : ∀ u v, A.same u v → A.same v u

variable {F G : Figure ℕ} {M : Seq} {C D : Formula}

lemma placed_of (c : Closed g) (h : Seated g.seq (fig g)) : Placed g := by
  refine ⟨fun u m => h.leaf ⟨u,m⟩,fun u m v n e => h.near ⟨u,m⟩ ⟨v,n⟩ e,fun u m v e => ?_,
    fun u m v e => (c u m v e).2⟩
  obtain ⟨n,o⟩ := c u m v e
  exact ⟨n,(h.symm ⟨u,m⟩ ⟨v,n⟩ (.inr e)).resolve_left o⟩

lemma seated_rows {l : Rows} (d : Drawn F (l.map Cell.draw)) (s : Sound l) : Seated (ctx l) F := by
  obtain ⟨n,d⟩ := d
  obtain ⟨name,t⟩ := typed_row s
  refine ⟨fun u => ?_,fun u v h => near_row d h,fun u v h => (d.same v u).mpr ((d.same u v).mp h).symm⟩
  obtain ⟨G,m,k⟩ := (d.range (n u)).mpr ⟨u,rfl⟩
  obtain ⟨x,w,rfl⟩ := List.mem_map.mp m
  obtain ⟨i,e⟩ := List.mem_iff_getElem?.mp w
  obtain ⟨σ,k⟩ := mem_support.mp k
  rw [d.spot u (i,σ) (rec_row.mpr ⟨x,e,k⟩)]
  obtain ⟨a,h,_⟩ := (t x w).typed k
  exact ⟨x.ty,by rw [ctx,List.getElem?_map,e]; rfl,a,h⟩

lemma Seated.iso (h : Seated L F) (i : F.Iso G) : Seated L G := by
  obtain ⟨e,a,b,c⟩ := i.symm
  refine ⟨fun u => ?_,fun u v k => ?_,fun u v k => (b _ _).mpr (h.symm _ _ ((b _ _).mp k))⟩
  · rw [← c u]; exact h.leaf _
  · rw [← c u,← c v]; exact h.near _ _ ((a _ _).mp k)

/-- The roots are renumbered. The formulas over occupied roots stay the same. -/
structure Renames (L L' : Seq) (F : Figure ℕ) (k : ℕ × Path → ℕ × Path) (e : ℕ → ℕ) : Prop where
  path : ∀ u, k (F.spot u) = (e (F.spot u).1,(F.spot u).2)
  type : ∀ u, L'[e (F.spot u).1]? = L[(F.spot u).1]?

lemma Seated.move {k : ℕ × Path → ℕ × Path} {e : ℕ → ℕ} (h : Seated L F) (r : Renames L L' F k e) :
    Seated L' (F.move k) := by
  refine ⟨fun (u : F.V) => ?_,fun (u v : F.V) m => ?_,h.symm⟩
  · change ∃ C, L'[(k (F.spot u)).1]? = some C ∧ ∃ a, fmPath C a = (k (F.spot u)).2
    rw [r.path]; change ∃ C, L'[e (F.spot u).1]? = some C ∧ _
    rw [r.type]; exact h.leaf u
  · change (k (F.spot u)).1 = (k (F.spot v)).1
    rw [r.path,r.path]; exact congrArg e (h.near u v m)

lemma Seated.fuse (h : Seated (C :: L) F) (k : Seated (D :: M) G) :
    Seated (.conj C D :: (L ++ M)) (F.fuse L.length G) := by
  refine ⟨?_,?_,?_⟩
  · rintro (u|u)
    · obtain ⟨E,e,a,q⟩ := h.leaf u
      change ∃ E, (_ :: _)[(Derivation.enter false 0 (F.spot u)).1]? = some E ∧
        ∃ a, fmPath E a = (Derivation.enter false 0 (F.spot u)).2
      generalize F.spot u = s at e q ⊢
      obtain ⟨i,σ⟩ := s
      cases i with
      | zero =>
        obtain rfl := Option.some.inj e
        exact ⟨_,rfl,.inl a,congrArg (List.cons false) q⟩
      | succ i =>
        change L[i]? = some E at e
        refine ⟨E,?_,a,q⟩
        change (_ :: (L ++ M))[0 + i + 1]? = _
        rw [List.getElem?_cons_succ,Nat.zero_add,List.getElem?_append_left (List.getElem?_eq_some_iff.mp e).1]
        exact e
    · obtain ⟨E,e,a,q⟩ := k.leaf u
      change ∃ E, (_ :: _)[(Derivation.enter true L.length (G.spot u)).1]? = some E ∧
        ∃ a, fmPath E a = (Derivation.enter true L.length (G.spot u)).2
      generalize G.spot u = s at e q ⊢
      obtain ⟨i,σ⟩ := s
      cases i with
      | zero =>
        obtain rfl := Option.some.inj e
        exact ⟨_,rfl,.inr a,congrArg (List.cons true) q⟩
      | succ i =>
        change M[i]? = some E at e
        refine ⟨E,?_,a,q⟩
        change (_ :: (L ++ M))[L.length + i + 1]? = _
        rw [List.getElem?_cons_succ,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
        exact e
  · have z (b n) (s : ℕ × Path) (e : s.1 = 0) : (Derivation.enter b n s).1 = 0 := by
      rcases s with ⟨i,σ⟩
      obtain rfl : i = 0 := e
      rfl
    have w (b n) (s t : ℕ × Path) (e : s.1 = t.1) :
        (Derivation.enter b n s).1 = (Derivation.enter b n t).1 := by
      rcases s with ⟨i,σ⟩
      rcases t with ⟨j,τ⟩
      obtain rfl : i = j := e
      cases i <;> rfl
    rintro (u|u) (v|v) e
    · exact w _ _ _ _ (h.near u v e)
    · exact e.1.trans e.2.symm
    · exact e.2.trans e.1.symm
    · exact w _ _ _ _ (k.near u v e)
  · rintro (u|u) (v|v) e
    · exact h.symm u v e
    · exact e.elim
    · exact e.elim
    · exact k.symm u v e

/-- Renumbering the roots commutes with the deletion of vertices. -/
theorem core_move {k : ℕ × Path → ℕ × Path} {e : ℕ → ℕ} (h : Seated L F) (r : Renames L L' F k e) :
    ((F.core L).move k).Iso ((F.move k).core L') := by
  have nr (u v : F.V) (q : (F.spot v).1 = (F.spot u).1) (τ : Path) :
      Near L' ((F.move k).spot v) (e (F.spot u).1,τ) ↔ Near L (F.spot v) ((F.spot u).1,τ) := by
    change Near L' (k (F.spot v)) _ ↔ _
    rw [r.path]
    unfold Figure.Near
    constructor
    · rintro ⟨-,A,a,b⟩
      exact ⟨q,A,(r.type v).symm.trans a,b⟩
    · rintro ⟨-,A,a,b⟩
      exact ⟨congrArg e q,A,(r.type v).trans a,b⟩
  have li (K : Set F.V) : Lifts L F K ↔ Lifts L' (F.move k) K := by
    constructor
    · rintro ⟨a,b⟩
      refine ⟨a,fun (u : F.V) m t n => ?_⟩
      have t₁ : t = (e (F.spot u).1,t.2) := by
        refine Prod.ext ?_ rfl
        have := n.1
        change (k (F.spot u)).1 = t.1 at this
        rw [r.path] at this; exact this.symm
      rw [t₁] at n ⊢
      obtain ⟨v,i,j,o⟩ := b u m _ ((nr u u rfl _).mp n)
      exact ⟨v,i,j,fun c => o ((nr u v (h.near u v j).symm _).mp c)⟩
    · rintro ⟨a,b⟩
      refine ⟨a,fun u m t n => ?_⟩
      have t₁ : t = ((F.spot u).1,t.2) := Prod.ext n.1.symm rfl
      rw [t₁] at n ⊢
      obtain ⟨v,i,j,o⟩ := b u m _ ((nr u u rfl _).mpr n)
      exact ⟨v,i,j,fun c => o ((nr u v (h.near u v j).symm _).mpr c)⟩
  have sa : safe L F = safe L' (F.move k) := by
    ext u
    exact ⟨fun ⟨K,a,b⟩ => ⟨K,(li K).mp a,b⟩,fun ⟨K,a,b⟩ => ⟨K,(li K).mpr a,b⟩⟩
  exact ⟨Equiv.subtypeEquivRight fun u => Set.ext_iff.mp sa u,fun _ _ => .rfl,fun _ _ => .rfl,fun _ => rfl⟩

end PWS.LKStar.Units.Structural.Program.Check
