import ProofsWithoutSyntax.LKStarG12Parts

/-!
# b4 · The opening found by the program

The first root that can be opened is a disjunction or has several copies. The sheet after the step is
drawn by the opened rows, and these rows are sound again.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Program.Check

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar (Path Token Graph Expansion)
open PWS.LKStar.Graph (Linked merge fork mem_support support_merge linked_merge linked_fork support_fork)
open PWS.LKStar.Units (Formula)
open PWS.LKStar.Units.Structural.Perm (Val)
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Compound (Cell Rows Slot ctx ends live Sound ends_app ends_cons ctx_app
  ctx_cons AddCell live_app live_hit)
open PWS.LKStar.Units.Structural.Derivation (Figure Drawn Named inks links recs recs_ink inks_ends)

variable {p q : Sheet} {l m l₁ l₂ : Rows} {x y s : Slot} {F : (fig p).V → Token ℕ}

/-! ## Rows with a common vertex -/

/-- A vertex lies over one row only. -/
lemma root_of (d : Named (fig p) (l.map Cell.draw) F) {a : (fig p).V} {n : ℕ} (e : l[n]? = some x)
    (m : F a ∈ x.draw.support) : p.root a.1 = n := by
  obtain ⟨σ,m⟩ := mem_support.mp m
  exact congrArg Prod.fst (d.spot a (n,σ) (rec_row.mpr ⟨x,e,m⟩))

lemma over_root (d : Named (fig p) (l.map Cell.draw) F) (a : (fig p).V) (e : l[p.root a.1]? = some x) :
    F a ∈ x.draw.support := by
  obtain ⟨y,e',k⟩ := rec_row.mp (d.here a)
  obtain rfl := Option.some.inj (e.symm.trans e')
  exact mem_support.mpr ⟨_,k⟩

/-- An edge at a vertex over row n is an edge of this row. -/
lemma edge_of (d : Named (fig p) (l.map Cell.draw) F) {a b : (fig p).V} {n : ℕ} (e : l[n]? = some x)
    (m : F a ∈ x.draw.support) (h : p.adj a.1 b.1 = true) : x.draw.Linked (F a) (F b) := by
  obtain ⟨G,w,k⟩ := (d.adj a b).mp h
  obtain ⟨y,w',rfl⟩ := List.mem_map.mp w
  obtain ⟨j,e'⟩ := List.mem_iff_getElem?.mp w'
  have o := (root_of d e' (draw_closed y k).1).symm.trans (root_of d e m)
  subst o
  obtain rfl := Option.some.inj (e.symm.trans e')
  exact k

lemma edge_in (d : Named (fig p) (l.map Cell.draw) F) {a b : (fig p).V} {n : ℕ} (e : l[n]? = some x)
    (h : x.draw.Linked (F a) (F b)) : p.adj a.1 b.1 = true :=
  (d.adj a b).mpr ⟨_,List.mem_map_of_mem (List.mem_of_getElem? e),h⟩

lemma vertex_of (d : Named (fig p) (l.map Cell.draw) F) {u : Token ℕ} {n : ℕ} (e : l[n]? = some x)
    (m : u ∈ x.draw.support) : ∃ a, F a = u :=
  (d.range u).mp ⟨_,List.mem_map_of_mem (List.mem_of_getElem? e),m⟩

/-! ## Both openings -/

/-- The rows l₁ ++ s :: l₂ were opened to l₁ ++ x :: y :: l₂. -/
def Opens (or : Bool) (x y s : Slot) : Prop :=
  (or = true ∧ s = Compound.par x y) ∨ (or = false ∧ AddCell x y s ∧ x.val ≠ none ∧ y.val ≠ none)

lemma middle {l₁ l₂ : Rows} {s : Slot} : (l₁ ++ s :: l₂).Perm (s :: (l₁ ++ l₂)) := List.perm_middle

lemma middle_two {l₁ l₂ : Rows} {x y : Slot} : (l₁ ++ x :: y :: l₂).Perm (x :: y :: (l₁ ++ l₂)) :=
  List.perm_middle.trans (List.perm_middle.cons x)

/-- The two parts of an expansion with more than one term. -/
lemma cut_terms {α : Type} (E : Expansion α) {w : α} (m : w ∈ E.terms) (h : E.terms ≠ {w}) :
    ∃ R : Expansion α, E = Expansion.plus (Expansion.one w) R := by
  obtain ⟨t,e⟩ := Multiset.exists_cons_of_mem m
  refine ⟨⟨t,fun z => h (by rw [e,z]; rfl)⟩,?_⟩
  obtain ⟨T,n⟩ := E
  change T = w ::ₘ t at e
  subst e
  rfl

theorem draws_separate {A : Formula} {c : Contractible A} {E R : Tree ℕ A} {u : (fig p).V}
    (d : Draws p (l₁ ++ s :: l₂)) (f : Named (fig p) ((l₁ ++ s :: l₂).map Cell.draw) F)
    (hs : s = .hit ⟨A,contract c E R⟩) (so : Sound (l₁ ++ s :: l₂))
    (h : ∀ a : (fig p).V, (F a ∈ (extract A E).support → p.together A u.1 a.1 = true) ∧
      (F a ∈ (extract A R).support → p.together A u.1 a.1 = false)) :
    ∃ x y, Draws (p.duplicate l₁.length A (p.together A u.1)) (l₁ ++ x :: y :: l₂) ∧
      Sound (l₁ ++ x :: y :: l₂) ∧ Opens false x y s := by
  have g : contract c E R = Atomic.glue A E R := by cases c <;> rfl
  have a : AddCell (.hit ⟨A,E⟩ : Slot) (.hit ⟨A,R⟩) s := by
    rw [hs,g]; exact .plus _ _ _
  refine ⟨.hit ⟨A,E⟩,.hit ⟨A,R⟩,?_,?_,.inr ⟨rfl,a,by simp [Cell.val],by simp [Cell.val]⟩⟩
  · have t : s.ty = A := by rw [hs]; rfl
    subst t
    exact draws_duplicate d f a.draw ⟨rfl,rfl⟩ _ h
  · have w := so.perm middle
    rw [hs] at w
    obtain ⟨⟨n,r⟩,_⟩ := w
    exact Sound.perm (l:=.hit ⟨A,E⟩ :: .hit ⟨A,R⟩ :: (l₁ ++ l₂)) ⟨⟨n,Raw.unCtr r⟩,by simp⟩ middle_two.symm

lemma supp_live {A : Formula} (t : Tree ℕ A) : ∃ u, u ∈ (extract A t).support := extract_nonempty A t

lemma one_and {A B : Formula} (w : Tree ℕ A × Tree ℕ B) :
    extract (.conj A B) (Expansion.one w) = fork true (extract A w.1) (extract B w.2) :=
  PWS.LKStar.Graph.collect_one _ _

/-- Two vertices of one tensor copy are adjacent or have a common neighbour. -/
lemma tensor_same {A B : Formula} {w : Tree ℕ A × Tree ℕ B} {u a : (fig p).V}
    (f : Named (fig p) ((l₁ ++ s :: l₂).map Cell.draw) F)
    (hs : Under (extract (.conj A B) (Expansion.one w)) s.draw)
    (m : F u ∈ (extract (.conj A B) (Expansion.one w)).support)
    (k : F a ∈ (extract (.conj A B) (Expansion.one w)).support) :
    p.together (.conj A B) u.1 a.1 = true := by
  have e : (l₁ ++ s :: l₂)[l₁.length]? = some s := by simp
  have near {b : (fig p).V} (k : (extract (.conj A B) (Expansion.one w)).Linked (F u) (F b)) :
      p.adj u.1 b.1 = true := edge_in f e (hs.2 _ _ k)
  change (p.adj u.1 a.1 || p.vs.any fun w => p.adj u.1 w && p.adj w a.1) = true
  have two {v : Token ℕ} (h : (extract (.conj A B) (Expansion.one w)).Linked (F u) v)
      (h' : (extract (.conj A B) (Expansion.one w)).Linked v (F a)) :
      (p.adj u.1 a.1 || p.vs.any fun w => p.adj u.1 w && p.adj w a.1) = true := by
    have i : v ∈ s.draw.support :=
      hs.1 _ (draw_closed (.hit ⟨.conj A B,Expansion.one w⟩ : Slot) h).2
    obtain ⟨b,rfl⟩ := vertex_of f e i
    refine Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨b.1,b.2,?_⟩))
    exact Bool.and_eq_true_iff.mpr ⟨near h,edge_in f e (hs.2 _ _ h')⟩
  rw [one_and,support_fork,Multiset.mem_add] at m k
  rw [one_and] at two near
  rcases m with m|m <;> rcases k with k|k
  · obtain ⟨v,i⟩ := supp_live w.2
    exact two (linked_fork.mpr (.inr (.inr ⟨rfl,.inl ⟨m,i⟩⟩)))
      (linked_fork.mpr (.inr (.inr ⟨rfl,.inr ⟨k,i⟩⟩)))
  · exact Bool.or_eq_true_iff.mpr (.inl (near (linked_fork.mpr (.inr (.inr ⟨rfl,.inl ⟨m,k⟩⟩)))))
  · exact Bool.or_eq_true_iff.mpr (.inl (near (linked_fork.mpr (.inr (.inr ⟨rfl,.inr ⟨k,m⟩⟩)))))
  · obtain ⟨v,i⟩ := supp_live w.1
    exact two (linked_fork.mpr (.inr (.inr ⟨rfl,.inr ⟨i,m⟩⟩)))
      (linked_fork.mpr (.inr (.inr ⟨rfl,.inl ⟨i,k⟩⟩)))

/-- The copy of a tensor. -/
lemma tensor_copy {A B : Formula} {w : Tree ℕ A × Tree ℕ B} {R : Expansion (Tree ℕ A × Tree ℕ B)}
    {u : (fig p).V} (f : Named (fig p) ((l₁ ++ s :: l₂).map Cell.draw) F) (nd : s.draw.support.Nodup)
    (hs : s.draw = (extract (.conj A B) (Expansion.one w)).merge (extract (.conj A B) R))
    (m : F u ∈ (extract (.conj A B) (Expansion.one w)).support) (a : (fig p).V) :
    (F a ∈ (extract (.conj A B) (Expansion.one w)).support → p.together (.conj A B) u.1 a.1 = true) ∧
      (F a ∈ (extract (.conj A B) R).support → p.together (.conj A B) u.1 a.1 = false) := by
  have e : (l₁ ++ s :: l₂)[l₁.length]? = some s := by simp
  have sub : Under (extract (.conj A B) (Expansion.one w)) s.draw := by
    rw [hs]
    exact ⟨fun u i => by rw [support_merge]; exact Multiset.mem_add.mpr (.inl i),
      fun u v i => linked_merge.mpr (.inl i)⟩
  rw [hs,support_merge] at nd
  constructor
  · exact tensor_same f sub m
  · intro k
    have no {v : Token ℕ} (i : v ∈ (extract (.conj A B) (Expansion.one w)).support)
        (j : v ∈ (extract (.conj A B) R).support) : False := disj_add nd i j
    have stay {b c : (fig p).V} (i : F b ∈ (extract (.conj A B) (Expansion.one w)).support)
        (h : p.adj b.1 c.1 = true) : F c ∈ (extract (.conj A B) (Expansion.one w)).support := by
      have h := edge_of f e (by rw [hs,support_merge]; exact Multiset.mem_add.mpr (.inl i)) h
      rw [hs,linked_merge] at h
      rcases h with h|h
      · exact (draw_closed (.hit ⟨.conj A B,Expansion.one w⟩ : Slot) h).2
      · exact (no i (draw_closed (.hit ⟨.conj A B,R⟩ : Slot) h).1).elim
    change (p.adj u.1 a.1 || p.vs.any fun w => p.adj u.1 w && p.adj w a.1) = false
    rw [Bool.or_eq_false_iff]
    constructor
    · by_contra h
      exact no (stay m (by simpa using h)) k
    · by_contra h
      obtain ⟨b,i,h⟩ := List.any_eq_true.mp (Bool.not_eq_false _ ▸ h)
      obtain ⟨h,h'⟩ := Bool.and_eq_true_iff.mp h
      exact no (stay (b:=⟨b,i⟩) (stay (c:=⟨b,i⟩) m h) h') k

/-! ## Literals -/

lemma ends_live (l : Rows) (u : Token ℕ) : inks (l.map Cell.draw) u ↔ u ∈ bag (live l) := inks_ends

/-- A vertex at a literal has a mate. -/
lemma lit_mate (d : Named (fig p) (l.map Cell.draw) F) (so : Sound l) {n a : ℕ} {b : Bool}
    (e : l[n]? = some s) (t : s.ty = .lit a b) {u : (fig p).V} (m : F u ∈ s.draw.support) :
    ∃ v, p.mate u.1 = some v ∧ v ∈ p.vs := by
  obtain ⟨name,r⟩ := so.raw
  cases s with
  | gap => exact (Multiset.notMem_zero _ m).elim
  | hit w =>
    obtain ⟨A,E⟩ := w
    change A = _ at t
    subst t
    have i : (⟨.lit a b,E⟩ : Val ℕ) ∈ live l :=
      List.mem_filterMap.mpr ⟨_,List.mem_of_getElem? e,rfl⟩
    obtain ⟨σ,m'⟩ := mem_support.mp m
    have hσ : σ = [] := by
      obtain ⟨_,_,k⟩ := Multiset.mem_bind.mp m'
      exact (Prod.mk.inj (Multiset.mem_singleton.mp k)).2
    subst hσ
    have nm : (name (F u).1).isSome := by
      cases k : name (F u).1 with
      | some => rfl
      | none =>
        cases b
        · have lab : Atom.pos a = PWS.LKStar.Graph.unitLabel name (F u) := r.labels _ i (F u) () m'
          rw [PWS.LKStar.Graph.unitLabel,k] at lab
          cases lab
        · have lab : Atom.neg a = PWS.LKStar.Graph.unitLabel name (F u) := r.labels _ i (F u) () m'
          rw [PWS.LKStar.Graph.unitLabel,k] at lab
          cases lab
    have g := r.paired (F u) ((ends_live l _).mp ((d.range _).mpr ⟨u,rfl⟩)) nm
    obtain ⟨v,k⟩ := (d.range _).mp ((ends_live l _).mpr g)
    have o := (d.same u v).mpr (congrArg Prod.fst k).symm
    rcases o with o|o
    · obtain rfl : u = v := Subtype.ext o
      have := congrArg Prod.snd k
      change (F u).2 = !(F u).2 at this
      generalize (F u).2 = c at this
      cases c <;> cases this
    · exact ⟨v.1,o,v.2⟩

lemma lit_copy {a i : ℕ} {b : Bool} {R : Expansion ℕ} {u : (fig p).V}
    (f : Named (fig p) ((l₁ ++ s :: l₂).map Cell.draw) F) (so : Sound (l₁ ++ s :: l₂))
    (nd : s.draw.support.Nodup) (t : s.ty = .lit a b)
    (hs : s.draw = (extract (.lit a b) (Expansion.one i)).merge (extract (.lit a b) R))
    (m : F u ∈ (extract (.lit a b) (Expansion.one i)).support) (v : (fig p).V) :
    (F v ∈ (extract (.lit a b) (Expansion.one i)).support → p.together (.lit a b) u.1 v.1 = true) ∧
      (F v ∈ (extract (.lit a b) R).support → p.together (.lit a b) u.1 v.1 = false) := by
  have one : (extract (.lit a b) (Expansion.one i) : Graph ℕ).support = {(i,b)} := by
    change (PWS.LKStar.Graph.collect {i} fun x => PWS.LKStar.Graph.point x b).support = _
    rw [PWS.LKStar.Graph.collect_one]; rfl
  have e : (l₁ ++ s :: l₂)[l₁.length]? = some s := by simp
  have m' : F u ∈ s.draw.support := by rw [hs,support_merge]; exact Multiset.mem_add.mpr (.inl m)
  obtain ⟨w,hw,_⟩ := lit_mate f so e t m'
  rw [hs,support_merge] at nd
  rw [one,Multiset.mem_singleton] at m
  change (_ → (v.1 == u.1 || ((p.mate u.1).isNone && (p.mate v.1).isNone)) = true) ∧
    (_ → (v.1 == u.1 || ((p.mate u.1).isNone && (p.mate v.1).isNone)) = false)
  rw [hw]
  constructor
  · intro k
    rw [one,Multiset.mem_singleton] at k
    obtain rfl := f.inj (k.trans m.symm)
    simp
  · intro k
    have ne : v.1 ≠ u.1 := by
      intro o
      obtain rfl : v = u := Subtype.ext o
      exact disj_add nd (by rw [one,m]; exact Multiset.mem_singleton_self _) k
    simp [ne]

/-! ## The first opening -/

/-- After an opening the sheet is drawn by the opened rows, and they are sound. -/
theorem opened {z : ℕ} {or : Bool} (d : Draws p l) (so : Sound l) (h : p.opening = some (z,or,q)) :
    ∃ l₁ s l₂ x y, l = l₁ ++ s :: l₂ ∧ l₁.length = z ∧ Draws q (l₁ ++ x :: y :: l₂) ∧
      Sound (l₁ ++ x :: y :: l₂) ∧ Opens or x y s := by
  obtain ⟨z',_,h₀⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨⟨or',q'⟩,h₁,e⟩ := Option.map_eq_some_iff.mp h₀
  obtain ⟨rfl,rfl,rfl⟩ : z' = z ∧ or' = or ∧ q' = q := by simpa using e
  replace h := h₁
  clear e h₀ h₁
  cases k : p.seq[z']? with
  | none => rw [Sheet.openAt,k] at h; cases h
  | some A =>
    obtain ⟨low,_⟩ := List.getElem?_eq_some_iff.mp k
    have len : l.length = p.seq.length := by rw [← d.seq]; simp [ctx]
    obtain ⟨l₁,s,l₂,rfl,rfl⟩ : ∃ l₁ s l₂, l = l₁ ++ s :: l₂ ∧ l₁.length = z' := by
      refine ⟨l.take z',l[z'],l.drop (z'+1),?_,?_⟩
      · rw [List.getElem_cons_drop,List.take_append_drop]
      · rw [List.length_take]; omega
    have ts : s.ty = A := Option.some.inj ((seq_mid d.seq).1.symm.trans k)
    -- the two kinds of roots with copies
    have sep (c : Contractible A) (h : p.separate l₁.length A = some (or',q')) :
        ∃ u : (fig p).V, p.root u.1 = l₁.length ∧ p.single l₁.length A u.1 = false ∧
          or' = false ∧ q' = p.duplicate l₁.length A (p.together A u.1) := by
      unfold Sheet.separate at h
      split at h
      · cases h
      · rename_i u hu
        have r := List.find?_some hu
        have i := List.mem_of_find?_eq_some hu
        split_ifs at h with g
        obtain ⟨rfl,rfl⟩ : false = or' ∧ p.duplicate l₁.length A (p.together A u) = q' := by
          simpa using h
        exact ⟨⟨u,i⟩,by simpa using r,by simpa using g,rfl,rfl⟩
    have nds : s.draw.support.Nodup := by
      have := so.nd
      rw [ends_app,ends_cons] at this
      exact (Multiset.nodup_add.mp (Multiset.nodup_add.mp this).2.1).1
    cases A with
    | top => rw [Sheet.openAt,k] at h; cases h
    | bot => rw [Sheet.openAt,k] at h; cases h
    | disj A B =>
      rw [Sheet.openAt,k] at h
      obtain ⟨rfl,rfl⟩ : true = or' ∧ p.openRoot l₁.length = q' := by simpa using h
      obtain ⟨x,y,tx,ty,rfl⟩ := Compound.split_par ts
      refine ⟨l₁,_,l₂,x,y,rfl,rfl,?_,?_,.inl ⟨rfl,rfl⟩⟩
      · exact draws_open (b:=false) d (Compound.par_draw x y) (.inr (by rw [tx,ty]; exact ts))
      · exact ((so.perm middle).openPar).perm middle_two.symm
    | conj A B =>
      rw [Sheet.openAt,k] at h
      obtain ⟨u,ru,g,rfl,rfl⟩ := sep .tensor h
      obtain ⟨F,f⟩ := d.drawn
      have m := over_root f u (x:=s) (by rw [ru]; simp)
      cases s with
      | gap => exact (Multiset.notMem_zero _ m).elim
      | hit w =>
        obtain ⟨C,E⟩ := w
        change C = _ at ts
        subst ts
        obtain ⟨w,mw,m'⟩ := PWS.LKStar.Graph.mem_support_collect.mp m
        have m₁ : F u ∈ (extract (.conj A B) (Expansion.one w)).support := by
          change F u ∈ (PWS.LKStar.Graph.collect {w} _).support
          rw [PWS.LKStar.Graph.collect_one]; exact m'
        by_cases one : E.terms = {w}
        · exfalso
          have o : E = Expansion.one w := by
            obtain ⟨T,_⟩ := E
            change T = _ at one
            subst one; rfl
          subst o
          have all : p.single l₁.length (.conj A B) u.1 = true := by
            refine List.all_eq_true.mpr fun v hv => ?_
            by_cases r : p.root v = l₁.length
            · have mv := over_root f ⟨v,hv⟩ (x:=.hit ⟨.conj A B,Expansion.one w⟩)
                (by change (_ : Rows)[p.root v]? = _; rw [r]; simp)
              rw [show p.together (.conj A B) u.1 v = true from
                tensor_same (a:=⟨v,hv⟩) f (Under.refl _) m₁ mv]
              simp
            · simp [r]
          rw [all] at g; cases g
        · obtain ⟨R,rfl⟩ := cut_terms E mw one
          have hd : (Cell.hit ⟨.conj A B,Expansion.plus (Expansion.one w) R⟩ : Slot).draw =
              (extract (.conj A B) (Expansion.one w)).merge (extract (.conj A B) R) :=
            PWS.LKStar.Graph.collect_add _ _ _
          obtain ⟨x,y,i,j,o⟩ := draws_separate (c:=.tensor) (E:=Expansion.one w) (R:=R) (u:=u) d f rfl so
            (tensor_copy f nds hd m₁)
          exact ⟨l₁,_,l₂,x,y,rfl,rfl,i,j,o⟩
    | lit a b =>
      rw [Sheet.openAt,k] at h
      obtain ⟨u,ru,g,rfl,rfl⟩ := sep .atom h
      obtain ⟨F,f⟩ := d.drawn
      have m := over_root f u (x:=s) (by rw [ru]; simp)
      cases s with
      | gap => exact (Multiset.notMem_zero _ m).elim
      | hit w =>
        obtain ⟨C,E⟩ := w
        change C = _ at ts
        subst ts
        change Expansion ℕ at E
        obtain ⟨i,mi,m'⟩ := PWS.LKStar.Graph.mem_support_collect.mp m
        have m₁ : F u ∈ (extract (.lit a b) (Expansion.one i)).support := by
          change F u ∈ (PWS.LKStar.Graph.collect {i} _).support
          rw [PWS.LKStar.Graph.collect_one]; exact m'
        by_cases one : E.terms = {i}
        · exfalso
          have o : E = Expansion.one i := by
            obtain ⟨T,_⟩ := E
            change T = _ at one
            subst one; rfl
          subst o
          have pt {t : Token ℕ} (h : t ∈ (extract (.lit a b) (Expansion.one i)).support) : t = (i,b) := by
            change t ∈ (PWS.LKStar.Graph.collect {i} _).support at h
            rw [PWS.LKStar.Graph.collect_one] at h
            simpa [PWS.LKStar.Graph.support,PWS.LKStar.Graph.point] using h
          have all : p.single l₁.length (.lit a b) u.1 = true := by
            refine List.all_eq_true.mpr fun v hv => ?_
            by_cases r : p.root v = l₁.length
            · have mv := over_root f ⟨v,hv⟩ (x:=.hit ⟨.lit a b,Expansion.one i⟩)
                (by change (_ : Rows)[p.root v]? = _; rw [r]; simp)
              have o := f.inj ((pt mv).trans (pt m₁).symm)
              have o : v = u.1 := congrArg (fun z : (fig p).V => z.1) o
              simp [Sheet.together,o]
            · simp [r]
          rw [all] at g; cases g
        · obtain ⟨R,rfl⟩ := cut_terms E mi one
          have hd : (Cell.hit ⟨.lit a b,Expansion.plus (Expansion.one i) R⟩ : Slot).draw =
              (extract (.lit a b) (Expansion.one i)).merge (extract (.lit a b) R) :=
            PWS.LKStar.Graph.collect_add _ _ _
          obtain ⟨x,y,i,j,o⟩ := draws_separate (c:=.atom) (E:=Expansion.one i) (R:=R) (u:=u) d f rfl so
            (lit_copy f so nds rfl hd m₁)
          exact ⟨l₁,_,l₂,x,y,rfl,rfl,i,j,o⟩

end PWS.LKStar.Units.Structural.Program.Check
