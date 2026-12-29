import ProofsWithoutSyntax.LKStarG13WholeSweep
import ProofsWithoutSyntax.LKStarUnitETwinTest
import ProofsWithoutSyntax.LKStarUnweakened
import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# G13 I2: the unused parts, read off the graph

`Unused H X` says that every root, disjunct and conjunct without a vertex has the property H. At a
conjunction the slice splits into its components. On the graph of an expansion tree this is
`WholeTree H` (`plain_extract`). The test does not see isomorphisms or twins (`unused_iso`,
`unused_collapse`). `view_unused` reads it on a presentation by rows.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.G13.Whole

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural PWS.LKStar.Units.Structural.Compound
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val NetAt)
open PWS.LKStar.Units.Structural.Wide (graph Used Enumerates)
open PWS.LKStar.Units.Image (Annals Site row hit_row Signing JoinOK Thins Collapse Alike)
open PWS.LKStar.Image (hit down keepOn hit_keep hit_down hit_map Together ClosedIn block block_mem
  Piece Parts Represents recs hit_recs combine piece_fork piece_merge cell Each each_combine
  each_empty each_one fork_together recs_merge down_left down_right)
open PWS.LKStar.Atomic (pull)
open PWS.LKStar.Weak (Edge)

variable {V W ι : Type} {H : Formula → Prop} {A B : Formula} {G : SimpleGraph V}
  {K : SimpleGraph W} {P Q : V → Path → Prop} {Γ : ASeq} {X Y : Annals Γ} {z : Addr}

/-! ## The test -/

/-- An empty slice has the property H. A disjunction passes the slice on to both sides, a
conjunction passes on each component separately. -/
def Plain (H : Formula → Prop) (G : SimpleGraph V) : Formula → (V → Path → Prop) → Prop
  | .lit a s, P => (hit P = ∅ ∧ H (lit a s)) ∨ (hit P).Nonempty
  | .top, P => (hit P = ∅ ∧ H top) ∨ (hit P).Nonempty
  | .bot, P => (hit P = ∅ ∧ H bot) ∨ (hit P).Nonempty
  | .disj A B, P => (hit P = ∅ ∧ H (disj A B)) ∨
      ((hit P).Nonempty ∧ Plain H G A (down P false) ∧ Plain H G B (down P true))
  | .conj A B, P => (hit P = ∅ ∧ H (conj A B)) ∨ ((hit P).Nonempty ∧ ∀ u ∈ hit P,
      Plain H G A (down (cell G P u) false) ∧ Plain H G B (down (cell G P u) true))

/-- Everything without a vertex has the property H. -/
def Unused (H : Formula → Prop) (X : Annals Γ) : Prop :=
  ∀ z A, Γ z = some A → Plain H X.C A (row X.h z)

lemma plain_none (h : hit P = ∅) : Plain H G A P ↔ H A := by
  have n : ¬ (hit P).Nonempty := Set.not_nonempty_iff_eq_empty.mpr h
  cases A <;> simp only [Plain,h,true_and,Set.not_nonempty_empty,false_and,or_false]

lemma plain_disj (h : (hit P).Nonempty) : Plain H G (disj A B) P ↔
    Plain H G A (down P false) ∧ Plain H G B (down P true) := by
  rw [Plain,or_iff_right (fun k => (Set.nonempty_iff_ne_empty.mp h k.1)),and_iff_right h]

lemma plain_conj (h : (hit P).Nonempty) : Plain H G (conj A B) P ↔ ∀ u ∈ hit P,
    Plain H G A (down (cell G P u) false) ∧ Plain H G B (down (cell G P u) true) := by
  rw [Plain,or_iff_right (fun k => (Set.nonempty_iff_ne_empty.mp h k.1)),and_iff_right h]

/-! ## Copies of vertices -/

section Pull
variable {f : W → V → Prop} {u v : W} {x y : V}

lemma pull_empty (c : LKStar.Atomic.Copies G K P f) : hit (pull f P) = ∅ ↔ hit P = ∅ := by
  rw [← not_iff_not,← ne_eq,← ne_eq,← Set.nonempty_iff_ne_empty,← Set.nonempty_iff_ne_empty]
  constructor
  · rintro ⟨u,m⟩
    obtain ⟨x,n,_⟩ := LKStar.Atomic.Copies.mem m
    exact ⟨x,n⟩
  · rintro ⟨x,m⟩
    obtain ⟨u,a⟩ := c.onto m
    exact ⟨u,LKStar.Atomic.Copies.lift a m⟩

/-- A path in the slice lifts from any copy of its first vertex. -/
lemma pull_reach (c : LKStar.Atomic.Copies G K P f) (a : f u x)
    (k : Together G (hit P) x y) : ∃ v, f v y ∧ Together K (hit (pull f P)) u v := by
  refine k {z | ∃ v, f v z ∧ Together K (hit (pull f P)) u v} ?_ ⟨u,a,fun _ _ => id⟩
  rintro s t hs ht e ⟨v,b,r⟩
  obtain ⟨w,d⟩ := c.onto ht
  refine ⟨w,d,fun S q o => ?_⟩
  exact q (LKStar.Atomic.Copies.lift b hs) (LKStar.Atomic.Copies.lift d ht) ((c.adj b d).mpr e) (r S q o)

lemma cell_pull (c : LKStar.Atomic.Copies G K P f) (a : f u x) :
    LKStar.Atomic.Copies G K (cell G P x) (fun v y => f v y ∧ v ∈ block K (hit (pull f P)) u) ∧
    cell K (pull f P) u = pull (fun v y => f v y ∧ v ∈ block K (hit (pull f P)) u) (cell G P x) := by
  refine ⟨⟨fun _ _ _ p q => c.single p.1 q.1,fun _ _ _ _ p q => c.adj p.1 q.1,?_⟩,?_⟩
  · rintro y n
    obtain ⟨k,_⟩ := hit_keep.mp n
    obtain ⟨v,b,r⟩ := pull_reach c a k
    exact ⟨v,b,r⟩
  · funext v s
    refine propext ⟨?_,?_⟩
    · rintro ⟨r,y,b,n⟩
      exact ⟨y,⟨b,r⟩,c.back a b r,n⟩
    · rintro ⟨y,⟨b,r⟩,_,n⟩
      exact ⟨r,y,b,n⟩

/-- The test does not count copies. -/
theorem plain_pull (c : LKStar.Atomic.Copies G K P f) : Plain H K A (pull f P) ↔ Plain H G A P := by
  induction A generalizing P f with
  | lit | top | bot =>
    simp only [Plain,Set.nonempty_iff_ne_empty,ne_eq,pull_empty c]
  | disj A B i j =>
    rw [Plain,Plain,Set.nonempty_iff_ne_empty,Set.nonempty_iff_ne_empty,ne_eq,ne_eq,pull_empty c]
    exact or_congr Iff.rfl (and_congr Iff.rfl (and_congr (i (c.restrict false))
      (j (c.restrict true))))
  | conj A B i j =>
    rw [Plain,Plain,Set.nonempty_iff_ne_empty,Set.nonempty_iff_ne_empty,ne_eq,ne_eq,pull_empty c]
    have key {u x} (a : f u x) :
        (Plain H K A (down (cell K (pull f P) u) false) ∧
          Plain H K B (down (cell K (pull f P) u) true)) ↔
        (Plain H G A (down (cell G P x) false) ∧ Plain H G B (down (cell G P x) true)) := by
      obtain ⟨d,e⟩ := cell_pull c a
      rw [e]
      exact and_congr (i (d.restrict false)) (j (d.restrict true))
    refine or_congr Iff.rfl (and_congr Iff.rfl ⟨fun h x m => ?_,fun h u m => ?_⟩)
    · obtain ⟨u,a⟩ := c.onto m
      exact (key a).mp (h u (LKStar.Atomic.Copies.lift a m))
    · obtain ⟨x,n,a⟩ := LKStar.Atomic.Copies.mem m
      exact (key a).mpr (h x n)

end Pull

/-! ## Isomorphisms and twins -/

theorem unused_thins {Z : Annals Γ} {e : Z.W → X.W} (t : Thins X Z e) (p : Units.Image.Plain Z) :
    Unused H X ↔ Unused H Z := by
  refine forall₃_congr fun z A _ => ?_
  have c : LKStar.Atomic.Copies Z.C X.C (row Z.h z) (fun x u => Alike X x (e u)) :=
    ⟨fun _ u v a b => ((t.alike u v).mpr (a.symm.trans b)).elim id (p _ _),
      fun _ _ _ _ a b => (a.adj₂ b).trans (t.adj _ _).symm,
      fun u _ => ⟨e u,.inl rfl⟩⟩
  have r : pull (fun x u => Alike X x (e u)) (row Z.h z) = row X.h z := by
    funext x s
    refine propext ⟨?_,fun m => ?_⟩
    · rintro ⟨u,a,m⟩
      unfold row at *
      rwa [a.site,← t.site]
    · obtain ⟨u,a⟩ := t.reps x
      refine ⟨u,a,?_⟩
      unfold row at *
      rwa [t.site,← a.site]
  rw [← r]
  exact plain_pull c

theorem unused_collapse {Z : Annals Γ} (h : Collapse X Z) : Unused H X ↔ Unused H Z := by
  obtain ⟨⟨e,t⟩,p⟩ := h
  exact unused_thins t p

theorem unused_iso (h : X.toData.Iso Y.toData) : Unused H X ↔ Unused H Y := by
  obtain ⟨f,a,_,c⟩ := h
  let g : X.W ≃ Y.W := f
  have ce (x : X.W) : Y.h (g x) = X.h x := c x
  refine forall₃_congr fun z A _ => ?_
  have d : LKStar.Atomic.Copies Y.C X.C (row Y.h z) (fun x u => g x = u) :=
    ⟨fun _ _ _ a b => a.symm.trans b,by rintro x y _ _ rfl rfl; exact a x y,
      fun u _ => ⟨g.symm u,g.apply_symm_apply u⟩⟩
  have r : pull (fun x u => g x = u) (row Y.h z) = row X.h z := by
    funext x s
    refine propext ⟨?_,fun m => ⟨_,rfl,?_⟩⟩
    · rintro ⟨_,rfl,m⟩
      unfold row at *
      rwa [← ce]
    · unfold row at *
      rwa [ce]
  rw [← r]
  exact plain_pull d

theorem unused_signed (d : Signing X ι) :
    Unused H X ↔ ∀ z A, Γ z = some A → Plain H d.C A (d.rows z) := by
  refine forall₃_congr fun z A _ => ?_
  have c : LKStar.Atomic.Copies d.C X.C (d.rows z) (fun x u => d.e x = u) :=
    ⟨fun _ _ _ a b => a.symm.trans b,by rintro x y _ _ rfl rfl; exact (d.adj x y).symm,by
      rintro _ ⟨_,x,rfl,_⟩; exact ⟨x,rfl⟩⟩
  have r : pull (fun x u => d.e x = u) (d.rows z) = row X.h z := by
    funext x s
    exact propext ⟨fun ⟨_,e,m⟩ => (d.row_iff x).mp (e ▸ m),fun m => ⟨_,rfl,(d.row_iff x).mpr m⟩⟩
  rw [← r]
  exact plain_pull c

/-- Without any unused part every root is hit. -/
theorem unused_covers (h : Unused Never X) : Units.Image.Covers X := by
  intro z m
  obtain ⟨A,e⟩ := Option.ne_none_iff_exists'.mp m
  by_contra n
  refine (plain_none ?_).mp (h z A e)
  exact Set.eq_empty_iff_forall_notMem.mpr fun x k => n ⟨x,hit_row.mp k⟩

/-! ## Agreement with expansion trees -/

section Trees
variable {D : SimpleGraph (Token ι)}

lemma each_collect {α : Type} {f : α → Graph ι} {F : (Token ι → Path → Prop) → Prop}
    (cf : ∀ a, (f a).Closed) {q : α → Prop}
    (e : ∀ a, Piece D (f a) → (Each D F (recs (f a)) ↔ q a)) {s : Multiset α}
    (p : Piece D (collect s f)) : Each D F (recs (collect s f)) ↔ ∀ a ∈ s, q a :=
  PWS.LKStar.Image.each_collect cf e p

/-- On the drawing of an expansion tree the descent visits exactly the unused parts. -/
theorem plain_extract {t : Tree ι A} (p : Piece D (extract A t)) :
    Plain H D A (recs (extract A t)) ↔ WholeTree H A t := by
  have ne {A : Formula} (t : Tree ι A) : (hit (recs (extract A t))).Nonempty := by
    obtain ⟨u,m⟩ := extract_nonempty A t
    exact ⟨u,hit_recs.mpr m⟩
  have none (A : Formula) : Plain H D A (recs Graph.empty) ↔ H A :=
    plain_none (Set.eq_empty_iff_forall_notMem.mpr fun u m => by
      simpa [Graph.support,Graph.empty] using hit_recs.mp m)
  induction A with
  | lit a s => exact iff_of_true (.inr (ne t)) trivial
  | top => exact iff_of_true (.inr (ne t)) trivial
  | bot => exact Empty.elim t
  | disj A B i j =>
    rw [plain_disj (ne t)]
    cases t with
    | left a =>
      rw [extract] at p ⊢
      have l := (piece_fork (extract_closed A a) closed_empty).mp p
      rw [down_left,down_right]
      exact and_congr (i l.left) (none B)
    | right b =>
      rw [extract] at p ⊢
      have l := (piece_fork closed_empty (extract_closed B b)).mp p
      rw [down_left,down_right]
      exact and_congr (none A) (j l.right)
    | both a b =>
      rw [extract] at p ⊢
      have l := (piece_fork (extract_closed A a) (extract_closed B b)).mp p
      rw [down_left,down_right]
      exact and_congr (i l.left) (j l.right)
  | conj A B i j =>
    rw [plain_conj (ne t)]
    rw [extract] at p ⊢
    refine each_collect (α:=Tree ι A × Tree ι B)
      (F:=fun P => Plain H D A (down P false) ∧ Plain H D B (down P true))
      (fun w => (extract_closed A w.1).fork (extract_closed B w.2) true) ?_ p
    rintro ⟨a,b⟩ h
    have q := (piece_fork (extract_closed A a) (extract_closed B b)).mp h
    rw [each_one,down_left,down_right]
    · exact and_congr (i q.left) (j q.right)
    · obtain ⟨u,m⟩ := extract_nonempty A a
      exact ⟨u,hit_recs.mpr (by rw [support_fork]; exact Multiset.mem_add.mpr (.inl m))⟩
    · exact fork_together q (extract_nonempty A a) (extract_nonempty B b)

lemma plain_represents {t : Tree ι A} {R : Token ι → Path → Prop}
    (r : Represents D R (extract A t)) : Plain H D A R ↔ WholeTree H A t := by
  rw [← r.eq]
  exact plain_extract r.piece

/-- What the test says about the forest of trees. -/
def Seen (H : Formula → Prop) (Γ : ASeq) (N : NetAt ι) : Prop :=
  ∀ z A, Γ z = some A → (N z = none ∧ H A) ∨ ∃ v, N z = some v ∧ WholeTree H v.1 v.2

theorem unused_decoded {d : Signing X ι} {N : NetAt ι}
    (r : Atomic.Decodes Γ d.C d.rows N) : Unused H X ↔ Seen H Γ N := by
  rw [unused_signed d]
  refine forall₃_congr fun z A m => ?_
  cases e : N z with
  | none =>
    rw [plain_none]
    · simp
    · by_contra k
      exact (r.live z).mpr (Set.nonempty_iff_ne_empty.mpr k) e
  | some v =>
    obtain rfl : A = v.1 := Option.some.inj (m.symm.trans (r.type e))
    rw [plain_represents (r.exactAt e)]
    simp

end Trees

/-! ## Rows -/

/-- The vertex set of a drawn proof, as a graph on names. -/
theorem drawn_plain {N : NetAt ι} {t : X.W → Token ι} (d : Drawn X N t)
    {S : Set ι} (n : Perm.Distinct N S) {v : Val ι} (e : N z = some v) :
    Plain H X.C v.1 (row X.h z) ↔ WholeTree H v.1 v.2 := by
  let g : X.W ↪ Token ι := ⟨t,d.inj⟩
  have look (x s) : row X.h z x s ↔ recs (graph v) (t x) s := by
    rw [d.place,drawAt_some e]; rfl
  have mem {u : Token ι} (m : u ∈ (graph v).support) : ∃ x, t x = u :=
    (d.used u).mp ⟨z,by rw [Perm.toksAt_of_some e]; exact m⟩
  have c : LKStar.Atomic.Copies (X.C.map g) X.C (recs (graph v)) (fun x u => t x = u) :=
    ⟨fun _ _ _ a b => a.symm.trans b,by
      rintro x y _ _ rfl rfl
      exact (SimpleGraph.map_adj_apply (f:=g)).symm,fun u m => mem (hit_recs.mp m)⟩
  have r : pull (fun x u => t x = u) (recs (graph v)) = row X.h z := by
    funext x s
    exact propext ⟨fun ⟨_,a,m⟩ => (look x s).mpr (a ▸ m),fun m => ⟨_,rfl,(look x s).mp m⟩⟩
  rw [← r,plain_pull c]
  refine plain_extract (D:=X.C.map g) ⟨?_,?_⟩
  · have h := n.nodup z
    rwa [Perm.toksAt_of_some e] at h
  · intro u w hu hw
    obtain ⟨x,rfl⟩ := mem hu
    obtain ⟨y,rfl⟩ := mem hw
    rw [show (X.C.map g).Adj (t x) (t y) ↔ X.C.Adj x y from SimpleGraph.map_adj_apply (f:=g),d.adj]
    constructor
    · exact fun h => ⟨z,graph v,by rw [Perm.E,e]; rfl,h⟩
    · rintro ⟨w,k,q,h⟩
      obtain ⟨b,f,rfl⟩ := Option.map_eq_some_iff.mp q
      by_cases o : z = w
      · subst w
        obtain rfl := Option.some.inj (e.symm.trans f)
        exact h
      · have q := (Wide.link_mem (v:=b) h).1
        have x' : t x ∈ Perm.toksAt N z := by rw [Perm.toksAt_of_some e]; exact hu
        have y' : t x ∈ Perm.toksAt N w := by rw [Perm.toksAt_of_some f]; exact q
        exact (Multiset.disjoint_left.mp (n.disj z w o) x' y').elim

/-- On a presentation by trees the test asks that the unused parts of the trees have the
property H. -/
theorem view_unused {zs : List Addr} {l : Compound.Rows} (v : View X zs l) (hi : Perm.Incomp Γ)
    (e : Enumerates Γ zs) (s : Sound l) : Unused H X ↔ ∀ c ∈ l, Filled H c := by
  obtain ⟨t,N,d,p⟩ := v
  obtain ⟨x,dx⟩ := p.drawn
  obtain ⟨_,r⟩ := d.ready e.1 (d.incomp t hi) s
  have at_root (z A) (m : Γ z = some A) : Plain H X.C A (row X.h z) ↔
      (N z = none ∧ H A) ∨ ∃ v, N z = some v ∧ WholeTree H v.1 v.2 := by
    cases k : N z with
    | none =>
      rw [plain_none]
      · simp
      · refine Set.eq_empty_iff_forall_notMem.mpr ?_
        rintro u ⟨s,h⟩
        have := (dx.place u z s).mp h
        rw [drawAt,k] at this
        simp [Graph.empty] at this
    | some v =>
      obtain rfl : A = v.1 := Option.some.inj (m.symm.trans (d.sub t k))
      rw [drawn_plain dx r.distinct k]
      simp
  have all : Unused H X ↔ ∀ z ∈ zs, ∀ A, Γ z = some A →
      (N z = none ∧ H A) ∨ ∃ v, N z = some v ∧ WholeTree H v.1 v.2 := by
    constructor
    · exact fun h z _ A m => (at_root z A m).mp (h z A m)
    · exact fun h z A m => (at_root z A m).mpr (h z ((e.2 z).mpr (by rw [m]; simp)) A m)
  rw [all]
  have slots := d.slots
  have fits : zs.map Γ = (ctx l).map some := t
  clear all at_root dx p r s hi e d
  induction zs generalizing l with
  | nil =>
    cases l with
    | nil => simp
    | cons => simp at slots
  | cons z zs ih =>
    cases l with
    | nil => simp at slots
    | cons c l =>
      simp only [List.map_cons,List.cons.injEq,ctx_cons] at slots fits
      rw [List.forall_mem_cons,List.forall_mem_cons]
      refine and_congr ?_ (ih fits.2 slots.2 fits.2)
      rw [fits.1,slots.1]
      cases c with
      | gap A =>
        change (∀ B, some A = some B → _) ↔ H A
        constructor
        · intro h
          rcases h A rfl with ⟨_,h⟩|⟨_,h,_⟩
          · exact h
          · cases h
        · rintro h _ ⟨⟩
          exact .inl ⟨rfl,h⟩
      | hit v =>
        change (∀ B, some v.1 = some B → _) ↔ WholeTree H v.1 v.2
        constructor
        · intro h
          rcases h v.1 rfl with ⟨h,_⟩|⟨w,h,k⟩
          · cases h
          · obtain rfl := Option.some.inj h
            exact k
        · rintro h _ ⟨⟩
          exact .inr ⟨v,rfl,h⟩

end PWS.LKStar.Units.Structural.G13.Whole
