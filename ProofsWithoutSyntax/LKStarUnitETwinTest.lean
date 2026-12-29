import ProofsWithoutSyntax.LKStarUnitETwins
import ProofsWithoutSyntax.LKStarUnitECutRows
import ProofsWithoutSyntax.LKStarUnitImageSlices

/-! G7e. Removing twins on the image tests.

The join test and the component count do not see twins. Once it holds, the
singleton test says exactly that no two distinct vertices are twins. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Image

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Perm (Addr ASeq)
open PWS.LKStar.Image (hit down keepOn hit_keep hit_down Together Join Test ClosedIn block
  localJoins)
open PWS.LKStar.Atomic (pull Copies)

variable {V W ι : Type} {A B : Formula} {G : SimpleGraph V} {H : SimpleGraph W}
  {P : V → Path → Prop} {F : W → Path → Prop}

/-! ## Restriction to a set of representatives -/

/-- Every vertex has a stand-in with the same records and neighbours. -/
def Reps (G : SimpleGraph V) (P : V → Path → Prop) (e : W → V) : Prop :=
  ∀ x ∈ hit P, ∃ u, (∀ s, P x s → P (e u) s) ∧ ∀ w, G.Adj x w ↔ G.Adj (e u) w

lemma Reps.down {e : W → V} (r : Reps G P e) (b : Bool) : Reps G (down P b) e := by
  intro x m
  obtain ⟨u,h,k⟩ := r x (hit_down m)
  exact ⟨u,fun s => h (b :: s),k⟩

/-- Restriction along a map preserves the join test as soon as it
keeps a member of every class with the same sites and neighbours. -/
theorem test_thin {A : LKStar.Formula} (e : W → V)
    (a : ∀ u v, H.Adj u v ↔ G.Adj (e u) (e v)) (p : ∀ u s, F u s ↔ P (e u) s)
    (r : Reps G P e) (t : Test G A P) : Test H A F := by
  induction A generalizing P F with
  | lit => trivial
  | disj _ _ i j =>
    rw [Test] at t ⊢
    exact ⟨i (P:=down P false) (F:=down F false) (fun u s => p u (false :: s)) (r.down false) t.1,
      j (P:=down P true) (F:=down F true) (fun u s => p u (true :: s)) (r.down true) t.2⟩
  | conj _ _ i j =>
    rw [Test] at t ⊢
    refine ⟨⟨?_,?_⟩,
      i (P:=down P false) (F:=down F false) (fun u s => p u (false :: s)) (r.down false) t.2.1,
      j (P:=down P true) (F:=down F true) (fun u s => p u (true :: s)) (r.down true) t.2.2⟩
    · rintro b u ⟨s,m⟩
      obtain ⟨y,⟨q,n⟩,k⟩ := t.1.crosses b (e u) ⟨s,(p _ _).mp m⟩
      obtain ⟨v,h,l⟩ := r.down (!b) y ⟨q,n⟩
      refine ⟨v,⟨q,(p _ _).mpr (h q n)⟩,(a _ _).mpr ?_⟩
      rw [G.adj_comm,← l,G.adj_comm]
      exact k
    · rintro u ⟨s,m⟩ v ⟨q,n⟩ h
      refine (a _ _).mpr (t.1.full _ ⟨s,(p _ _).mp m⟩ _ ⟨q,(p _ _).mp n⟩ ?_)
      intro S c k
      refine h (e ⁻¹' S) ?_ k
      rintro x y ⟨_,hx⟩ ⟨_,hy⟩ d
      exact c ⟨_,(p _ _).mp hx⟩ ⟨_,(p _ _).mp hy⟩ ((a _ _).mp d)

variable {Γ : ASeq} {X Z : Annals Γ} {z : Addr}

theorem Thin.join (h : Thin X Z) (j : JoinOK X) : JoinOK Z := by
  obtain ⟨e,t⟩ := h
  intro z A m
  refine test_thin e t.adj (fun u s => by simp only [row,t.site]) ?_ (j z A m)
  intro x _
  obtain ⟨u,a⟩ := t.reps x
  exact ⟨u,fun s k => by unfold row at *; rwa [← a.site],a.adj⟩

/-- Conversely X replicates singletons of Z in place. -/
lemma Thins.copies {e : Z.W → X.W} (t : Thins X Z e) (p : Plain Z) (d : Signing Z ι) (z : Addr) :
    Copies d.C X.C (d.rows z) (fun x v => ∃ u, d.e u = v ∧ Alike X x (e u)) ∧
    pull (fun x v => ∃ u, d.e u = v ∧ Alike X x (e u)) (d.rows z) = row X.h z := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · rintro x _ _ ⟨u,rfl,a⟩ ⟨v,rfl,b⟩
    exact congrArg d.e (((t.alike u v).mpr (a.symm.trans b)).elim id (p _ _))
  · rintro x y _ _ ⟨u,rfl,a⟩ ⟨v,rfl,b⟩
    rw [d.adj,t.adj]
    exact a.adj₂ b
  · rintro _ ⟨s,u,rfl,_⟩
    exact ⟨e u,u,rfl,.inl rfl⟩
  · funext x s
    apply propext
    constructor
    · rintro ⟨_,⟨u,rfl,a⟩,m⟩
      have k := (d.row_iff u).mp m
      unfold row at *
      rwa [a.site,← t.site]
    · intro m
      obtain ⟨u,a⟩ := t.reps x
      refine ⟨_,⟨u,rfl,a⟩,(d.row_iff u).mpr ?_⟩
      unfold row at *
      rwa [t.site,← a.site]

theorem Collapse.joinOK (h : Collapse X Z) : JoinOK Z ↔ JoinOK X := by
  refine ⟨fun j => ?_,h.1.join⟩
  obtain ⟨⟨e,t⟩,p⟩ := h
  obtain ⟨d⟩ := signing Z
  intro z A m
  obtain ⟨c,eq⟩ := t.copies p d z
  rw [← eq]
  exact (Structural.Atomic.copies_preserve c (d.table m) (d.joinOK_iff.mp j z A m)).1

theorem Collapse.joins (h : Collapse X Z) (j : JoinOK Z) : joins X = joins Z := by
  obtain ⟨⟨e,t⟩,p⟩ := h
  obtain ⟨d⟩ := signing Z
  rw [d.joins_eq]
  apply finsum_congr
  intro z
  cases m : Γ z with
  | none => rfl
  | some A =>
    obtain ⟨c,eq⟩ := t.copies p d z
    change localJoins X.C (shape A) (row X.h z) = _
    rw [← eq]
    exact (Structural.Atomic.copies_preserve c (d.table m) (d.joinOK_iff.mp j z A m)).2

/-! ## The singleton test -/

section Local
variable {name : ι → Option ℕ} {K : SimpleGraph (Token ι)} {R : Token ι → Path → Prop}

/-- Twins relative to one occurrence of a formula. -/
def Distinct (name : ι → Option ℕ) (K : SimpleGraph (Token ι)) (R : Token ι → Path → Prop) :=
  ∀ u v s, name u.1 = none → R u s → R v s → (∀ w ∈ hit R, K.Adj u w ↔ K.Adj v w) → u = v

lemma no_one (r : Rows name K R A) {u : Token ι} {s : Path} (h : R u s) (n : name u.1 = none) :
    ∃ a, fmPath A a = s ∧ (FG A).label a = .one := by
  obtain ⟨a,e,l,w⟩ := r.typed h
  refine ⟨a,e,l.trans ?_⟩
  cases b : u.2 with
  | false => simp [unitLabel,n]
  | true => simp [hasEnd,n,b] at w

lemma side_of {b : Bool} {X Y : LGraph ℕ} {f : X.V → Path} {g : Y.V → Path}
    (r : Table name K R (connect b X Y) (splitPath f g)) {u : Token ι} (m : u ∈ hit R) :
    u ∈ hit (down R false) ∨ u ∈ hit (down R true) := by
  obtain ⟨s,h⟩ := m
  obtain ⟨a|a,rfl,_⟩ := r.typed h
  · exact .inl ⟨_,h⟩
  · exact .inr ⟨_,h⟩

/-- Twins below a conjunction share a neighbour on its other side. -/
lemma twins_together (j : Join K R) {b : Bool} {u v : Token ι} {s : Path} (h : R u (b :: s))
    (k : R v (b :: s)) (near : ∀ w ∈ hit R, K.Adj u w ↔ K.Adj v w) :
    Together K (hit R) u v := by
  obtain ⟨w,m,e⟩ := j.crosses b u ⟨s,h⟩
  have mw := hit_down m
  intro S c p
  exact c mw ⟨_,k⟩ ((near w mw).mp e).symm (c ⟨_,h⟩ mw e p)

theorem units_distinct (r : Rows name K R A) (t : Test K (shape A) R) :
    UnitsOK K A R ↔ Distinct name K R := by
  induction A generalizing R with
  | lit a b =>
    refine iff_of_true trivial (fun u v s n h _ _ => ?_)
    obtain ⟨x,_,l⟩ := no_one r h n
    cases b <;> cases l
  | bot =>
    have none : ∀ x, x ∉ hit R := by
      rintro x ⟨s,h⟩
      obtain ⟨a,_,l,w⟩ := r.typed h
      change Atom.zero = unitLabel name x at l
      cases c : name x.1 <;> cases d : x.2 <;> simp [unitLabel,c,d] at l
    exact iff_of_true none (fun u _ s _ h => (none u ⟨s,h⟩).elim)
  | top =>
    have at_nil {u s} (h : R u s) : s = [] := by
      obtain ⟨a,e,_⟩ := r.typed h
      exact e.symm
    have single {u s} (h : R u s) : name u.1 = none := by
      obtain ⟨a,_,l,_⟩ := r.typed h
      change Atom.one = unitLabel name u at l
      cases c : name u.1 with
      | none => rfl
      | some => cases d : u.2 <;> simp [unitLabel,c,d] at l
    have far {u v} (h : u ∈ hit R) (k : v ∈ hit R) : ¬ K.Adj u v := by
      obtain ⟨s,h⟩ := h
      obtain ⟨q,k⟩ := k
      obtain ⟨a,rfl,_⟩ := r.typed h
      obtain ⟨b,rfl,_⟩ := r.typed k
      intro e
      have g := r.hom h k e
      obtain rfl : a = b := Subsingleton.elim (α:=Unit) a b
      exact (FG top).G.irrefl g
    constructor
    · exact fun h u v s _ a b _ => h ⟨s,a⟩ ⟨s,b⟩
    · rintro h u ⟨s,a⟩ v ⟨q,b⟩
      obtain rfl := at_nil a
      obtain rfl := at_nil b
      exact h u v _ (single a) a b (fun w m => iff_of_false (far ⟨_,a⟩ m) (far ⟨_,b⟩ m))
  | disj A B i j =>
    change Table name K R (connect false (FG A) (FG B)) (splitPath (fmPath A) (fmPath B)) at r
    rw [UnitsOK,i r.left t.1,j r.right t.2]
    constructor
    · rintro ⟨h,k⟩ u v s n a b near
      obtain ⟨c|c,rfl,_⟩ := r.typed a
      · exact h u v _ n a b (fun w m => near w (hit_down m))
      · exact k u v _ n a b (fun w m => near w (hit_down m))
    · intro h
      constructor
      · intro u v s n a b near
        refine h u v (false :: s) n a b (fun w m => ?_)
        rcases side_of r m with m|m
        · exact near w m
        · exact iff_of_false (fun e => by cases r.across u ⟨_,a⟩ w m e)
            (fun e => by cases r.across v ⟨_,b⟩ w m e)
      · intro u v s n a b near
        refine h u v (true :: s) n a b (fun w m => ?_)
        rcases side_of r m with m|m
        · exact iff_of_false (fun e => by cases r.across w m u ⟨_,a⟩ e.symm)
            (fun e => by cases r.across w m v ⟨_,b⟩ e.symm)
        · exact near w m
  | conj A B i j =>
    change Table name K R (connect true (FG A) (FG B)) (splitPath (fmPath A) (fmPath B)) at r
    rw [shape,Test] at t
    have cut (x) : ClosedIn K (hit R) (block K (hit R) x) := block_closed x
    have li (x) := i ((r.keep (block K (hit R) x)).left) (t.2.1.keep
      ((cut x).mono (fun _ => hit_down)))
    have ri (x) := j ((r.keep (block K (hit R) x)).right) (t.2.2.keep
      ((cut x).mono (fun _ => hit_down)))
    change (∀ x ∈ hit R, _) ↔ _
    constructor
    · intro h u v s n a b near
      have inside {b : Bool} {w : Token ι} {S : Set (Token ι)}
          (m : w ∈ hit (down (keepOn R S) b)) : w ∈ hit R := (hit_keep.mp (hit_down m)).2
      obtain ⟨l,k⟩ := h u ⟨s,a⟩
      obtain ⟨c|c,rfl,_⟩ := r.typed a
      · have same := twins_together t.1 (b:=false) a b near
        exact (li u).mp l u v _ n ⟨Together.refl _ _ _,a⟩ ⟨same,b⟩ (fun w m => near w (inside m))
      · have same := twins_together t.1 (b:=true) a b near
        exact (ri u).mp k u v _ n ⟨Together.refl _ _ _,a⟩ ⟨same,b⟩ (fun w m => near w (inside m))
    · intro h x _
      have out {u v w : Token ι} (mu : u ∈ block K (hit R) x) (mv : v ∈ block K (hit R) x)
          (hu : u ∈ hit R) (hv : v ∈ hit R) (m : w ∈ hit R) (k : w ∉ block K (hit R) x) :
          K.Adj u w ↔ K.Adj v w :=
        iff_of_false (fun e => k (cut x hu m e mu)) (fun e => k (cut x hv m e mv))
      constructor
      · refine (li x).mpr (fun u v s n a b near => h u v (false :: s) n a.2 b.2 (fun w m => ?_))
        by_cases k : w ∈ block K (hit R) x
        · rcases side_of r m with q|q
          · obtain ⟨p,q⟩ := q
            exact near w ⟨p,k,q⟩
          · exact iff_of_true (t.1.full u ⟨_,a.2⟩ w q ((Together.symm a.1).trans k))
              (t.1.full v ⟨_,b.2⟩ w q ((Together.symm b.1).trans k))
        · exact out a.1 b.1 ⟨_,a.2⟩ ⟨_,b.2⟩ m k
      · refine (ri x).mpr (fun u v s n a b near => h u v (true :: s) n a.2 b.2 (fun w m => ?_))
        by_cases k : w ∈ block K (hit R) x
        · rcases side_of r m with q|q
          · exact iff_of_true (t.1.full w q u ⟨_,a.2⟩ ((Together.symm k).trans a.1)).symm
              (t.1.full w q v ⟨_,b.2⟩ ((Together.symm k).trans b.1)).symm
          · obtain ⟨p,q⟩ := q
            exact near w ⟨p,k,q⟩
        · exact out a.1 b.1 ⟨_,a.2⟩ ⟨_,b.2⟩ m k

end Local

/-- On proofs passing the join test, the singleton test says exactly that
no two vertices are twins. -/
theorem unitOK_plain (j : JoinOK X) : UnitOK X ↔ Plain X := by
  obtain ⟨d⟩ := signing X
  rw [d.unitOK_iff]
  have base (z A) (m : Γ z = some A) := units_distinct (d.table m) (d.joinOK_iff.mp j z A m)
  have root {x w : X.W} (e : X.C.Adj x w) : (X.h x).z = (X.h w).z := by
    have k := X.isSkewFibration.1 e
    generalize X.h x = a at k
    generalize X.h w = b at k
    cases k; rfl
  constructor
  · intro h x y t
    have m := (X.h x).live
    have hx : d.rows (X.h x).z (d.e x) (X.h x).path := (d.row_iff x).mpr ⟨rfl,rfl⟩
    have hy : d.rows (X.h x).z (d.e y) (X.h x).path :=
      (d.row_iff y).mpr ⟨by rw [t.2.1],by rw [t.2.1]⟩
    refine d.e.injective ((base _ _ m).mp (h _ _ m) _ _ _ ?_ hx hy ?_)
    · have l := d.label x
      rw [t.1] at l
      cases c : d.name (d.e x).1 with
      | none => rfl
      | some => cases e : (d.e x).2 <;> simp [unitLabel,c,e] at l
    · rintro _ ⟨s,w,rfl,_⟩
      rw [d.adj,d.adj]
      exact t.2.2 w
  · intro p z A m
    refine (base z A m).mpr ?_
    rintro _ _ s n ⟨x,rfl,a,b⟩ ⟨y,rfl,c,q⟩ near
    refine congrArg d.e (p x y ⟨?_,Site.unique (a.trans c.symm) (b.trans q.symm),?_⟩)
    · rw [d.label]
      have live := (d.live _).mp ⟨x,rfl⟩
      cases e : (d.e x).2 with
      | false => simp [unitLabel,n]
      | true => simp [hasEnd,n,e] at live
    · intro w
      have go {u v : X.W} (hu : (X.h u).z = z)
          (nr : ∀ w ∈ hit (d.rows z), d.C.Adj (d.e u) w → d.C.Adj (d.e v) w)
          (e : X.C.Adj u w) : X.C.Adj v w :=
        (d.adj _ _).mp (nr _ ⟨_,(d.row_iff w).mpr ⟨(root e).symm.trans hu,rfl⟩⟩ ((d.adj _ _).mpr e))
      exact ⟨go a (fun w m => (near w m).mp),go c (fun w m => (near w m).mpr)⟩

theorem Collapse.unitOK (h : Collapse X Z) (j : JoinOK X) : UnitOK Z :=
  (unitOK_plain (h.joinOK.mpr j)).mpr h.2

/-! ## Colour counts and coverage -/

lemma plain_of_pairs (h : singles X = 0) : Plain X := by
  intro x y t
  have e : {x | (X.h x).label = .one} = ∅ :=
    (Set.ncard_eq_zero (Set.toFinite _)).mp h
  have m : x ∈ {x | (X.h x).label = .one} := t.1
  rw [e] at m
  exact m.elim

theorem Thin.covers (h : Thin X Z) : Covers Z ↔ Covers X := by
  obtain ⟨e,t⟩ := h
  refine forall_congr' fun z => imp_congr_right fun _ => ⟨?_,?_⟩
  · rintro ⟨u,m⟩
    exact ⟨e u,by rw [← t.site]; exact m⟩
  · rintro ⟨x,m⟩
    obtain ⟨u,a⟩ := t.reps x
    exact ⟨u,by rw [t.site,← a.site]; exact m⟩

theorem Thin.pairs (h : Thin X Z) : pairs Z = pairs X := by
  obtain ⟨e,t⟩ := h
  change {u | ∃ a, (Z.h u).label = .pos a}.ncard = {x | ∃ a, (X.h x).label = .pos a}.ncard
  rw [← Set.ncard_image_of_injective _ t.inj]
  congr 1
  ext x
  constructor
  · rintro ⟨u,⟨a,m⟩,rfl⟩
    exact ⟨a,by rw [← t.site]; exact m⟩
  · rintro ⟨a,m⟩
    obtain ⟨u,k⟩ := t.reps x
    obtain rfl := k.eq (by rw [m]; simp)
    exact ⟨u,⟨a,by rw [t.site]; exact m⟩,rfl⟩

theorem Thin.singles (h : Thin X Z) : singles Z ≤ singles X := by
  obtain ⟨e,t⟩ := h
  change {u | (Z.h u).label = .one}.ncard ≤ {x | (X.h x).label = .one}.ncard
  rw [← Set.ncard_image_of_injective _ t.inj]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro _ ⟨u,m,rfl⟩
  change (X.h (e u)).label = _
  rw [← t.site]
  exact m

end PWS.LKStar.Units.Image
