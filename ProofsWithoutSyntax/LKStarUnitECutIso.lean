import ProofsWithoutSyntax.LKStarUnitECutTarget

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Image

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Perm (Addr ASeq)
open PWS.LKStar.Image (ends)
open Ports (flip)

variable {ι κ : Type} {Γ : ASeq} {X Y : Annals Γ} {z : Addr} {s : Path}

/-! ## Isomorphisms on signed coordinates

Missing coordinates have no rows, so comparing rows and adjacency on all
coordinates is the same as comparing the actual vertices. -/

lemma Signing.range_rows (d : Signing X ι) {u : Token ι} :
    u ∈ Set.range d.e ↔ ∃ z s, d.rows z u s := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,_,x,rfl,rfl,rfl⟩
  · rintro ⟨_,_,x,e,_⟩
    exact ⟨x,e⟩

lemma Signing.live_rows (d : Signing X ι) {u : Token ι} :
    d.Live u ↔ ∃ z s, d.rows z u s := (d.live u).symm.trans d.range_rows

theorem iso_of_signed (d : Signing X ι) (k : Signing Y κ) (e : ι ≃ κ)
    (adj : ∀ u v, d.C.Adj u v ↔ k.C.Adj (ends e u) (ends e v))
    (rows : ∀ z u s, d.rows z u s ↔ k.rows z (ends e u) s) :
    X.toData.Iso Y.toData := by
  have eq (u) : u ∈ Set.range d.e ↔ ends e u ∈ Set.range k.e := by
    rw [d.range_rows,k.range_rows]
    exact exists_congr fun z => exists_congr fun s => rows z u s
  choose f h using fun x : X.W => (eq _).mp (Set.mem_range_self (f := d.e) x)
  have inj : Function.Injective f := fun x y m =>
    d.e.injective ((ends e).injective ((h x).symm.trans ((congrArg k.e m).trans (h y))))
  have surj : Function.Surjective f := by
    intro y
    obtain ⟨u,m⟩ := (ends e).surjective (k.e y)
    obtain ⟨x,rfl⟩ := (eq u).mpr (m ▸ Set.mem_range_self (f := k.e) y)
    exact ⟨x,k.e.injective ((h x).trans m)⟩
  refine ⟨Equiv.ofBijective f ⟨inj,surj⟩,?_,?_,?_⟩
  · intro x y
    change X.W at x y
    change X.C.Adj x y ↔ Y.C.Adj (f x) (f y)
    rw [← k.adj,h,h,← adj,d.adj]
  · intro x y
    change X.W at x y
    change X.colouring.r x y ↔ Y.colouring.r (f x) (f y)
    rw [k.colour,h,h,d.colour]
    exact e.injective.eq_iff.symm
  intro x
  change X.W at x
  change Y.h (f x) = X.h x
  have m : k.rows (X.h x).z (k.e (f x)) (X.h x).path := by
    rw [h,← rows]
    exact ⟨x,rfl,rfl,rfl⟩
  exact Site.unique ((k.row_iff _).mp m).1 ((k.row_iff _).mp m).2

lemma Signing.sign (d : Signing X ι) (x : X.W) : (d.e x).2 = neg (X.h x).label := by
  have live := (d.live (d.e x)).mp ⟨x,rfl⟩
  rw [d.label]
  cases a : d.name (d.e x).1 <;> cases b : (d.e x).2 <;>
    simp [unitLabel,neg,hasEnd,a,b] at live ⊢

/-- Every isomorphism renames colours and preserves polarities. -/
theorem signed_of_iso (d : Signing X ι) (k : Signing Y κ) (i : X.toData.Iso Y.toData) :
    ∃ e : ι ≃ κ, (∀ i, k.name (e i) = d.name i) ∧
      (∀ u v, d.C.Adj u v ↔ k.C.Adj (ends e u) (ends e v)) ∧
      ∀ z u s, d.rows z u s ↔ k.rows z (ends e u) s := by
  obtain ⟨φ,adj,col,over⟩ := i
  change X.W ≃ Y.W at φ
  change ∀ x, Y.h (φ x) = X.h x at over
  have pair (x y : X.W) : (d.e x).1 = (d.e y).1 ↔ (k.e (φ x)).1 = (k.e (φ y)).1 := by
    rw [← d.colour,← k.colour]; exact col x y
  choose r hr using d.representative
  let f (i : ι) := (k.e (φ (r i))).1
  have rep (x : X.W) : k.e (φ x) = (f (d.e x).1,(d.e x).2) := by
    refine Prod.ext ((pair x _).mp (by rw [hr])) ?_
    rw [k.sign,over,← d.sign]
  have inj : Function.Injective f := by
    intro i j m
    have := (pair (r i) (r j)).mpr m
    rwa [hr,hr] at this
  have surj : Function.Surjective f := by
    intro j
    obtain ⟨y,e⟩ := k.representative j
    obtain ⟨x,rfl⟩ := φ.surjective y
    exact ⟨_,(congrArg Prod.fst ((rep x).symm.trans e) : _)⟩
  let e := Equiv.ofBijective f ⟨inj,surj⟩
  have key (x : X.W) : k.e (φ x) = ends e (d.e x) := rep x
  have back {y : Y.W} {u : Token ι} (m : k.e y = ends e u) : ∃ x, d.e x = u ∧ φ x = y := by
    obtain ⟨x,rfl⟩ := φ.surjective y
    exact ⟨x,(ends e).injective ((key x).symm.trans m),rfl⟩
  refine ⟨e,?_,?_,?_⟩
  · intro i
    have a := d.label (r i)
    have b := k.label (φ (r i))
    rw [over,a,key,hr] at b
    change unitLabel d.name (i,false) = unitLabel k.name (e i,false) at b
    cases m : d.name i <;> cases n : k.name (e i) <;> simp [unitLabel,m,n] at b ⊢
    exact b.symm
  · intro u v
    constructor
    · rintro ⟨x,y,m,rfl,rfl⟩
      exact ⟨φ x,φ y,(adj x y).mp m,key x,key y⟩
    · rintro ⟨x,y,m,p,q⟩
      obtain ⟨x,rfl,rfl⟩ := back p
      obtain ⟨y,rfl,rfl⟩ := back q
      exact ⟨x,y,(adj x y).mpr m,rfl,rfl⟩
  · intro z u s
    constructor
    · rintro ⟨x,rfl,m⟩
      exact ⟨φ x,key x,by simpa only [row,over] using m⟩
    · rintro ⟨y,p,m⟩
      obtain ⟨x,rfl,rfl⟩ := back p
      exact ⟨x,rfl,by simpa only [row,over] using m⟩

end PWS.LKStar.Units.Image

namespace PWS.LKStar.Units.Structural.Atomic

open PWS.LKStar.Units.Image Graph
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)
open Ports (flip)

variable {L R L' R' : Port} {Ω : ASeq}

/-! ## The rows of a composition on signed coordinates -/

lemma Port.atRoot_iff {P : Port} {u : P.T} : P.atRoot u ↔ ∃ s, P.rows P.x u s := by
  constructor
  · rintro ⟨h,m⟩
    exact ⟨_,P.d.rows_iff.mpr ⟨h,m,rfl⟩⟩
  · rintro ⟨s,m⟩
    obtain ⟨h,a,_⟩ := P.d.rows_iff.mp m
    exact ⟨h,a⟩

lemma Frame.rows_left (h : Frame L R Ω) (ok : Allowed L R) {w : Ends L R} {u : L.T}
    (e : proj L R w = .inl u) {z : Addr} {s : Path} :
    (signOut h ok).rows z w s ↔ L.rows z u s := by
  refine (signOut h ok).rows_iff.trans (Iff.trans ?_ L.d.rows_iff.symm)
  constructor
  · rintro ⟨l,m⟩
    have k : (signOut h ok).tip ⟨w,l⟩ = h.tip ⟨w,l⟩ := (signOut h ok).tip_vertex ⟨w,l⟩
    have g := (live_left e).mp l
    rw [k,h.left_tip (w:=⟨w,l⟩) e g] at m
    exact ⟨g,m⟩
  · rintro ⟨g,m⟩
    have l : Lives L R w := (live_left e).mpr g
    have k : (signOut h ok).tip ⟨w,l⟩ = h.tip ⟨w,l⟩ := (signOut h ok).tip_vertex ⟨w,l⟩
    refine ⟨l,?_⟩
    rw [k,h.left_tip (w:=⟨w,l⟩) e g]
    exact m

lemma Frame.rows_right (h : Frame L R Ω) (ok : Allowed L R) {w : Ends L R} {i : L.Hit}
    {v : R.T} (e : proj L R w = .inr (i,v)) {z : Addr} {s : Path} :
    (signOut h ok).rows z w s ↔ R.rows z v s := by
  refine (signOut h ok).rows_iff.trans (Iff.trans ?_ R.d.rows_iff.symm)
  constructor
  · rintro ⟨l,m⟩
    have k : (signOut h ok).tip ⟨w,l⟩ = h.tip ⟨w,l⟩ := (signOut h ok).tip_vertex ⟨w,l⟩
    have g := (live_right e).mp l
    rw [k,h.right_tip (w:=⟨w,l⟩) e g] at m
    exact ⟨g,m⟩
  · rintro ⟨g,m⟩
    have l : Lives L R w := (live_right e).mpr g
    have k : (signOut h ok).tip ⟨w,l⟩ = h.tip ⟨w,l⟩ := (signOut h ok).tip_vertex ⟨w,l⟩
    refine ⟨l,?_⟩
    rw [k,h.right_tip (w:=⟨w,l⟩) e g]
    exact m

/-- The complete site formula. -/
theorem Frame.rows_iff (h : Frame L R Ω) (ok : Allowed L R) (w : Ends L R)
    (z : Addr) (s : Path) :
    (signOut h ok).rows z w s ↔
      match proj L R w with
      | .inl u => L.rows z u s
      | .inr (_,v) => R.rows z v s := by
  cases e : proj L R w with
  | inl u => exact h.rows_left ok e
  | inr q => exact h.rows_right ok e

/-! ## Independence of all choices of input representatives -/

structure Rename (L L' : Port) where
  e : L.ι ≃ L'.ι
  addr : L.x = L'.x
  pol : L.s = L'.s
  name : ∀ i, L'.d.name (e i) = L.d.name i
  adj : ∀ u v, L.g.Adj u v ↔ L'.g.Adj (e u.1,u.2) (e v.1,v.2)
  rows : ∀ z (u : L.T) s, L.rows z u s ↔ L'.rows z (e u.1,u.2) s

/-- The transport is only along equality of the fixed target sequents. -/
def Same (L L' : Port) : Prop :=
  L.x = L'.x ∧ ∃ e : L.Γ = L'.Γ, (e ▸ L.X : Annals L'.Γ).toData.Iso L'.X.toData

lemma same_of_iso {Γ : ASeq} {x : Addr} {a : ℕ} {s : Bool}
    {X X' : Annals Γ} (m : Γ x = some (.lit a s)) (i : X.toData.Iso X'.toData) :
    Same (Port.of X m) (Port.of X' m) := ⟨rfl,rfl,i⟩

theorem Same.rename (i : Same L L') : Nonempty (Rename L L') := by
  obtain ⟨Γ,x,a,s,h,X,ι,d⟩ := L
  obtain ⟨Δ,y,b,t,k,Y,κ,g⟩ := L'
  change x = y ∧ ∃ e : Γ = Δ, (e ▸ X : Annals Δ).toData.Iso Y.toData at i
  obtain ⟨rfl,rfl,m⟩ := i
  cases Option.some.inj (h.symm.trans k)
  change X.toData.Iso Y.toData at m
  obtain ⟨e,n,a,r⟩ := signed_of_iso d g m
  exact ⟨⟨e,rfl,rfl,n,a,r⟩⟩

namespace Rename
variable (l : Rename L L') (r : Rename R R')

lemma atRoot (l : Rename L L') (u : L.T) :
    L'.atRoot (l.e u.1,u.2) ↔ L.atRoot u := by
  rw [Port.atRoot_iff,Port.atRoot_iff,← l.addr]
  exact exists_congr fun s => (l.rows _ u s).symm

lemma used (l : Rename L L') (i : L.ι) : L.used i ↔ L'.used (l.e i) := by
  unfold Port.used
  rw [← l.pol]
  exact (l.atRoot (i,L.s)).symm

def hitEquiv : L.Hit ≃ L'.Hit := l.e.subtypeEquiv l.used

def restEquiv : L.Rest ≃ L'.Rest :=
  l.e.subtypeEquiv (fun i => not_congr (l.used i))

def wires : Wires L R ≃ Wires L' R' :=
  l.restEquiv.sumCongr (l.hitEquiv.prodCongr r.e)

def origin : Origin L R → Origin L' R'
  | .inl u => .inl (l.e u.1,u.2)
  | .inr (i,v) => .inr (l.hitEquiv i,r.e v.1,v.2)

lemma project (w : Ends L R) :
    proj L' R' (l.wires r w.1,w.2) = origin l r (proj L R w) := by
  rcases w with ⟨i|⟨i,j⟩,b⟩
  · rfl
  change proj L' R' (cp (l.hitEquiv i) (r.e j,b)) = origin l r (proj L R (cp i (j,b)))
  by_cases p : R.atRoot (j,b)
  · rw [proj_hit _ ((r.atRoot (j,b)).mpr p),proj_hit i p]; rfl
  · rw [proj_cp _ (mt (r.atRoot (j,b)).mp p),proj_cp i p]; rfl

lemma rel_iff (u v : Origin L R) :
    rel L R u v ↔ rel L' R' (l.origin r u) (l.origin r v) := by
  rcases u with x|⟨i,x⟩ <;> rcases v with y|⟨j,y⟩
  · exact l.adj x y
  · rfl
  · rfl
  · exact and_congr l.hitEquiv.injective.eq_iff.symm (r.adj x y)

theorem congr (l : Rename L L') (r : Rename R R')
    (h : Frame L R Ω) (ok : Allowed L R) (h' : Frame L' R' Ω) (ok' : Allowed L' R') :
    (compose h ok).toData.Iso (compose h' ok').toData := by
  apply iso_of_signed (signOut h ok) (signOut h' ok') (l.wires r)
  · intro u v
    rw [signOut_graph,signOut_graph]
    change (graphOf L R).Adj u v ↔ (graphOf L' R').Adj (l.wires r u.1,u.2) (l.wires r v.1,v.2)
    rw [adj_def,adj_def,l.project,l.project]
    exact l.rel_iff r _ _
  · intro z u s
    have e := l.project r u
    cases a : proj L R u with
    | inl x =>
      rw [a] at e
      exact (h.rows_left ok a).trans ((l.rows z x s).trans (h'.rows_left ok' e).symm)
    | inr q =>
      rcases q with ⟨i,y⟩
      rw [a] at e
      exact (h.rows_right ok a).trans ((r.rows z y s).trans (h'.rows_right ok' e).symm)

end Rename

theorem compose_congr (l : Same L L') (r : Same R R')
    (h : Frame L R Ω) (ok : Allowed L R) (h' : Frame L' R' Ω) (ok' : Allowed L' R') :
    (compose h ok).toData.Iso (compose h' ok').toData :=
  l.rename.some.congr r.rename.some h ok h' ok'

end PWS.LKStar.Units.Structural.Atomic
