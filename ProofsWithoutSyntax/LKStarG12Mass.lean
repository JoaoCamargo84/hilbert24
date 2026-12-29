import ProofsWithoutSyntax.LKStarAgreementOrderedInvariant
import ProofsWithoutSyntax.LKStarG12Statements

/-!
# Counting components

G6 counts the Mix rules of a proof: the number of links is 1 plus the components at all
conjunctions plus the Mix rules. This file carries the count to linkings over any target
and compares it for a graph and a subgraph with the same vertices.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Mass

open PWS.LKStar.Formula
open Image (Annals ClosedIn Together Join Test block blocks hit down localJoins row JoinOK Covers
  joins hit_down)
open Perm (Addr ASeq)
open Hughes hiding Joined
open Hughes.Linking

/-! ## Graphs with the same edges below a root -/

section Graphs

variable {V W : Type} {G H : SimpleGraph V} {K : SimpleGraph W} {D : Set V}
  {P : V → Path → Prop} {Q : W → Path → Prop} {f : W → V} {A : Formula} {u v : V} {x y : W}

/-- f lists the vertices below P, with their paths and edges. -/
structure Copy (G : SimpleGraph V) (K : SimpleGraph W) (P : V → Path → Prop)
    (Q : W → Path → Prop) (f : W → V) : Prop where
  inj : Function.Injective f
  adj : ∀ x y, x ∈ hit Q → y ∈ hit Q → (K.Adj x y ↔ G.Adj (f x) (f y))
  row : ∀ x s, Q x s ↔ P (f x) s
  all : ∀ u ∈ hit P, ∃ x, f x = u

namespace Copy

variable (c : Copy G K P Q f)
include c

lemma hits : x ∈ hit Q ↔ f x ∈ hit P := exists_congr fun s => c.row x s

lemma down (b : Bool) : Copy G K (down P b) (down Q b) f where
  inj := c.inj
  adj := fun x y m n => c.adj x y (hit_down m) (hit_down n)
  row := fun x s => c.row x (b :: s)
  all := fun u m => c.all u (hit_down m)

lemma together (hx : x ∈ hit Q) :
    Together K (hit Q) x y ↔ Together G (hit P) (f x) (f y) := by
  constructor
  · intro h S k m
    exact h (f ⁻¹' S) (fun a b ha hb e n => k (c.hits.mp ha) (c.hits.mp hb)
      ((c.adj a b ha hb).mp e) n) m
  · intro h S k m
    obtain ⟨z,n,e⟩ := h (f '' S) (by
      rintro _ b ha hb e ⟨a,n,rfl⟩
      obtain ⟨b,rfl⟩ := c.all b hb
      have ha := c.hits.mpr ha
      have hb := c.hits.mpr hb
      exact ⟨b,k ha hb ((c.adj a b ha hb).mpr e) n,rfl⟩) ⟨x,m,rfl⟩
    rwa [← c.inj e]

lemma count : (blocks K (hit Q)).ncard = (blocks G (hit P)).ncard := by
  have image {x} (hx : x ∈ hit Q) : f '' block K (hit Q) x = block G (hit P) (f x) := by
    ext v
    constructor
    · rintro ⟨y,m,rfl⟩; exact (c.together hx).mp m
    · intro m
      obtain ⟨y,rfl⟩ := c.all v (Image.block_mem (c.hits.mp hx) m)
      exact ⟨y,(c.together hx).mpr m,rfl⟩
  have eq : (fun B => f '' B) '' blocks K (hit Q) = blocks G (hit P) := by
    ext B
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩; exact ⟨f x,c.hits.mp hx,(image hx).symm⟩
    · rintro ⟨u,hu,rfl⟩
      obtain ⟨x,rfl⟩ := c.all u hu
      exact ⟨_,⟨x,c.hits.mpr hu,rfl⟩,image (c.hits.mpr hu)⟩
  rw [← eq,Set.ncard_image_of_injective _ (Set.image_injective.mpr c.inj)]

lemma mass : localJoins K A Q = localJoins G A P := by
  induction A generalizing P Q with
  | lit => rfl
  | disj A B i j => simp only [localJoins,i (c.down false),j (c.down true)]
  | conj A B i j => simp only [localJoins,c.count,i (c.down false),j (c.down true)]

lemma join : Join K Q ↔ Join G P := by
  constructor
  · intro j
    constructor
    · intro b u hu
      obtain ⟨x,rfl⟩ := c.all u (hit_down hu)
      obtain ⟨y,m,e⟩ := j.crosses b x ((c.down b).hits.mpr hu)
      exact ⟨f y,(c.down !b).hits.mp m,(c.adj x y ((c.hits).mpr (hit_down hu)) (hit_down m)).mp e⟩
    · intro u hu v hv t
      obtain ⟨x,rfl⟩ := c.all u (hit_down hu)
      obtain ⟨y,rfl⟩ := c.all v (hit_down hv)
      have hx := (c.down false).hits.mpr hu
      have hy := (c.down true).hits.mpr hv
      exact (c.adj x y (hit_down hx) (hit_down hy)).mp
        (j.full x hx y hy ((c.together (hit_down hx)).mpr t))
  · intro j
    constructor
    · intro b x hx
      obtain ⟨u,m,e⟩ := j.crosses b (f x) ((c.down b).hits.mp hx)
      obtain ⟨y,rfl⟩ := c.all u (hit_down m)
      have m := (c.down !b).hits.mpr m
      exact ⟨y,m,(c.adj x y (hit_down hx) (hit_down m)).mpr e⟩
    · intro x hx y hy t
      exact (c.adj x y (hit_down hx) (hit_down hy)).mpr
        (j.full _ ((c.down false).hits.mp hx) _ ((c.down true).hits.mp hy)
          ((c.together (hit_down hx)).mp t))

lemma test : Test K A Q ↔ Test G A P := by
  induction A generalizing P Q with
  | lit => exact Iff.rfl
  | disj A B i j => exact and_congr (i (c.down false)) (j (c.down true))
  | conj A B i j => exact and_congr c.join (and_congr (i (c.down false)) (j (c.down true)))

end Copy

/-! ## One end at every leaf -/

/-- The number of conjunctions. -/
def ands : Formula → ℕ
  | .lit _ _ => 0
  | .conj A B => ands A + ands B + 1
  | .disj A B => ands A + ands B

/-- Every leaf of A has an end, and all edges are present. -/
structure Full (G : SimpleGraph V) (A : Formula) (P : V → Path → Prop) : Prop where
  leaf : ∀ {u p}, P u p → ∃ a, Spot A p a
  all : ∀ {p a}, Spot A p a → ∃ u, P u p
  adj : ∀ {u v p q}, P u p → P v q → Cross A p q → G.Adj u v

lemma Full.conj {A B : Formula} (h : Full G (conj A B) P) (b : Bool) :
    Full G (cond b B A) (down P b) where
  leaf := by intro u p m; have := h.leaf m; cases b <;> exact this
  all := by intro p a m; refine h.all (p:=b :: p) (a:=a) ?_; cases b <;> exact m
  adj := by intro u v p q m n k; refine h.adj m n ?_; cases b <;> exact k

lemma Full.disj {A B : Formula} (h : Full G (disj A B) P) (b : Bool) :
    Full G (cond b B A) (down P b) where
  leaf := by intro u p m; have := h.leaf m; cases b <;> exact this
  all := by intro p a m; refine h.all (p:=b :: p) (a:=a) ?_; cases b <;> exact m
  adj := by intro u v p q m n k; refine h.adj m n ?_; cases b <;> exact k

theorem Full.test (h : Full G A P) : Test G A P ∧ localJoins G A P = ands A := by
  induction A generalizing P with
  | lit => exact ⟨trivial,rfl⟩
  | disj A B i j =>
    obtain ⟨a,a'⟩ := i (h.disj false)
    obtain ⟨b,b'⟩ := j (h.disj true)
    exact ⟨⟨a,b⟩,by simp only [localJoins,ands,a',b']⟩
  | conj A B i j =>
    obtain ⟨a,a'⟩ := i (h.conj false)
    obtain ⟨b,b'⟩ := j (h.conj true)
    -- ends on different sides
    have cross {u v : V} {b : Bool} (m : u ∈ hit (down P b)) (n : v ∈ hit (down P !b)) :
        G.Adj u v := by
      obtain ⟨p,m⟩ := m
      obtain ⟨q,n⟩ := n
      obtain ⟨_,k⟩ := h.leaf m
      obtain ⟨_,l⟩ := h.leaf n
      refine h.adj m n ?_
      cases b
      · exact ⟨⟨_,k⟩,_,l⟩
      · exact ⟨⟨_,k⟩,_,l⟩
    have some_ (b : Bool) : ∃ v, v ∈ hit (down P b) := by
      cases b
      · obtain ⟨p,_,s⟩ := spot_exists A
        obtain ⟨v,m⟩ := (h.conj false).all s
        exact ⟨v,p,m⟩
      · obtain ⟨p,_,s⟩ := spot_exists B
        obtain ⟨v,m⟩ := (h.conj true).all s
        exact ⟨v,p,m⟩
    have side {u} (m : u ∈ hit P) : ∃ b, u ∈ hit (down P b) := by
      obtain ⟨p,m⟩ := m
      obtain ⟨_,k⟩ := h.leaf m
      cases p with
      | nil => exact k.elim
      | cons b p => exact ⟨b,p,m⟩
    have near {u v b} (m : u ∈ hit (down P b)) (n : v ∈ hit (down P !b)) :
        Together G (hit P) u v := fun S k z => k (hit_down m) (hit_down n) (cross m n) z
    have one : (blocks G (hit P)).ncard = 1 := by
      refine Image.blocks_one (let ⟨v,m⟩ := some_ false; ⟨v,hit_down m⟩) fun u m v n => ?_
      obtain ⟨b,m⟩ := side m
      obtain ⟨b',n⟩ := side n
      by_cases e : b' = b
      · subst e
        obtain ⟨w,k⟩ := some_ (!b')
        exact (near m k).trans (near n k).symm
      · obtain rfl : b' = !b := by cases b <;> cases b' <;> simp_all
        exact near m n
    refine ⟨⟨⟨fun b u m => ?_,fun u m v n _ => cross m n⟩,a,b⟩,?_⟩
    · obtain ⟨v,k⟩ := some_ (!b)
      exact ⟨v,k,cross m k⟩
    · simp only [localJoins,ands,one,a',b']; ring

/-! ## Fewer edges -/

/-- A subgraph has at least as many components. With the same number it has the same ones. -/
lemma blocks_le [Finite V] (le : ∀ {x y}, H.Adj x y → G.Adj x y) :
    (blocks G D).ncard ≤ (blocks H D).ncard ∧ ((blocks G D).ncard = (blocks H D).ncard →
      ∀ u ∈ D, ∀ v ∈ D, Together G D u v → Together H D u v) := by
  have up {u v} (h : Together H D u v) : Together G D u v :=
    fun S k m => h S (fun a b ha hb e => k ha hb (le e)) m
  let F (B : Set V) : Set V := {v | ∃ u ∈ B, Together G D u v}
  have at_ (u : V) : F (block H D u) = block G D u := by
    ext v
    exact ⟨fun ⟨w,a,b⟩ => (up a).trans b,fun h => ⟨u,Together.refl _ _ _,h⟩⟩
  have eq : F '' blocks H D = blocks G D := by
    ext B
    constructor
    · rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩; exact ⟨u,hu,(at_ u).symm⟩
    · rintro ⟨u,hu,rfl⟩; exact ⟨_,⟨u,hu,rfl⟩,at_ u⟩
  have fin : (blocks H D).Finite := (Set.toFinite D).image _
  refine ⟨eq ▸ Set.ncard_image_le fin,fun h u hu v hv t => ?_⟩
  have inj : Set.InjOn F (blocks H D) := Set.injOn_of_ncard_image_eq (eq ▸ h) fin
  have same : block G D u = block G D v := by
    ext w
    exact ⟨fun k => t.symm.trans k,fun k => t.trans k⟩
  have : block H D u = block H D v :=
    inj ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩ ((at_ u).trans (same.trans (at_ v).symm))
  change v ∈ block H D u
  rw [this]; exact Together.refl _ _ _

/-- The same for all conjunctions below a root. -/
theorem mass_le [Finite V] (le : ∀ {x y}, H.Adj x y → G.Adj x y) :
    localJoins G A P ≤ localJoins H A P ∧ (localJoins G A P = localJoins H A P →
      ∀ {u v p q}, P u p → P v q → Cross A p q → G.Adj u v → Together H (hit P) u v) := by
  induction A generalizing P with
  | lit => exact ⟨le_rfl,fun _ _ _ _ _ _ _ k => k.elim⟩
  | disj A B i j =>
    obtain ⟨a,a'⟩ := i (P:=down P false)
    obtain ⟨b,b'⟩ := j (P:=down P true)
    refine ⟨Nat.add_le_add a b,fun h u v p q hu hv k e => ?_⟩
    simp only [localJoins] at h
    rcases p with _|⟨_|_,p⟩ <;> rcases q with _|⟨_|_,q⟩ <;> try exact k.elim
    · exact (a' (by omega) hu hv k e).mono fun _ => hit_down
    · exact (b' (by omega) hu hv k e).mono fun _ => hit_down
  | conj A B i j =>
    obtain ⟨a,a'⟩ := i (P:=down P false)
    obtain ⟨b,b'⟩ := j (P:=down P true)
    obtain ⟨d,d'⟩ := blocks_le (D:=hit P) le
    refine ⟨Nat.add_le_add d (Nat.add_le_add a b),fun h u v p q hu hv k e => ?_⟩
    simp only [localJoins] at h
    exact d' (by omega) u ⟨_,hu⟩ v ⟨_,hv⟩ fun S c m => c ⟨_,hu⟩ ⟨_,hv⟩ e m

/-- The join condition for a subgraph that lifts and keeps the edges inside its components. -/
theorem test_sub (le : ∀ {x y}, H.Adj x y → G.Adj x y)
    (leaf : ∀ {u p}, P u p → ∃ a, Spot A p a)
    (hom : ∀ {u v p q}, H.Adj u v → P u p → P v q → Cross A p q)
    (stay : ∀ {u v}, u ∈ hit P → Together H (hit P) u v → G.Adj u v → H.Adj u v)
    (lift : ∀ {u p q}, P u p → Cross A p q → ∃ v r, P v r ∧ H.Adj u v ∧ ¬ Cross A r q)
    (t : Test G A P) : Test H A P := by
  induction A generalizing P with
  | lit => trivial
  | disj A B i j =>
    have half (b : Bool) : (∀ {u p}, down P b u p → ∃ a, Spot (cond b B A) p a) ∧
        (∀ {u v p q}, H.Adj u v → down P b u p → down P b v q → Cross (cond b B A) p q) ∧
        (∀ {u v}, u ∈ hit (down P b) → Together H (hit (down P b)) u v → G.Adj u v → H.Adj u v) ∧
        ∀ {u p q}, down P b u p → Cross (cond b B A) p q →
          ∃ v r, down P b v r ∧ H.Adj u v ∧ ¬ Cross (cond b B A) r q := by
      refine ⟨fun {u p} m => ?_,fun {u v p q} e m n => ?_,
        fun m n e => stay (hit_down m) (n.mono fun _ => hit_down) e,fun {u p q} m k => ?_⟩
      · have := leaf (p:=b :: p) m; cases b <;> exact this
      · have := hom (p:=b :: p) (q:=b :: q) e m n; cases b <;> exact this
      · obtain ⟨v,r,a,e,n⟩ := lift (p:=b :: p) (q:=b :: q) m (by cases b <;> exact k)
        have c := hom e m a
        rcases r with _|⟨b',r⟩
        · cases b <;> exact c.elim
        · obtain rfl : b' = b := by cases b <;> cases b' <;> first | rfl | exact c.elim
          exact ⟨v,r,a,e,by cases b' <;> exact n⟩
    exact ⟨i (half false).1 (half false).2.1 (half false).2.2.1 (half false).2.2.2 t.1,
      j (half true).1 (half true).2.1 (half true).2.2.1 (half true).2.2.2 t.2⟩
  | conj A B i j =>
    -- leaves on different sides cross
    have over {b : Bool} {r q : Path} {a a'} (m : Spot (conj A B) (b :: r) a)
        (n : Spot (conj A B) ((!b) :: q) a') : Cross (conj A B) (b :: r) ((!b) :: q) := by
      cases b
      · exact ⟨⟨_,m⟩,_,n⟩
      · exact ⟨⟨_,m⟩,_,n⟩
    have half (b : Bool) : (∀ {u p}, down P b u p → ∃ a, Spot (cond b B A) p a) ∧
        (∀ {u v p q}, H.Adj u v → down P b u p → down P b v q → Cross (cond b B A) p q) ∧
        (∀ {u v}, u ∈ hit (down P b) → Together H (hit (down P b)) u v → G.Adj u v → H.Adj u v) ∧
        ∀ {u p q}, down P b u p → Cross (cond b B A) p q →
          ∃ v r, down P b v r ∧ H.Adj u v ∧ ¬ Cross (cond b B A) r q := by
      refine ⟨fun {u p} m => ?_,fun {u v p q} e m n => ?_,
        fun m n e => stay (hit_down m) (n.mono fun _ => hit_down) e,fun {u p q} m k => ?_⟩
      · have := leaf (p:=b :: p) m; cases b <;> exact this
      · have := hom (p:=b :: p) (q:=b :: q) e m n; cases b <;> exact this
      · have k' : Cross (conj A B) (b :: p) (b :: q) := by cases b <;> exact k
        obtain ⟨v,r,a,e,n⟩ := lift (p:=b :: p) (q:=b :: q) m k'
        obtain ⟨_,l⟩ := leaf a
        obtain ⟨_,l'⟩ := (cross_spots k').2
        rcases r with _|⟨b',r⟩
        · exact l.elim
        · obtain rfl : b' = b := by
            by_contra d
            obtain rfl : b = !b' := by cases b <;> cases b' <;> simp_all
            exact n (over l l')
          exact ⟨v,r,a,e,by cases b' <;> exact n⟩
    refine ⟨⟨fun b u m => ?_,fun u m v n k => ?_⟩,
      i (half false).1 (half false).2.1 (half false).2.2.1 (half false).2.2.2 t.2.1,
      j (half true).1 (half true).2.1 (half true).2.2.1 (half true).2.2.2 t.2.2⟩
    · obtain ⟨p,m⟩ := m
      obtain ⟨_,l⟩ := leaf m
      obtain ⟨q,a,s⟩ : ∃ q a, Spot (conj A B) ((!b) :: q) a := by
        cases b
        · exact spot_exists B
        · exact spot_exists A
      obtain ⟨v,r,m',e,n⟩ := lift m (over l s)
      obtain ⟨_,l'⟩ := leaf m'
      rcases r with _|⟨b',r⟩
      · exact l'.elim
      · obtain rfl : b' = !b := by
          by_contra d
          obtain rfl : b' = b := by cases b <;> cases b' <;> simp_all
          exact n (over l' s)
        exact ⟨v,⟨r,m'⟩,e⟩
    · refine stay (hit_down m) k (t.1.full u m v n fun S c => k S fun a b ha hb e => c ha hb (le e))

end Graphs

end PWS.LKStar.G12.Mass
