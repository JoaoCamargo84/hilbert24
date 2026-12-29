import ProofsWithoutSyntax.LKStarHughesHub
import ProofsWithoutSyntax.LKStarHughesRules

/-!
# The component test of G6 for couplings

`Tight` is a local form of the test `JoinOK`. It makes sense for a coupling
that does not lift. If w is adjacent to x and to y, and lies below the
conjunction at which x and y part, then x and y are adjacent. For Annals
proofs both conditions agree, because their graphs have no induced P4.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Image (Annals JoinOK Test Together ClosedIn hit down row)
open Perm (Addr ASeq)

variable {Γ Δ : ASeq} {A B : Formula} {p q r : Path} {b c : Bool} {V : Type}
  {G : SimpleGraph V} {P : V → Path → Prop}

/-- The connective at which p and q part lies above r. -/
def Inside : Path → Path → Path → Prop
  | a :: p, b :: q, c :: r => a = b → a = c ∧ Inside p q r
  | _, _, _ => False

@[simp] lemma inside_same : Inside (b :: p) (b :: q) (c :: r) ↔ b = c ∧ Inside p q r := by
  simp [Inside]

lemma inside_part (h : b ≠ c) {d : Bool} : Inside (b :: p) (c :: q) (d :: r) :=
  fun e => (h e).elim

/-- What the test needs to know about the tokens below one formula. -/
structure Grounded (G : SimpleGraph V) (A : Formula) (P : V → Path → Prop) : Prop where
  spot : ∀ {x p}, P x p → ∃ a, Spot A p a
  one : ∀ {x p q}, P x p → P x q → p = q
  hom : ∀ {x y p q}, P x p → P y q → G.Adj x y → Cross A p q
  lift : ∀ {x p q}, P x p → Cross A p q → ∃ y r, P y r ∧ G.Adj x y ∧ ¬ Cross A r q

/-- The local test below one formula. -/
def Local (G : SimpleGraph V) (A : Formula) (P : V → Path → Prop) : Prop :=
  ∀ ⦃x y w p q r⦄, P x p → P y q → P w r → G.Adj x w → G.Adj w y → Inside p q r →
    Cross A p q → G.Adj x y

lemma cross_heads (h : Cross (disj A B) p q) : ∃ b p' q', p = b :: p' ∧ q = b :: q' := by
  obtain ⟨⟨a,s⟩,a',t⟩ := cross_spots h
  obtain ⟨b,p,rfl,_⟩ := spot_disj.mp s
  obtain ⟨d,q,rfl,_⟩ := spot_disj.mp t
  obtain ⟨rfl,_⟩ := cross_disj.mp h
  exact ⟨b,p,q,rfl,rfl⟩

lemma Grounded.conj (h : Grounded G (conj A B) P) (b : Bool) :
    Grounded G (cond b B A) (down P b) := by
  have sp {x p} (m : P x (b :: p)) : ∃ a, Spot (cond b B A) p a := by
    obtain ⟨a,k⟩ := h.spot m
    obtain ⟨d,q,e,t⟩ := spot_conj.mp k
    cases e
    exact ⟨a,t⟩
  refine ⟨sp,fun m n => (List.cons.inj (h.one m n)).2,
    fun m n e => cross_inside.mp (h.hom m n e),?_⟩
  intro x p q m k
  obtain ⟨y,r,n,e,f⟩ := h.lift m (cross_inside.mpr k)
  obtain ⟨a,t₀⟩ := h.spot n
  obtain ⟨d,r,rfl,t⟩ := spot_conj.mp t₀
  by_cases g : d = b
  · subst g
    exact ⟨y,r,n,e,fun z => f (cross_inside.mpr z)⟩
  · obtain rfl : d = !b := by cases d <;> cases b <;> simp_all
    obtain ⟨a',t'⟩ := (cross_spots k).2
    exact (f (cross_symm (cross_between t' t))).elim

lemma Grounded.disj (h : Grounded G (disj A B) P) (b : Bool) :
    Grounded G (cond b B A) (down P b) := by
  have sp {x p} (m : P x (b :: p)) : ∃ a, Spot (cond b B A) p a := by
    obtain ⟨a,k⟩ := h.spot m
    obtain ⟨d,q,e,t⟩ := spot_disj.mp k
    cases e
    exact ⟨a,t⟩
  refine ⟨sp,fun m n => (List.cons.inj (h.one m n)).2,
    fun m n e => (cross_disj.mp (h.hom m n e)).2,?_⟩
  intro x p q m k
  obtain ⟨y,r,n,e,f⟩ := h.lift m (cross_disj.mpr ⟨rfl,k⟩)
  obtain ⟨d,p',r',u,rfl⟩ := cross_heads (h.hom m n e)
  cases u
  exact ⟨y,r',n,e,fun z => f (cross_disj.mpr ⟨rfl,z⟩)⟩

/-- In a graph without induced P4, connected vertices have distance at most two. -/
lemma together_near (h : P4Free G) {D : Set V} {x y : V} (m : x ∈ D) (t : Together G D x y) :
    y = x ∨ G.Adj x y ∨ ∃ w ∈ D, G.Adj x w ∧ G.Adj w y := by
  refine t {v | v = x ∨ G.Adj x v ∨ ∃ w ∈ D, G.Adj x w ∧ G.Adj w v} ?_ (.inl rfl)
  intro u v mu _ e k
  rcases k with rfl|k|⟨w,mw,a,b⟩
  · exact .inr (.inl e)
  · exact .inr (.inr ⟨u,mu,k,e⟩)
  · by_cases xu : G.Adj x u
    · exact .inr (.inr ⟨u,mu,xu,e⟩)
    by_cases xv : G.Adj x v
    · exact .inr (.inl xv)
    by_cases wv : G.Adj w v
    · exact .inr (.inr ⟨w,mw,a,wv⟩)
    exact (h x w u v ⟨a,b,e,xu,xv,wv⟩).elim

lemma local_of_test : ∀ {A : Formula} {P : V → Path → Prop}, Test G A P → Local G A P
  | .lit _ _, _, _ => by intro _ _ _ _ _ _ _ _ _ _ _ _ k; exact k.elim
  | .conj A B, P, t => by
    rw [Test] at t
    obtain ⟨j,l,m⟩ := t
    intro x y w p q r px py pw a b i k
    have near : Together G (hit P) x y := fun S c s =>
      c ⟨r,pw⟩ ⟨q,py⟩ b (c ⟨p,px⟩ ⟨r,pw⟩ a s)
    match p, q, r, i, k with
    | false :: p, false :: q, d :: r, i, k =>
      obtain ⟨rfl,i'⟩ := inside_same.mp i
      exact local_of_test l px py pw a b i' k
    | true :: p, true :: q, d :: r, i, k =>
      obtain ⟨rfl,i'⟩ := inside_same.mp i
      exact local_of_test m px py pw a b i' k
    | false :: p, true :: q, d :: r, i, k => exact j.full x ⟨p,px⟩ y ⟨q,py⟩ near
    | true :: p, false :: q, d :: r, i, k => exact (j.full y ⟨q,py⟩ x ⟨p,px⟩ near.symm).symm
  | .disj A B, P, t => by
    rw [Test] at t
    obtain ⟨l,m⟩ := t
    intro x y w p q r px py pw a b i k
    match p, q, r, i, k with
    | false :: p, false :: q, d :: r, i, k =>
      obtain ⟨rfl,i'⟩ := inside_same.mp i
      exact local_of_test l px py pw a b i' k
    | true :: p, true :: q, d :: r, i, k =>
      obtain ⟨rfl,i'⟩ := inside_same.mp i
      exact local_of_test m px py pw a b i' k

lemma test_of_local (h : P4Free G) : ∀ {A : Formula} {P : V → Path → Prop}, Grounded G A P →
    Local G A P → Test G A P
  | .lit _ _, _, _, _ => trivial
  | .conj A B, P, g, l => by
    rw [Test]
    refine ⟨⟨?_,?_⟩,test_of_local h (g.conj false) ?_,test_of_local h (g.conj true) ?_⟩
    · rintro b x ⟨p,m⟩
      obtain ⟨a,k⟩ := g.spot m
      obtain ⟨_,_,e,t⟩ := spot_conj.mp k
      cases e
      obtain ⟨q,a',s⟩ := spot_exists (cond (!b) B A)
      obtain ⟨y,r,n,e,f⟩ := g.lift m (cross_between t s)
      obtain ⟨a'',k'⟩ := g.spot n
      obtain ⟨d,r,rfl,t'⟩ := spot_conj.mp k'
      by_cases u : d = b
      · subst u; exact (f (cross_between t' s)).elim
      · obtain rfl : d = !b := by cases d <;> cases b <;> simp_all
        exact ⟨y,⟨r,n⟩,e⟩
    · rintro x ⟨p,m⟩ y ⟨q,n⟩ t
      rcases together_near h (D:=hit P) ⟨_,m⟩ t with rfl|k|⟨w,⟨r,mw⟩,a,b⟩
      · cases g.one m n
      · exact k
      · obtain ⟨_,k⟩ := g.spot mw
        obtain ⟨d,r,rfl,_⟩ := spot_conj.mp k
        obtain ⟨_,k⟩ := g.spot m
        obtain ⟨_,_,e,s⟩ := spot_conj.mp k
        cases e
        obtain ⟨_,k⟩ := g.spot n
        obtain ⟨_,_,e,s'⟩ := spot_conj.mp k
        cases e
        exact l m n mw a b (inside_part (by decide)) (cross_between (b:=false) s s')
    · exact fun _ _ _ _ _ _ a b c d e i k => l a b c d e (inside_same.mpr ⟨rfl,i⟩) k
    · exact fun _ _ _ _ _ _ a b c d e i k => l a b c d e (inside_same.mpr ⟨rfl,i⟩) k
  | .disj A B, P, g, l => by
    rw [Test]
    refine ⟨test_of_local h (g.disj false) ?_,test_of_local h (g.disj true) ?_⟩
    · exact fun _ _ _ _ _ _ a b c d e i k => l a b c d e (inside_same.mpr ⟨rfl,i⟩) k
    · exact fun _ _ _ _ _ _ a b c d e i k => l a b c d e (inside_same.mpr ⟨rfl,i⟩) k

/-! ## Couplings -/

namespace Linking

variable {X : Linking Γ} {Y : Linking Δ}

/-- The local test at every conjunction of the target. -/
def Tight (X : Linking Γ) : Prop := ∀ ⦃x y w⦄, X.C.Adj x w → X.C.Adj w y →
  Inside (X.loc x).2 (X.loc y).2 (X.loc w).2 → (raw Γ).Adj (X.loc x) (X.loc y) → X.C.Adj x y

lemma Iso.tight (h : X.Iso Y) (e : Δ = Γ) (t : X.Tight) : Y.Tight := by
  subst e
  obtain ⟨e,a,b⟩ := h
  intro x y w c d i r
  obtain ⟨x,s⟩ := x
  obtain ⟨y,s'⟩ := y
  obtain ⟨w,s''⟩ := w
  obtain ⟨x,rfl⟩ := e.surjective x
  obtain ⟨y,rfl⟩ := e.surjective y
  obtain ⟨w,rfl⟩ := e.surjective w
  rw [b (x,s),b (y,s'),b (w,s'')] at i
  rw [b (x,s),b (y,s')] at r
  exact (a (x,s) (y,s')).mp (t ((a (x,s) (w,s'')).mpr c) ((a (w,s'') (y,s')).mpr d) i r)

/-- The records of the tokens at root z. -/
def rows (X : Linking Γ) (z : Addr) (u : Token X.ι) (p : Path) : Prop := X.loc u = (z,p)

lemma rows_grounded (l : X.Lifts Set.univ) {z : Addr} (m : Γ z = some A) :
    Grounded X.C A (X.rows z) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x p e
    obtain ⟨B,k,s⟩ := X.leaf x
    rw [e] at k s
    cases Option.some.inj (m.symm.trans k)
    exact ⟨_,s⟩
  · intro x p q e f
    exact congrArg Prod.snd (e.symm.trans f)
  · intro x y p q e f a
    have := X.hom a
    rw [e,f,raw_at (l:=(z,p)) m] at this
    exact this.2
  · intro x p q e k
    obtain ⟨v,_,a,n⟩ := l (u:=x) (Set.mem_univ _) (y:=(z,q))
      (by rw [e]; exact (raw_at (l:=(z,p)) m).mpr ⟨rfl,k⟩)
    have root : (X.loc v).1 = z := (X.hom a).1.symm.trans (by rw [e])
    refine ⟨v,(X.loc v).2,Prod.ext root rfl,a,fun c => n ?_⟩
    rw [show X.loc v = (z,(X.loc v).2) from Prod.ext root rfl]
    exact (raw_at (l:=(z,_)) m).mpr ⟨rfl,c⟩

/-- For a coupling that lifts, the local condition is the component test. -/
theorem tight_iff (l : X.Lifts Set.univ) :
    X.Tight ↔ ∀ z A, Γ z = some A → Test X.C A (X.rows z) := by
  constructor
  · intro t z A m
    refine test_of_local X.p4 (rows_grounded l m) ?_
    intro x y w p q r e f g a b i k
    refine t a b (by rw [e,f,g]; exact i) ?_
    rw [e,f]
    exact (raw_at (l:=(z,p)) m).mpr ⟨rfl,k⟩
  · intro t x y w a b i r
    obtain ⟨e,A,m,k⟩ := r
    have e' : (X.loc w).1 = (X.loc x).1 := (X.hom a).1.symm
    exact local_of_test (t _ A m) (x:=x) (y:=y) (w:=w) (p:=(X.loc x).2) (q:=(X.loc y).2)
      (r:=(X.loc w).2) rfl (Prod.ext e.symm rfl) (Prod.ext e' rfl) a b i k

end Linking

open Linking

/-- On Annals proofs the local condition is the predicate of G6. -/
theorem joinOK_iff_tight (Z : Annals Γ) : JoinOK Z ↔ (ofAnnals Z).Tight := by
  rw [tight_iff (ofAnnals_lifts Z)]
  obtain ⟨φ,adj,_,over⟩ := ofAnnals_data Z
  let f : Token (ofAnnals Z).ι ≃ Z.W := φ
  have key (z : Addr) (u : Token (ofAnnals Z).ι) (s : Path) :
      (ofAnnals Z).rows z u s ↔ row Z.h z (f u) s := by
    have k : loc (Z.h (f u)) = (ofAnnals Z).loc u :=
      (congrArg loc (over u)).trans ((ofAnnals Z).site_loc u)
    change (ofAnnals Z).loc u = (z,s) ↔ _
    rw [← k]
    exact Prod.ext_iff
  constructor
  · intro h z A m
    refine (h z A m).map f.symm (fun x y => ?_) (fun x s => ?_)
    · have := adj (f.symm x) (f.symm y)
      rw [show φ (f.symm x) = x from f.apply_symm_apply x,
        show φ (f.symm y) = y from f.apply_symm_apply y] at this
      exact this.symm
    · have := key z (f.symm x) s
      rw [f.apply_symm_apply] at this
      exact this.symm
  · exact fun h z A m => (h z A m).map f adj (key z)

end PWS.LKStar.Hughes
