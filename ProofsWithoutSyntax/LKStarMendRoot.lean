import ProofsWithoutSyntax.LKStarMcKinleyPreserve

/-!
# The component test at one root

`TightAt X z` is the local form of the G6 test at the root z alone. Projection, conjunction,
opening and closing a disjunction keep it at every root whose sources pass it.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Mend

open PWS.LKStar.Formula Hughes Hughes.Linking
open Image (Annals JoinOK Test Together ClosedIn row)
open Perm (Addr ASeq)

variable {Γ Γ' Δ : ASeq} {A B : Formula} {i j c z : Addr} {b : Bool} {l m n : Loc}
  {a a' a'' : Atom ℕ} {X : Linking Γ} {Y : Linking Γ'} {S : Set Loc} {φ : Loc → Loc}

/-- The local test at the conjunctions of one root. -/
def TightAt (X : Linking Γ) (z : Addr) : Prop := ∀ ⦃x y w⦄, (X.loc x).1 = z → X.C.Adj x w →
  X.C.Adj w y → Inside (X.loc x).2 (X.loc y).2 (X.loc w).2 →
    (raw Γ).Adj (X.loc x) (X.loc y) → X.C.Adj x y

lemma tight_all : X.Tight ↔ ∀ z, TightAt X z :=
  ⟨fun h _ _ _ _ _ => fun a b i r => h a b i r,fun h _ _ _ a b i r => h _ rfl a b i r⟩

lemma TightAt.iso {Y : Linking Γ} (h : X.Iso Y) (t : TightAt X z) : TightAt Y z := by
  obtain ⟨e,a,b⟩ := h
  rintro ⟨x,s⟩ ⟨y,s'⟩ ⟨w,s''⟩ q c d i r
  obtain ⟨x,rfl⟩ := e.surjective x
  obtain ⟨y,rfl⟩ := e.surjective y
  obtain ⟨w,rfl⟩ := e.surjective w
  rw [b (x,s)] at q
  rw [b (x,s),b (y,s'),b (w,s'')] at i
  rw [b (x,s),b (y,s')] at r
  exact (a (x,s) (y,s')).mp (t q ((a (x,s) (w,s'')).mpr c) ((a (w,s'') (y,s')).mpr d) i r)

lemma TightAt.keep (t : TightAt X z) (K : Set X.ι) : TightAt (X.keep K) z :=
  fun _ _ _ q a b i r => t q a b i r

lemma TightAt.core (t : TightAt X z) : TightAt X.core z := t.keep _

/-- The map creates no new position inside a connective between two adjacent leaves. -/
def Mirrors (Γ : ASeq) (S : Set Loc) (φ : Loc → Loc) : Prop := ∀ ⦃l m n a a' a''⦄, l ∈ S →
  m ∈ S → n ∈ S → Leaf Γ l a → Leaf Γ m a' → Leaf Γ n a'' → (raw Γ).Adj l m →
    (φ l).1 = (φ n).1 → Inside (φ l).2 (φ m).2 (φ n).2 → Inside l.2 m.2 n.2

/-- The test at a root after a move of the leaves, from the roots that they come from. -/
theorem carry_at {K : Set X.ι} {h : Carry Γ Δ S φ} {k : ∀ u, u.1 ∈ K → X.loc u ∈ S}
    (g : Mirrors Γ S φ) (t : ∀ u : Token X.ι, u.1 ∈ K → (φ (X.loc u)).1 = z →
      TightAt X (X.loc u).1) : TightAt (X.carry K h k) z := by
  intro x y w q c d i r
  have mem (u : Token K) := k (u.1.val,u.2) u.1.property
  have lf (u : Token K) := X.leaf (u.1.val,u.2)
  have o := (h.adj (mem x) (mem y) (lf x) (lf y)).mp r
  exact t (x.1.val,x.2) x.1.property q rfl c d
    (g (mem x) (mem y) (mem w) (lf x) (lf y) (lf w) o ((X.carry K h k).hom c).1 i) o

lemma mirrors_strip (h : Γ c = some (conj A B)) (b : Bool) :
    Mirrors Γ {l | ¬ Under c (!b) l} (strip c) :=
  fun _ _ _ _ _ _ x y z k k' k'' o e i => strip_reflects h b x y z k k' k''
    (((project_carry h b).adj x y k k').mpr o).1 e i

/-- The test at a root of a conjunction, from the roots that its tokens come from. -/
theorem conjoin_at (f : Plant Γ Δ i c false A B) (g : Plant Γ' Δ j c true A B)
    (t : ∀ u, (plant i c false (X.loc u)).1 = z → TightAt X (X.loc u).1)
    (t' : ∀ u, (plant j c true (Y.loc u)).1 = z → TightAt Y (Y.loc u).1) :
    TightAt (X.conjoin Y f g) z := by
  have shut {b : Bool} {p q r : Path} : ¬ Inside (b :: p) (b :: q) ((!b) :: r) := fun h => by
    have := (inside_same.mp h).1
    cases b <;> cases this
  rintro ⟨x|x,s⟩ ⟨y|y,s'⟩ ⟨w|w,s''⟩ o d e k r
  · exact t (x,s) o rfl d e (plant_reflects f trivial trivial trivial (X.leaf _) (X.leaf _)
      (X.leaf _) r.1 ((X.conjoin Y f g).hom d).1 k) ((f.adj (X.leaf _) (X.leaf _)).mp r)
  · obtain ⟨p,u⟩ := planted f (show ((x,s) : Token X.ι) ∈ X.port i from d.1)
    obtain ⟨q,v⟩ := planted f (show ((y,s') : Token X.ι) ∈ X.port i from e.1)
    obtain ⟨o',z'⟩ := planted g (show ((w,s'') : Token Y.ι) ∈ Y.port j from d.2)
    change Inside (plant i c false (X.loc (x,s))).2 (plant i c false (X.loc (y,s'))).2
      (plant j c true (Y.loc (w,s''))).2 at k
    rw [u,v,z'] at k
    exact (shut (b:=false) k).elim
  · exact ⟨X.port_portion i e.1 (show X.C.Adj (x,s) (w,s'') from d).symm,e.2⟩
  · exact ⟨d.1,Y.port_portion j d.2 e⟩
  · exact ⟨X.port_portion i d.1 e,d.2⟩
  · exact ⟨e.1,Y.port_portion j e.2 (show Y.C.Adj (x,s) (w,s'') from d).symm⟩
  · obtain ⟨p,u⟩ := planted g (show ((x,s) : Token Y.ι) ∈ Y.port j from d.2)
    obtain ⟨q,v⟩ := planted g (show ((y,s') : Token Y.ι) ∈ Y.port j from e.2)
    obtain ⟨o',z'⟩ := planted f (show ((w,s'') : Token X.ι) ∈ X.port i from d.1)
    change Inside (plant j c true (Y.loc (x,s))).2 (plant j c true (Y.loc (y,s'))).2
      (plant i c false (X.loc (w,s''))).2 at k
    rw [u,v,z'] at k
    exact (shut (b:=true) k).elim
  · exact t' (x,s) o rfl d e (plant_reflects g trivial trivial trivial (Y.leaf _) (Y.leaf _)
      (Y.leaf _) r.1 ((X.conjoin Y f g).hom d).1 k) ((g.adj (Y.leaf _) (Y.leaf _)).mp r)

/-! ## Agreement with the test of G6 -/

/-- For a coupling that lifts, the local test at a root is the component test there. -/
theorem tight_at_iff (l : X.Lifts Set.univ) (m : Γ z = some A) :
    TightAt X z ↔ Test X.C A (X.rows z) := by
  constructor
  · intro t
    refine test_of_local X.p4 (rows_grounded l m) ?_
    intro x y w p q r e f g a b i k
    refine t (by rw [show X.loc x = (z,p) from e]) a b (by rw [e,f,g]; exact i) ?_
    rw [e,f]
    exact (raw_at (l:=(z,p)) m).mpr ⟨rfl,k⟩
  · intro t x y w q a b i r
    subst q
    obtain ⟨e,B,m',k⟩ := r
    cases Option.some.inj (m.symm.trans m')
    have e' : (X.loc w).1 = (X.loc x).1 := (X.hom a).1.symm
    exact local_of_test t (x:=x) (y:=y) (w:=w) (p:=(X.loc x).2) (q:=(X.loc y).2)
      (r:=(X.loc w).2) rfl (Prod.ext e.symm rfl) (Prod.ext e' rfl) a b i k

/-- The test of G6 at one root of an Annals proof. -/
def Passes (Z : Annals Γ) (z : Addr) : Prop := ∀ A, Γ z = some A → Test Z.C A (row Z.h z)

theorem joinOK_iff (Z : Annals Γ) : JoinOK Z ↔ ∀ z, Passes Z z := Iff.rfl

theorem passes_iff (Z : Annals Γ) (m : Γ z = some A) : Passes Z z ↔ TightAt (ofAnnals Z) z := by
  rw [tight_at_iff (ofAnnals_lifts Z) m]
  obtain ⟨φ,adj,_,over⟩ := ofAnnals_data Z
  let f : Token (ofAnnals Z).ι ≃ Z.W := φ
  have key (u : Token (ofAnnals Z).ι) (s : Path) :
      (ofAnnals Z).rows z u s ↔ row Z.h z (f u) s := by
    have k : loc (Z.h (f u)) = (ofAnnals Z).loc u :=
      (congrArg loc (over u)).trans ((ofAnnals Z).site_loc u)
    change (ofAnnals Z).loc u = (z,s) ↔ _
    rw [← k]
    exact Prod.ext_iff
  constructor
  · intro h
    refine (h A m).map f.symm (fun x y => ?_) (fun x s => ?_)
    · have := adj (f.symm x) (f.symm y)
      rw [show φ (f.symm x) = x from f.apply_symm_apply x,
        show φ (f.symm y) = y from f.apply_symm_apply y] at this
      exact this.symm
    · have := key (f.symm x) s
      rw [f.apply_symm_apply] at this
      exact this.symm
  · intro h B m'
    cases Option.some.inj (m.symm.trans m')
    exact h.map f adj key

lemma passes_free (Z : Annals Γ) (m : Γ z = none) : Passes Z z :=
  fun A h => by rw [m] at h; cases h

/-! ## Isomorphisms -/

lemma carry_iso {X' : Linking Γ} {K : Set X.ι} {K' : Set X'.ι} {h : Carry Γ Δ S φ}
    {k : ∀ u, u.1 ∈ K → X.loc u ∈ S} {k' : ∀ u, u.1 ∈ K' → X'.loc u ∈ S} {e : X.ι ≃ X'.ι}
    (a : ∀ u v, X.C.Adj u v ↔ X'.C.Adj (e u.1,u.2) (e v.1,v.2))
    (b : ∀ u, X'.loc (e u.1,u.2) = X.loc u) (s : ∀ i, i ∈ K ↔ e i ∈ K') :
    (X.carry K h k).Iso (X'.carry K' h k') :=
  ⟨e.subtypeEquiv s,fun u v => a (u.1.val,u.2) (v.1.val,v.2),
    fun u => congrArg φ (b (u.1.val,u.2))⟩

lemma project_iso {X' : Linking Γ} (h : X.Iso X') (m : Γ c = some (conj A B)) (b : Bool) :
    (X.project m b).Iso (X'.project m b) := by
  obtain ⟨e,a,k⟩ := h
  refine carry_iso a k fun i => ?_
  exact forall_congr' fun s => by rw [show X'.loc (e i,s) = X.loc (i,s) from k (i,s)]

lemma whole_iso {X' : Linking Γ} (h : X.Iso X') {g : Carry Γ Δ Set.univ φ}
    {k : ∀ u, u.1 ∈ (Set.univ : Set X.ι) → X.loc u ∈ Set.univ}
    {k' : ∀ u, u.1 ∈ (Set.univ : Set X'.ι) → X'.loc u ∈ Set.univ} :
    (X.carry Set.univ g k).Iso (X'.carry Set.univ g k') := by
  obtain ⟨e,a,b⟩ := h
  exact carry_iso a b fun _ => iff_of_true trivial trivial

end PWS.LKStar.Mend
