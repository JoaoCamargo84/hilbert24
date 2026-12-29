import ProofsWithoutSyntax.LKStarSkewCompose
import ProofsWithoutSyntax.LKStarMendTotal

/-!
# Refinements of a target

A refinement replaces formulas of a sequent by formulas that map to them by skew fibrations.
A proof over the refined sequent is also a proof over the original one. Every proof over Γ
comes from a refinement that keeps one chosen root and lists every other root exactly as the
proof uses it. There the test of G6 is only a condition on the chosen root.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Opaque

open PWS.LKStar.Formula Hughes Mend
open Image (Annals JoinOK Test Together row iso_refl iso_symm iso_trans rootsOf)
open Compound (Frame Target Reduce)
open Perm (Addr ASeq)
open Weak (Site FG)

variable {Γ Γ' Δ Δ' Ω Ω' : ASeq} {A : Formula} {i j z : Addr} {X : Annals Γ}

/-! ## Targets -/

lemma target_p4 (Γ : ASeq) : P4Free (Weak.target Γ) := by
  intro a b c d ⟨x,y,z,u,v,w⟩
  exact raw_p4 Γ (loc a) (loc b) (loc c) (loc d) ⟨(loc_adj _ _).mpr x,(loc_adj _ _).mpr y,
    (loc_adj _ _).mpr z,mt (loc_adj _ _).mp u,mt (loc_adj _ _).mp v,mt (loc_adj _ _).mp w⟩

lemma leaves_finite (A : Formula) : Finite (FG A).V := by
  induction A with
  | lit x s => cases s <;> exact inferInstanceAs (Finite Unit)
  | conj A B i j | disj A B i j => exact inferInstanceAs (Finite ((FG A).V ⊕ (FG B).V))

lemma sites_finite (a : (rootsOf Γ).Finite) : Finite (Site Γ) := by
  have fin : Finite (rootsOf Γ) := a.to_subtype
  have some (z : rootsOf Γ) : ∃ A, Γ z.1 = some A := Option.ne_none_iff_exists'.mp z.2
  choose A h using some
  have leaves (z : rootsOf Γ) : Finite (FG (A z)).V := leaves_finite _
  have all : Finite (Σ z : rootsOf Γ, (FG (A z)).V) := by
    let := Fintype.ofFinite (rootsOf Γ)
    let (z : rootsOf Γ) := Fintype.ofFinite (FG (A z)).V
    exact Finite.of_fintype _
  refine Finite.of_surjective (fun u : Σ z : rootsOf Γ, (FG (A z)).V => ⟨u.1.1,A u.1,h u.1,u.2⟩) ?_
  rintro ⟨z,B,l,v⟩
  have m : z ∈ rootsOf Γ := fun n => by rw [l] at n; cases n
  have e : B = A ⟨z,m⟩ := Option.some.inj (l.symm.trans (h ⟨z,m⟩))
  subst e
  exact ⟨⟨_,v⟩,rfl⟩

lemma site_unit (s : Site Γ) : ∃ (x : ℕ) (b : Bool), s.label = if b then .neg x else .pos x := by
  obtain ⟨z,A,h,v⟩ := s
  change ∃ (x : ℕ) (b : Bool), (FG A).label v = _
  clear h
  induction A with
  | lit x b => exact ⟨x,b,by cases b <;> rfl⟩
  | conj A B i j | disj A B i j =>
    rcases v with v|v
    · exact i v
    · exact j v

/-! ## Refinements -/

structure Refine (Γ' Γ : ASeq) where
  map : Site Γ' → Site Γ
  skew : IsSkewFibration (Weak.target Γ') (Weak.target Γ) map
  label : ∀ s, (map s).label = s.label
  root : ∀ s, (map s).z = s.z

namespace Refine

variable (r : Refine Γ' Γ)

/-- The refinement changes nothing at this root. -/
def Fixes (i : Addr) : Prop := Γ' i = Γ i ∧ ∀ s, s.z = i → (r.map s).path = s.path

/-- The same graph and links, seen over the original sequent. -/
def push (a : Target Γ') (X : Annals Γ') : Annals Γ where
  W := X.W
  instFintype := X.instFintype
  C := X.C
  colouring := X.colouring
  h := r.map ∘ X.h
  isCograph := X.isCograph
  isColouring := X.isColouring
  isNice := X.isNice
  isSkewFibration := by
    have := X.instFintype
    have := sites_finite a.fin
    exact skew_comp (isCograph_iff.mp X.isCograph).2 (target_p4 _) (target_p4 _)
      X.isSkewFibration r.skew
  axiomatic := fun v => by
    simpa only [IsAxiomatic,Function.comp_apply,r.label] using X.axiomatic v

theorem push_iso {X Y : Annals Γ'} (a : Target Γ') (h : X.toData.Iso Y.toData) :
    (r.push a X).toData.Iso (r.push a Y).toData := by
  obtain ⟨e,p,q,s⟩ := h
  exact ⟨e,p,q,fun u => congrArg r.map (s u)⟩

theorem push_passes {r : Refine Γ' Γ} (a : Target Γ') (f : r.Fixes i) {X : Annals Γ'} :
    Passes (r.push a X) i ↔ Passes X i := by
  have key (v : X.W) (s : Path) : row (r.push a X).h i v s ↔ row X.h i v s := by
    change (r.map (X.h v)).z = i ∧ (r.map (X.h v)).path = s ↔ (X.h v).z = i ∧ (X.h v).path = s
    rw [r.root]
    exact and_congr_right fun e => by rw [f.2 _ e]
  constructor
  · intro h A m
    exact (h A (f.1 ▸ m)).map (Equiv.refl _) (fun _ _ => Iff.rfl) key
  · intro h A m
    exact (h A (f.1.trans m)).map (Equiv.refl _) (fun _ _ => Iff.rfl) fun v s => (key v s).symm

/-- The identity. -/
def refl (Γ : ASeq) : Refine Γ Γ :=
  ⟨id,⟨fun _ _ e => e,fun _ w e => ⟨w,e,(Weak.target Γ).irrefl⟩⟩,fun _ => rfl,fun _ => rfl⟩

lemma refl_push (a : Target Γ) (X : Annals Γ) : ((refl Γ).push a X).toData.Iso X.toData :=
  ⟨Equiv.refl _,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,fun _ => rfl⟩

end Refine

/-! ## Listing every root but one -/

/-- What is needed at one root. -/
structure Cell (X : Annals Γ) (i z : Addr) (A : Formula) (h : Γ z = some A) (B : Formula)
    (φ : (FG B).V → (FG A).V) (k : {v // (X.h v).z = z} → (FG B).V) : Prop where
  skew : IsSkewFibration (FG B).G (FG A).G φ
  label : ∀ v, (FG A).label (φ v) = (FG B).label v
  over : ∀ v, X.h v.1 = ⟨z,A,h,φ (k v)⟩
  hom : ∀ {v w}, X.C.Adj v.1 w.1 → (FG B).G.Adj (k v) (k w)
  lift : ∀ v y, (FG B).G.Adj (k v) y → ∃ w, X.C.Adj v.1 w.1 ∧ ¬ (FG B).G.Adj (k w) y
  same : z = i → B = A ∧ ∀ v, fmPath A (φ v) = fmPath B v
  exact' : z ≠ i → ∀ {v w}, (FG B).G.Adj (k v) (k w) → X.C.Adj v.1 w.1

lemma over_root {v : X.W} (h : Γ z = some A) (e : (X.h v).z = z) :
    ∃ a, X.h v = ⟨z,A,h,a⟩ := by
  subst e
  have : (X.h v).A = A := Option.some.inj ((X.h v).live.symm.trans h)
  subst this
  exact ⟨(X.h v).v,rfl⟩

/-- Keep the formula. -/
lemma cell_keep (h : Γ z = some A) (o : z ≠ i → ∀ v, (X.h v).z ≠ z) :
    ∃ k, Cell X i z A h A id k := by
  choose k e using fun v : {v // (X.h v).z = z} => over_root h v.2
  refine ⟨k,⟨fun _ _ e => e,fun _ w e => ⟨w,e,(FG A).G.irrefl⟩⟩,fun _ => rfl,e,?_,?_,
    fun _ => ⟨rfl,fun _ => rfl⟩,fun n v => (o n v.1 v.2).elim⟩
  · intro v w a
    have := X.isSkewFibration.1 a
    rw [e,e] at this
    exact Weak.target_here.mp this
  · intro v y a
    obtain ⟨w,b,n⟩ := X.isSkewFibration.2 v.1 ⟨z,A,h,y⟩ (by rw [e]; exact Weak.target_here.mpr a)
    have t := X.isSkewFibration.1 b
    have root : (X.h w).z = z := by
      have := ((loc_adj _ _).mpr t).1
      exact this.symm.trans v.2
    exact ⟨⟨w,root⟩,b,fun c => n (by rw [e ⟨w,root⟩]; exact Weak.target_here.mpr c)⟩

/-- List the vertices over the root by the formula of their graph. -/
lemma cell_list (h : Γ z = some A) (n : z ≠ i) {v₀ : X.W} (e₀ : (X.h v₀).z = z) :
    ∃ B φ k, Cell X i z A h B φ k := by
  have := X.instFintype
  obtain ⟨B,e,inj,ran,adj,lab⟩ := cotree (G:=X.C) (l:=fun v => (X.h v).label)
    (fun v => site_unit _) _ {v | (X.h v).z = z} (isCograph_iff.mp X.isCograph).2 rfl ⟨v₀,e₀⟩
  have mem (b : (FG B).V) : (X.h (e b)).z = z := ran.subset ⟨b,rfl⟩
  choose φ o using fun b => over_root (X:=X) h (mem b)
  choose k p using fun v : {v // (X.h v).z = z} => ran.superset v.2
  have move {v w : X.W} (a : X.C.Adj v w) (m : (X.h v).z = z) : (X.h w).z = z :=
    ((loc_adj _ _).mpr (X.isSkewFibration.1 a)).1.symm.trans m
  refine ⟨B,φ,k,⟨?_,?_⟩,?_,?_,?_,?_,fun m => (n m).elim,?_⟩
  · intro a b t
    have := X.isSkewFibration.1 ((adj a b).mp t)
    rw [o,o] at this
    exact Weak.target_here.mp this
  · intro a y t
    obtain ⟨w,c,d⟩ := X.isSkewFibration.2 (e a) ⟨z,A,h,y⟩
      (by rw [o]; exact Weak.target_here.mpr t)
    obtain ⟨b,rfl⟩ := ran.superset (move c (mem a))
    exact ⟨b,(adj _ _).mpr c,fun q => d (by rw [o]; exact Weak.target_here.mpr q)⟩
  · intro b
    have := lab b
    rw [this]
    exact (congrArg Site.label (o b)).symm
  · intro v
    rw [← o,p]
  · intro v w a
    exact (adj _ _).mpr (by rw [p,p]; exact a)
  · intro v y a
    have c := (adj _ _).mp a
    rw [p] at c
    refine ⟨⟨e y,mem y⟩,c,fun t => ?_⟩
    have := (adj _ _).mp t
    rw [p] at this
    exact X.C.irrefl this
  · intro _ v w a
    have := (adj _ _).mp a
    rwa [p,p] at this

lemma cell_exists (X : Annals Γ) (i : Addr) (h : Γ z = some A) : ∃ B φ k, Cell X i z A h B φ k := by
  by_cases o : z ≠ i ∧ ∃ v, (X.h v).z = z
  · obtain ⟨n,v,e⟩ := o
    exact cell_list h n e
  · push Not at o
    obtain ⟨k,c⟩ := cell_keep (X:=X) (i:=i) h o
    exact ⟨_,_,_,c⟩

/-- Every proof comes from a refinement which keeps the root i and in which all other roots
pass the test. -/
theorem linearize (a : Target Γ) (X : Annals Γ) (i : Addr) :
    ∃ (Γ' : ASeq) (r : Refine Γ' Γ) (a' : Target Γ') (X' : Annals Γ'),
      (∀ z, Γ' z = none ↔ Γ z = none) ∧ r.Fixes i ∧ (r.push a' X').toData.Iso X.toData ∧
        ∀ z, z ≠ i → Passes X' z := by
  choose B φ k c using fun (z : Addr) (A : Formula) (h : Γ z = some A) => cell_exists X i h
  let Γ' : ASeq := fun z => if h : ∃ A, Γ z = some A then some (B z h.choose h.choose_spec) else none
  have at' {z A} (h : Γ z = some A) : Γ' z = some (B z A h) := by
    have e : ∃ A, Γ z = some A := ⟨A,h⟩
    have q : e.choose = A := Option.some.inj (e.choose_spec.symm.trans h)
    change (if h : ∃ A, Γ z = some A then _ else _) = _
    rw [dite_eq_left e]
    congr 1
    have key {A' : Formula} (h' : Γ z = some A') (s : A' = A) : B z A' h' = B z A h := by
      subst s; rfl
    exact key _ q
  have free (z) : Γ' z = none ↔ Γ z = none := by
    cases h : Γ z with
    | none => simp [Γ',h]
    | some A => rw [at' h]; simp
  have old {z C} (l : Γ' z = some C) : ∃ A, ∃ h : Γ z = some A, B z A h = C := by
    obtain ⟨A,h⟩ := Option.ne_none_iff_exists'.mp (mt (free z).mpr (by rw [l]; simp))
    exact ⟨A,h,Option.some.inj ((at' h).symm.trans l)⟩
  have site (s : Site Γ') : ∃ (z : Addr) (A : Formula) (h : Γ z = some A) (v : (FG (B z A h)).V),
      s = ⟨z,B z A h,at' h,v⟩ := by
    obtain ⟨z,C,l,v⟩ := s
    obtain ⟨A,h,rfl⟩ := old l
    exact ⟨z,A,h,v,rfl⟩
  have down (s : Site Γ') : ∃ t : Site Γ, ∀ (z A) (h : Γ z = some A) (v : (FG (B z A h)).V),
      s = ⟨z,B z A h,at' h,v⟩ → t = ⟨z,A,h,φ z A h v⟩ := by
    obtain ⟨z,A,h,v,rfl⟩ := site s
    refine ⟨⟨z,A,h,φ z A h v⟩,fun z' A' h' v' e => ?_⟩
    injection e with e₁ e₂ e₃
    subst e₁
    obtain rfl := Option.some.inj (h.symm.trans h')
    cases e₃
    rfl
  choose m m' using down
  have mm {z A} (h : Γ z = some A) (v) : m ⟨z,B z A h,at' h,v⟩ = ⟨z,A,h,φ z A h v⟩ :=
    m' _ z A h v rfl
  have a' : Target Γ' := by
    refine ⟨fun y z p q s => a.inc y z (mt (free y).mpr p) (mt (free z).mpr q) s,?_⟩
    exact a.fin.subset fun z p => mt (free z).mpr p
  let r : Refine Γ' Γ := by
    refine ⟨m,⟨?_,?_⟩,?_,?_⟩
    · intro s t e
      cases e with
      | @here z C l u v e =>
        obtain ⟨A,h,rfl⟩ := old l
        rw [mm h,mm h]
        exact Weak.target_here.mpr ((c z A h).skew.1 e)
    · intro s t e
      obtain ⟨z,A,h,v,rfl⟩ := site s
      rw [mm h] at e
      cases e with
      | here _ e =>
        obtain ⟨w,p,q⟩ := (c z A h).skew.2 _ _ e
        refine ⟨⟨z,B z A h,at' h,w⟩,Weak.target_here.mpr p,?_⟩
        rw [mm h]
        exact mt Weak.target_here.mp q
    · intro s
      obtain ⟨z,A,h,v,rfl⟩ := site s
      rw [mm h]
      exact (c z A h).label v
    · intro s
      obtain ⟨z,A,h,v,rfl⟩ := site s
      rw [mm h]
  let up (v : X.W) : Site Γ' := ⟨(X.h v).z,B _ _ (X.h v).live,at' (X.h v).live,
    k _ _ (X.h v).live ⟨v,rfl⟩⟩
  have up' {z A} (h : Γ z = some A) (v : X.W) (e : (X.h v).z = z) :
      up v = ⟨z,B z A h,at' h,k z A h ⟨v,e⟩⟩ := by
    subst e
    have key {A'} (h' : Γ (X.h v).z = some A') : up v = ⟨(X.h v).z,B _ A' h',at' h',k _ A' h' ⟨v,rfl⟩⟩ := by
      obtain rfl : (X.h v).A = A' := Option.some.inj ((X.h v).live.symm.trans h')
      rfl
    exact key h
  have over (v : X.W) : m (up v) = X.h v := by
    rw [mm]
    exact ((c _ _ (X.h v).live).over ⟨v,rfl⟩).symm
  have root {v w} (e : X.C.Adj v w) : (X.h w).z = (X.h v).z :=
    ((loc_adj _ _).mpr (X.isSkewFibration.1 e)).1.symm
  let X' : Annals Γ' := {
    W := X.W
    instFintype := X.instFintype
    C := X.C
    colouring := X.colouring
    h := up
    isCograph := X.isCograph
    isColouring := X.isColouring
    isNice := X.isNice
    isSkewFibration := by
      constructor
      · intro v w e
        rw [up' (X.h v).live v rfl,up' (X.h v).live w (root e)]
        exact Weak.target_here.mpr ((c _ _ (X.h v).live).hom (v:=⟨v,rfl⟩) (w:=⟨w,root e⟩) e)
      · intro v t e
        rw [up' (X.h v).live v rfl] at e
        cases e with
        | here _ e =>
          obtain ⟨⟨w,q⟩,p,n⟩ := (c _ _ (X.h v).live).lift _ _ e
          refine ⟨w,p,?_⟩
          rw [up' (X.h v).live w q]
          exact mt Weak.target_here.mp n
    axiomatic := fun v => by
      have lab (v) : (up v).label = (X.h v).label := by
        rw [← over v]
        exact (r.label (up v)).symm
      simpa only [IsAxiomatic,lab] using X.axiomatic v }
  refine ⟨Γ',r,a',X',free,⟨?_,?_⟩,⟨Equiv.refl _,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,
    fun v => (over v).symm⟩,?_⟩
  · cases h : Γ i with
    | none => exact (free i).mpr h
    | some A => rw [at' h,((c i A h).same rfl).1]
  · intro s e
    obtain ⟨z,A,h,v,rfl⟩ := site s
    change (m _).path = _
    rw [mm h]
    exact ((c z A h).same e).2 v
  · intro z n
    cases h : Γ' z with
    | none => exact passes_free X' h
    | some C =>
      obtain ⟨A,h',_⟩ := old h
      rw [passes_iff X' h]
      obtain ⟨f,adj,_,o⟩ := ofAnnals_data X'
      intro x y w q _ _ _ s
      have loc' (u) : (ofAnnals X').loc u = loc (up (f u)) :=
        (((congrArg loc (o u)).trans ((ofAnnals X').site_loc u))).symm
      rw [loc',loc',loc_adj] at s
      rw [loc'] at q
      refine (adj x y).mpr ?_
      have q' : (X.h (f x)).z = z := q
      have q'' : (X.h (f y)).z = z := (((loc_adj _ _).mpr s).1.symm).trans q
      rw [up' h' _ q',up' h' _ q''] at s
      exact (c z A h').exact' n (v:=⟨f x,q'⟩) (w:=⟨f y,q''⟩) (Weak.target_here.mp s)

end PWS.LKStar.Opaque
