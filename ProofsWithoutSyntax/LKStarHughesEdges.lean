import ProofsWithoutSyntax.LKStarHughesFew

/-!
# The edges of proofs with few links

A Mix-free proof has one link more than components at its conjunctions. If every leaf is
used, every conjunction has a component. So a proof with at most three links has an edge
between any two leaves that cross, or it has a single conjunction with two components.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Image (Annals Enumerates Together Join Test block blocks hit down localJoins row)
open Perm (Addr ASeq)
open Atomic (StrongAt)

/-- The number of conjunctions. -/
def conjs (A : Formula) : ℕ := Formula.rec (fun _ _ => 0)
  (fun _ _ a b => Nat.succ (Nat.add a b)) (fun _ _ a b => Nat.add a b) A

/-! ## One formula -/

section Graphs

variable {V : Type} {G : SimpleGraph V} {P : V → Path → Prop} {A B : Formula} {p q : Path}
  {u v : V} {D : Set V}

/-- Every leaf of A is used. -/
def Everywhere (A : Formula) (P : V → Path → Prop) : Prop := ∀ p a, Spot A p a → ∃ v, P v p

lemma Everywhere.nonempty (h : Everywhere A P) : (hit P).Nonempty := by
  obtain ⟨p,a,s⟩ := spot_exists A
  obtain ⟨v,m⟩ := h p a s
  exact ⟨v,p,m⟩

lemma Everywhere.left (h : Everywhere (conj A B) P) : Everywhere A (down P false) :=
  fun p a s => h (false :: p) a s

lemma Everywhere.right (h : Everywhere (conj A B) P) : Everywhere B (down P true) :=
  fun p a s => h (true :: p) a s

lemma Everywhere.low (h : Everywhere (disj A B) P) : Everywhere A (down P false) :=
  fun p a s => h (false :: p) a s

lemma Everywhere.high (h : Everywhere (disj A B) P) : Everywhere B (down P true) :=
  fun p a s => h (true :: p) a s

lemma block_same (h : block G D u = block G D v) : Together G D u v := by
  change v ∈ block G D u
  rw [h]; exact Together.refl _ _ _

lemma same_block (h : Together G D u v) : block G D u = block G D v :=
  Set.ext fun _ => ⟨fun k => h.symm.trans k,fun k => h.trans k⟩

variable [Finite V]

lemma conjs_le (h : Everywhere A P) : conjs A ≤ localJoins G A P := by
  induction A generalizing P with
  | lit => exact Nat.zero_le _
  | conj A B i j =>
    have a := i h.left
    have b := j h.right
    have c : 0 < (blocks G (hit P)).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr (h.nonempty.image _)
    change (conjs A + conjs B).succ ≤ _ + (_ + _)
    omega
  | disj A B i j => exact Nat.add_le_add (i h.low) (j h.high)

/-- With one component at every conjunction all leaves that cross are joined. -/
lemma joined_all (t : Test G A P) (h : Everywhere A P) (e : localJoins G A P ≤ conjs A)
    (a : P u p) (b : P v q) (c : Cross A p q) : G.Adj u v := by
  induction A generalizing P p q with
  | lit => cases p <;> cases q <;> exact c.elim
  | conj A B i j =>
    obtain ⟨t,t₀,t₁⟩ := t
    have l₀ := conjs_le (G:=G) h.left
    have l₁ := conjs_le (G:=G) h.right
    change _ + (_ + _) ≤ (conjs A + conjs B).succ at e
    have some_ : 0 < (blocks G (hit P)).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr (h.nonempty.image _)
    have one : (blocks G (hit P)).ncard ≤ 1 := by omega
    have all {x y : V} (hx : x ∈ hit P) (hy : y ∈ hit P) : Together G (hit P) x y :=
      block_same ((Set.ncard_le_one (Set.toFinite _)).mp one _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩)
    cases p with
    | nil => cases q <;> exact c.elim
    | cons x p =>
      cases q with
      | nil => cases x <;> exact c.elim
      | cons y q =>
        cases x <;> cases y
        · exact i t₀ h.left (by omega) a b c
        · exact t.full u ⟨p,a⟩ v ⟨q,b⟩ (all ⟨_,a⟩ ⟨_,b⟩)
        · exact (t.full v ⟨q,b⟩ u ⟨p,a⟩ (all ⟨_,b⟩ ⟨_,a⟩)).symm
        · exact j t₁ h.right (by omega) a b c
  | disj A B i j =>
    obtain ⟨t₀,t₁⟩ := t
    have l₀ := conjs_le (G:=G) h.low
    have l₁ := conjs_le (G:=G) h.high
    change _ + _ ≤ conjs A + conjs B at e
    cases p with
    | nil => cases q <;> exact c.elim
    | cons x p =>
      cases q with
      | nil => cases x <;> exact c.elim
      | cons y q =>
        cases x <;> cases y
        · exact i t₀ h.low (by omega) a b c
        · exact c.elim
        · exact c.elim
        · exact j t₁ h.high (by omega) a b c

omit [Finite V] in
lemma no_joins (h : conjs A = 0) : localJoins G A P = 0 := by
  induction A generalizing P with
  | lit => rfl
  | conj => cases h
  | disj A B i j =>
    obtain ⟨a,b⟩ := Nat.add_eq_zero_iff.mp h
    exact congrArg₂ (· + ·) (i a) (j b)

lemma no_cross (h : conjs A = 0) : ¬ Cross A p q := by
  induction A generalizing p q with
  | lit => cases p <;> cases q <;> exact fun c => c.elim
  | conj => cases h
  | disj A B i j =>
    obtain ⟨a,b⟩ := Nat.add_eq_zero_iff.mp h
    intro c
    cases p with
    | nil => cases q <;> exact c.elim
    | cons x p =>
      cases q with
      | nil => cases x <;> exact c.elim
      | cons y q =>
        cases x <;> cases y
        · exact i a c
        · exact c.elim
        · exact c.elim
        · exact j b c

omit [Finite V] in
/-- The two components of a conjunction as two colours. Both occur on both sides. -/
lemma two_blocks (t : Join G P) (l : ∀ v p, P v p → p ≠ []) (e : (blocks G (hit P)).ncard = 2) :
    ∃ c : V → Bool, (∀ u v p q, P u (false :: p) → P v (true :: q) → (G.Adj u v ↔ c u = c v)) ∧
      ∀ s b, ∃ u p, P u (s :: p) ∧ c u = b := by
  obtain ⟨D,E,n,eq⟩ := Set.ncard_eq_two.mp e
  have mem {u : V} (m : u ∈ hit P) : block G (hit P) u = D ∨ block G (hit P) u = E := by
    have : block G (hit P) u ∈ blocks G (hit P) := ⟨u,m,rfl⟩
    rw [eq] at this
    exact this
  let c (u : V) : Bool := decide (block G (hit P) u = D)
  have same {u v : V} (m : u ∈ hit P) (k : v ∈ hit P) : c u = c v ↔ Together G (hit P) u v := by
    refine ⟨fun h => block_same ?_,fun h => ?_⟩
    · have h : block G (hit P) u = D ↔ block G (hit P) v = D := decide_eq_decide.mp h
      rcases mem m with a|a
      · exact a.trans (h.mp a).symm
      · rcases mem k with b|b
        · exact (h.mpr b).trans b.symm
        · exact a.trans b.symm
    · change decide _ = decide _
      rw [same_block h]
  have edge {u v : V} (m : u ∈ hit P) (k : v ∈ hit P) (g : G.Adj u v) : c u = c v :=
    (same m k).mpr fun _ s => s m k g
  refine ⟨c,fun u v p q a b => ⟨edge ⟨_,a⟩ ⟨_,b⟩,fun g =>
    t.full u ⟨p,a⟩ v ⟨q,b⟩ ((same ⟨_,a⟩ ⟨_,b⟩).mp g)⟩,fun s b => ?_⟩
  obtain ⟨w,m,k⟩ : ∃ w ∈ hit P, c w = b := by
    cases b
    · obtain ⟨w,m,k⟩ : E ∈ blocks G (hit P) := by rw [eq]; exact .inr rfl
      exact ⟨w,m,decide_eq_false (by rw [k]; exact n.symm)⟩
    · obtain ⟨w,m,k⟩ : D ∈ blocks G (hit P) := by rw [eq]; exact .inl rfl
      exact ⟨w,m,decide_eq_true k⟩
  obtain ⟨p,i⟩ := m
  cases p with
  | nil => exact (l _ _ i rfl).elim
  | cons x p =>
    by_cases h : x = s
    · subst h; exact ⟨w,p,i,k⟩
    · obtain rfl : s = !x := by cases x <;> cases s <;> simp_all
      obtain ⟨y,⟨q,j⟩,g⟩ := t.crosses x w ⟨p,i⟩
      exact ⟨y,q,j,(edge ⟨_,i⟩ ⟨_,j⟩ g).symm.trans k⟩

end Graphs

/-! ## Annals proofs -/

section Proofs

variable {Γ : ASeq} {X : Annals Γ} {zs : List Addr} {F : Addr → Formula} {i : Addr}
  {A B : Formula} {α : Type}

/-- The tokens of the coupling are the vertices of the proof. -/
lemma tokens_rows (X : Annals Γ) : ∃ ψ : Token (ofAnnals X).ι ≃ X.W,
    (∀ u v, (ofAnnals X).C.Adj u v ↔ X.C.Adj (ψ u) (ψ v)) ∧
      ∀ u z s, row X.h z (ψ u) s ↔ (ofAnnals X).loc u = (z,s) := by
  obtain ⟨ψ,adj,_,over⟩ := ofAnnals_data X
  refine ⟨ψ,adj,fun u z s => ?_⟩
  have k : X.h (ψ u) = (ofAnnals X).site u := over u
  rw [← (ofAnnals X).site_loc]
  change (X.h (ψ u)).z = z ∧ (X.h (ψ u)).path = s ↔ _
  rw [k]
  exact Prod.mk_inj.symm

lemma sum_tight {l : List α} {f g : α → ℕ} (h : ∀ x ∈ l, f x ≤ g x)
    (k : (l.map g).sum ≤ (l.map f).sum) : ∀ x ∈ l, g x ≤ f x := by
  induction l with
  | nil => exact fun _ m => (List.not_mem_nil m).elim
  | cons a l ih =>
    have t := List.sum_le_sum fun x m => h x (List.mem_cons_of_mem _ m)
    have b := h a (List.mem_cons_self ..)
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons] at k
    intro x m
    rcases List.mem_cons.mp m with rfl|m
    · omega
    · exact ih (fun x m => h x (List.mem_cons_of_mem _ m)) (by omega) x m

lemma sum_rest {l : List α} {g : α → ℕ} {a : α} (n : l.Nodup) (m : a ∈ l) :
    ∃ r, (l.map g).sum = g a + r ∧ ∀ x ∈ l, x ≠ a → g x ≤ r := by
  obtain ⟨u,v,rfl⟩ := List.append_of_mem m
  refine ⟨((u ++ v).map g).sum,?_,fun x k e => ?_⟩
  · have := ((List.perm_middle (a:=a) (l₁:=u) (l₂:=v)).map g).sum_eq
    rwa [List.map_cons,List.sum_cons] at this
  · refine List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem ?_)
    exact (List.mem_cons.mp (List.perm_middle.subset k)).resolve_left e

lemma sum_single {l : List α} {g : α → ℕ} {a : α} (n : l.Nodup) (m : a ∈ l)
    (h : ∀ x ∈ l, x ≠ a → g x = 0) : (l.map g).sum = g a := by
  obtain ⟨u,v,rfl⟩ := List.append_of_mem m
  have p := List.perm_middle (a:=a) (l₁:=u) (l₂:=v)
  have := (p.map g).sum_eq
  rw [List.map_cons,List.sum_cons] at this
  rw [this,List.sum_eq_zero,Nat.add_zero]
  intro k q
  obtain ⟨x,t,rfl⟩ := List.mem_map.mp q
  refine h x (p.symm.subset (List.mem_cons_of_mem _ t)) ?_
  rintro rfl
  exact (List.nodup_cons.mp (p.nodup_iff.mp n)).1 t

/-- The number of components, root by root. -/
lemma joins_sum (e : Enumerates Γ zs) (f : ∀ z ∈ zs, Γ z = some (F z)) :
    Image.joins X = (zs.map fun z => localJoins X.C (F z) (row X.h z)).sum := by
  rw [Image.joins_eq_sum X zs.toFinset fun v => List.mem_toFinset.mpr ((e.2 _).mpr ?_),
    List.sum_toFinset _ e.1]
  · refine congrArg _ (List.map_congr_left fun z m => ?_)
    rw [f z m]; rfl
  · obtain ⟨ψ,_,k⟩ := tokens_rows X
    obtain ⟨u,rfl⟩ := ψ.surjective v
    obtain ⟨A,l,_⟩ := (ofAnnals X).leaf u
    rw [(k u _ _).mp ⟨rfl,rfl⟩] at l
    rw [show Γ (X.h (ψ u)).z = some A from l]; simp

lemma row_all (h : AllHit X) {z : Addr} (f : Γ z = some A) : Everywhere A (row X.h z) := by
  intro p a s
  obtain ⟨ψ,_,k⟩ := tokens_rows X
  obtain ⟨u,e⟩ := h (z,p) a ⟨A,f,s⟩
  exact ⟨ψ u,(k u z p).mpr e⟩

variable (inc : Perm.Incomp Γ) (free : StrongAt X 0) (hit : AllHit X) (e : Enumerates Γ zs)
  (f : ∀ z ∈ zs, Γ z = some (F z))

include inc free hit e f

/-- There are more links than conjunctions. -/
lemma links_more : (zs.map fun z => conjs (F z)).sum < Fintype.card (ofAnnals X).ι := by
  have c := ((Examples.strong_links inc X 0).mp free).2.2
  have := List.sum_le_sum fun z m => conjs_le (G:=X.C) (row_all hit (f z m))
  rw [joins_sum e f] at c
  omega

omit hit in
/-- Without conjunctions there is one link. -/
lemma links_one (h : (zs.map fun z => conjs (F z)).sum = 0) :
    Fintype.card (ofAnnals X).ι = 1 := by
  have c := ((Examples.strong_links inc X 0).mp free).2.2
  have : (zs.map fun z => localJoins X.C (F z) (row X.h z)).sum = 0 := by
    refine List.sum_eq_zero fun n m => ?_
    obtain ⟨z,k,rfl⟩ := List.mem_map.mp m
    exact no_joins (Nat.le_zero.mp (h ▸ List.single_le_sum (fun _ _ => Nat.zero_le _) _
      (List.mem_map_of_mem (f:=fun z => conjs (F z)) k)))
  rw [joins_sum e f,this] at c
  exact c

/-- With one link more than conjunctions the leaves determine the edges. -/
theorem edges_all (h : Fintype.card (ofAnnals X).ι = 1 + (zs.map fun z => conjs (F z)).sum)
    (u v : Token (ofAnnals X).ι) :
    (ofAnnals X).C.Adj u v ↔ (raw Γ).Adj ((ofAnnals X).loc u) ((ofAnnals X).loc v) := by
  refine ⟨(ofAnnals X).hom,fun ⟨g,A,k,c⟩ => ?_⟩
  obtain ⟨_,ok,n⟩ := (Examples.strong_links inc X 0).mp free
  rw [joins_sum e f] at n
  have m : ((ofAnnals X).loc u).1 ∈ zs := (e.2 _).mpr (by rw [k]; simp)
  have tight := sum_tight (fun z m => conjs_le (G:=X.C) (row_all hit (f z m))) (by omega) _ m
  obtain rfl := Option.some.inj ((f _ m).symm.trans k)
  obtain ⟨ψ,adj,at_⟩ := tokens_rows X
  exact (adj u v).mpr (joined_all (ok _ _ k) (row_all hit k) tight
    ((at_ u _ ((ofAnnals X).loc u).2).mpr rfl)
    ((at_ v _ ((ofAnnals X).loc v).2).mpr (Prod.ext g.symm rfl)) c)

omit hit in
/-- Three links and a single conjunction, which is a root. Two colours describe the edges. -/
theorem edges_two (h : Fintype.card (ofAnnals X).ι = 3)
    (one : (zs.map fun z => conjs (F z)).sum = 1) (m : i ∈ zs) (c : F i = conj A B) :
    ∃ c : Token (ofAnnals X).ι → Bool,
      (∀ u v, (ofAnnals X).C.Adj u v ↔
        (raw Γ).Adj ((ofAnnals X).loc u) ((ofAnnals X).loc v) ∧ c u = c v) ∧
      (∀ u, ((ofAnnals X).loc u).1 ≠ i → c u = false) ∧
        ∀ s b, ∃ u p, (ofAnnals X).loc u = (i,s :: p) ∧ c u = b := by
  obtain ⟨_,ok,n⟩ := (Examples.strong_links inc X 0).mp free
  rw [joins_sum e f,h] at n
  obtain ⟨r,a,rest⟩ := sum_rest (g:=fun z => conjs (F z)) e.1 m
  simp only [one,c] at a
  change 1 = (conjs A + conjs B).succ + r at a
  have zero {z} (k : z ∈ zs) (d : z ≠ i) : conjs (F z) = 0 := by have := rest z k d; omega
  have ca : conjs A = 0 := by omega
  have cb : conjs B = 0 := by omega
  have fi : Γ i = some (conj A B) := c ▸ f i m
  rw [sum_single (g:=fun z => localJoins X.C (F z) (row X.h z)) e.1 m
    fun z k d => no_joins (zero k d),c] at n
  change 3 = 1 + (_ + (_ + _)) + 0 at n
  rw [no_joins ca,no_joins cb] at n
  obtain ⟨ψ,adj,at_⟩ := tokens_rows X
  have deep (w : X.W) (p : Path) (k : row X.h i w p) : p ≠ [] := by
    rintro rfl
    obtain ⟨u,rfl⟩ := ψ.surjective w
    obtain ⟨A',l,s⟩ := (ofAnnals X).leaf u
    rw [(at_ u _ _).mp k] at l s
    cases Option.some.inj (fi.symm.trans l)
    exact s
  obtain ⟨c',same,every_⟩ := two_blocks (ok i _ fi).1 deep (by omega)
  let c (u : Token (ofAnnals X).ι) : Bool :=
    if ((ofAnnals X).loc u).1 = i then c' (ψ u) else false
  have key (u v) (g : (raw Γ).Adj ((ofAnnals X).loc u) ((ofAnnals X).loc v)) :
      (ofAnnals X).C.Adj u v ↔ c u = c v := by
    obtain ⟨g,A',k,x⟩ := g
    have hz : ((ofAnnals X).loc u).1 = i := by
      by_contra d
      have m' : ((ofAnnals X).loc u).1 ∈ zs := (e.2 _).mpr (by rw [k]; simp)
      obtain rfl := Option.some.inj ((f _ m').symm.trans k)
      exact no_cross (zero m' d) x
    have hu := (at_ u i ((ofAnnals X).loc u).2).mpr (Prod.ext hz rfl)
    have hv := (at_ v i ((ofAnnals X).loc v).2).mpr (Prod.ext (g.symm.trans hz) rfl)
    rw [hz] at k
    cases Option.some.inj (fi.symm.trans k)
    have eu : c u = c' (ψ u) := ite_eq_left hz
    have ev : c v = c' (ψ v) := ite_eq_left (g.symm.trans hz)
    rw [adj,eu,ev]
    generalize ((ofAnnals X).loc u).2 = p at x hu
    generalize ((ofAnnals X).loc v).2 = q at x hv
    cases p with
    | nil => exact (deep _ _ hu rfl).elim
    | cons s p =>
      cases q with
      | nil => exact (deep _ _ hv rfl).elim
      | cons t q =>
        cases s <;> cases t
        · exact (no_cross ca x).elim
        · exact same _ _ p q hu hv
        · exact (X.C.adj_comm _ _).trans ((same _ _ q p hv hu).trans eq_comm)
        · exact (no_cross cb x).elim
  refine ⟨c,fun u v => ⟨fun g => ⟨(ofAnnals X).hom g,(key u v ((ofAnnals X).hom g)).mp g⟩,
    fun g => (key u v g.1).mpr g.2⟩,fun u d => ite_eq_right d,fun s b => ?_⟩
  obtain ⟨w,p,k,h⟩ := every_ s b
  obtain ⟨u,rfl⟩ := ψ.surjective w
  have k := (at_ u _ _).mp k
  exact ⟨u,p,k,(ite_eq_left (congrArg Prod.fst k)).trans h⟩

end Proofs

end PWS.LKStar.Hughes
