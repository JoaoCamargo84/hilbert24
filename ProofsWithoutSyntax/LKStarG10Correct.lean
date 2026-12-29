import ProofsWithoutSyntax.LKStarG10Free
import ProofsWithoutSyntax.LKStarRefine
import ProofsWithoutSyntax.LKStarStepwiseStable

/-!
# Correctness without units (G10, part A)

There are three separate statements.

* `reading` and `listReading`: the graph of a sequent is true exactly if every valuation makes
  one of its formulas true. The graph of the empty sequent has no vertex and is not true.
* `hughes` and `listHughes`: a finite sequent is valid exactly if it has some Hughes proof. This
  is the theorem of `Main.lean` and mentions no sequent calculus.
* `paper_iff`, `weak_iff` and their Mix-free versions: a finite sequent is valid exactly if the
  named calculus proves it. These are proved by a proof search in the calculus.

The first two do not give the third: a valid sequent may have no proof in LK\*, because LK\* has
no weakening on whole roots. See `star_incomplete`. For one formula LK\* is complete.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Unified

open PWS.LKStar.Formula
open Perm (Addr ASeq)
open Image
open Weak (Site target target_here FG)
open Gentzen (Code Free Judges Paper Boundary Shuffle)
open Weak.Full (fMixes)
open Stepwise (boundary_of)

variable {Γ : ASeq} {Δ L M : Seq} {A B : Formula}

/-! ## Reading the graph of a sequent -/

/-- Every valuation makes some occurrence true. -/
def Valid (Γ : ASeq) : Prop :=
  ∀ f : ℕ → Bool, ∃ z A, Γ z = some A ∧ (toFm A).eval f = true

def ListValid (Δ : Seq) : Prop := ∀ f : ℕ → Bool, ∃ A ∈ Δ, (toFm A).eval f = true

theorem falsified (Γ : ASeq) (f : ℕ → Bool) :
    Falsified f (target Γ) (Site.label (Γ:=Γ)) ↔
      ∀ z A, Γ z = some A → (toFm A).eval f = false := by
  constructor
  · rintro ⟨K,⟨s,m⟩,e⟩ z A h
    refine ((toFm A).eval_iff_falsified f).1.mpr
      ⟨{v | (⟨z,A,h,v⟩ : Site Γ) ∈ K},⟨?_,?_⟩,fun v k => e _ k⟩
    · exact fun v a w b j => s a b (target_here.mpr j)
    · intro t st sub v hv
      refine m (t:=K ∪ {x | ∃ w ∈ t, x = ⟨z,A,h,w⟩}) ?_ Set.subset_union_left (.inr ⟨v,hv,rfl⟩)
      have cross : ∀ x ∈ K, ∀ w ∈ t, ¬(target Γ).Adj x ⟨z,A,h,w⟩ := by
        intro x k w hw j
        cases j with
        | here _ j => exact st (sub k) hw j
      rintro x (a | ⟨a,ha,rfl⟩) y (b | ⟨b,hb,rfl⟩) j
      · exact s a b j
      · exact cross _ a _ hb j
      · exact cross _ b _ ha j.symm
      · exact st ha hb (target_here.mp j)
  · intro h
    have g (z : Addr) (A : Formula) (l : Γ z = some A) :=
      ((toFm A).eval_iff_falsified f).1.mp (h z A l)
    choose K c e using g
    refine ⟨{x | x.v ∈ K x.z x.A x.live},⟨?_,?_⟩,fun x k => e _ _ _ _ k⟩
    · intro x a y b j
      cases j with
      | here l j => exact (c _ _ l).1 a b j
    · intro t st sub x hx
      refine (c x.z x.A x.live).2 (t:={v | (⟨x.z,x.A,x.live,v⟩ : Site Γ) ∈ t}) ?_ ?_ hx
      · exact fun v a w b j => st a b (target_here.mpr j)
      · exact fun v k => sub k

/-- **A, the reading.** -/
theorem reading (Γ : ASeq) : GraphTrue (target Γ) (Site.label (Γ:=Γ)) ↔ Valid Γ := by
  rw [graphTrue_iff_forall_not_falsified]
  refine forall_congr' fun f => ?_
  rw [falsified]
  constructor
  · intro h
    by_contra k
    exact h fun z A m => Bool.eq_false_iff.mpr fun e => k ⟨z,A,m,e⟩
  · rintro ⟨z,A,m,e⟩ h
    exact Bool.noConfusion ((h z A m).symm.trans e)

theorem listFalsified (Δ : Seq) (f : ℕ → Bool) :
    Falsified f (seqGraph Δ).G (seqGraph Δ).label ↔ ∀ A ∈ Δ, (toFm A).eval f = false := by
  induction Δ with
  | nil =>
    refine ⟨fun _ => by simp,fun _ => ⟨Set.univ,⟨?_,fun _ _ _ => Set.subset_univ _⟩,?_⟩⟩
    · exact fun v => Empty.elim v
    · exact fun v => Empty.elim v
  | cons A Δ ih =>
    change Falsified f (gUnion (toFm A).toGraph.G (seqGraph Δ).G)
      (Sum.elim (toFm A).toGraph.label (seqGraph Δ).label) ↔ _
    rw [falsified_gUnion,← ((toFm A).eval_iff_falsified f).1,ih]
    simp

/-- **A, the reading on lists.** -/
theorem listReading (Δ : Seq) :
    GraphTrue (seqGraph Δ).G (seqGraph Δ).label ↔ ListValid Δ := by
  rw [graphTrue_iff_forall_not_falsified]
  refine forall_congr' fun f => ?_
  rw [listFalsified]
  constructor
  · intro h
    by_contra k
    exact h fun A m => Bool.eq_false_iff.mpr fun e => k ⟨A,m,e⟩
  · rintro ⟨A,m,e⟩ h
    exact Bool.noConfusion ((h A m).symm.trans e)

/-- The empty sequent is false, and its graph has no vertex and no Hughes proof. -/
theorem empty_sequent : ¬ListValid [] ∧ ¬GraphTrue (seqGraph []).G (seqGraph []).label ∧
    IsEmpty (seqGraph []).V ∧
    IsEmpty (CombinatorialProof (seqGraph []).G (seqGraph []).label) := by
  have n : ¬ListValid [] := fun h => by obtain ⟨_,m,_⟩ := h fun _ => true; cases m
  refine ⟨n,mt (listReading []).mp n,inferInstanceAs (IsEmpty Empty),⟨fun X => ?_⟩⟩
  obtain ⟨u⟩ := (isCograph_iff.mp X.isCograph).1
  exact Empty.elim (X.h u)

/-! ## Hughes proofs -/

theorem listHughes (Δ : Seq) :
    ListValid Δ ↔ Nonempty (CombinatorialProof (seqGraph Δ).G (seqGraph Δ).label) := by
  have := (seqGraph Δ).instFintype
  have co (n : Nonempty (seqGraph Δ).V) : IsCograph (seqGraph Δ).G :=
    isCograph_iff.mpr ⟨n,seqGraph_p4Free Δ⟩
  constructor
  · intro v
    have n : Nonempty (seqGraph Δ).V := by
      cases Δ with
      | nil => exact absurd v empty_sequent.1
      | cons A Δ => exact ⟨.inl (Classical.choice (isCograph_iff.mp (toFm A).isCograph_toGraph).1)⟩
    exact (combinatorial_soundness_and_completeness (co n)).mp ((listReading Δ).mpr v)
  · rintro ⟨X⟩
    obtain ⟨u⟩ := (isCograph_iff.mp X.isCograph).1
    exact (listReading Δ).mp (combinatorial_soundness (co ⟨X.h u⟩) X)

/-- **A, Hughes's theorem on addressed sequents.** The proofs range over all combinatorial
proofs of the graph, with no image test. -/
theorem hughes (h : Finitary Γ) : Valid Γ ↔ Nonempty (Annals Γ) := by
  have := Opaque.sites_finite h.fin
  have co (n : Nonempty (Site Γ)) : IsCograph (target Γ) :=
    isCograph_iff.mpr ⟨n,Opaque.target_p4 Γ⟩
  constructor
  · intro v
    obtain ⟨z,A,l,_⟩ := v fun _ => true
    exact (combinatorial_soundness_and_completeness
      (co ⟨⟨z,A,l,Classical.choice (isCograph_iff.mp (toFm A).isCograph_toGraph).1⟩⟩)).mp
      ((reading Γ).mpr v)
  · rintro ⟨X⟩
    obtain ⟨u⟩ := (isCograph_iff.mp X.isCograph).1
    exact (reading Γ).mp (combinatorial_soundness (co ⟨X.h u⟩) X)

/-- **A, soundness.** This applies to every system on addresses in part B. -/
theorem sound (h : Finitary Γ) (S : System.{0} (target Γ) (Site.label (Γ:=Γ))) (p : S.Proof) :
    Valid Γ := (hughes h).mpr ⟨S.cp p⟩

theorem listSound (S : System.{0} (seqGraph Δ).G (seqGraph Δ).label) (p : S.Proof) :
    ListValid Δ := (listHughes Δ).mpr ⟨S.cp p⟩

/-! ## Proof search -/

/-- A code with no Mix. -/
def Pure : Code → Prop
  | .mix .. => False
  | .ex _ p | .wk _ p | .par p | .ctr p => Pure p
  | .tensor _ p q | .cut _ p q => Pure p ∧ Pure q
  | _ => True

theorem pure_write {p : Code} (h : Pure p) (zs : List Addr) : fMixes (p.write zs) = 0 := by
  induction p generalizing zs with
  | mix => exact h.elim
  | ex _ _ i | wk _ _ i | par _ i | ctr _ i => exact i h _
  | tensor _ _ _ i j => simp only [Code.write,fMixes,i h.1,j h.2]
  | _ => rfl

theorem pure_pad {p : Code} (h : Pure p) (D : Seq) : Pure (p.pad D) := by
  induction D with
  | nil => exact h
  | cons _ _ i => exact i

theorem pure_gather {p : Code} (h : Pure p) (n : ℕ) : Pure (p.gather n) := by
  induction n generalizing p with
  | zero => exact h
  | succ n i => exact i (p:=.ex _ (.ctr (.ex _ p))) h

/-- Provable in full LK with no cut and no Mix. -/
def Search (L : Seq) : Prop := ∃ c, Free c L ∧ Pure c

theorem Search.perm (h : Search L) (p : L.Perm M) : Search M := by
  obtain ⟨c,f,k⟩ := h
  obtain ⟨s,rfl⟩ := Shuffle.exists_of_perm p
  exact ⟨_,f.ex s,k⟩

theorem Search.pad (h : Search L) (D : Seq) : Search (D ++ L) := by
  obtain ⟨c,f,k⟩ := h
  exact ⟨_,f.pad D,pure_pad k D⟩

theorem Search.disj (h : Search (A::B::L)) : Search (Formula.disj A B::L) := by
  obtain ⟨c,f,k⟩ := h
  exact ⟨_,f.par,k⟩

theorem Search.conj (h : Search (A::L)) (g : Search (B::L)) : Search (Formula.conj A B::L) := by
  obtain ⟨c,f,k⟩ := h
  obtain ⟨d,e,l⟩ := g
  have t : Free (.tensor L.length c d) ([Formula.conj A B] ++ (L ++ L) ++ []) := by
    simpa using f.tensor e
  have r := t.collect
  rw [List.append_nil] at r
  exact ⟨_,r,pure_gather (p:=.ex _ (.tensor _ c d)) ⟨k,l⟩ _⟩

theorem ListValid.perm (h : ListValid L) (p : L.Perm M) : ListValid M := fun f => by
  obtain ⟨A,m,e⟩ := h f
  exact ⟨A,p.mem_iff.mp m,e⟩

def connectives : Formula → ℕ
  | .lit .. => 0
  | .conj A B | .disj A B => connectives A + connectives B + 1

theorem search_literals (v : ListValid L) (h : ∀ A ∈ L, connectives A = 0) : Search L := by
  obtain ⟨A,m,e⟩ := v fun a => decide (lit a true ∈ L)
  have k := h A m
  match A with
  | .conj A B | .disj A B => cases k
  | .lit a true => exact absurd m (by simpa [toFm,PWS.Formula.eval] using e)
  | .lit a false =>
    have n : lit a true ∈ L := by simpa [toFm,PWS.Formula.eval] using e
    have p := List.perm_cons_erase m
    have n' : lit a true ∈ L.erase (lit a false) := (List.mem_erase_of_ne (by simp)).mpr n
    have q := p.trans ((List.perm_cons_erase n').cons _)
    exact ((show Search [lit a false,lit a true] from ⟨_,.ax a,trivial⟩).pad _).perm
      (List.perm_append_comm.trans q.symm)

theorem search (L : Seq) (v : ListValid L) : Search L := by
  suffices ∀ n (L : Seq), (L.map connectives).sum = n → ListValid L → Search L from this _ L rfl v
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro L s v
    by_cases h : ∀ A ∈ L, connectives A = 0
    · exact search_literals v h
    push Not at h
    obtain ⟨C,m,c⟩ := h
    have p := List.perm_cons_erase m
    have t := (p.map connectives).sum_eq
    have w := v.perm p
    rw [List.map_cons,List.sum_cons] at t
    refine Search.perm ?_ p.symm
    cases C with
    | conj A B =>
      rw [connectives] at t
      refine .conj (ih _ ?_ _ rfl ?_) (ih _ ?_ _ rfl ?_)
      · rw [List.map_cons,List.sum_cons]; omega
      · intro f
        obtain ⟨D,k,e⟩ := w f
        obtain rfl | k := List.mem_cons.mp k
        · exact ⟨A,by simp,by simp [toFm,PWS.Formula.eval] at e; exact e.1⟩
        · exact ⟨D,by simp [k],e⟩
      · rw [List.map_cons,List.sum_cons]; omega
      · intro f
        obtain ⟨D,k,e⟩ := w f
        obtain rfl | k := List.mem_cons.mp k
        · exact ⟨B,by simp,by simp [toFm,PWS.Formula.eval] at e; exact e.2⟩
        · exact ⟨D,by simp [k],e⟩
    | disj A B =>
      rw [connectives] at t
      refine .disj (ih _ ?_ _ rfl ?_)
      · rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]; omega
      · intro f
        obtain ⟨D,k,e⟩ := w f
        obtain rfl | k := List.mem_cons.mp k
        · simp [toFm,PWS.Formula.eval] at e
          obtain e | e := e
          · exact ⟨A,by simp,e⟩
          · exact ⟨B,by simp,e⟩
        · exact ⟨D,by simp [k],e⟩
    | _ => exact absurd rfl c

/-- **A, completeness of the list notation** without cut and without Mix. -/
theorem code_iff : ListValid L ↔ Search L := by
  refine ⟨search L,fun ⟨c,f,_⟩ => ?_⟩
  have b := Gentzen.boundary (Perm.nice_roots L.length) (Perm.roots_length L.length) (l:=L)
  have v := sound ⟨b.inc,(List.finite_toSet _).subset fun z h => (b.enum.2 z).mpr h⟩
    (full _ ⟨b.inc,(List.finite_toSet _).subset fun z h => (b.enum.2 z).mpr h⟩) (b.print f)
  intro g
  obtain ⟨z,A,m,e⟩ := v g
  have k := List.mem_map_of_mem (f:=Gentzen.table (Perm.roots L.length) L)
    ((b.enum.2 z).mpr (by rw [m]; simp))
  rw [b.map,m] at k
  exact ⟨A,by simpa using k,e⟩

theorem paper_free_iff (h : Finitary Γ) : Valid Γ ↔ Nonempty (fullFree Γ h).Proof := by
  refine ⟨fun v => ?_,fun ⟨p⟩ => sound h _ p⟩
  obtain ⟨zs,e⟩ := enumerate h.fin
  obtain ⟨L,b⟩ := boundary_of h.inc e
  obtain ⟨c,f,k⟩ := search L fun g => by
    obtain ⟨z,A,m,a⟩ := v g
    have k := List.mem_map_of_mem (f:=Γ) ((e.2 z).mpr (by rw [m]; simp))
    rw [b.map,m] at k
    exact ⟨A,by simpa using k,a⟩
  exact ⟨⟨b.print f,pure_write k zs⟩⟩

/-- **A, completeness of full LK**, as a statement about its ordinary proofs. -/
theorem paper_iff (h : Finitary Γ) : Valid Γ ↔ Nonempty (full Γ h).Proof :=
  ⟨fun v => ((paper_free_iff h).mp v).map Subtype.val,fun ⟨p⟩ => sound h _ p⟩

theorem binary_iff (h : Finitary Γ) : Valid Γ ↔ Nonempty (fullBinary Γ h).Proof := by
  refine ⟨fun v => ?_,fun ⟨p⟩ => sound h _ p⟩
  obtain ⟨p⟩ := (paper_free_iff h).mp v
  obtain ⟨q,_⟩ := ((fullBinary Γ h).image _).mpr ((fullFree Γ h).test_cp p)
  exact ⟨q⟩

theorem weak_free_iff (h : Finitary Γ) : Valid Γ ↔ Nonempty (weakFree Γ h).Proof := by
  refine ⟨fun v => ?_,fun ⟨p⟩ => sound h _ p⟩
  obtain ⟨p⟩ := (paper_free_iff h).mp v
  obtain ⟨q,_⟩ := ((weakFree Γ h).image _).mpr ((fullFree Γ h).test_cp p)
  exact ⟨q⟩

theorem weak_iff (h : Finitary Γ) : Valid Γ ↔ Nonempty (weak Γ h).Proof :=
  ⟨fun v => ((weak_free_iff h).mp v).map Subtype.val,fun ⟨p⟩ => sound h _ p⟩

/-- LK\* proves a sequent exactly if some Hughes proof passes both tests. -/
theorem star_iff (Δ : Seq) : Nonempty (star Δ).Proof ↔ ∃ X, (star Δ).test X :=
  ⟨fun ⟨p⟩ => ⟨_,(star Δ).test_cp p⟩,fun ⟨X,t⟩ => ((star Δ).image X).mpr t |>.nonempty⟩

theorem listTarget_mem {z : Addr} (h : listTarget Δ z = some A) : A ∈ Δ := by
  have l := Perm.roots_length Δ.length
  have d := (Perm.nice_roots Δ.length).nodup
  rw [← slots_list l d]
  exact List.mem_filterMap.mpr ⟨z,((slots_enum l d).2 z).mpr (by
    change listTarget Δ z ≠ none
    rw [h]; simp),h⟩

theorem valid_list (Δ : Seq) : Valid (listTarget Δ) ↔ ListValid Δ :=
  (hughes (Finitary.list Δ)).trans ((show Nonempty _ ↔ Nonempty _ from
    ⟨fun ⟨X⟩ => ⟨(slotsRelabel Δ).symm.push X⟩,fun ⟨X⟩ => ⟨(slotsRelabel Δ).push X⟩⟩).trans
      (listHughes Δ).symm)

/-- For one formula LK\* is complete: a Hughes proof cannot miss the only root. -/
theorem star_formula (A : Formula) : ListValid [A] ↔ Nonempty (Deriv [A]) := by
  refine ⟨fun v => ?_,fun ⟨p⟩ => listSound (star [A]) p⟩
  obtain ⟨p⟩ := (weak_iff (Finitary.list [A])).mp ((valid_list _).mpr v)
  let S := weak _ (Finitary.list [A])
  have one : ∀ z, listTarget [A] z ≠ none → z = [0] := fun z m => by
    have h := (slots_enum (Δ := [A]) (Perm.roots_length _) (Perm.nice_roots _).nodup).2 z
    simpa [Perm.roots] using h.mpr m
  let X := (slotsRelabel [A]).symm.push (S.cp p)
  have i : (address X).toData.Iso (S.cp p).toData := (slotsRelabel [A]).push_symm _
  refine ((star [A]).image X).mpr ⟨?_,(joinOK_iff_of_iso i).mpr (S.test_cp p)⟩ |>.nonempty
  refine (covers_iff_of_iso i).mpr fun z m => ?_
  obtain ⟨u⟩ := (isCograph_iff.mp (S.cp p).isCograph).1
  exact ⟨u,(one _ (by rw [((S.cp p).h u).live]; simp)).trans (one _ m).symm⟩

/-- Every vertex of a Hughes proof is labelled 1 or has a vertex with the dual label. -/
theorem axiom_label {V : Type} {P : SimpleGraph V} {ℓ : V → Atom ℕ} (X : CombinatorialProof P ℓ)
    (v : X.W) : ℓ (X.h v) = .one ∨ ∃ w, DualLits (ℓ (X.h v)) (ℓ (X.h w)) := by
  have m : v ∈ colourClass X.colouring v := X.colouring.refl v
  obtain ⟨x,e,l⟩ | ⟨x,y,_,e,l⟩ := X.axiomatic v
  · rw [e] at m
    obtain rfl := Set.mem_singleton_iff.mp m
    exact .inl l
  · rw [e] at m
    obtain rfl | m := m
    · exact .inr ⟨y,l⟩
    · obtain rfl := Set.mem_singleton_iff.mp m
      exact .inr ⟨x,l.symm⟩

/-- A valid sequent with a Hughes proof and with proofs in LK\*W and in full LK, but none in
LK\*. The last formula can only come from a weakening. -/
theorem star_incomplete : ListValid [lit 0 false,lit 0 true,lit 1 false] ∧
    IsEmpty (Deriv [lit 0 false,lit 0 true,lit 1 false]) := by
  constructor
  · intro f
    cases e : f 0
    · exact ⟨lit 0 true,by simp,by simp [toFm,PWS.Formula.eval,e]⟩
    · exact ⟨lit 0 false,by simp,by simp [toFm,PWS.Formula.eval,e]⟩
  · refine ⟨fun p => ?_⟩
    let X := address (toCombinatorialProof p)
    have c : Covers X := ((star _).test_cp p).1
    have r : listTarget [lit 0 false,lit 0 true,lit 1 false] [2] = some (lit 1 false) := by
      simp [listTarget,slots,Perm.roots,List.range_succ]
    obtain ⟨v,hv⟩ := c [2] (by rw [r]; simp)
    have lab : (X.h v).label = .pos 1 := by
      generalize X.h v = s at hv
      obtain ⟨z,A,l,u⟩ := s
      subst hv
      obtain rfl := Option.some.inj (l.symm.trans r)
      rfl
    obtain e | ⟨w,d⟩ := axiom_label X v
    · rw [lab] at e; cases e
    · rw [lab] at d
      have other : (X.h w).label = .neg 1 := by
        obtain ⟨a,⟨x,y⟩ | ⟨x,_⟩⟩ := d
        · cases x; exact y
        · cases x
      generalize X.h w = s at other
      obtain ⟨z,A,l,u⟩ := s
      have m := listTarget_mem l
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      obtain rfl | rfl | rfl := m <;> cases other

end PWS.LKStar.Unified
