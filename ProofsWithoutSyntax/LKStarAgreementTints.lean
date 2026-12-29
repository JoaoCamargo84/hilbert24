import ProofsWithoutSyntax.LKStarHughesOptions

/-!
# Edges at a conjunction with two components

`edges_two` describes the edges of a proof with three links and one conjunction, if the
conjunction is a root. Here it may lie below disjunctions. Two colours at the leaves of this
conjunction again determine the edges.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Image (Annals Enumerates Together Join Test block blocks hit down localJoins row)
open Perm (Addr ASeq)
open Atomic (StrongAt)

/-- The side of the first conjunction above the leaf p. -/
def bend : Formula → Path → Option Bool
  | .conj _ _, s :: _ => some s
  | .disj A _, false :: p => bend A p
  | .disj _ B, true :: p => bend B p
  | _, _ => none

lemma bend_none {A : Formula} (h : conjs A = 0) (p : Path) : bend A p = none := by
  induction A generalizing p with
  | lit => rfl
  | conj => cases h
  | disj A B i j =>
    obtain ⟨a,b⟩ := Nat.add_eq_zero_iff.mp h
    rcases p with _|⟨_|_,p⟩
    · rfl
    · exact i a p
    · exact j b p

section Graphs

variable {V : Type} {G : SimpleGraph V}

theorem two_tints {A : Formula} {P : V → Path → Prop} (uni : ∀ {u p q}, P u p → P u q → p = q)
    (leaf : ∀ {u p}, P u p → ∃ a, Spot A p a) (t : Test G A P) (one : conjs A = 1)
    (two : localJoins G A P = 2) : ∃ c : V → Bool,
      (∀ {u v p q}, P u p → P v q → Cross A p q → (G.Adj u v ↔ c u = c v)) ∧
      (∀ {u p}, P u p → bend A p = none → c u = false) ∧
        ∀ s b, ∃ u p, P u p ∧ bend A p = some s ∧ c u = b := by
  induction A generalizing P with
  | lit => cases one
  | conj A B =>
    have one : conjs A + conjs B + 1 = 1 := one
    have ca : conjs A = 0 := by omega
    have cb : conjs B = 0 := by omega
    change _ + (_ + _) = 2 at two
    rw [no_joins ca,no_joins cb] at two
    have deep (u p) (h : P u p) : p ≠ [] := by
      rintro rfl
      obtain ⟨_,s⟩ := leaf h
      exact s
    obtain ⟨c,same,every_⟩ := two_blocks t.1 deep (by omega)
    refine ⟨c,fun {u v p q} hu hv x => ?_,fun {u p} h n => ?_,fun s b => ?_⟩
    · cases p with
      | nil => exact (deep _ _ hu rfl).elim
      | cons s p =>
        cases q with
        | nil => exact (deep _ _ hv rfl).elim
        | cons t q =>
          cases s <;> cases t
          · exact (no_cross ca x).elim
          · exact same _ _ p q hu hv
          · exact (G.adj_comm _ _).trans ((same _ _ q p hv hu).trans eq_comm)
          · exact (no_cross cb x).elim
    · cases p with
      | nil => exact (deep _ _ h rfl).elim
      | cons => cases n
    · obtain ⟨u,p,k,e⟩ := every_ s b
      exact ⟨u,_,k,rfl,e⟩
  | disj A B i j =>
    have one : conjs A + conjs B = 1 := one
    obtain ⟨tA,tB⟩ := t
    change localJoins G A (down P false) + localJoins G B (down P true) = 2 at two
    have half {C : Formula} {s : Bool} {c : V → Bool}
        (far : ∀ p, bend (disj A B) ((!s) :: p) = none)
        (near : ∀ p, bend (disj A B) (s :: p) = bend C p)
        (cr : ∀ {p q}, Cross (disj A B) p q → ∃ p' q', p = s :: p' ∧ q = s :: q' ∧ Cross C p' q')
        (h : (∀ {u v p q}, down P s u p → down P s v q → Cross C p q → (G.Adj u v ↔ c u = c v)) ∧
          (∀ {u p}, down P s u p → bend C p = none → c u = false) ∧
            ∀ r b, ∃ u p, down P s u p ∧ bend C p = some r ∧ c u = b) :
        ∃ c : V → Bool,
          (∀ {u v p q}, P u p → P v q → Cross (disj A B) p q → (G.Adj u v ↔ c u = c v)) ∧
          (∀ {u p}, P u p → bend (disj A B) p = none → c u = false) ∧
            ∀ s b, ∃ u p, P u p ∧ bend (disj A B) p = some s ∧ c u = b := by
      obtain ⟨a,b,d⟩ := h
      let c' (u : V) : Bool := if ∃ p, P u (s :: p) then c u else false
      have on {u p} (h : P u (s :: p)) : c' u = c u := ite_eq_left ⟨p,h⟩
      refine ⟨c',fun {u v p q} hu hv x => ?_,fun {u p} h n => ?_,fun r e => ?_⟩
      · obtain ⟨p,q,rfl,rfl,x'⟩ := cr x
        rw [on hu,on hv]
        exact a hu hv x'
      · by_cases k : ∃ p, P u (s :: p)
        · obtain ⟨q,k⟩ := k
          obtain rfl := uni h k
          rw [on k]
          exact b k ((near q).symm.trans n)
        · exact ite_eq_right k
      · obtain ⟨u,p,h,k,l⟩ := d r e
        exact ⟨u,_,h,(near p).trans k,(on h).trans l⟩
    rcases Nat.eq_zero_or_pos (conjs A) with a|a
    · have b : conjs B = 1 := by omega
      rw [no_joins a,Nat.zero_add] at two
      obtain ⟨c,h⟩ := j (P:=down P true) (fun h k => (List.cons.inj (uni h k)).2)
        (fun h => leaf h) tB b two
      refine half (C:=B) (s:=true) (c:=c) (fun p => bend_none a p) (fun _ => rfl)
        (fun {p q} x => ?_) h
      rcases p with _|⟨_|_,p⟩ <;> rcases q with _|⟨_|_,q⟩ <;> try exact x.elim
      · exact (no_cross a x).elim
      · exact ⟨p,q,rfl,rfl,x⟩
    · have a : conjs A = 1 := by omega
      have b : conjs B = 0 := by omega
      rw [no_joins b,Nat.add_zero] at two
      obtain ⟨c,h⟩ := i (P:=down P false) (fun h k => (List.cons.inj (uni h k)).2)
        (fun h => leaf h) tA a two
      refine half (C:=A) (s:=false) (c:=c) (fun p => bend_none b p) (fun _ => rfl)
        (fun {p q} x => ?_) h
      rcases p with _|⟨_|_,p⟩ <;> rcases q with _|⟨_|_,q⟩ <;> try exact x.elim
      · exact ⟨p,q,rfl,rfl,x⟩
      · exact (no_cross b x).elim

end Graphs

lemma exists_one {α : Type} {g : α → ℕ} {l : List α} (h : (l.map g).sum = 1) :
    ∃ a ∈ l, g a = 1 := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons] at h
    by_cases k : g a = 1
    · exact ⟨a,List.mem_cons_self ..,k⟩
    · by_cases z : g a = 0
      · obtain ⟨b,m,e⟩ := ih (by omega)
        exact ⟨b,List.mem_cons_of_mem _ m,e⟩
      · omega

/-- Three links and a single conjunction. Two colours describe the edges. -/
theorem edges_tint {Γ : ASeq} {X : Annals Γ} {zs : List Addr} {F : Addr → Formula}
    (inc : Perm.Incomp Γ) (free : StrongAt X 0) (e : Enumerates Γ zs)
    (f : ∀ z ∈ zs, Γ z = some (F z)) (h : Fintype.card (ofAnnals X).ι = 3)
    (one : (zs.map fun z => conjs (F z)).sum = 1) :
    ∃ c : Token (ofAnnals X).ι → Bool,
      (∀ u v, (ofAnnals X).C.Adj u v ↔
        (raw Γ).Adj ((ofAnnals X).loc u) ((ofAnnals X).loc v) ∧ c u = c v) ∧
      (∀ u, bend (F ((ofAnnals X).loc u).1) ((ofAnnals X).loc u).2 = none → c u = false) ∧
        ∀ s b, ∃ u, bend (F ((ofAnnals X).loc u).1) ((ofAnnals X).loc u).2 = some s ∧ c u = b := by
  obtain ⟨i,m,ci⟩ := exists_one one
  obtain ⟨_,ok,n⟩ := (Examples.strong_links inc X 0).mp free
  rw [joins_sum e f,h] at n
  obtain ⟨r,a,rest⟩ := sum_rest (g:=fun z => conjs (F z)) e.1 m
  simp only [one,ci] at a
  have zero {z} (k : z ∈ zs) (d : z ≠ i) : conjs (F z) = 0 := by have := rest z k d; omega
  have fi : Γ i = some (F i) := f i m
  rw [sum_single (g:=fun z => localJoins X.C (F z) (row X.h z)) e.1 m
    fun z k d => no_joins (zero k d)] at n
  obtain ⟨ψ,adj,at_⟩ := tokens_rows X
  have lf {w : X.W} {p : Path} (k : row X.h i w p) : ∃ a, Spot (F i) p a := by
    obtain ⟨u,rfl⟩ := ψ.surjective w
    obtain ⟨A',l,s⟩ := (ofAnnals X).leaf u
    rw [(at_ u _ _).mp k] at l s
    cases Option.some.inj (fi.symm.trans l)
    exact ⟨_,s⟩
  have uni {w : X.W} {p q : Path} (k : row X.h i w p) (l : row X.h i w q) : p = q :=
    k.2.symm.trans l.2
  have two : localJoins X.C (F i) (row X.h i) = 2 := by omega
  obtain ⟨c',same,away,every_⟩ := two_tints (P:=row X.h i) uni lf (ok i _ fi) ci two
  let c (u : Token (ofAnnals X).ι) : Bool :=
    if ((ofAnnals X).loc u).1 = i then c' (ψ u) else false
  have live (u) : ((ofAnnals X).loc u).1 ∈ zs := (e.2 _).mpr ((ofAnnals X).leaf u).live
  have on {u} (h : ((ofAnnals X).loc u).1 = i) : row X.h i (ψ u) ((ofAnnals X).loc u).2 :=
    (at_ u i _).mpr (Prod.ext h rfl)
  have key (u v) (g : (raw Γ).Adj ((ofAnnals X).loc u) ((ofAnnals X).loc v)) :
      (ofAnnals X).C.Adj u v ↔ c u = c v := by
    obtain ⟨g,A',k,x⟩ := g
    have hz : ((ofAnnals X).loc u).1 = i := by
      by_contra d
      obtain rfl := Option.some.inj ((f _ (live u)).symm.trans k)
      exact no_cross (zero (live u) d) x
    have hv := g.symm.trans hz
    rw [hz] at k
    cases Option.some.inj (fi.symm.trans k)
    have eu : c u = c' (ψ u) := ite_eq_left hz
    have ev : c v = c' (ψ v) := ite_eq_left hv
    rw [adj,eu,ev]
    exact same (on hz) (on hv) x
  refine ⟨c,fun u v => ⟨fun g => ⟨(ofAnnals X).hom g,(key u v ((ofAnnals X).hom g)).mp g⟩,
    fun g => (key u v g.1).mpr g.2⟩,fun u d => ?_,fun s b => ?_⟩
  · by_cases hz : ((ofAnnals X).loc u).1 = i
    · rw [hz] at d
      exact (ite_eq_left hz).trans (away (on hz) d)
    · exact ite_eq_right hz
  · obtain ⟨w,p,k,h,l⟩ := every_ s b
    obtain ⟨u,rfl⟩ := ψ.surjective w
    have k := (at_ u _ _).mp k
    exact ⟨u,by rw [k]; exact h,(ite_eq_left (congrArg Prod.fst k)).trans l⟩

end PWS.LKStar.Hughes
