import ProofsWithoutSyntax.LKStarHughesFit

/-!
# Two components at a single conjunction

A Mix-free proof with three links and one conjunction has two components there. The
conjunction may lie anywhere. Two colours describe the edges, and the leaves with their
colours give the table of the proof.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Image (Annals Enumerates Together Join Test block blocks hit down localJoins row)
open Perm (Addr ASeq)
open Atomic (StrongAt)
open Graph (litLabel)

section Graphs

variable {V : Type} {G : SimpleGraph V} {P : V → Path → Prop} {A B : Formula} [Finite V]

/-- A colouring that describes the edges of a formula with two components in all. -/
structure Dyed (G : SimpleGraph V) (A : Formula) (P : V → Path → Prop) (c : V → Bool) : Prop where
  adj : ∀ {u v p q}, P u p → P v q → Cross A p q → (G.Adj u v ↔ c u = c v)
  near : ∀ {u p q}, P u p → Cross A p q → ∃ v q', P v q' ∧ Cross A p q' ∧ c v = c u
  both : ∀ b, ∃ u v p q, P u p ∧ P v q ∧ Cross A p q ∧ c u = b

theorem dyed (at_ : ∀ {u p}, P u p → ∃ a, Spot A p a) (t : Test G A P) (one : conjs A = 1)
    (e : localJoins G A P = 2) : ∃ c, Dyed G A P c := by
  induction A generalizing P with
  | lit => cases one
  | conj A B =>
    have one : (conjs A + conjs B).succ = 1 := one
    have ca : conjs A = 0 := by omega
    have cb : conjs B = 0 := by omega
    change _ + (_ + _) = 2 at e
    rw [no_joins ca,no_joins cb] at e
    have hole (v : V) (h : P v []) : False := (at_ h).choose_spec
    obtain ⟨c,adj,all⟩ := two_blocks t.1 (fun v p k h => hole v (h ▸ k)) (by omega)
    have side {s s' : Bool} {p q : Path} (h : Cross (conj A B) (s :: p) (s' :: q)) : s' = !s := by
      cases s <;> cases s'
      · exact (no_cross ca h).elim
      · rfl
      · rfl
      · exact (no_cross cb h).elim
    have cross (s : Bool) {u v : V} {p q : Path} (a : P u (s :: p)) (b : P v ((!s) :: q)) :
        Cross (conj A B) (s :: p) ((!s) :: q) := by
      cases s <;> exact ⟨at_ a,at_ b⟩
    refine ⟨c,fun {u v p q} a b x => ?_,fun {u p q} a x => ?_,fun b => ?_⟩
    · cases p with
      | nil => exact (hole _ a).elim
      | cons s p =>
        cases q with
        | nil => exact (hole _ b).elim
        | cons s' q =>
          obtain rfl := side x
          cases s
          · exact adj u v p q a b
          · exact (G.adj_comm _ _).trans ((adj v u q p b a).trans eq_comm)
    · cases p with
      | nil => exact (hole _ a).elim
      | cons s p =>
        obtain ⟨v,q',m,k⟩ := all (!s) (c u)
        exact ⟨v,_,m,cross s a m,k⟩
    · obtain ⟨u,p,m,k⟩ := all false b
      obtain ⟨v,q,n,_⟩ := all true b
      exact ⟨u,v,_,_,m,n,cross false m n,k⟩
  | disj A B i j =>
    change conjs A + conjs B = 1 at one
    change localJoins G A _ + localJoins G B _ = 2 at e
    have lift (s : Bool) {C : Formula} (hc : ∀ {p q}, Cross C p q → Cross (disj A B) (s :: p) (s :: q))
        (back : ∀ {p q}, Cross (disj A B) p q → ∃ p' q', p = s :: p' ∧ q = s :: q' ∧ Cross C p' q')
        (h : ∃ c, Dyed G C (down P s) c) : ∃ c, Dyed G (disj A B) P c := by
      obtain ⟨c,h⟩ := h
      refine ⟨c,fun a b x => ?_,fun a x => ?_,fun b => ?_⟩
      · obtain ⟨p,q,rfl,rfl,x'⟩ := back x
        exact h.adj a b x'
      · obtain ⟨p,q,rfl,rfl,x'⟩ := back x
        obtain ⟨v,q',m,y,k⟩ := h.near a x'
        exact ⟨v,_,m,hc y,k⟩
      · obtain ⟨u,v,p,q,m,n,x,k⟩ := h.both b
        exact ⟨u,v,_,_,m,n,hc x,k⟩
    have split {p q} (h : Cross (disj A B) p q) : (∃ p' q', p = false :: p' ∧ q = false :: q' ∧ Cross A p' q') ∨
        ∃ p' q', p = true :: p' ∧ q = true :: q' ∧ Cross B p' q' := by
      cases p with
      | nil => cases q <;> exact h.elim
      | cons x p =>
        cases q with
        | nil => cases x <;> exact h.elim
        | cons y q =>
          cases x <;> cases y
          · exact .inl ⟨p,q,rfl,rfl,h⟩
          · exact h.elim
          · exact h.elim
          · exact .inr ⟨p,q,rfl,rfl,h⟩
    by_cases a : conjs A = 0
    · rw [no_joins a] at e
      exact lift true (fun h => h) (fun h => (split h).resolve_left fun ⟨_,_,_,_,x⟩ => no_cross a x)
        (j (fun h => at_ h) t.2 (by omega) (by omega))
    · have b : conjs B = 0 := by omega
      rw [no_joins b] at e
      exact lift false (fun h => h) (fun h => (split h).resolve_right fun ⟨_,_,_,_,x⟩ => no_cross b x)
        (i (fun h => at_ h) t.1 (by omega) (by omega))

end Graphs

section Proofs

variable {Γ : ASeq} {X : Annals Γ} {zs : List Addr} {F : Addr → Formula}

/-- Three links and a single conjunction. Two colours describe the edges. Both occur, and a
token below the conjunction has a neighbour of the same colour. -/
theorem edges_colour (inc : Perm.Incomp Γ) (free : StrongAt X 0) (e : Enumerates Γ zs)
    (f : ∀ z ∈ zs, Γ z = some (F z)) (three : Fintype.card (ofAnnals X).ι = 3)
    (one : (zs.map fun z => conjs (F z)).sum = 1) :
    ∃ c : Token (ofAnnals X).ι → Bool,
      (∀ u v, (ofAnnals X).C.Adj u v ↔
        (raw Γ).Adj ((ofAnnals X).loc u) ((ofAnnals X).loc v) ∧ c u = c v) ∧
      (∀ u l, (raw Γ).Adj ((ofAnnals X).loc u) l → ∃ v, (ofAnnals X).C.Adj u v) ∧
      (∀ u, c u = true → ∃ v, (ofAnnals X).C.Adj u v) ∧ ∀ b, ∃ u v, (ofAnnals X).C.Adj u v ∧ c u = b := by
  obtain ⟨_,ok,n⟩ := (Examples.strong_links inc X 0).mp free
  rw [joins_sum e f,three] at n
  obtain ⟨i,m,hi⟩ : ∃ i ∈ zs, conjs (F i) ≠ 0 := by
    by_contra h
    push Not at h
    rw [List.sum_eq_zero fun n m => by
      obtain ⟨z,k,rfl⟩ := List.mem_map.mp m
      exact h z k] at one
    omega
  obtain ⟨r,a,rest⟩ := sum_rest (g:=fun z => conjs (F z)) e.1 m
  simp only [one] at a
  have zero {z} (k : z ∈ zs) (d : z ≠ i) : conjs (F z) = 0 := by have := rest z k d; omega
  rw [sum_single (g:=fun z => localJoins X.C (F z) (row X.h z)) e.1 m
    fun z k d => no_joins (zero k d)] at n
  have fi := f i m
  obtain ⟨ψ,adj,at_⟩ := tokens_rows X
  have spot {w : X.W} {p : Path} (k : row X.h i w p) : ∃ a, Spot (F i) p a := by
    obtain ⟨u,rfl⟩ := ψ.surjective w
    obtain ⟨A',l,s⟩ := (ofAnnals X).leaf u
    rw [(at_ u _ _).mp k] at l s
    cases Option.some.inj (fi.symm.trans l)
    exact ⟨_,s⟩
  have two : localJoins X.C (F i) (row X.h i) = 2 := by omega
  obtain ⟨c',h⟩ := dyed spot (ok i _ fi) (by omega) two
  let c (u : Token (ofAnnals X).ι) : Bool :=
    if ∃ v, (ofAnnals X).C.Adj u v then c' (ψ u) else false
  have low {l l' : Loc} (g : (raw Γ).Adj l l') : l = (i,l.2) ∧ l' = (i,l'.2) ∧ Cross (F i) l.2 l'.2 := by
    obtain ⟨g,A',k,x⟩ := g
    have hz : l.1 = i := by
      by_contra d
      have m' : l.1 ∈ zs := (e.2 _).mpr (by rw [k]; simp)
      obtain rfl := Option.some.inj ((f _ m').symm.trans k)
      exact no_cross (zero m' d) x
    refine ⟨Prod.ext hz rfl,Prod.ext (g.symm.trans hz) rfl,?_⟩
    rw [hz] at k
    cases Option.some.inj (fi.symm.trans k)
    exact x
  have high {l l' : Loc} (a : l.1 = i) (b : l'.1 = i) (x : Cross (F i) l.2 l'.2) : (raw Γ).Adj l l' :=
    ⟨a.trans b.symm,F i,a ▸ fi,x⟩
  have near (u) {l : Loc} (g : (raw Γ).Adj ((ofAnnals X).loc u) l) : ∃ v, (ofAnnals X).C.Adj u v := by
    obtain ⟨a,b,x⟩ := low g
    obtain ⟨v,q,n,y,k⟩ := h.near ((at_ _ _ _).mpr a) x
    obtain ⟨v,rfl⟩ := ψ.surjective v
    exact ⟨v,(adj _ _).mpr ((h.adj ((at_ _ _ _).mpr a) n y).mpr k.symm)⟩
  have cc {u v} (h : (ofAnnals X).C.Adj u v) : c u = c' (ψ u) := ite_eq_left ⟨v,h⟩
  have key (u v) : (ofAnnals X).C.Adj u v ↔
      (raw Γ).Adj ((ofAnnals X).loc u) ((ofAnnals X).loc v) ∧ c u = c v := by
    constructor
    · intro g
      have g' := (ofAnnals X).hom g
      obtain ⟨a,b,x⟩ := low g'
      refine ⟨g',?_⟩
      rw [cc g,cc g.symm]
      exact (h.adj ((at_ _ _ _).mpr a) ((at_ _ _ _).mpr b) x).mp ((adj _ _).mp g)
    · rintro ⟨g,k⟩
      obtain ⟨a,b,x⟩ := low g
      rw [cc (near _ g).choose_spec,cc (near _ g.symm).choose_spec] at k
      exact (adj _ _).mpr ((h.adj ((at_ _ _ _).mpr a) ((at_ _ _ _).mpr b) x).mpr k)
  have both (b) : ∃ u v, (ofAnnals X).C.Adj u v ∧ c u = b := by
    obtain ⟨u,v,p,q,m,n,x,k⟩ := h.both b
    obtain ⟨u,rfl⟩ := ψ.surjective u
    have a := (at_ _ _ _).mp m
    obtain ⟨v,g⟩ := near u (l:=(i,q)) (high (by rw [a]) rfl (by rw [a]; exact x))
    exact ⟨u,v,g,(cc g).trans k⟩
  refine ⟨c,key,fun u l g => near u g,fun u k => ?_,both⟩
  by_contra n
  exact Bool.false_ne_true ((ite_eq_right n).symm.trans k)

end Proofs

end PWS.LKStar.Hughes
