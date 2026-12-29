import ProofsWithoutSyntax.LKStarDerivationAssembled

/-! # The results of G8c, G8d and G8e again

Fix a diagram of cuts with an ordinary cut-free proof at every node. An
assembly is a derivation, and an order of the edges that it supports is a
schedule of this derivation. For such an order the results of the graph
procedure of G8c are the graph values of the derivation. G8e chooses the
assembly after the order. This quantifier appears on the right side of
`tree_iff`. For a fixed assembly there is no choice left, and the results
do not depend on the supported order. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Derivation

open PWS.LKStar.Formula
open Image hiding hit blanks ends
open Compound
open Gentzen
open Perm (Addr ASeq)
open CutTree (Diagram State)
open Gentzen.Schedule (pending Supply Assembled Placed)
open Stepwise (Supports)

variable {V E : Type} [Fintype V] {D : Diagram V E} {Γ : ASeq} {x : Term E Γ}
  {P : V → Schedule.Book} {vs : List V} {zs : List Addr} {L : Seq} {p : Code}
  {σ : List Place} {es fs : List E}

lemma placed_bare (h : Placed D P x vs) : Bare x := by
  induction h with
  | leaf => trivial
  | join _ _ _ _ _ i j => exact ⟨i,j⟩

variable [Fintype E] {I : D.Input} {a : Supply I} {x : Term E D.Ω} {Z : Annals D.Ω}

/-- Every assembly is listed by a derivation of its conclusion. -/
theorem assembled_listed (h : Assembled a x) (u : Boundary D.Ω zs L) :
    ∃ p, Listed x zs L p := listed_total (placed_bare h.1.choose_spec.1) u

lemma assembled_matches (h : Assembled a x) (k : es.Perm Finset.univ.toList) :
    ∃ σ, Matches x σ es := Matches.exists fun _ m => h.2.1.symm.mem_iff.mp (k.mem_iff.mp m)

/-- **One assembly and any order that it supports.** The results of the
graph procedure along this order are the graph values of the derivation. -/
theorem fixed_assembly (h : Assembled a x) (l : Listed x zs L p) (o : Supports es x)
    (k : es.Perm Finset.univ.toList) :
    CutTree.Attains (CutTree.start I) es Z ↔ Value p L (.read zs Z) := by
  have n := Stepwise.assembled_nodup h
  obtain ⟨σ,m⟩ := assembled_matches h k
  have g := (supported_orders l n m).mp ⟨o,k.trans h.2.1.symm⟩
  constructor
  · rintro ⟨U,⟨t,r,f⟩,i⟩
    obtain ⟨log,g',rfl⟩ := CutTree.trace_iff.mp r
    obtain ⟨log',r,j,w,c⟩ := Stepwise.schedule_backward h g' f o
    obtain ⟨y,q,y'⟩ := j.program
    have e : log'.map Prod.fst = log.map Prod.fst := by
      rw [← w,List.map_map]; rfl
    rw [e] at q
    cases y' with
    | leaf y' =>
      obtain ⟨b,t,z,s⟩ := (listed_runs l n m r).mp ⟨_,q,y'⟩
      exact (correspondence l.typed g l.boundary).mpr
        ⟨b,t,z,iso_trans (iso_symm (related_iff.mp s)) (iso_trans c i)⟩
  · intro v
    obtain ⟨b,t,z,i⟩ := (correspondence l.typed g l.boundary).mp v
    obtain ⟨r,q,e⟩ := (listed_runs l n m (l.boundary.print t)).mpr ⟨b,t,z,.refl _⟩
    obtain ⟨log,s,Y,j,rfl,f,c⟩ := Stepwise.schedule_forward h q
    refine ⟨Y,⟨s,CutTree.trace_iff.mpr ⟨_,j.trace,by rw [List.map_map]; rfl⟩,f⟩,?_⟩
    exact iso_trans (iso_symm c) (iso_trans (related_iff.mp e) i)

/-- Two orders that one assembly supports have the same results. -/
theorem same_assembly (h : Assembled a x) (o : Supports es x) (o' : Supports fs x)
    (k : es.Perm Finset.univ.toList) (k' : fs.Perm Finset.univ.toList) :
    CutTree.Attains (CutTree.start I) es Z ↔ CutTree.Attains (CutTree.start I) fs Z := by
  have t := D.external_target
  obtain ⟨zs,e⟩ := enumerate t.fin
  obtain ⟨L,u⟩ := Stepwise.boundary_of t.inc e
  obtain ⟨p,l⟩ := assembled_listed h u
  exact (fixed_assembly h l o k).trans (fixed_assembly h l o' k').symm

/-- **G8c.** The results of a prescribed order of the edges. The assembly
is chosen after the order, as in G8e. -/
theorem tree_iff (a : Supply I) (u : Boundary D.Ω zs L) (k : es.Perm Finset.univ.toList) :
    CutTree.Attains (CutTree.start I) es Z ↔ ∃ x p σ, Assembled a x ∧ Listed x zs L p ∧
      Matches x σ es ∧ Follows p σ L (.read zs Z) := by
  constructor
  · intro h
    obtain ⟨x,s,o⟩ := Stepwise.some_assembly a k
    obtain ⟨p,l⟩ := assembled_listed s u
    obtain ⟨σ,m⟩ := assembled_matches s k
    refine ⟨x,p,σ,s,l,m,(follows_value l.typed).mpr ⟨?_,(fixed_assembly s l o k).mp h⟩⟩
    exact (supported_orders l (Stepwise.assembled_nodup s) m).mp ⟨o,k.trans s.2.1.symm⟩
  · rintro ⟨x,p,σ,s,l,m,f⟩
    obtain ⟨g,v⟩ := (follows_value l.typed).mp f
    exact (fixed_assembly s l ((supported_orders l (Stepwise.assembled_nodup s) m).mpr g).1 k).mpr v

/-- **G8d.** The same for the elementary graph rules. -/
theorem panel_iff (a : Supply I) (u : Boundary D.Ω zs L) (k : es.Perm Finset.univ.toList) :
    Elementary.Attains (CutTree.start I) es Z ↔ ∃ x p σ, Assembled a x ∧ Listed x zs L p ∧
      Matches x σ es ∧ Follows p σ L (.read zs Z) :=
  Elementary.attains_iff.trans (tree_iff a u k)

/-- **G8e.** The same for the completed Gentzen programs. -/
theorem program_iff (a : Supply I) (u : Boundary D.Ω zs L) (k : es.Perm Finset.univ.toList) :
    Schedule.Result a es Z ↔ ∃ x p σ, Assembled a x ∧ Listed x zs L p ∧
      Matches x σ es ∧ Follows p σ L (.read zs Z) :=
  Schedule.graph_iff.trans (tree_iff a u k)

/-- A fixed assembly with two cuts or more misses some order of the edges. -/
theorem missed_order (h : Assembled a x) (two : 1 < Fintype.card E) :
    ∃ es : List E, es.Perm Finset.univ.toList ∧ ¬ Supports es x := by
  have k : (pending x).length = Fintype.card E := by
    rw [h.2.1.length_eq,Finset.length_toList]; rfl
  obtain ⟨e,m,r⟩ := Stepwise.root_blocked (Stepwise.assembled_nodup h) (by omega)
  refine ⟨e::(pending x).erase e,(List.perm_cons_erase m).symm.trans h.2.1,fun s => r ?_⟩
  obtain ⟨⟨_,b⟩,_⟩ := s
  exact Stepwise.ready_of_act b

end PWS.LKStar.Derivation
