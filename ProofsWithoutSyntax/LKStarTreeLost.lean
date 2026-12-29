import ProofsWithoutSyntax.LKStarTreeAttach

noncomputable section
open scoped Classical

namespace PWS.LKStar.CutTree.Attached

open PWS.LKStar.Formula Image Graph
open Perm (Addr)
open Compound (Cell)
open Compound.Examples
open Example (L M R e f)

/-! # Example A. The pending negative q becomes unhit -/

structure InputsA (r : (diagram false).Input) : Prop where
  left : Check (r.X L) [port,[0],[1]] [PQ 0 1,pn 0,qn 1]
  middle : Check (r.X M) [port,[2]] [defaultQ,pp 0]
  right : Check (r.X R) roots (extra false)

theorem inputsA : ∃ r, InputsA r := by
  obtain ⟨X,Y,_,u,_⟩ := coverage_example
  obtain ⟨W,w⟩ := third_check false
  exact ⟨pack false (X:=X) (Y:=Y) u.first.images.graph u.second.images.graph w.images.graph,
    u.first,u.second,w⟩

abbrev resultDisplayA (n : Node) :=
  Display n [tag L [0],tag L [1],tag M [2]] [pn 0,absentQ,pp 0]

variable {r : (diagram false).Input} {s t : State (diagram false)}

theorem lose (a : InputsA r) :
    ((start r).node L).mass (tag L [1]) = 1 ∧
    ∃ s, Step (start r) e s ∧ resultDisplayA (s.node L) := by
  have l := display_start (r:=r) L a.left.enum a.left.view a.left.sound
  have m := display_start (r:=r) M a.middle.enum a.middle.view a.middle.sound
  constructor
  · rw [l.mass (x:=qn 1) 2 rfl rfl]
    change (atom 1 true 1).toks.toFinset.card = 1
    simp
  · exact calculated_step (s:=start r) (e:=e) (zs:=[tag L [0],tag L [1]]) (ws:=[tag M [2]])
      (Finset.mem_univ _) (show (diagram false).A e = conj P Q from rfl) l m defaultQ_step

lemma blank (p : resultDisplayA (s.node L)) : (s.node L).mass (tag L [1]) = 0 := by
  rw [p.mass (x:=absentQ) 1 rfl rfl]
  simp [Cell.draw,Graph.empty,Graph.support]

structure OnlyP (Z : Annals (diagram false).Ω) : Prop where
  size : Nat.card Z.W = 2
  neg : hits Z (tag L [0]) = 1
  pos : hits Z (tag M [2]) = 1
  unhit : ∀ i ∈ [1,2,3], (diagram false).Ω (tag R [i]) ≠ none ∧ hits Z (tag R [i]) = 0

/-- Every allowed atomic continuation of the displayed result keeps
the two p vertices and leaves all three extra external roots unused. -/
theorem erase_extra (a : InputsA r) (h : Step (start r) e s)
    (p : resultDisplayA (s.node L)) (k : Step s f t) :
    ∃ Z, Final t Z ∧ OnlyP Z := by
  obtain ⟨Z,g⟩ := finish h k
  have x := blank p
  have y := (extra_data h a.right).2
  have w : Effect 1 (tag L [1]) (tag R [0]) (s.node L) (s.node R) (t.node L) :=
    erased_effect k (show (diagram false).A f = lit 1 true from rfl) x
      (show 0 < (s.node R).mass (tag R [0]) by rw [y]; decide)
  have u := g.2 L
  refine ⟨Z,g,?_,?_,?_,?_⟩
  · have c := w.count
    have n : (s.node L).size = 2 := by
      rw [p.size]
      change (bag [atom 0 true 0,atom 0 false 0]).card = 2
      simp [bag]
    rw [x,n,u.size] at c
    omega
  · have d := (p.enum.2 (tag L [0])).mp (by simp)
    rw [← u.mass,w.single (by simp) d y,p.mass (x:=pn 0) 0 rfl rfl]
    change (atom 0 true 0).toks.toFinset.card = 1
    simp
  · have d := (p.enum.2 (tag M [2])).mp (by simp)
    rw [← u.mass,w.single (by simp [M,L]) d y,p.mass (x:=pp 0) 2 rfl rfl]
    change (atom 0 false 0).toks.toFinset.card = 1
    simp
  · intro i mi
    have ne : tag R [i] ≠ tag R [0] := by
      simp at mi
      simp only [tag_eq,List.cons.injEq,ne_eq]
      omega
    have d : (s.node R).Γ (tag R [i]) ≠ none := by
      rw [far h]
      apply ((tag_enum R a.right.enum).2 _).mp
      exact List.mem_map_of_mem (by simpa [roots] using Or.inr mi)
    constructor
    · rw [(s.last_frame (pending h)).right ne d]
      exact d
    · rw [← u.mass,w.copy ne d,x,zero_mul]

theorem lost_example :
    ∃ r : (diagram false).Input, ∃ s t Z, InputsA r ∧ Step (start r) e s ∧
      ((start r).node L).mass (tag L [1]) = 1 ∧ f ∈ s.todo ∧
      (s.node L).mass (tag L [1]) = 0 ∧ Step s f t ∧ Final t Z ∧ OnlyP Z := by
  obtain ⟨r,a⟩ := inputsA
  obtain ⟨u,s,h,p⟩ := lose a
  have m : f ∈ s.todo := by rw [pending h]; simp
  obtain ⟨t,k⟩ := contract m
  obtain ⟨Z,g,b⟩ := erase_extra a h p k
  exact ⟨r,s,t,Z,a,h,u,m,blank p,k,g,b⟩

end PWS.LKStar.CutTree.Attached
