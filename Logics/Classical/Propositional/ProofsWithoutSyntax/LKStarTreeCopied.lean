import ProofsWithoutSyntax.LKStarTreeAttach

noncomputable section
open scoped Classical

namespace PWS.LKStar.CutTree.Attached

open PWS.LKStar.Formula Image Graph
open Compound.Examples
open Example (L M R e f)

/-! # Example C. Two hits at one surviving q root -/

structure InputsC (r : (diagram true).Input) : Prop where
  left : Check (r.X L) [port,[0],[1],[2]] (bothPQ :: ctxC)
  middle : Check (r.X M) [port,[3],[4]] (full :: supply)
  right : Check (r.X R) roots (extra true)

theorem inputsC : ∃ r, InputsC r := by
  obtain ⟨X,Y,_,u,_⟩ := linked_example
  obtain ⟨W,w⟩ := third_check true
  exact ⟨pack true (X:=X) (Y:=Y) u.first.images.graph u.second.images.graph w.images.graph,
    u.first,u.second,w⟩

variable {r : (diagram true).Input} {s t : State (diagram true)}

structure Doubled (s : State (diagram true)) : Prop where
  pending : f ∈ s.todo
  size : (s.node M).size = 8
  hits : (s.node M).mass (tag M [4]) = 2
  farSize : (s.node R).size = 4
  farHits : (s.node R).mass (tag R [0]) = 1

theorem double_port (a : InputsC r) :
    ((start r).node M).mass (tag M [4]) = 1 ∧
    ∃ s, Step (start r) e s ∧ Doubled s := by
  have l := display_start (r:=r) L a.left.enum a.left.view a.left.sound
  have m := display_start (r:=r) M a.middle.enum a.middle.view a.middle.sound
  constructor
  · rw [m.mass (x:=qp 1) 2 rfl rfl]
    change (atom 1 false 1).toks.toFinset.card = 1
    simp
  obtain ⟨s,h,p⟩ := calculated_step (s:=start r) (e:=e)
    (zs:=[tag L [0],tag L [1],tag L [2]]) (ws:=[tag M [3],tag M [4]])
    (Finset.mem_univ _) (show (diagram true).A e = conj P Q from rfl) l m copying_step
  obtain ⟨b,d⟩ := extra_data h a.right
  have eq : s.node M = s.side e false := h.merged (Touch.right _ _ _)
  refine ⟨s,h,?_,?_,?_,b,d⟩
  · rw [pending h]; simp
  · rw [eq,p.size,output_size]
  · rw [eq,p.mass (x:=two 1 2 3) 4 rfl rfl,double_support]
    simp

def Reaches (s : State (diagram true)) (n : ℕ) : Prop :=
  ∃ t Z, Step s f t ∧ Final t Z ∧ Nat.card Z.W = n

lemma ten_or_twelve (d : Doubled s) (k : Step s f t) :
    (t.node M).size = 10 ∨ (t.node M).size = 12 := by
  have u : Effect 1 (tag M [4]) (tag R [0]) (s.node M) (s.node R) (t.node M) ∨
      Effect 1 (tag R [0]) (tag M [4]) (s.node R) (s.node M) (t.node M) :=
    step_effects k (show (diagram true).A f = lit 1 false from rfl)
  rcases u with u|u
  · have v := u.count
    rw [d.hits,d.size,d.farSize] at v
    omega
  · have v := u.count
    rw [d.farHits,d.farSize,d.size] at v
    omega

/-- Both orientations exist. Their counts exhaust all possible
representatives after this compound step. -/
theorem final_counts (h : Step (start r) e s) (d : Doubled s) (n : ℕ) :
    Reaches s n ↔ n = 10 ∨ n = 12 := by
  constructor
  · rintro ⟨t,Z,k,g,rfl⟩
    rw [← (g.2 M).size]
    exact ten_or_twelve d k
  have x : 0 < (s.node M).mass (tag M [4]) := by rw [d.hits]; decide
  have y : 0 < (s.node R).mass (tag R [0]) := by rw [d.farHits]; decide
  have u := choose_effects d.pending (show (diagram true).A f = lit 1 false from rfl) x y
  rintro (rfl|rfl)
  · obtain ⟨t,k,g⟩ := u.2
    obtain ⟨Z,b⟩ := finish h k
    refine ⟨t,Z,k,b,?_⟩
    have v : (t.node M).size + 2 * (s.node R).mass (tag R [0]) =
        (s.node R).size + (s.node R).mass (tag R [0]) * (s.node M).size := g.count
    rw [(b.2 M).size,d.farHits,d.farSize,d.size] at v
    omega
  · obtain ⟨t,k,g⟩ := u.1
    obtain ⟨Z,b⟩ := finish h k
    refine ⟨t,Z,k,b,?_⟩
    have v : (t.node M).size + 2 * (s.node M).mass (tag M [4]) =
        (s.node M).size + (s.node M).mass (tag M [4]) * (s.node R).size := g.count
    rw [(b.2 M).size,d.hits,d.size,d.farSize] at v
    omega

theorem copied_example :
    ∃ r : (diagram true).Input, ∃ s, InputsC r ∧ Step (start r) e s ∧
      ((start r).node M).mass (tag M [4]) = 1 ∧ f ∈ s.todo ∧
      (s.node M).mass (tag M [4]) = 2 ∧ ∀ n, Reaches s n ↔ n = 10 ∨ n = 12 := by
  obtain ⟨r,a⟩ := inputsC
  obtain ⟨u,s,h,p⟩ := double_port a
  exact ⟨r,s,a,h,u,p.pending,p.hits,final_counts h p⟩

end PWS.LKStar.CutTree.Attached
