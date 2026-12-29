import ProofsWithoutSyntax.LKStarG11CutExamples
import ProofsWithoutSyntax.LKStarMcKinleyExample15Run

/-!
# The results for Examples A to C

The inputs are the proofs of `coverage_example`, `mixfree_obstruction` and `linked_example`,
given by their rows.
-/

noncomputable section

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula Compound Compound.Examples
open Image (Annals JoinOK HasConj)
open Perm (Addr ASeq)
open Compound.Cell
open Eval
open Atomic (FullFree)

namespace Boards

abbrev dl := Draft.leaf

lemma root_at {z : Addr} {c : ℕ} (h : Eval.code z = c) : dec c = z := h ▸ dec_code z

/-! ## The tables of the inputs -/

def B₁ : Formula := conj (lit 0 false) (lit 0 true)
def C₁ : Formula := conj (lit 0 false) (lit 1 false)

def sheetB : Sheet := [(512,B₁,.pair true (dl 0 false) (dl 2 true)),
  (1,lit 0 true,dl 0 true),(4,lit 1 false,dl 1 false),(8,lit 1 true,dl 1 true),
  (2,lit 0 false,dl 2 false)]
def sheetB' : Sheet := [(512,disj (lit 0 true) (lit 0 false),.pair false (dl 0 true) (dl 0 false))]
def tabB : Tab := [(⟨512,[false],32⟩,⟨1,[],0⟩),(⟨4,[],0⟩,⟨8,[],0⟩),(⟨2,[],0⟩,⟨512,[true],1⟩)]
def tabB' : Tab := [(⟨512,[true],0⟩,⟨512,[false],0⟩)]
def goalB : Ctx := [(1,lit 0 true),(4,lit 1 false),(8,lit 1 true),(2,lit 0 false)]

def sheetC : Sheet := [(512,C₁,.glue (.pair true (dl 0 false) (dl 1 false))
    (.pair true (dl 2 false) (dl 3 false))),
  (1,conj (lit 0 true) (lit 0 true),.pair true (dl 0 true) (dl 2 true)),
  (2,lit 1 true,dl 1 true),(4,lit 1 true,dl 3 true)]
def sheetC' : Sheet := [(512,disj (lit 0 true) (lit 1 true),.pair false (dl 0 true) (dl 1 true)),
  (8,lit 0 false,dl 0 false),(16,lit 1 false,dl 1 false)]
def tabC : Tab := [(⟨512,[false],4⟩,⟨1,[false],32⟩),(⟨512,[true],1⟩,⟨2,[],0⟩),
  (⟨512,[false],64⟩,⟨1,[true],2⟩),(⟨512,[true],16⟩,⟨4,[],0⟩)]
def tabC' : Tab := [(⟨8,[],0⟩,⟨512,[false],0⟩),(⟨16,[],0⟩,⟨512,[true],0⟩)]
def goalC : Ctx := [(1,conj (lit 0 true) (lit 0 true)),(2,lit 1 true),(4,lit 1 true),
  (8,lit 0 false),(16,lit 1 false)]

lemma plotsB : Plots sheetB [0,1,2] tabB :=
  ⟨rfl,by decide,by decide +kernel,by decide +kernel,by decide +kernel⟩
lemma plotsB' : Plots sheetB' [0] tabB' :=
  ⟨rfl,by decide,by decide +kernel,by decide +kernel,by decide +kernel⟩
lemma plotsC : Plots sheetC [0,1,2,3] tabC :=
  ⟨rfl,by decide,by decide +kernel,by decide +kernel,by decide +kernel⟩
lemma plotsC' : Plots sheetC' [0,1] tabC' :=
  ⟨rfl,by decide,by decide +kernel,by decide +kernel,by decide +kernel⟩

lemma draftB : Drafted [Examples.port,[0],[2],[3],[1]] (focusB :: contextB) sheetB :=
  ⟨root_at (by decide +kernel),rfl,drawn_and (drawn_atom ..) (drawn_atom ..),
    root_at (by decide +kernel),rfl,drawn_atom ..,root_at (by decide +kernel),rfl,drawn_atom ..,
    root_at (by decide +kernel),rfl,drawn_atom ..,root_at (by decide +kernel),rfl,drawn_atom ..,
    trivial⟩
lemma draftB' : Drafted [Examples.port] [internal] sheetB' :=
  ⟨root_at (by decide +kernel),rfl,drawn_both (drawn_atom ..) (drawn_atom ..),trivial⟩
lemma draftC : Drafted [Examples.port,[0],[1],[2]] (bothPQ :: ctxC) sheetC :=
  ⟨root_at (by decide +kernel),rfl,drawn_plus_conj
      (drawn_and (drawn_atom 0 false 0) (drawn_atom 1 false 1))
      (drawn_and (drawn_atom 0 false 2) (drawn_atom 1 false 3)),
    root_at (by decide +kernel),rfl,drawn_and (drawn_atom ..) (drawn_atom ..),
    root_at (by decide +kernel),rfl,drawn_atom ..,root_at (by decide +kernel),rfl,drawn_atom ..,
    trivial⟩
lemma draftC' : Drafted [Examples.port,[3],[4]] (full :: supply) sheetC' :=
  ⟨root_at (by decide +kernel),rfl,drawn_both (drawn_atom ..) (drawn_atom ..),
    root_at (by decide +kernel),rfl,drawn_atom ..,root_at (by decide +kernel),rfl,drawn_atom ..,
    trivial⟩

lemma goal_B : resultB = seqOf goalB := board_seq _ _
lemma goal_C : resultC = seqOf goalC := board_seq _ _

/-! ## Example B -/

/-- At least two links. -/
lemma manyB : every (fun R : Tab => cond (Nat.beq (Eval.size R) 0) false (Nat.ble 2 (Eval.size R)))
    (outcomes hub B₁ goalB 512 512 tabB tabB') = true := by decide +kernel
lemma manyB' : every (fun R : Tab => cond (Nat.beq (Eval.size R) 0) false
    (Nat.ble 2 (Eval.size R))) (outcomes (fun _ T => T) B₁ goalB 512 512 tabB tabB') = true := by
  decide +kernel

/-! ## Example C -/

def places : List ((ℕ × Path) × ℕ × Path) := [((8,[]),1,[false]),((8,[]),1,[true]),
  ((16,[]),2,[]),((16,[]),4,[])]

def profiles : List (List ℕ) := [[7,7,9,9],[4,4,9,9],[5,5,4,4],[3,3,4,4],[9,9,7,7],[9,9,4,4],
  [4,4,5,5],[4,4,3,3]]

lemma earlyC : (outcomes hub C₁ goalC 512 512 tabC tabC').map (fun R : Tab =>
    (Nat.beq (Eval.size R) 0,places.map fun p => between p.1 p.2 R)) =
      profiles.map fun k => (false,k) := by decide +kernel
lemma lateC : (outcomes (fun _ T => T) C₁ goalC 512 512 tabC tabC').map (fun R : Tab =>
    (Nat.beq (Eval.size R) 0,places.map fun p => between p.1 p.2 R)) =
      profiles.map fun k => (false,k) := by decide +kernel

/-! ## The roots of G8b in Example C -/

section G8b

open PWS.LKStar.McKinley (Lone Fit Fitted side_bound heads_match)
open PWS.LKStar.McKinley.Example15 (tight_atom pair_of)

lemma one_wire {v : Perm.Val ℕ} {a : ℕ} {s : Bool} (e : v.1 = lit a s)
    (h : McKinley.Tight (.hit v)) {w w' : Token ℕ} {p p' : Path}
    (m : (w,p) ∈ (Image.graph v).vertices) (m' : (w',p') ∈ (Image.graph v).vertices) : w = w' := by
  obtain ⟨A,t⟩ := v
  obtain rfl : A = lit a s := e
  obtain ⟨x,rfl⟩ : ∃ x, t = (Expansion.one x : Expansion ℕ) := by
    obtain ⟨x,e⟩ := Multiset.card_eq_one.mp
      (le_antisymm h (Multiset.card_pos.mpr (Expansion.nonempty t)))
    exact ⟨x,terms_ext e⟩
  have g : Image.graph ⟨lit a s,(Expansion.one x : Expansion ℕ)⟩ = Graph.point x s :=
    Image.graph_atom a s x
  rw [g] at m m'
  obtain rfl := congrArg Prod.fst (Multiset.mem_singleton.mp m)
  exact (congrArg Prod.fst (Multiset.mem_singleton.mp m')).symm

variable {X : Annals leftC} {Y : Annals rightC} {Z : Annals resultC}

/-- In every result of G8b on Example C the first root ¬q has at most one end. -/
theorem g8b_once (cx : Check X [Examples.port,[0],[1],[2]] (bothPQ :: ctxC))
    (cy : Check Y [Examples.port,[3],[4]] (full :: supply))
    {f : Compound.Frame leftC rightC resultC Examples.port Examples.port (conj P Q)} (r : Compound.Reduce f X Y Z)
    {u v : Token (ofAnnals Z).ι} (hu : ((ofAnnals Z).loc u).1 = [1])
    (hv : ((ofAnnals Z).loc v).1 = [1]) : u = v := by
  rw [Compound.forest_compatibility (cx.view.join cx.target.inc cx.enum cx.sound)
    (cy.view.join cy.target.inc cy.enum cy.sound)] at r
  obtain ⟨zs,ws,x,l,y,m,p,q,e,d,a,s,b,t,k,w⟩ := r
  obtain ⟨g,rfl,ml,-⟩ := heads_match cx.target.inc cx.enum e cx.view a cx.sound s
  obtain ⟨g',rfl,-,-⟩ := heads_match cy.target.inc cy.enum d cy.view b cy.sound t
  have F : Fitted l p := by
    refine side_bound k rfl rfl ?_ ?_
    · refine Lone.fit (x:=bothPQ) ?_ ((Fit.refl _).rename g)
      intro c m
      rcases Multiset.mem_add.mp m with m|m <;> cases Multiset.mem_singleton.mp m
      · exact ⟨tight_atom 0 false 0,tight_atom 1 false 1⟩
      · exact ⟨tight_atom 0 false 2,tight_atom 1 false 3⟩
    · exact ⟨tight_atom 0 true (g' 0),tight_atom 1 true (g' 1)⟩
  obtain ⟨h,R⟩ := view_reads w
  have lp : zs.length = p.length := by
    have := FitsAt.length a.1
    rw [← F.length_eq]
    exact Nat.succ.inj this
  have row {c : Slot} (m : ([1],c) ∈ (zs ++ ws).zip (p ++ q)) : ([1],c) ∈ zs.zip p := by
    rw [List.zip_append lp] at m
    refine (List.mem_append.mp m).resolve_right fun n => ?_
    have := (d.2 [1]).mp (List.mem_cons_of_mem _ (List.of_mem_zip n).1)
    exact this (by simp [rightC,board])
  obtain ⟨c,m,n⟩ := (R.loc u _ _).mp (Prod.ext hu rfl)
  obtain ⟨c',m',n'⟩ := (R.loc v _ _).mp (Prod.ext hv rfl)
  have nd : zs.Nodup := (List.nodup_cons.mp e.1).2
  obtain rfl := zip_unique nd (row m) (row m')
  have ty : c.ty = lit 1 true := by
    have := fits_at w.1 m
    exact (Option.some.inj ((rfl : resultC [1] = some (lit 1 true)).symm.trans
      this)).symm
  obtain ⟨c₀,o,k'⟩ := pair_of F (List.of_mem_zip (row m)).2
  obtain ⟨c₁,o₁,rfl⟩ := ml c₀ o
  have T : McKinley.Tight c := by
    refine McKinley.Tight.fit ?_ k'
    rw [k'.ty] at ty
    simp only [ctxC,List.mem_cons,List.not_mem_nil,or_false] at o₁
    rcases o₁ with rfl|rfl|rfl
    · cases ty
    · exact tight_atom 1 true (g 1)
    · exact tight_atom 1 true (g 3)
  cases c with
  | gap => cases n
  | hit v => exact R.inj (one_wire ty T n n')

end G8b

/-- Two ends at the root 2. -/
def twofold (R : Tab) : Bool :=
  decide (∃ k k' : Fin R.length, k ≠ k' ∧ R[k].2.root = 2 ∧ R[k'].2.root = 2)

lemma foldC : every (fun R : Tab => cond (Nat.beq (Eval.size R) 0) false (twofold R))
    (outcomes hub C₁ goalC 512 512 tabC tabC') = true := by decide +kernel
lemma foldC' : every (fun R : Tab => cond (Nat.beq (Eval.size R) 0) false (twofold R))
    (outcomes (fun _ T => T) C₁ goalC 512 512 tabC tabC') = true := by decide +kernel

lemma port_code : Examples.port = dec 512 := (root_at (by decide +kernel)).symm

end Boards

open Boards

/-- **Example A.** Both procedures have results, and every result with garbage collected at any
time leaves out the root ¬q, as G8b does. -/
theorem hughes_coverage (f : Compound.Frame leftA rightA resultA Examples.port Examples.port (conj P Q))
    (X : Annals leftA) (Y : Annals rightA) :
    (∃ Z, EliminateEarly f X Y Z) ∧ (∃ Z, EliminateLate f X Y Z) ∧
      ∀ Z, Eliminate f X Y Z → ¬ Image.Covers Z ∧ ¬ ∃ v, (Z.h v).z = [1] := by
  have fin : (Image.rootsOf resultA).Finite := by
    rw [resultA,board_seq]; exact seqOf_finite _
  exact ⟨eliminateEarly_total f fin X Y,eliminateLate_total f fin X Y,
    fun Z _ => ⟨no_coverage Z,unhit_q Z⟩⟩

/-- **Example B.** The inputs are Mix-free up to weakening. Every result with early or late
collection has two links or more over a target without conjunctions, so it needs a Mix. -/
theorem hughes_obstruction (f : Compound.Frame leftB rightB resultB Examples.port Examples.port (conj P P.dual))
    {X : Annals leftB} {Y : Annals rightB} (cx : Check X [Examples.port,[0],[2],[3],[1]] (focusB :: contextB))
    (cy : Check Y [Examples.port] [internal]) :
    (∃ Z, EliminateEarly f X Y Z) ∧ (∃ Z, EliminateLate f X Y Z) ∧
      ∀ Z, EliminateEarly f X Y Z ∨ EliminateLate f X Y Z → JoinOK Z ∧ ¬ FullFree Z := by
  have a := view_plots cx.view draftB plotsB
  have b := view_plots cy.view draftB' plotsB'
  have ok : suited B₁ goalB = true := by decide +kernel
  have tE := early_board f goal_B port_code port_code ok a b
  have tL := late_board f goal_B port_code port_code ok a b
  have o : Compound.Target resultB := by
    rw [goal_B]; exact ⟨flat_incomp (by decide +kernel),seqOf_finite _⟩
  refine ⟨eliminateEarly_total f o.fin X Y,eliminateLate_total f o.fin X Y,fun Z h => ?_⟩
  have big : 2 ≤ Fintype.card (ofAnnals Z).ι := by
    obtain ⟨R,e,s⟩ : ∃ R : Tab,Nat.ble 2 (Eval.size R) = true ∧ (ofAnnals Z).Shows R.table := by
      rcases h with z|z
      · obtain ⟨R,-,k⟩ := tE.all manyB z; exact ⟨R,k⟩
      · obtain ⟨R,-,k⟩ := tL.all manyB' z; exact ⟨R,k⟩
    have := s.card
    rw [Fintype.card_fin] at this
    rw [Eval.size_eq] at e
    exact (Nat.ble_eq.mp e).trans this.symm.le
  refine ⟨eliminate_joinOK (h.elim EliminateEarly.any EliminateLate.any)
    (cx.view.join cx.target.inc cx.enum cx.sound) (cy.view.join cy.target.inc cy.enum cy.sound),
      fun n => ?_⟩
  rcases ((free_iff o).mp n).2 with c|c
  · exact only_literals c
  · rw [Examples.links_half] at c; omega

/-- **Example C.** Early and late collection have eight results each, and none of them is a
result of G8b. -/
theorem hughes_linked (f : Compound.Frame leftC rightC resultC Examples.port Examples.port (conj P Q))
    {X : Annals leftC} {Y : Annals rightC} (cx : Check X [Examples.port,[0],[1],[2]] (bothPQ :: ctxC))
    (cy : Check Y [Examples.port,[3],[4]] (full :: supply)) :
    Exactly (EliminateEarly f X Y) 8 ∧ Exactly (EliminateLate f X Y) 8 ∧
      ∀ Z, EliminateEarly f X Y Z ∨ EliminateLate f X Y Z → ¬ Compound.Reduce f X Y Z := by
  have a := view_plots cx.view draftC plotsC
  have b := view_plots cy.view draftC' plotsC'
  have ok : suited C₁ goalC = true := by decide +kernel
  have tE := early_board f goal_C port_code port_code ok a b
  have tL := late_board f goal_C port_code port_code ok a b
  refine ⟨tE.exactly (fun i => (eliminateEarly_congr (Image.iso_refl _) (Image.iso_refl _) i).mp)
      earlyC (by decide),
    tL.exactly (fun i => (eliminateLate_congr (Image.iso_refl _) (Image.iso_refl _) i).mp)
      lateC (by decide),fun Z h r => ?_⟩
  obtain ⟨R,e,s⟩ : ∃ R,twofold R = true ∧ (ofAnnals Z).Shows R.table := by
    rcases h with z|z
    · obtain ⟨R,-,k⟩ := tE.all foldC z; exact ⟨R,k⟩
    · obtain ⟨R,-,k⟩ := tL.all foldC' z; exact ⟨R,k⟩
  obtain ⟨k,k',ne,p,q⟩ := of_decide_eq_true e
  obtain ⟨g,_,l⟩ := s
  have at_ (k : Fin R.length) (p : R[k].2.root = 2) : ((ofAnnals Z).loc (g k,true)).1 = [1] := by
    refine (congrArg Prod.fst (l (k,true))).trans ?_
    change dec R[k].2.root = _
    rw [p]; exact root_at (by decide +kernel)
  exact ne (g.injective (congrArg Prod.fst (g8b_once cx cy r (at_ k p) (at_ k' q))))

end PWS.LKStar.Hughes
