import ProofsWithoutSyntax.LKStarMcKinleyClaim

/-!
# Hughes's ten-token proof

The combinatorial proof on page 5 of Towards Hilbert's 24th problem, over
¬p ∧ ¬p, ¬q, (q ∨ q) ∧ ((p ∧ q) ∨ r). Hughes says that no sequent proof
translates to it. It fails the component test at the outer conjunction, so
this also holds with Mix and with weakening.
-/

noncomputable section

namespace PWS.LKStar.Hughes.Figure

open PWS.LKStar.Formula
open Image (Annals JoinOK Covers)
open Perm (Addr ASeq)
open Atomic (Strong FullImage WeakImage)
open Linking

/-- The three formulas, with p, q and r as 0, 1 and 2. -/
def form : Addr → Formula
  | [0] => conj (lit 0 true) (lit 0 true)
  | [1] => lit 1 true
  | _ => conj (disj (lit 1 false) (lit 1 false)) (disj (conj (lit 0 false) (lit 1 false)) (lit 2 false))

def goal : ASeq := fun z => if z = [0] ∨ z = [1] ∨ z = [2] then some (form z) else none

/-- The links 0 and 1 are the ones on p, with their positive ends over the same leaf.
The links 2, 3 and 4 are those on q, from left to right. -/
def table : Table (Fin 5) where
  loc
    | (0,false) => ([2],[true,false,false]) | (0,true) => ([0],[false])
    | (1,false) => ([2],[true,false,false]) | (1,true) => ([0],[true])
    | (2,false) => ([2],[false,false]) | (2,true) => ([1],[])
    | (3,false) => ([2],[false,true]) | (3,true) => ([1],[])
    | (4,false) => ([2],[true,false,true]) | (4,true) => ([1],[])
  adj u v := decide ((u,v) ∈ edges ∨ (v,u) ∈ edges)
where
  /-- The seven edges. -/
  edges : List (Token (Fin 5) × Token (Fin 5)) :=
    [((0,true),(1,true)),((2,false),(1,false)),((2,false),(4,false)),((3,false),(0,false)),
      ((3,false),(4,false)),((1,false),(4,false)),((0,false),(4,false))]

lemma fits : table.Fits form (fun k => if k.val < 2 then 0 else 1)
    (fun k => if k = 0 then 2 else if k = 1 then 1 else 0) where
  leaf := by
    rintro ⟨⟨_|_|_|_|_|k,l⟩,_|_⟩
    all_goals first | rfl | exact absurd l (by omega)
  symm := by decide +kernel
  hom := by decide +kernel
  p4 := by decide +kernel
  col := by decide +kernel
  nice := by decide +kernel

lemma at_goal : ∀ u, goal (table.loc u).1 = some (form (table.loc u).1) := by decide +kernel

lemma forms : Forms goal form := by
  intro z B h
  unfold goal at h
  split_ifs at h
  exact (Option.some.inj h).symm

lemma live : ∀ k, ¬ table.Bad form (fun _ => True) k := by decide +kernel

lemma lifts : (Table.linking fits at_goal).Lifts Set.univ :=
  (Table.linking_shows fits at_goal).lifts forms live

/-- The combinatorial proof. -/
def proof : Annals goal := (Table.linking fits at_goal).proof ⟨(0 : Fin 5)⟩ lifts

lemma shows_table : (ofAnnals proof).Shows table :=
  (Table.linking_shows fits at_goal).iso (ofAnnals_proof _ _ lifts).symm

lemma target : Compound.Target goal := by
  have key {z} (h : goal z ≠ none) : z = [0] ∨ z = [1] ∨ z = [2] := by
    by_contra n
    exact h (ite_eq_right n)
  exact ⟨Examples.incomp_digits fun z h => by rcases key h with e|e|e <;> exact ⟨_,e⟩,
    (Set.toFinite {[0],[1],[2]}).subset fun _ h => key h⟩

theorem size : Nat.card proof.W = 10 := by
  rw [Examples.links_half,shows_table.card]; rfl

/-- The links 0 and 2 meet through link 4, but their ends below the outer conjunction are
not adjacent. -/
theorem fails : ¬ JoinOK proof := by
  intro h
  have t := (ofAnnals_proof _ ⟨(0 : Fin 5)⟩ lifts).tight rfl ((joinOK_iff_tight _).mp h)
  have a := t (x:=((2 : Fin 5),false)) (y:=((0 : Fin 5),false)) (w:=((4 : Fin 5),false))
    (show table.adj (2,false) (4,false) = true by decide +kernel)
    (show table.adj (4,false) (0,false) = true by decide +kernel)
    (inside_part (by decide)) ((raw_at (at_goal (2,false))).mpr
      ⟨rfl,(meet_iff ⟨_,fits.leaf (2,false)⟩ ⟨_,fits.leaf (0,false)⟩).mpr (by decide +kernel)⟩)
  have : table.adj (2,false) (0,false) = false := by decide +kernel
  exact absurd (show table.adj (2,false) (0,false) = true from a) (by rw [this]; simp)

/-- Every root is used. -/
theorem covers : Covers proof := by
  intro z h
  have key : ∃ u, (table.loc u).1 = z := by
    by_contra n
    refine h (ite_eq_right ?_)
    rintro (rfl|rfl|rfl)
    · exact n ⟨(0,true),rfl⟩
    · exact n ⟨(2,true),rfl⟩
    · exact n ⟨(0,false),rfl⟩
  obtain ⟨u,e⟩ := key
  obtain ⟨g,_,b⟩ := shows_table
  exact (ofAnnals_reaches proof z).mp ⟨(g u.1,u.2),trivial,by rw [b]; exact e⟩

/-- No derivation in LK*, LK*W or full LK translates to it, with or without Mix. -/
theorem no_sequent_proof : ¬ Strong proof ∧ ¬ WeakImage proof ∧ ¬ FullImage proof :=
  ⟨fun h => fails ((Image.strong_image_iff target.inc proof).mp h).2,fun h => fails h.join,
    fun h => fails h.weak.join⟩

end PWS.LKStar.Hughes.Figure
