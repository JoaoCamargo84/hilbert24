import ProofsWithoutSyntax.LKStarG11CutPure
import ProofsWithoutSyntax.LKStarG11CutLevels

/-!
# Loops do not suffice for cut formulas with both connectives

`Returns` is invariant under isomorphism and renaming. For the cut formula
(p̄ ∨ p) ∧ (p ∨ p) there are two Mix-free proofs that use it once and have no loop at the
port, but taking the hub before every step has no result of G8b.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Perm (Addr ASeq PT)
open Image (Annals strongProof)
open Linking

variable {Γ Γ' : ASeq} {i c : Addr} {X : Linking Γ} {X' : Linking Γ'} {ρ : Addr → Addr}
  {κ : Type}

/-- A loop is still one after the roots are renamed. -/
theorem Linking.Returns.renames (h : X.Returns i) (r : X.Renames ρ X')
    (inj : ∀ z, Γ z ≠ none → ρ z = ρ i → z = i) : X'.Returns (ρ i) := by
  obtain ⟨m,l⟩ := r
  obtain ⟨u,v,hu,hv,a,p⟩ := h
  have root (u : Token X.ι) : (X'.loc (m.tok u)).1 = ρ (X.loc u).1 := by rw [l]; rfl
  refine ⟨m.tok u,m.tok v,by rw [root,hu],by rw [root,hv],(m.adj u v).mp a,?_⟩
  refine p.lift (fun k => m.e k) ?_
  rintro k n ⟨x,y,o,b⟩
  refine ⟨x,y,fun e => o (inj _ (X.leaf (k,x)).live ?_),(m.adj (k,x) (n,y)).mp b⟩
  exact (root (k,x)).symm.trans e

/-- Colours of the links that are constant along edges outside i and differ at i. -/
def Coloured (T : Table κ) (i : Addr) (col : κ → ℕ) : Prop := ∀ u v, T.adj u v = true →
  if (T.loc u).1 = i then col u.1 ≠ col v.1 else col u.1 = col v.1

instance [Fintype κ] (T : Table κ) (i : Addr) (col : κ → ℕ) : Decidable (Coloured T i col) :=
  inferInstanceAs (Decidable (∀ u v, T.adj u v = true →
    if (T.loc u).1 = i then col u.1 ≠ col v.1 else col u.1 = col v.1))

theorem Coloured.no_loop {T : Table κ} {col : κ → ℕ} (h : Coloured T i col) (s : X.Shows T) :
    ¬ X.Returns i := by
  obtain ⟨e,adj,loc⟩ := s
  have loc' (u : Token X.ι) : X.loc u = T.loc (e.symm u.1,u.2) := by
    have := loc (e.symm u.1,u.2)
    simpa only [Equiv.apply_symm_apply] using this
  have adj' (u v : Token X.ι) (a : X.C.Adj u v) :
      T.adj (e.symm u.1,u.2) (e.symm v.1,v.2) = true :=
    (adj _ _).mp (by simpa only [Equiv.apply_symm_apply] using a)
  rintro ⟨u,v,hu,hv,a,p⟩
  have one := h _ _ (adj' u v a)
  rw [← loc',ite_eq_left hu] at one
  have key {l} (p : Relation.ReflTransGen (Hangs X i) u.1 l) :
      col (e.symm u.1) = col (e.symm l) := by
    induction p with
    | refl => rfl
    | @tail k l _ n ih =>
    obtain ⟨x,y,o,a⟩ := n
    have := h _ _ (adj' (k,x) (l,y) a)
    rw [← loc',ite_eq_right o] at this
    exact ih.trans this
  exact one (key p)

/-- The same test with coded roots. -/
def painted (T : Eval.Tab) (c : ℕ) (col : ℕ → ℕ) : Prop := ∀ u v : Token (Fin T.length),
  T.table.adj u v = true → if (Eval.pick T[u.1] u.2).root = c then col u.1 ≠ col v.1
    else col u.1 = col v.1

instance (T : Eval.Tab) (c : ℕ) (col : ℕ → ℕ) : Decidable (painted T c col) :=
  inferInstanceAs (Decidable (∀ u v : Token (Fin T.length), T.table.adj u v = true →
    if (Eval.pick T[u.1] u.2).root = c then col u.1 ≠ col v.1 else col u.1 = col v.1))

lemma painted_spec {T : Eval.Tab} {c : ℕ} {col : ℕ → ℕ} (h : painted T c col) :
    Coloured T.table (Eval.dec c) fun k => col k := by
  intro u v a
  have := h u v a
  have same : (T.table.loc u).1 = Eval.dec c ↔ (Eval.pick T[u.1] u.2).root = c :=
    Eval.dec_inj
  rwa [ite_congr (propext same) (fun _ => rfl) fun _ => rfl]

namespace Examples

abbrev p₈ : Formula := lit 0 false
abbrev n₈ : Formula := lit 0 true

/-- (p̄ ∨ p) ∧ (p ∨ p) -/
def A₈ : Formula := conj (disj n₈ p₈) (disj p₈ p₈)

/-- A derivation of (p̄ ∨ p) ∧ (p ∨ p), p̄ ∧ p̄ -/
def left₈ : PT := .and [0] (.un .or₂ [0,0] (.ax [1,0,0] [0,0,0] 0))
  (.un .or₂ [1,0] (.and [2] (.ax [0,1,0] [0,2] 0) (.ax [1,1,0] [1,2] 0)))

/-- A derivation of (p ∧ p̄) ∨ (p̄ ∧ p̄), p ∧ e, ē with a contraction on p -/
def right₈ : PT := .un .or₂ [1] (.and [3] (.un .ctr [0,3] (.and [0,1]
  (.and [1,1] (.ax [0,0,1] [0,1,1] 0) (.ax [3,0,3] [1,1,1] 0)) (.ax [2,0,3] [1,0,1] 0)))
    (.ax [1,3] [4] 1))

def mixed₈ : Trial := ⟨A₈,left₈,right₈⟩

/-- Orders of the links that make states on different runs equal. -/
def mixedOrders : List (List (List ℕ)) :=
  [[[]],[[],[]],[[],[7,7,7,7,7,7,6,0,0,0,0,0,0],[],[6,6,6,6,6,7,6,0,0,
  0,0,0,0],[],[],[6,7,7,7,7,7,6,0,0,0,0,0,0],[],[6,6,6,6,6,7,0,5,0,0,
  0,0,0],[]],[[],[6,6,6,6,6,0,4,0,0,0,0],[],[7,7,7,7,6,5,1,1,1,1,0],
  [1,1,1,1,0,2,2,2,2,0,0],[],[],[6,6,7,7,7,7,6,0,0,0,0,0,0],[],[6,6,
  6,6,6,7,0,5,0,0,0,0,0],[],[6,6,7,7,7,7,0,0,4,0,0,0,0],[],[6,6,6,7,
  7,7,0,0,4,0,0,0,0],[],[6,6,6,6,6,5,0,0,0,0,0],[],[],[6,6,6,6,6,5,0,
  0,0,0,0],[],[0,0,2,2,0,0,0,0,0,2,2,0,0],[6,6,9,9,7,7,6,0,0,2,2,0,
  0],[0,0,0,1,1,0,0,0,0,2,2,0,0],[6,6,6,8,8,7,6,0,0,0,1,1,0],[1,0,2,
  2,0,0,1,0,0,2,2,0,0],[7,6,9,9,7,7,1,5,0,2,2,0,0],[1,0,0,2,0,0,1,0,
  0,2,2,0,0],[7,6,6,9,6,6,1,0,4,0,2,0,0]],[[],[],[5,5,5,6,6,5,0,0,0,
  0,0],[],[5,5,5,5,6,0,4,0,0,0,0],[],[5,5,6,6,6,0,0,0,2,0,0],[],[5,6,
  6,6,6,5,0,0,0,0,0],[],[5,5,5,5,6,0,4,0,0,0,0],[5,5,6,6,6,0,0,3,0,
  0,0],[0,0,0,0,0,0,0,0,0,0,0],[],[6,6,6,6,6,5,0,0,0,0,0],[5,8,8,5,5,
  0,2,2,2,0,0],[0,2,2,0,0,0,3,3,2,0,0],[],[5,5,5,5,6,0,0,0,2,0,0],[],
  [5,6,6,6,6,5,0,0,0,0,0],[],[5,6,6,6,6,0,4,0,0,0,0],[],[5,5,6,6,6,0,
  4,0,0,0,0],[1,1,0,0,0,1,1,0,0,0,0],[6,6,5,6,6,1,1,3,0,0,0],[1,1,0,
  0,0,1,1,0,0,0,0],[6,6,5,5,6,1,1,0,2,0,0],[2,0,0,0,0,2,2,0,0,0,0],
  [8,5,5,6,6,2,0,0,2,0,0],[0,2,2,0,0,0,0,2,2,0,0],[5,8,8,6,6,5,0,2,
  2,0,0],[0,0,2,0,0,0,0,2,2,0,0],[5,5,8,5,5,0,4,0,2,0,0],[5,5,7,7,6,
  0,0,3,1,1,0],[0,0,1,1,0,0,0,2,2,0,0],[],[5,8,8,5,5,0,2,2,2,0,0],[0,
  2,2,0,0,3,0,2,2,0,0],[0,0,0,0,0,0,0,0,0,0,0],[5,5,5,5,6,5,0,0,0,0,
  0],[1,0,0,0,0,2,0,0,0,0,0],[7,6,6,6,6,1,4,0,0,0,0],[2,2,0,0,2,2,0,
  0,2,2,0,0],[0,2,2,0,0,0,0,2,2,0,0],[5,8,8,6,6,5,0,2,2,0,0],[0,0,1,
  1,0,0,0,2,2,0,0],[5,5,7,7,6,5,0,0,1,1,0],[0,2,2,0,0,0,0,2,2,0,0],
  [5,8,8,6,6,0,4,2,2,0,0]],[[],[4,5,5,5,4,0,0,0,0],[],[4,4,4,5,0,3,0,
  0,0],[],[5,5,5,5,4,0,0,0,0],[0,1,1,0,0,2,2,0,0],[4,6,6,5,0,1,1,0,
  0],[],[4,4,5,5,4,0,0,0,0],[],[4,5,5,5,0,0,2,0,0],[0,1,1,0,0,2,2,0,
  0],[4,6,6,5,4,0,1,1,0],[0,2,0,0,0,2,2,0,0],[4,7,4,4,0,3,2,0,0],[],
  [5,5,5,5,4,0,0,0,0],[4,6,6,5,0,1,1,1,0],[0,1,1,0,0,2,2,0,0],[],[5,
  5,5,5,4,0,0,0,0],[4,5,5,5,0,3,0,0,0],[0,0,0,0,0,0,0,0,0],[4,4,5,5,
  4,0,0,0,0],[0,0,0,0,2,0,0,0,0],[],[4,5,5,5,4,0,0,0,0],[0,0,0,0,0,0,
  0,0,0],[5,5,5,5,4,0,0,0,0],[4,6,6,5,0,1,1,1,0],[0,1,1,0,0,2,2,0,0],
  [7,7,4,4,2,2,2,0,0],[2,2,0,0,3,3,2,0,0],[2,2,0,0,3,3,0,0,0],[7,7,4,
  5,2,2,2,0,0],[0,0,0,0,0,0,0,0,0],[4,4,5,5,0,0,2,0,0],[1,0,0,0,1,1,
  0,0,0],[6,4,5,5,1,0,2,0,0],[2,2,0,0,0,2,2,0,0],[7,7,5,5,4,2,2,0,0],
  [4,6,6,5,0,3,1,1,0],[0,1,1,0,0,2,2,0,0],[7,7,4,4,4,2,2,0,0],[2,2,0,
  0,2,2,2,0,0],[0,1,1,0,0,2,2,0,0],[4,6,6,5,4,0,1,1,0]],[[],[4,4,4,3,
  0,0,0],[],[4,4,4,3,0,0,0],[0,0,0,0,0,0,0],[4,4,4,0,2,0,0],[1,1,0,2,
  2,0,0],[5,5,4,1,1,0,0],[1,1,0,2,2,0,0],[5,5,4,3,1,1,0],[4,4,4,3,0,
  0,0],[0,0,0,0,0,0,0],[5,5,4,1,1,1,0],[1,1,0,2,2,0,0],[5,5,4,3,1,1,
  0],[1,1,0,2,2,0,0]]]

/-- Collection before every step has one result, with four links. -/
theorem mixed_early : ∃ c : mixed₈.Cut, Lists (Trial.Early c) [(4,0)] :=
  Trial.early_index (css:=mixedOrders) (by decide +kernel)

/-- The result of G8b has three links. -/
theorem mixed_large : ∃ c : mixed₈.Cut, Lists (Trial.Large c) [(3,0)] :=
  Trial.large_index (by decide +kernel)

/-- No result with the hub taken before every step is a result of G8b. -/
theorem mixed_apart : mixed₈.Apart := by
  obtain ⟨c,h⟩ := mixed_early
  obtain ⟨_,k⟩ := mixed_large
  exact ⟨c,Trial.lists_disjoint h k (by decide)⟩

lemma left_basic : Eval.Basic left₈ := ⟨trivial,trivial,trivial⟩

lemma right_basic : Eval.Basic right₈ := ⟨⟨⟨trivial,trivial⟩,trivial⟩,trivial⟩

lemma left_colours : painted (Eval.table left₈) 1
    (fun k => if k = 0 then 0 else 1) := by decide +kernel

lemma right_colours : painted (Eval.table right₈) 2
    (fun k => if k = 0 then 0 else 1) := by decide +kernel

/-- **No loop is not enough.** Both proofs are Mix-free and use the cut formula as a single
copy, and no port has a loop, but the results of the two procedures are different. -/
theorem mixed_separates (h : mixed₈.Cut) :
    Atomic.StrongAt (strongProof h.left) 0 ∧ Atomic.StrongAt (strongProof h.right) 0 ∧
      Single (strongProof h.left) [0] ∧ Single (strongProof h.right) [1] ∧
        ¬ (ofAnnals (strongProof h.left)).Returns [0] ∧
          ¬ (ofAnnals (strongProof h.right)).Returns [1] ∧
            ∀ Z, Trial.Early h Z → ¬ Trial.Large h Z := by
  have x := Eval.strong_shows h.left left_basic
  have y := Eval.strong_shows h.right right_basic
  have d₁ : Eval.dec 1 = [0] := Eval.dec_code [0]
  have d₂ : Eval.dec 2 = [1] := Eval.dec_code [1]
  refine ⟨Eval.strong_free h.left left_basic,Eval.strong_free h.right right_basic,
    single_of_lone h.frame.first (d₁ ▸ Eval.lone_spec x (by decide +kernel)),
    single_of_lone h.frame.second (d₂ ▸ Eval.lone_spec y (by decide +kernel)),
    d₁ ▸ (painted_spec left_colours).no_loop x,
    d₂ ▸ (painted_spec right_colours).no_loop y,mixed_apart.choose_spec⟩

end Examples

end PWS.LKStar.Hughes
