import ProofsWithoutSyntax.LKStarUnitEElementaryRules

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Elementary

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val)
open PWS.LKStar.Units.Structural.Compound Cell

/-! The local split checks are necessary. In a supplied calculation
every branch is actually closed under the colour involution, even
though the relation on raw marked rows does not ask for this. -/

variable {n : ℕ} {x y z u v : Slot} {l m d e p q f k a b c g : Rows}
  {A B : Formula} {s t w : Marks} {i : ℕ} {K : Set ℕ} {r : Bool}
  {L D M E : Seq} {j h : Val ℕ}


lemma lits_iff {x : Slot} {i : ℕ} : i ∈ lits x ↔ ∃ b, ∃ w : (FG x.ty).V,
    (FG x.ty).label w ≠ .one ∧ ((i,b),fmPath x.ty w) ∈ x.draw.vertices := by
  cases x with
  | gap A => exact iff_of_false id (fun ⟨_,_,_,h⟩ => Multiset.notMem_zero _ h)
  | hit v =>
    refine ⟨literal_vertex,fun ⟨b,w,l,m⟩ => ?_⟩
    obtain ⟨w',e,⟨_,h⟩|⟨h,_⟩⟩ := sorted m
    · exact h
    · obtain rfl := fmPath_injective _ e
      exact (l h).elim

lemma lits_par (x y : Slot) : lits (Compound.par x y) = lits x ∪ lits y := by
  cases x <;> cases y <;> simp [Compound.par,lits] <;> rfl

lemma lits_and (a b : Val ℕ) : lits (hit (Perm.andVal a b)) = lits (hit a) ∪ lits (hit b) := by
  ext i
  change (∃ t ∈ Expansion.terms (Expansion.one (a.2,b.2)),_) ↔ _
  simp [Expansion.one,lits]

lemma lits_add (g : AddCell x y z) : lits z = lits x ∪ lits y := by
  obtain ⟨a,b⟩ := g.types
  ext i
  rw [Set.mem_union,lits_iff,lits_iff,lits_iff,g.draw]
  have at' {A B : Formula} (e : A = B) (G : Graph ℕ) :
      (∃ b, ∃ w : (FG A).V, (FG A).label w ≠ .one ∧ ((i,b),fmPath A w) ∈ G.vertices) ↔
      ∃ b, ∃ w : (FG B).V, (FG B).label w ≠ .one ∧ ((i,b),fmPath B w) ∈ G.vertices := by
    subst e; rfl
  rw [at' b,at' a.symm (G:=y.draw)]
  simp only [merge,Multiset.mem_add,and_or_left,exists_or]

lemma Paired.append (h : Paired l) (g : Paired m) : Paired (l ++ m) := by
  intro x e i k s
  rw [ends_app,Multiset.mem_add]
  exact (List.mem_append.mp e).imp (fun e => h x e i k s) (fun e => g x e i k s)

lemma Paired.perm (h : Paired l) (e : l.Perm m) : Paired m := by
  intro x k i a s
  have eq : ends m = ends l := (bag_perm (e.filterMap Cell.val)).symm
  rw [eq]
  exact h x (e.mem_iff.mpr k) i a s

/-- Merging two slots does not affect the condition. -/
lemma Paired.join (e : lits z = lits x ∪ lits y) (d : ends (z::l) = ends (x::y::l))
    (h : Paired (x::y::l)) : Paired (z::l) := by
  intro v k i a s
  rw [d]
  rcases List.mem_cons.mp k with rfl|k
  · rw [e] at a
    rcases a with a|a
    · exact h x (by simp) i a s
    · exact h y (by simp) i a s
  · exact h v (by simp [k]) i a s

lemma Paired.tensor {h' : Val ℕ} (h : Paired (hit j::l)) (g : Paired (hit h'::m)) :
    Paired (hit (Perm.andVal j h') :: (l ++ m)) := by
  refine Paired.join (lits_and _ _) ?_ ((h.append g).perm ?_)
  · simp only [ends_cons,Cell.draw,graph_and,support_fork]
    ac_rfl
  · exact List.Perm.cons _ (List.perm_middle)

lemma Paired.merge (g : AddCell x y z) (h : Paired (x::y::l)) : Paired (z::l) :=
  h.join (lits_add g) (by simp only [ends_cons,g.draw,support_merge,add_assoc])

lemma Paired.ax (a i : ℕ) : Paired [hit (atom a false i),hit (atom a true i)] := by
  intro x m k h s
  have e : k = i := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl <;>
      exact Multiset.mem_singleton.mp h
  subst e
  cases s <;> simp [ends,live,bag,Cell.val]

/-- A singleton is closed by itself. -/
lemma Paired.one (i : ℕ) : Paired [hit (truth i)] := by
  intro x m k h
  obtain rfl := List.mem_singleton.mp m
  exact h.elim

theorem paired {R : Cut} (h : Sweep forest R A z f w l d) : Paired (input w) := by
  induction h with
  | one => exact Paired.one _
  | ax | plugL | plugR => exact Paired.ax _ _
  | perm r _ ih =>
    obtain ⟨a,b,k,_,rfl,rfl,_⟩ := r
    exact ih.perm ((k.map Prod.fst).map Prod.fst)
  | gap B _ ih =>
    intro x m i a s
    rcases List.mem_cons.mp m with rfl|m
    · exact a.elim
    · exact ih x m i a s
  | par _ ih => exact ih.join (lits_par _ _) (par_ends _ _ _)
  | sum u _ _ ih | split u _ ih => exact Paired.merge u ih
  | mix _ _ _ i j => rw [input_app]; exact i.append j
  | tensor _ _ _ i j | fire _ _ _ _ i j =>
    rw [input_cons,input_app]
    exact Paired.tensor i j

end PWS.LKStar.Units.Structural.Elementary
