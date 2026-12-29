import ProofsWithoutSyntax.LKStarUnitECompoundSlots

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Compound

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val NetAt)

/-! ## Opening a disjunction, including internal colour pairs -/

open Cell
variable {ι : Type} {x y z : Cell ι} {l m : Row ι} {A B : Formula}

def par : Cell ι → Cell ι → Cell ι
  | gap A,gap B => gap (.disj A B)
  | hit a,gap B => hit (left a B)
  | gap A,hit b => hit (right A b)
  | hit a,hit b => hit (both a b)

@[simp] lemma par_ty (x y : Cell ι) : (par x y).ty = disj x.ty y.ty := by
  cases x <;> cases y <;> rfl

lemma par_draw (x y : Cell ι) :
    (par x y).draw = fork false x.draw y.draw := by
  cases x <;> cases y <;> rfl

lemma par_ends (x y : Cell ι) (l : Row ι) :
    ends (par x y :: l) = ends (x :: y :: l) := by
  simp only [ends_cons,par_draw,support_fork,add_assoc]

theorem Sound.closePar (h : Sound (x :: y :: l)) : Sound (par x y :: l) := by
  apply sound_of _ ((par_ends x y l).symm ▸ h.nd)
  cases x <;> cases y
  · exact h.build
  · exact h.build.right _
  · exact h.build.left _
  · exact h.build.both

theorem Sound.openPar (h : Sound (par x y :: l)) : Sound (x :: y :: l) := by
  obtain ⟨n,r⟩ := h.raw
  refine ⟨⟨n,?_⟩,?_⟩
  · cases x <;> cases y
    · exact r
    · exact Raw.unRight r
    · exact Raw.unLeft r
    · exact Raw.unBoth r
  · cases x <;> cases y <;> first | exact h.ne | simp

theorem split_par (e : z.ty = disj A B) :
    ∃ x y : Cell ι, x.ty = A ∧ y.ty = B ∧ z = par x y := by
  rcases z with C|⟨C,s⟩
  · change C = _ at e
    subst C
    exact ⟨gap A,gap B,rfl,rfl,rfl⟩
  · change C = _ at e
    subst C
    cases s with
    | left a => exact ⟨hit ⟨A,a⟩,gap B,rfl,rfl,rfl⟩
    | right b => exact ⟨gap A,hit ⟨B,b⟩,rfl,rfl,rfl⟩
    | both a b => exact ⟨hit ⟨A,a⟩,hit ⟨B,b⟩,rfl,rfl,rfl⟩

/-- Pointwise contraction over all types. The tree operation is the
disjunction recursion of G8a. Its graph equation is just merge. -/
inductive AddCell : Cell ι → Cell ι → Cell ι → Prop where
  | left (y : Cell ι) : AddCell (gap y.ty) y y
  | right (x : Cell ι) : AddCell x (gap x.ty) x
  | plus (A : Formula) (s t : Tree ι A) :
      AddCell (hit ⟨A,s⟩) (hit ⟨A,t⟩) (hit ⟨A,Atomic.glue A s t⟩)

lemma AddCell.exists (e : x.ty = y.ty) : ∃ z, AddCell x y z := by
  rcases x with A|⟨A,s⟩
  · change A = _ at e
    subst A; exact ⟨_,.left _⟩
  rcases y with B|⟨B,t⟩ <;> change A = B at e <;> subst B
  · exact ⟨_,.right _⟩
  exact ⟨_,.plus A s t⟩

lemma AddCell.types (a : AddCell x y z) : x.ty = y.ty ∧ z.ty = x.ty := by
  cases a <;> exact ⟨rfl,rfl⟩

theorem AddCell.draw (a : AddCell x y z) :
    z.draw = x.draw.merge y.draw := by
  cases a with
  | left => exact (Atomic.nil_merge _).symm
  | right => exact (Atomic.merge_nil _).symm
  | plus => exact Atomic.extract_glue _ _ _

theorem Sound.add (h : Sound (x :: y :: l)) (a : AddCell x y z) : Sound (z :: l) := by
  cases a with
  | left y => exact ⟨h.raw,h.ne⟩
  | right x => cases x <;> exact ⟨h.raw,h.ne⟩
  | plus A s t =>
    obtain ⟨n,r⟩ := h.raw
    let u : Val ι := ⟨A,s⟩
    let v : Val ι := ⟨A,t⟩
    let w : Val ι := ⟨A,Atomic.glue A s t⟩
    have eq : graph w = merge (graph u) (graph v) := Atomic.extract_glue _ _ _
    change Raw n (u :: v :: live l) at r
    change Sound (hit w :: l)
    refine ⟨⟨n,r.same ?_ ?_ ?_⟩,by simp⟩
    · have p : w.toks = u.toks + v.toks := by
        change (graph w).support = _
        rw [eq,support_merge]; rfl
      simp [p,add_assoc]
    · rw [live_hit,List.forall_mem_cons]
      refine ⟨?_,fun a m => r.tail a (List.mem_cons_of_mem _ m)⟩
      intro b f m
      rw [eq] at m
      rcases Multiset.mem_add.mp m with m|m
      · exact r.head b f m
      · exact r.labels v (by simp) b f m
    · intro i j
      rw [live_hit,link_cons,link_cons,link_cons,eq,linked_merge,or_assoc]

end PWS.LKStar.Units.Structural.Compound
