import ProofsWithoutSyntax.LKStarUnitECompoundPar

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Compound

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val NetAt)

/-! ## Recombine copies only at corresponding positions -/

open Cell
variable {ι : Type} {x y z : Cell ι} {a b : Val ι} {l m k p q : Row ι}

inductive Fold : Row ι → Row ι → Row ι → Prop where
  | nil : Fold [] [] []
  | cons {x y z : Cell ι} {l m k} : AddCell x y z → Fold l m k →
      Fold (x :: l) (y :: m) (z :: k)

theorem Fold.exists (e : ctx l = ctx m) : ∃ k, Fold l m k := by
  induction l generalizing m with
  | nil => cases m <;> [exact ⟨_,.nil⟩; cases e]
  | cons x l ih =>
    cases m with
    | nil => cases e
    | cons y m =>
      obtain ⟨u,v⟩ := List.cons.inj e
      obtain ⟨z,w⟩ := AddCell.exists u
      obtain ⟨k,g⟩ := ih v
      exact ⟨_,.cons w g⟩

lemma Fold.types (f : Fold l m k) : ctx k = ctx l ∧ ctx l = ctx m := by
  induction f with
  | nil => exact ⟨rfl,rfl⟩
  | cons a _ ih =>
    simp only [ctx_cons,List.cons.injEq]
    exact ⟨⟨a.types.2,ih.1⟩,a.types.1,ih.2⟩

theorem Fold.sound (f : Fold l m k) (s : Sound (l ++ m ++ p)) : Sound (k ++ p) := by
  induction f generalizing p with
  | nil => exact s
  | @cons x y z l m k a b ih =>
    have t : Sound (x :: y :: ((l ++ m) ++ p)) :=
      s.perm ((List.Perm.cons x List.perm_middle).append_right p)
    have r := t.add a
    have u : Sound (k ++ z :: p) :=
      ih (r.perm List.perm_middle.symm)
    exact u.perm List.perm_middle

theorem Fold.suffix (f : Fold l m k) (s : Sound (p ++ l ++ m)) : Sound (p ++ k) := by
  rw [List.append_assoc] at s
  exact (f.sound (s.perm List.perm_append_comm)).perm List.perm_append_comm

lemma weave (p l q m : Row ι) : (p ++ l ++ (q ++ m)).Perm (p ++ q ++ (l ++ m)) := by
  simp only [List.append_assoc]
  exact (List.perm_append_comm_assoc l q m).append_left p

lemma Fold.weave (f : Fold l m k) (s : Sound (p ++ l ++ (q ++ m))) :
    Sound (p ++ q ++ k) := by
  apply f.suffix
  rw [List.append_assoc (p ++ q)]
  exact s.perm (Compound.weave p l q m)

lemma Sound.tensor (h : Sound (hit a :: l)) (r : Sound (hit b :: m))
    (d : Disjoint (ends (hit a :: l)) (ends (hit b :: m))) :
    Sound (hit (Perm.andVal a b) :: (l ++ m)) := by
  apply sound_of
  · rw [live_hit,live_app]
    exact Build.tensor h.build r.build
  have nd := (h.mix r d).nd
  rw [ends_cons,Cell.draw,graph_and,support_fork,ends_app]
  rw [ends_app,ends_cons,ends_cons,Cell.draw,Cell.draw] at nd
  convert nd using 1
  ac_rfl

def even (i : ℕ) := 2*i
def odd (i : ℕ) := 2*i+1

lemma inj_even : Function.Injective even := by unfold Function.Injective even; intros; omega
lemma inj_odd : Function.Injective odd := by unfold Function.Injective odd; intros; omega

lemma apart (l m : Row ℕ) : Disjoint (ends (tag even l)) (ends (tag odd m)) := by
  rw [ends_tag,ends_tag]
  apply Multiset.disjoint_left.mpr
  intro u a b
  obtain ⟨x,_,rfl⟩ := Multiset.mem_map.mp a
  obtain ⟨y,_,e⟩ := Multiset.mem_map.mp b
  have t : odd y.1 = even x.1 := congrArg Prod.fst e
  unfold even odd at t
  omega

@[simp] lemma tag_app {κ : Type} {f : ι → κ} :
    tag f (l ++ m) = tag f l ++ tag f m := List.map_append

@[simp] lemma tag_cons {κ : Type} {f : ι → κ} :
    tag f (x :: l) = x.rename f :: tag f l := rfl

@[simp] lemma ty_rename {κ : Type} (f : ι → κ) (x : Cell ι) :
    (x.rename f).ty = x.ty := by cases x <;> rfl

end PWS.LKStar.Units.Structural.Compound
