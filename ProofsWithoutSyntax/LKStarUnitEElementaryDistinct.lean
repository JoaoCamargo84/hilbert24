import ProofsWithoutSyntax.LKStarUnitEElementaryNaming

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Elementary

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val)
open PWS.LKStar.Units.Structural.Compound Cell


/-! # Signed coordinates of partial drawings

Scopes are separate before reattachment. Within a scope a signed
coordinate is never allocated twice. These lemmas apply to fragments
with dangling ends as well as to closed Annals proofs. -/

def Fresh (l : Rows) := (ends l).Nodup

def SimpleRow (l : Rows) := ∀ x ∈ l, x.draw.support.Nodup

variable {n : ℕ} {x y z u v : Slot} {l m d e p q f k a b c g : Rows}
  {A B : Formula} {s t w : Marks} {i : ℕ} {K : Set ℕ} {r : Bool}
  {L D M E : Seq} {j h : Val ℕ}


theorem Fresh.simple (u : Fresh l) : SimpleRow l := by
  induction l with
  | nil => simp [SimpleRow]
  | cons x l ih =>
    rw [Fresh,ends_cons,Multiset.nodup_add] at u
    exact List.forall_mem_cons.mpr ⟨u.1,ih u.2.1⟩

lemma SimpleRow.append (u : SimpleRow l) (v : SimpleRow m) : SimpleRow (l ++ m) := by
  intro x h
  exact (List.mem_append.mp h).elim (u x) (v x)

lemma simple_nil : SimpleRow [] := by simp [SimpleRow]

lemma Fresh.parts (h : Fresh (l ++ m)) : Fresh l ∧ Fresh m := by
  rw [Fresh,ends_app,Multiset.nodup_add] at h
  exact ⟨h.1,h.2.1⟩

lemma Fresh.perm (h : Fresh l) (i : l.Perm m) : Fresh m := by
  unfold Fresh ends live at *
  rwa [← bag_perm (i.filterMap Cell.val)]

lemma Fresh.tags (i : Fresh l) (j : Fresh m) : Fresh (tag even l ++ tag odd m) := by
  rw [Fresh,ends_app,Multiset.nodup_add]
  refine ⟨?_,?_,apart _ _⟩
  · rw [ends_tag]
    exact Multiset.Nodup.map (inj_even.prodMap Function.injective_id) i
  · rw [ends_tag]
    exact Multiset.Nodup.map (inj_odd.prodMap Function.injective_id) j

lemma Fresh.openTensor (u : Fresh (hit (Perm.andVal j h) :: (l ++ m))) :
    Fresh (hit j :: l) ∧ Fresh (hit h :: m) := by
  apply Fresh.parts
  simp only [Fresh,ends_app,ends_cons,Cell.draw,graph_and,support_fork] at *
  convert u using 1
  ac_rfl

lemma Fresh.closeTensor (u : Fresh ((hit j :: l) ++ (hit h :: m))) :
    Fresh ([hit (Perm.andVal j h)] ++ (l ++ m)) := by
  rw [List.singleton_append]
  simp only [Fresh,ends_app,ends_cons,Cell.draw,graph_and,support_fork] at *
  convert u using 1
  ac_rfl

lemma fresh_sum (a : AddCell x y z) : Fresh (z::l) ↔ Fresh (x::y::l) := by
  simp only [Fresh,ends_cons,a.draw,support_merge,add_assoc]

lemma Fresh.drop (q : Prune x l p) (h : Fresh (l ++ m)) : Fresh (p ++ m) := by
  rw [Fresh,ends_app,Slices.ends_eq q]
  rw [Fresh,ends_app] at h
  exact Multiset.nodup_of_le (add_le_add (Multiset.filter_le _ _) le_rfl) h

lemma fold_bag (a : Fold l m k) : ends k = ends l + ends m := by
  induction a with
  | nil => simp [ends,live,bag]
  | cons e _ ih =>
    simp only [ends_cons,e.draw,support_merge,ih]
    ac_rfl

lemma zip_bag (a : Steps (.zip l d e) (.val p k)) :
    ends (p ++ k) = ends (l ++ d ++ e) := by
  obtain ⟨rfl,s⟩ := (show Reads (.zip l d e) p k from steps_back a ⟨rfl,rfl⟩)
  rw [ends_app,ends_app,ends_app,fold_bag s,add_assoc]

lemma fresh_collect (u : Fresh ((q ++ b) ++ (p ++ a ++ c))) (r : Bool) :
    Fresh (joinOrder r p q ++ (if r then b else a) ++ (if r then a else b) ++ c) := by
  cases r <;> simp only [Fresh,joinOrder,ends_app,Bool.false_eq_true,↓reduceIte] at * <;>
    convert u using 1 <;> ac_rfl

end PWS.LKStar.Units.Structural.Elementary
