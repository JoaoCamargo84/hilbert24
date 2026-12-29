import ProofsWithoutSyntax.LKStarGentzenAccurate
import ProofsWithoutSyntax.LKStarElementaryCoordinates

/-! What survives on the other side of a failed conjunction? A colour
outside that premise belongs to its greatest solution automatically. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Gentzen

open PWS.LKStar.Formula Graph
open Image hiding hit blanks ends
open Perm (Addr ASeq Val)
open Compound Cell

open Weak.Full (FPT FProves FGood)

variable {x y z : Slot} {l m k : Rows} {K : Set ℕ} {w : Token ℕ}

lemma draws_mem (e : x ∈ l) (a : w ∈ x.draw.support) : w ∈ ends l := by
  induction l with
  | nil => cases e
  | cons y l i =>
    rw [ends_cons,Multiset.mem_add]
    rcases List.mem_cons.mp e with rfl|e
    · exact .inl a
    · exact .inr (i e)

lemma outside_survives (s : Sound l) (d : Disjoint (ends l) (ends (x::m))) (a : w ∈ ends l) :
    w.1 ∈ survivor x m := by
  have n (u : Token ℕ) (h : u ∈ ends (x::m)) (c : u.1 ∈ ({w.1} : Set ℕ)) : False := by
    have k : w.1 = u.1 := (Set.mem_singleton_iff.mp c).symm
    apply Multiset.disjoint_left.mp d _ h
    rcases Elementary.same_index k with rfl|rfl
    · exact a
    · exact s.raw.choose_spec.paired _ a
  refine ⟨{w.1},Elementary.settled ?_,rfl⟩
  intro i t
  cases t with
  | port b c => exact n _ (by rw [ends_cons]; exact Multiset.mem_add.mpr (.inl b)) c
  | left e b f c _ =>
    exact n _ (Elementary.need_mem (List.mem_cons_of_mem x e) b (.inl f)) c
  | right e b f c _ =>
    exact n _ (Elementary.need_mem (List.mem_cons_of_mem x e) b (.inr f)) c

lemma unaffected (s : Sound l) (d : Disjoint (ends l) (ends (x::m))) :
    (∀ y ∈ l, Balanced (survivor x m) y) ∧
    (l.map Cell.draw).map (keep (survivor x m)) = l.map Cell.draw := by
  obtain ⟨_,b⟩ := typed_row s
  have c (y) (e : y ∈ l) : keep (survivor x m) y.draw = y.draw :=
    (keep_congr (J:=Set.univ) (K:=survivor x m)
      (fun _ a => iff_of_true (outside_survives s d (draws_mem e a)) trivial)
      (b y e).closed).trans (keep_all _)
  constructor
  · intro y e
    apply (accurate_row s y e _).mp
    rw [c y e,← keep_all y.draw]
    exact (accurate_row s y e Set.univ).mpr (balanced_all y)
  · rw [List.map_map]
    exact List.map_congr_left c

lemma slices_draw (u : Slices K l m) : (l.map Cell.draw).map (keep K) = m.map Cell.draw := by
  induction u with
  | nil => rfl
  | cons a _ i => simp only [List.map_cons,a.spec.2,i]

def BothAway (x : Slot) (l : Rows) (y : Slot) (m : Rows) (K : Set ℕ) :=
  ClosedAway x l K ∧ ClosedAway y m K

structure Lost (x : Slot) (l : Rows) (y : Slot) (m : Rows) (k : Rows) (K : Set ℕ) : Prop where
  gap : x.val = none ∨ y.val = none
  closed : BothAway x l y m K
  greatest : ∀ J, BothAway x l y m J → J ⊆ K
  draw : ((l ++ m).map Cell.draw).map (keep K) = k.map Cell.draw

lemma lost_left {A : Formula} (s : Sound (gap A::l))
    (d : Disjoint (ends (gap A::l)) (ends (y::m))) (q : Prune y m k) :
    Lost (gap A) l y m (l ++ k) (survivor y m) := by
  obtain ⟨a,b⟩ := unaffected (x:=y) (m:=m) s.ungap d
  have g := survivor_greatest y m
  have h : ¬ touches (survivor y m) (gap A).draw := by
    rw [touches,Cell.draw,keep_empty]; exact inactive_empty
  refine ⟨.inl rfl,⟨⟨h,a⟩,g.1⟩,fun J e => g.2 J e.2,?_⟩
  rw [List.map_append,List.map_append,b,slices_draw q,List.map_append]

lemma lost_right {B : Formula} (s : Sound (gap B::m))
    (d : Disjoint (ends (x::l)) (ends (gap B::m))) (q : Prune x l k) :
    Lost x l (gap B) m (k ++ m) (survivor x l) := by
  obtain ⟨a,b⟩ := unaffected (x:=x) (m:=l) s.ungap d.symm
  have g := survivor_greatest x l
  have h : ¬ touches (survivor x l) (gap B).draw := by
    rw [touches,Cell.draw,keep_empty]; exact inactive_empty
  refine ⟨.inr rfl,⟨g.1,⟨h,a⟩⟩,fun J e => g.2 J e.1,?_⟩
  rw [List.map_append,List.map_append,b,slices_draw q,List.map_append]

end PWS.LKStar.Gentzen
