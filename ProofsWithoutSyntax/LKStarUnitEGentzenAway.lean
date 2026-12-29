import ProofsWithoutSyntax.LKStarUnitEGentzenAccurate
import ProofsWithoutSyntax.LKStarUnitEElementaryCoordinates

/-! What survives on the other side of a failed conjunction? A colour
outside that premise belongs to its greatest solution automatically. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Gentzen

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val)
open PWS.LKStar.Units.Structural.Compound Cell
open PWS.LKStar.Units.Structural.Weak.Full (FPT FProves FGood)
open PWS.LKStar.Gentzen (Shuffle)

variable {x y z : Slot} {l m k : Rows} {K : Set ℕ} {w : Token ℕ}

lemma draws_mem (e : x ∈ l) (a : w ∈ x.draw.support) : w ∈ ends l := by
  induction l with
  | nil => cases e
  | cons y l i =>
    rw [ends_cons,Multiset.mem_add]
    rcases List.mem_cons.mp e with rfl|e
    · exact .inl a
    · exact .inr (i e)

/-- Every wire of a proof has its unsigned end, a singleton included. -/
lemma unsigned_end (s : Sound l) (a : w ∈ ends l) : (w.1,false) ∈ ends l := by
  obtain ⟨p,f,e⟩ := s.build
  have eq : vals (annotate p f) = live l := (congrArg vals e).trans (vals_pack _)
  rw [ends,← eq] at a ⊢
  obtain ⟨u,v⟩ := mem_annotate p f (i:=w.1) (s:=w.2) a
  rw [bag_annotate,Multiset.mem_map]
  exact ⟨(u,false),false_token p u,by simp [v]⟩

/-- Two proofs with disjoint ends share no colour. -/
lemma apart_names (s : Sound l) (g : Sound m) (d : Disjoint (ends l) (ends m))
    {u v : Token ℕ} (a : u ∈ ends l) (b : v ∈ ends m) : u.1 ≠ v.1 := fun e =>
  Multiset.disjoint_left.mp d (unsigned_end s a) (e ▸ unsigned_end g b)

lemma outside_survives (s : Sound l) (g : Sound (x::m)) (d : Disjoint (ends l) (ends (x::m)))
    (a : w ∈ ends l) : w.1 ∈ survivor x m := by
  have n (u : Token ℕ) (h : u ∈ ends (x::m)) (c : u.1 ∈ ({w.1} : Set ℕ)) : False :=
    apart_names s g d a h (Set.mem_singleton_iff.mp c).symm
  refine ⟨{w.1},Elementary.settled ?_,rfl⟩
  intro i t
  cases t with
  | port b c => exact n _ (by rw [ends_cons]; exact Multiset.mem_add.mpr (.inl b)) c
  | left e b f c _ =>
    exact n _ (Elementary.need_mem (List.mem_cons_of_mem x e) b (.inl f)) c
  | right e b f c _ =>
    exact n _ (Elementary.need_mem (List.mem_cons_of_mem x e) b (.inr f)) c

lemma unaffected (s : Sound l) (g : Sound (x::m)) (d : Disjoint (ends l) (ends (x::m))) :
    (∀ y ∈ l, Balanced (survivor x m) y) ∧
    (l.map Cell.draw).map (keep (survivor x m)) = l.map Cell.draw := by
  obtain ⟨_,b⟩ := typed_row s
  have c (y) (e : y ∈ l) : keep (survivor x m) y.draw = y.draw :=
    (keep_congr (J:=Set.univ) (K:=survivor x m)
      (fun _ a => iff_of_true (outside_survives s g d (draws_mem e a)) trivial)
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

lemma lost_left {A : Formula} (s : Sound (gap A::l)) (t : Sound (y::m))
    (d : Disjoint (ends (gap A::l)) (ends (y::m))) (q : Prune y m k) :
    Lost (gap A) l y m (l ++ k) (survivor y m) := by
  obtain ⟨a,b⟩ := unaffected (x:=y) (m:=m) s.ungap t d
  have g := survivor_greatest y m
  have h : ¬ touches (survivor y m) (gap A).draw := by
    rw [touches,Cell.draw,keep_empty]; exact inactive_empty
  refine ⟨.inl rfl,⟨⟨h,a⟩,g.1⟩,fun J e => g.2 J e.2,?_⟩
  rw [List.map_append,List.map_append,b,slices_draw q,List.map_append]

lemma lost_right {B : Formula} (t : Sound (x::l)) (s : Sound (gap B::m))
    (d : Disjoint (ends (x::l)) (ends (gap B::m))) (q : Prune x l k) :
    Lost x l (gap B) m (k ++ m) (survivor x l) := by
  obtain ⟨a,b⟩ := unaffected (x:=x) (m:=l) s.ungap t d.symm
  have g := survivor_greatest x l
  have h : ¬ touches (survivor x l) (gap B).draw := by
    rw [touches,Cell.draw,keep_empty]; exact inactive_empty
  refine ⟨.inr rfl,⟨g.1,⟨h,a⟩⟩,fun J e => g.2 J e.1,?_⟩
  rw [List.map_append,List.map_append,b,slices_draw q,List.map_append]

end PWS.LKStar.Units.Structural.Gentzen
