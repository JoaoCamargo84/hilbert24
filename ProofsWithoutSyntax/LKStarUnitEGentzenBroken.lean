import ProofsWithoutSyntax.LKStarUnitEGentzenAway

/-! Greatest surviving set at a failed full-LK tensor, including
independent live pairs in both contexts. -/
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

variable {x y z : Slot} {l m k : Rows} {K : Set ℕ} {u : Addr} {zs : List Addr}

lemma allowed_cons {A : Formula} {g : Graph ℕ} (d : u ∉ zs) :
    Weak.Allowed (table (u::zs) (A :: ctx l))
      (table (u::zs) (g :: l.map Cell.draw)) ∅ K ↔
    Weak.Skew A (keep K g) ∧ Weak.Allowed (table zs (ctx l)) (ink zs l) ∅ K := by
  constructor
  · intro h
    refine ⟨(h (z:=u) (A:=A) (g:=g) ⟨by simp [table],by simp [table]⟩).1,?_⟩
    intro w B r s
    have e : w ≠ u := by
      rintro rfl
      cases (table_none _ d).symm.trans s.1
    exact h ⟨(ite_eq_right e).trans s.1,(ite_eq_right e).trans s.2⟩
  · rintro ⟨a,b⟩ w B r ⟨c,e⟩
    by_cases n : w = u
    · simp only [table,n,ite_true,Option.some.injEq] at c e
      subst B r
      exact ⟨a,fun _ => Set.notMem_empty _⟩
    · exact b ⟨by simpa only [table,ite_eq_right n] using c,
        by simpa only [table,ink,ite_eq_right n] using e⟩

lemma inactive_gap (e : x.val = none) : ¬ touches K x.draw := by
  cases x with
  | hit => cases e
  | gap => rw [touches,Cell.draw,keep_empty]; exact inactive_empty

lemma touch_empty (h : Sound (x::l)) (e : ¬ touches K x.draw) :
    keep K x.draw = Graph.empty := by
  obtain ⟨_,a⟩ := typed_row h
  exact ((a x (by simp)).keep K).inactive e

lemma broken_skew (h : Sound (x::l)) (g : Sound (y::m))
    (d : Disjoint (ends (x::l)) (ends (y::m))) (a : x.val = none ∨ y.val = none) :
    Weak.Skew (conj x.ty y.ty) (keep K (fork true x.draw y.draw)) ↔
      ¬ touches K x.draw ∧ ¬ touches K y.draw := by
  obtain ⟨_,b⟩ := typed_row (h.mix g d)
  have n := (h.mix g d).nd
  have nd : (fork true x.draw y.draw).support.Nodup := by
    rw [support_fork,Multiset.nodup_add]
    rw [ends_app,ends_cons,ends_cons,Multiset.nodup_add] at n
    exact ⟨(Multiset.nodup_add.mp n.1).1,(Multiset.nodup_add.mp n.2.1).1,
      Multiset.disjoint_left.mpr fun u v => Multiset.disjoint_left.mp n.2.2
        (Multiset.mem_add.mpr (.inl u)) (Multiset.mem_add.mpr (.inl v))⟩
  constructor
  · intro w
    have t : touches K x.draw ↔ touches K y.draw :=
      ((Weak.pass_and (S:=∅) (x:=[]) (b x (by simp)) (b y (by simp)) nd).mp
        ⟨w,fun _ => Set.notMem_empty _⟩).2.2
    rcases a with a|a
    · exact ⟨inactive_gap a,fun w => inactive_gap a (t.mpr w)⟩
    · exact ⟨fun w => inactive_gap a (t.mp w),inactive_gap a⟩
  · rintro ⟨a,b⟩
    rw [keep_fork,touch_empty h a,touch_empty g b]
    exact empty_lifts

def broken (x y : Slot) (l m : Rows) (u : Addr) (zs : List Addr) :=
  table (u::zs) (fork true x.draw y.draw :: (l ++ m).map Cell.draw)

lemma broken_allowed (h : Sound (x::l)) (g : Sound (y::m))
    (d : Disjoint (ends (x::l)) (ends (y::m))) (a : x.val = none ∨ y.val = none)
    (n : (u::zs).Nodup) (e : zs.length = (l ++ m).length) :
    Weak.Allowed (table (u::zs) (conj x.ty y.ty :: ctx (l ++ m)))
      (broken x y l m u zs) ∅ K ↔ BothAway x l y m K := by
  obtain ⟨b,c⟩ := List.nodup_cons.mp n
  rw [broken,allowed_cons b,broken_skew h g d a]
  have t := each_ink c e (fun A r => Weak.Skew A (keep K r))
  simp only [Weak.Allowed,Weak.Each,Set.notMem_empty,not_false_eq_true,implies_true,and_true]
  unfold Weak.Each at t
  rw [t,List.forall_mem_append]
  have f : (∀ v ∈ l, Weak.Skew v.ty (keep K v.draw)) ↔ ∀ v ∈ l, Balanced K v :=
    forall_congr' fun v => forall_congr' fun b => accurate_row h v (List.mem_cons_of_mem x b) K
  have j : (∀ v ∈ m, Weak.Skew v.ty (keep K v.draw)) ↔ ∀ v ∈ m, Balanced K v :=
    forall_congr' fun v => forall_congr' fun b => accurate_row g v (List.mem_cons_of_mem y b) K
  rw [f,j,BothAway,ClosedAway,ClosedAway]
  tauto

theorem Lost.hub (v : Lost x l y m k K) (h : Sound (x::l)) (g : Sound (y::m))
    (d : Disjoint (ends (x::l)) (ends (y::m)))
    (n : (u::zs).Nodup) (e : zs.length = (l ++ m).length) :
    Weak.Hub (table (u::zs) (conj x.ty y.ty :: ctx (l ++ m))) (broken x y l m u zs) ∅ = K := by
  have t := fun J => broken_allowed (K:=J) h g d v.gap n e
  exact Set.Subset.antisymm (v.greatest _ ((t _).mp (Weak.hub_allowed _ _ _)))
    (((t K).mpr v.closed).subset_hub)

theorem Lost.cut (v : Lost x l y m k K) (h : Sound (x::l)) (g : Sound (y::m))
    (u : Addr) (zs : List Addr) :
    Weak.cut (broken x y l m u zs) K = ink (u::zs) (Cell.gap (conj x.ty y.ty) :: k) := by
  funext w
  rw [Weak.cut,broken,← table_map,List.map_cons,v.draw,keep_fork,
    touch_empty h v.closed.1.1,touch_empty g v.closed.2.1]
  rfl

end PWS.LKStar.Units.Structural.Gentzen
