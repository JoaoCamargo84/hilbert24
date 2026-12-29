import ProofsWithoutSyntax.LKStarUnitEGentzenInk
import ProofsWithoutSyntax.LKStarUnitEGentzenBalance

/-! Full-LK validity of any restriction of an exposed proof can be
checked occurrence by occurrence on the annotated sequent. -/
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
open Elementary (Fresh)
open PWS.LKStar.Units.Structural.Perm (Nice)

variable {p : Code} {l m : Rows} {x : Slot} {zs : List Addr} {K : Set ℕ}

lemma paired_map {α β γ : Type} {f : Addr → α} {g : Addr → β}
    {u : γ → α} {v : γ → β} {r : List γ}
    (h : zs.map f = r.map u) (k : zs.map g = r.map v) :
    zs.map (fun z => (f z,g z)) = r.map (fun x => (u x,v x)) := by
  induction zs generalizing r with
  | nil => cases r <;> first | rfl | cases h
  | cons z zs ih =>
    cases r with
    | nil => cases h
    | cons a r =>
      obtain ⟨b,c⟩ := List.cons.inj h
      obtain ⟨d,e⟩ := List.cons.inj k
      rw [List.map_cons,List.map_cons,b,d,ih c e]

lemma each_ink (d : zs.Nodup) (e : zs.length = l.length)
    (P : Formula → Graph ℕ → Prop) :
    Weak.Each (table zs (ctx l)) (ink zs l) (fun _ => P) ↔ ∀ x ∈ l, P x.ty x.draw := by
  have c := table_list (l:=ctx l) d (by simp [e])
  have t := table_list (l:=l.map Cell.draw) d (by simp [e])
  rw [ctx,List.map_map] at c
  rw [List.map_map] at t
  have u := paired_map c t
  constructor
  · intro a x m
    have b := List.mem_map_of_mem (f:=fun x : Slot => (some x.ty,some x.draw)) m
    change (some x.ty,some x.draw) ∈ _ at b
    rw [← show _ = l.map (fun x : Slot => (some x.ty,some x.draw)) from u] at b
    obtain ⟨z,_,k⟩ := List.mem_map.mp b
    exact a (z:=z) (Prod.mk.inj k)
  · intro a z A g s
    have m := (table_enum d (l:=ctx l) (by simp [e])).2 z |>.mpr (by rw [s.1]; simp)
    have b := List.mem_map_of_mem (f:=fun z => (table zs (ctx l) z,ink zs l z)) m
    change (table zs (ctx l) z,ink zs l z) ∈ _ at b
    rw [s.1,s.2,show zs.map (fun z => (table zs (ctx l) z,ink zs l z)) = _ from u] at b
    obtain ⟨x,m,k⟩ := List.mem_map.mp b
    change (some x.ty,some x.draw) = (some A,some g) at k
    simp only [Prod.mk.injEq,Option.some.injEq] at k
    exact k.1 ▸ k.2 ▸ a x m

theorem typed_row (s : Sound l) :
    ∃ name : ℕ → Option ℕ, ∀ x ∈ l, Weak.Typed name x.ty x.draw := by
  obtain ⟨p,h⟩ := factor_code s.factor
  have n := Perm.nice_roots l.length
  have e := Perm.roots_length l.length
  obtain ⟨f,a,d⟩ := h.draws s.nd n e
  have k := h.free.proves n (e.trans (ctx_len _).symm)
  have u := Weak.Full.typed_any k.good a
  rw [k.2.1,d] at u
  exact ⟨_,(each_ink n.nodup e _).mp u⟩

theorem Paint.accurate (h : Paint p l) (d : Fresh l) : ∀ x ∈ l, Accurate x := by
  induction h with
  | one i =>
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff]
    exact ⟨Accurate.truth i,fun _ => trivial⟩
  | ax a i =>
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff]
    exact ⟨Accurate.atom a i false,Accurate.atom a i true,fun _ => trivial⟩
  | @ex s _ l _ ih =>
    intro x m
    exact ih (d.perm (s.perm l).symm) _ ((s.perm l).mem_iff.mpr m)
  | wk A _ ih => exact List.forall_mem_cons.mpr ⟨.gap _,ih d⟩
  | @par p x y l h ih =>
    have t : Fresh (x::y::l) := by rw [Fresh,← par_ends]; exact d
    obtain ⟨_,k⟩ := typed_row (h.sound t)
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp k
    obtain ⟨u,v⟩ := List.forall_mem_cons.mp (ih t)
    obtain ⟨w,g⟩ := List.forall_mem_cons.mp v
    exact List.forall_mem_cons.mpr ⟨u.par w a (List.forall_mem_cons.mp b).1
      (d.simple _ (by simp)),g⟩
  | @ctr p x y z l c h ih =>
    have t := (Elementary.fresh_sum c).mp d
    obtain ⟨_,k⟩ := typed_row (h.sound t)
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp k
    obtain ⟨u,v⟩ := List.forall_mem_cons.mp (ih t)
    obtain ⟨w,g⟩ := List.forall_mem_cons.mp v
    exact List.forall_mem_cons.mpr ⟨u.add w c a (List.forall_mem_cons.mp b).1
      (d.simple _ (by simp)),g⟩
  | @tensor p q a b l m h k i j =>
    obtain ⟨u,v⟩ := d.openTensor
    obtain ⟨x,s⟩ := List.forall_mem_cons.mp (i u)
    obtain ⟨y,t⟩ := List.forall_mem_cons.mp (j v)
    obtain ⟨_,f⟩ := typed_row ((h.sound u).mix (k.sound v) (FreshSplit (tensor_fresh d)))
    refine List.forall_mem_cons.mpr ⟨x.tensor y (f (hit a) (by simp)) (f (hit b) (by simp))
      (d.simple (hit (Perm.andVal a b)) (by simp)),?_⟩
    exact List.forall_mem_append.mpr ⟨s,t⟩
  | mix _ _ i j => exact List.forall_mem_append.mpr ⟨i d.parts.1,j d.parts.2⟩

theorem accurate_row (s : Sound l) : ∀ x ∈ l, Accurate x :=
  (factor_code s.factor).choose_spec.accurate s.nd

lemma allowed_ink (s : Sound l) (d : zs.Nodup) (e : zs.length = l.length) :
    Weak.Allowed (table zs (ctx l)) (ink zs l) ∅ K ↔ ∀ x ∈ l, Balanced K x := by
  have u := each_ink d e (fun A g => Weak.Skew A (keep K g))
  simp only [Weak.Allowed,Weak.Each,Set.notMem_empty,not_false_eq_true,implies_true,and_true] at u ⊢
  rw [u]
  exact forall_congr' fun x => forall_congr' (fun m => accurate_row s x m K)

lemma ink_univ (s : Sound l) (d : zs.Nodup) (e : zs.length = l.length) :
    Weak.Hub (table zs (ctx l)) (ink zs l) ∅ = Set.univ :=
  Set.eq_univ_of_univ_subset (((allowed_ink s d e).mpr fun x _ => balanced_all x).subset_hub)

end PWS.LKStar.Units.Structural.Gentzen
