import ProofsWithoutSyntax.LKStarUnitEElementaryPairs

/-! # Opening a correct row

Contraction, mix and tensor can be undone on correct rows. For the two
rules with two premises both parts must be closed under wires, and a
part with no hit is not a correct row. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Stepwise

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Image (Annals JoinOK UnitOK Signing)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Compound Cell
open PWS.LKStar.Units.Structural.Perm (Val andVal)
open PWS.LKStar.Units.Structural.Elementary (Paired)

variable {x y z : Slot} {l m : Rows} {v w : Val ℕ}

/-- The two copies of a contraction, before they are merged. -/
theorem sound_split (h : Sound (z::l)) (a : AddCell x y z) : Sound (x::y::l) := by
  cases a with
  | left y => exact ⟨h.raw,h.ne⟩
  | right x => cases x <;> exact ⟨h.raw,h.ne⟩
  | plus A s t =>
    obtain ⟨n,r⟩ := h.raw
    let u : Val ℕ := ⟨A,s⟩
    let v : Val ℕ := ⟨A,t⟩
    let w : Val ℕ := ⟨A,Atomic.glue A s t⟩
    have eq : graph w = merge (graph u) (graph v) := Atomic.extract_glue _ _ _
    change Raw n (w :: live l) at r
    change Sound (hit u :: hit v :: l)
    refine ⟨⟨n,r.same ?_ ?_ ?_⟩,by simp⟩
    · have p : w.toks = u.toks + v.toks := by
        change (graph w).support = _
        rw [eq,support_merge]; rfl
      simp [p,add_assoc]
    · rw [live_hit,live_hit,List.forall_mem_cons,List.forall_mem_cons]
      refine ⟨?_,?_,r.tail⟩
      · intro b f m
        exact r.head b f (by rw [eq]; exact Multiset.mem_add.mpr (.inl m))
      · intro b f m
        exact r.head b f (by rw [eq]; exact Multiset.mem_add.mpr (.inr m))
    · intro i j
      rw [live_hit,live_hit,link_cons,link_cons,link_cons,eq,linked_merge,or_assoc]

/-- A wire with a name ends over a literal leaf, so a row closed under wires is closed
under the partners of the named tokens. -/
lemma closed_names {name : ℕ → Option ℕ} (p : Paired l) (h : ∀ v ∈ live l, Labelled name v) :
    Wide.Paired name (live l) := by
  intro u m n
  have mem : ∀ k : List (Val ℕ), u ∈ bag k → ∃ v ∈ k, u ∈ v.toks := by
    intro k
    induction k with
    | nil => intro h; exact (Multiset.notMem_zero _ h).elim
    | cons v k i =>
      intro h
      rcases Multiset.mem_add.mp (bag_cons v k ▸ h) with h|h
      · exact ⟨v,List.mem_cons_self,h⟩
      · obtain ⟨w,a,b⟩ := i h
        exact ⟨w,List.mem_cons_of_mem _ a,b⟩
  obtain ⟨v,hv,a⟩ := mem _ m
  obtain ⟨⟨u,s⟩,b,rfl⟩ := Multiset.mem_map.mp a
  obtain ⟨w,rfl,_⟩ := sorted b
  have lab : (FG v.1).label w ≠ .one := by
    rw [h v hv u w b]
    obtain ⟨k,e⟩ := Option.isSome_iff_exists.mp n
    rcases u with ⟨i,_|_⟩ <;> simp [unitLabel,show name i = some k from e]
  obtain ⟨x,hx,e⟩ := List.mem_filterMap.mp hv
  cases x with
  | gap => cases e
  | hit y =>
    cases e
    exact p _ hx u.1 (Elementary.lits_iff.mpr ⟨u.2,w,lab,b⟩) _

/-- The right part of a split whose left part is closed under wires. -/
theorem sound_right (h : Sound (l ++ m)) (p : Paired l) (n : live m ≠ []) : Sound m := by
  obtain ⟨name,r⟩ := h.raw
  rw [live_app] at r
  exact ⟨⟨name,r.mixTail (closed_names p fun v m => r.labels v (List.mem_append_left _ m))⟩,n⟩

theorem sound_left (h : Sound (l ++ m)) (p : Paired m) (n : live l ≠ []) : Sound l :=
  sound_right (h.perm List.perm_append_comm) p n

/-- The two premises at a tensor. -/
theorem sound_tensor (h : Sound (hit (andVal v w)::(l ++ m)))
    (p : Paired (hit v::l)) (q : Paired (hit w::m)) :
    Sound (hit v::l) ∧ Sound (hit w::m) := by
  obtain ⟨name,r⟩ := h.raw
  rw [live_hit,live_app] at r
  have hv := r.head.and_left
  have hw := r.head.and_right
  obtain ⟨a,b⟩ := r.cut
    (closed_names p fun _ m => (List.mem_cons.mp m).elim (fun e => e ▸ hv) fun m =>
      r.labels _ (List.mem_cons_of_mem _ (List.mem_append_left _ m)))
    (closed_names q fun _ m => (List.mem_cons.mp m).elim (fun e => e ▸ hw) fun m =>
      r.labels _ (List.mem_cons_of_mem _ (List.mem_append_right _ m)))
  exact ⟨⟨⟨name,a⟩,by simp⟩,⟨⟨name,b⟩,by simp⟩⟩

end PWS.LKStar.Units.Structural.Stepwise
