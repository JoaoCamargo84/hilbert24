import ProofsWithoutSyntax.LKStarElementaryPairs

/-! # Opening a correct row

Contraction, mix and tensor can be undone on correct rows. For the two
rules with two premises both parts must be closed under wires, and a
part with no hit is not a correct row. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Stepwise

open PWS.LKStar.Formula Graph
open Image hiding hit blanks ends Paired
open Compound Cell
open Perm (Val andVal)
open Elementary (Paired)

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

/-- The right part of a split whose left part is closed under wires. -/
theorem sound_right (h : Sound (l ++ m)) (p : Paired l) (n : live m ≠ []) : Sound m := by
  obtain ⟨name,r⟩ := h.raw
  rw [live_app] at r
  exact ⟨⟨name,r.mixTail p⟩,n⟩

theorem sound_left (h : Sound (l ++ m)) (p : Paired m) (n : live l ≠ []) : Sound l :=
  sound_right (h.perm List.perm_append_comm) p n

/-- The two premises at a tensor. -/
theorem sound_tensor (h : Sound (hit (andVal v w)::(l ++ m)))
    (p : Paired (hit v::l)) (q : Paired (hit w::m)) :
    Sound (hit v::l) ∧ Sound (hit w::m) := by
  obtain ⟨name,r⟩ := h.raw
  rw [live_hit,live_app] at r
  obtain ⟨a,b⟩ := r.cut p q
  exact ⟨⟨⟨name,a⟩,by simp⟩,⟨⟨name,b⟩,by simp⟩⟩

end PWS.LKStar.Stepwise
