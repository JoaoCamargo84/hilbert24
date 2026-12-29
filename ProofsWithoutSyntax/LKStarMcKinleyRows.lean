import ProofsWithoutSyntax.LKStarMcKinleyNames

/-!
# Two presentations of one proof

Two correct presentations of one Annals proof have the same trees up to the names of the
wires, also when they list the roots in different orders.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.McKinley

open PWS.LKStar.Formula PWS.LKStar.Graph
open PWS.LKStar.Image hiding ends Rows hit blanks
open PWS.LKStar.Compound
open Perm (Val Addr ASeq NetAt)
open Cell

variable {Γ : ASeq} {X : Annals Γ} {zs zs' : List Addr} {l l' : Rows} {i : Addr}

lemma tree_rename_self (A : Formula) (t : Tree ℕ A) : Tree.rename id A t = t := by
  induction A with
  | lit => exact Hughes.terms_ext (Multiset.map_id _)
  | conj A B i j =>
    exact Hughes.terms_ext ((Multiset.map_congr rfl fun w _ => Prod.ext (i w.1) (j w.2)).trans
      (Multiset.map_id _))
  | disj A B i j =>
    cases t with
    | left s => exact congrArg OrTree.left (i s)
    | right s => exact congrArg OrTree.right (j s)
    | both s u => exact congrArg₂ OrTree.both (i s) (j u)

lemma rename_self (x : Slot) : x.rename id = x := by
  cases x with
  | gap => rfl
  | hit v => exact congrArg hit (congrArg (Sigma.mk v.1) (tree_rename_self v.1 v.2))

/-- A presentation as a function of the addresses. -/
lemma view_look (v : View X zs l) : ∃ look : Addr → Slot, l = zs.map look ∧
    ∀ zs' : List Addr, zs'.Nodup → (∀ z, z ∈ zs' ↔ z ∈ zs) → View X zs' (zs'.map look) := by
  obtain ⟨t,N,d,p⟩ := v
  let look : Addr → Slot := fun z => match N z with
    | some v => hit v
    | none => gap ((Γ z).getD (lit 0 true))
  have val (z) : (look z).val = N z := by
    change Cell.val (match N z with | some v => hit v | none => gap _) = N z
    cases N z <;> rfl
  have one : ∀ (zs : List Addr) (l : Rows), zs.map Γ = (Compound.ctx l).map some →
      zs.map N = l.map Cell.val → l = zs.map look ∧ ∀ z ∈ zs, Γ z = some (look z).ty := by
    intro zs
    induction zs with
    | nil =>
      intro l a _
      cases l <;> [exact ⟨rfl,fun _ m => nomatch m⟩; cases a]
    | cons z zs ih =>
      intro l a b
      cases l with
      | nil => cases a
      | cons x l =>
        obtain ⟨a₁,a₂⟩ := List.cons.inj a
        obtain ⟨b₁,b₂⟩ := List.cons.inj b
        obtain ⟨e,k⟩ := ih l a₂ b₂
        have q : x = look z := by
          change x = match N z with | some v => hit v | none => gap _
          cases x with
          | hit v => rw [b₁]; rfl
          | gap A => rw [b₁,a₁]; rfl
        exact ⟨congrArg₂ List.cons q e,List.forall_mem_cons.mpr ⟨by rw [a₁,← q],k⟩⟩
  obtain ⟨e,k⟩ := one zs l t d.slots
  refine ⟨look,e,fun zs' n h => ⟨?_,N,⟨?_,fun z m => d.off z fun a => m ((h z).mpr a)⟩,p⟩⟩
  · change zs'.map Γ = _
    rw [Compound.ctx,List.map_map,List.map_map]
    exact List.map_congr_left fun z m => k z ((h z).mp m)
  · rw [List.map_map]
    exact List.map_congr_left fun z _ => (val z).symm

/-- The rows of any presentation are renamed rows of a given one. -/
theorem rows_match (hi : Perm.Incomp Γ) (e : Enumerates Γ zs) (e' : Enumerates Γ zs')
    (v : View X zs l) (v' : View X zs' l') (s : Sound l) (s' : Sound l') :
    ∃ (g : ℕ → ℕ) (look : Addr → Slot), l = zs.map look ∧
      l' = zs'.map fun z => (look z).rename g := by
  obtain ⟨look,rfl,go⟩ := view_look v
  have same (z) : z ∈ zs' ↔ z ∈ zs := (e'.2 z).trans (e.2 z).symm
  have w := go zs' e'.1 same
  have p : zs.Perm zs' := (List.perm_ext_iff_of_nodup e.1 e'.1).mpr fun z => (same z).symm
  obtain ⟨φ,ψ,hφ,-,h⟩ := view_names v' w hi e' s' (s.perm (p.map look))
  refine ⟨Function.invFun φ ∘ ψ,look,rfl,?_⟩
  have k := congrArg (tag (Function.invFun φ)) h
  unfold tag at k
  rw [List.map_map,List.map_map,List.map_map] at k
  have a : (rename (Function.invFun φ) ∘ rename φ : Slot → Slot) = id := by
    funext x
    rw [Function.comp_apply,rename_twice,Function.invFun_comp hφ]
    exact rename_self x
  rw [a,List.map_id] at k
  rw [k]
  exact List.map_congr_left fun z _ => rename_twice _ _ _

/-- Every row occurs in every presentation. -/
theorem row_occurs (hi : Perm.Incomp Γ) (e : Enumerates Γ zs) (e' : Enumerates Γ zs')
    (v : View X zs l) (v' : View X zs' l') (s : Sound l) (s' : Sound l') :
    ∃ g : ℕ → ℕ, ∀ d ∈ l, d.rename g ∈ l' := by
  obtain ⟨g,look,rfl,rfl⟩ := rows_match hi e e' v v' s s'
  refine ⟨g,fun d k => ?_⟩
  obtain ⟨z,k₁,rfl⟩ := List.mem_map.mp k
  exact List.mem_map.mpr ⟨z,(e'.2 z).mpr ((e.2 z).mp k₁),rfl⟩

/-- The same with a distinguished first root. -/
theorem heads_match {x x' : Slot} (hi : Perm.Incomp Γ) (e : Enumerates Γ (i :: zs))
    (e' : Enumerates Γ (i :: zs')) (v : View X (i :: zs) (x :: l)) (v' : View X (i :: zs') (x' :: l'))
    (s : Sound (x :: l)) (s' : Sound (x' :: l')) : ∃ g : ℕ → ℕ, x' = x.rename g ∧
      (∀ c ∈ l', ∃ d ∈ l, c = d.rename g) ∧ ∀ d ∈ l, d.rename g ∈ l' := by
  obtain ⟨g,look,h,h'⟩ := rows_match hi e e' v v' s s'
  obtain ⟨rfl,rfl⟩ := List.cons.inj h
  obtain ⟨rfl,rfl⟩ := List.cons.inj h'
  have m (z) : z ∈ zs ↔ z ∈ zs' := by
    have a := (List.nodup_cons.mp e.1).1
    have b := (List.nodup_cons.mp e'.1).1
    have k := (e.2 z).trans (e'.2 z).symm
    simp only [List.mem_cons] at k
    grind
  refine ⟨g,rfl,fun c k => ?_,fun d k => ?_⟩
  · obtain ⟨z,k₁,rfl⟩ := List.mem_map.mp k
    exact ⟨_,List.mem_map_of_mem ((m z).mpr k₁),rfl⟩
  · obtain ⟨z,k₁,rfl⟩ := List.mem_map.mp k
    exact List.mem_map.mpr ⟨z,(m z).mp k₁,rfl⟩

end PWS.LKStar.McKinley
