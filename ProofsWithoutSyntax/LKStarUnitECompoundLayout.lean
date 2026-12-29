import ProofsWithoutSyntax.LKStarUnitECompoundCommute

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Compound

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val NetAt)

/-! ## Laying the slots out on the actual target addresses -/

open Cell
variable {Γ : ASeq} {N M : NetAt ℕ} {zs ws : List Addr} {l m : Rows} {z : Addr}

def FitsAt (Γ : ASeq) (zs : List Addr) (l : Rows) := zs.map Γ = (ctx l).map some

structure Layout (zs : List Addr) (l : Rows) (N : NetAt ℕ) : Prop where
  slots : zs.map N = l.map Cell.val
  off : ∀ z, z ∉ zs → N z = none

def Sub (N : NetAt ℕ) (Γ : ASeq) :=
  ∀ ⦃z a⦄, N z = some a → Γ z = some a.1

lemma FitsAt.length (h : FitsAt Γ zs l) : zs.length = l.length := by
  simpa [ctx] using congrArg List.length h

lemma FitsAt.app (h : FitsAt Γ zs l) (k : FitsAt Γ ws m) : FitsAt Γ (zs ++ ws) (l ++ m) :=
  by simp only [FitsAt,List.map_append,ctx_app] at *; rw [h,k]

lemma FitsAt.replace (h : FitsAt Γ zs l) (e : ctx m = ctx l) : FitsAt Γ zs m :=
  (by unfold FitsAt; rw [e]; exact h)

lemma Layout.exists (d : zs.Nodup) (h : zs.length = l.length) : ∃ N, Layout zs l N := by
  induction zs generalizing l with
  | nil =>
    cases l with
    | nil => exact ⟨fun _ => none,rfl,fun _ _ => rfl⟩
    | cons => cases h
  | cons z zs ih =>
    cases l with
    | nil => cases h
    | cons x l =>
      obtain ⟨n,d⟩ := List.nodup_cons.mp d
      obtain ⟨N,k⟩ := ih d (Nat.succ.inj h)
      refine ⟨fun a => if a = z then x.val else N a,?_,?_⟩
      · rw [List.map_cons,List.map_cons,ite_eq_left rfl,← k.slots]
        exact congrArg (List.cons _) (List.map_congr_left (fun a m =>
          ite_eq_right (show a ≠ z from fun e => n (e ▸ m))))
      · intro a g
        simp only [List.mem_cons,not_or] at g
        simp [g.1,k.off a g.2]

lemma Layout.unique (h : Layout zs l N) (k : Layout zs l M) : N = M := by
  funext z
  by_cases e : z ∈ zs
  · exact List.map_inj_left.mp (h.slots.trans k.slots.symm) z e
  exact (h.off z e).trans (k.off z e).symm

lemma Layout.sub (h : Layout zs l N) (t : FitsAt Γ zs l) : Sub N Γ := by
  intro z v a
  have m : z ∈ zs := by
    by_contra k; rw [h.off _ k] at a; cases a
  have e := h.slots
  clear h
  induction zs generalizing l with
  | nil => cases m
  | cons y zs ih =>
    cases l with
    | nil => cases e
    | cons x l =>
      obtain ⟨g,r⟩ := List.cons.inj e
      obtain ⟨b,c⟩ := List.cons.inj t
      rcases List.mem_cons.mp m with rfl|m
      · rw [a] at g
        cases x with
        | gap => cases g
        | hit => cases g; exact b
      exact ih c m r

lemma layout_of_sub (e : Enumerates Γ zs) (h : Sub N Γ) :
    ∃ l, FitsAt Γ zs l ∧ Layout zs l N := by
  let atZ (z : Addr) : Slot := match N z with
    | none => gap ((Γ z).getD (.lit 0 false))
    | some a => hit a
  refine ⟨zs.map atZ,?_,?_,?_⟩
  · simp only [FitsAt,ctx,List.map_map]
    apply List.map_congr_left
    intro z m
    obtain ⟨A,g⟩ := Option.ne_none_iff_exists'.mp ((e.2 _).mp m)
    cases b : N z with
    | none => simp [atZ,b,g,Cell.ty]
    | some v => simpa [atZ,b,Cell.ty] using h b
  · rw [List.map_map]
    apply List.map_congr_left
    intro z _
    cases b : N z <;> simp [atZ,b,Cell.val]
  intro z m
  cases b : N z with
  | none => rfl
  | some v => exact (m ((e.2 z).mpr (by rw [h b]; simp))).elim

def active (N : NetAt ℕ) (zs : List Addr) := zs.filter fun z => (N z).isSome

lemma Layout.active_enum (h : Layout zs l N) (d : zs.Nodup) : Enumerates N (active N zs) := by
  refine ⟨d.filter _,fun z => ?_⟩
  simp only [active,List.mem_filter,Option.isSome_iff_ne_none]
  exact and_iff_right_of_imp fun m => by by_contra k; exact m (h.off z k)

lemma Layout.active_live (h : Layout zs l N) : (active N zs).filterMap N = live l := by
  have eq : (active N zs).filterMap N = zs.filterMap N := by
    clear h
    induction zs with
    | nil => rfl
    | cons z zs ih =>
      unfold active at *
      cases b : N z <;> simp [b,ih]
  rw [eq]
  have r := congrArg (List.filterMap id) h.slots
  simpa [live,List.filterMap_map,Function.comp_def] using r

theorem Layout.sound (d : Layout zs l N) (n : zs.Nodup) {name : ℕ → Option ℕ}
    (r : Ready name N) : Sound l := by
  have e := d.active_enum n
  have a := d.active_live
  constructor
  · rw [← a]; exact ⟨name,r.raw e⟩
  · rw [← a]
    obtain ⟨z,b⟩ := r.ne
    obtain ⟨v,h⟩ := Option.ne_none_iff_exists'.mp b
    exact List.ne_nil_of_mem (List.mem_filterMap.mpr ⟨z,(e.2 z).mpr b,h⟩)

lemma Layout.incomp (d : Layout zs l N) (t : FitsAt Γ zs l)
    (hi : Perm.Incomp Γ) : Perm.Incomp N := by
  have sub {z} (a : N z ≠ none) : Γ z ≠ none := by
    obtain ⟨v,h⟩ := Option.ne_none_iff_exists'.mp a
    rw [d.sub t h]; simp
  exact fun _ _ a b => hi _ _ (sub a) (sub b)

theorem Layout.ready (d : Layout zs l N) (n : zs.Nodup) (i : Perm.Incomp N)
    (s : Sound l) : ∃ name, Ready name N := by
  have e := d.active_enum n
  obtain ⟨len,lay⟩ := e.pack_eq
  have b := s.build
  have nd := s.nd
  unfold ends at nd
  rw [← d.active_live] at b nd
  obtain ⟨p,f,h⟩ := b
  have inj := injective_of_bag p f (by rw [h,vals_pack]; exact nd)
  have nice := e.nice i
  let t := Perm.toPT p (active N zs)
  let g := f ∘ (Perm.toPTWire p (active N zs))
  have a : Perm.annotate t g = N := by
    rw [show Perm.annotate t g = _ from Perm.annotate_toPT p len nice f,h,lay]
  have c : t.concl = targetOf N := by
    funext z; rw [← Perm.fst_annotate t g,a]; rfl
  exact ready_iff.mpr ⟨t,g,⟨Perm.wf_toPT p len nice,c,target_incomp i⟩,
    inj.comp (Perm.toPTWire _ _).injective,a⟩

end PWS.LKStar.Units.Structural.Compound
