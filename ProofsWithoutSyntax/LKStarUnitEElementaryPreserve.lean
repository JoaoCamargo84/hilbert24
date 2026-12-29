import ProofsWithoutSyntax.LKStarUnitEElementaryTyping

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Elementary

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val)
open PWS.LKStar.Units.Structural.Compound Cell

@[simp] lemma marked_false {A : Formula} {x : Slot} {w : Marks} :
    Marked A ((x,false)::w) ↔ Marked A w := by simp [Marked]

@[simp] lemma marked_true {A : Formula} {x : Slot} {w : Marks} :
    Marked A ((x,true)::w) ↔ x.ty = A ∧ Marked A w := by simp [Marked]

@[simp] lemma marked_app {A : Formula} {w t : Marks} :
    Marked A (w ++ t) ↔ Marked A w ∧ Marked A t := by
  simp [Marked,or_imp,forall_and]

variable {L D : Seq} {a b : Panel}

lemma Typed.zip_at {l m p : Rows} (h : ctx p = L)
    (g : ctx l = D) (d : ctx m = D) : Typed (.zip p l m) L D :=
  h ▸ g ▸ Typed.zip (g.trans d.symm)

theorem Redex.typed (h : Redex a b) (k : Typed a L D) : Typed b L D := by
  cases h with
  | eraseL => cases k; exact Typed.ret rfl (ctx_blanks _)
  | eraseR => cases k; exact Typed.ret (ctx_blanks _) rfl
  | left => cases k with | cut h => exact typed_start h _ _ _
  | right => cases k with | cut h => exact .one (typed_start (turn h) _ _ _) .swap
  | swap => cases k.link; exact .val
  | one | ax => cases k; exact Typed.ret rfl (ctx_blanks _)
  | plugL eq | plugR eq =>
    subst_vars
    cases k with
    | send g _ => exact Typed.ret (congrArg (fun v => [v]) g) rfl
  | route e =>
    cases k with
    | send g m => exact .one (.send g (fun _ p => m _ (e.mem_iff.mp p))) .route
  | returnRoute r =>
    cases k with
    | one v o => cases o; exact Typed.ret r.spec.2 v.value.2
  | pad => cases k with | send g m => exact .one (.send g (marked_false.mp m)) .pad
  | returnPad => cases k.link; exact .val
  | par =>
    cases k with
    | send g m =>
      rw [stay_false,ctx_cons,par_ty]
      exact .one (.send g (by simpa using m)) .par
  | returnPar =>
    have j := k.link
    simp only [ctx_cons] at j
    cases j
    exact Typed.ret (by simp) rfl
  | add u =>
    cases k with
    | send g m =>
      rw [stay_false,ctx_cons,u.types.2]
      apply Typed.one (Typed.send g (by simpa using m))
      simp only [stay_false,ctx_cons,← u.types.1]
      exact .sum
  | returnAdd u =>
    have j := k.link
    simp only [ctx_cons,← u.types.1] at j
    cases j
    exact Typed.ret (by simp [u.types.2]) rfl
  | split u =>
    cases k with
    | send g m =>
      apply Typed.send g
      simp only [marked_true] at *
      exact ⟨u.types.2.symm.trans m.1,u.types.1.symm.trans (u.types.2.symm.trans m.1),m.2⟩
  | mix =>
    cases k with
    | send g m =>
      rw [stay_app,ctx_app]
      exact .two (.send g (marked_app.mp m).1) (.send g (marked_app.mp m).2) .mix
  | tensor =>
    cases k with
    | send g m =>
      rw [stay_false,ctx_cons,stay_app,ctx_app]
      have w := marked_app.mp (marked_false.mp m)
      exact .two (.send g (marked_false.mpr w.1)) (.send g (marked_false.mpr w.2)) .tensor
  | fire eq =>
    cases k with
    | send g m =>
      rw [stay_true,stay_app,ctx_app]
      have w := marked_app.mp (marked_true.mp m).2
      exact .two (.send g (marked_false.mpr w.1)) (.send g (marked_false.mpr w.2))
        (.fire (g.trans (congrArg dual eq.symm)))
  | combine =>
    cases k with
    | two u v o =>
      cases o
      apply Typed.zip_at <;> simp [u.value.1,u.value.2,v.value.1,v.value.2]
  | rebuild => exact typed_rebuild k.branch
  | join => cases k; exact Typed.ret rfl ctx_app
  | brokenL => cases k; exact .one (.loss (by simp)) .dropL
  | brokenR => cases k; exact .one (.loss (by simp)) .dropR
  | delete =>
    cases k with
    | loss a =>
      apply Typed.loss
      rw [eraseWire,Set.sdiff_eq,Set.compl_inter,compl_compl]
      exact a.union (Set.finite_singleton _)
  | clear _ s => cases k; exact Typed.ret (Slices.types s) rfl
  | dropL => cases k with | one v o => cases o; exact Typed.ret rfl (by rw [ctx_app,v.value.1])
  | dropR => cases k with | one v o => cases o; exact Typed.ret rfl (by rw [ctx_app,v.value.1])
  | weave i j m n =>
    cases k with
    | one v o =>
      cases o with
      | weave e =>
        have a := List.cons.inj v.value.1
        exact Typed.zip_at (by simp [a.1,i,m]) j (n.trans e.symm)
  | firstL => exact (typed_fire k.branch).1
  | firstR => exact (typed_fire k.branch).2
  | second => exact typed_wait k.link
  | «seal» i j v => exact typed_seal i j v k.link
  | again => cases k with | one v o => cases o; rw [← v.value.1,← v.value.2]; exact .zip v.value.2
  | nil => cases k; exact .val
  | merge e =>
    cases k with
    | zip d =>
      rw [ctx_cons,ctx_cons] at d
      rw [ctx_cons,← e.types.2]
      exact .one (.zip (List.cons.inj d).2) .push
  | push => cases k.link; exact .val

theorem Tick.typed (h : Tick a b) (k : Typed a L D) : Typed b L D := by
  induction h generalizing L D with
  | root h => exact h.typed k
  | one _ ih => cases k with | one v o => exact .one (ih v) o
  | left _ ih => cases k with | two u v o => exact .two (ih u) v o
  | right _ ih => cases k with | two u v o => exact .two u (ih v) o

end PWS.LKStar.Units.Structural.Elementary
