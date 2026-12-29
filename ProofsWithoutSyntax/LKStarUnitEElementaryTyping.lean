import ProofsWithoutSyntax.LKStarUnitEElementaryRules

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Elementary

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val)
open PWS.LKStar.Units.Structural.Compound Cell

variable {n : ℕ} {x y z u v : Slot} {l m d e p q f k a b c g : Rows}
  {A B : Formula} {s t w : Marks} {i : ℕ} {K : Set ℕ} {r : Bool}
  {L D M E P Q : Seq} {j h : Val ℕ}


lemma Typed.value (t : Typed (.val l m) L M) : ctx l = L ∧ ctx m = M := by
  cases t; exact ⟨rfl,rfl⟩

lemma Typed.link {o} (t : Typed (.one o (.val l m)) L M) : Pins o (ctx l) (ctx m) L M := by
  cases t with
  | one a b => cases a; exact b

lemma Typed.branch {o} (t : Typed (.two o (.val l d) (.val m e)) L M) :
    Fork o (ctx l) (ctx d) (ctx m) (ctx e) L M := by
  cases t with
  | two a b c => cases a; cases b; exact c

lemma Typed.send_inv (t : Typed (.send n A z f w) L D) :
    z.ty = A.dual ∧ Marked A w ∧ ctx (stay w) = L ∧ ctx f = D := by
  cases t with | send g v => exact ⟨g,v,rfl,rfl⟩

lemma Typed.ret (h : ctx l = L) (g : ctx d = D) : Typed (.val l d) L D :=
  h ▸ g ▸ Typed.val

lemma typed_start (h : y.ty = x.ty.dual) (n : ℕ) (l m : Rows) :
    Typed (.send n x.ty y m ((x,true)::quiet l)) (ctx l) (ctx m) := by
  have u : Marked x.ty ((x,true)::quiet l) := by
    intro v b
    rcases List.mem_cons.mp b with r|r
    · exact congrArg Cell.ty (Prod.mk.inj r).1
    · simp [quiet] at r
  simpa using (Typed.send (f:=m) (n:=n) h u)

lemma typed_expose (r : Bool) (n : ℕ) (l m : Rows)
    (a : u.ty = x.ty.dual) (b : v.ty = y.ty.dual)
    (hd : ctx d = ctx f) (he : ctx e = ctx f) :
    Typed (expose r n x l d y m e u v f) (joinOrder r (ctx l) (ctx m)) (ctx d) := by
  apply Typed.one (Typed.cut a)
  rw [ctx_app,ctx_cons,b,← hd]
  exact .wait (ctx_app) (hd.trans he.symm)

lemma typed_collect (i : ctx p = L) (j : ctx q = M) (u : ctx a = D)
    (v : ctx b = D) (h : ctx c = D) :
    Typed (collectCopies r p q a b c) (joinOrder r L M) D := by
  cases r <;> simp only [collectCopies,Bool.false_eq_true,↓reduceIte,joinOrder] <;>
    apply Typed.one (Typed.zip (by simp [u,v])) <;>
    simp only [ctx_app,i,j,u,v,← h] <;> exact .again

lemma typed_wait (h : Pins (.wait r n L D M E y m) (ctx a) (ctx (v::b)) P Q) :
    Typed (.one (.seal r L D M E) (.cut n y m v (a ++ b))) P Q := by
  generalize h₁ : ctx a = u at h
  generalize h₂ : ctx (v::b) = t at h
  cases h with
  | wait f g =>
    rw [ctx_cons] at h₂
    obtain ⟨c,k⟩ := List.cons.inj h₂
    apply Typed.one (Typed.cut c)
    rw [f,ctx_app,h₁,k]
    exact .seal g

lemma typed_seal (i : ctx p = L) (j : ctx q = M) (v : ctx (p ++ a) = L ++ D)
    (h : Pins (.seal r L D M E) (ctx (q ++ b)) (ctx (p ++ a ++ c)) P Q) :
    Typed (collectCopies r p q a b c) P Q := by
  generalize h₁ : ctx (q ++ b) = u at h
  generalize h₂ : ctx (p ++ a ++ c) = t at h
  cases h with
  | «seal» g =>
    rw [ctx_app,j,List.append_cancel_left_eq,← g] at h₁
    rw [ctx_app,v,List.append_cancel_left_eq] at h₂
    rw [ctx_app,i,List.append_cancel_left_eq] at v
    exact typed_collect i j v h₁ h₂

lemma typed_fire (h : Fork (.fire n (Compound.par u v) f) (ctx (x::l)) (ctx d)
    (ctx (y::m)) (ctx e) L D) :
    Typed (expose false n x l d y m e u v f) L D ∧
    Typed (expose true n y m e x l d v u f) L D := by
  generalize h₁ : ctx (x::l) = X at h
  generalize h₂ : ctx (y::m) = Y at h
  generalize hd : ctx d = Z at h
  generalize he : ctx e = W at h
  cases h with
  | fire g =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj h₁
    obtain ⟨rfl,rfl⟩ := List.cons.inj h₂
    rw [par_ty,dual] at g
    obtain ⟨a,b⟩ := disj.inj g
    exact ⟨hd ▸ typed_expose false n l m a b hd he,he ▸ typed_expose true n m l b a he hd⟩

lemma typed_rebuild (h : Fork .tensor (ctx (x::l)) (ctx d) (ctx (y::m)) (ctx e) L D) :
    Typed (.one (.weave (ctx l) (ctx d) (ctx m) (ctx e))
      (.joint (x.rename even) (tag even l ++ tag even d)
        (y.rename odd) (tag odd m ++ tag odd e))) L D := by
  generalize h₁ : ctx (x::l) = X at h
  generalize h₂ : ctx (y::m) = Y at h
  generalize he : ctx e = W at h
  cases h with
  | tensor =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj h₁
    obtain ⟨rfl,rfl⟩ := List.cons.inj h₂
    apply Typed.one Typed.joint
    simp only [ctx_app,ctx_tag,ty_rename]
    rw [he]
    exact .weave rfl

end PWS.LKStar.Units.Structural.Elementary
