import ProofsWithoutSyntax.LKStarUnitEGentzenInvert

/-! Follow a traversal with the actual wire type of a G8a signing.
These inversions require no choice of natural-number names. -/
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

namespace Graft

variable {ι κ μ : Type} {x y z : Cell ι} {l m : Row ι} {A B : Formula}
  {p q r s Q : Code} {w t : Mask} {R : Method} {n : ℕ}

abbrev Roster (ι : Type) := List (Cell ι × Bool)
def whole (α : Roster ι) := α.map Prod.fst
def stamp (α : Roster ι) : Mask := α.map (fun x => (x.1.ty,x.2))
def kept (α : Roster ι) := α.filterMap (fun x => if x.2 then none else some x.1)
def passive (l : Row ι) : Roster ι := l.map (·,false)

variable {α β γ : Roster ι} {k : Shuffle}

@[simp] lemma whole_cons {b : Bool} : whole ((x,b)::α) = x::whole α := rfl
@[simp] lemma whole_app : whole (α ++ β) = whole α ++ whole β := List.map_append
@[simp] lemma whole_len : (whole α).length = α.length := List.length_map _
@[simp] lemma whole_ex : whole (k.act α) = k.act (whole α) := k.map _ _
@[simp] lemma whole_passive : whole (passive l) = l := by simp [whole,passive,Function.comp_def]
@[simp] lemma stamp_cons {b : Bool} : stamp ((x,b)::α) = (x.ty,b)::stamp α := rfl
@[simp] lemma stamp_app : stamp (α ++ β) = stamp α ++ stamp β := List.map_append
@[simp] lemma stamp_len : (stamp α).length = α.length := List.length_map _
@[simp] lemma stamp_ex : stamp (k.act α) = k.act (stamp α) := k.map _ _
@[simp] lemma stamp_head : stamp ((x,true)::passive l) = port x.ty (ctx l) := by
  simp [port,stamp,passive,ctx,Function.comp_def]
@[simp] lemma kept_false : kept ((x,false)::α) = x::kept α := rfl
@[simp] lemma kept_true : kept ((x,true)::α) = kept α := rfl
@[simp] lemma kept_app : kept (α ++ β) = kept α ++ kept β := List.filterMap_append
@[simp] lemma kept_passive : kept (passive l) = l := by
  induction l <;> simp_all [passive,kept]
@[simp] lemma stamp_rest : rest (stamp α) = ctx (kept α) := by
  induction α with
  | nil => rfl
  | cons x α i => rcases x with ⟨x,_|_⟩ <;> simp [i]

lemma kept_ex (k : Shuffle) (α : Roster ι) :
    (k.residual (flags (stamp α))).act (kept α) = kept (k.act α) := by
  have e : (fun x : Cell ι × Bool => (if x.2 then none else some x.1).isNone) = Prod.snd := by
    funext x; rcases x with ⟨_,_|_⟩ <;> rfl
  have t := k.filterMap (fun x : Cell ι × Bool => if x.2 then none else some x.1) α
  rw [e] at t
  simpa only [flags,stamp,List.map_map,Function.comp_def] using! t

lemma whole_cons_inv (e : whole α = x :: l) :
    ∃ b t, α = (x,b) :: t ∧ whole t = l := by
  rcases α with _|⟨⟨y,b⟩,t⟩
  · cases e
  rw [whole_cons,List.cons.injEq] at e
  exact ⟨b,t,by rw [e.1],e.2⟩

lemma whole_split (e : whole α = l ++ m) : ∃ u v, α = u ++ v ∧ whole u = l ∧ whole v = m := by
  induction l generalizing α with
  | nil => exact ⟨[],α,rfl,rfl,e⟩
  | cons x l ih =>
    obtain ⟨b,t,rfl,h⟩ := whole_cons_inv e
    obtain ⟨u,v,rfl,i,j⟩ := ih h
    exact ⟨(x,b)::u,v,rfl,congrArg (List.cons _) i,j⟩

structure Scan (p : Code) (α : Roster ι) (w : Mask) : Prop where
  paint : Paint p (whole α)
  pat : stamp α = w

lemma Scan.exchange {s : Shuffle} (h : Scan (.ex s p) α (s.act w)) :
    Scan p (s.rev.act α) w := by
  obtain ⟨a,e⟩ := h
  refine ⟨?_,by rw [stamp_ex,e,Shuffle.rev_act]⟩
  rw [whole_ex]
  generalize whole α = l at *
  cases a with
  | ex _ t => rw [Shuffle.rev_act]; exact t

lemma scan_one {i : Bool} (h : Scan .one α [(top,i)]) :
    ∃ a, α = [(hit (truth a),i)] := by
  obtain ⟨a,e⟩ := h
  have k : ∃ b, whole α = [hit (truth b)] := by
    generalize whole α = l at *
    cases a
    exact ⟨_,rfl⟩
  obtain ⟨b,k⟩ := k
  obtain ⟨_,_,rfl,c⟩ := whole_cons_inv k
  obtain rfl := List.map_eq_nil_iff.mp c
  simp only [stamp_cons,List.cons.injEq,Prod.mk.injEq] at e
  exact ⟨b,by rw [e.1.2]⟩

lemma scan_ax {n : ℕ} {i j : Bool} (h : Scan (.ax n) α [(lit n false,i),(lit n true,j)]) :
    ∃ a, α = [(hit (atom n false a),i),(hit (atom n true a),j)] := by
  obtain ⟨a,e⟩ := h
  have k : ∃ b, whole α = [hit (atom n false b),hit (atom n true b)] := by
    generalize whole α = l at *
    cases a
    exact ⟨_,rfl⟩
  obtain ⟨b,k⟩ := k
  obtain ⟨_,_,rfl,g⟩ := whole_cons_inv k
  obtain ⟨_,_,rfl,c⟩ := whole_cons_inv g
  obtain rfl := List.map_eq_nil_iff.mp c
  simp only [stamp_cons,List.cons.injEq,Prod.mk.injEq] at e
  exact ⟨b,by rw [e.1.2,e.2.1.2]⟩

lemma Scan.wk (h : Scan (.wk A p) α ((A,false)::w)) :
    ∃ β, α = (gap A,false)::β ∧ Scan p β w := by
  obtain ⟨a,e⟩ := h
  have k : ∃ l, whole α = gap A :: l ∧ Paint p l := by
    generalize whole α = l at *
    cases a
    exact ⟨_,rfl,by assumption⟩
  obtain ⟨l,k,t⟩ := k
  obtain ⟨r,β,rfl,g⟩ := whole_cons_inv k
  simp only [stamp_cons,List.cons.injEq,Prod.mk.injEq] at e
  exact ⟨β,by rw [e.1.2],by rw [g]; exact t,e.2⟩

lemma Scan.par (h : Scan (.par p) α ((disj A B,false)::w)) :
    ∃ x y β, α = (Compound.par x y,false)::β ∧
      Scan p ((x,false)::(y,false)::β) ((A,false)::(B,false)::w) := by
  obtain ⟨a,e⟩ := h
  have k : ∃ x y l, whole α = Compound.par x y :: l ∧ Paint p (x::y::l) := by
    generalize whole α = l at *
    cases a
    exact ⟨_,_,_,rfl,by assumption⟩
  obtain ⟨x,y,l,k,t⟩ := k
  obtain ⟨r,β,rfl,g⟩ := whole_cons_inv k
  simp only [stamp_cons,List.cons.injEq,Prod.mk.injEq,par_ty,disj.injEq] at e
  exact ⟨x,y,β,by rw [e.1.2],by simp only [whole_cons,g,t],by simp [e.1.1.1,e.1.1.2,e.2]⟩

lemma Scan.ctr {b : Bool} (h : Scan (.ctr p) α ((A,b)::w)) :
    ∃ x y z β, α = (z,b)::β ∧ AddCell x y z ∧
      Scan p ((x,b)::(y,b)::β) ((A,b)::(A,b)::w) := by
  obtain ⟨a,e⟩ := h
  have k : ∃ x y z l, whole α = z :: l ∧ AddCell x y z ∧ Paint p (x::y::l) := by
    generalize whole α = l at *
    cases a with
    | ctr c t => exact ⟨_,_,_,_,rfl,c,t⟩
  obtain ⟨x,y,z,l,k,c,t⟩ := k
  obtain ⟨r,β,rfl,g⟩ := whole_cons_inv k
  simp only [stamp_cons,List.cons.injEq,Prod.mk.injEq] at e
  exact ⟨x,y,z,β,by rw [e.1.2],c,by simp only [whole_cons,g,t],
    by simp [← c.types.1,← c.types.2,e.1.1,e.2]⟩

lemma Scan.mix (h : Scan (.mix w.length p q) α (w ++ t)) :
    ∃ β γ, α = β ++ γ ∧ Scan p β w ∧ Scan q γ t := by
  obtain ⟨a,e⟩ := h
  have k : ∃ l m, whole α = l ++ m ∧ w.length = l.length ∧ Paint p l ∧ Paint q m := by
    generalize whole α = l at *
    generalize w.length = n at *
    cases a with
    | mix i j => exact ⟨_,_,rfl,rfl,i,j⟩
  obtain ⟨l,m,k,c,i,j⟩ := k
  obtain ⟨β,γ,rfl,rfl,rfl⟩ := whole_split k
  rw [stamp_app] at e
  obtain ⟨u,v⟩ := List.append_inj e (by simpa using c.symm)
  exact ⟨_,_,rfl,⟨i,u⟩,j,v⟩

lemma Scan.tensor {r : Bool} (h : Scan (.tensor w.length p q) α ((conj A B,r)::(w ++ t))) :
    ∃ (a b : Val ι) (β γ : Roster ι), α = (hit (Perm.andVal a b),r)::(β ++ γ) ∧
      (hit a).ty = A ∧ (hit b).ty = B ∧
      Scan p ((hit a,false)::β) ((A,false)::w) ∧
      Scan q ((hit b,false)::γ) ((B,false)::t) := by
  obtain ⟨a,e⟩ := h
  have k : ∃ (a b : Val ι) (l m : Row ι), whole α = hit (Perm.andVal a b)::(l ++ m) ∧
      w.length = l.length ∧ Paint p (hit a::l) ∧ Paint q (hit b::m) := by
    generalize whole α = l at *
    generalize w.length = n at *
    cases a with
    | tensor i j => exact ⟨_,_,_,_,rfl,rfl,i,j⟩
  clear a
  obtain ⟨a,b,l,m,k,c,i,j⟩ := k
  obtain ⟨r',_,rfl,g⟩ := whole_cons_inv k
  obtain ⟨β,γ,rfl,rfl,rfl⟩ := whole_split g
  simp only [stamp_cons,stamp_app,List.cons.injEq,Prod.mk.injEq] at e
  obtain ⟨u,v⟩ := List.append_inj e.2 (by simpa using c.symm)
  obtain ⟨x,y⟩ := conj.inj (show conj (hit a).ty (hit b).ty = conj A B from e.1.1)
  exact ⟨a,b,β,γ,by rw [e.1.2],x,y,⟨i,by simp [x,u]⟩,j,
    by simp [y,v]⟩


end Graft

end PWS.LKStar.Units.Structural.Gentzen
