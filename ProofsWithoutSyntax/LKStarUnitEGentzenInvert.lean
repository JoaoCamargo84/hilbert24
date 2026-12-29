import ProofsWithoutSyntax.LKStarUnitEGentzenRouting

/-! Inverting a marked presentation follows the actual receiver.
No choice of proof is made in these lemmas. -/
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

variable {T : Cut} {R : Method} {p q r s a b Q : Code} {A B X Y : Formula}
  {L M D : Seq} {x y u v z : Slot} {l m d e f k g i j : Rows}

variable {w t : Mask} {α β γ : Marks} {n : ℕ}

open Elementary (Fresh)

structure Reading (p : Code) (α : Marks) (w : Mask) : Prop where
  paint : Paint p (input α)
  fresh : Fresh (input α)
  pat : pattern α = w

lemma Reading.exchange {s : Shuffle} (h : Reading (.ex s p) α (s.act w)) :
    Reading p (s.rev.act α) w := by
  obtain ⟨a,d,e⟩ := h
  refine ⟨?_,by rw [input_ex]; exact d.perm (s.rev.perm _),by rw [pattern_ex,e,Shuffle.rev_act]⟩
  rw [input_ex]
  generalize input α = l at *
  cases a with
  | ex _ t => rw [Shuffle.rev_act]; exact t

lemma reading_one {i : Bool} (h : Reading .one α [(top,i)]) :
    ∃ a, α = [(hit (truth a),i)] := by
  obtain ⟨a,d,e⟩ := h
  have k : ∃ b, input α = [hit (truth b)] := by
    generalize input α = l at *
    cases a
    exact ⟨_,rfl⟩
  obtain ⟨b,k⟩ := k
  obtain ⟨_,_,rfl,c⟩ := input_cons_inv k
  obtain rfl := List.map_eq_nil_iff.mp c
  simp only [pattern_cons,List.cons.injEq,Prod.mk.injEq] at e
  exact ⟨b,by rw [e.1.2]⟩

lemma reading_ax {n : ℕ} {i j : Bool} (h : Reading (.ax n) α [(lit n false,i),(lit n true,j)]) :
    ∃ a, α = [(hit (atom n false a),i),(hit (atom n true a),j)] := by
  obtain ⟨a,d,e⟩ := h
  have k : ∃ b, input α = [hit (atom n false b),hit (atom n true b)] := by
    generalize input α = l at *
    cases a
    exact ⟨_,rfl⟩
  obtain ⟨b,k⟩ := k
  obtain ⟨_,_,rfl,g⟩ := input_cons_inv k
  obtain ⟨_,_,rfl,c⟩ := input_cons_inv g
  obtain rfl := List.map_eq_nil_iff.mp c
  simp only [pattern_cons,List.cons.injEq,Prod.mk.injEq] at e
  exact ⟨b,by rw [e.1.2,e.2.1.2]⟩

lemma Reading.wk (h : Reading (.wk A p) α ((A,false)::w)) :
    ∃ β, α = (gap A,false)::β ∧ Reading p β w := by
  obtain ⟨a,d,e⟩ := h
  have k : ∃ l, input α = gap A :: l ∧ Paint p l := by
    generalize input α = l at *
    cases a
    exact ⟨_,rfl,by assumption⟩
  obtain ⟨l,k,t⟩ := k
  obtain ⟨r,β,rfl,g⟩ := input_cons_inv k
  rw [input_cons,g] at d
  simp only [pattern_cons,List.cons.injEq,Prod.mk.injEq] at e
  exact ⟨β,by rw [e.1.2],by rw [g]; exact t,by rw [g]; exact d,e.2⟩

lemma Reading.par (h : Reading (.par p) α ((disj A B,false)::w)) :
    ∃ x y β, α = (Compound.par x y,false)::β ∧
      Reading p ((x,false)::(y,false)::β) ((A,false)::(B,false)::w) := by
  obtain ⟨a,d,e⟩ := h
  have k : ∃ x y l, input α = Compound.par x y :: l ∧ Paint p (x::y::l) := by
    generalize input α = l at *
    cases a
    exact ⟨_,_,_,rfl,by assumption⟩
  obtain ⟨x,y,l,k,t⟩ := k
  obtain ⟨r,β,rfl,g⟩ := input_cons_inv k
  rw [input_cons,Fresh,par_ends] at d
  simp only [pattern_cons,List.cons.injEq,Prod.mk.injEq,par_ty,disj.injEq] at e
  exact ⟨x,y,β,by rw [e.1.2],by simp only [input_cons,g,t],d,by simp [e.1.1.1,e.1.1.2,e.2]⟩

lemma Reading.ctr {b : Bool} (h : Reading (.ctr p) α ((A,b)::w)) :
    ∃ x y z β, α = (z,b)::β ∧ AddCell x y z ∧
      Reading p ((x,b)::(y,b)::β) ((A,b)::(A,b)::w) := by
  obtain ⟨a,d,e⟩ := h
  have k : ∃ x y z l, input α = z :: l ∧ AddCell x y z ∧ Paint p (x::y::l) := by
    generalize input α = l at *
    cases a with
    | ctr c t => exact ⟨_,_,_,_,rfl,c,t⟩
  obtain ⟨x,y,z,l,k,c,t⟩ := k
  obtain ⟨r,β,rfl,g⟩ := input_cons_inv k
  rw [input_cons,Elementary.fresh_sum c] at d
  simp only [pattern_cons,List.cons.injEq,Prod.mk.injEq] at e
  exact ⟨x,y,z,β,by rw [e.1.2],c,by simp only [input_cons,g,t],d,
    by simp [← c.types.1,← c.types.2,e.1.1,e.2]⟩

lemma Reading.mix (h : Reading (.mix w.length p q) α (w ++ t)) :
    ∃ β γ, α = β ++ γ ∧ Reading p β w ∧ Reading q γ t := by
  obtain ⟨a,d,e⟩ := h
  have k : ∃ l m, input α = l ++ m ∧ w.length = l.length ∧ Paint p l ∧ Paint q m := by
    generalize input α = l at *
    generalize w.length = n at *
    cases a with
    | mix i j => exact ⟨_,_,rfl,rfl,i,j⟩
  obtain ⟨l,m,k,c,i,j⟩ := k
  obtain ⟨β,γ,rfl,rfl,rfl⟩ := input_split k
  rw [input_app] at d
  rw [pattern_app] at e
  obtain ⟨u,v⟩ := List.append_inj e (by simpa using c.symm)
  exact ⟨_,_,rfl,⟨i,d.parts.1,u⟩,j,d.parts.2,v⟩

lemma Reading.tensor {r : Bool} (h : Reading (.tensor w.length p q) α ((conj A B,r)::(w ++ t))) :
    ∃ (a b : Val ℕ) (β γ : Marks), α = (hit (Perm.andVal a b),r)::(β ++ γ) ∧
      (hit a).ty = A ∧ (hit b).ty = B ∧
      Reading p ((hit a,false)::β) ((A,false)::w) ∧
      Reading q ((hit b,false)::γ) ((B,false)::t) := by
  obtain ⟨a,d,e⟩ := h
  have k : ∃ (a b : Val ℕ) (l m : Rows), input α = hit (Perm.andVal a b)::(l ++ m) ∧
      w.length = l.length ∧ Paint p (hit a::l) ∧ Paint q (hit b::m) := by
    generalize input α = l at *
    generalize w.length = n at *
    cases a with
    | tensor i j => exact ⟨_,_,_,_,rfl,rfl,i,j⟩
  clear a
  obtain ⟨a,b,l,m,k,c,i,j⟩ := k
  obtain ⟨r',_,rfl,g⟩ := input_cons_inv k
  obtain ⟨β,γ,rfl,rfl,rfl⟩ := input_split g
  rw [input_cons,input_app] at d
  simp only [pattern_cons,pattern_app,List.cons.injEq,Prod.mk.injEq] at e
  obtain ⟨u,v⟩ := List.append_inj e.2 (by simpa using c.symm)
  obtain ⟨x,y⟩ := conj.inj (show conj (hit a).ty (hit b).ty = conj A B from e.1.1)
  exact ⟨a,b,β,γ,by rw [e.1.2],x,y,⟨i,d.openTensor.1,by simp [x,u]⟩,j,d.openTensor.2,
    by simp [y,v]⟩

end PWS.LKStar.Units.Structural.Gentzen
