import ProofsWithoutSyntax.LKStarUnitECompoundSlice

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Compound

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val NetAt)

/-! ## Rebuilding a context tensor after either input can disappear -/

open Cell
variable {ι : Type} {x y z : Cell ι} {A : Formula} {l m p : Row ι}

lemma Sound.ungap (h : Sound (.gap A :: l)) : Sound l := ⟨h.raw,h.ne⟩

lemma Sound.attach (h : Sound l) (g : Sound (x :: m)) (s : Prune x m p)
    (d : Disjoint (ends l) (ends (x :: m))) : Sound (l ++ p) := by
  by_cases k : live p = []
  · exact (sound_live (m:=l) (by simp [k])).mpr h
  exact h.mix ⟨s.raw g,k⟩ (Multiset.disjoint_left.mpr (by
    intro u a b
    exact Multiset.disjoint_left.mp d a ((s.mem u).mp b).1))

inductive Spin : Cell ι → Row ι → Cell ι → Row ι → Cell ι → Row ι → Prop
  | join (a b : Val ι) (l m) : Spin (hit a) l (hit b) m (hit (Perm.andVal a b)) (l ++ m)
  | left {y : Cell ι} {l m p : Row ι} (A : Formula) : Prune y m p →
      Spin (gap A) l y m (gap (conj A y.ty)) (l ++ p)
  | right {x : Cell ι} {l m p : Row ι} (B : Formula) : Prune x l p →
      Spin x l (gap B) m (gap (conj x.ty B)) (p ++ m)

theorem Spin.exists (x y : Cell ι) (l m : Row ι) : ∃ z p, Spin x l y m z p := by
  cases x with
  | gap A =>
    obtain ⟨_,s⟩ := prune_exists y m
    exact ⟨_,_,.left A s⟩
  | hit a =>
    cases y with
    | gap B =>
      obtain ⟨_,s⟩ := prune_exists (hit a) l
      exact ⟨_,_,.right B s⟩
    | hit b => exact ⟨_,_,.join a b l m⟩

lemma Spin.types (s : Spin x l y m z p) : z.ty = conj x.ty y.ty ∧ ctx p = ctx l ++ ctx m := by
  cases s with
  | join => exact ⟨rfl,ctx_app⟩
  | left _ u | right _ u => exact ⟨rfl,by rw [ctx_app,u.types]⟩

theorem Spin.sound (s : Spin x l y m z p) (t : Sound (x :: l)) (u : Sound (y :: m))
    (d : Disjoint (ends (x :: l)) (ends (y :: m))) : Sound (z :: p) := by
  cases s with
  | join => exact t.tensor u d
  | left _ q => exact (t.ungap.attach u q d).gap _
  | right _ q => exact ((u.ungap.attach t q d.symm).perm List.perm_append_comm).gap _

/-- Certificates for output slots always refer to their original positions. -/
lemma split_ctx {Γ Δ : Seq} (e : ctx p = Γ ++ Δ) :
    ∃ l m, p = l ++ m ∧ ctx l = Γ ∧ ctx m = Δ := by
  induction Γ generalizing p with
  | nil => exact ⟨[],p,rfl,rfl,e⟩
  | cons A Γ ih =>
    cases p with
    | nil => cases e
    | cons x p =>
      obtain ⟨a,b⟩ := List.cons.inj e
      obtain ⟨l,m,rfl,h,k⟩ := ih b
      exact ⟨x :: l,m,rfl,congrArg₂ List.cons a h,k⟩

lemma cons_ctx {Γ : Seq} (e : ctx p = A :: Γ) :
    ∃ x l, p = x :: l ∧ x.ty = A ∧ ctx l = Γ := by
  cases p with
  | nil => cases e
  | cons x p => exact ⟨x,p,rfl,List.cons.inj e⟩

end PWS.LKStar.Units.Structural.Compound
