import ProofsWithoutSyntax.LKStarUnitEGentzenProject
import ProofsWithoutSyntax.LKStarUnitEGentzenLift

/-! Complete phases on list proofs. The input expressions here can be
arbitrary representatives of the given rows, including the damaged
intermediate proof between two subcuts. -/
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

lemma Paint.lit (h : Paint p (x::l)) (e : x.val ≠ none) : LitHead p (ctx (x::l)) := by
  cases x with
  | gap => exact (e rfl).elim
  | hit => exact ⟨_,h.light⟩

lemma Rep.lit (h : Rep p (x::l)) (c : LitHead p (ctx (x::l))) : x.val ≠ none := by
  have e := ((h.clean c.clean).light.unique c.choose_spec).2
  cases x with
  | gap => cases e
  | hit => simp [Cell.val]

lemma Rep.unwk (h : Rep (.wk A p) (x::l)) (a : x.ty = A) (c : Clean p (ctx l)) :
    x = gap A ∧ Rep p l := by
  have k : Clean (.wk A p) (ctx (x::l)) := by
    rw [ctx_cons,a]
    exact ⟨_,.wk A c.choose_spec⟩
  cases h.clean k with
  | wk _ j => exact ⟨rfl,j.rep h.sound.ungap⟩

lemma Rep.reading (h : Rep p (x::l)) (c : LitHead p (ctx (x::l))) :
    Reading p ((x,true)::quiet l) (port x.ty (ctx l)) :=
  ⟨by rw [input_cons,input_quiet]; exact h.clean c.clean,
    by rw [input_cons,input_quiet]; exact h.sound.nd,pattern_port _ _⟩

theorem Choose.project (safe : Safe T) (ih : Projects R T) (a : y.ty = x.ty.dual)
    (h : Rep p (x::l)) (g : Rep q (y::m))
    (c : Choose R x.ty (ctx l) (ctx m) p q r) :
    ∃ i j, Round forest T x l y m i j ∧ Rep r (i ++ j) := by
  cases c with
  | dropL k _ =>
    obtain ⟨e,b⟩ := h.unwk rfl k
    cases x with
    | hit => cases e
    | gap => exact ⟨_,_,.erase (.left ..),by rw [ctx_len]; exact b.fill _⟩
  | dropR _ k =>
    obtain ⟨rfl,b⟩ := g.unwk a k
    exact ⟨_,_,.erase (.right ..),b.pad _⟩
  | left u v e s =>
    rw [← a] at v
    obtain ⟨i,j,k,t⟩ := s.project safe ih g a (h.reading u)
    exact ⟨i,j,.left (h.lit u) (g.lit v) ⟨e,k⟩,t⟩
  | right u v e s =>
    rw [← a] at v e s
    obtain ⟨j,i,k,t⟩ := s.project safe ih h (turn a) (g.reading v)
    have b : Receive forest T y m x l j i := ⟨e,k⟩
    obtain ⟨hj,hi,_⟩ := Receive.safe safe b (turn a) g.sound h.sound
    exact ⟨i,j,.right (h.lit u) (g.lit v) b,by rw [← hj,← hi,ctx_len,ctx_len]; exact t.swap⟩

theorem project_stage (safe : Safe T) (ih : Projects R T) :
    Projects (Stage R) (Round forest T) := by
  rintro x l y m p q r a h g ⟨p',q',u,v,c⟩
  rw [← a] at v
  exact c.project safe ih a (h.change u) (g.change v)

theorem lift_stage (safe : Safe T) (ih : Lifts T R) : Lifts (Round forest T) (Stage R) := by
  intro x l y m p q i j a h g s
  cases s with
  | erase e =>
    cases e with
    | left A l y m =>
      obtain ⟨_,k⟩ := factor_code h.sound.ungap.factor
      have e := h.equate ((k.rep h.sound.ungap).wk A)
      have j : Free q ((gap (ι:=ℕ) A).ty.dual::ctx m) := by rw [← a]; exact g.free
      exact ⟨_,⟨_,_,e,.refl j,.dropL k.clean j⟩,by rw [ctx_len]; exact (k.rep h.sound.ungap).fill _⟩
    | right x l B m =>
      obtain ⟨_,k⟩ := factor_code g.sound.ungap.factor
      have e := g.equate ((k.rep g.sound.ungap).wk B)
      change B = x.ty.dual at a
      subst B
      exact ⟨_,⟨_,_,.refl h.free,e,.dropR h.free k.clean⟩,(k.rep g.sound.ungap).pad _⟩
  | left hx hy s =>
    obtain ⟨u,v⟩ := s
    obtain ⟨q',eq,w⟩ := g.witness
    obtain ⟨p',r,b,c,t⟩ := lift_send safe ih (g.change eq) a v
    rw [input_cons,input_quiet] at b
    rw [pattern_port] at c
    have hq := w.lit hy
    rw [ctx_cons,a] at hq eq
    exact ⟨_,⟨_,_,h.equate (b.rep h.sound),eq,.left (b.lit hx) hq u c⟩,t⟩
  | right hx hy s =>
    obtain ⟨hj,hi,_⟩ := Receive.safe safe s (turn a) g.sound h.sound
    obtain ⟨u,v⟩ := s
    obtain ⟨p',ep,w⟩ := h.witness
    obtain ⟨q',r,b,c,t⟩ := lift_send safe ih (h.change ep) (turn a) v
    rw [input_cons,input_quiet] at b
    rw [pattern_port,a] at c
    have hq := b.lit hy
    have eq := g.equate (b.rep g.sound)
    rw [ctx_cons,a] at hq eq
    rw [a] at u
    exact ⟨_,⟨_,_,ep,eq,.right (w.lit hx) hq u c⟩,by rw [← hj,← hi,ctx_len,ctx_len]; exact t.swap⟩

theorem correspondence (n : ℕ) :
    Projects (solve n) (run forest n) ∧ Lifts (run forest n) (solve n) := by
  induction n with
  | zero =>
    constructor
    · intro _ _ _ _ _ _ _ _ _ _ h; exact False.elim h
    · intro _ _ _ _ _ _ _ _ _ _ _ h; exact False.elim h
  | succ n ih =>
    have s : Safe (run forest n) := (run_correct n).1
    exact ⟨project_stage s ih.1,lift_stage s ih.2⟩

theorem projects : Projects Solve (Calculate forest) :=
  fun {x _ _ _ _ _ _} => (correspondence (rank x.ty)).1

theorem lifts : Lifts (Calculate forest) Solve :=
  fun {x _ _ _ _ _ _ _} => (correspondence (rank x.ty)).2

end PWS.LKStar.Units.Structural.Gentzen
