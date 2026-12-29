import ProofsWithoutSyntax.LKStarUnitEGentzenPrincipalSteps

/-! Expanding every successful recursive strategy call, including its
initial choice of ordinary equations, into a path of typed cut rules. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Gentzen

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula
open PWS.LKStar.Units.Structural.Perm
open PWS.LKStar.Units.Structural.Wide (Enumerates)
open PWS.LKStar.Units.Structural.Weak.Full (FPT FProves FGood)
open PWS.LKStar.Gentzen (Shuffle)

variable {w t : Mask} {A B X Y : Formula} {p q Q r s : Code}
  {L M D E : Seq} {R : Method} {n m : ℕ}


structure Expanded (A : Formula) (D : Seq) (Q : Code) (w : Mask) (p r : Code) : Prop where
  free : Free r (rest w ++ D)
  start : ∃ t, Step (busy w) (rest w ++ D) (packet A D Q w p) t ∧ Walk (rest w ++ D) t r

lemma Expanded.walk (h : Expanded A D Q w p r) :
    Walk (rest w ++ D) (packet A D Q w p) r := by
  obtain ⟨_,b,c⟩ := h.start
  exact (Walk.one b).trans c

lemma expand_layer (h : Free p (source w) ∧ Charged A w) (g : Free Q (A.dual::D))
    (a : Layer A D Q w p s) (c : Free r (rest w ++ D)) (k : Walk (rest w ++ D) s r) :
    Expanded A D Q w p r :=
  ⟨c,s,.layer h.2 h.1 g a k.typed.1,k⟩

theorem Send.expand (ih : Reduces R) (h : Send R A D Q w p r) (g : Free Q (A.dual::D)) :
    Expanded A D Q w p r := by
  have u := h.input
  induction h with
  | one =>
    have f := (Judges.one (allow:=False)).fill D
    exact expand_layer u g .one f (.refl f.admitCuts)
  | ax a =>
    have f := (Judges.ax (allow:=False) a).fill D
    exact expand_layer u g (.ax a) f (.refl f.admitCuts)
  | plugL a e =>
    subst A
    exact expand_layer u g (.plugL a rfl) g (.refl g.admitCuts)
  | plugR a e =>
    subst A
    exact expand_layer u g (.plugR a rfl) g (.refl g.admitCuts)
  | @ex k w p r a i =>
    have v := i a.input
    refine expand_layer u g (.ex k w p) ?_ ?_
    · rw [← route_act]; exact .ex _ v.free
    · rw [← route_act]; exact v.walk.ex _
  | wk B a i =>
    have v := i a.input
    exact expand_layer u g (.wk B _ _) (.wk _ v.free) (v.walk.wrap (.wk _))
  | par a i =>
    have v := i a.input
    exact expand_layer u g (.par _ _ _ _) (.par v.free) (v.walk.wrap .par)
  | ctr a i =>
    have v := i a.input
    exact expand_layer u g (.ctr _ _ _) (.ctr v.free) (v.walk.wrap .ctr)
  | split a i =>
    have v := i a.input
    exact expand_layer u g (.split _ _) v.free v.walk
  | mix a b i j =>
    have v := i a.input
    have z := j b.input
    refine expand_layer u g (.mix _ _ _ _) ?_ ?_ <;> rw [rest_app]
    · exact v.free.fuse z.free
    · exact v.walk.fuse z.walk
  | @tensor X Y w t p q r s a b i j =>
    have v := i a.input
    have z := j b.input
    refine expand_layer u g (.tensor X Y w t p q) ?_ ?_ <;> rw [rest_false,rest_app]
    · exact Judges.rebuild (X:=X) (Y:=Y) (L:=rest w) (M:=rest t) (D:=D) v.free z.free
    · exact Walk.rebuild (X:=X) (Y:=Y) (L:=rest w) (M:=rest t) (D:=D) v.walk z.walk
  | @fire X Y w t p q r s b c e a d k _ l i j =>
    subst A
    have v := i a.input
    have z := j d.input
    have f := focus_steps (L:=rest w) (M:=rest t) ih v.walk z.walk v.free z.free k l
    refine expand_layer u g (.focus X Y w t p q rfl) ?_ ?_ <;> rw [rest_true,rest_app]
    · exact f.1
    · exact f.2

theorem Send.reduce (ih : Reduces R) (h : Send R A M q (port A L) p r)
    (g : Free q (A.dual::M)) :
    Free r (L ++ M) ∧ Progress (L ++ M) (.cut A p q) r := by
  obtain ⟨f,t,k,s⟩ := h.expand ih g
  simp only [rest_port,busy_port,packet_port] at f k s
  exact ⟨f,_,_,.refl k.typed.1,k,s⟩

lemma Choose.reduce (ih : Reduces R) (h : Choose R A L M p q r)
    (u : Free p (A::L)) (v : Free q (A.dual::M)) :
    Free r (L ++ M) ∧ Progress (L ++ M) (.cut A p q) r := by
  cases h with
  | dropL a b =>
    have f := a.free.fill M
    exact ⟨f,_,_,.refl (.cut _ trivial u.admitCuts v.admitCuts),.dropL a.free b,.refl f.admitCuts⟩
  | dropR a b =>
    have f := b.free.pad L
    exact ⟨f,_,_,.refl (.cut _ trivial u.admitCuts v.admitCuts),.dropR a b.free,.refl f.admitCuts⟩
  | left _ _ _ a => exact a.reduce ih v
  | right _ _ _ a =>
    obtain ⟨f,k⟩ := a.reduce ih (by simpa using u)
    exact ⟨f.swap,k.swap.before (.one (.turn u.admitCuts v.admitCuts))⟩

lemma stage_reduces (ih : Reduces R) : Reduces (Stage R) := by
  rintro A L M p q r ⟨_,_,a,b,h⟩ _ _
  obtain ⟨f,k⟩ := h.reduce ih a.dst b.dst
  exact ⟨f,k.before ((Walk.eqn a).cut (.eqn b))⟩

theorem solve_reduces (n : ℕ) : Reduces (solve n) := by
  induction n with
  | zero => intro A L M p q r h; cases h
  | succ n i => exact stage_reduces i

theorem solve_path : Reduces Solve := fun {A} => solve_reduces (Wide.rank A)

end PWS.LKStar.Units.Structural.Gentzen
