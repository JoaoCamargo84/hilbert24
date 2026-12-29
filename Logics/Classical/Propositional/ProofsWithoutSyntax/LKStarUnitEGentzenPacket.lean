import ProofsWithoutSyntax.LKStarUnitEGentzenRouting

/-! Simultaneous cut notation is expanded here, before defining any
directed rule. A packet with k charges contains k binary cuts. -/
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

def Charged (A : Formula) (w : Mask) := ∀ B, (B,true) ∈ w → B = A

def busy (w : Mask) := w.any Prod.snd

@[simp] lemma busy_port (A : Formula) (L : Seq) : busy (port A L) = true := rfl

@[simp] lemma charged_false : Charged A ((B,false)::w) ↔ Charged A w := by simp [Charged]
@[simp] lemma charged_true : Charged A ((B,true)::w) ↔ B = A ∧ Charged A w := by
  simp [Charged,or_imp,forall_and]

@[simp] lemma charged_app : Charged A (w ++ t) ↔ Charged A w ∧ Charged A t := by
  simp [Charged,or_imp,forall_and]

@[simp] lemma charged_ex (s : Shuffle) : Charged A (s.act w) ↔ Charged A w :=
  forall_congr' fun _ => imp_congr_left (s.perm w).mem_iff.symm

theorem Send.input (h : Send R A D Q w p r) : Free p (source w) ∧ Charged A w := by
  induction h with
  | one => exact ⟨.one,by simp [Charged]⟩
  | ax => exact ⟨.ax _,by simp [Charged]⟩
  | plugL _ e | plugR _ e => exact ⟨.ax _,by simp [Charged,e]⟩
  | ex s _ i => rw [src_ex,charged_ex]; exact ⟨.ex _ i.1,i.2⟩
  | wk _ _ i => exact ⟨.wk _ i.1,charged_false.mpr i.2⟩
  | par _ i => exact ⟨.par i.1,charged_false.mpr (charged_false.mp (charged_false.mp i.2))⟩
  | ctr _ i => exact ⟨.ctr i.1,charged_false.mp i.2⟩
  | split _ i => exact ⟨.ctr i.1,(charged_true.mp i.2).2⟩
  | mix _ _ i j =>
    exact ⟨by simpa using i.1.mix j.1,charged_app.mpr ⟨i.2,j.2⟩⟩
  | tensor _ _ i j =>
    rw [src_cons,src_app]
    exact ⟨by simpa using! Judges.tensor i.1 j.1,charged_false.mpr (charged_app.mpr
      ⟨charged_false.mp i.2,charged_false.mp j.2⟩)⟩
  | fire e _ _ _ _ _ i j =>
    rw [src_cons,src_app]
    exact ⟨by simpa using! Judges.tensor i.1 j.1,charged_true.mpr ⟨e,charged_app.mpr
      ⟨charged_false.mp i.2,charged_false.mp j.2⟩⟩⟩

/-- The trailing E positions are passive. An unmarked head is moved
behind the remaining active positions, then moved back. A marked head
cuts against Q. If more marks follow, the new bank is parked in E and
contracted with the bank returned by the remaining cuts. -/
def stack (A : Formula) (D : Seq) (Q : Code) : Mask → Seq → Code → Code
  | [], E, p => p.fill E.length D
  | (X,false)::w, E, p =>
    (stack A D Q w (X::E) (p.roll 1 w.length)).pivot (rest w).length
  | (_,true)::w, E, p =>
    if busy w then
      (stack A D Q w (E ++ D) (.cut A p Q)).collect ((rest w ++ E).length) D.length
    else .cut A p Q

def packet (A : Formula) (D : Seq) (Q : Code) (w : Mask) (p : Code) :=
  stack A D Q w [] p

lemma idle (h : busy w = false) : rest w = source w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rcases x with ⟨B,_|_⟩
    · exact congrArg (List.cons B) (ih h)
    · cases h

@[simp] lemma packet_port (A : Formula) (D : Seq) (Q p : Code) (L : Seq) :
    packet A D Q (port A L) p = .cut A p Q := by
  simp [packet,port,stack,busy]

theorem stack_typed (c : Charged A w) (h : LK p (source w ++ E)) (g : Free Q (A.dual::D)) :
    LK (stack A D Q w E p) (rest w ++ E ++ D) := by
  induction w generalizing E p with
  | nil => exact h.fill _
  | cons x w i =>
    rcases x with ⟨X,_|_⟩
    · have t : LK p ([X] ++ source w ++ E) := by simpa using h
      have a := t.roll
      rw [List.append_assoc (source w),List.singleton_append,src_len,List.length_singleton] at a
      have j := i (charged_false.mp c) a
      rw [List.append_assoc (rest w),List.cons_append] at j
      rw [stack,rest_false,List.cons_append,List.cons_append,List.append_assoc]
      exact j.pivot
    · obtain ⟨rfl,e⟩ := charged_true.mp c
      have t := Judges.cut X (allow:=True) trivial (l:=source w ++ E) h g.admitCuts
      rw [stack,rest_true]
      split
      · rw [List.append_assoc] at t
        have a := i e t
        rw [← List.append_assoc (rest w) E,List.append_assoc (rest w ++ E),
          ← List.append_nil ((rest w ++ E) ++ (D ++ D))] at a
        simpa using a.collect
      · rename_i b
        rw [idle (Bool.eq_false_iff.mpr b)]
        exact t

theorem packet_typed (c : Charged A w) (h : Free p (source w)) (g : Free Q (A.dual::D)) :
    LK (packet A D Q w p) (rest w ++ D) := by
  simpa [packet] using stack_typed (E:=[]) c (by simpa using h.admitCuts) g (p:=p)

end PWS.LKStar.Units.Structural.Gentzen
