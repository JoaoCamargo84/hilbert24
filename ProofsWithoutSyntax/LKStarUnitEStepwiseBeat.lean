import ProofsWithoutSyntax.LKStarUnitEStepwiseCtl

/-! # Labels on the moves of a panel, and matching fragments

The name of a move is read from the link that is removed or opened. It
uses the source and the target of the redex and nothing else. Every
move of G8d has exactly one name. The silent moves are those that do
bookkeeping on links whose cut has already gone. They terminate. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Stepwise

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Gentzen (Shuffle)
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK Signing)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Compound Cell
open PWS.LKStar.Units.Structural.Gentzen (busy pattern)
open PWS.LKStar.Units.Structural.Elementary (Panel Link Branch Redex Tick Steps remaining Forced)

/-- The axiom that a packet meets: ⊤ has one occurrence, and a literal axiom has two. -/
def leaf : Marks → Rule
  | [_] => .one
  | _ => .ax

def event : Panel → Panel → Label
  | .cut .., .val .. => .drop
  | .cut .., .send .. => .take true
  | .cut .., _ => .take false
  | .send _ _ _ _ w, .val .. => if busy (pattern w) then .plug else .cross (leaf w) false
  | .send .., .send .. => .split
  | .send _ _ _ _ w, .one (.route ..) _ => .cross .ex (busy (pattern w))
  | .send _ _ _ _ w, .one (.pad _) _ => .cross .wk (busy (pattern w))
  | .send _ _ _ _ w, .one .sum _ => .cross .ctr (busy (pattern w))
  | .send _ _ _ _ w, .one _ _ => .cross .par (busy (pattern w))
  | .send _ _ _ _ w, .two .mix _ _ => .cross .mix (busy (pattern w))
  | .send _ _ _ _ w, .two .tensor _ _ => .cross .tensor (busy (pattern w))
  | .send .., .two (.fire ..) _ _ => .meet
  | .one .swap _, _ => .close .turn
  | .one (.route ..) _, _ => .close .ex
  | .one (.pad _) _, _ => .close .wk
  | .one .par _, _ => .close .par
  | .one .sum _, _ => .close .ctr
  | .one (.wait ..) _, _ => .resume
  | .one (.seal ..) _, _ => .close .pair
  | .two .mix .., _ => .close .mix
  | .two .tensor .., _ => .close .tensor
  | .two (.fire ..) .., .one (.wait r ..) _ => .main r
  | _, _ => .silent

/-- A move of a panel together with its name. -/
inductive Beat : Label → Panel → Panel → Prop
  | root {a b : Panel} : Redex a b → Beat (event a b) a b
  | one {k : Label} {o : Link} {a b : Panel} : Beat k a b → Beat k (.one o a) (.one o b)
  | left {k : Label} {o : Branch} {a b c : Panel} : Beat k a b →
      Beat k (.two o a c) (.two o b c)
  | right {k : Label} {o : Branch} {a b c : Panel} : Beat k a b →
      Beat k (.two o c a) (.two o c b)

theorem Beat.tick {k : Label} {a b : Panel} (h : Beat k a b) : Tick a b := by
  induction h with
  | root h => exact .root h
  | one _ i => exact .one i
  | left _ i => exact .left i
  | right _ i => exact .right i

/-- The labels neither add nor lose a move of G8d. -/
theorem beat_iff {a b : Panel} : Tick a b ↔ ∃ k, Beat k a b := by
  refine ⟨fun h => ?_,fun ⟨_,h⟩ => h.tick⟩
  induction h with
  | root h => exact ⟨_,.root h⟩
  | one _ i => exact ⟨_,.one i.choose_spec⟩
  | left _ i => exact ⟨_,.left i.choose_spec⟩
  | right _ i => exact ⟨_,.right i.choose_spec⟩

/-! ## Fragments -/

section
variable {α β : Type} {R : Label → α → α → Prop} {S : Label → β → β → Prop}
  {k : Label} {n m : ℕ} {a b c : α}

/-- Exactly n silent moves. -/
inductive Quiet (R : Label → α → α → Prop) : ℕ → α → α → Prop
  | nil (a : α) : Quiet R 0 a a
  | cons {n : ℕ} {a b c : α} : R .silent a b → Quiet R n b c → Quiet R (n+1) a c

/-- The answer to one move. A silent move may be answered by nothing.
Any other move is answered by one move of the same name after n silent
moves. The number is part of the statement. -/
inductive Answer (R : Label → α → α → Prop) : Label → ℕ → α → α → Prop
  | idle (a : α) : Answer R .silent 0 a a
  | move {k : Label} {n : ℕ} {a b c : α} : Quiet R n a b → R k b c → Answer R k n a c

lemma Quiet.trans (h : Quiet R n a b) (g : Quiet R m b c) : Quiet R (n+m) a c := by
  induction h with
  | nil => rwa [Nat.zero_add]
  | @cons n _ _ _ e _ i =>
    rw [show n + 1 + m = (n + m) + 1 by omega]
    exact .cons e (i g)

lemma Quiet.map (f : α → β) (e : ∀ {k a b}, R k a b → S k (f a) (f b))
    (h : Quiet R n a b) : Quiet S n (f a) (f b) := by
  induction h with
  | nil => exact .nil _
  | cons g _ i => exact .cons (e g) i

lemma Answer.map (f : α → β) (e : ∀ {k a b}, R k a b → S k (f a) (f b))
    (h : Answer R k n a b) : Answer S k n (f a) (f b) := by
  cases h with
  | idle => exact .idle _
  | move p g => exact .move (p.map f e) (e g)

lemma Answer.now (h : R k a b) : Answer R k 0 a b := .move (.nil _) h

/-- Any finite sequence of named moves. -/
inductive Run (R : Label → α → α → Prop) : List Label → α → α → Prop
  | nil (a : α) : Run R [] a a
  | cons {k : Label} {w : List Label} {a b c : α} : R k a b → Run R w b c → Run R (k::w) a c

lemma Run.trans {w v : List Label} (h : Run R w a b) (g : Run R v b c) :
    Run R (w ++ v) a c := by
  induction h with
  | nil => exact g
  | cons e _ i => exact .cons e (i g)

lemma Run.map {w : List Label} (f : α → β) (e : ∀ {k a b}, R k a b → S k (f a) (f b))
    (h : Run R w a b) : Run S w (f a) (f b) := by
  induction h with
  | nil => exact .nil _
  | cons g _ i => exact .cons (e g) i

lemma Run.split {w v : List Label} (h : Run R (w ++ v) a c) :
    ∃ b, Run R w a b ∧ Run R v b c := by
  induction w generalizing a with
  | nil => exact ⟨_,.nil _,h⟩
  | cons k w i =>
    cases h with
    | cons e g =>
      obtain ⟨b,p,q⟩ := i g
      exact ⟨b,.cons e p,q⟩

lemma Quiet.run (h : Quiet R n a b) : Run R (List.replicate n .silent) a b := by
  induction h with
  | nil => exact .nil _
  | cons e _ i => exact .cons e i

/-- The visible part of a sequence of names. -/
def visible (w : List Label) : List Label := w.filter (· ≠ .silent)

@[simp] lemma visible_nil : visible [] = [] := rfl
@[simp] lemma visible_app (w v : List Label) : visible (w ++ v) = visible w ++ visible v :=
  List.filter_append ..
@[simp] lemma visible_silent (n : ℕ) : visible (List.replicate n .silent) = [] := by
  simp [visible]
@[simp] lemma visible_quiet (w : List Label) : visible (.silent::w) = visible w := by
  simp [visible]

lemma visible_cons (k : Label) (w : List Label) : visible (k::w) = visible [k] ++ visible w :=
  visible_app [k] w

lemma mem_visible {w : List Label} : k ∈ visible w ↔ k ∈ w ∧ k ≠ .silent := by
  simp [visible]

lemma Answer.run (h : Answer R k n a b) :
    ∃ w, Run R w a b ∧ visible w = visible [k] ∧ w.length ≤ n + 1 := by
  cases h with
  | idle => exact ⟨[],.nil _,by simp [visible],Nat.zero_le _⟩
  | move p g => exact ⟨_,p.run.trans (.cons g (.nil _)),by simp,by simp⟩

end

/-! ## The amount of bookkeeping -/

def Link.weight : Link → ℕ
  | .push _ | .dropL .. | .dropR .. => 1
  | .again f => 3 * f.length + 2
  | .weave _ _ _ E => 3 * E.length + 2
  | _ => 0

/-- An upper bound for the silent moves that can be made now. It counts
the wires on which a loss can still act. -/
def debt : Panel → ℕ
  | .zip _ _ m => 3 * m.length + 1
  | .joint x l y m => (remaining x l Set.univ).card + (remaining y m Set.univ).card + 3
  | .loss x l K => (remaining x l K).card + 1
  | .one o a => Link.weight o + debt a
  | .two _ a b => debt a + debt b
  | _ => 0

theorem Redex.debt {a b : Panel} (h : Redex a b) (e : event a b = .silent) :
    debt b < debt a := by
  cases h <;> simp only [event] at e <;> try contradiction
  case join => simp only [Stepwise.debt]; omega
  case brokenL => simp only [Stepwise.debt,Link.weight]; omega
  case brokenR => simp only [Stepwise.debt,Link.weight]; omega
  case delete h => simp only [Stepwise.debt]; exact Nat.succ_lt_succ h.decrease
  case clear => simp only [Stepwise.debt]; omega
  case dropL => simp only [Stepwise.debt,Link.weight]; omega
  case dropR => simp only [Stepwise.debt,Link.weight]; omega
  case weave i =>
    have := congrArg List.length i
    simp only [ctx,List.length_map] at this
    simp only [Stepwise.debt,Link.weight,this]; omega
  case again => simp only [Stepwise.debt,Link.weight]; omega
  case nil => simp only [Stepwise.debt]; omega
  case merge => simp only [Stepwise.debt,Link.weight,List.length_cons]; omega
  case push => simp only [Stepwise.debt,Link.weight]; omega

theorem Beat.debt {a b : Panel} (h : Beat .silent a b) : debt b < debt a := by
  generalize e : Label.silent = k at h
  induction h with
  | root h => exact Redex.debt h e.symm
  | one _ i => have := i e; simp only [Stepwise.debt]; omega
  | left _ i => have := i e; simp only [Stepwise.debt]; omega
  | right _ i => have := i e; simp only [Stepwise.debt]; omega

/-- Bookkeeping terminates from every panel, with this explicit bound. -/
theorem Quiet.bound {a b : Panel} {n : ℕ} (h : Quiet Beat n a b) :
    n + debt b ≤ debt a := by
  induction h with
  | nil => omega
  | cons e _ i => have := Beat.debt e; omega

end PWS.LKStar.Units.Structural.Stepwise
