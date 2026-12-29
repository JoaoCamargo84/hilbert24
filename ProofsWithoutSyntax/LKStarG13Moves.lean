import ProofsWithoutSyntax.LKStarG12Moves
import ProofsWithoutSyntax.LKStarG12Tame

/-! # G13 C1: each move is needed, and D1: the directed rules do not end

`Via M` is the contextual closure of the rules whose move satisfies `M`, applied to good proofs.
`via_all` and `via_eq` compare it with the systems `LStep` and `LStep'` of Theorems L and L′.

* `FullEq`, `FullTo`, `WeakEq`, `WeakTo`: the four questions of C1 for deleted moves. In full LK and
  in LK*W, by equalities without M3 or by directed steps with M3, does every ordinary u still get
  to `gc u`?
* `c1_base`: all four answers are yes if nothing is deleted.
* `c1`: all 32 answers are *needed*.
* `ww_loop`: two exchanges of weakenings undo each other.
* `endless`: there is an infinite directed path on which no step is an exchange of weakenings or of
  marks. So the rules do not end modulo `ww` and `m2comm` either. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G13

open Perm Weak Weak.Full G12

variable {p q t u : FPT} {m n : Move} {M N : Move → Prop}

/-- The contextual closure of the rules of the moves in `M`. -/
inductive Via (M : Move → Prop) : FPT → FPT → Prop where
  | rule {n : Move} {p q : FPT} : M n → Ruled n p q → FGood p → Via M p q
  | ctx {p q : FPT} (C : Full.Context) : Via M p q → Via M (C.plug p) (C.plug q)

lemma Via.mono (h : ∀ n, M n → N n) (w : Via M p q) : Via N p q := by
  induction w with
  | rule a r g => exact .rule (h _ a) r g
  | ctx C _ i => exact .ctx C i

theorem ruled_iff : LRule p q ↔ ∃ n, Ruled n p q := by
  constructor
  · intro h; cases h <;> exact ⟨_,by constructor <;> assumption⟩
  · rintro ⟨n,h⟩; exact h.rule

theorem ruled_iff' : LRule' p q ↔ ∃ n, n ≠ .M3 ∧ Ruled n p q := by
  constructor
  · intro h; cases h <;> refine ⟨_,?_,by constructor <;> assumption⟩ <;> simp
  · rintro ⟨n,o,h⟩; cases h <;> first | exact (o rfl).elim | (constructor <;> assumption)

/-- With all moves these are the directed steps of Theorem L. -/
theorem via_all : Via (fun _ => True) p q ↔ LStep p q := by
  constructor
  · intro h
    induction h with
    | rule _ r g => exact .rule r.rule g
    | ctx C _ i => exact .ctx C i
  · intro h
    induction h with
    | rule r g => obtain ⟨n,r⟩ := ruled_iff.mp r; exact .rule trivial r g
    | ctx C _ i => exact .ctx C i

/-- Without M3 these are the steps of Theorem L′. -/
theorem via_eq : Via (· ≠ .M3) p q ↔ LStep' p q := by
  constructor
  · intro h
    induction h with
    | rule o r g => exact .rule (ruled_iff'.mpr ⟨_,o,r⟩) g
    | ctx C _ i => exact .ctx C i
  · intro h
    induction h with
    | rule r g => obtain ⟨n,o,r⟩ := ruled_iff'.mp r; exact .rule o r g
    | ctx C _ i => exact .ctx C i

/-! ## The four questions -/

/-- Equalities in full LK, without M3 and without the moves in `D`. -/
def FullEq (D : Move → Prop) : Prop := ∀ u : FPT, FGood u → u.Ordinary →
  Relation.EqvGen (Via fun n => n ≠ .M3 ∧ ¬ D n) u (Full.gc u)

/-- Directed steps in full LK, with M3 and without the moves in `D`. -/
def FullTo (D : Move → Prop) : Prop := ∀ u : FPT, FGood u → u.Ordinary →
  Relation.ReflTransGen (Via fun n => ¬ D n) u (Full.gc u)

/-- Equalities in LK*W, through marked proofs of LK*W. -/
def WeakEq (D : Move → Prop) : Prop := ∀ w : WPT, WGood w → MixFree.PathIn Marked.MGood
  (fun p q => Via (fun n => n ≠ .M3 ∧ ¬ D n) (ofM p) (ofM q)) (Marked.embed w) (Marked.embed (Weak.gc w))

/-- Directed steps in LK*W, through marked proofs of LK*W. -/
def WeakTo (D : Move → Prop) : Prop := ∀ w : WPT, WGood w → Relation.ReflTransGen
  (fun p q : Marked.MPT => Via (fun n => ¬ D n) (ofM p) (ofM q)) (Marked.embed w)
  (Marked.embed (Weak.gc w))

lemma via_without (w : Via M p q) (h : ¬ M m) : StepWithout m p q := by
  induction w with
  | rule a r g => exact .rule (fun e => h (e ▸ a)) r g
  | ctx C _ i => exact .ctx C i

lemma eqvGen_mono {α : Type*} {r s : α → α → Prop} (h : ∀ a b, r a b → s a b) {a b : α}
    (e : Relation.EqvGen r a b) : Relation.EqvGen s a b := by
  induction e with
  | rel _ _ m => exact .rel _ _ (h _ _ m)
  | refl => exact .refl _
  | symm _ _ _ i => exact .symm _ _ i
  | trans _ _ _ _ _ i j => exact .trans _ _ _ i j

lemma eqvGen_of_to {α : Type*} {r : α → α → Prop} {a b : α} (e : Relation.ReflTransGen r a b) :
    Relation.EqvGen r a b := by
  induction e with
  | refl => exact .refl _
  | tail _ m i => exact .trans _ _ _ i (.rel _ _ m)

/-- **C1. Every move is needed**, in full LK and in LK*W, for equalities and for directed steps. -/
theorem c1 (h : m ≠ .M3) : ¬ FullEq (· = m) ∧ ¬ FullTo (· = m) ∧ ¬ WeakEq (· = m) ∧
    ¬ WeakTo (· = m) := by
  obtain ⟨u,g,o,n⟩ := G12.c1 h
  obtain ⟨w,gw,nw⟩ := c1_weak h
  have out {M : Move → Prop} (k : ¬ M m) (e : Relation.EqvGen
      (fun p q : Marked.MPT => Via M (ofM p) (ofM q)) (Marked.embed w) (Marked.embed (Weak.gc w))) :
      False := by
    refine nw ?_
    rw [gc_ofW gw]
    suffices ∀ a b : Marked.MPT, Relation.EqvGen (fun p q : Marked.MPT => Via M (ofM p) (ofM q)) a b →
        Relation.EqvGen (StepWithout m) (ofM a) (ofM b) from this _ _ e
    intro a b e
    induction e with
    | rel _ _ s => exact .rel _ _ (via_without s k)
    | refl => exact .refl _
    | symm _ _ _ i => exact .symm _ _ i
    | trans _ _ _ _ _ i j => exact .trans _ _ _ i j
  refine ⟨fun f => ?_,fun f => ?_,fun f => ?_,fun f => ?_⟩
  · exact n (eqvGen_mono (fun _ _ s => via_without s (by simp)) (f u g o))
  · exact n (eqvGen_mono (fun _ _ s => via_without s (by simp)) (eqvGen_of_to (f u g o)))
  · obtain ⟨a,b,e⟩ := f w gw
    refine out (M := fun n => n ≠ .M3 ∧ ¬ n = m) (by simp) ?_
    suffices ∀ x y : Subtype Marked.MGood, Relation.EqvGen (fun a b : Subtype Marked.MGood =>
        Via (fun n => n ≠ .M3 ∧ ¬ n = m) (ofM a.1) (ofM b.1)) x y → Relation.EqvGen
        (fun p q : Marked.MPT => Via (fun n => n ≠ .M3 ∧ ¬ n = m) (ofM p) (ofM q)) x.1 y.1 from
      this _ _ e
    intro x y e
    induction e with
    | rel _ _ s => exact .rel _ _ s
    | refl => exact .refl _
    | symm _ _ _ i => exact .symm _ _ i
    | trans _ _ _ _ _ i j => exact .trans _ _ _ i j
  · exact out (by simp) (eqvGen_of_to (f w gw))

/-- No compound identity occurs. These are the trees `ofM m`. -/
def Literal : FPT → Prop
  | .ident .. => False
  | .ax .. | .star => True
  | .un _ _ p | .wk _ _ p | .mark _ p => Literal p
  | .and _ p q | .mix p q => Literal p ∧ Literal q

lemma literal_ofM (a : Marked.MPT) : Literal (ofM a) := by
  induction a with
  | ax | star => trivial
  | un _ _ _ i | wk _ _ _ i | mark _ _ i => exact i
  | and _ _ _ i j | mix _ _ i j => exact ⟨i,j⟩

lemma Literal.exists (h : Literal t) : ∃ a, t = ofM a := by
  induction t with
  | ax a b n => exact ⟨.ax a b n,rfl⟩
  | star => exact ⟨.star,rfl⟩
  | ident => exact h.elim
  | un r x p i => obtain ⟨a,rfl⟩ := i h; exact ⟨.un r x a,rfl⟩
  | wk x A p i => obtain ⟨a,rfl⟩ := i h; exact ⟨.wk x A a,rfl⟩
  | mark x p i => obtain ⟨a,rfl⟩ := i h; exact ⟨.mark x a,rfl⟩
  | and x p q i j =>
    obtain ⟨a,rfl⟩ := i h.1; obtain ⟨b,rfl⟩ := j h.2; exact ⟨.and x a b,rfl⟩
  | mix p q i j =>
    obtain ⟨a,rfl⟩ := i h.1; obtain ⟨b,rfl⟩ := j h.2; exact ⟨.mix a b,rfl⟩

lemma literal_readdress (σ : Addr → Addr) (t : FPT) : Literal (t.readdress σ) ↔ Literal t := by
  induction t <;> simp only [FPT.readdress, Literal, *]

lemma literal_marks (l : List Addr) (t : FPT) : Literal (marks l t) ↔ Literal t := by
  induction l with
  | nil => rfl
  | cons _ _ i => exact i

/-- A directed step creates no compound identity. -/
lemma Literal.step (s : LStep p q) (h : Literal p) : Literal q := by
  induction s with
  | rule m _ => cases m <;> simp_all [Literal,literal_readdress,literal_marks,axPad,idPad]
  | ctx C _ i =>
    induction C with
    | hole => exact i h
    | un _ _ _ k | wk _ _ _ k | mark _ _ k => exact k h
    | andL _ _ _ k | mixL _ _ k => exact ⟨k h.1,h.2⟩
    | andR _ _ _ k | mixR _ _ k => exact ⟨h.1,k h.2⟩

/-- Directed steps from a proof of LK*W stay in LK*W. -/
lemma lred_ofM {a : Marked.MPT} (e : LRed (ofM a) t) : ∃ b, t = ofM b ∧ Relation.ReflTransGen
    (fun p q : Marked.MPT => LStep (ofM p) (ofM q)) a b := by
  induction e with
  | refl => exact ⟨a,rfl,.refl⟩
  | tail _ s i =>
    obtain ⟨b,rfl,r⟩ := i
    obtain ⟨c,rfl⟩ := ((literal_ofM b).step s).exists
    exact ⟨c,rfl,r.tail s⟩

lemma ofM_injective : Function.Injective ofM := by
  intro a
  induction a with
  | ax | star => intro b e; cases b <;> cases e; rfl
  | un _ _ _ i | wk _ _ _ i =>
    intro b e
    cases b <;> try cases e
    obtain ⟨rfl,rfl,k⟩ := by simpa [ofM] using e
    rw [i k]
  | mark _ _ i =>
    intro b e
    cases b <;> try cases e
    obtain ⟨rfl,k⟩ := by simpa [ofM] using e
    rw [i k]
  | and _ _ _ i j =>
    intro b e
    cases b <;> try cases e
    obtain ⟨rfl,k,l⟩ := by simpa [ofM] using e
    rw [i k,j l]
  | mix _ _ i j =>
    intro b e
    cases b <;> try cases e
    obtain ⟨k,l⟩ := by simpa [ofM] using e
    rw [i k,j l]

/-- **Nothing deleted: all four answers are yes.** These are Theorems L′ and L, row c7 of G12, and
Theorem L read inside LK*W. -/
theorem c1_base : FullEq (fun _ => False) ∧ FullTo (fun _ => False) ∧ WeakEq (fun _ => False) ∧
    WeakTo (fun _ => False) := by
  refine ⟨fun u g o => ?_,fun u g o => ?_,fun w g => ?_,fun w g => ?_⟩
  · exact eqvGen_mono (fun _ _ s => (via_eq.mpr s).mono (by simp)) (theoremL'_F g o)
  · exact Relation.ReflTransGen.mono (fun _ _ s => (via_all.mpr s).mono (by simp)) _ _ (theoremL_F g o)
  · exact MixFree.PathIn.map (c7 w g) _root_.id (fun _ h => h)
      (fun m => (via_eq.mpr m).mono (by simp))
  · obtain ⟨b,e,r⟩ := lred_ofM (a := Marked.embed w) (theoremL_F_ofW g)
    obtain rfl := ofM_injective e
    exact Relation.ReflTransGen.mono (fun _ _ s => (via_all.mpr s).mono (by simp)) _ _ r

/-! ## D1: directed paths that do not end -/

/-- The two reversible directed steps: exchanges of two weakenings and of two marks. -/
inductive Turn : FPT → FPT → Prop where
  | ww {x y : Addr} {A B : Formula} {p : FPT} : Turn (.wk y B (.wk x A p)) (.wk x A (.wk y B p))
  | comm {x y : Addr} {p : FPT} : Turn (.mark y (.mark x p)) (.mark x (.mark y p))
  | ctx {p q : FPT} (C : Full.Context) : Turn p q → Turn (C.plug p) (C.plug q)

/-- The number of marks. -/
def markCount : FPT → ℕ
  | .ax .. | .ident .. | .star => 0
  | .mark _ t => markCount t + 1
  | .un _ _ t | .wk _ _ t => markCount t
  | .and _ p q | .mix p q => markCount p + markCount q

lemma markCount_plug (C : Full.Context) (h : markCount p = markCount q) :
    markCount (C.plug p) = markCount (C.plug q) := by
  induction C <;> simp_all [Full.Context.plug,markCount]

lemma Turn.marks (h : Turn p q) : markCount p = markCount q := by
  induction h with
  | ww => rfl
  | comm => rfl
  | ctx C _ i => exact markCount_plug C i

/-- **D1, first question.** An exchange of two weakenings can be undone by the next one, so the
directed rules do not end. -/
theorem ww_loop : ∃ p q, p ≠ q ∧ FGood p ∧ LStep p q ∧ LStep q p ∧ Turn p q ∧ Turn q p := by
  refine ⟨swing true,swing false,by simp [swing],swing_good _,swing_step true,swing_step false,?_,?_⟩
  · exact .ww
  · exact .ww

/-- `n` marks at one root. -/
def many (x : Addr) (t : FPT) : ℕ → FPT
  | 0 => t
  | n+1 => .mark x (many x t n)

lemma many_marks (x : Addr) (t : FPT) (n : ℕ) : markCount (many x t n) = markCount t + n := by
  induction n with
  | zero => rfl
  | succ n i => simp only [many,markCount,i]; omega

/-- A conjunction with a weakened premise. M1 marks the other premise again and again. -/
def grow (n : ℕ) : FPT :=
  .and [0] (.wk [0,0] pa (.ax [1] [2] 0)) (many [1,0] (.ax [1,0] [3] 0) n)

lemma many_concl (n : ℕ) : (many [1,0] (.ax [1,0] [3] 0) n).concl = (FPT.ax [1,0] [3] 0).concl ∧
    (many [1,0] (.ax [1,0] [3] 0) n).WF := by
  induction n with
  | zero => exact ⟨rfl,show ([1,0] : Addr) ≠ [3] by decide⟩
  | succ n i => exact ⟨i.1,i.2,by change (many _ _ n).concl _ ≠ none; rw [i.1]; simp [FPT.concl,axOp]⟩

lemma grow_good (n : ℕ) : FGood (grow n) := by
  have z : FGood (grow 0) := ofW_good good_M
  exact (plug_good (.andR [0] (.wk [0,0] pa (.ax [1] [2] 0)) .hole) (many_concl n).1
    (iff_of_true (many_concl n).2 (many_concl 0).2)).mpr z

/-- **D1, second question.** An infinite directed path without any exchange of weakenings or of
marks. Every step marks the same root once more, by M1. -/
theorem endless : ∃ f : ℕ → FPT, (∀ n, FGood (f n)) ∧ ∀ n, LStep (f n) (f (n+1)) ∧
    ¬ Turn (f n) (f (n+1)) := by
  refine ⟨grow,grow_good,fun n => ⟨.rule .m1R (grow_good n),fun h => ?_⟩⟩
  have := h.marks
  simp only [grow,markCount,many_marks] at this
  omega

/-- The same with finitely many proofs: M1 adds a mark and M2 removes it. -/
theorem endless_cycle : LStep (grow 1) (grow 2) ∧ LStep (grow 2) (grow 1) ∧
    ¬ Turn (grow 1) (grow 2) ∧ ¬ Turn (grow 2) (grow 1) := by
  refine ⟨.rule .m1R (grow_good 1),?_,fun h => ?_,fun h => ?_⟩
  · exact .ctx (.andR [0] (.wk [0,0] pa (.ax [1] [2] 0)) .hole) (.rule .m2idem (Context.good
      (C := .andR [0] (.wk [0,0] pa (.ax [1] [2] 0)) .hole) (grow_good 2)))
  all_goals
    have := h.marks
    simp only [grow,markCount,many_marks] at this
    omega

end PWS.LKStar.G13
