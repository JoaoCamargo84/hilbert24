import ProofsWithoutSyntax.LKStarG11TopMF

/-! # Simulation of the rotations and of the rules without `∗`, with units -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Weak.Marked.FreeMF

-- Contraction of constants is a local choice of calculus.
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [pol : Policy]

open PWS.LKStar.MixFree (PathIn)
open PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm PWS.LKStar.Units.Structural.MixFree
open PWS.LKStar.Units.Structural.Weak.Marked.Free

variable {Γ : ASeq} {p q t u v : MPT} {x y z : Addr} {A B D E : Formula} {r : URule}
  {l k j : List Addr} {σ : Addr → Addr} {n m : ℕ}

inductive Change (A B : Formula) (z : Addr) (l : List Addr) (u : MPT) :
    List Addr → MPT → Prop where
  | same {k : List Addr} {v : MPT} : l.Perm k → Walk u v → Change A B z l u k v
  | take {k : List Addr} {v : MPT} : (z::l).Perm k → Walk (.wk z (.conj A B) u) v →
      Change A B z l u k v
  | give {k : List Addr} {v : MPT} {x : Addr} : l.Perm (x::k) → Walk u (.wk x (.conj A B) v) →
      Change A B z l u k v

def Result (A B : Formula) (z : Addr) (l : List Addr) (u q : MPT) : Prop :=
  ∃ k v, Code A B q k v ∧ Change A B z l u k v

def Runs (A B : Formula) (p q : MPT) : Prop :=
  ∀ {l u z}, Code A B p l u → Safe p.concl (z::l) → Result A B z l u q

def Sim (A B : Formula) (p q : MPT) : Prop := Runs A B p q ∧ Runs A B q p

lemma Result.forward (c : Code A B p l u) (d : Code A B q k v) (h : MGood p)
    (s : Safe p.concl (z::l)) (e : l.Perm k) (a : Safe p.concl l → Route u v) : Result A B z l u q :=
  ⟨_,_,d,.same e (a s.tail (c.good h s.tail))⟩

lemma Result.backward (c : Code A B p l u) (h : MGood p)
    (s : Safe p.concl (z::k)) (e : l.Perm k) (a : Safe p.concl l → Route u v) : Result A B z k v p :=
  ⟨_,_,c,.same e.symm (a (s.tail.perm e.symm) (c.good h (s.tail.perm e.symm))).symm⟩

lemma Result.keep (d : Code A B q k v) (e : l.Perm k) (a : Walk u v) :
    Result A B z l u q := ⟨_,_,d,.same e a⟩

lemma Route.kmarkL (d : Indep x y) (m : p.concl y ≠ none) :
    Route (.mark y (K x A B p q)) (K x A B (.mark y p) q) :=
  (Route.rule (.m2andL (by simp [MPT.concl,addRoot,(d.cons_ne 0).symm,m])
    (d.cons_ne 0).symm)).trans (Route.rule (.m2wk (d.cons_ne 0).symm)).andL

lemma Route.kmarkR (d : Indep x y) (m : q.concl y ≠ none) :
    Route (.mark y (K x A B p q)) (K x A B p (.mark y q)) :=
  (Route.rule (.m2andR (by simp [MPT.concl,addRoot,(d.cons_ne 1).symm,m])
    (d.cons_ne 1).symm)).trans (Route.rule (.m2wk (d.cons_ne 1).symm)).andR

set_option maxHeartbeats 1600000 in
theorem rotation_sim (e : Rotation p q) : Sim A B p q := by
  have eq := e.sound.2.2.concl
  cases e with
  | uu d h =>
    constructor <;> intro l u z c s
    · cases c with
      | un c1 =>
        cases c1 with
        | un a =>
          refine Result.forward (.un (.un a)) (.un (.un a)) h s (by rfl) ?_
          intro _
          exact Route.perm (.uu d)
    · rw [eq] at s
      cases c with
      | un c1 =>
        cases c1 with
        | un a =>
          refine Result.backward (.un (.un a)) h s (by rfl) ?_
          intro _
          exact Route.perm (.uu d)
  | mixL h =>
    constructor <;> intro l u z c s
    · cases c with
      | @mix x _ _ _ _ _ _ c1 b =>
        cases c1 with
        | un a =>
          refine Result.forward (.mix (x:=x) (.un a) b) (.un (.mix (x:=x) a b)) h s (by rfl) ?_
          intro sf
          exact Route.kuL (sf.head _ (mix_ne_none_left h.mix.1.un_seq))
    · rw [eq] at s
      cases c with
      | un c1 =>
        cases c1 with
        | @mix x _ _ _ _ _ _ a b =>
          refine Result.backward (.mix (x:=x) (.un a) b) h s (by rfl) ?_
          intro sf
          exact Route.kuL (sf.head _ (mix_ne_none_left h.mix.1.un_seq))
  | mixR h =>
    constructor <;> intro l u z c s
    · cases c with
      | @mix x _ _ _ _ _ _ a c1 =>
        cases c1 with
        | un b =>
          refine Result.forward (.mix (x:=x) a (.un b)) (.un (.mix (x:=x) a b)) h s (by rfl) ?_
          intro sf
          exact Route.kuR (sf.head _ (mix_ne_none_right h.mix.2.un_seq))
    · rw [eq] at s
      cases c with
      | un c1 =>
        cases c1 with
        | @mix x _ _ _ _ _ _ a b =>
          refine Result.backward (.mix (x:=x) a (.un b)) h s (by rfl) ?_
          intro sf
          exact Route.kuR (sf.head _ (mix_ne_none_right h.mix.2.un_seq))
  | andL d h =>
    constructor <;> intro l u z c s
    · cases c with
      | and c1 b =>
        cases c1 with
        | un a =>
          refine Result.forward (.and (.un a) b) (.un (.and a b)) h s (by rfl) ?_
          intro _
          exact Route.perm (.andL d)
    · rw [eq] at s
      cases c with
      | un c1 =>
        cases c1 with
        | and a b =>
          refine Result.backward (.and (.un a) b) h s (by rfl) ?_
          intro _
          exact Route.perm (.andL d)
  | andR d h =>
    constructor <;> intro l u z c s
    · cases c with
      | and a c1 =>
        cases c1 with
        | un b =>
          refine Result.forward (.and a (.un b)) (.un (.and a b)) h s (by rfl) ?_
          intro _
          exact Route.perm (.andR d)
    · rw [eq] at s
      cases c with
      | un c1 =>
        cases c1 with
        | and a b =>
          refine Result.backward (.and a (.un b)) h s (by rfl) ?_
          intro _
          exact Route.perm (.andR d)
  | aa00 d m h =>
    constructor <;> intro l u z c s
    · cases c with
      | and c1 c3 =>
        cases c1 with
        | and a b =>
          refine Result.forward (.and (.and a b) c3) (.and (.and a c3) b) h s (by slot_perm) ?_
          intro sf
          exact Route.perm (.aa00 d (a.live h.and.1.and.1 ((sf.andL h).left.andL h.and.1).left m))
    · rw [eq] at s
      cases c with
      | and c1 b =>
        cases c1 with
        | and a c3 =>
          refine Result.backward (.and (.and a b) c3) h s (by slot_perm) ?_
          intro sf
          exact Route.perm (.aa00 d (a.live h.and.1.and.1 ((sf.andL h).left.andL h.and.1).left m))
  | aa01 d m h =>
    constructor <;> intro l u z c s
    · cases c with
      | and c1 c3 =>
        cases c1 with
        | and a b =>
          refine Result.forward (.and (.and a b) c3) (.and a (.and b c3)) h s (by slot_perm) ?_
          intro sf
          exact Route.perm (.aa01 d (b.live h.and.1.and.2 ((sf.andL h).left.andR h.and.1).right m))
    · rw [eq] at s
      cases c with
      | and a c1 =>
        cases c1 with
        | and b c3 =>
          refine Result.backward (.and (.and a b) c3) h s (by slot_perm) ?_
          intro sf
          exact Route.perm (.aa01 d (b.live h.and.1.and.2 ((sf.andL h).left.andR h.and.1).right m))
  | aa10 d m h =>
    constructor <;> intro l u z c s
    · cases c with
      | and c3 c1 =>
        cases c1 with
        | and a b =>
          refine Result.forward (.and c3 (.and a b)) (.and (.and c3 a) b) h s (by slot_perm) ?_
          intro sf
          exact Route.perm (.aa10 d (a.live h.and.2.and.1 ((sf.andR h).right.andL h.and.2).left m))
    · rw [eq] at s
      cases c with
      | and c1 b =>
        cases c1 with
        | and c3 a =>
          refine Result.backward (.and c3 (.and a b)) h s (by slot_perm) ?_
          intro sf
          exact Route.perm (.aa10 d (a.live h.and.2.and.1 ((sf.andR h).right.andL h.and.2).left m))
  | aa11 d m h =>
    constructor <;> intro l u z c s
    · cases c with
      | and c3 c1 =>
        cases c1 with
        | and a b =>
          refine Result.forward (.and c3 (.and a b)) (.and a (.and c3 b)) h s (by slot_perm) ?_
          intro sf
          exact Route.perm (.aa11 d (b.live h.and.2.and.2 ((sf.andR h).right.andR h.and.2).right m))
    · rw [eq] at s
      cases c with
      | and a c1 =>
        cases c1 with
        | and c3 b =>
          refine Result.backward (.and c3 (.and a b)) h s (by slot_perm) ?_
          intro sf
          exact Route.perm (.aa11 d (b.live h.and.2.and.2 ((sf.andR h).right.andR h.and.2).right m))
  | ma00 h =>
    constructor <;> intro l u z c s
    · cases c with
      | @mix x _ _ _ _ _ _ c1 c3 =>
        cases c1 with
        | and a b =>
          refine Result.forward (.mix (x:=x) (.and a b) c3) (.and (.mix (x:=x) a c3) b) h s (by slot_perm) ?_
          intro sf
          exact Route.ma00 (sf.head _ (mix_ne_none_left h.mix.1.and_self))
    · rw [eq] at s
      cases c with
      | and c1 b =>
        cases c1 with
        | @mix x _ _ _ _ _ _ a c3 =>
          refine Result.backward (.mix (x:=x) (.and a b) c3) h s (by slot_perm) ?_
          intro sf
          exact Route.ma00 (sf.head _ (mix_ne_none_left h.mix.1.and_self))
  | ma01 h =>
    constructor <;> intro l u z c s
    · cases c with
      | @mix x _ _ _ _ _ _ c1 c3 =>
        cases c1 with
        | and a b =>
          refine Result.forward (.mix (x:=x) (.and a b) c3) (.and a (.mix (x:=x) b c3)) h s (by slot_perm) ?_
          intro sf
          exact Route.ma01 (sf.head _ (mix_ne_none_left h.mix.1.and_self))
    · rw [eq] at s
      cases c with
      | and a c1 =>
        cases c1 with
        | @mix x _ _ _ _ _ _ b c3 =>
          refine Result.backward (.mix (x:=x) (.and a b) c3) h s (by slot_perm) ?_
          intro sf
          exact Route.ma01 (sf.head _ (mix_ne_none_left h.mix.1.and_self))
  | ma10 h =>
    constructor <;> intro l u z c s
    · cases c with
      | @mix x _ _ _ _ _ _ c3 c1 =>
        cases c1 with
        | and a b =>
          refine Result.forward (.mix (x:=x) c3 (.and a b)) (.and (.mix (x:=x) c3 a) b) h s (by slot_perm) ?_
          intro sf
          exact Route.ma10 (sf.head _ (mix_ne_none_right h.mix.2.and_self))
    · rw [eq] at s
      cases c with
      | and c1 b =>
        cases c1 with
        | @mix x _ _ _ _ _ _ c3 a =>
          refine Result.backward (.mix (x:=x) c3 (.and a b)) h s (by slot_perm) ?_
          intro sf
          exact Route.ma10 (sf.head _ (mix_ne_none_right h.mix.2.and_self))
  | ma11 h =>
    constructor <;> intro l u z c s
    · cases c with
      | @mix x _ _ _ _ _ _ c3 c1 =>
        cases c1 with
        | and a b =>
          refine Result.forward (.mix (x:=x) c3 (.and a b)) (.and a (.mix (x:=x) c3 b)) h s (by slot_perm) ?_
          intro sf
          exact Route.ma11 (sf.head _ (mix_ne_none_right h.mix.2.and_self))
    · rw [eq] at s
      cases c with
      | and a c1 =>
        cases c1 with
        | @mix x _ _ _ _ _ _ c3 b =>
          refine Result.backward (.mix (x:=x) c3 (.and a b)) h s (by slot_perm) ?_
          intro sf
          exact Route.ma11 (sf.head _ (mix_ne_none_right h.mix.2.and_self))
  | mixComm h =>
    constructor <;> intro l u z c s
    · cases c with
      | @mix x _ _ _ _ _ _ a b =>
        refine Result.forward (.mix (x:=x) a b) (.mix (x:=x) b a) h s (by slot_perm) ?_
        intro _
        exact swapK
    · rw [eq] at s
      cases c with
      | @mix x _ _ _ _ _ _ b a =>
        refine Result.backward (.mix (x:=x) a b) h s (by slot_perm) ?_
        intro _
        exact swapK
  | mixAssoc h =>
    constructor <;> intro l u z c s
    · cases c with
      | @mix x _ _ _ _ _ _ c1 c3 =>
        cases c1 with
        | @mix y _ _ _ _ _ _ a b =>
          refine Result.forward (.mix (x:=x) (.mix (x:=y) a b) c3) (.mix (x:=y) a (.mix (x:=x) b c3)) h s (by slot_perm) ?_
          intro sf
          exact Route.kk01 (sf.sep y (by simp))
    · rw [eq] at s
      cases c with
      | @mix y _ _ _ _ _ _ a c1 =>
        cases c1 with
        | @mix x _ _ _ _ _ _ b c3 =>
          refine Result.backward (.mix (x:=x) (.mix (x:=y) a b) c3) h s (by slot_perm) ?_
          intro sf
          exact Route.kk01 (sf.sep y (by simp))
  | @ctrComm x t h =>
    constructor <;> intro l u z c s
    · cases c with
      | un a =>
        have f : Fixes (commMap x) l :=
          s.tail.fixes h.un_seq (fun _ n => stemMap_of_not _ n)
        exact Result.forward (.un a) (.un (a.readdress f)) h s .rfl
          (fun _ => Route.perm .ctrComm)
    · rw [eq] at s
      cases c with
      | un a =>
        have f : Fixes (commMap x) l :=
          s.tail.fixes h.un_seq (fun _ n => stemMap_of_not _ n)
        obtain ⟨_,b,rfl⟩ := a.of_readdress f
        exact Result.backward (.un b) h s .rfl (fun _ => Route.perm .ctrComm)
  | @ctrAssoc x t h =>
    constructor <;> intro l u z c s
    · cases c with
      | un t =>
        cases t with
        | un a =>
          have f : Fixes (assocMap x) l :=
            s.tail.fixes h.un_seq (fun _ n => stemMap_of_not _ n)
          exact Result.forward (.un (.un a)) (.un (.un (a.readdress f))) h s .rfl
            (fun _ => Route.perm .ctrAssoc)
    · rw [eq] at s
      cases c with
      | un t =>
        cases t with
        | un a =>
          have f : Fixes (assocMap x) l :=
            s.tail.fixes h.un_seq (fun _ n => stemMap_of_not _ n)
          obtain ⟨_,b,rfl⟩ := a.of_readdress f
          exact Result.backward (.un (.un b)) h s .rfl (fun _ => Route.perm .ctrAssoc)

set_option maxHeartbeats 2400000 in
theorem rule_sim (e : FRule p q) (h : MGood p) : Sim A B p q := by
  have eq := (e.law h).2.1
  cases e with
  | @o2 x D p d i b =>
    constructor <;> intro l u z c s
    · cases c with
      | un a =>
        cases a with
        | wk a =>
          have f : Fixes (dropCopy x i) l :=
            s.tail.fixes h.un_seq (fun _ n => drop_out n)
          exact Result.forward (.un (.wk a)) (a.readdress f) h s .rfl
            (fun _ => Route.rule (.o2 b) (by simp [mMixes]))
    · rw [eq] at s
      have f : Fixes (dropCopy x i) l := s.tail.fixes h.un_seq (fun _ n => drop_out n)
      obtain ⟨_,a,rfl⟩ := c.of_readdress f
      exact Result.backward (.un (.wk a)) h s .rfl
        (fun _ => Route.rule (.o2 b) (by simp [mMixes]))
  | o4 =>
    constructor <;> intro l u z c s
    · have w := c.spare h s
      cases c with
      | and a b =>
        cases a with
        | wk a =>
          cases b with
          | wk b =>
            exact ⟨_,_,.wk (.mix (x:=z) a b),.take .rfl (Route.exchange w)⟩
    · have w := c.good ((Rule.law .o4 h).1 |> fun w => ⟨w,(Rule.law .o4 h).2.1 ▸ h.2⟩) s.tail
      cases c with
      | wk a =>
        cases a with
        | @mix y _ _ _ _ _ _ a b =>
          exact ⟨_,_,.and (.wk a) (.wk b),.give (x:=y) .rfl
            (Route.exchange w)⟩
  | @m2un x r p =>
    constructor <;> intro l u z c s
    · cases c with
      | mark a =>
        cases a with
        | un a =>
          exact Result.forward (.mark (.un a)) (.un (a.marks _)) h s .rfl
            (fun _ => Route.rule .m2un (by simp [mMixes]))
    · rw [eq] at s
      cases c with
      | un a =>
        obtain ⟨_,b,rfl⟩ := a.of_marks
        exact Result.backward (.mark (.un b)) h s .rfl
          (fun _ => Route.rule .m2un (by simp [mMixes]))
  | ww =>
    constructor <;> intro l u z c s
    · cases c with
      | wk c1 =>
        cases c1 with
        | wk a =>
          refine Result.forward (.wk (.wk a)) (.wk (.wk a)) h s (by rfl) ?_
          intro _
          exact Route.rule (.ww)
    · rw [eq] at s
      cases c with
      | wk c1 =>
        cases c1 with
        | wk a =>
          refine Result.backward (.wk (.wk a)) h s (by rfl) ?_
          intro _
          exact Route.rule (.ww)
  | wun n =>
    constructor <;> intro l u z c s
    · cases c with
      | un c1 =>
        cases c1 with
        | wk a =>
          refine Result.forward (.un (.wk a)) (.wk (.un a)) h s (by rfl) ?_
          intro _
          exact Route.rule (.wun n)
    · rw [eq] at s
      cases c with
      | wk c1 =>
        cases c1 with
        | un a =>
          refine Result.backward (.un (.wk a)) h s (by rfl) ?_
          intro _
          exact Route.rule (.wun n)
  | wmixL =>
    constructor <;> intro l u z c s
    · cases c with
      | @mix x _ _ _ _ _ _ c1 b =>
        cases c1 with
        | wk a =>
          refine Result.forward (.mix (x:=x) (.wk a) b) (.wk (.mix (x:=x) a b)) h s (by rfl) ?_
          intro sf
          exact Route.kwL (sf.head _ (mix_ne_none_left h.mix.1.wk_self)).symm
    · rw [eq] at s
      cases c with
      | wk c1 =>
        cases c1 with
        | @mix x _ _ _ _ _ _ a b =>
          refine Result.backward (.mix (x:=x) (.wk a) b) h s (by rfl) ?_
          intro sf
          exact Route.kwL (sf.head _ (mix_ne_none_left h.mix.1.wk_self)).symm
  | wmixR =>
    constructor <;> intro l u z c s
    · cases c with
      | @mix x _ _ _ _ _ _ a c1 =>
        cases c1 with
        | wk b =>
          refine Result.forward (.mix (x:=x) a (.wk b)) (.wk (.mix (x:=x) a b)) h s (by rfl) ?_
          intro sf
          exact Route.kwR (sf.head _ (mix_ne_none_right h.mix.2.wk_self)).symm
    · rw [eq] at s
      cases c with
      | wk c1 =>
        cases c1 with
        | @mix x _ _ _ _ _ _ a b =>
          refine Result.backward (.mix (x:=x) a (.wk b)) h s (by rfl) ?_
          intro sf
          exact Route.kwR (sf.head _ (mix_ne_none_right h.mix.2.wk_self)).symm
  | wandL n =>
    constructor <;> intro l u z c s
    · cases c with
      | and c1 b =>
        cases c1 with
        | wk a =>
          refine Result.forward (.and (.wk a) b) (.wk (.and a b)) h s (by rfl) ?_
          intro _
          exact Route.rule (.wandL n)
    · rw [eq] at s
      cases c with
      | wk c1 =>
        cases c1 with
        | and a b =>
          refine Result.backward (.and (.wk a) b) h s (by rfl) ?_
          intro _
          exact Route.rule (.wandL n)
  | wandR n =>
    constructor <;> intro l u z c s
    · cases c with
      | and a c1 =>
        cases c1 with
        | wk b =>
          refine Result.forward (.and a (.wk b)) (.wk (.and a b)) h s (by rfl) ?_
          intro _
          exact Route.rule (.wandR n)
    · rw [eq] at s
      cases c with
      | wk c1 =>
        cases c1 with
        | and a b =>
          refine Result.backward (.and a (.wk b)) h s (by rfl) ?_
          intro _
          exact Route.rule (.wandR n)
  | o3a =>
    constructor <;> intro l u z c s
    · cases c with
      | un c1 =>
        cases c1 with
        | wk a =>
          refine Result.forward (.un (.wk a)) (.un a) h s (by rfl) ?_
          intro _
          exact Route.rule (.o3a)
    · rw [eq] at s
      cases c with
      | un a =>
        refine Result.backward (.un (.wk a)) h s (by rfl) ?_
        intro _
        exact Route.rule (.o3a)
  | o3b =>
    constructor <;> intro l u z c s
    · cases c with
      | un c1 =>
        cases c1 with
        | wk a =>
          refine Result.forward (.un (.wk a)) (.un a) h s (by rfl) ?_
          intro _
          exact Route.rule (.o3b)
    · rw [eq] at s
      cases c with
      | un a =>
        refine Result.backward (.un (.wk a)) h s (by rfl) ?_
        intro _
        exact Route.rule (.o3b)
  | o3c =>
    constructor <;> intro l u z c s
    · cases c with
      | un c1 =>
        cases c1 with
        | wk a =>
          refine Result.forward (.un (.wk a)) (.wk a) h s (by rfl) ?_
          intro _
          exact Route.rule (.o3c)
    · rw [eq] at s
      cases c with
      | wk a =>
        refine Result.backward (.un (.wk a)) h s (by rfl) ?_
        intro _
        exact Route.rule (.o3c)
  | o3d =>
    constructor <;> intro l u z c s
    · cases c with
      | un c1 =>
        cases c1 with
        | wk a =>
          refine Result.forward (.un (.wk a)) (.wk a) h s (by rfl) ?_
          intro _
          exact Route.rule (.o3d)
    · rw [eq] at s
      cases c with
      | wk a =>
        refine Result.backward (.un (.wk a)) h s (by rfl) ?_
        intro _
        exact Route.rule (.o3d)
  | m2side n =>
    constructor <;> intro l u z c s
    · cases c with
      | mark c1 =>
        cases c1 with
        | un a =>
          refine Result.forward (.mark (.un a)) (.un (.mark a)) h s (by rfl) ?_
          intro _
          exact Route.rule (.m2side n)
    · rw [eq] at s
      cases c with
      | un c1 =>
        cases c1 with
        | mark a =>
          refine Result.backward (.mark (.un a)) h s (by rfl) ?_
          intro _
          exact Route.rule (.m2side n)
  | m2wk n =>
    constructor <;> intro l u z c s
    · cases c with
      | mark c1 =>
        cases c1 with
        | wk a =>
          refine Result.forward (.mark (.wk a)) (.wk (.mark a)) h s (by rfl) ?_
          intro _
          exact Route.rule (.m2wk n)
    · rw [eq] at s
      cases c with
      | wk c1 =>
        cases c1 with
        | mark a =>
          refine Result.backward (.mark (.wk a)) h s (by rfl) ?_
          intro _
          exact Route.rule (.m2wk n)
  | m2and =>
    constructor <;> intro l u z c s
    · cases c with
      | mark c1 =>
        cases c1 with
        | and a b =>
          refine Result.forward (.mark (.and a b)) (.and (.mark a) (.mark b)) h s (by rfl) ?_
          intro _
          exact Route.rule (.m2and)
    · rw [eq] at s
      cases c with
      | and c1 c2 =>
        cases c1 with
        | mark a =>
          cases c2 with
          | mark b =>
            refine Result.backward (.mark (.and a b)) h s (by rfl) ?_
            intro _
            exact Route.rule (.m2and)
  | m2mixL m =>
    constructor <;> intro l u z c s
    · cases c with
      | mark c1 =>
        cases c1 with
        | @mix x _ _ _ _ _ _ a b =>
          refine Result.forward (.mark (.mix (x:=x) a b)) (.mix (x:=x) (.mark a) b) h s (by rfl) ?_
          intro sf
          exact Route.kmarkL (sf.mark.head _ h.1.2) (a.live h.mark.mix.1 sf.mark.tail.mixL.left m)
    · rw [eq] at s
      cases c with
      | @mix x _ _ _ _ _ _ c1 b =>
        cases c1 with
        | mark a =>
          refine Result.backward (.mark (.mix (x:=x) a b)) h s (by rfl) ?_
          intro sf
          exact Route.kmarkL (sf.mark.head _ h.1.2) (a.live h.mark.mix.1 sf.mark.tail.mixL.left m)
  | m2andL m n =>
    constructor <;> intro l u z c s
    · cases c with
      | mark c1 =>
        cases c1 with
        | and a b =>
          refine Result.forward (.mark (.and a b)) (.and (.mark a) b) h s (by rfl) ?_
          intro sf
          exact Route.rule (.m2andL (a.live h.mark.and.1 (sf.mark.andL h.mark).left m) n)
    · rw [eq] at s
      cases c with
      | and c1 b =>
        cases c1 with
        | mark a =>
          refine Result.backward (.mark (.and a b)) h s (by rfl) ?_
          intro sf
          exact Route.rule (.m2andL (a.live h.mark.and.1 (sf.mark.andL h.mark).left m) n)
  | m2mixR m =>
    constructor <;> intro l u z c s
    · cases c with
      | mark c1 =>
        cases c1 with
        | @mix x _ _ _ _ _ _ a b =>
          refine Result.forward (.mark (.mix (x:=x) a b)) (.mix (x:=x) a (.mark b)) h s (by rfl) ?_
          intro sf
          exact Route.kmarkR (sf.mark.head _ h.1.2) (b.live h.mark.mix.2 sf.mark.tail.mixR.right m)
    · rw [eq] at s
      cases c with
      | @mix x _ _ _ _ _ _ a c1 =>
        cases c1 with
        | mark b =>
          refine Result.backward (.mark (.mix (x:=x) a b)) h s (by rfl) ?_
          intro sf
          exact Route.kmarkR (sf.mark.head _ h.1.2) (b.live h.mark.mix.2 sf.mark.tail.mixR.right m)
  | m2andR m n =>
    constructor <;> intro l u z c s
    · cases c with
      | mark c1 =>
        cases c1 with
        | and a b =>
          refine Result.forward (.mark (.and a b)) (.and a (.mark b)) h s (by rfl) ?_
          intro sf
          exact Route.rule (.m2andR (b.live h.mark.and.2 (sf.mark.andR h.mark).right m) n)
    · rw [eq] at s
      cases c with
      | and a c1 =>
        cases c1 with
        | mark b =>
          refine Result.backward (.mark (.and a b)) h s (by rfl) ?_
          intro sf
          exact Route.rule (.m2andR (b.live h.mark.and.2 (sf.mark.andR h.mark).right m) n)
  | m2comm =>
    constructor <;> intro l u z c s
    · cases c with
      | mark c1 =>
        cases c1 with
        | mark a =>
          refine Result.forward (.mark (.mark a)) (.mark (.mark a)) h s (by rfl) ?_
          intro _
          exact Route.rule (.m2comm)
    · rw [eq] at s
      cases c with
      | mark c1 =>
        cases c1 with
        | mark a =>
          refine Result.backward (.mark (.mark a)) h s (by rfl) ?_
          intro _
          exact Route.rule (.m2comm)
  | m2idem =>
    constructor <;> intro l u z c s
    · cases c with
      | mark c1 =>
        cases c1 with
        | mark a =>
          refine Result.forward (.mark (.mark a)) (.mark a) h s (by rfl) ?_
          intro _
          exact Route.rule (.m2idem)
    · rw [eq] at s
      cases c with
      | mark a =>
        refine Result.backward (.mark (.mark a)) h s (by rfl) ?_
        intro _
        exact Route.rule (.m2idem)
  | m3 =>
    constructor <;> intro l u z c s
    · cases c with
      | mark c1 =>
        cases c1 with
        | wk a =>
          refine Result.forward (.mark (.wk a)) (.wk a) h s (by rfl) ?_
          intro _
          exact Route.rule (.m3)
    · rw [eq] at s
      cases c with
      | wk a =>
        refine Result.backward (.mark (.wk a)) h s (by rfl) ?_
        intro _
        exact Route.rule (.m3)
  | m1L =>
    constructor <;> intro l u z c s
    · cases c with
      | and a c1 =>
        cases c1 with
        | wk b =>
          refine Result.forward (.and a (.wk b)) (.and (.mark a) (.wk b)) h s (by rfl) ?_
          intro _
          exact Route.rule (.m1L)
    · rw [eq] at s
      cases c with
      | and c1 c2 =>
        cases c1 with
        | mark a =>
          cases c2 with
          | wk b =>
            refine Result.backward (.and a (.wk b)) h s (by rfl) ?_
            intro _
            exact Route.rule (.m1L)
  | m1R =>
    constructor <;> intro l u z c s
    · cases c with
      | and c1 b =>
        cases c1 with
        | wk a =>
          refine Result.forward (.and (.wk a) b) (.and (.wk a) (.mark b)) h s (by rfl) ?_
          intro _
          exact Route.rule (.m1R)
    · rw [eq] at s
      cases c with
      | and c1 c2 =>
        cases c1 with
        | wk a =>
          cases c2 with
          | mark b =>
            refine Result.backward (.and (.wk a) b) h s (by rfl) ?_
            intro _
            exact Route.rule (.m1R)
  | m6L =>
    constructor <;> intro l u z c s
    · cases c with
      | and a c1 =>
        cases c1 with
        | mark b =>
          refine Result.forward (.and a (.mark b)) (.and (.mark a) (.mark b)) h s (by rfl) ?_
          intro _
          exact Route.rule (.m6L)
    · rw [eq] at s
      cases c with
      | and c1 c2 =>
        cases c1 with
        | mark a =>
          cases c2 with
          | mark b =>
            refine Result.backward (.and a (.mark b)) h s (by rfl) ?_
            intro _
            exact Route.rule (.m6L)
  | m6R =>
    constructor <;> intro l u z c s
    · cases c with
      | and c1 b =>
        cases c1 with
        | mark a =>
          refine Result.forward (.and (.mark a) b) (.and (.mark a) (.mark b)) h s (by rfl) ?_
          intro _
          exact Route.rule (.m6R)
    · rw [eq] at s
      cases c with
      | and c1 c2 =>
        cases c1 with
        | mark a =>
          cases c2 with
          | mark b =>
            refine Result.backward (.and (.mark a) b) h s (by rfl) ?_
            intro _
            exact Route.rule (.m6R)
  | flip =>
    constructor <;> intro l u z c s
    · cases c with
      | mark a => cases a; exact Result.keep (.mark .ax) .rfl (Walk.rule .flip h)
    · cases c with
      | mark a => cases a; exact Result.keep (.mark .ax) .rfl (Walk.rule .flip h).symm
  | exch =>
    constructor <;> intro l u z c s
    · cases c with
      | wk a => cases a with
        | wk a => cases a with
          | mark a => cases a; exact Result.keep (.wk (.wk (.mark .ax))) .rfl (Walk.rule .exch h)
    · cases c with
      | wk a => cases a with
        | wk a => cases a with
          | mark a => cases a; exact Result.keep (.wk (.wk (.mark .ax))) .rfl (Walk.rule .exch h).symm
  | @absorb x y n p =>
    constructor <;> intro l u z c s
    · have w := c.good h s.tail
      cases c with
      | @mix y _ _ _ _ _ _ a b =>
        cases a with
        | mark a => cases a; exact ⟨_,_,.wk (.wk b),.give (x:=y) .rfl (Route.absorb w)⟩
    · rw [eq] at s
      cases c with
      | wk a => cases a with
        | wk b =>
          have d := Code.mix (x:=z) (Code.mark (x:=x) (Code.ax (x:=x) (y:=y) (n:=n))) b
          exact ⟨_,_,d,.take .rfl (Walk.symm (Route.absorb (d.good h s)))⟩
  | exchT =>
    constructor <;> intro l u z c s
    · cases c with
      | wk a => cases a with
        | mark a => cases a; exact Result.keep (.wk (.wk (.mark .truth))) .rfl (Walk.rule .exchT h)
    · cases c with
      | wk a => cases a with
        | wk a => cases a with
          | mark a => cases a; exact Result.keep (.wk (.mark .ax)) .rfl (Walk.rule .exchT h).symm
  | exchTT =>
    constructor <;> intro l u z c s
    · cases c with
      | wk a => cases a with
        | mark a => cases a; exact Result.keep (.wk (.mark .truth)) .rfl (Walk.rule .exchTT h)
    · cases c with
      | wk a => cases a with
        | mark a => cases a; exact Result.keep (.wk (.mark .truth)) .rfl (Walk.rule .exchTT h).symm
  | @absorbT x p =>
    constructor <;> intro l u z c s
    · have w := c.good h s.tail
      cases c with
      | @mix y _ _ _ _ _ _ a b =>
        cases a with
        | mark a => cases a; exact ⟨_,_,.wk b,.give (x:=y) .rfl (Route.absorbT w)⟩
    · rw [eq] at s
      cases c with
      | wk b =>
        have d := Code.mix (x:=z) (Code.mark (x:=x) (Code.truth (x:=x))) b
        exact ⟨_,_,d,.take .rfl (Walk.symm (Route.absorbT (d.good h s)))⟩

end PWS.LKStar.Units.Structural.Weak.Marked.FreeMF
