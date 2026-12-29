import ProofsWithoutSyntax.LKStarUnitMFSim

/-! # Simulating root rotations in both directions -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Weak.Marked

-- Contraction of constants is a local choice of calculus.
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [pol : Policy]

open PWS.LKStar.MixFree (PathIn)
open PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm PWS.LKStar.Units.Structural.MixFree

variable {Γ : ASeq} {p q t u v : MPT} {x y z : Addr} {A B D E : Formula} {r : URule}


set_option maxHeartbeats 1600000 in
theorem Rotation.sim (e : Rotation p q) : Sim A B p q := by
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

end PWS.LKStar.Units.Structural.Weak.Marked
