import ProofsWithoutSyntax.LKStarUnitMFRotate

/-! # Simulating the marked root rules -/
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


set_option maxHeartbeats 2400000 in
theorem Rule.sim (e : Rule p q) (h : MGood p) : Sim A B p q := by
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
            exact ⟨_,_,.wk (.mix (x:=z) a b),.take .rfl (Route.exchange (s.head _ h.and_self) w)⟩
    · have w := c.good ((Travel.single .o4 h).good h) s.tail
      cases c with
      | wk a =>
        cases a with
        | @mix y _ _ _ _ _ _ a b =>
          exact ⟨_,_,.and (.wk a) (.wk b),.give (x:=y) .rfl
            (Route.exchange (s.tail.head _ (show (MPT.wk _ _ (MPT.mix _ _)).concl _ ≠ none from by simp [MPT.concl,addRoot])).symm w)⟩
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
  | m5L =>
    constructor <;> intro l u z c s
    · have w := c.good h s.tail
      cases c with
      | @mix y _ _ _ _ _ _ a b =>
        cases a
        exact ⟨_,_,b,.give (x:=y) .rfl (Route.left w)⟩
    · have w := c.spare h.mix.2 s
      exact ⟨_,_,.mix (x:=z) .star c,.take .rfl (Route.expandL w)⟩
  | m5R =>
    constructor <;> intro l u z c s
    · have w := c.good h s.tail
      cases c with
      | @mix y _ _ _ _ _ _ a b =>
        cases b
        exact ⟨_,_,a,.give (x:=y) (by simp) (Route.right w)⟩
    · have w := c.spare h.mix.1 s
      exact ⟨_,_,.mix (x:=z) c .star,.take (by simp) (Route.expandR w)⟩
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
  | mTruth =>
    constructor <;> intro l u z c s
    · cases c with
      | mark c1 =>
        cases c1 with
        | truth =>
          refine Result.forward (.mark .truth) (.wk .star) h s (by rfl) ?_
          intro _
          exact Route.rule .mTruth
    · rw [eq] at s
      cases c with
      | wk c1 =>
        cases c1 with
        | star =>
          refine Result.backward (.mark .truth) h s (by rfl) ?_
          intro _
          exact Route.rule .mTruth
  | m4 b =>
    constructor <;> intro l u z c s
    · cases c with
      | mark c1 =>
        cases c1 with
        | ax  =>
          refine Result.forward (.mark (.ax)) (.wk (.wk (.star))) h s (by rfl) ?_
          intro _
          exact Route.rule (.m4 b)
    · rw [eq] at s
      cases c with
      | wk c1 =>
        cases c1 with
        | wk c2 =>
          cases c2 with
          | star  =>
            refine Result.backward (.mark (.ax)) h s (by rfl) ?_
            intro _
            exact Route.rule (.m4 b)

end PWS.LKStar.Units.Structural.Weak.Marked
