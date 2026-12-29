import ProofsWithoutSyntax.LKStarUnitMFPath

/-! # A conjunction at a target root

Transport a whole cone into the surviving copy of a contraction. Use the
other copy as the root of the reserve from the finite-path simulation.
-/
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

variable {ι : Type} {σ : Addr ≃ Addr}

lemma pool_transport (σ : Addr ≃ Addr) (Γ : ASeq) (N : Drawing ι) (D : Set (Token ι)) :
    pool (fun z => Γ (σ.symm z)) (fun z => N (σ.symm z)) D = pool Γ N D := by
  have a (L : Set ι) :
      Allowed (fun z => Γ (σ.symm z)) (fun z => N (σ.symm z)) ∅ L ↔ Allowed Γ N ∅ L := by
    constructor
    · intro h z A g d
      exact ⟨(h (z:=σ z) (A:=A) (g:=g) (by simpa [Slot])).1,by simp⟩
    intro h z A g d
    exact ⟨(h (z:=σ.symm z) d).1,by simp⟩
  simp only [pool,Eligible,a]

theorem sem_readdress (h : MGood p) (d : Respects σ p) (f : p.Wire → ι) :
    sem (p.readdress σ) (f ∘ MPT.readdressWire σ p) = fun z => sem p f (σ.symm z) := by
  have l := funext (lax_readdress σ p h.1 d (f ∘ MPT.readdressWire σ p))
  have m := forced_readdress σ p h.1 d (f ∘ MPT.readdressWire σ p)
  have e : (f ∘ MPT.readdressWire σ p) ∘ (MPT.readdressWire σ p).symm = f := by
    funext i; simp
  rw [e] at l m
  unfold sem harvest
  rw [l,m,funext (concl_readdress σ p d),pool_transport]
  rfl

theorem Iso.transport (e : Iso p q) (h : MGood p) (w : MGood q)
    (d : Respects σ p) (b : Respects σ q) : Iso (p.readdress σ) (q.readdress σ) := by
  obtain ⟨ι,f,g,i,j,k⟩ := e
  exact ⟨ι,f ∘ MPT.readdressWire σ p,g ∘ MPT.readdressWire σ q,
    i.comp (MPT.readdressWire σ p).injective,j.comp (MPT.readdressWire σ q).injective,
    by rw [sem_readdress h d,sem_readdress w b,k]⟩

lemma Steps.ofIso {a b : WPT} (h : MGood (embed a)) (w : MGood (embed b))
    (d : (embed a).concl = (embed b).concl) (e : Iso (embed a) (embed b)) :
    MarkedEq (embed a) (embed b) := by
  have hp := embed_good a |>.mp h
  have hq := embed_good b |>.mp w
  rw [embed_concl,embed_concl] at d
  exact (theoremC (Γ:=a.concl) ⟨hp.1,rfl,hp.2⟩ ⟨hq.1,d.symm,hp.2⟩).mp
    (e.ordinary hp hq)

theorem walk_conj {a b : WPT} (hp : MGood (embed a)) (hq : MGood (embed b))
    (d : (embed a).concl = (embed b).concl) (e : Iso (embed a) (embed b))
    (ma : mMixes (embed a) = 0) (mb : mMixes (embed b) = 0)
    (m : (embed a).concl x = some (.conj A B)) : Walk (embed a) (embed b) := by
  let n := max (bound (embed a)) (bound (embed b)) + 1
  have l : bound (embed a) < n := Nat.lt_succ_of_le (le_max_left _ _)
  have r : bound (embed b) < n := Nat.lt_succ_of_le (le_max_right _ _)
  have m' := d ▸ m
  have k := respects_push hp (x:=x) (by simp [m]) l
  have g := respects_push hq (x:=x) (by simp [m']) r
  have u := pushed_good hp m l
  have v := pushed_good hq m' r
  have eq : ((embed a).readdress (pushCopy x n)).concl =
      ((embed b).readdress (pushCopy x n)).concl := by
    funext y
    rw [concl_readdress _ _ k,concl_readdress _ _ g,d]
  have path : MarkedEq ((embed a).readdress (pushCopy x n)) ((embed b).readdress (pushCopy x n)) := by
    have h := u.un.wk
    have w := v.un.wk
    have iso := e.transport hp hq k g
    rw [← embed_readdress] at h w
    rw [← embed_readdress,← embed_readdress] at eq iso ⊢
    exact Steps.ofIso h w eq iso
  have mid := path.withRoot (by rwa [mMixes_addr]) (by rwa [mMixes_addr]) u.un
  exact (undo_push hp m l).symm.trans (mid.un.trans (undo_push hq m' r))

end PWS.LKStar.Units.Structural.Weak.Marked
