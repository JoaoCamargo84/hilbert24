import ProofsWithoutSyntax.LKStarG6MFCodes

noncomputable section
open scoped Classical

namespace PWS.LKStar.Image
open PWS.LKStar.Formula Graph
open Perm (Addr ASeq NetAt Val PT)
open Weak (WPT WProves WGood)

variable {V W ι κ : Type} {Γ : ASeq} {A B : Formula} {x y z : Addr}
  {G : SimpleGraph V} {P Q : V → Path → Prop} {D S : Set V}
  {N : NetAt ι} {t : PT} {p : WPT} {X Y : Annals Γ}

/-! ## Eliminating Mix using a conjunction anywhere in the fixed target -/

open Perm Weak.Marked
open Weak (addRoot)

/-- The disjunction exposure of `Weak.Marked.open_or` extended to inputs
with Mix. The disjoint contexts determine which premise to open. -/
theorem open_or_any {a : WPT} (h : MGood (embed a))
    (e : (embed a).concl x = some (.disj A B)) :
    ∃ b, Walk (embed a) (embed (.un .or₂ x b)) := by
  induction a with
  | ax =>
    simp only [embed,MPT.concl,axOp] at e
    split_ifs at e <;> cases e
  | mix a b i j =>
    change ((embed a).concl x).or ((embed b).concl x) = _ at e
    rcases h.1.2.2 x with u|u
    · obtain ⟨v,r⟩ := j h.mix.2 ((or_eq_right u).symm.trans e)
      have w := r.ctx (.mixR (embed a) .hole)
      exact ⟨.mix a v,w.trans (Walk.perm (.mixR (w.good h)))⟩
    obtain ⟨v,r⟩ := i h.mix.1 ((or_eq_left u).symm.trans e)
    have w := r.ctx (.mixL .hole (embed b))
    exact ⟨.mix v b,w.trans (Walk.perm (.mixL (w.good h)))⟩
  | wk y D a i =>
    by_cases d : x = y
    · subst y
      simp [embed,MPT.concl,addRoot] at e
      subst D
      exact ⟨.wk (1::x) B (.wk (0::x) A a), Route.fillBoth h⟩
    have f : (embed a).concl x = some (.disj A B) := by
      simpa [embed,MPT.concl,addRoot,d] using e
    have l := h.apart x (by simp [f])
    obtain ⟨b,j⟩ := i h.wk f
    have r := j.wk (x:=y) (A:=D)
    exact ⟨.wk y D b,r.trans (Route.intoUn l (r.good h))⟩
  | un r y a i =>
    by_cases d : x = y
    · subst y
      cases r with
      | or₀ D => exact ⟨.wk (1::x) D a,Route.fillR h⟩
      | or₁ D => exact ⟨.wk (0::x) D a,Route.fillL h⟩
      | or₂ => exact ⟨a,Walk.refl _⟩
      | ctr =>
        obtain ⟨D,l,k,u⟩ := ctr_seq_ne_none h.1.2.1
        have c := ctr_seq_eq l k u
        change (MPT.un .ctr x (embed a)).concl x = _ at e
        rw [MPT.concl,unOp_self,c] at e
        cases Option.some.inj e
        contradiction
    have l := roots_indep h.2 h.un_seq (show (embed (WPT.un r y a)).concl x ≠ none from
      by rw [e]; simp) (Ne.symm d)
    have f : (embed a).concl x = some (.disj A B) := by
      simpa only [embed,MPT.concl,unOp_of_ne _ _ d (l.symm.not_mem_inputs r)] using e
    obtain ⟨b,j⟩ := i h.un f
    have v := j.un (r:=r) (x:=y)
    exact ⟨.un r y b,v.trans (Walk.perm (.uu l (v.good h)))⟩
  | and y a b i j =>
    by_cases d : x = y
    · subst y
      simp only [embed,MPT.concl,andOp_self,andSeq,andV] at e
      split at e <;> cases e
    have l := roots_indep h.2 h.and_self (show (embed (WPT.and y a b)).concl x ≠ none from
      by rw [e]; simp) (Ne.symm d)
    have f : ((embed a).concl x).or ((embed b).concl x) = some (.disj A B) :=
      (Weak.Marked.and_concl_of_ne d (l.symm.ne_cons 0) (l.symm.ne_cons 1)).symm.trans e
    rcases h.1.2.2.2.2.2.2 x with u|u
    · obtain ⟨v,r⟩ := j h.and.2 ((or_eq_right u).symm.trans f)
      have w := r.andR (x:=y) (t:=embed a)
      exact ⟨.and y a v,w.trans (Walk.perm (.andR l (w.good h)))⟩
    obtain ⟨v,r⟩ := i h.and.1 ((or_eq_left u).symm.trans f)
    have w := r.andL (x:=y) (t:=embed b)
    exact ⟨.and y v b,w.trans (Walk.perm (.andL l (w.good h)))⟩

/-- Descend only through disjunctions, stopping at the first conjunction.
Opening a default or weakened disjunction creates the missing premise
formulas, so the argument also reaches unhit occurrences. -/
theorem eliminate_tensor {D : Formula} (h : MGood (embed p))
    (e : (embed p).concl x = some D) (w : HasTensor D) : Eliminable (embed p) := by
  induction D generalizing p x with
  | lit => exact False.elim w
  | conj => exact eliminate_root h e
  | disj A B i j =>
    obtain ⟨u,r⟩ := open_or_any h e
    have a := (r.good h).un
    have k : URule.or₂.seq x (embed u).concl = some (.disj A B) := by
      have f := r.concl ▸ e
      simpa only [embed,MPT.concl,unOp_self] using f
    have inputs : (embed u).concl (0::x) = some A ∧ (embed u).concl (1::x) = some B := by
      simp only [URule.seq] at k
      split at k
      · cases k
        exact ⟨by assumption,by assumption⟩
      · cases k
    apply Eliminable.before r.sound
    apply Eliminable.un
    rcases w with l | b
    · exact i a inputs.1 l
    · exact j a inputs.2 b

/-- The returned endpoint is ordinary and has the same Hughes data over
the entire original target. There is no hit condition on the ∧. -/
theorem eliminate_mixes (hp : WProves p Γ) (d : HasConj Γ) :
    ∃ (q : WPT) (hq : WProves q Γ), MixFree.wMixes q = 0 ∧
      (Weak.toCombinatorialProof hp).toData.Iso (Weak.toCombinatorialProof hq).toData := by
  obtain ⟨x,D,m,w⟩ := d
  have h := embed_proves.mpr hp
  obtain ⟨q,e,n⟩ := eliminate_tensor h.good (x:=x) (by rw [h.2.1]; exact m) w
  have hq : WProves q Γ := embed_proves.mp
    ⟨e.structural.1.mp h.1,e.structural.2.symm.trans h.2.1,h.2.2⟩
  exact ⟨q,hq,(mMixes_embed q).symm.trans n,(annalsIso_iff_markedEq hp hq).mpr e⟩

/-- Mix-free LK*W image of a fixed, finite sequent. -/
theorem weak_image_mixfree_iff (hi : Perm.Incomp Γ)
    (hf : (rootsOf Γ).Finite) (X : Annals Γ) :
    (∃ (p : WPT) (hp : WProves p Γ), MixFree.wMixes p = 0 ∧
       X.toData.Iso (Weak.toCombinatorialProof hp).toData) ↔
    JoinOK X ∧ (HasConj Γ ∨ Nat.card X.W = 2) := by
  constructor
  · rintro ⟨p,h,m,i⟩
    refine ⟨(weak_image_iff hi hf X).mp ⟨p,h,i⟩,?_⟩
    exact or_iff_not_imp_left.mpr (fun n => two_vertices h n m i)
  · rintro ⟨j,d|v⟩
    · obtain ⟨p,h,i⟩ := (weak_image_iff hi hf X).mpr j
      obtain ⟨q,g,m,k⟩ := eliminate_mixes h d
      exact ⟨q,g,m,iso_trans i k⟩
    · exact realize_two hi hf j v

/-- Mix-free ordinary full LK has exactly the same image. -/
theorem full_image_mixfree_iff (hi : Perm.Incomp Γ)
    (hf : (rootsOf Γ).Finite) (X : Annals Γ) :
    (∃ (p : Weak.Full.FPT) (hp : Weak.Full.FProves p Γ) (op : p.Ordinary),
       Weak.Full.fMixes p = 0 ∧ X.toData.Iso (Weak.Full.toCombinatorialProof hp op).toData) ↔
    JoinOK X ∧ (HasConj Γ ∨ Nat.card X.W = 2) :=
  (full_weak_mixfree X).trans (weak_image_mixfree_iff hi hf X)

end PWS.LKStar.Image
