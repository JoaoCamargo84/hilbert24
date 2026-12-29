import ProofsWithoutSyntax.LKStarShortestReserve

/-!
# A finite upper bound on the length of Mix-free representatives
-/
namespace PWS.LKStar.Shortest
open Perm Weak Image MixFree Weak.Marked

variable {Γ : ASeq} {X : Annals Γ} {p : WPT} {x : Addr}
  {A B D : Formula} {d m : ℕ}

/-- A path through d disjunctions, ending at the first conjunction. -/
inductive Exposes : Formula → ℕ → Prop where
  | here {A B : Formula} : Exposes (.conj A B) 0
  | left {A B : Formula} {d : ℕ} : Exposes A d → Exposes (.disj A B) (d+1)
  | right {A B : Formula} {d : ℕ} : Exposes B d → Exposes (.disj A B) (d+1)

def SlotAt (Γ : ASeq) (d : ℕ) := ∃ x D, Γ x = some D ∧ Exposes D d

lemma slot_exists (h : HasConj Γ) : ∃ d, SlotAt Γ d := by
  have aux (A : Formula) (k : HasTensor A) : ∃ d, Exposes A d := by
    induction A with
    | lit => exact False.elim k
    | conj => exact ⟨_,.here⟩
    | disj A B i j =>
      rcases k with a|b
      · obtain ⟨d,t⟩ := i a
        exact ⟨_,.left t⟩
      · obtain ⟨d,t⟩ := j b
        exact ⟨_,.right t⟩
  obtain ⟨x,D,a,b⟩ := h
  obtain ⟨d,t⟩ := aux D b
  exact ⟨d,x,D,a,t⟩

namespace Reserve

/-- Quantitative strengthening of Image.open_or_any. Moving an existing
introduction costs nothing. Exposing a weakening costs at most two
nodes, including the final disjunction rule. -/
lemma open_cost {a : WPT} (h : MGood (Marked.embed a))
    (e : (Marked.embed a).concl x = some (.disj A B)) :
    ∃ b, Walk (Marked.embed a) (Marked.embed (.un .or₂ x b)) ∧
      nodes b ≤ nodes a + 1 ∧ wMixes b = wMixes a := by
  induction a with
  | ax =>
    simp only [Marked.embed,MPT.concl,axOp] at e
    split_ifs at e <;> cases e
  | mix a b i j =>
    change ((Marked.embed a).concl x).or ((Marked.embed b).concl x) = _ at e
    rcases h.1.2.2 x with u|u
    · obtain ⟨v,r,g,k⟩ := j h.mix.2 ((or_eq_right u).symm.trans e)
      have w := r.ctx (.mixR (Marked.embed a) .hole)
      exact ⟨.mix a v,w.trans (Walk.perm (.mixR (w.good h))),
        by simp only [nodes] at *; omega,by simp only [wMixes] at *; omega⟩
    obtain ⟨v,r,g,k⟩ := i h.mix.1 ((or_eq_left u).symm.trans e)
    have w := r.ctx (.mixL .hole (Marked.embed b))
    exact ⟨.mix v b,w.trans (Walk.perm (.mixL (w.good h))),
      by simp only [nodes] at *; omega,by simp only [wMixes] at *; omega⟩
  | wk y D a i =>
    by_cases d : x = y
    · subst y
      simp [Marked.embed,MPT.concl,addRoot] at e
      subst D
      exact ⟨.wk (1::x) B (.wk (0::x) A a), Route.fillBoth h,
        by simp only [nodes] at *; omega,rfl⟩
    have f : (Marked.embed a).concl x = some (.disj A B) := by
      simpa [Marked.embed,MPT.concl,addRoot,d] using e
    have l := h.apart x (by simp [f])
    obtain ⟨b,j,g,k⟩ := i h.wk f
    have r := j.wk (x:=y) (A:=D)
    exact ⟨.wk y D b,r.trans (Route.intoUn l (r.good h)),
      by simp only [nodes] at *; omega,by simp only [wMixes] at *; omega⟩
  | un r y a i =>
    by_cases d : x = y
    · subst y
      cases r with
      | or₀ D => exact ⟨.wk (1::x) D a,Route.fillR h,
                   by simp only [nodes] at *; omega,rfl⟩
      | or₁ D => exact ⟨.wk (0::x) D a,Route.fillL h,
                   by simp only [nodes] at *; omega,rfl⟩
      | or₂ => exact ⟨a,Walk.refl _,
                 by simp only [nodes] at *; omega,rfl⟩
      | ctr =>
        obtain ⟨D,l,k,u⟩ := ctr_seq_ne_none h.1.2.1
        have c := ctr_seq_eq l k u
        change (MPT.un .ctr x (Marked.embed a)).concl x = _ at e
        rw [MPT.concl,unOp_self,c] at e
        cases Option.some.inj e
        contradiction
    have l := roots_indep h.2 h.un_seq (show (Marked.embed (WPT.un r y a)).concl x ≠ none from
      by rw [e]; simp) (Ne.symm d)
    have f : (Marked.embed a).concl x = some (.disj A B) := by
      simpa only [Marked.embed,MPT.concl,unOp_of_ne _ _ d (l.symm.not_mem_inputs r)] using e
    obtain ⟨b,j,g,k⟩ := i h.un f
    have v := j.un (r:=r) (x:=y)
    exact ⟨.un r y b,v.trans (Walk.perm (.uu l (v.good h))),
      by simp only [nodes] at *; omega,by simp only [wMixes] at *; omega⟩
  | and y a b i j =>
    by_cases d : x = y
    · subst y
      simp only [Marked.embed,MPT.concl,andOp_self,andSeq,andV] at e
      split at e <;> cases e
    have l := roots_indep h.2 h.and_self (show (Marked.embed (WPT.and y a b)).concl x ≠ none from
      by rw [e]; simp) (Ne.symm d)
    have f : ((Marked.embed a).concl x).or ((Marked.embed b).concl x) = some (.disj A B) :=
      (Weak.Marked.and_concl_of_ne d (l.symm.ne_cons 0) (l.symm.ne_cons 1)).symm.trans e
    rcases h.1.2.2.2.2.2.2 x with u|u
    · obtain ⟨v,r,g,k⟩ := j h.and.2 ((or_eq_right u).symm.trans f)
      have w := r.andR (x:=y) (t:=Marked.embed a)
      exact ⟨.and y a v,w.trans (Walk.perm (.andR l (w.good h))),
        by simp only [nodes] at *; omega,by simp only [wMixes] at *; omega⟩
    obtain ⟨v,r,g,k⟩ := i h.and.1 ((or_eq_left u).symm.trans f)
    have w := r.andL (x:=y) (t:=Marked.embed b)
    exact ⟨.and y v b,w.trans (Walk.perm (.andL l (w.good h))),
      by simp only [nodes] at *; omega,by simp only [wMixes] at *; omega⟩

lemma open_step (h : MGood (Marked.embed p)) (e : (Marked.embed p).concl x = some (.disj A B)) :
    ∃ u : WPT, Walk (Marked.embed p) (Marked.embed (.un .or₂ x u)) ∧
      nodes u ≤ nodes p + 1 ∧ wMixes u = wMixes p ∧ MGood (Marked.embed u) ∧
      (Marked.embed u).concl (0::x) = some A ∧ (Marked.embed u).concl (1::x) = some B := by
  obtain ⟨u,r,b,i⟩ := open_cost h e
  refine ⟨u,r,b,i,(r.good h).un,?_⟩
  have k : URule.or₂.seq x (Marked.embed u).concl = some (.disj A B) := by
    have f := r.concl ▸ e
    simpa only [Marked.embed,MPT.concl,unOp_self] using f
  simp only [URule.seq] at k
  split at k
  · cases k
    exact ⟨by assumption,by assumption⟩
  · cases k

lemma at_path (a : Exposes D d) (h : MGood (Marked.embed p)) (e : (Marked.embed p).concl x = some D)
    (k : 0 < wMixes p) : Fits (Marked.embed p) (nodes p + 3 * wMixes p + 2*d) := by
  induction a generalizing p x with
  | here => exact at_root h e k
  | left _ ih =>
    obtain ⟨u,r,b,i,g,l,_⟩ := open_step h e
    have f := ih g l (by omega)
    exact (f.un.before r.sound).mono (by omega)
  | right _ ih =>
    obtain ⟨u,r,b,i,g,_,j⟩ := open_step h e
    have f := ih g j (by omega)
    exact (f.un.before r.sound).mono (by omega)

end Reserve

theorem eliminate_cost (hp : WProves p Γ) (k : 0 < wMixes p) (slot : SlotAt Γ d) :
    ∃ (q : WPT) (hq : WProves q Γ), wMixes q = 0 ∧
      (Weak.toCombinatorialProof hp).toData.Iso (Weak.toCombinatorialProof hq).toData ∧
      nodes q ≤ nodes p + 3 * wMixes p + 2*d := by
  obtain ⟨x,D,m,w⟩ := slot
  have h := embed_proves.mpr hp
  obtain ⟨q,e,n,l⟩ := Reserve.at_path w h.good (x:=x) (by rw [h.2.1]; exact m) k
  have hq : WProves q Γ := embed_proves.mp
    ⟨e.structural.1.mp h.1,e.structural.2.symm.trans h.2.1,h.2.2⟩
  exact ⟨q,hq,(mMixes_embed q).symm.trans n,(annalsIso_iff_markedEq hp hq).mpr e,l⟩

theorem mixfree_upper (a : IsLeast (weakLengths true X) m) (k : 0 < required X)
    (slot : SlotAt Γ d) :
    ∃ n ∈ weakLengths false X, n ≤ m + 3 * required X + 2*d := by
  obtain ⟨u,h,_,i,_⟩ := a.1
  have e : wMixes (gc u) = required X := by
    rw [gc,wMixes_restore,wMixes_strong,required_eq h i]; rfl
  have s := a.unique (weak_minimum h i (.inl rfl))
  rw [← gc_size] at s
  obtain ⟨v,g,z,j,b⟩ := eliminate_cost h.gc (by omega) slot
  exact ⟨_,⟨v,g,.inr z,iso_trans (iso_trans i (gc_iso h)) j,rfl⟩,by omega⟩

end PWS.LKStar.Shortest
