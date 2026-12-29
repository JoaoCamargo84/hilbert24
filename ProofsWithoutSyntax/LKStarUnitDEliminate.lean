import ProofsWithoutSyntax.LKStarUnitDMFRoot
import ProofsWithoutSyntax.LKStarUnitDImage

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Image

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Perm (PT ASeq Addr)
open PWS.LKStar.Units.Structural.Weak (WPT WProves WGood)
open PWS.LKStar.Units.Image (Annals Site target target_here Signing Matches row
  JoinOK UnitOK Covers pairs singles shape UnitsOK)
open PWS.LKStar.Image (hit Test)
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

variable {ι κ : Type} {Γ Δ : ASeq} {X Y : Annals Γ} {t : PT} {p : WPT}
  {z : Addr} {A : Formula} {u v : Token ι} {s : Path}

variable [pol : Policy] {x y : Addr} {B : Formula}

open PWS.LKStar.Units.Structural.Perm (unOp andOp andSeq andV URule)
open PWS.LKStar.Units.Structural.Weak (addRoot)

/-- Occurrences count even in unhit branches. -/
def HasTensor : Formula → Prop
  | .top | .bot | .lit .. => False
  | .conj .. => True
  | .disj L R => HasTensor L ∨ HasTensor R

def HasConj (Γ : ASeq) : Prop := ∃ x D, Γ x = some D ∧ HasTensor D

lemma HasConj.un {r : URule} (h : HasConj Γ) (a : r.seq x Γ ≠ none)
    (n : Γ x = none) : HasConj (unOp r x (r.seq x Γ) Γ) := by
  obtain ⟨z,A,m,w⟩ := h
  by_cases e : z ∈ r.digits.map (· :: x)
  · have lift {D} (u : r.seq x Γ = some D) (k : HasTensor D) :
        HasConj (unOp r x (r.seq x Γ) Γ) := ⟨x,D,by simp [unOp,u],k⟩
    cases r with
    | or₀ B =>
      simp [URule.digits] at e
      subst z
      exact lift (D := .disj A B) (by simp [URule.seq,m]) (Or.inl w)
    | or₁ B =>
      simp [URule.digits] at e
      subst z
      exact lift (D := .disj B A) (by simp [URule.seq,m]) (Or.inr w)
    | or₂ =>
      obtain ⟨D,l⟩ := Option.ne_none_iff_exists'.mp
        (Perm.URule.input_ne_none a (Perm.mem_inputs.mpr ⟨0,by simp [URule.digits],rfl⟩))
      obtain ⟨E,k⟩ := Option.ne_none_iff_exists'.mp
        (Perm.URule.input_ne_none a (Perm.mem_inputs.mpr ⟨1,by simp [URule.digits],rfl⟩))
      apply lift (D := .disj D E) (by simp [URule.seq,l,k])
      simp [URule.digits] at e
      rcases e with rfl|rfl
      · cases Option.some.inj (l.symm.trans m); exact Or.inl w
      · cases Option.some.inj (k.symm.trans m); exact Or.inr w
    | ctr =>
      obtain ⟨D,l,k,c⟩ := Perm.ctr_seq_ne_none a
      apply lift (D := D) (by simp [URule.seq,l,k,c])
      simp [URule.digits] at e
      rcases e with rfl|rfl
      · cases Option.some.inj (l.symm.trans m); exact w
      · cases Option.some.inj (k.symm.trans m); exact w
  have d : z ≠ x := fun eq => by subst z; rw [n] at m; cases m
  exact ⟨z,A,by simp [unOp,d,e,m],w⟩

lemma HasConj.wk (h : HasConj Γ) (n : Γ x = none) : HasConj (addRoot x A Γ) := by
  obtain ⟨z,D,m,w⟩ := h
  have d : z ≠ x := fun eq => by subst z; rw [n] at m; cases m
  exact ⟨z,D,by simp [addRoot,d,m],w⟩

lemma HasConj.and {q : WPT} (h : (WPT.and x p q).WF) :
    HasConj (WPT.and x p q).concl := by
  obtain ⟨A,a⟩ := Option.ne_none_iff_exists'.mp h.2.2.1
  obtain ⟨B,b⟩ := Option.ne_none_iff_exists'.mp h.2.2.2.1
  exact ⟨x,.conj A B,by simp [WPT.concl,andOp,andSeq,andV,a,b],trivial⟩

/-- The only possible branching rules are Mix and ∧. -/
theorem single_wire (h : p.WF) (n : ¬ HasConj p.concl) (m : MixFree.wMixes p = 0) :
    Nat.card p.Wire = 1 := by
  induction p with
  | one | ax => exact Nat.card_unique (α := Unit)
  | un _ _ _ ih => exact ih h.1 (fun a => n (a.un h.2.1 h.2.2)) m
  | wk _ _ _ ih => exact ih h.1 (fun a => n (a.wk h.2)) m
  | and => exact (n (.and h)).elim
  | mix => simp [MixFree.wMixes] at m

/-! ## Removing every Mix using one weakened conjunction

The simulation is internal to the marked calculus. Both the generated
code and the proof left after discharging its slots are ordinary. -/

open PWS.LKStar.Units.Structural.Weak.Marked

/-- Split precisely the available number of slots into the two sublists. -/
private lemma split_slots (l : List Addr) {n m : ℕ} (h : l.length = n + m) :
    ∃ j k : List Addr, l = j ++ k ∧ j.length = n ∧ k.length = m := by
  exact ⟨l.take n,l.drop n,(List.take_append_drop n l).symm,by simp [h],by simp [h]⟩

/-- Allocate a different slot to each Mix. Well-formedness of the chosen
addresses enters later through the padded source of `Code.interpret`. -/
lemma code_ordinary (A B : Formula) (p : WPT) (l : List Addr)
    (len : l.length = mMixes (embed p)) :
    ∃ u : WPT, Code A B (embed p) l (embed u) := by
  induction p generalizing l with
  | one x =>
    have e : l = [] := List.length_eq_zero_iff.mp len
    subst l
    exact ⟨.one x,.truth⟩
  | ax x y n =>
    have e : l = [] := List.length_eq_zero_iff.mp len
    subst l
    exact ⟨.ax x y n,.ax⟩
  | wk x D p ih =>
    obtain ⟨u,c⟩ := ih l len
    exact ⟨.wk x D u,.wk c⟩
  | un r x p ih =>
    obtain ⟨u,c⟩ := ih l len
    exact ⟨.un r x u,.un c⟩
  | and x p q i j =>
    change l.length = mMixes (embed p) + mMixes (embed q) at len
    obtain ⟨a,b,rfl,ha,hb⟩ := split_slots l len
    obtain ⟨u,c⟩ := i a ha
    obtain ⟨v,d⟩ := j b hb
    exact ⟨.and x u v,.and c d⟩
  | mix p q i j =>
    change l.length = mMixes (embed p) + mMixes (embed q) + 1 at len
    cases l with
    | nil => simp at len
    | cons x l =>
      obtain ⟨a,b,rfl,ha,hb⟩ := split_slots l (Nat.succ.inj len)
      obtain ⟨u,c⟩ := i a ha
      obtain ⟨v,d⟩ := j b hb
      exact ⟨.and x (.wk (0::x) A u) (.wk (1::x) B v),.mix c d⟩

/-- The output type rules out both marks and empty leaves. -/
def Eliminable (s : MPT) : Prop :=
  ∃ u : WPT, MarkedEq s (embed u) ∧ mMixes (embed u) = 0

lemma Eliminable.before {s t : MPT} (e : MarkedEq s t) (h : Eliminable t) :
    Eliminable s := by
  obtain ⟨u,c,m⟩ := h
  exact ⟨u,e.trans c,m⟩

lemma Eliminable.un {s : MPT} {r : Perm.URule} (h : Eliminable s) :
    Eliminable (.un r x s) := by
  obtain ⟨u,c,m⟩ := h
  exact ⟨.un r x u,c.un,m⟩

/-- Undoing a contraction of two weakenings creates one more available
slot. The continuation rebuilds only ordinary inferences. -/
lemma reserve_ordinary (n : ℕ) (h : MGood (.wk x (.conj A B) (embed p))) :
    ∃ l : List Addr, l.length = n ∧ MGood (pad A B l (embed p)) ∧
      (Eliminable (pad A B l (embed p)) → Eliminable (.wk x (.conj A B) (embed p))) := by
  induction n generalizing p x with
  | zero =>
    refine ⟨[],rfl,h.wk,?_⟩
    rintro ⟨u,c,m⟩
    exact ⟨.wk x (.conj A B) u,c.wk,m⟩
  | succ n ih =>
    have w := double_good h
    obtain ⟨l,len,g,close⟩ := ih (p:=.wk (3::x) (.conj A B) p) w.un
    refine ⟨l ++ [3::x],by simp [len],?_⟩
    rw [pad_append]
    exact ⟨g,fun a => (close a).un.before (double_wk w).symm.sound⟩

theorem eliminate_weakened (h : MGood (.wk x (.conj A B) (embed p))) :
    Eliminable (.wk x (.conj A B) (embed p)) := by
  obtain ⟨l,len,g,close⟩ := reserve_ordinary (mMixes (embed p)) h
  obtain ⟨u,c⟩ := code_ordinary A B p l len
  exact close ⟨u,c.interpret g,c.noMix⟩

/-- Push the original root to the surviving copy at 3::x and use
the extra copy at 2::x to absorb arbitrarily many Mix inferences. -/
theorem eliminate_root (h : MGood (embed p)) (m : (embed p).concl x = some (.conj A B)) :
    Eliminable (embed p) := by
  have b := Nat.lt_succ_self (bound (embed p))
  have w := pushed_good h m b
  have e := undo_push h m b
  rw [← embed_readdress] at w e
  exact (eliminate_weakened w.un).un.before e.symm.sound

/-! ## Eliminating Mix using a conjunction anywhere in the fixed target -/

open PWS.LKStar.Units.Structural.Perm PWS.LKStar.Units.Structural.Weak.Marked
open PWS.LKStar.Units.Structural.Weak (addRoot)

/-- Disjunction exposure, including inputs with Mix. The disjoint contexts determine which premise to open. -/
theorem open_or_any {a : WPT} (h : MGood (embed a))
    (e : (embed a).concl x = some (.disj A B)) :
    ∃ b, Walk (embed a) (embed (.un .or₂ x b)) := by
  induction a with
  | one =>
    simp only [embed,MPT.concl,oneOp] at e
    split_ifs at e; cases e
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
  | top | bot | lit => exact False.elim w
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


end PWS.LKStar.Units.Structural.Image
