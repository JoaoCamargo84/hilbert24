import ProofsWithoutSyntax.LKStarG11TopFamily
import ProofsWithoutSyntax.LKStarG11Sem
import ProofsWithoutSyntax.LKStarUnitDFreeF

/-! # G13 A1 and A2: marked proofs without constants among those with units

`lift` reads a marked proof without constants in the calculus with ⊤ and ⊥. It keeps the conclusion,
the marked semantics and the rotations (`lift_iso`). By the subformula property every marked proof
of a sequent without constants is a lift (`plain_lift`). -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.G13.Down

open PWS.LKStar.Units PWS.LKStar.Units.Structural
open PWS.LKStar.Units.UnitFree (formula)
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)
open PWS.LKStar.Units.Structural.FromFree (seq rule rule_seq map_un map_ax map_mix map_and add disj
  incomp formula_inj allowed digits weak weak_concl weak_proves)
open PWS.LKStar.Units.Structural.Weak.Marked
open PWS.LKStar.Graph

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [pol : Policy]

variable {ι : Type} {Γ Δ : LKStar.Perm.ASeq} {A B : LKStar.Formula} {x y : Addr}
  {p q : LKStar.Weak.Marked.MPT}

/-! ## The embedding -/

def lift : LKStar.Weak.Marked.MPT → MPT
  | .ax x y a => .ax x y a
  | .un r x p => .un (rule r) x (lift p)
  | .wk x A p => .wk x (formula A) (lift p)
  | .mix p q => .mix (lift p) (lift q)
  | .and x p q => .and x (lift p) (lift q)
  | .star => .star
  | .mark x p => .mark x (lift p)

def liftWire : (p : LKStar.Weak.Marked.MPT) → (lift p).Wire ≃ p.Wire
  | .ax .. => Equiv.refl _
  | .un _ _ p | .wk _ _ p => liftWire p
  | .mix p q | .and _ p q => Equiv.sumCongr (liftWire p) (liftWire q)
  | .star => Equiv.refl _
  | .mark _ p => liftWire p

theorem lift_concl (p : LKStar.Weak.Marked.MPT) : (lift p).concl = seq p.concl := by
  induction p with
  | ax x y a => exact map_ax x y (.lit a false) (.lit a true)
  | un r x p a => simp only [lift,MPT.concl,LKStar.Weak.Marked.MPT.concl,a,rule_seq,map_un]
  | mix p q a b => simp only [lift,MPT.concl,LKStar.Weak.Marked.MPT.concl,a,b,map_mix]
  | and x p q a b => simp only [lift,MPT.concl,LKStar.Weak.Marked.MPT.concl,a,b,map_and]
  | wk x A p a => simp only [lift,MPT.concl,LKStar.Weak.Marked.MPT.concl,a,add]
  | star => rfl
  | mark _ _ i => exact i

theorem lift_wf (p : LKStar.Weak.Marked.MPT) : (lift p).WF ↔ p.WF := by
  induction p with
  | ax => rfl
  | star => rfl
  | mark _ _ i => simp [lift,MPT.WF,LKStar.Weak.Marked.MPT.WF,i,lift_concl,seq]
  | un _ _ _ i =>
    simp only [lift,MPT.WF,LKStar.Weak.Marked.MPT.WF,i,lift_concl,rule_seq]
    simp [seq]
  | wk _ _ _ i => simp [lift,MPT.WF,LKStar.Weak.Marked.MPT.WF,i,lift_concl,seq]
  | mix _ _ i j =>
    simp only [lift,MPT.WF,LKStar.Weak.Marked.MPT.WF,i,j,lift_concl,disj]
  | and _ _ _ i j =>
    simp only [lift,MPT.WF,LKStar.Weak.Marked.MPT.WF,i,j,lift_concl,disj]
    simp [seq]

theorem lift_lax (p : LKStar.Weak.Marked.MPT) (f : p.Wire → ι) :
    lax (lift p) (f ∘ liftWire p) = LKStar.Weak.Marked.lax p f := by
  induction p with
  | ax => rfl
  | star => rfl
  | mark _ _ i => exact i f
  | wk x A p i => exact congrArg (Weak.addRoot x Graph.empty) (i f)
  | un r x p i =>
    refine (congrArg (fun m => Perm.unOp (rule r) x ((rule r).graph x m) m) (i f)).trans ?_
    cases r <;> rfl
  | mix p q i j => exact congrArg₂ Perm.mixOp (i (f ∘ Sum.inl)) (j (f ∘ Sum.inr))
  | and x p q i j =>
    exact congrArg₂ (fun a b => Perm.andOp x (Perm.andV (Graph.fork true) x a b) a b)
      (i (f ∘ Sum.inl)) (j (f ∘ Sum.inr))

theorem lift_mixes (p : LKStar.Weak.Marked.MPT) :
    mMixes (lift p) = LKStar.Weak.Marked.mMixes p := by
  induction p <;> simp [lift,mMixes,LKStar.Weak.Marked.mMixes, *]

lemma lift_starFree : (lift p).StarFree ↔ p.StarFree := by
  induction p <;> simp [lift,MPT.StarFree,LKStar.Weak.Marked.MPT.StarFree, *]

lemma lift_embed (p : LKStar.Weak.WPT) : lift (LKStar.Weak.Marked.embed p) = embed (weak p) := by
  induction p <;> simp [lift,LKStar.Weak.Marked.embed,embed,weak, *]

lemma lift_readdress (σ : Addr → Addr) (p : LKStar.Weak.Marked.MPT) :
    lift (p.readdress σ) = (lift p).readdress σ := by
  induction p <;> simp [lift,MPT.readdress,LKStar.Weak.Marked.MPT.readdress, *]

/-! ## The semantics -/

lemma seq_inj : Function.Injective seq := fun _ _ h => funext fun z =>
  Option.map_injective formula_inj (congrFun h z)

lemma seq_live {z : Addr} : seq Γ z ≠ none ↔ Γ z ≠ none := by simp [seq]

lemma lift_good : MGood (lift p) ↔ LKStar.Weak.Marked.MGood p := by
  unfold MGood LKStar.Weak.Marked.MGood
  rw [lift_wf, lift_concl]
  refine and_congr_right fun _ => ⟨fun h y z a b s => ?_, incomp⟩
  exact h y z (seq_live.mpr a) (seq_live.mpr b) s

lemma lift_proves : MProves (lift p) (seq Γ) ↔ LKStar.Weak.Marked.MProves p Γ := by
  constructor
  · rintro ⟨w,c,i⟩
    have e : p.concl = Γ := seq_inj ((lift_concl p).symm.trans c)
    have g := lift_good.mp ⟨w,by rw [c]; exact i⟩
    exact ⟨g.1,e,e ▸ g.2⟩
  · rintro ⟨w,rfl,i⟩
    exact ⟨(lift_wf p).mpr w,lift_concl p,incomp i⟩

lemma lift_forced (p : LKStar.Weak.Marked.MPT) (f : p.Wire → ι) :
    forced (lift p) (f ∘ liftWire p) = LKStar.Weak.Marked.forced p f := by
  induction p with
  | ax | star => rfl
  | un _ _ _ i | wk _ _ _ i => exact i f
  | mix _ _ i j | and _ _ _ i j => exact congrArg₂ (· ∪ ·) (i (f ∘ Sum.inl)) (j (f ∘ Sum.inr))
  | mark x p i =>
    exact congrArg₂ (· ∪ ·) (i f) (congrArg (fun N => {u | u ∈ Weak.endsAt N x}) (lift_lax p f))

lemma lift_sem (p : LKStar.Weak.Marked.MPT) (f : p.Wire → ι) :
    sem (lift p) (f ∘ liftWire p) = LKStar.Weak.Marked.sem p f := by
  unfold sem LKStar.Weak.Marked.sem
  rw [lift_concl, lift_lax, lift_forced]
  unfold harvest LKStar.Weak.Marked.harvest
  have e : pool (seq p.concl) (LKStar.Weak.Marked.lax p f) (LKStar.Weak.Marked.forced p f) =
      LKStar.Weak.Marked.pool p.concl (LKStar.Weak.Marked.lax p f)
        (LKStar.Weak.Marked.forced p f) := by
    ext i
    exact exists_congr fun K => and_congr_left fun _ => and_congr_left fun _ => allowed _ _ _
  rw [e]; rfl

theorem lift_iso : Iso (lift p) (lift q) ↔ LKStar.Weak.Marked.Iso p q := by
  constructor
  · rintro ⟨κ,l,j,a,b,e⟩
    refine ⟨κ,l ∘ (liftWire p).symm,j ∘ (liftWire q).symm,a.comp (Equiv.injective _),
      b.comp (Equiv.injective _),?_⟩
    rw [← lift_sem, ← lift_sem]
    simpa [Function.comp_assoc] using e
  · rintro ⟨κ,l,j,a,b,e⟩
    refine ⟨κ,l ∘ liftWire p,j ∘ liftWire q,a.comp (Equiv.injective _),
      b.comp (Equiv.injective _),?_⟩
    rw [lift_sem, lift_sem, e]

/-- Equality of ordinary proofs without constants is the same in both calculi. -/
theorem hub_iff {a b : LKStar.Weak.WPT} (hp : LKStar.Weak.WProves a Γ)
    (hq : LKStar.Weak.WProves b Γ) :
    Weak.HubIso (weak a) (weak b) ↔ LKStar.Weak.HubIso a b := by
  have hp' := weak_proves hp
  have hq' := weak_proves hq
  have g := (embed_proves.mpr hp').good
  have g₀ := (LKStar.Weak.Marked.embed_proves.mpr hp).good
  constructor
  · intro e
    have i := ((theoremC hp' hq').mp e).sound g
    rw [← lift_embed,← lift_embed] at i
    exact (lift_iso.mp i).ordinary hp.good hq.good
  · intro e
    have i := lift_iso.mpr (((LKStar.Weak.Marked.theoremC hp hq).mp e).sound g₀)
    rw [lift_embed,lift_embed] at i
    exact i.ordinary hp'.good hq'.good

/-! ## The subformula property -/

lemma top_ne (A : LKStar.Formula) : formula A ≠ .top := by cases A <;> simp [formula]
lemma bot_ne (A : LKStar.Formula) : formula A ≠ .bot := by cases A <;> simp [formula]

/-- Each formula of a sequent comes from one without constants. -/
def Plain (Γ : ASeq) : Prop := ∀ z F, Γ z = some F → ∃ A, F = formula A

lemma plain_seq (Γ : LKStar.Perm.ASeq) : Plain (seq Γ) := by
  intro z F h
  obtain ⟨A,_,rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨A,rfl⟩

/-- A marked proof of a sequent without constants has no constants. -/
theorem plain_lift {t : MPT} (w : t.WF) (h : Plain t.concl) : ∃ p, t = lift p := by
  induction t with
  | one x =>
    obtain ⟨A,e⟩ := h x .top (by simp [MPT.concl,Perm.oneOp])
    exact absurd e.symm (top_ne A)
  | ax x y n => exact ⟨.ax x y n,rfl⟩
  | star => exact ⟨.star,rfl⟩
  | mark x t i =>
    obtain ⟨p,rfl⟩ := i w.1 h
    exact ⟨.mark x p,rfl⟩
  | wk x F t i =>
    obtain ⟨A,rfl⟩ := h x F (by simp [MPT.concl,Weak.addRoot])
    obtain ⟨p,rfl⟩ := i w.1 fun z F e => h z F (by
      have : z ≠ x := by rintro rfl; rw [w.2] at e; cases e
      simpa [MPT.concl,Weak.addRoot,this] using e)
    exact ⟨.wk x A p,rfl⟩
  | un r x t i =>
    obtain ⟨F,hF⟩ := Option.ne_none_iff_exists'.mp w.2.1
    obtain ⟨A,rfl⟩ := h x F (by simpa [MPT.concl,Perm.unOp] using hF)
    have side : ∀ z F, t.concl z = some F → z ∉ r.digits.map (· :: x) →
        ∃ A, F = formula A := fun z F e n => h z F (by
      have : z ≠ x := by rintro rfl; rw [w.2.2] at e; cases e
      simpa only [MPT.concl,Perm.unOp,this,n,if_false] using e)
    cases r with
    | or₀ B =>
      obtain ⟨C,hC,e⟩ := Option.map_eq_some_iff.mp hF
      cases A <;> simp only [formula,Formula.disj.injEq,reduceCtorEq] at e
      rename_i A₀ A₁
      obtain ⟨rfl,rfl⟩ := e
      obtain ⟨p,rfl⟩ := i w.1 fun z F k => by
        by_cases n : z ∈ (Perm.URule.or₀ (formula A₁)).digits.map (· :: x)
        · obtain rfl : z = 0 :: x := by simpa [Perm.URule.digits] using n
          rw [hC] at k; cases k; exact ⟨_,rfl⟩
        · exact side z F k n
      exact ⟨.un (.or₀ A₁) x p,rfl⟩
    | or₁ B =>
      obtain ⟨C,hC,e⟩ := Option.map_eq_some_iff.mp hF
      cases A <;> simp only [formula,Formula.disj.injEq,reduceCtorEq] at e
      rename_i A₀ A₁
      obtain ⟨rfl,rfl⟩ := e
      obtain ⟨p,rfl⟩ := i w.1 fun z F k => by
        by_cases n : z ∈ (Perm.URule.or₁ (formula A₀)).digits.map (· :: x)
        · obtain rfl : z = 1 :: x := by simpa [Perm.URule.digits] using n
          rw [hC] at k; cases k; exact ⟨_,rfl⟩
        · exact side z F k n
      exact ⟨.un (.or₁ A₀) x p,rfl⟩
    | or₂ =>
      obtain ⟨C,hC⟩ := Option.ne_none_iff_exists'.mp (Perm.URule.input_ne_none w.2.1
        (Perm.mem_inputs.mpr ⟨0,by simp [Perm.URule.digits],rfl⟩))
      obtain ⟨D,hD⟩ := Option.ne_none_iff_exists'.mp (Perm.URule.input_ne_none w.2.1
        (Perm.mem_inputs.mpr ⟨1,by simp [Perm.URule.digits],rfl⟩))
      simp only [Perm.URule.seq,hC,hD,Option.some.injEq] at hF
      cases A <;> simp only [formula,Formula.disj.injEq,reduceCtorEq] at hF
      obtain ⟨rfl,rfl⟩ := hF
      obtain ⟨p,rfl⟩ := i w.1 fun z F k => by
        by_cases n : z ∈ Perm.URule.or₂.digits.map (· :: x)
        · obtain rfl | rfl : z = 0 :: x ∨ z = 1 :: x := by simpa [Perm.URule.digits] using n
          · rw [hC] at k; cases k; exact ⟨_,rfl⟩
          · rw [hD] at k; cases k; exact ⟨_,rfl⟩
        · exact side z F k n
      exact ⟨.un .or₂ x p,rfl⟩
    | ctr =>
      obtain ⟨C,hC,hD,cC⟩ := Perm.ctr_seq_ne_none w.2.1
      rw [Perm.ctr_seq_eq hC hD cC] at hF; cases hF
      obtain ⟨p,rfl⟩ := i w.1 fun z F k => by
        by_cases n : z ∈ Perm.URule.ctr.digits.map (· :: x)
        · obtain rfl | rfl : z = 2 :: x ∨ z = 3 :: x := by simpa [Perm.URule.digits] using n
          · rw [hC] at k; cases k; exact ⟨_,rfl⟩
          · rw [hD] at k; cases k; exact ⟨_,rfl⟩
        · exact side z F k n
      exact ⟨.un .ctr x p,rfl⟩
  | mix a b i j =>
    obtain ⟨p,rfl⟩ := i w.1 fun z F e => h z F (by simp [MPT.concl,Perm.mixOp,e])
    obtain ⟨q,rfl⟩ := j w.2.1 fun z F e => h z F (by
      have := (w.2.2 z).resolve_right (by rw [e]; simp)
      simp [MPT.concl,Perm.mixOp,this,e])
    exact ⟨.mix p q,rfl⟩
  | and x a b i j =>
    obtain ⟨wa,wb,a₀,b₁,ax,bx,d⟩ := w
    obtain ⟨C,hC⟩ := Option.ne_none_iff_exists'.mp a₀
    obtain ⟨D,hD⟩ := Option.ne_none_iff_exists'.mp b₁
    obtain ⟨A,e⟩ := h x (.conj C D) (by simp [MPT.concl,Perm.andOp,Perm.andSeq,Perm.andV,hC,hD])
    cases A <;> simp only [formula,Formula.conj.injEq,reduceCtorEq] at e
    obtain ⟨rfl,rfl⟩ := e
    obtain ⟨p,rfl⟩ := i wa fun z F e => by
      by_cases z₀ : z = 0 :: x
      · subst z₀; rw [hC] at e; cases e; exact ⟨_,rfl⟩
      have z₁ : z ≠ 1 :: x := by
        rintro rfl; exact absurd ((d _).resolve_right b₁) (by rw [e]; simp)
      have zx : z ≠ x := by rintro rfl; rw [ax] at e; cases e
      exact h z F (by simp [MPT.concl,Perm.andOp,z₀,z₁,zx,e])
    obtain ⟨q,rfl⟩ := j wb fun z F e => by
      by_cases z₁ : z = 1 :: x
      · subst z₁; rw [hD] at e; cases e; exact ⟨_,rfl⟩
      have z₀ : z ≠ 0 :: x := by
        rintro rfl; exact absurd ((d _).resolve_left a₀) (by rw [e]; simp)
      have zx : z ≠ x := by rintro rfl; rw [bx] at e; cases e
      have := (d z).resolve_right (by rw [e]; simp)
      exact h z F (by simp [MPT.concl,Perm.andOp,z₀,z₁,zx,e,this])
    exact ⟨.and x p q,rfl⟩

theorem proves_back {t : MPT} (h : MProves t (seq Γ)) :
    ∃ p, t = lift p ∧ LKStar.Weak.Marked.MProves p Γ := by
  obtain ⟨p,rfl⟩ := plain_lift h.1 (by rw [h.2.1]; exact plain_seq Γ)
  exact ⟨p,rfl,lift_proves.mp h⟩

/-! ## Injectivity and contexts -/

lemma lift_inj : ∀ {p q : LKStar.Weak.Marked.MPT}, lift p = lift q → p = q := by
  intro p
  induction p with
  | ax | star => intro q h; cases q <;> simp_all [lift]
  | mark _ _ i =>
    intro q h
    cases q <;> simp only [lift,MPT.mark.injEq,reduceCtorEq] at h
    obtain ⟨rfl,h⟩ := h; rw [i h]
  | wk _ _ _ i =>
    intro q h
    cases q <;> simp only [lift,MPT.wk.injEq,reduceCtorEq] at h
    obtain ⟨rfl,a,h⟩ := h; rw [i h,formula_inj a]
  | un r _ _ i =>
    intro q h
    cases q <;> simp only [lift,MPT.un.injEq,reduceCtorEq] at h
    rename_i s _ _
    obtain ⟨a,rfl,h⟩ := h
    rw [i h]
    congr 1
    cases r <;> cases s <;> simp only [rule,reduceCtorEq,Perm.URule.or₀.injEq,
      Perm.URule.or₁.injEq] at a <;> first | rfl | rw [formula_inj a]
  | mix _ _ i j =>
    intro q h
    cases q <;> simp only [lift,MPT.mix.injEq,reduceCtorEq] at h
    rw [i h.1,j h.2]
  | and _ _ _ i j =>
    intro q h
    cases q <;> simp only [lift,MPT.and.injEq,reduceCtorEq] at h
    obtain ⟨rfl,a,b⟩ := h; rw [i a,j b]

def context : LKStar.Weak.Marked.Context → Context
  | .hole => .hole
  | .wk x A C => .wk x (formula A) (context C)
  | .un r x C => .un (rule r) x (context C)
  | .andL x C q => .andL x (context C) (lift q)
  | .andR x p C => .andR x (lift p) (context C)
  | .mixL C q => .mixL (context C) (lift q)
  | .mixR p C => .mixR (lift p) (context C)
  | .mark x C => .mark x (context C)

lemma lift_plug (C : LKStar.Weak.Marked.Context) (p : LKStar.Weak.Marked.MPT) :
    lift (C.plug p) = (context C).plug (lift p) := by
  induction C <;> simp [context,lift,Context.plug,LKStar.Weak.Marked.Context.plug, *]

/-- A context and its hole come from the calculus without constants. -/
theorem plug_back : ∀ {C : Context} {t : MPT} {p : LKStar.Weak.Marked.MPT}, lift p = C.plug t →
    ∃ D q, C = context D ∧ t = lift q ∧ p = D.plug q
  | .hole, _, p, h => ⟨.hole,p,rfl,h.symm,rfl⟩
  | .wk x A C, t, p, h => by
    cases p <;> simp only [lift,Context.plug,MPT.wk.injEq,reduceCtorEq] at h
    obtain ⟨rfl,rfl,h⟩ := h
    obtain ⟨D,q,rfl,rfl,rfl⟩ := plug_back h
    exact ⟨.wk _ _ D,q,rfl,rfl,rfl⟩
  | .un r x C, t, p, h => by
    cases p <;> simp only [lift,Context.plug,MPT.un.injEq,reduceCtorEq] at h
    obtain ⟨rfl,rfl,h⟩ := h
    obtain ⟨D,q,rfl,rfl,rfl⟩ := plug_back h
    exact ⟨.un _ _ D,q,rfl,rfl,rfl⟩
  | .mark x C, t, p, h => by
    cases p <;> simp only [lift,Context.plug,MPT.mark.injEq,reduceCtorEq] at h
    obtain ⟨rfl,h⟩ := h
    obtain ⟨D,q,rfl,rfl,rfl⟩ := plug_back h
    exact ⟨.mark _ D,q,rfl,rfl,rfl⟩
  | .andL x C u, t, p, h => by
    cases p <;> simp only [lift,Context.plug,MPT.and.injEq,reduceCtorEq] at h
    obtain ⟨rfl,h,rfl⟩ := h
    obtain ⟨D,q,rfl,rfl,rfl⟩ := plug_back h
    exact ⟨.andL _ D _,q,rfl,rfl,rfl⟩
  | .andR x u C, t, p, h => by
    cases p <;> simp only [lift,Context.plug,MPT.and.injEq,reduceCtorEq] at h
    obtain ⟨rfl,rfl,h⟩ := h
    obtain ⟨D,q,rfl,rfl,rfl⟩ := plug_back h
    exact ⟨.andR _ _ D,q,rfl,rfl,rfl⟩
  | .mixL C u, t, p, h => by
    cases p <;> simp only [lift,Context.plug,MPT.mix.injEq,reduceCtorEq] at h
    obtain ⟨h,rfl⟩ := h
    obtain ⟨D,q,rfl,rfl,rfl⟩ := plug_back h
    exact ⟨.mixL D _,q,rfl,rfl,rfl⟩
  | .mixR u C, t, p, h => by
    cases p <;> simp only [lift,Context.plug,MPT.mix.injEq,reduceCtorEq] at h
    obtain ⟨rfl,h⟩ := h
    obtain ⟨D,q,rfl,rfl,rfl⟩ := plug_back h
    exact ⟨.mixR _ D,q,rfl,rfl,rfl⟩

lemma rule_inj {r s : LKStar.Perm.URule} (a : rule r = rule s) : r = s := by
  cases r <;> cases s <;> simp only [rule,reduceCtorEq,Perm.URule.or₀.injEq,
    Perm.URule.or₁.injEq] at a <;> first | rfl | rw [formula_inj a]

lemma context_inj {C D : LKStar.Weak.Marked.Context} (h : context C = context D) : C = D := by
  induction C generalizing D with
  | hole => cases D <;> simp_all [context]
  | wk _ _ _ i =>
    cases D <;> simp only [context,Context.wk.injEq,reduceCtorEq] at h
    obtain ⟨rfl,a,h⟩ := h; rw [i h,formula_inj a]
  | un _ _ _ i =>
    cases D <;> simp only [context,Context.un.injEq,reduceCtorEq] at h
    obtain ⟨a,rfl,h⟩ := h; rw [i h,rule_inj a]
  | mark _ _ i =>
    cases D <;> simp only [context,Context.mark.injEq,reduceCtorEq] at h
    obtain ⟨rfl,h⟩ := h; rw [i h]
  | andL _ _ _ i =>
    cases D <;> simp only [context,Context.andL.injEq,reduceCtorEq] at h
    obtain ⟨rfl,h,a⟩ := h; rw [i h,lift_inj a]
  | andR _ _ _ i =>
    cases D <;> simp only [context,Context.andR.injEq,reduceCtorEq] at h
    obtain ⟨rfl,a,h⟩ := h; rw [i h,lift_inj a]
  | mixL _ _ i =>
    cases D <;> simp only [context,Context.mixL.injEq,reduceCtorEq] at h
    rw [i h.1,lift_inj h.2]
  | mixR _ _ i =>
    cases D <;> simp only [context,Context.mixR.injEq,reduceCtorEq] at h
    rw [i h.2,lift_inj h.1]

/-- Readdressing does not hide a constant. -/
lemma readdress_back {σ : Addr → Addr} : ∀ {t : MPT} {p : LKStar.Weak.Marked.MPT},
    lift p = t.readdress σ → ∃ q, t = lift q ∧ p = q.readdress σ
  | .one _, p, h => by cases p <;> simp [lift,MPT.readdress] at h
  | .ax a b n, p, h => by
    cases p <;> simp only [lift,MPT.readdress,MPT.ax.injEq,reduceCtorEq] at h
    obtain ⟨rfl,rfl,rfl⟩ := h; exact ⟨.ax a b _,rfl,rfl⟩
  | .star, p, h => by
    cases p <;> simp only [lift,MPT.readdress,reduceCtorEq] at h
    exact ⟨.star,rfl,rfl⟩
  | .un r x t, p, h => by
    cases p <;> simp only [lift,MPT.readdress,MPT.un.injEq,reduceCtorEq] at h
    obtain ⟨rfl,rfl,h⟩ := h
    obtain ⟨q,rfl,rfl⟩ := readdress_back h
    exact ⟨.un _ x q,rfl,rfl⟩
  | .wk x A t, p, h => by
    cases p <;> simp only [lift,MPT.readdress,MPT.wk.injEq,reduceCtorEq] at h
    obtain ⟨rfl,rfl,h⟩ := h
    obtain ⟨q,rfl,rfl⟩ := readdress_back h
    exact ⟨.wk x _ q,rfl,rfl⟩
  | .mark x t, p, h => by
    cases p <;> simp only [lift,MPT.readdress,MPT.mark.injEq,reduceCtorEq] at h
    obtain ⟨rfl,h⟩ := h
    obtain ⟨q,rfl,rfl⟩ := readdress_back h
    exact ⟨.mark x q,rfl,rfl⟩
  | .mix t u, p, h => by
    cases p <;> simp only [lift,MPT.readdress,MPT.mix.injEq,reduceCtorEq] at h
    obtain ⟨a,rfl,rfl⟩ := readdress_back h.1
    obtain ⟨b,rfl,rfl⟩ := readdress_back h.2
    exact ⟨.mix a b,rfl,rfl⟩
  | .and x t u, p, h => by
    cases p <;> simp only [lift,MPT.readdress,MPT.and.injEq,reduceCtorEq] at h
    obtain ⟨rfl,h,k⟩ := h
    obtain ⟨a,rfl,rfl⟩ := readdress_back h
    obtain ⟨b,rfl,rfl⟩ := readdress_back k
    exact ⟨.and x a b,rfl,rfl⟩

end PWS.LKStar.Units.Structural.G13.Down
