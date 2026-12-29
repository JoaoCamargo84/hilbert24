import ProofsWithoutSyntax.LKStarUnitSchemes
import ProofsWithoutSyntax.LKStarN2MixFree

/-!
# No finite family of schemes under transport, with units and without Mix

A sequent without constants has only derivations without constants, by the subformula property.
So a path of schemes with units between such derivations is a path of schemes without units, and
the obstruction `theoremNDE_finite` applies. Both endpoints of the obstruction have no Mix.

* `pull` restricts a scheme with units to its instances without constants.
* `gen_back` inverts the generators.
* `units_incomplete` and `units_free_incomplete` are the statements with units.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.FromFree
open PWS.LKStar.Units.UnitFree (formula)
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)
open PWS.LKStar.Image (iso_symm iso_trans)

variable {ι : Type} {Γ Δ : LKStar.Perm.ASeq} {A B : LKStar.Formula} {x y : Addr}
  {p q : LKStar.Weak.Full.FPT}

open PWS.LKStar.Units.Structural.Weak.Full
open Graph

/-! ## The semantics -/

lemma seq_inj : Function.Injective seq := fun _ _ h => funext fun z =>
  Option.map_injective formula_inj (congrFun h z)

lemma seq_live {z : Addr} : seq Γ z ≠ none ↔ Γ z ≠ none := by simp [seq]

lemma full_good : FGood (full p) ↔ LKStar.Weak.Full.FGood p := by
  unfold FGood LKStar.Weak.Full.FGood
  rw [full_wf, full_concl]
  refine and_congr_right fun _ => ⟨fun h y z a b s => ?_, incomp⟩
  exact h y z (seq_live.mpr a) (seq_live.mpr b) s

lemma full_forced (p : LKStar.Weak.Full.FPT) (f : p.Wire → ι) :
    forced (full p) (f ∘ fullWire p) = LKStar.Weak.Full.forced p f := by
  induction p with
  | ax | star | ident => rfl
  | un _ _ _ i | wk _ _ _ i => exact i f
  | mix _ _ i j | and _ _ _ i j => exact congrArg₂ (· ∪ ·) (i (f ∘ Sum.inl)) (j (f ∘ Sum.inr))
  | mark x p i =>
    exact congrArg₂ (· ∪ ·) (i f) (congrArg (fun N => {u | u ∈ Weak.endsAt N x}) (full_lax p f))

lemma full_sem (p : LKStar.Weak.Full.FPT) (f : p.Wire → ι) :
    sem (full p) (f ∘ fullWire p) = LKStar.Weak.Full.sem p f := by
  unfold sem LKStar.Weak.Full.sem
  rw [full_concl, full_lax, full_forced]
  unfold Weak.Marked.harvest LKStar.Weak.Marked.harvest
  have e : Weak.Marked.pool (seq p.concl) (LKStar.Weak.Full.lax p f) (LKStar.Weak.Full.forced p f) =
      LKStar.Weak.Marked.pool p.concl (LKStar.Weak.Full.lax p f)
        (LKStar.Weak.Full.forced p f) := by
    ext i
    exact exists_congr fun K => and_congr_left fun _ => and_congr_left fun _ => allowed _ _ _
  rw [e]; rfl

theorem full_iso : Iso (full p) (full q) ↔ LKStar.Weak.Full.Iso p q := by
  constructor
  · rintro ⟨κ,l,j,a,b,e⟩
    refine ⟨κ,l ∘ (fullWire p).symm,j ∘ (fullWire q).symm,a.comp (Equiv.injective _),
      b.comp (Equiv.injective _),?_⟩
    rw [← full_sem, ← full_sem]
    simpa [Function.comp_assoc] using e
  · rintro ⟨κ,l,j,a,b,e⟩
    refine ⟨κ,l ∘ fullWire p,j ∘ fullWire q,a.comp (Equiv.injective _),
      b.comp (Equiv.injective _),?_⟩
    rw [full_sem, full_sem, e]

theorem full_law (h : LKStar.Weak.Full.Law p q) : Law (full p) (full q) := by
  intro g
  obtain ⟨a,b,c⟩ := h (full_good.mp g)
  exact ⟨(full_wf _).mpr a,by rw [full_concl,full_concl,b],full_iso.mpr c⟩

lemma full_markFree : (full p).MarkFree ↔ p.MarkFree := by
  induction p <;> simp [full,FPT.MarkFree,LKStar.Weak.Full.FPT.MarkFree, *]

lemma full_readdress (σ : Addr → Addr) (p : LKStar.Weak.Full.FPT) :
    full (p.readdress σ) = (full p).readdress σ := by
  induction p <;> simp [full,FPT.readdress,LKStar.Weak.Full.FPT.readdress, *]

lemma full_idAt (C : LKStar.Formula) (b : Bool) :
    full (LKStar.Weak.Full.idAt x y C b) = idAt x y (formula C) b := by cases b <;> rfl

lemma full_axAt (n : ℕ) (b : Bool) :
    full (LKStar.Weak.Full.axAt x y n b) = axAt x y n b := by cases b <;> rfl

lemma full_idt (A : LKStar.Formula) :
    full (LKStar.Weak.Full.idt x y A) = idt x y (formula A) := by
  rcases A with ⟨n,_ | _⟩ | _ | _ <;> rfl

theorem law_m4idAt (C : LKStar.Formula) (b : Bool) : Law (.mark x (idAt x y (formula C) b))
    (.wk x (formula (cond b C.dual C)) (.wk y (formula (cond b C C.dual)) .star)) := by
  rw [← full_idAt]
  exact full_law (LKStar.Weak.Full.law_m4idAt b)

/-- The erasures are sound. -/
theorem erasure_law {l r : FPT} (g : Erasure l r) : Law l r := by
  cases g with
  | o2 b => exact (Rule.o2 b).law
  | ww => exact Rule.ww.law
  | wun b => exact (Rule.wun b).law
  | wmixL => exact Rule.wmixL.law
  | wmixR => exact Rule.wmixR.law
  | wandL b => exact (Rule.wandL b).law
  | wandR b => exact (Rule.wandR b).law
  | o3a => exact Rule.o3a.law
  | o3b => exact Rule.o3b.law
  | o3c => exact Rule.o3c.law
  | o3d => exact Rule.o3d.law
  | o4 => exact Rule.o4.law
  | o5R b n => exact law_o5R b n
  | o5L b n => exact law_o5L b n
  | o5Rid b => exact law_m1R.trans (((law_m4idAt _ b).andR).trans
      (law_o4.trans (law_wmixR.wk.trans law_m5R.wk.wk)))
  | o5Lid b => exact law_m1L.trans (((law_m4idAt _ b).andL).trans
      (law_o4.trans (law_wmixL.wk.trans law_m5L.wk.wk)))
  | o5Rtop => exact law_m1R.trans ((Rule.mTruth.law.andR).trans (law_o4.trans law_m5R.wk))
  | o5Ltop => exact law_m1L.trans ((Rule.mTruth.law.andL).trans (law_o4.trans law_m5L.wk))

/-! ## The subformula property -/

lemma top_ne (A : LKStar.Formula) : formula A ≠ .top := by cases A <;> simp [formula]
lemma bot_ne (A : LKStar.Formula) : formula A ≠ .bot := by cases A <;> simp [formula]

/-- Each formula of a sequent comes from one without constants. -/
def Plain (Γ : ASeq) : Prop := ∀ z F, Γ z = some F → ∃ A, F = formula A

lemma plain_seq (Γ : LKStar.Perm.ASeq) : Plain (seq Γ) := by
  intro z F h
  obtain ⟨A,_,rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨A,rfl⟩

/-- A derivation of a sequent without constants has no constants. -/
theorem plain_full {t : FPT} (w : t.WF) (h : Plain t.concl) : ∃ p, t = full p := by
  induction t with
  | one x =>
    obtain ⟨A,e⟩ := h x .top (by simp [FPT.concl,Perm.oneOp])
    exact absurd e.symm (top_ne A)
  | ax x y n => exact ⟨.ax x y n,rfl⟩
  | star => exact ⟨.star,rfl⟩
  | ident x y F =>
    obtain ⟨A,rfl⟩ := h x F (by simp [FPT.concl,Perm.axOp])
    exact ⟨.ident x y A,rfl⟩
  | mark x t i =>
    obtain ⟨p,rfl⟩ := i w.1 h
    exact ⟨.mark x p,rfl⟩
  | wk x F t i =>
    obtain ⟨A,rfl⟩ := h x F (by simp [FPT.concl,Weak.addRoot])
    obtain ⟨p,rfl⟩ := i w.1 fun z F e => h z F (by
      have : z ≠ x := by rintro rfl; rw [w.2] at e; cases e
      simpa [FPT.concl,Weak.addRoot,this] using e)
    exact ⟨.wk x A p,rfl⟩
  | un r x t i =>
    obtain ⟨F,hF⟩ := Option.ne_none_iff_exists'.mp w.2.1
    obtain ⟨A,rfl⟩ := h x F (by simpa [FPT.concl,Perm.unOp] using hF)
    have side : ∀ z F, t.concl z = some F → z ∉ r.digits.map (· :: x) →
        ∃ A, F = formula A := fun z F e n => h z F (by
      have : z ≠ x := by rintro rfl; rw [w.2.2] at e; cases e
      simpa only [FPT.concl,Perm.unOp,this,n,if_false] using e)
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
      obtain ⟨C,hC⟩ := Option.ne_none_iff_exists'.mp (Perm.URule.finput_ne_none w.2.1
        (Perm.mem_inputs.mpr ⟨0,by simp [Perm.URule.digits],rfl⟩))
      obtain ⟨D,hD⟩ := Option.ne_none_iff_exists'.mp (Perm.URule.finput_ne_none w.2.1
        (Perm.mem_inputs.mpr ⟨1,by simp [Perm.URule.digits],rfl⟩))
      simp only [Perm.URule.fseq,hC,hD,Option.some.injEq] at hF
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
      obtain ⟨C,hC,hD⟩ := fctr_seq_ne_none w.2.1
      rw [fctr_seq_eq hC hD] at hF; cases hF
      obtain ⟨p,rfl⟩ := i w.1 fun z F k => by
        by_cases n : z ∈ Perm.URule.ctr.digits.map (· :: x)
        · obtain rfl | rfl : z = 2 :: x ∨ z = 3 :: x := by simpa [Perm.URule.digits] using n
          · rw [hC] at k; cases k; exact ⟨_,rfl⟩
          · rw [hD] at k; cases k; exact ⟨_,rfl⟩
        · exact side z F k n
      exact ⟨.un .ctr x p,rfl⟩
  | mix a b i j =>
    obtain ⟨p,rfl⟩ := i w.1 fun z F e => h z F (by simp [FPT.concl,Perm.mixOp,e])
    obtain ⟨q,rfl⟩ := j w.2.1 fun z F e => h z F (by
      have := (w.2.2 z).resolve_right (by rw [e]; simp)
      simp [FPT.concl,Perm.mixOp,this,e])
    exact ⟨.mix p q,rfl⟩
  | and x a b i j =>
    obtain ⟨wa,wb,a₀,b₁,ax,bx,d⟩ := w
    obtain ⟨C,hC⟩ := Option.ne_none_iff_exists'.mp a₀
    obtain ⟨D,hD⟩ := Option.ne_none_iff_exists'.mp b₁
    obtain ⟨A,e⟩ := h x (.conj C D) (by simp [FPT.concl,Perm.andOp,Perm.andSeq,Perm.andV,hC,hD])
    cases A <;> simp only [formula,Formula.conj.injEq,reduceCtorEq] at e
    obtain ⟨rfl,rfl⟩ := e
    obtain ⟨p,rfl⟩ := i wa fun z F e => by
      by_cases z₀ : z = 0 :: x
      · subst z₀; rw [hC] at e; cases e; exact ⟨_,rfl⟩
      have z₁ : z ≠ 1 :: x := by
        rintro rfl; exact absurd ((d _).resolve_right b₁) (by rw [e]; simp)
      have zx : z ≠ x := by rintro rfl; rw [ax] at e; cases e
      exact h z F (by simp [FPT.concl,Perm.andOp,z₀,z₁,zx,e])
    obtain ⟨q,rfl⟩ := j wb fun z F e => by
      by_cases z₁ : z = 1 :: x
      · subst z₁; rw [hD] at e; cases e; exact ⟨_,rfl⟩
      have z₀ : z ≠ 0 :: x := by
        rintro rfl; exact absurd ((d _).resolve_left a₀) (by rw [e]; simp)
      have zx : z ≠ x := by rintro rfl; rw [bx] at e; cases e
      have := (d z).resolve_right (by rw [e]; simp)
      exact h z F (by simp [FPT.concl,Perm.andOp,z₀,z₁,zx,e,this])
    exact ⟨.and x p q,rfl⟩

theorem proves_back {t : FPT} (h : FProves t (seq Γ)) :
    ∃ p, t = full p ∧ LKStar.Weak.Full.FProves p Γ := by
  obtain ⟨p,rfl⟩ := plain_full h.1 (by rw [h.2.1]; exact plain_seq Γ)
  have c : p.concl = Γ := seq_inj ((full_concl p).symm.trans h.2.1)
  have g := full_good.mp h.good
  exact ⟨p,rfl,g.1,c,c ▸ g.2⟩

/-! ## Contexts -/

def context : LKStar.Weak.Full.Context → Context
  | .hole => .hole
  | .wk x A C => .wk x (formula A) (context C)
  | .un r x C => .un (rule r) x (context C)
  | .andL x C q => .andL x (context C) (full q)
  | .andR x p C => .andR x (full p) (context C)
  | .mixL C q => .mixL (context C) (full q)
  | .mixR p C => .mixR (full p) (context C)
  | .mark x C => .mark x (context C)

lemma full_plug (C : LKStar.Weak.Full.Context) (p : LKStar.Weak.Full.FPT) :
    full (C.plug p) = (context C).plug (full p) := by
  induction C <;> simp [context,full,Context.plug,LKStar.Weak.Full.Context.plug, *]

lemma context_markFree {C : LKStar.Weak.Full.Context} : (context C).MarkFree ↔ C.MarkFree := by
  induction C <;> simp [context,Context.MarkFree,LKStar.Weak.Full.Context.MarkFree,full_markFree, *]

/-- A context and its hole come from the calculus without constants. -/
theorem plug_back : ∀ {C : Context} {t : FPT} {p : LKStar.Weak.Full.FPT}, full p = C.plug t →
    ∃ D q, C = context D ∧ t = full q ∧ p = D.plug q
  | .hole, _, p, h => ⟨.hole,p,rfl,h.symm,rfl⟩
  | .wk x A C, t, p, h => by
    cases p <;> simp only [full,Context.plug,FPT.wk.injEq,reduceCtorEq] at h
    obtain ⟨rfl,rfl,h⟩ := h
    obtain ⟨D,q,rfl,rfl,rfl⟩ := plug_back h
    exact ⟨.wk _ _ D,q,rfl,rfl,rfl⟩
  | .un r x C, t, p, h => by
    cases p <;> simp only [full,Context.plug,FPT.un.injEq,reduceCtorEq] at h
    obtain ⟨rfl,rfl,h⟩ := h
    obtain ⟨D,q,rfl,rfl,rfl⟩ := plug_back h
    exact ⟨.un _ _ D,q,rfl,rfl,rfl⟩
  | .mark x C, t, p, h => by
    cases p <;> simp only [full,Context.plug,FPT.mark.injEq,reduceCtorEq] at h
    obtain ⟨rfl,h⟩ := h
    obtain ⟨D,q,rfl,rfl,rfl⟩ := plug_back h
    exact ⟨.mark _ D,q,rfl,rfl,rfl⟩
  | .andL x C u, t, p, h => by
    cases p <;> simp only [full,Context.plug,FPT.and.injEq,reduceCtorEq] at h
    obtain ⟨rfl,h,rfl⟩ := h
    obtain ⟨D,q,rfl,rfl,rfl⟩ := plug_back h
    exact ⟨.andL _ D _,q,rfl,rfl,rfl⟩
  | .andR x u C, t, p, h => by
    cases p <;> simp only [full,Context.plug,FPT.and.injEq,reduceCtorEq] at h
    obtain ⟨rfl,rfl,h⟩ := h
    obtain ⟨D,q,rfl,rfl,rfl⟩ := plug_back h
    exact ⟨.andR _ _ D,q,rfl,rfl,rfl⟩
  | .mixL C u, t, p, h => by
    cases p <;> simp only [full,Context.plug,FPT.mix.injEq,reduceCtorEq] at h
    obtain ⟨h,rfl⟩ := h
    obtain ⟨D,q,rfl,rfl,rfl⟩ := plug_back h
    exact ⟨.mixL D _,q,rfl,rfl,rfl⟩
  | .mixR u C, t, p, h => by
    cases p <;> simp only [full,Context.plug,FPT.mix.injEq,reduceCtorEq] at h
    obtain ⟨rfl,h⟩ := h
    obtain ⟨D,q,rfl,rfl,rfl⟩ := plug_back h
    exact ⟨.mixR _ D,q,rfl,rfl,rfl⟩

lemma full_inj : ∀ {p q : LKStar.Weak.Full.FPT}, full p = full q → p = q := by
  intro p
  induction p with
  | ax | star => intro q h; cases q <;> simp_all [full]
  | ident _ _ A =>
    intro q h
    cases q <;> simp only [full,FPT.ident.injEq,reduceCtorEq] at h
    obtain ⟨rfl,rfl,h⟩ := h; rw [formula_inj h]
  | mark _ _ i =>
    intro q h
    cases q <;> simp only [full,FPT.mark.injEq,reduceCtorEq] at h
    obtain ⟨rfl,h⟩ := h; rw [i h]
  | wk _ _ _ i =>
    intro q h
    cases q <;> simp only [full,FPT.wk.injEq,reduceCtorEq] at h
    obtain ⟨rfl,a,h⟩ := h; rw [i h,formula_inj a]
  | un r _ _ i =>
    intro q h
    cases q <;> simp only [full,FPT.un.injEq,reduceCtorEq] at h
    rename_i s _ _
    obtain ⟨a,rfl,h⟩ := h
    rw [i h]
    congr 1
    cases r <;> cases s <;> simp only [rule,reduceCtorEq,Perm.URule.or₀.injEq,
      Perm.URule.or₁.injEq] at a <;> first | rfl | rw [formula_inj a]
  | mix _ _ i j =>
    intro q h
    cases q <;> simp only [full,FPT.mix.injEq,reduceCtorEq] at h
    rw [i h.1,j h.2]
  | and _ _ _ i j =>
    intro q h
    cases q <;> simp only [full,FPT.and.injEq,reduceCtorEq] at h
    obtain ⟨rfl,a,b⟩ := h; rw [i a,j b]

/-! ## Frames and schemes -/

lemma root_congr {P Q : Addr → Prop} (e : P = Q) {w : Addr} :
    (if h : ∃ z, P z then Classical.choose h else w) =
      if h : ∃ z, Q z then Classical.choose h else w := by subst e; rfl

lemma full_transport (f : Addr → Addr) (p : LKStar.Weak.Full.FPT) :
    Weak.Full.transport f (full p) = full (LKStar.Weak.Full.transport f p) := by
  unfold Weak.Full.transport LKStar.Weak.Full.transport
  rw [full_readdress,full_concl]
  congr 1
  funext w
  have e : (fun z => seq p.concl z ≠ none ∧ z <:+ w) = fun z => p.concl z ≠ none ∧ z <:+ w :=
    funext fun z => by rw [seq_live]
  have r : rootOf (seq p.concl) w = LKStar.Weak.Full.rootOf p.concl w := root_congr e
  have c : cone (seq p.concl) = LKStar.Weak.Full.cone p.concl := by
    ext z; simp only [cone,LKStar.Weak.Full.cone,seq_live]
  simp only [stem,LKStar.Weak.Full.stem,r,c]

def open' : LKStar.Weak.Full.OT → OT
  | .hole i f => .hole i f
  | .ax p q n => .ax p q n
  | .ident p q A => .ident p q (formula A)
  | .un r x t => .un (rule r) x (open' t)
  | .and x t u => .and x (open' t) (open' u)
  | .mix t u => .mix (open' t) (open' u)
  | .wk x A t => .wk x (formula A) (open' t)
  | .star => .star

variable {L R : LKStar.Weak.Full.OT} {θ : ℕ → LKStar.Weak.Full.FPT} {φ : ℕ → FPT}

lemma open_holes : (open' L).holes = L.holes := by
  induction L <;> simp [open',OT.holes,LKStar.Weak.Full.OT.holes, *]

lemma open_idx : (open' L).idx = L.idx := congrArg (List.map Prod.fst) open_holes

lemma open_rules : (open' L).rules = L.rules := by
  induction L <;> simp [open',OT.rules,LKStar.Weak.Full.OT.rules, *]

/-- Only the holes of the frame matter. -/
lemma open_fill (h : ∀ i ∈ L.idx, φ i = full (θ i)) : (open' L).fill φ = full (L.fill θ) := by
  induction L with
  | hole i f =>
    have e := h i (by simp [LKStar.Weak.Full.OT.idx,LKStar.Weak.Full.OT.holes])
    cases f with
    | none => exact e
    | some f => exact (congrArg (Weak.Full.transport f) e).trans (full_transport f _)
  | ax | ident | star => rfl
  | un _ _ _ i | wk _ _ _ i => simp only [open',OT.fill,LKStar.Weak.Full.OT.fill,full,i h]
  | and _ t u i j | mix t u i j =>
    simp only [open',OT.fill,LKStar.Weak.Full.OT.fill,full,
      i fun k m => h k (by
        simp only [LKStar.Weak.Full.OT.idx,LKStar.Weak.Full.OT.holes,List.map_append,
          List.mem_append]; exact .inl m),
      j fun k m => h k (by
        simp only [LKStar.Weak.Full.OT.idx,LKStar.Weak.Full.OT.holes,List.map_append,
          List.mem_append]; exact .inr m)]

/-- A filled frame without constants has a frame without constants, and so do the derivations in
its holes that are used in place. -/
theorem fill_back {F : OT} (φ : ℕ → FPT) {p : LKStar.Weak.Full.FPT} (h : full p = F.fill φ) :
    (∃ L, F = open' L) ∧ ∀ i, (i,none) ∈ F.holes → ∃ q, φ i = full q := by
  induction F generalizing p with
  | hole i f =>
    refine ⟨⟨.hole i f,rfl⟩,fun j m => ?_⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp m)
    exact ⟨p,h.symm⟩
  | one => cases p <;> simp [full,OT.fill] at h
  | ax a b n => exact ⟨⟨.ax a b n,rfl⟩,fun _ m => nomatch m⟩
  | star => exact ⟨⟨.star,rfl⟩,fun _ m => nomatch m⟩
  | ident a b F =>
    cases p <;> simp only [full,OT.fill,FPT.ident.injEq,reduceCtorEq] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    exact ⟨⟨.ident _ _ _,rfl⟩,fun _ m => nomatch m⟩
  | un r x t i =>
    cases p <;> simp only [full,OT.fill,FPT.un.injEq,reduceCtorEq] at h
    obtain ⟨rfl,rfl,h⟩ := h
    obtain ⟨⟨L,rfl⟩,k⟩ := i h
    exact ⟨⟨.un _ _ L,rfl⟩,k⟩
  | wk x A t i =>
    cases p <;> simp only [full,OT.fill,FPT.wk.injEq,reduceCtorEq] at h
    obtain ⟨rfl,rfl,h⟩ := h
    obtain ⟨⟨L,rfl⟩,k⟩ := i h
    exact ⟨⟨.wk _ _ L,rfl⟩,k⟩
  | mix t u i j =>
    cases p <;> simp only [full,OT.fill,FPT.mix.injEq,reduceCtorEq] at h
    obtain ⟨⟨L,rfl⟩,k⟩ := i h.1
    obtain ⟨⟨R,rfl⟩,l⟩ := j h.2
    exact ⟨⟨.mix L R,rfl⟩,fun a m => (List.mem_append.mp m).elim (k a) (l a)⟩
  | and x t u i j =>
    cases p <;> simp only [full,OT.fill,FPT.and.injEq,reduceCtorEq] at h
    obtain ⟨rfl,a,b⟩ := h
    obtain ⟨⟨L,rfl⟩,k⟩ := i a
    obtain ⟨⟨R,rfl⟩,l⟩ := j b
    exact ⟨⟨.and _ L R,rfl⟩,fun a m => (List.mem_append.mp m).elim (k a) (l a)⟩

lemma full_width (p : LKStar.Weak.Full.FPT) : (full p).width = p.width := by
  have c : candidates (full p) = LKStar.Weak.Full.candidates p := by
    induction p <;> simp [full,candidates,LKStar.Weak.Full.candidates, *]
  unfold FPT.width LKStar.Weak.Full.FPT.width
  rw [c,full_concl]
  simp only [seq_live]

/-- A legal instance whose frames have no constants. -/
structure Instance (S : Scheme) where
  param : S.Param
  left : LKStar.Weak.Full.OT
  right : LKStar.Weak.Full.OT
  left_eq : S.lhs param = open' left
  right_eq : S.rhs param = open' right

/-- The instances of a scheme without constants. -/
def pull (S : Scheme) : LKStar.Weak.Full.Scheme where
  Param := Instance S
  size := S.size
  lhs π := π.left
  rhs π := π.right
  ctxVar π := S.ctxVar π.param
  explicit π := S.explicit π.param
  Fills π θ := ∃ φ, S.Fills π.param φ ∧ ∀ i ∈ (S.lhs π.param).idx, φ i = full (θ i)
  lhs_inPlace π := by
    have h := S.lhs_inPlace π.param
    rw [π.left_eq] at h
    unfold OT.InPlace at h
    rwa [open_idx,open_holes] at h
  lhs_rules π := by
    have h := S.lhs_rules π.param
    rwa [π.left_eq,open_rules] at h
  rhs_rules π := by
    have h := S.rhs_rules π.param
    rwa [π.right_eq,open_rules] at h
  explicit_le π := S.explicit_le π.param
  rhs_idx π := by
    have h := S.rhs_idx π.param
    rwa [π.left_eq,π.right_eq,open_idx,open_idx] at h
  linear π := by
    have h := S.linear π.param
    rwa [π.left_eq,π.right_eq,open_idx,open_idx] at h
  width_fill π θ := by
    rintro ⟨φ,f,e⟩ i m n
    have m' : i ∈ (S.lhs π.param).idx := by
      rwa [π.left_eq,open_idx]
    have h := S.width_fill π.param φ f i m' n
    rwa [e i m',full_width] at h
  transport_map π θ := by
    rintro ⟨φ,f,e⟩ i g m
    have m' : (i,some g) ∈ (S.rhs π.param).holes := by
      rwa [π.right_eq,open_holes]
    have h := S.transport_map π.param φ f i g m'
    rw [e i (S.rhs_idx π.param i (List.mem_map.mpr ⟨_,m',rfl⟩)),full_concl] at h
    exact fun y z a b => h y z (seq_live.mpr a) (seq_live.mpr b)
  sound π θ C mC := by
    rintro ⟨φ,f,e⟩ ga gb c
    have h := S.sound π.param φ (context C) (context_markFree.mpr mC) f
    have r : ∀ i ∈ (S.rhs π.param).idx, φ i = full (θ i) := fun i m => e i (S.rhs_idx π.param i m)
    rw [π.left_eq,open_idx] at e
    rw [π.right_eq,open_idx] at r
    rw [π.left_eq,π.right_eq,open_fill e,open_fill r,
      ← full_plug,← full_plug,full_concl,full_concl] at h
    exact full_iso.mp (h (full_good.mpr ga) (full_good.mpr gb) (congrArg seq c))

lemma rule_inj {r s : LKStar.Perm.URule} (a : rule r = rule s) : r = s := by
  cases r <;> cases s <;> simp only [rule,reduceCtorEq,Perm.URule.or₀.injEq,
    Perm.URule.or₁.injEq] at a <;> first | rfl | rw [formula_inj a]

lemma context_inj {C D : LKStar.Weak.Full.Context} (h : context C = context D) : C = D := by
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
    obtain ⟨rfl,h,a⟩ := h; rw [i h,full_inj a]
  | andR _ _ _ i =>
    cases D <;> simp only [context,Context.andR.injEq,reduceCtorEq] at h
    obtain ⟨rfl,a,h⟩ := h; rw [i h,full_inj a]
  | mixL _ _ i =>
    cases D <;> simp only [context,Context.mixL.injEq,reduceCtorEq] at h
    rw [i h.1,full_inj h.2]
  | mixR _ _ i =>
    cases D <;> simp only [context,Context.mixR.injEq,reduceCtorEq] at h
    rw [i h.2,full_inj h.1]

/-- An application of a scheme between derivations without constants is an application of its
restriction. -/
theorem step_back {S : Scheme} (h : S.Step (full p) (full q)) : (pull S).Step p q := by
  obtain ⟨π,φ,C,f,a,b,ga,gb,c⟩ := h
  obtain ⟨D,l,rfl,el,rfl⟩ := plug_back a
  obtain ⟨D',r,eD,er,rfl⟩ := plug_back b
  obtain ⟨⟨L,eL⟩,k⟩ := fill_back φ el.symm
  obtain ⟨⟨R,eR⟩,-⟩ := fill_back φ er.symm
  let θ : ℕ → LKStar.Weak.Full.FPT := fun i =>
    if m : (i,none) ∈ (S.lhs π).holes then (k i m).choose else .star
  have e : ∀ i ∈ (S.lhs π).idx, φ i = full (θ i) := by
    intro i m
    obtain ⟨⟨j,g⟩,m',rfl⟩ := List.mem_map.mp m
    obtain rfl : g = none := (S.lhs_inPlace π).2 (j,g) m'
    simp only [θ,m',dif_pos]
    exact (k j m').choose_spec
  have r' : ∀ i ∈ (S.rhs π).idx, φ i = full (θ i) := fun i m => e i (S.rhs_idx π i m)
  let P : (pull S).Param := ⟨π,L,R,eL,eR⟩
  have x₁ : l = ((pull S).lhs P).fill θ := full_inj (by
    rw [← el]
    refine (congrArg (OT.fill φ) eL).trans (open_fill fun i m => e i ?_)
    rw [eL,open_idx]; exact m)
  have x₂ : r = ((pull S).rhs P).fill θ := full_inj (by
    rw [← er]
    refine (congrArg (OT.fill φ) eR).trans (open_fill fun i m => r' i ?_)
    rw [eR,open_idx]; exact m)
  obtain rfl := context_inj eD
  exact ⟨P,θ,D,⟨φ,f,e⟩,congrArg D.plug x₁,congrArg D.plug x₂,full_good.mp ga,
    full_good.mp gb,seq_inj (by rw [← full_concl,← full_concl]; exact c)⟩

/-! ## The generators -/

variable {l r t u : FPT}

/-- A generator at the root of a derivation without constants is one of the unit-free ones. -/
def Back (l r : FPT) : Prop := ∀ p, l = full p → ∃ q, r = full q ∧
  ∀ D : LKStar.Weak.Full.Context, D.MarkFree → LKStar.Weak.Full.FGood p → p.MarkFree →
    LKStar.Weak.Full.GenMove (D.plug p) (D.plug q)

lemma un_back {s : Perm.URule} (h : .un s x t = full p) :
    ∃ s' q, s = rule s' ∧ t = full q ∧ p = .un s' x q := by
  cases p <;> simp only [full,FPT.un.injEq,reduceCtorEq] at h
  obtain ⟨rfl,rfl,rfl⟩ := h; exact ⟨_,_,rfl,rfl,rfl⟩
lemma wk_back {F : Formula} (h : .wk x F t = full p) :
    ∃ A q, F = formula A ∧ t = full q ∧ p = .wk x A q := by
  cases p <;> simp only [full,FPT.wk.injEq,reduceCtorEq] at h
  obtain ⟨rfl,rfl,rfl⟩ := h; exact ⟨_,_,rfl,rfl,rfl⟩
lemma and_back (h : .and x t u = full p) : ∃ a b, t = full a ∧ u = full b ∧ p = .and x a b := by
  cases p <;> simp only [full,FPT.and.injEq,reduceCtorEq] at h
  obtain ⟨rfl,rfl,rfl⟩ := h; exact ⟨_,_,rfl,rfl,rfl⟩
lemma mix_back (h : .mix t u = full p) : ∃ a b, t = full a ∧ u = full b ∧ p = .mix a b := by
  cases p <;> simp only [full,FPT.mix.injEq,reduceCtorEq] at h
  obtain ⟨rfl,rfl⟩ := h; exact ⟨_,_,rfl,rfl,rfl⟩
lemma ctr_back (h : .un .ctr x t = full p) : ∃ q, t = full q ∧ p = .un .ctr x q := by
  obtain ⟨s,q,e,a,b⟩ := un_back h
  obtain rfl := rule_inj (r := .ctr) e
  exact ⟨q,a,b⟩
lemma or_back (h : .un .or₂ x t = full p) : ∃ q, t = full q ∧ p = .un .or₂ x q := by
  obtain ⟨s,q,e,a,b⟩ := un_back h
  obtain rfl := rule_inj (r := .or₂) e
  exact ⟨q,a,b⟩
lemma ax_back {n : ℕ} (h : .ax x y n = full p) : p = .ax x y n := by
  cases p <;> simp_all [full]
lemma one_back (h : .one x = full p) : False := by cases p <;> simp [full] at h

lemma live_back {z : Addr} (h : (full p).concl z ≠ none) : p.concl z ≠ none := by
  rwa [full_concl,seq_live] at h

theorem rotation_back (h : Rotation l r) : Back l r := by
  intro p e
  have key : ∃ q, r = full q ∧ LKStar.Weak.Full.Rotation p q := by
    cases h with
    | uu i g =>
      obtain ⟨_,_,rfl,a,rfl⟩ := un_back e
      obtain ⟨_,_,rfl,rfl,rfl⟩ := un_back a
      exact ⟨_,rfl,.uu i (full_good.mp g)⟩
    | mixL g =>
      obtain ⟨_,_,a,rfl,rfl⟩ := mix_back e
      obtain ⟨_,_,rfl,rfl,rfl⟩ := un_back a
      exact ⟨_,rfl,.mixL (full_good.mp g)⟩
    | mixR g =>
      obtain ⟨_,_,rfl,a,rfl⟩ := mix_back e
      obtain ⟨_,_,rfl,rfl,rfl⟩ := un_back a
      exact ⟨_,rfl,.mixR (full_good.mp g)⟩
    | andL i g =>
      obtain ⟨_,_,a,rfl,rfl⟩ := and_back e
      obtain ⟨_,_,rfl,rfl,rfl⟩ := un_back a
      exact ⟨_,rfl,.andL i (full_good.mp g)⟩
    | andR i g =>
      obtain ⟨_,_,rfl,a,rfl⟩ := and_back e
      obtain ⟨_,_,rfl,rfl,rfl⟩ := un_back a
      exact ⟨_,rfl,.andR i (full_good.mp g)⟩
    | aa00 i c g =>
      obtain ⟨_,_,a,rfl,rfl⟩ := and_back e
      obtain ⟨_,_,rfl,rfl,rfl⟩ := and_back a
      exact ⟨_,rfl,.aa00 i (live_back c) (full_good.mp g)⟩
    | aa01 i c g =>
      obtain ⟨_,_,a,rfl,rfl⟩ := and_back e
      obtain ⟨_,_,rfl,rfl,rfl⟩ := and_back a
      exact ⟨_,rfl,.aa01 i (live_back c) (full_good.mp g)⟩
    | aa10 i c g =>
      obtain ⟨_,_,rfl,a,rfl⟩ := and_back e
      obtain ⟨_,_,rfl,rfl,rfl⟩ := and_back a
      exact ⟨_,rfl,.aa10 i (live_back c) (full_good.mp g)⟩
    | aa11 i c g =>
      obtain ⟨_,_,rfl,a,rfl⟩ := and_back e
      obtain ⟨_,_,rfl,rfl,rfl⟩ := and_back a
      exact ⟨_,rfl,.aa11 i (live_back c) (full_good.mp g)⟩
    | ma00 g =>
      obtain ⟨_,_,a,rfl,rfl⟩ := mix_back e
      obtain ⟨_,_,rfl,rfl,rfl⟩ := and_back a
      exact ⟨_,rfl,.ma00 (full_good.mp g)⟩
    | ma01 g =>
      obtain ⟨_,_,a,rfl,rfl⟩ := mix_back e
      obtain ⟨_,_,rfl,rfl,rfl⟩ := and_back a
      exact ⟨_,rfl,.ma01 (full_good.mp g)⟩
    | ma10 g =>
      obtain ⟨_,_,rfl,a,rfl⟩ := mix_back e
      obtain ⟨_,_,rfl,rfl,rfl⟩ := and_back a
      exact ⟨_,rfl,.ma10 (full_good.mp g)⟩
    | ma11 g =>
      obtain ⟨_,_,rfl,a,rfl⟩ := mix_back e
      obtain ⟨_,_,rfl,rfl,rfl⟩ := and_back a
      exact ⟨_,rfl,.ma11 (full_good.mp g)⟩
    | mixComm g =>
      obtain ⟨_,_,rfl,rfl,rfl⟩ := mix_back e
      exact ⟨_,rfl,.mixComm (full_good.mp g)⟩
    | mixAssoc g =>
      obtain ⟨_,_,a,rfl,rfl⟩ := mix_back e
      obtain ⟨_,_,rfl,rfl,rfl⟩ := mix_back a
      exact ⟨_,rfl,.mixAssoc (full_good.mp g)⟩
    | ctrComm g =>
      obtain ⟨_,rfl,rfl⟩ := ctr_back e
      exact ⟨.un .ctr _ _,congrArg (FPT.un .ctr _) (full_readdress _ _).symm,
        .ctrComm (full_good.mp g)⟩
    | ctrAssoc g =>
      obtain ⟨_,a,rfl⟩ := ctr_back e
      obtain ⟨_,rfl,rfl⟩ := ctr_back a
      exact ⟨.un .ctr _ (.un .ctr _ _),
        congrArg (FPT.un .ctr _ ∘ FPT.un .ctr _) (full_readdress _ _).symm,
        .ctrAssoc (full_good.mp g)⟩
  obtain ⟨q,a,k⟩ := key
  exact ⟨q,a,fun D mD _ m => .rot D k mD m⟩

theorem erasure_back (h : Erasure l r) : Back l r := by
  intro p e
  have key : ∃ q, r = full q ∧ LKStar.Weak.Full.Garbage p q := by
    cases h with
    | o2 b =>
      obtain ⟨_,a,rfl⟩ := ctr_back e
      obtain ⟨_,_,rfl,rfl,rfl⟩ := wk_back a
      exact ⟨_,(full_readdress _ _).symm,.o2 b⟩
    | ww =>
      obtain ⟨_,_,rfl,a,rfl⟩ := wk_back e
      obtain ⟨_,_,rfl,rfl,rfl⟩ := wk_back a
      exact ⟨_,rfl,.ww⟩
    | wun b =>
      obtain ⟨_,_,rfl,a,rfl⟩ := un_back e
      obtain ⟨_,_,rfl,rfl,rfl⟩ := wk_back a
      exact ⟨_,rfl,.wun (by unfold Perm.Inputs at b; rwa [digits] at b)⟩
    | wmixL =>
      obtain ⟨_,_,a,rfl,rfl⟩ := mix_back e
      obtain ⟨_,_,rfl,rfl,rfl⟩ := wk_back a
      exact ⟨_,rfl,.wmixL⟩
    | wmixR =>
      obtain ⟨_,_,rfl,a,rfl⟩ := mix_back e
      obtain ⟨_,_,rfl,rfl,rfl⟩ := wk_back a
      exact ⟨_,rfl,.wmixR⟩
    | wandL b =>
      obtain ⟨_,_,a,rfl,rfl⟩ := and_back e
      obtain ⟨_,_,rfl,rfl,rfl⟩ := wk_back a
      exact ⟨_,rfl,.wandL b⟩
    | wandR b =>
      obtain ⟨_,_,rfl,a,rfl⟩ := and_back e
      obtain ⟨_,_,rfl,rfl,rfl⟩ := wk_back a
      exact ⟨_,rfl,.wandR b⟩
    | o3a =>
      obtain ⟨_,a,rfl⟩ := or_back e
      obtain ⟨_,_,rfl,rfl,rfl⟩ := wk_back a
      exact ⟨_,rfl,.o3a⟩
    | o3b =>
      obtain ⟨_,a,rfl⟩ := or_back e
      obtain ⟨_,_,rfl,rfl,rfl⟩ := wk_back a
      exact ⟨_,rfl,.o3b⟩
    | o3c =>
      obtain ⟨s,_,c,a,rfl⟩ := un_back e
      obtain ⟨_,_,rfl,rfl,rfl⟩ := wk_back a
      cases s <;> simp only [rule,reduceCtorEq,Perm.URule.or₀.injEq] at c
      subst c
      exact ⟨_,rfl,.o3c⟩
    | o3d =>
      obtain ⟨s,_,c,a,rfl⟩ := un_back e
      obtain ⟨_,_,rfl,rfl,rfl⟩ := wk_back a
      cases s <;> simp only [rule,reduceCtorEq,Perm.URule.or₁.injEq] at c
      subst c
      exact ⟨_,rfl,.o3d⟩
    | o4 =>
      obtain ⟨_,_,a,b,rfl⟩ := and_back e
      obtain ⟨_,_,rfl,rfl,rfl⟩ := wk_back a
      obtain ⟨_,_,rfl,rfl,rfl⟩ := wk_back b
      exact ⟨_,rfl,.o4⟩
    | o5R b n =>
      obtain ⟨_,_,a,c,rfl⟩ := and_back e
      obtain ⟨_,_,rfl,rfl,rfl⟩ := wk_back a
      obtain rfl := full_inj ((full_axAt n b).trans c)
      exact ⟨_,rfl,.o5R b n⟩
    | o5L b n =>
      obtain ⟨_,_,c,a,rfl⟩ := and_back e
      obtain ⟨_,_,rfl,rfl,rfl⟩ := wk_back a
      obtain rfl := full_inj ((full_axAt n b).trans c)
      exact ⟨_,rfl,.o5L b n⟩
    | o5Rid b =>
      obtain ⟨_,_,a,c,rfl⟩ := and_back e
      obtain ⟨_,_,rfl,rfl,rfl⟩ := wk_back a
      obtain rfl := full_inj ((full_idAt _ b).trans c)
      exact ⟨_,rfl,.o5Rid b⟩
    | o5Lid b =>
      obtain ⟨_,_,c,a,rfl⟩ := and_back e
      obtain ⟨_,_,rfl,rfl,rfl⟩ := wk_back a
      obtain rfl := full_inj ((full_idAt _ b).trans c)
      exact ⟨_,rfl,.o5Lid b⟩
    | o5Rtop =>
      obtain ⟨_,_,_,c,rfl⟩ := and_back e
      exact (one_back c).elim
    | o5Ltop =>
      obtain ⟨_,_,c,_,rfl⟩ := and_back e
      exact (one_back c).elim
  obtain ⟨q,a,k⟩ := key
  exact ⟨q,a,fun D mD g m => .garbage D k g mD m⟩

theorem basic_back (h : Basic l r) : Back l r := by
  cases h with
  | rot h => exact rotation_back h
  | erase h => exact erasure_back h
  | eTop | eBot =>
    intro p e
    cases p <;> simp only [full,FPT.ident.injEq,reduceCtorEq] at e
    exact absurd e.2.2.symm (by first | exact top_ne _ | exact bot_ne _)
  | eConj =>
    intro p e
    cases p <;> simp only [full,FPT.ident.injEq,reduceCtorEq] at e
    rename_i F
    obtain ⟨rfl,rfl,e⟩ := e
    cases F <;> simp only [formula,Formula.conj.injEq,reduceCtorEq] at e
    obtain ⟨rfl,rfl⟩ := e
    refine ⟨.un .or₂ _ (.and _ (LKStar.Weak.Full.idt _ _ _) (LKStar.Weak.Full.idt _ _ _)),?_,
      fun D mD g _ => .eConj D g mD⟩
    simp only [full,full_idt,rule]
  | eDisj =>
    intro p e
    cases p <;> simp only [full,FPT.ident.injEq,reduceCtorEq] at e
    rename_i F
    obtain ⟨rfl,rfl,e⟩ := e
    cases F <;> simp only [formula,Formula.disj.injEq,reduceCtorEq] at e
    obtain ⟨rfl,rfl⟩ := e
    refine ⟨.un .or₂ _ (.and _ (LKStar.Weak.Full.idt _ _ _) (LKStar.Weak.Full.idt _ _ _)),?_,
      fun D mD g _ => .eDisj D g mD⟩
    simp only [full,full_idt,rule]
  | d =>
    intro p e
    obtain ⟨_,a,rfl⟩ := ctr_back e
    obtain ⟨_,b,rfl⟩ := or_back a
    obtain ⟨_,rfl,rfl⟩ := or_back b
    refine ⟨.un .or₂ _ (.un .ctr _ (.un .ctr _ _)),?_,fun D mD g m => .d D g mD m⟩
    simp only [full,rule,full_readdress]
    rfl

theorem gen_back (h : GenMove (full p) (full q)) : LKStar.Weak.Full.GenMove p q := by
  generalize ea : full p = a at h
  generalize eb : full q = b at h
  obtain ⟨C,m,g,mC,ml⟩ := h
  obtain ⟨D,p',rfl,rfl,rfl⟩ := plug_back ea
  obtain ⟨q',rfl,k⟩ := basic_back m p' rfl
  rw [← full_plug] at eb
  rw [full_inj eb]
  exact k D (context_markFree.mp mC) (full_good.mp g) (full_markFree.mp ml)

/-! ## The obstruction -/

theorem move_back {𝓜 : List Scheme} (h : SchemeMove 𝓜 (full p) (full q)) :
    LKStar.Weak.Full.SchemeMove (𝓜.map pull) p q := by
  rcases h with ⟨S,m,h⟩ | h
  · exact .inl ⟨_,List.mem_map.mpr ⟨S,m,rfl⟩,step_back h⟩
  · exact .inr (gen_back h)

/-- A path between proofs of a sequent without constants stays in the calculus without
constants. -/
theorem path_back {𝓜 : List Scheme}
    (h : LKStar.MixFree.PathIn (fun t => FProves t (seq Γ) ∧ t.MarkFree) (SchemeMove 𝓜)
      (full p) (full q)) :
    LKStar.MixFree.PathIn (fun t => LKStar.Weak.Full.FProves t Γ ∧ t.MarkFree)
      (LKStar.Weak.Full.SchemeMove (𝓜.map pull)) p q := by
  let g : FPT → LKStar.Weak.Full.FPT := fun t => if h : ∃ p, t = full p then h.choose else .star
  have gf : ∀ p, g (full p) = p := fun p => by
    have h : ∃ q, full p = full q := ⟨p,rfl⟩
    simp only [g,h,dif_pos]
    exact (full_inj h.choose_spec).symm
  have k : LKStar.MixFree.PathIn (fun t => LKStar.Weak.Full.FProves t Γ ∧ t.MarkFree)
      (LKStar.Weak.Full.SchemeMove (𝓜.map pull)) (g (full p)) (g (full q)) := by
    obtain ⟨ha,hb,k⟩ := h
    have v : ∀ t, FProves t (seq Γ) ∧ t.MarkFree →
        LKStar.Weak.Full.FProves (g t) Γ ∧ (g t).MarkFree := by
      rintro t ⟨a,b⟩
      obtain ⟨p,rfl,c⟩ := proves_back a
      rw [gf]; exact ⟨c,full_markFree.mp b⟩
    refine ⟨v _ ha,v _ hb,?_⟩
    suffices ∀ a b : Subtype (fun t => FProves t (seq Γ) ∧ t.MarkFree),
        Relation.EqvGen (fun a b : Subtype (fun t => FProves t (seq Γ) ∧ t.MarkFree) =>
          SchemeMove 𝓜 a.val b.val) a b →
        Relation.EqvGen (fun a b : Subtype (fun t : LKStar.Weak.Full.FPT =>
          LKStar.Weak.Full.FProves t Γ ∧ t.MarkFree) =>
          LKStar.Weak.Full.SchemeMove (𝓜.map pull) a.val b.val)
          ⟨g a.val,v _ a.2⟩ ⟨g b.val,v _ b.2⟩ from this _ _ k
    intro a b k
    induction k with
    | rel a b m =>
      obtain ⟨p,ep,-⟩ := proves_back a.2.1
      obtain ⟨q,eq,-⟩ := proves_back b.2.1
      refine .rel _ _ ?_
      change LKStar.Weak.Full.SchemeMove _ (g a.val) (g b.val)
      rw [ep,eq,gf,gf]
      exact move_back (by rwa [ep,eq] at m)
    | refl => exact .refl _
    | symm _ _ _ i => exact .symm _ _ i
    | trans _ _ _ _ _ i j => exact .trans _ _ _ i j
  rwa [gf,gf] at k

/-- **No finite family of schemes under transport is complete with units, with or without Mix.**
The two proofs have no Mix. No path through proofs without marks joins them, so no path through
proofs without Mix does. -/
theorem units_incomplete (𝓜 : List Scheme) : ∃ (Γ : ASeq) (a b : FPT)
    (ha : FProves a Γ) (hb : FProves b Γ) (oa : a.Ordinary) (ob : b.Ordinary),
    fMixes a = 0 ∧ fMixes b = 0 ∧
      (Weak.Full.toCombinatorialProof ha oa).toData.Iso (Weak.Full.toCombinatorialProof hb ob).toData ∧
      ¬LKStar.MixFree.PathIn (fun t => FProves t Γ ∧ t.MarkFree) (SchemeMove 𝓜) a b := by
  obtain ⟨Γ,p,q,hp,hq,op,oq,mp,mq,e,n⟩ := LKStar.Weak.Full.free_incomplete (𝓜.map pull)
  refine ⟨seq Γ,full p,full q,full_proves hp,full_proves hq,(ordinary _).mpr op,
    (ordinary _).mpr oq,(full_mixes p).trans mp,(full_mixes q).trans mq,?_,fun h => n (path_back h)⟩
  exact iso_trans (iso_symm (annals_full hp op)) (iso_trans ((annals_iso_iff _ _).mpr e)
    (annals_full hq oq))

/-- The same for paths of Mix-free proofs. -/
theorem units_free_incomplete (𝓜 : List Scheme) : ∃ (Γ : ASeq) (a b : FPT)
    (ha : FProves a Γ) (hb : FProves b Γ) (oa : a.Ordinary) (ob : b.Ordinary),
    fMixes a = 0 ∧ fMixes b = 0 ∧
      (Weak.Full.toCombinatorialProof ha oa).toData.Iso (Weak.Full.toCombinatorialProof hb ob).toData ∧
      ¬LKStar.MixFree.PathIn (fun t => FProves t Γ ∧ t.MarkFree ∧ fMixes t = 0)
        (SchemeMove 𝓜) a b := by
  obtain ⟨Γ,a,b,ha,hb,oa,ob,ma,mb,e,n⟩ := units_incomplete 𝓜
  exact ⟨Γ,a,b,ha,hb,oa,ob,ma,mb,e,fun h => n (h.map _root_.id (fun _ k => ⟨k.1,k.2.1⟩) fun k => k)⟩

end PWS.LKStar.Units.Structural.FromFree
