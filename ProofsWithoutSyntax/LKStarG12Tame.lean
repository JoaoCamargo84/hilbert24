import ProofsWithoutSyntax.LKStarG12Statements

/-!
# c7 · Collection without M3 inside LK*W

`theoremL'_F` joins a proof with its collection without M3. Its path uses no rule backwards
except M1 and M2. The other rules, read forwards, and these two in both directions keep a proof
inside marked LK*W (`Tame`). `Way` records this, and the argument of `LKStarFNoM3` and
`LKStarFLPrime` is repeated for it. The names with a final W are the names used there.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Full

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm PWS.LKStar.MixFree

variable {ι κ : Type} {p q t u v w : FPT} {x y z : Addr} {A B : Formula} {r : URule}
  {a b : Part ι} {S T : Set Addr} {l : List Addr} {n : ℕ} {Γ : ASeq}

/-! ## Proofs of marked LK*W -/

/-- No compound identity, and no contraction of a disjunction. -/
def Tame : FPT → Prop
  | .ax .. | .star => True
  | .ident .. => False
  | .un r x t => Tame t ∧ (r = .ctr → ∀ A, t.concl (2::x) = some A → contractible A = true)
  | .and _ t u | .mix t u => Tame t ∧ Tame u
  | .wk _ _ t | .mark _ t => Tame t

lemma tame_seq {r : URule} {Γ : ASeq} (h : r.fseq x Γ ≠ none)
    (c : r = .ctr → ∀ A, Γ (2::x) = some A → contractible A = true) : r.seq x Γ ≠ none := by
  cases r with
  | ctr =>
    simp only [URule.fseq] at h
    simp only [URule.seq]
    cases e : Γ (2::x) <;> cases f : Γ (3::x) <;> simp_all
  | _ => exact h

/-- These are the marked proofs of LK*W. -/
theorem tame_lift (h : Tame t) (w : t.WF) : ∃ m : Marked.MPT, m.WF ∧ ofM m = t := by
  induction t with
  | ax x y n => exact ⟨.ax x y n,w,rfl⟩
  | ident => exact h.elim
  | star => exact ⟨.star,trivial,rfl⟩
  | un r x p ih =>
    obtain ⟨m,k,rfl⟩ := ih h.1 w.1
    have c := ofM_concl k
    refine ⟨.un r x m,⟨k,?_,c ▸ w.2.2⟩,rfl⟩
    exact c ▸ tame_seq w.2.1 h.2
  | and x p q ip iq =>
    obtain ⟨m,k,rfl⟩ := ip h.1 w.1
    obtain ⟨n,l,rfl⟩ := iq h.2 w.2.1
    refine ⟨.and x m n,⟨k,l,?_⟩,rfl⟩
    have := w.2.2
    rwa [ofM_concl k,ofM_concl l] at this
  | mix p q ip iq =>
    obtain ⟨m,k,rfl⟩ := ip h.1 w.1
    obtain ⟨n,l,rfl⟩ := iq h.2 w.2.1
    refine ⟨.mix m n,⟨k,l,?_⟩,rfl⟩
    have := w.2.2
    rwa [ofM_concl k,ofM_concl l] at this
  | wk x A p ih =>
    obtain ⟨m,k,rfl⟩ := ih h w.1
    exact ⟨.wk x A m,⟨k,ofM_concl k ▸ w.2⟩,rfl⟩
  | mark x p ih =>
    obtain ⟨m,k,rfl⟩ := ih h w.1
    exact ⟨.mark x m,⟨k,ofM_concl k ▸ w.2⟩,rfl⟩

theorem tame_ofM {m : Marked.MPT} (h : m.WF) : Tame (ofM m) := by
  induction m with
  | ax | star => trivial
  | un r x p ih =>
    refine ⟨ih h.1,?_⟩
    rintro rfl A e
    have k := h.2.1
    rw [ofM_concl h.1] at e
    simp only [URule.seq,e] at k
    cases f : p.concl (3::x) with
    | none => simp [f] at k
    | some B =>
      simp only [f] at k
      split_ifs at k with g
      · exact g.2
      · exact (k rfl).elim
  | and _ _ _ i j | mix _ _ i j => exact ⟨i h.1,j h.2.1⟩
  | wk _ _ _ ih | mark _ _ ih => exact ih h.1

theorem tame_readdress {σ : Addr → Addr} {C : Set Addr} (U : Uni σ C) (o : ∀ z, t.Occurs z → z ∈ C)
    (h : Tame t) : Tame (t.readdress σ) := by
  induction t with
  | ax | star => trivial
  | ident => exact h.elim
  | un r x p ih =>
    have hx : x ∈ C := o x (.inl rfl)
    have op : ∀ z, p.Occurs z → z ∈ C := fun z m => o z (.inr m)
    refine ⟨ih op h.1,fun e A k => h.2 e A ?_⟩
    rw [← U.cons x hx 2,U.concl p op (U.closed x hx 2)] at k
    exact k
  | and x p q ip iq =>
    exact ⟨ip (fun z m => o z (.inr (.inl m))) h.1,iq (fun z m => o z (.inr (.inr m))) h.2⟩
  | mix p q ip iq => exact ⟨ip (fun z m => o z (.inl m)) h.1,iq (fun z m => o z (.inr m)) h.2⟩
  | wk x A p ih => exact ih (fun z m => o z (.inr m)) h
  | mark x p ih => exact ih o h

@[simp] lemma tame_marks (l : List Addr) (t : FPT) : Tame (marks l t) ↔ Tame t := by
  induction l with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- The rules without M3 stay in LK*W. -/
theorem LRule'.tame (m : LRule' p q) (h : FGood p) (k : Tame p) : Tame q := by
  cases m with
  | o2 b => exact tame_readdress (uni_drop _ _) (o2_occurs b h) k.1
  | @wun x y A r p b =>
    refine ⟨k.1,?_⟩
    rintro rfl B e
    refine k.2 rfl B ?_
    have : 2::x ≠ y := by rintro rfl; exact b (by simp [Inputs,URule.digits])
    simpa [FPT.concl,addRoot,this] using e
  | m2un => simpa [Tame] using k
  | o4 | wandL | wandR | wmixL | wmixR | m2and | m2mixL | m2mixR | m2andL | m2andR | m1R | m1L =>
    exact k
  | ww | m2wk | m2comm | m2idem => exact k
  | o3a | o3b | o3c | o3d => first | exact k.1 | exact ⟨k.1,fun e => by cases e⟩
  | m2side => exact k
  | m5L => exact k.2
  | m5R => exact k.1
  | m4 => trivial
  | m4id => exact k.elim

lemma tame_plug (C : Context) (c : p.concl = q.concl) (h : Tame p → Tame q) :
    Tame (C.plug p) → Tame (C.plug q) := by
  induction C with
  | hole => exact h
  | wk _ _ _ ih | mark _ _ ih => exact ih
  | un r x C ih =>
    intro k
    refine ⟨ih k.1,?_⟩
    rw [← plug_concl C c]
    exact k.2
  | andL _ _ _ ih | mixL _ _ ih => exact fun k => ⟨ih k.1,k.2⟩
  | andR _ _ _ ih | mixR _ _ ih => exact fun k => ⟨k.1,ih k.2⟩

/-! ## Paths inside LK*W -/

/-- A step without M3, in one of the two directions, that does not leave LK*W. -/
def Hop (p q : FPT) : Prop := (LStep' p q ∨ LStep' q p) ∧ (Tame p → Tame q)

/-- Paths of such steps. -/
def Way : FPT → FPT → Prop := Relation.ReflTransGen Hop

namespace Way

lemma refl (p : FPT) : Way p p := Relation.ReflTransGen.refl
lemma trans (e : Way p q) (d : Way q t) : Way p t := Relation.ReflTransGen.trans e d
lemma fwd (m : LRule' p q) (h : FGood p) : Way p q := .single ⟨.inl (.rule m h),m.tame h⟩
lemma bwd (m : LRule' p q) (h : FGood p) (k : Tame q → Tame p := by exact fun k => k) : Way q p :=
  .single ⟨.inr (.rule m h),k⟩

lemma _root_.PWS.LKStar.Weak.Full.Hop.structural (e : Hop p q) :
    (p.WF ↔ q.WF) ∧ p.concl = q.concl := by
  rcases e.1 with s|s
  · exact s.step.structural
  · exact ⟨s.step.structural.1.symm,s.step.structural.2.symm⟩

lemma ctx (C : Context) (e : Way p q) : Way (C.plug p) (C.plug q) := by
  induction e with
  | refl => exact refl _
  | tail _ s i => exact i.tail ⟨s.1.imp (.ctx C) (.ctx C),tame_plug C s.structural.2 s.2⟩

lemma wk (e : Way p q) : Way (.wk x A p) (.wk x A q) := e.ctx (.wk x A .hole)
lemma un (e : Way p q) : Way (.un r x p) (.un r x q) := e.ctx (.un r x .hole)
lemma mark (e : Way p q) : Way (.mark x p) (.mark x q) := e.ctx (.mark x .hole)
lemma andL (e : Way p q) : Way (.and x p t) (.and x q t) := e.ctx (.andL x .hole t)
lemma andR (e : Way p q) : Way (.and x t p) (.and x t q) := e.ctx (.andR x t .hole)
lemma mixL (e : Way p q) : Way (.mix p t) (.mix q t) := e.ctx (.mixL .hole t)
lemma mixR (e : Way p q) : Way (.mix t p) (.mix t q) := e.ctx (.mixR t .hole)

lemma structural (e : Way p q) : (p.WF ↔ q.WF) ∧ p.concl = q.concl := by
  induction e with
  | refl => exact ⟨Iff.rfl,rfl⟩
  | tail _ s i => exact ⟨i.1.trans s.structural.1,i.2.trans s.structural.2⟩

lemma good (e : Way p q) (h : FGood p) : FGood q :=
  ⟨e.structural.1.mp h.1,by rw [← e.structural.2]; exact h.2⟩

end Way

/-- A route without M3 from a well-formed source. -/
def Trip (p q : FPT) : Prop := FGood p → Way p q

namespace Trip

lemma refl (p : FPT) : Trip p p := fun _ => Way.refl _

lemma single (m : LRule' p q) : Trip p q := fun h => Way.fwd m h

lemma of_eq (e : Way p q) : Trip p q := fun _ => e

lemma trans (e : Trip p q) (d : Trip q t) : Trip p t := fun h => (e h).trans (d ((e h).good h))

lemma ctx (C : Context) (e : Trip p q) : Trip (C.plug p) (C.plug q) :=
  fun h => (e (Context.good h)).ctx C

lemma wk (e : Trip p q) : Trip (.wk x A p) (.wk x A q) := e.ctx (.wk x A .hole)

lemma un (e : Trip p q) : Trip (.un r x p) (.un r x q) := e.ctx (.un r x .hole)

lemma mark (e : Trip p q) : Trip (.mark x p) (.mark x q) := e.ctx (.mark x .hole)

lemma andL (e : Trip p q) : Trip (.and x p t) (.and x q t) := e.ctx (.andL x .hole t)

lemma andR (e : Trip p q) : Trip (.and x t p) (.and x t q) := e.ctx (.andR x t .hole)

lemma mixL (e : Trip p q) : Trip (.mix p t) (.mix q t) := e.ctx (.mixL .hole t)

lemma mixR (e : Trip p q) : Trip (.mix t p) (.mix t q) := e.ctx (.mixR t .hole)

/-- A rule applied backwards, once its source is known to be well formed. -/
lemma back (m : LRule' p q) (w : ∀ _ : FGood q, p.WF) (c : p.concl = q.concl)
    (k : Tame q → Tame p := by exact fun k => k) : Trip q p :=
  fun h => Way.bwd m (h.build (w h) c) k

end Trip

/-! ## Rules applied backwards -/

/-- M2(a) backwards: a mark passes below a weakening at another address. -/
lemma Trip.unwk (n : y ≠ x) : Trip (.wk x A (.mark y p)) (.mark y (.wk x A p)) :=
  Trip.back (.m2wk n) (fun h => ⟨⟨h.1.1.1, h.1.2⟩, by simpa [FPT.concl, addRoot, n] using h.1.1.2⟩) rfl

/-- M2(a) backwards throughW a unary rule at another address. -/
lemma Trip.unside (n : y ≠ x) (i : y ∉ Inputs r x) :
    Trip (.un r x (.mark y p)) (.mark y (.un r x p)) :=
  Trip.back (.m2side n) (fun h => ⟨⟨h.1.1.1, h.1.2.1, h.1.2.2⟩,
    wconcl_un_ne_none_of h.1.1.2 i h.1.2.2⟩) rfl

lemma Trip.unmixL : Trip (.mix (.mark y p) q) (.mark y (.mix p q)) := by
  intro h
  exact Way.bwd (.m2mixL h.1.1.2) (h.build ⟨⟨h.1.1.1, h.1.2⟩, mix_ne_none_left h.1.1.2⟩ rfl)

lemma Trip.unmixR : Trip (.mix p (.mark y q)) (.mark y (.mix p q)) := by
  intro h
  exact Way.bwd (.m2mixR h.1.2.1.2)
    (h.build ⟨⟨h.1.1, h.1.2.1.1, h.1.2.2⟩, mix_ne_none_right h.1.2.1.2⟩ rfl)

lemma Trip.unandL (n : y ≠ 0::x) : Trip (.and x (.mark y p) q) (.mark y (.and x p q)) := by
  intro h
  obtain ⟨_, _, px, _, _, p1, _⟩ := h.and_facts
  have a : p.concl y ≠ none := h.1.1.2
  have w : (FPT.and x p q).WF := ⟨h.1.1.1, h.1.2.1, h.1.2.2⟩
  have m : (FPT.and x p q).concl y ≠ none := by
    rw [and_concl_of_ne (by rintro rfl; exact a px) n (by rintro rfl; exact a p1)]
    exact or_ne_none_left a
  exact Way.bwd (.m2andL a n) (h.build ⟨w, m⟩ rfl)

lemma Trip.unandR (n : y ≠ 1::x) : Trip (.and x p (.mark y q)) (.mark y (.and x p q)) := by
  intro h
  obtain ⟨_, _, _, qx, _, _, q0⟩ := h.and_facts
  have a : q.concl y ≠ none := h.1.2.1.2
  have w : (FPT.and x p q).WF := ⟨h.1.1, h.1.2.1.1, h.1.2.2⟩
  have m : (FPT.and x p q).concl y ≠ none := by
    rw [and_concl_of_ne (by rintro rfl; exact a qx) (by rintro rfl; exact a q0) n]
    cases e : p.concl y <;> simp_all
  exact Way.bwd (.m2andR a n) (h.build ⟨w, m⟩ rfl)

/-- M2(b) backwards: marks on all inputs of a unary rule merge below it. -/
lemma Trip.unm2un : Trip (.un r x (marks (Inputs r x) p)) (.mark x (.un r x p)) := by
  intro h
  have w : (FPT.un r x p).WF := by
    obtain ⟨a, b, c⟩ := h.1
    rw [marks_wf] at a
    rw [marks_concl] at b c
    exact ⟨a.1, b, c⟩
  have m : (FPT.un r x p).concl x ≠ none := by
    have b := h.1.2.1
    rw [marks_concl] at b
    simpa [FPT.concl, unOp] using b
  exact Way.bwd .m2un (h.build ⟨w, m⟩ (by simp [FPT.concl])) (by simp [Tame])

/-- M2(b) backwards at a conjunction. -/
lemma Trip.unm2and : Trip (.and x (.mark (0::x) p) (.mark (1::x) q)) (.mark x (.and x p q)) := by
  intro h
  have w : (FPT.and x p q).WF := ⟨h.1.1.1, h.1.2.1.1, h.1.2.2⟩
  have m : (FPT.and x p q).concl x ≠ none := by
    simpa [FPT.concl] using andSeq_live h.1.1.2 h.1.2.1.2
  exact Way.bwd .m2and (h.build ⟨w, m⟩ rfl)

/-- M1 backwards: drop the mark on the right conjunct. -/
lemma Trip.unm1R : Trip (.and x (.wk (0::x) A p) (.mark (1::x) q)) (.and x (.wk (0::x) A p) q) :=
  Trip.back .m1R (fun h => ⟨h.1.1, h.1.2.1.1, h.1.2.2⟩) rfl

/-- M1 backwards: drop the mark on the left conjunct. -/
lemma Trip.unm1L : Trip (.and x (.mark (0::x) p) (.wk (1::x) B q)) (.and x p (.wk (1::x) B q)) :=
  Trip.back .m1L (fun h => ⟨h.1.1.1, h.1.2.1, h.1.2.2⟩) rfl

/-! ## Weakening stacks with marked blocks -/

lemma Way.inWkb (b : Bool) (e : Way p q) : Way (wkb b x A p) (wkb b x A q) := by
  cases b
  · exact e.wk
  · exact e.wk.mark

lemma Trip.inWkb (b : Bool) (e : Trip p q) : Trip (wkb b x A p) (wkb b x A q) := by
  cases b
  · exact e.wk
  · exact e.wk.mark

/-! ## Exchanging blocks -/

/-- Two blocks at different addresses exchange without M3. -/
lemma Trip.swap {b c : Bool} {F C : Formula} (n : x ≠ y) :
    Trip (wkb c y C (wkb b x F v)) (wkb b x F (wkb c y C v)) := by
  cases c <;> cases b
  · exact Trip.single .ww
  · exact (Trip.unwk n).trans (Trip.single .ww).mark
  · exact (Trip.single .ww).mark.trans (Trip.single (.m2wk (Ne.symm n)))
  · exact ((Trip.unwk n).mark.trans (Trip.single .m2comm)).trans
      ((Trip.single .ww).mark.mark.trans (Trip.single (.m2wk (Ne.symm n))).mark)

/-- Bring the block at `x` to the top of the stack. -/
lemma MPads.exposeW (s : MPads S p t) (h : FGood t) (n : p.concl x = none)
    (m : t.concl x ≠ none) : ∃ b v, (b = true → x ∈ S) ∧ MPads S p v ∧
      Way t (wkb b x ((t.concl x).getD (lit 0 false)) v) := by
  induction s with
  | base => exact (m n).elim
  | @cons c y C t k d i =>
    by_cases e : x = y
    · subst y
      refine ⟨c, t, k, d, ?_⟩
      simp only [wkb_concl, addRoot, ite_true, Option.getD_some]
      exact Way.refl _
    have g : (wkb c y C t).concl x = t.concl x := by simp [addRoot, e]
    obtain ⟨b, v, kb, l, u⟩ := i h.ofWkb (g ▸ m)
    refine ⟨b, wkb c y C v, kb, .cons k l, ?_⟩
    rw [g]
    have f := u.inWkb c (x := y) (A := C)
    exact f.trans (Trip.swap e (f.good h))

/-- Two plain stacks over the same base with the same conclusion are related. -/
lemma Pads.uniqueW (a : Pads p t) (b : Pads p q) (ht : FGood t) (hq : FGood q)
    (c : t.concl = q.concl) : Way t q := by
  induction b generalizing t with
  | base =>
    cases a with
    | base => exact Way.refl _
    | @wk x A v a =>
      have n : p.concl x ≠ none := by rw [← c]; simp [FPT.concl,addRoot]
      exact (n ((a.sub ht.wk n).symm.trans ht.1.2)).elim
  | @wk x A q b i =>
    have e : t.concl x = some A := by rw [c]; simp [FPT.concl,addRoot]
    have n : p.concl x = none := by
      by_contra m; exact m ((b.sub hq.wk m).symm.trans hq.1.2)
    obtain ⟨bb, v, kb, d, m⟩ := (MPads.of_pads (S := ∅) a).exposeW ht n (by simp [e])
    cases bb
    · rw [e,Option.getD_some] at m
      have w := m.good ht
      have f : v.concl = q.concl := by
        funext z
        by_cases l : z = x
        · subst z; exact w.1.2.trans hq.1.2.symm
        simpa [wkb, FPT.concl,addRoot,l] using congrFun (m.structural.2.symm.trans c) z
      exact m.trans (i d.pads w.wk hq.wk f).wk
    · exact (kb rfl).elim

/-! ## Normal forms modulo a stack with marked blocks -/

/-- `t` is equivalent, without M3, to a stack over `u` whose marked blocks lie in `S`. -/
def NormalW (S : Set Addr) (t u : FPT) := ∃ v, Way t v ∧ MPads S u v

lemma NormalW.refl (t : FPT) : NormalW S t t := ⟨_, Way.refl _, .base⟩

lemma NormalW.of_eq (e : Way t p) : NormalW S t p := ⟨_, e, .base⟩

lemma NormalW.pre (e : Way t p) (n : NormalW S p q) : NormalW S t q := by
  obtain ⟨v, b, a⟩ := n
  exact ⟨v, e.trans b, a⟩

lemma NormalW.addWkb {b : Bool} (k : b = true → x ∈ S) (n : NormalW S t p) :
    NormalW S (wkb b x A t) p := by
  obtain ⟨v, e, a⟩ := n
  exact ⟨_, e.inWkb b, .cons k a⟩

lemma NormalW.dead (n : NormalW S t p) (h : FGood t) (z : p.concl x = none)
    (m : t.concl x ≠ none) :
    ∃ b A v, (b = true → x ∈ S) ∧ Way t (wkb b x A v) ∧ MPads S p v := by
  obtain ⟨v, e, a⟩ := n
  obtain ⟨b, w, k, d, f⟩ := a.exposeW (e.good h) z (by rw [← e.structural.2]; exact m)
  exact ⟨b, _, w, k, e.trans f, d⟩

/-- With the base fixed and no marked blocks, the stack is unique. -/
lemma NormalW.finish (n : NormalW ∅ t p) (h : FGood t) (d : Pads p q) (w : FGood q)
    (c : q.concl = t.concl) : Way t q := by
  obtain ⟨v, b, a⟩ := n
  exact b.trans (a.pads.uniqueW d (b.good h) w (b.structural.2.symm.trans c.symm))

/-- Move every block of the stack throughW a rule. -/
lemma MPads.throughW (C : Context) (d : MPads S p v) (h : FGood (C.plug v))
    (step : ∀ (u : FPT) (b : Bool) (y : Addr) (B : Formula), MPads S p u →
      (b = true → y ∈ S) → Trip (C.plug (wkb b y B u)) (wkb b y B (C.plug u)))
    (done : FGood (C.plug p) → NormalW S (C.plug p) t) : NormalW S (C.plug v) t := by
  induction d with
  | base => exact done h
  | @cons b y B u k d ih =>
    have e := step _ _ _ _ d k h
    exact NormalW.pre e ((ih (e.good h).ofWkb).addWkb k)

lemma Trip.wkb_mixL (b : Bool) : Trip (.mix (wkb b y B u) q) (wkb b y B (.mix u q)) := by
  cases b
  · exact Trip.single .wmixL
  · exact Trip.unmixL.trans (Trip.single .wmixL).mark

lemma Trip.wkb_mixR (b : Bool) : Trip (.mix p (wkb b y B u)) (wkb b y B (.mix p u)) := by
  cases b
  · exact Trip.single .wmixR
  · exact Trip.unmixR.trans (Trip.single .wmixR).mark

lemma Trip.wkb_andL (b : Bool) (n : y ≠ 0::x) :
    Trip (.and x (wkb b y B u) q) (wkb b y B (.and x u q)) := by
  cases b
  · exact Trip.single (.wandL n)
  · exact (Trip.unandL n).trans (Trip.single (.wandL n)).mark

lemma Trip.wkb_andR (b : Bool) (n : y ≠ 1::x) :
    Trip (.and x p (wkb b y B u)) (wkb b y B (.and x p u)) := by
  cases b
  · exact Trip.single (.wandR n)
  · exact (Trip.unandR n).trans (Trip.single (.wandR n)).mark

lemma Trip.wkb_un (b : Bool) (i : y ∉ Inputs r x) :
    Trip (.un r x (wkb b y B u)) (wkb b y B (.un r x u)) := by
  cases b
  · exact Trip.single (.wun i)
  · intro h
    have n : y ≠ x := by
      rintro rfl
      exact absurd h.1.2.2 (by simp [addRoot])
    exact ((Trip.unside n i).trans (Trip.single (.wun i)).mark) h

lemma normal_mixW (h : FGood (.mix p q)) (s : NormalW S p (node a)) (d : NormalW S q (node b)) :
    NormalW S (.mix p q) (node (a.join b)) := by
  obtain ⟨v, e, l⟩ := s
  obtain ⟨w, f, r⟩ := d
  have c := (e.mixL (t := q)).trans (f.mixR (t := v))
  apply NormalW.pre c
  apply l.throughW (.mixL .hole w) (c.good h) (fun _ b _ _ _ _ => Trip.wkb_mixL b)
  intro k
  apply r.throughW (.mixR (node a) .hole) k (fun _ b _ _ _ _ => Trip.wkb_mixR b)
  intro z
  cases a with
  | zero => exact .of_eq (Way.fwd .m5L z)
  | tree u j =>
    cases b with
    | zero => exact .of_eq (Way.fwd .m5R z)
    | tree => exact NormalW.refl _

lemma normal_pairW (h : FGood (.and x p q)) (s : NormalW S p (node a)) (d : NormalW S q (node b))
    (ha : a.concl (0::x) ≠ none) (hb : b.concl (1::x) ≠ none) :
    NormalW S (.and x p q) (node (a.pair x b)) := by
  obtain ⟨v, e, l⟩ := s
  obtain ⟨w, f, r⟩ := d
  have c := (e.andL (t := q) (x := x)).trans (f.andR (t := v))
  apply NormalW.pre c
  apply l.throughW (.andL x .hole w) (c.good h)
    (fun u b y B k _ g => Trip.wkb_andL b (k.no_wk (Context.good (C := .andL x .hole w) g)
      (by simpa using ha)) g)
  intro k
  apply r.throughW (.andR x (node a) .hole) k
    (fun u b y B k _ g => Trip.wkb_andR b (k.no_wk (Context.good (C := .andR x (node a) .hole) g)
      (by simpa using hb)) g)
  intro _
  cases a with
  | zero => exact (ha rfl).elim
  | tree =>
    cases b with
    | zero => exact (hb rfl).elim
    | tree => exact NormalW.refl _

lemma normal_unW (h : FGood (.un r x p)) (s : NormalW S p (node a))
    (ha : ∀ z ∈ Inputs r x, a.concl z ≠ none) :
    NormalW S (.un r x p) (node (a.unary r x)) := by
  obtain ⟨v, e, l⟩ := s
  have c := e.un (r := r) (x := x)
  apply NormalW.pre c
  apply l.throughW (.un r x .hole) (c.good h)
    (fun u b y B k _ g => Trip.wkb_un b (fun i => k.no_wk (Context.good (C := .un r x .hole) g)
      (by simpa using ha y i) rfl) g)
  intro w
  cases a with
  | zero =>
    have d := w.1.2.1
    cases r <;> exact (d rfl).elim
  | tree => exact NormalW.refl _

/-! ## A conjunction with both conjuncts dead -/

/-- Both conjuncts exposeW a block; M1 or M2(b) backwards removes or merges their
marks, and O4 builds the weakening of the conjunction. -/
lemma normal_bothW {S₀ S₁ : Set Addr} (h : FGood (.and x p q))
    (s : NormalW S₀ p (node a)) (d : NormalW S₁ q (node b))
    (ha : a.concl (0::x) = none) (hb : b.concl (1::x) = none)
    (k₀ : ∀ z ∈ S₀, z ≠ 0::x → z ∈ S) (k₁ : ∀ z ∈ S₁, z ≠ 1::x → z ∈ S)
    (hx : 0::x ∈ S₀ → 1::x ∈ S₁ → x ∈ S) :
    NormalW S (.and x p q) (node (a.join b)) := by
  obtain ⟨b0, A, v, m0, e, l⟩ := s.dead h.and.1 (by simpa using ha) h.and_facts.1
  obtain ⟨b1, B, w, m1, f, r⟩ := d.dead h.and.2 (by simpa using hb) h.and_facts.2.1
  have c := (e.andL (t := q) (x := x)).trans (f.andR (t := wkb b0 (0::x) A v))
  have g := c.good h
  have gv := g.and.1.ofWkb
  have gw := g.and.2.ofWkb
  have lS : MPads S (node a) v := l.restrict gv fun z hz hv _ =>
    k₀ z hz (by rintro rfl; exact hv (MPads.not_root g.and.1))
  have rS : MPads S (node b) w := r.restrict gw fun z hz hv _ =>
    k₁ z hz (by rintro rfl; exact hv (MPads.not_root g.and.2))
  have fin : ∀ (bb : Bool), (bb = true → x ∈ S) →
      Trip (.and x (wkb b0 (0::x) A v) (wkb b1 (1::x) B w)) (wkb bb x (.conj A B) (.mix v w)) →
      NormalW S (.and x p q) (node (a.join b)) := by
    intro bb kb n
    have u := c.trans (n g)
    have gm : FGood (FPT.mix v w) := (u.good h).ofWkb
    exact .pre u ((normal_mixW gm ⟨_, Way.refl _, lS⟩ ⟨_, Way.refl _, rS⟩).addWkb kb)
  cases b0 <;> cases b1
  · exact fin false (fun e => by cases e) (Trip.single .o4)
  · exact fin false (fun e => by cases e) (Trip.unm1R.trans (Trip.single .o4))
  · exact fin false (fun e => by cases e) (Trip.unm1L.trans (Trip.single .o4))
  · exact fin true (fun _ => hx (m0 rfl) (m1 rfl)) (Trip.unm2and.trans (Trip.single .o4).mark)

/-! ## Unary rules -/

lemma NormalW.mono (n : NormalW T t u) (c : T ⊆ S) : NormalW S t u := by
  obtain ⟨v, e, d⟩ := n
  exact ⟨v, e, d.mono c⟩

lemma normal_or0W (h : FGood (.un (.or₀ B) x p)) (s : NormalW (pull S (.or₀ B) x) p (node a))
    (hx : x ∉ S) : NormalW S (.un (.or₀ B) x p) (node (a.rebuild (.or₀ B) x p.concl)) := by
  simp only [Part.rebuild]
  split
  next n =>
    obtain ⟨b0, A, v, m0, e, l⟩ := s.dead h.un (by simpa using n)
      (URule.finput_ne_none h.1.2.1 (by simp [URule.digits]))
    obtain rfl := plain_input hx m0 (by simp [Inputs, URule.digits])
    have c := e.un (r := .or₀ B) (x := x)
    exact .pre (c.trans (Way.fwd .o3c (c.good h)))
      (NormalW.addWkb (b := false) (fun e => by cases e)
        (⟨_, Way.refl _, l.mono (pull_sub hx)⟩ : NormalW S v (node a)))
  next n => exact normal_unW h (s.mono (pull_sub hx)) (by simpa [Inputs, URule.digits])

lemma normal_or1W (h : FGood (.un (.or₁ A) x p)) (s : NormalW (pull S (.or₁ A) x) p (node a))
    (hx : x ∉ S) : NormalW S (.un (.or₁ A) x p) (node (a.rebuild (.or₁ A) x p.concl)) := by
  simp only [Part.rebuild]
  split
  next n =>
    obtain ⟨b1, B, v, m1, e, l⟩ := s.dead h.un (by simpa using n)
      (URule.finput_ne_none h.1.2.1 (by simp [URule.digits]))
    obtain rfl := plain_input hx m1 (by simp [Inputs, URule.digits])
    have c := e.un (r := .or₁ A) (x := x)
    exact .pre (c.trans (Way.fwd .o3d (c.good h)))
      (NormalW.addWkb (b := false) (fun e => by cases e)
        (⟨_, Way.refl _, l.mono (pull_sub hx)⟩ : NormalW S v (node a)))
  next n => exact normal_unW h (s.mono (pull_sub hx)) (by simpa [Inputs, URule.digits])

lemma normal_or2W (h : FGood (.un .or₂ x p)) (s : NormalW (pull S .or₂ x) p (node a))
    (hx : x ∉ S) : NormalW S (.un .or₂ x p) (node (a.rebuild .or₂ x p.concl)) := by
  by_cases n : a.concl (0::x) = none
  · obtain ⟨b0, A, v, m0, e, l⟩ := s.dead h.un (by simpa using n)
      (URule.finput_ne_none h.1.2.1 (by simp [URule.digits]))
    obtain rfl := plain_input hx m0 (by simp [Inputs, URule.digits])
    have c := e.un (r := .or₂) (x := x)
    have m := c.trans (Way.fwd .o3a (c.good h))
    apply NormalW.pre m
    have u := normal_or1W (m.good h) (a := a)
      ⟨_, Way.refl _, l.mono (pull_or_sub hx (.or₁ A) (by simp [Inputs, URule.digits]))⟩ hx
    simpa [Part.rebuild, n, e.structural.2, FPT.concl, addRoot, wkb] using u
  by_cases k : a.concl (1::x) = none
  · obtain ⟨b1, B, v, m1, e, l⟩ := s.dead h.un (by simpa using k)
      (URule.finput_ne_none h.1.2.1 (by simp [URule.digits]))
    obtain rfl := plain_input hx m1 (by simp [Inputs, URule.digits])
    have c := e.un (r := .or₂) (x := x)
    have m := c.trans (Way.fwd .o3b (c.good h))
    apply NormalW.pre m
    have u := normal_or0W (m.good h) (a := a)
      ⟨_, Way.refl _, l.mono (pull_or_sub hx (.or₀ B) (by simp [Inputs, URule.digits]))⟩ hx
    simpa [Part.rebuild, n, k, e.structural.2, FPT.concl, addRoot, wkb] using u
  simpa [Part.rebuild, n, k] using
    normal_unW h (s.mono (pull_sub hx)) (by simp [Inputs, URule.digits, n, k])

lemma normal_copyW {c d : ℕ} (bc : Copies d c) (h : FGood (.un .ctr x p))
    (s : NormalW (pull S .ctr x) p (node a)) (hx : x ∉ S) (e : a.concl (d::x) = none) :
    NormalW S (.un .ctr x p) (node (if a.concl (c::x) = none then a else a.rise x c)) := by
  have di : d::x ∈ Inputs .ctr x := by
    rcases bc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Inputs, URule.digits]
  obtain ⟨b0, A, v, m0, f, l⟩ := s.dead h.un (by simpa using e) (URule.finput_ne_none h.1.2.1 di)
  obtain rfl := plain_input hx m0 di
  have m := f.un (r := .ctr) (x := x)
  have w := m.good h
  have so := (only_copy bc w).1
  refine ⟨_, m.trans (Way.fwd (.o2 bc) w), pads_drop' w.un.wk so l ?_⟩
  intro z hz hv
  obtain ⟨i, zs⟩ := (mem_pull_of_not hx).mp hz
  have nx : ¬ x <:+ z := by
    intro u
    apply i
    rw [so.only z hv u]
    rcases bc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Inputs, URule.digits]
  rw [drop_out nx]
  exact zs

lemma normal_ctrW (h : FGood (.un .ctr x p)) (s : NormalW (pull S .ctr x) p (node a))
    (hx : x ∉ S) : NormalW S (.un .ctr x p) (node (a.rebuild .ctr x p.concl)) := by
  by_cases n : a.concl (2::x) = none
  · simpa only [Part.rebuild, ite_eq_left n] using normal_copyW (.inl ⟨rfl, rfl⟩) h s hx n
  by_cases k : a.concl (3::x) = none
  · simpa [Part.rebuild, n, k] using normal_copyW (.inr ⟨rfl, rfl⟩) h s hx k
  simpa [Part.rebuild, n, k] using
    normal_unW h (s.mono (pull_sub hx)) (by simp [Inputs, URule.digits, n, k])

/-! ## Unary rules at a dead address -/

/-- At `x ∈ S` every input of the rule is dead. Plain dead inputs are removed by O3
or O2; marked ones merge below the rule by M2(b) backwards, which leaves a marked
weakening at `x`. -/
lemma normal_deadW (h : FGood (.un r x p)) (s : NormalW (pull S r x) p (node a)) (hx : x ∈ S)
    (hd : ∀ z ∈ Inputs r x, a.concl z = none) : NormalW S (.un r x p) (node a) := by
  have restr : ∀ {v : FPT}, FGood v → MPads (pull S r x) (node a) v →
      (∀ z ∈ Inputs r x, v.concl z = none) → MPads S (node a) v := fun gv l k =>
    l.restrict gv fun z hz hv _ => mem_pull_of_mem hz (fun i => hv (k z i))
  have fin : ∀ {v t : FPT} {F : Formula} (bb : Bool), MPads S (node a) v →
      Way (.un r x p) t → (FGood t → Way t (wkb bb x F v)) →
      NormalW S (.un r x p) (node a) := by
    intro v t F bb lS c n
    have N : NormalW S v (node a) := ⟨_, Way.refl _, lS⟩
    exact .pre (c.trans (n (c.good h))) (N.addWkb (fun _ => hx))
  have two : ∀ {d₀ d₁ : ℕ}, d₀::x ∈ Inputs r x → d₁::x ∈ Inputs r x → d₀ ≠ d₁ →
      (∀ z ∈ Inputs r x, z = d₀::x ∨ z = d₁::x) →
      ∃ b0 b1 A B v, (b0 = true → d₀::x ∈ pull S r x) ∧ (b1 = true → d₁::x ∈ pull S r x) ∧
        Way p (wkb b0 (d₀::x) A (wkb b1 (d₁::x) B v)) ∧ MPads S (node a) v ∧
        (∀ z, v.concl z ≠ none → ¬ x <:+ z ∧ ¬ z <:+ x) := by
    intro d₀ d₁ i0 i1 nd all
    obtain ⟨b0, A, v0, m0, e0, l0⟩ := s.dead h.un (by simpa using hd _ i0)
      (URule.finput_ne_none h.1.2.1 i0)
    have g0 := e0.good h.un
    have p1 : v0.concl (d₁::x) ≠ none := by
      have k := URule.finput_ne_none h.1.2.1 i1
      rw [e0.structural.2] at k
      simpa [addRoot, show d₁::x ≠ d₀::x by simp [Ne.symm nd]] using k
    have N0 : NormalW (pull S r x) v0 (node a) := ⟨_, Way.refl _, l0⟩
    obtain ⟨b1, B, v, m1, e1, l1⟩ := N0.dead g0.ofWkb (by simpa using hd _ i1) p1
    have E := e0.trans (e1.inWkb b0)
    have g := E.good h.un
    have z0 : v.concl (d₀::x) = none := by
      have k := MPads.not_root g
      simpa [addRoot, show d₀::x ≠ d₁::x by simp [nd]] using k
    have z1 : v.concl (d₁::x) = none := MPads.not_root g.ofWkb
    have gv := g.ofWkb.ofWkb
    refine ⟨b0, b1, A, B, v, m0, m1, E, restr gv l1 ?_, ?_⟩
    · intro z i
      rcases all z i with rfl | rfl
      · exact z0
      · exact z1
    · intro z hz
      have pz : p.concl z ≠ none := by
        rw [E.structural.2]
        have a0 : z ≠ d₀::x := by rintro rfl; exact hz z0
        have a1 : z ≠ d₁::x := by rintro rfl; exact hz z1
        simpa [addRoot, a0, a1] using hz
      refine un_roots_incomp h pz ?_
      intro i
      rcases all z i with rfl | rfl
      · exact hz z0
      · exact hz z1
  cases r with
  | or₀ B =>
    have i0 : 0::x ∈ Inputs (.or₀ B) x := by simp [Inputs, URule.digits]
    obtain ⟨b0, A, v, m0, e, l⟩ := s.dead h.un (by simpa using hd _ i0)
      (URule.finput_ne_none h.1.2.1 i0)
    have c := e.un (r := .or₀ B) (x := x)
    have g := c.good h
    have lS := restr g.un.ofWkb l (by simpa [Inputs, URule.digits] using MPads.not_root g.un)
    cases b0
    · exact fin false lS c (Trip.single .o3c)
    · exact fin true lS c ((Trip.unm2un (r := .or₀ B) (x := x) (p := .wk (0::x) A v)).trans
        (Trip.single .o3c).mark)
  | or₁ A =>
    have i1 : 1::x ∈ Inputs (.or₁ A) x := by simp [Inputs, URule.digits]
    obtain ⟨b1, B, v, m1, e, l⟩ := s.dead h.un (by simpa using hd _ i1)
      (URule.finput_ne_none h.1.2.1 i1)
    have c := e.un (r := .or₁ A) (x := x)
    have g := c.good h
    have lS := restr g.un.ofWkb l (by simpa [Inputs, URule.digits] using MPads.not_root g.un)
    cases b1
    · exact fin false lS c (Trip.single .o3d)
    · exact fin true lS c ((Trip.unm2un (r := .or₁ A) (x := x) (p := .wk (1::x) B v)).trans
        (Trip.single .o3d).mark)
  | or₂ =>
    obtain ⟨b0, b1, A, B, v, -, -, E, lS, -⟩ := two (d₀ := 0) (d₁ := 1)
      (by simp [Inputs, URule.digits]) (by simp [Inputs, URule.digits]) (by decide)
      (by simp [Inputs, URule.digits])
    have c := E.un (r := .or₂) (x := x)
    have n10 : (1::x : Addr) ≠ 0::x := by simp
    cases b0 <;> cases b1
    · exact fin false lS c ((Trip.single .o3a).trans (Trip.single .o3d))
    · exact fin true lS c ((Trip.single .o3a).trans
        ((Trip.unm2un (r := .or₁ A) (x := x) (p := .wk (1::x) B v)).trans (Trip.single .o3d).mark))
    · exact fin true lS c (((Trip.swap (b := false) (c := true) (F := B) (C := A) (v := v)
        n10).un).trans ((Trip.single .o3b).trans
        ((Trip.unm2un (r := .or₀ B) (x := x) (p := .wk (0::x) A v)).trans (Trip.single .o3c).mark)))
    · exact fin true lS c (((Trip.unwk (A := A) (p := .wk (1::x) B v) n10).mark.un).trans
        ((Trip.unm2un (r := .or₂) (x := x) (p := .wk (0::x) A (.wk (1::x) B v))).trans
          ((Trip.single .o3a).trans (Trip.single .o3d)).mark))
  | ctr =>
    obtain ⟨b0, b1, A, B, v, -, -, E, lS, inc⟩ := two (d₀ := 2) (d₁ := 3)
      (by simp [Inputs, URule.digits]) (by simp [Inputs, URule.digits]) (by decide)
      (by simp [Inputs, URule.digits])
    have c := E.un (r := .ctr) (x := x)
    have gv : v.WF := (E.good h.un).ofWkb.ofWkb.1
    have fx : ∀ c' : ℕ, v.readdress (dropCopy x c') = v := fun c' =>
      readdress_drop_fix gv inc
    have dr : ∀ c' : ℕ, dropCopy x c' (c'::x) = x := fun c' => drop_append x c' []
    have n32 : (3::x : Addr) ≠ 2::x := by simp
    cases b0
    · have k : (wkb b1 (3::x) B v).readdress (dropCopy x 3) = wkb b1 x B v := by
        rw [wkb_readdress, dr, fx]
      refine fin (F := B) b1 lS c ?_
      rw [← k]
      exact Trip.single (.o2 (.inl ⟨rfl, rfl⟩))
    cases b1
    · have k : (wkb true (2::x) A v).readdress (dropCopy x 2) = wkb true x A v := by
        rw [wkb_readdress, dr, fx]
      refine fin (F := A) true lS c ((Trip.swap (b := false) (c := true) (F := B) (C := A) (v := v)
        n32).un.trans ?_)
      rw [← k]
      exact Trip.single (.o2 (.inr ⟨rfl, rfl⟩))
    · have k : (FPT.wk (3::x) B v).readdress (dropCopy x 3) = .wk x B v := by
        change (wkb false (3::x) B v).readdress (dropCopy x 3) = wkb false x B v
        rw [wkb_readdress, dr, fx]
      refine fin (F := B) true lS c (((Trip.unwk (A := A) (p := .wk (3::x) B v) n32).mark.un).trans
        ((Trip.unm2un (r := .ctr) (x := x) (p := .wk (2::x) A (.wk (3::x) B v))).trans ?_))
      have o : Trip (.un .ctr x (.wk (2::x) A (.wk (3::x) B v))) (.wk x B v) := by
        rw [← k]; exact Trip.single (.o2 (.inl ⟨rfl, rfl⟩))
      exact o.mark

/-- Rebuilding a unary rule, without M3. -/
lemma normal_rebuildW (h : FGood (.un r x p)) (s : NormalW (pull S r x) p (node a))
    (hd : x ∈ S → ∀ z ∈ Inputs r x, a.concl z = none) :
    NormalW S (.un r x p) (node (a.rebuild r x p.concl)) := by
  by_cases hx : x ∈ S
  · rw [rebuild_dead (hd hx)]
    exact normal_deadW h s hx (hd hx)
  cases r with
  | or₀ => exact normal_or0W h s hx
  | or₁ => exact normal_or1W h s hx
  | or₂ => exact normal_or2W h s hx
  | ctr => exact normal_ctrW h s hx

/-! ## Pushing marks without M3 -/

/-- A mark that reaches the weakening at its own address stays on it. -/
lemma push_wkW (l : List Addr) (h : FGood (marks l (.wk x A p))) :
    ∃ (b : Bool) (k : List Addr), (b = true ↔ x ∈ l) ∧
      Way (marks l (.wk x A p)) (wkb b x A (marks k p)) ∧ ∀ z, z ≠ x → (z ∈ k ↔ z ∈ l) := by
  induction l with
  | nil => exact ⟨false, [], by simp, Way.refl _, by simp⟩
  | cons y l ih =>
    obtain ⟨b, k, hb, e, m⟩ := ih h.mark
    have c := e.mark (x := y)
    by_cases n : y = x
    · subst y
      cases b
      · exact ⟨true, k, by simp, c, fun z v => by simp [v, m z v]⟩
      · exact ⟨true, k, by simp, c.trans (Way.fwd .m2idem (c.good h)),
          fun z v => by simp [v, m z v]⟩
    cases b
    · exact ⟨false, y::k, by simp [Ne.symm n, hb], c.trans (Way.fwd (.m2wk n) (c.good h)),
        fun z v => by simp [m z v]⟩
    · have d := c.trans (Way.fwd .m2comm (c.good h))
      exact ⟨true, y::k, by simp [hb.mp rfl], d.trans ((Way.fwd (.m2wk n)
        (Context.good (C := .mark x .hole) (d.good h))).mark), fun z v => by simp [m z v]⟩

lemma push_unW (l : List Addr) (h : FGood (marks l (.un r x p))) :
    ∃ k, Way (marks l (.un r x p)) (.un r x (marks k p)) ∧
      ∀ z, z ≠ x → (z ∈ k ↔ if z ∈ Inputs r x then x ∈ l else z ∈ l) := by
  induction l with
  | nil => exact ⟨[],Way.refl _,by simp⟩
  | cons y l ih =>
    obtain ⟨k,e,m⟩ := ih h.mark
    have c := e.mark (x:=y)
    by_cases n : y = x
    · subst y
      refine ⟨Inputs r x ++ k,by rw [marks_append]; exact c.trans (Way.fwd .m2un (c.good h)),?_⟩
      intro z nx
      -- At the principal address there is no root in the premise.
      by_cases u : z ∈ Inputs r x
      · simp [u]
      simp [nx,u,m z nx]
    have w : y ∉ Inputs r x := by
      intro a
      have v := h.1.2
      rw [marks_concl] at v
      exact v (unOp_input _ _ a)
    refine ⟨y::k,c.trans (Way.fwd (.m2side n) (c.good h)),?_⟩
    intro z nx; simp only [List.mem_cons,m z nx]; split <;> grind

lemma push_mixW (l : List Addr) (h : FGood (marks l (.mix p q))) :
    ∃ j k, Way (marks l (.mix p q)) (.mix (marks j p) (marks k q)) ∧
      (∀ z, p.concl z ≠ none → (z ∈ j ↔ z ∈ l)) ∧
      (∀ z, q.concl z ≠ none → (z ∈ k ↔ z ∈ l)) := by
  induction l with
  | nil => exact ⟨[],[],Way.refl _,by simp⟩
  | cons y l ih =>
    obtain ⟨j,k,e,a,b⟩ := ih h.mark
    have c := e.mark (x:=y)
    have v := h.1.2
    rw [marks_concl] at v
    by_cases n : p.concl y ≠ none
    · have w := ((unmarked_good h.mark).1.2.2 y).resolve_left n
      refine ⟨y::j,k,c.trans (Way.fwd (.m2mixL (by simpa using n)) (c.good h)),?_,?_⟩
      · intro z u; simp [a z u]
      intro z u; simp [b z u,show z ≠ y by rintro rfl; exact u w]
    have m : q.concl y ≠ none := by simpa [FPT.concl,mixOp,not_not.mp n] using v
    refine ⟨j,y::k,c.trans (Way.fwd (.m2mixR (by simpa using m)) (c.good h)),?_,?_⟩
    · intro z u; simp [a z u,show z ≠ y by rintro rfl; exact n u]
    intro z u; simp [b z u]

lemma push_andW (l : List Addr) (h : FGood (marks l (.and x p q))) :
    ∃ j k, Way (marks l (.and x p q)) (.and x (marks j p) (marks k q)) ∧
      (∀ z, p.concl z ≠ none → (z ∈ j ↔ if z = 0::x then x ∈ l else z ∈ l)) ∧
      (∀ z, q.concl z ≠ none → (z ∈ k ↔ if z = 1::x then x ∈ l else z ∈ l)) := by
  induction l with
  | nil => exact ⟨[],[],Way.refl _,by simp⟩
  | cons y l ih =>
    obtain ⟨j,k,e,a,b⟩ := ih h.mark
    have c := e.mark (x:=y)
    obtain ⟨_,_,px,qx,d,_,_⟩ := (unmarked_good h.mark).and_facts
    have v := h.1.2
    rw [marks_concl] at v
    by_cases n : y = x
    · subst y
      refine ⟨(0::x)::j,(1::x)::k,c.trans (Way.fwd .m2and (c.good h)),?_,?_⟩
      · intro z u; simp only [List.mem_cons,a z u]; split <;> grind
      intro z u; simp only [List.mem_cons,b z u]; split <;> grind
    have n0 : y ≠ 0::x := by rintro rfl; exact v (andOp_zero _ _ _)
    have n1 : y ≠ 1::x := by rintro rfl; exact v (andOp_one _ _ _)
    by_cases m : p.concl y ≠ none
    · have w := (d y).resolve_left m
      refine ⟨y::j,k,c.trans (Way.fwd (.m2andL (by simpa using m) n0) (c.good h)),?_,?_⟩
      · intro z u; simp only [List.mem_cons,a z u]; split <;> grind
      intro z u; simp only [List.mem_cons,b z u]; split <;> grind
    have r : q.concl y ≠ none := by
      simpa [FPT.concl,andOp,n,n0,n1,not_not.mp m] using v
    refine ⟨j,y::k,c.trans (Way.fwd (.m2andR (by simpa using r) n1) (c.good h)),?_,?_⟩
    · intro z u; simp only [List.mem_cons,a z u]; split <;> grind
    intro z u; simp only [List.mem_cons,b z u]; split <;> grind

/-! ## Marked leaves -/

lemma Trip.markPast {b : Bool} {C : Formula} (n : x ≠ y) :
    Trip (.mark x (wkb b y C t)) (wkb b y C (.mark x t)) := by
  cases b
  · exact Trip.single (.m2wk n)
  · exact (Trip.single .m2comm).trans (Trip.single (.m2wk n)).mark

/-- Marks over a stack above ∗ move up by M2; a mark that meets its own weakening
stays on it, and a repeated mark is merged by M2. -/
lemma absorbW (s : MPads S .star p) (h : FGood (.mark x p)) (hx : x ∈ S) :
    ∃ v, Way (.mark x p) v ∧ MPads S .star v := by
  induction s with
  | base => exact (h.1.2 rfl).elim
  | @cons b y C t k d ih =>
    by_cases e : x = y
    · subst y
      cases b
      · exact ⟨_, Way.refl _, .cons (b := true) (fun _ => hx) d⟩
      · exact ⟨_, Way.fwd .m2idem h, .cons k d⟩
    · have c := Trip.markPast (b := b) (C := C) (t := t) e h
      obtain ⟨v, f, d'⟩ := ih (c.good h).ofWkb
      exact ⟨_, c.trans (f.inWkb b), .cons k d'⟩

lemma marked_axW (h : FGood (marks l (.ax x y n))) (m : l ≠ []) (hl : ∀ z ∈ l, z ∈ S) :
    NormalW S (marks l (.ax x y n)) .star := by
  induction l with
  | nil => contradiction
  | cons z l ih =>
    by_cases d : l = []
    · subst l
      have w : z = x ∨ z = y := by
        have v := h.1.2
        simp only [marks,FPT.concl,axOp] at v
        split_ifs at v <;> grind
      exact ⟨_, Way.fwd (.m4 w) h,
        .cons (b := false) (fun e => by cases e) (.cons (b := false) (fun e => by cases e) .base)⟩
    obtain ⟨v, e, s⟩ := ih h.mark d (fun z' hz => hl z' (List.mem_cons_of_mem _ hz))
    have c := e.mark (x := z)
    obtain ⟨v', e', s'⟩ := absorbW s (c.good h) (hl z (by simp))
    exact ⟨v', c.trans e', s'⟩

lemma marked_identW (h : FGood (marks l (.ident x y A))) (m : l ≠ []) (hl : ∀ z ∈ l, z ∈ S) :
    NormalW S (marks l (.ident x y A)) .star := by
  induction l with
  | nil => contradiction
  | cons z l ih =>
    by_cases d : l = []
    · subst l
      have w : z = x ∨ z = y := by
        have v := h.1.2
        simp only [marks,FPT.concl,axOp] at v
        split_ifs at v <;> grind
      exact ⟨_, Way.fwd (.m4id w) h,
        .cons (b := false) (fun e => by cases e) (.cons (b := false) (fun e => by cases e) .base)⟩
    obtain ⟨v, e, s⟩ := ih h.mark d (fun z' hz => hl z' (List.mem_cons_of_mem _ hz))
    have c := e.mark (x := z)
    obtain ⟨v', e', s'⟩ := absorbW s (c.good h) (hl z (by simp))
    exact ⟨v', c.trans e', s'⟩

/-! ## Conjunctions with a dead conjunct -/

lemma NormalW.restrict (n : NormalW T t u) (h : FGood t)
    (k : ∀ z ∈ T, u.concl z = none → z ∈ S) : NormalW S t u := by
  obtain ⟨v, e, d⟩ := n
  exact ⟨v, e, d.restrict (e.good h) fun z hz _ hn => k z hz hn⟩

/-- The left conjunct is dead and `x ∉ S`: M1 marks the right conjunct. -/
lemma dead_leftW (h : FGood (.and x p q)) (ox : x ∉ S)
    (lp : NormalW (force S (0::x) (x ∈ S)) p (node a)) (z : a.concl (0::x) = none)
    (r : FGood (.mark (1::x) q) → NormalW (force S (1::x) True) (.mark (1::x) q) (node b))
    (w : b.concl (1::x) = none) : NormalW S (.and x p q) (node (a.join b)) := by
  obtain ⟨b0, A, v, m0, e, l⟩ := lp.dead h.and.1 (by simpa using z) h.and_facts.1
  have : b0 = false := by
    cases b0
    · rfl
    · exact absurd (m0 rfl) (by simp [force, ox])
  subst this
  have c := e.andL (t := q) (x := x)
  have d := c.trans (Way.fwd .m1R (c.good h))
  have t := d.good h
  exact .pre d (normal_bothW t ⟨_, Way.refl _, .cons (b := false) (fun e => by cases e) l⟩
    (r t.and.2) z w (fun _ hz n => force_ne hz n) (fun _ hz n => force_ne hz n)
    (fun h0 _ => by simpa [force] using h0))

/-- The right conjunct is dead and `x ∉ S`: M1 marks the left conjunct. -/
lemma dead_rightW (h : FGood (.and x p q)) (ox : x ∉ S)
    (rq : NormalW (force S (1::x) (x ∈ S)) q (node b)) (w : b.concl (1::x) = none)
    (l : FGood (.mark (0::x) p) → NormalW (force S (0::x) True) (.mark (0::x) p) (node a))
    (z : a.concl (0::x) = none) : NormalW S (.and x p q) (node (a.join b)) := by
  obtain ⟨b1, B, v, m1, e, r⟩ := rq.dead h.and.2 (by simpa using w) h.and_facts.2.1
  have : b1 = false := by
    cases b1
    · rfl
    · exact absurd (m1 rfl) (by simp [force, ox])
  subst this
  have c := e.andR (t := p) (x := x)
  have d := c.trans (Way.fwd .m1L (c.good h))
  have t := d.good h
  exact .pre d (normal_bothW t (l t.and.1) ⟨_, Way.refl _, .cons (b := false) (fun e => by cases e) r⟩
    z w (fun _ hz n => force_ne hz n) (fun _ hz n => force_ne hz n)
    (fun _ h1 => by simpa [force] using h1))

/-! ## Lemma R′_F -/

/-- **Lemma R′_F before fixing the order of the stack.** Marking the live roots of
`S` is equivalent, without M3, to a stack over the excised proof whose marked
weakenings lie in `S`. -/
theorem local_pruneW (u : FPT) (o : u.Ordinary) (h : FGood u) (f : u.Wire → ι)
    (hf : Function.Injective f) (S : Set Addr) (l : List Addr) (w : FGood (marks l u))
    (c : Covers u l S) : NormalW S (marks l u) (node (prune u f S)) := by
  induction u generalizing S l with
  | ax x y n =>
    have hl : ∀ z ∈ l, z ∈ S := fun z hz =>
      (c z (by simpa using ((marks_wf l _).mp w.1).2 z hz)).mp hz
    simp only [prune]
    split
    next a =>
      apply marked_axW w ?_ hl
      rintro rfl
      rcases a with a|a
      · exact List.not_mem_nil ((c x (by simp [FPT.concl,axOp])).mpr a)
      exact List.not_mem_nil ((c y (by simp [FPT.concl,axOp,show y ≠ x from Ne.symm h.1])).mpr a)
    next a =>
      cases l with
      | nil => exact NormalW.refl _
      | cons z l =>
        have m : (FPT.ax x y n).concl z ≠ none := by simpa using w.1.2
        have v := (c z m).mp (by simp)
        simp only [FPT.concl,axOp] at m
        split_ifs at m <;> grind
  | ident x y A =>
    have hl : ∀ z ∈ l, z ∈ S := fun z hz =>
      (c z (by simpa using ((marks_wf l _).mp w.1).2 z hz)).mp hz
    simp only [prune]
    split
    next a =>
      apply marked_identW w ?_ hl
      rintro rfl
      rcases a with a|a
      · exact List.not_mem_nil ((c x (by simp [FPT.concl,axOp])).mpr a)
      exact List.not_mem_nil
        ((c y (by simp [FPT.concl,axOp,show y ≠ x from Ne.symm h.1.2])).mpr a)
    next a =>
      cases l with
      | nil => exact NormalW.refl _
      | cons z l =>
        have m : (FPT.ident x y A).concl z ≠ none := by simpa using w.1.2
        have v := (c z m).mp (by simp)
        simp only [FPT.concl,axOp] at m
        split_ifs at m <;> grind
  | star => exact o.elim
  | mark => exact o.elim
  | wk x A p ih =>
    obtain ⟨b, k, hb, e, d⟩ := push_wkW (p := p) (x := x) (A := A) l w
    apply NormalW.pre e
    refine NormalW.addWkb (fun e' => (c x (by simp [FPT.concl, addRoot])).mp (hb.mp e')) ?_
    refine ih o h.wk f hf S k (e.good w).ofWkb ?_
    intro z m
    have n : z ≠ x := by rintro rfl; exact m (by simpa using h.1.2)
    exact (d z n).trans (c z (by simp only [FPT.concl,addRoot,n,ite_false]; exact m))
  | un r x p ih =>
    obtain ⟨k, e, d⟩ := push_unW (p := p) (x := x) (r := r) l w
    have a := covers_un (p := p) (r := r) (x := x) (unmarked_good w) c d
    have m := ih o h.un f hf (pull S r x) k (e.good w).un a
    apply NormalW.pre e
    simpa only [prune, marks_concl] using normal_rebuildW (e.good w) m
      (fun hx z i => absent_dead h.un hf (mem_pull_input i hx))
  | mix p q ip iq =>
    change p.Wire ⊕ q.Wire → ι at f
    obtain ⟨j, k, e, a, b⟩ := push_mixW (p := p) (q := q) l w
    apply NormalW.pre e
    have v := e.good w
    exact normal_mixW v
      (ip o.1 h.mix.1 (f ∘ Sum.inl) (hf.comp Sum.inl_injective) S j v.mix.1
        (fun z m => (a z m).trans (c z (mix_ne_none_left m))))
      (iq o.2 h.mix.2 (f ∘ Sum.inr) (hf.comp Sum.inr_injective) S k v.mix.2
        (fun z m => (b z m).trans (c z (mix_ne_none_right m))))
  | and x p q ip iq =>
    change p.Wire ⊕ q.Wire → ι at f
    obtain ⟨j, k, e, a, b⟩ := push_andW (p := p) (q := q) (x := x) l w
    obtain ⟨d, g⟩ := covers_and (p := p) (q := q) (x := x) (unmarked_good w) c a b
    have v := e.good w
    have lp := ip o.1 h.and.1 (f ∘ Sum.inl) (hf.comp Sum.inl_injective)
    have rq := iq o.2 h.and.2 (f ∘ Sum.inr) (hf.comp Sum.inr_injective)
    have a0 := absent_forced h.and.1 (hf.comp Sum.inl_injective) S (0::x)
    have a1 := absent_forced h.and.2 (hf.comp Sum.inr_injective) S (1::x)
    apply NormalW.pre e
    simp only [prune]
    split
    next m =>
      by_cases hx : x ∈ S
      · have e1 : force S (1::x) (x ∈ S) = force S (1::x) True := by rw [eq_true hx]
        exact normal_bothW v (lp _ j v.and.1 d) (rq _ k v.and.2 (e1 ▸ g)) m a1
          (fun _ hz n => force_ne hz n) (fun _ hz n => force_ne hz n) (fun _ _ => hx)
      · exact dead_leftW v hx (lp _ j v.and.1 d) m (fun t => rq _ ((1::x)::k) t (add_force g)) a1
    next m =>
      split
      next n =>
        have hx : x ∉ S := by
          intro hx
          apply m
          exact absent_dead h.and.1 (hf.comp Sum.inl_injective) (by simp [force, hx])
        exact dead_rightW v hx (rq _ k v.and.2 g) n (fun t => lp _ ((0::x)::j) t (add_force d)) a0
      next n =>
        refine normal_pairW v ((lp _ j v.and.1 d).restrict v.and.1 ?_)
          ((rq _ k v.and.2 g).restrict v.and.2 ?_) m n
        · intro z hz hn
          refine force_ne hz ?_
          rintro rfl
          rw [node_concl] at hn
          exact m hn
        · intro z hz hn
          refine force_ne hz ?_
          rintro rfl
          rw [node_concl] at hn
          exact n hn

/-- **Lemma R′_F.** Marking the live occurrences of `S` is equivalent, by O1–O4, M1,
M2, M4 and M5 alone, to the missing weakenings over the excised proof. Some of these
weakenings keep their marks, at addresses of `S`. -/
theorem lemmaR'_FW (h : FGood u) (o : u.Ordinary) (S : Set Addr) :
    ∃ v, Way (marks (select u S) u) v ∧ MPads S (baseOf (excise u S)) v ∧
      v.concl = u.concl := by
  have w : FGood (marks (select u S) u) :=
    ⟨(marks_wf _ _).mpr ⟨h.1, fun z m => ((mem_select u S z).mp m).2⟩,
      by rw [marks_concl]; exact h.2⟩
  have c : Covers u (select u S) S := by
    intro z m; simp [m]
  obtain ⟨v, e, d⟩ := local_pruneW u o h _root_.id Function.injective_id S _ w c
  refine ⟨v, e, ?_, ?_⟩
  · have k : node (prune u _root_.id S) = baseOf (excise u S) := node_eq _
    rw [← k]; exact d
  · rw [← e.structural.2, marks_concl]

/-- **Theorem L′_F (Proposition L′).** Every ordinary well-formed full proof is
equivalent to its garbage collection by O1–O4, M1, M2, M4 and M5. M3 is not used. -/
theorem theoremL'_FW (h : FGood u) (o : u.Ordinary) : Way u (gc u) := by
  have c : Covers u [] ∅ := by intro z _; simp
  have r := local_pruneW u o h _root_.id Function.injective_id ∅ [] h c
  have e : node (prune u _root_.id ∅) = excCore u := by
    rw [node_eq]; exact congrArg baseOf (ε_core o)
  rw [e] at r
  exact r.finish h (restore_pads _ _ .base) (gc_proves h o).good
    (gc_proves h o).2.1

end PWS.LKStar.Weak.Full

namespace PWS.LKStar.G12

open Perm Weak Weak.Full
open Weak.Marked (MPT MGood)

variable {q : FPT}

lemma ofM_injective : Function.Injective ofM := by
  intro m n e
  induction m generalizing n with
  | ax | star => cases n <;> simp_all [ofM]
  | un _ _ _ ih | wk _ _ _ ih | mark _ _ ih =>
    cases n <;> simp only [ofM,FPT.un.injEq,FPT.wk.injEq,FPT.mark.injEq,reduceCtorEq] at e
    simp_all [ih (by tauto)]
  | and _ _ _ i j | mix _ _ i j =>
    cases n <;> simp only [ofM,FPT.and.injEq,FPT.mix.injEq,reduceCtorEq] at e
    simp_all [i (by tauto),j (by tauto)]

/-- A path that stays in LK*W is a path of marked proofs of LK*W. -/
theorem way_path {m : MPT} (h : MGood m) (e : Way (ofM m) q) : ∃ n : MPT, ofM n = q ∧
    MixFree.PathIn MGood (fun a b => LStep' (ofM a) (ofM b)) m n := by
  induction e with
  | refl => exact ⟨m,rfl,h,h,.refl _⟩
  | tail e s ih =>
    obtain ⟨n,rfl,hm,hn,k⟩ := ih
    have g : FGood _ := Way.good (.single s) (ofM_good hn)
    obtain ⟨n',w,rfl⟩ := tame_lift (s.2 (tame_ofM hn.1)) g.1
    have hn' : MGood n' := ⟨w,ofM_concl w ▸ g.2⟩
    refine ⟨n',rfl,hm,hn',k.trans _ _ _ ?_⟩
    rcases s.1 with d|d
    · exact .rel _ _ d
    · exact .symm _ _ (.rel _ _ d)

/-- c7. The path without M3 stays in LK*W. -/
theorem c7 : Qc7 := by
  intro w h
  have start : MGood (Marked.embed w) := (Marked.embed_good w).mpr h
  have way : Way (ofM (Marked.embed w)) (ofM (Marked.embed (Weak.gc w))) := by
    have e := theoremL'_FW (ofW_good h) (ofW_ordinary w)
    rwa [gc_ofW h] at e
  obtain ⟨n,e,k⟩ := way_path start way
  exact ofM_injective e ▸ k

end PWS.LKStar.G12
