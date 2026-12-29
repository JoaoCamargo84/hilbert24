import ProofsWithoutSyntax.LKStarRawMFCollect

/-! # Raw address exchange without Mix

G9c gives eight raw schemes for the full calculus. Their proof uses Mix, because a weakened
conjunction is opened by O4. Two further schemes of size two remove a conjunction with one dead and
one weakened premise. With them the paths between Mix-free proofs stay Mix-free.

* `Raw.mixfree_complete`: the moves are complete on Mix-free proofs.
* `Syn.mixlessRaw`: ten raw schemes of size at most five.
* `Syn.mixless_raw_presentation`: they present equality of combinatorial proofs on the Mix-free
  ordinary full proofs of every sequent.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Marked.Raw.MF

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Weak.Full.Raw (live conjOf)

variable {p q : MPT} {b : Bool}

/-- One use of the added move in a context. -/
def Wiped (p q : MPT) : Prop := ∃ (C : Context) (s : Bool) (x : Addr) (A B : Formula) (t : MPT),
  p = C.plug (dead s x A .star (.wk (live s :: x) B t)) ∧
    q = C.plug (.wk x (conjOf s A B) t)

/-- Apart from `wipe`, the moves are those of G9c. -/
lemma TStep.old (m : TStep b p q) : RStep p q ∨ Wiped p q := by
  induction m with
  | base m h =>
    cases m with
    | o2 k => exact .inl (.base (.o2 k) h)
    | ww => exact .inl (.base .ww h)
    | wun k => exact .inl (.base (.wun k) h)
    | wmixL => exact .inl (.base .wmixL h)
    | wmixR => exact .inl (.base .wmixR h)
    | wandL k => exact .inl (.base (.wandL k) h)
    | wandR k => exact .inl (.base (.wandR k) h)
    | o3a => exact .inl (.base .o3a h)
    | o3b => exact .inl (.base .o3b h)
    | o3c => exact .inl (.base .o3c h)
    | o3d => exact .inl (.base .o3d h)
    | wipe => exact .inr ⟨.hole, _, _, _, _, _, rfl, rfl⟩
    | o4 => exact .inl (.base .o4 h)
    | m5L => exact .inl (.base .m5L h)
    | m5R => exact .inl (.base .m5R h)
  | ext m h k c =>
    cases m with
    | exch l ha hb => exact .inl (.ext (.exch l ha hb) h k c)
    | excise o _ hc hz hB => exact .inl (.ext (.excise o hc hz hB) h k c)
  | perm m => exact .inl (.perm m)
  | ctx C _ ih =>
    rcases ih with i | ⟨D, s, x, A, B, t, rfl, rfl⟩
    · exact .inl (.ctx C i)
    · exact .inr ⟨comp C D, s, x, A, B, t, (plug_comp C D _).symm, (plug_comp C D _).symm⟩

end PWS.LKStar.Weak.Marked.Raw.MF

namespace PWS.LKStar.Weak.Full.Raw

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.MixFree (PathIn)

variable {p q t : FPT} {x : Addr} {A B : Formula} {Γ : ASeq} {s : Bool}

/-- The moves of G9c and the removal of a conjunction with one dead and one weakened premise. -/
inductive WipeMove : FPT → FPT → Prop where
  | old {p q : FPT} : RawMove p q → WipeMove p q
  | wipe {s : Bool} {x : Addr} {A B : Formula} {t : FPT} (C : Context) : C.MarkFree →
      t.MarkFree → FGood (dead s x A .star (.wk (live s :: x) B t)) →
      WipeMove (C.plug (dead s x A .star (.wk (live s :: x) B t)))
        (C.plug (.wk x (conjOf s A B) t))

lemma law_wipe : Law (dead s x A .star (.wk (live s :: x) B t)) (.wk x (conjOf s A B) t) := by
  cases s
  · exact (Rule.law .o4).trans (Rule.law .m5R).wk
  · exact (Rule.law .o4).trans (Rule.law .m5L).wk

lemma WipeMove.structural (m : WipeMove p q) : (p.WF ↔ q.WF) ∧ p.concl = q.concl := by
  cases m with
  | old m => exact m.structural
  | wipe C _ _ g =>
    have l := law_wipe g
    exact ⟨plug_wf C l.2.1.symm (iff_of_true g.1 l.1), plug_concl C l.2.1.symm⟩

lemma WipeMove.markFree (m : WipeMove p q) : p.MarkFree ∧ q.MarkFree := by
  cases m with
  | old m => exact m.markFree
  | @wipe s _ _ _ t C k h g =>
    refine ⟨Context.markFree_plug.mpr ⟨k, ?_⟩, Context.markFree_plug.mpr ⟨k, h⟩⟩
    cases s
    · exact ⟨h, trivial⟩
    · exact ⟨trivial, h⟩

/-- A mark-free, Mix-free proof of `Γ`. -/
def FreeVertex (Γ : ASeq) (t : FPT) : Prop := FProves t Γ ∧ t.MarkFree ∧ fMixes t = 0

/-- Moves that keep the Mix count. -/
def Even (p q : FPT) : Prop := WipeMove p q ∧ fMixes p = fMixes q

lemma lift_even {p q : Marked.MPT} (m : Marked.Raw.MF.TStep true p q) (g : Marked.MGood p)
    (k : p.MarkFree) : Even (ofM p) (ofM q) := by
  refine ⟨?_, by rw [fMixes_ofM, fMixes_ofM, m.mixes rfl]⟩
  rcases m.old with m | ⟨C, s, x, A, B, t, rfl, rfl⟩
  · exact .old (lift_step m g k)
  · obtain ⟨kC, k'⟩ := Marked.Raw.markFree_plug.mp k
    obtain ⟨D, kD, e⟩ := lift_ctx C kC
    have g' := ofM_good (Marked.Context.good g)
    rw [e, e]
    rw [ofM_dead] at g' ⊢
    refine .wipe D kD (ofM_markFree.mpr ?_) g'
    cases s
    · exact k'.1
    · exact k'.2

lemma lift_walk {p q : Marked.MPT} (e : Marked.Raw.MF.RE true p q) :
    Marked.MGood p → p.MarkFree → Relation.EqvGen Even (ofM p) (ofM q) := by
  induction e with
  | rel _ _ m => exact fun g k => .rel _ _ (lift_even m g k)
  | refl => exact fun _ _ => .refl _
  | symm _ _ e i =>
    intro g k
    exact .symm _ _ (i (Marked.Raw.MF.RE.good (.symm e) g)
      ((Marked.Raw.MF.RE.markFree e).mpr k))
  | trans _ _ _ e _ i j =>
    intro g k
    exact .trans _ _ _ (i g k) (j (Marked.Raw.MF.RE.good e g)
      ((Marked.Raw.MF.RE.markFree e).mp k))

lemma walk_even (hp : FGood p) (e : NWalk p q) : Relation.EqvGen Even p q := by
  have aux : ∀ {p q}, NWalk p q → FGood p → Relation.EqvGen Even p q := by
    intro p q e
    induction e with
    | rel _ _ m =>
      exact fun g => .rel _ _ ⟨.old (raw_of_step m.1 g m.2.1.markFree m.2.2.1.markFree),
        m.2.2.2.1⟩
    | refl => exact fun _ => .refl _
    | symm _ _ e i => exact fun g => .symm _ _ (i (NWalk.good (.symm e) g))
    | trans _ _ _ e _ i j => exact fun g => .trans _ _ _ (i g) (j (NWalk.good e g))
  exact aux e hp

lemma free_path (e : Relation.EqvGen Even p q) (h : FreeVertex Γ p) :
    PathIn (FreeVertex Γ) WipeMove p q := by
  refine PathIn.map (PathIn.of_eqvGen (ok := FreeVertex Γ) e (fun {a b} m => ?_) h) id
    (fun _ h => h) (fun m => m.1)
  obtain ⟨w, c⟩ := m.1.structural
  exact ⟨fun ⟨⟨h₁, h₂, h₃⟩, _, h₄⟩ =>
      ⟨⟨w.mp h₁, c.symm.trans h₂, h₃⟩, m.1.markFree.2, m.2.symm.trans h₄⟩,
    fun ⟨⟨h₁, h₂, h₃⟩, _, h₄⟩ =>
      ⟨⟨w.mpr h₁, c.trans h₂, h₃⟩, m.1.markFree.1, m.2.trans h₄⟩⟩

/-- **The moves are complete on Mix-free proofs**, and the paths have neither marks nor Mix. -/
theorem mixfree_complete (hp : FProves p Γ) (hq : FProves q Γ) (op : p.Ordinary)
    (oq : q.Ordinary) (mp : fMixes p = 0) (mq : fMixes q = 0) (a : HubIso p q) :
    PathIn (FreeVertex Γ) WipeMove p q := by
  obtain ⟨wp, np, jp⟩ := normalizeAux p op hp.good
  obtain ⟨wq, nq, jq⟩ := normalizeAux q oq hq.good
  have Wp : WProves wp Γ :=
    ⟨np, by rw [← ofW_concl np]; exact jp.concl.symm.trans hp.2.1, hp.2.2⟩
  have Wq : WProves wq Γ :=
    ⟨nq, by rw [← ofW_concl nq]; exact jq.concl.symm.trans hq.2.1, hq.2.2⟩
  have h : Weak.HubIso wp wq :=
    (hubIso_transfer hp hq Wp.2.1 Wq.2.1 jp.inv.2.2 jq.inv.2.2).mp a
  have r := Marked.Raw.MF.kill_path ((Marked.hubIso_iff_mfPath Wp Wq
    ((fMixes_ofW wp).symm.trans (jp.inv.2.1.symm.trans mp))
    ((fMixes_ofW wq).symm.trans (jq.inv.2.1.symm.trans mq))).mp h)
  have m := lift_walk r ((Marked.embed_good _).mpr Wp.good)
    (ofM_markFree.mp (ofW_ordinary wp).markFree)
  exact free_path (((walk_even hp.good jp).trans _ _ _ m).trans _ _ _
    (.symm _ _ (walk_even hq.good jq))) ⟨hp, op.markFree, mp⟩

end PWS.LKStar.Weak.Full.Raw

namespace PWS.LKStar.Syn

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm PWS.LKStar.Weak.Full

/-- A conjunction with one dead and one weakened premise is a weakening. -/
def r_wipeT : Schema :=
  ⟨.and (v 0) (.wk (c 0 0) (.var 0) .star) (.wk (c 1 0) (.var 1) (.hole 0 [])),
    .wk (v 0) (.conj (.var 0) (.var 1)) (.hole 0 []), [], free⟩
def r_wipeF : Schema :=
  ⟨.and (v 0) (.wk (c 0 0) (.var 1) (.hole 0 [])) (.wk (c 1 0) (.var 0) .star),
    .wk (v 0) (.conj (.var 1) (.var 0)) (.hole 0 []), [], free⟩

lemma wipe_raw (s : Bool) : (if s then r_wipeT else r_wipeF).Raw := by
  cases s <;> exact ⟨by decide, by decide, by decide, fun _ m _ => m,
    by simp [r_wipeT, r_wipeF, Frame.MarkFree], fun V _ h m => by
      obtain rfl : h = (0, []) := by simpa [r_wipeT, r_wipeF, Frame.holes] using m
      exact fun _ _ e => e⟩

lemma wipe_bounded (s : Bool) : (if s then r_wipeT else r_wipeF).Bounded 5 := by
  cases s <;> exact ⟨by decide, by decide, fun i => Nat.zero_le _⟩

lemma wipe_sound (s : Bool) : (if s then r_wipeT else r_wipeF).RawSound := by
  intro V θ _ _ g _ _
  cases s
  · exact (Raw.law_wipe (s := false) g).2.2
  · exact (Raw.law_wipe (s := true) g).2.2

def wipeScheme (s : Bool) : RawScheme :=
  (if s then r_wipeT else r_wipeF).toRaw 5 (wipe_bounded s) (wipe_raw s) (wipe_sound s)

/-- Ten raw schemes for Mix-free proofs. -/
def mixlessRaw : List RawScheme := wipeScheme true :: wipeScheme false :: rawFamily

theorem mixlessRaw_length : mixlessRaw.length = 10 := by
  simp [mixlessRaw, rawFamily, rawSchemas]

theorem mixlessRaw_size : ∀ S ∈ mixlessRaw, S.size ≤ 5 := by
  intro S m
  rcases List.mem_cons.mp m with rfl | m
  · exact le_rfl
  rcases List.mem_cons.mp m with rfl | m
  · exact le_rfl
  · exact rawFamily_size S m

lemma mixless_application {p q : FPT} (m : Raw.WipeMove p q) (gp : FGood p) :
    RawSchemeMove mixlessRaw p q := by
  cases m with
  | old m =>
    exact (raw_application m gp).imp_left fun ⟨S, k, h⟩ => ⟨S, .tail _ (.tail _ k), h⟩
  | @wipe s x A B t C k h g =>
    have l := Raw.law_wipe g
    refine .inl ⟨wipeScheme s, by cases s <;> simp [mixlessRaw],
      ⟨mk [x] [A, B] [], by cases s <;> exact fun _ k => nomatch k⟩, fun _ => t, C, ?_, ?_, ?_,
      gp, (plug_good C l.2.1.symm (iff_of_true g.1 l.1)).mp gp, plug_concl C l.2.1.symm⟩
    · cases s <;> exact fun _ _ => ⟨h, fits_free⟩
    · cases s <;> rfl
    · cases s <;> rfl

/-- **Raw address exchange without Mix.** Ten raw schemes of size at most five, with the generators
of Theorem N_DE, present equality of combinatorial proofs on the Mix-free ordinary full proofs of
every sequent. The paths have neither marks nor Mix. -/
theorem mixless_raw_presentation :
    (∀ S ∈ mixlessRaw, S.size ≤ 5) ∧
      ∀ (Γ : ASeq) (p q : FPT), FProves p Γ → FProves q Γ → p.Ordinary → q.Ordinary →
        fMixes p = 0 → fMixes q = 0 →
        (HubIso p q ↔ MixFree.PathIn (fun t => FProves t Γ ∧ t.MarkFree ∧ fMixes t = 0)
          (RawSchemeMove mixlessRaw) p q) := by
  refine ⟨mixlessRaw_size, fun Γ p q hp hq op oq mp mq => ⟨fun h => ?_, fun e => ?_⟩⟩
  · exact path_mono (fun a b g _ m => .inl (mixless_application m g.1.good))
      (Raw.mixfree_complete hp hq op oq mp mq h)
  · exact (hubIso_iff_iso hp hq op oq).mpr
      (raw_path_iso (MixFree.PathIn.map e id (fun _ h => ⟨h.1, h.2.1⟩) (fun m => m)))

end PWS.LKStar.Syn
