import ProofsWithoutSyntax.LKStarG12Near
import ProofsWithoutSyntax.LKStarG12Statements

/-!
# G12, row c4: no finite family of raw schemes that act near the redex is complete

The derivations `piY s` and `gc (piY s)` of G5n2 have isomorphic combinatorial proofs. Only the
first carries a clique over the conjunction `Yform s`, which lies `s + 1` connectives above the
nearest conjunction in the target. For large `s` a scheme that acts near the redex keeps and
reflects this clique.

* A clique at small depth in a hole is seen at the redex, so it crosses by `caseR`.
* A clique at large depth lies above every address that the substitution treats specially
  (`hole_clear`), so the raw copy moves it as a whole.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm PWS.LKStar.Weak.Full PWS.LKStar.Syn
open PWS.LKStar.Weak

variable {V : Syn.Val} {θ : ℕ → FPT} {s n m : ℕ} {F : Formula}

/-! ## Rules of the frame act below the holes -/

lemma acts_occurs {T : Syn.Frame} (k : T.MarkFree) {z : Addr} (h : ActsAt V T z) :
    ((T.toOT V).rawFill θ).Occurs z := by
  induction T with
  | hole | star => exact h.elim
  | ax a b n => exact h
  | un r a t ih | wk a A t ih => exact h.imp id (ih k)
  | mark a t ih => exact k.elim
  | and a t u i j => exact h.imp id (Or.imp (i k.1) (j k.2))
  | mix t u i j => exact h.imp (i k.1) (j k.2)

lemma hole_part {T : Syn.Frame} {i : ℕ} (h : (i, []) ∈ T.holes) :
    ∃ E : Full.Context, (T.toOT V).rawFill θ = E.plug (θ i) := by
  have : (i, none) ∈ (T.toOT V).holes := by
    induction T with
    | hole j l =>
      have := List.mem_singleton.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
      exact List.mem_singleton_self _
    | ax | star => cases h
    | un _ _ _ ih | wk _ _ _ ih | mark _ _ ih => exact ih h
    | and _ _ _ i j | mix _ _ i j =>
      rcases List.mem_append.mp h with h | h
      · exact List.mem_append_left _ (i h)
      · exact List.mem_append_right _ (j h)
  exact Raw.part this

/-- **No rule of the frame acts strictly above a root of a hole.** -/
lemma acts_low {T : Syn.Frame} (k : T.MarkFree) (g : FGood ((T.toOT V).rawFill θ)) {i : ℕ}
    (h : (i, []) ∈ T.holes) {r z : Addr} (hr : (θ i).concl r ≠ none) (a : ActsAt V T z)
    (rz : r <:+ z) : False := by
  induction T with
  | hole | star => exact a.elim
  | ax => cases h
  | mark => exact k.elim
  | un ρ x t ih =>
    rcases a with rfl | a
    · obtain ⟨E, e⟩ := hole_part (V := V) (θ := θ) (T := t) h
      have g₁ := g.un
      obtain ⟨R, hR, Rr⟩ := FPT.exists_root g₁.1 (e ▸ occurs_plug_root E hr :
        ((t.toOT V).rawFill θ).Occurs r)
      have ne : R ≠ x.at V := by rintro rfl; exact hR g.1.2.2
      have ni : R ∉ (ρ.at V).digits.map (· :: x.at V) := by
        intro mi
        obtain ⟨d, _, rfl⟩ := mem_inputs.mp mi
        have := (Rr.trans rz).length_le
        simp at this
      refine ne (g.2 R _ ?_ ?_ (Rr.trans rz))
      · change unOp _ _ _ _ R ≠ none
        rwa [unOp_of_ne _ _ ne ni]
      · change unOp _ _ _ _ _ ≠ none
        have := g.1.2.1
        simpa [unOp] using this
    · exact ih k g.un h a
  | wk x A t ih =>
    rcases a with rfl | a
    · obtain ⟨E, e⟩ := hole_part (V := V) (θ := θ) (T := t) h
      obtain ⟨R, hR, Rr⟩ := FPT.exists_root g.wk.1 (e ▸ occurs_plug_root E hr :
        ((t.toOT V).rawFill θ).Occurs r)
      have ne : R ≠ x.at V := by rintro rfl; exact hR g.1.2
      refine ne (g.2 R _ ?_ ?_ (Rr.trans rz))
      · change addRoot _ _ _ R ≠ none
        simpa [addRoot, ne] using hR
      · change addRoot _ _ _ _ ≠ none
        simp [addRoot]
    · exact ih k g.wk h a
  | mix t u i₁ i₂ =>
    have cross {R Q : Addr} (hR : ((t.toOT V).rawFill θ).concl R ≠ none)
        (hQ : ((u.toOT V).rawFill θ).concl Q ≠ none) (c : R <:+ Q ∨ Q <:+ R) : False := by
      have hR' := (concl_mixL (P := (t.toOT V).rawFill θ) (Q := (u.toOT V).rawFill θ) hR) ▸ hR
      have hQ' := (concl_mixR (P := (t.toOT V).rawFill θ) (Q := (u.toOT V).rawFill θ) g.1 hQ) ▸ hQ
      have e : R = Q := c.elim (g.2 R Q hR' hQ') fun c => (g.2 Q R hQ' hR' c).symm
      subst e
      exact (g.1.2.2 R).elim hR hQ
    rcases List.mem_append.mp h with h | h <;> rcases a with a | a
    · exact i₁ k.1 g.mix.1 h a
    · obtain ⟨E, e⟩ := hole_part (V := V) (θ := θ) (T := t) h
      obtain ⟨R, hR, Rr⟩ := FPT.exists_root g.mix.1.1 (e ▸ occurs_plug_root E hr :
        ((t.toOT V).rawFill θ).Occurs r)
      obtain ⟨Q, hQ, Qz⟩ := FPT.exists_root g.mix.2.1 (acts_occurs k.2 a)
      exact cross hR hQ (List.suffix_or_suffix_of_suffix (Rr.trans rz) Qz)
    · obtain ⟨E, e⟩ := hole_part (V := V) (θ := θ) (T := u) h
      obtain ⟨R, hR, Rr⟩ := FPT.exists_root g.mix.2.1 (e ▸ occurs_plug_root E hr :
        ((u.toOT V).rawFill θ).Occurs r)
      obtain ⟨Q, hQ, Qz⟩ := FPT.exists_root g.mix.1.1 (acts_occurs k.1 a)
      exact cross hQ hR (List.suffix_or_suffix_of_suffix Qz (Rr.trans rz))
    · exact i₂ k.2 g.mix.2 h a
  | and x t u i₁ i₂ =>
    have hx : (FPT.and (x.at V) ((t.toOT V).rawFill θ) ((u.toOT V).rawFill θ)).concl (x.at V)
        ≠ none := by
      obtain ⟨A, a⟩ := Option.ne_none_iff_exists'.mp g.1.2.2.1
      obtain ⟨B, b⟩ := Option.ne_none_iff_exists'.mp g.1.2.2.2.1
      simp [FPT.concl, andOp, andSeq, andV, a, b]
    have left {R : Addr} (hR : ((t.toOT V).rawFill θ).concl R ≠ none) (n : R ≠ 0 :: x.at V) :
        (FPT.and (x.at V) ((t.toOT V).rawFill θ) ((u.toOT V).rawFill θ)).concl R ≠ none := by
      rwa [concl_andL g.1 hR n]
    have right {R : Addr} (hR : ((u.toOT V).rawFill θ).concl R ≠ none) (n : R ≠ 1 :: x.at V) :
        (FPT.and (x.at V) ((t.toOT V).rawFill θ) ((u.toOT V).rawFill θ)).concl R ≠ none := by
      rwa [concl_andR g.1 hR n]
    have cx {R : Addr} (hR : (FPT.and (x.at V) ((t.toOT V).rawFill θ)
        ((u.toOT V).rawFill θ)).concl R ≠ none) (c : R <:+ x.at V ∨ x.at V <:+ R) : R = x.at V :=
      c.elim (g.2 _ _ hR hx) fun c => (g.2 _ _ hx hR c).symm
    have cross {R Q : Addr} (hR : ((t.toOT V).rawFill θ).concl R ≠ none)
        (hQ : ((u.toOT V).rawFill θ).concl Q ≠ none) (c : R <:+ Q ∨ Q <:+ R) : False := by
      by_cases n : R = 0 :: x.at V
      · by_cases n' : Q = 1 :: x.at V
        · subst n n'
          rcases c with c | c <;> simpa using c.eq_of_length rfl
        · have q : Q ≠ x.at V := by rintro rfl; exact hQ g.1.2.2.2.2.2.1
          refine q (cx (right hQ n') ?_)
          rcases c with c | c
          · exact .inr ((List.suffix_cons _ _).trans (n ▸ c))
          · rw [n] at c
            rcases List.suffix_cons_iff.mp c with c | c
            · exact .inr (c ▸ List.suffix_cons _ _)
            · exact .inl c
      · have q : R ≠ x.at V := by rintro rfl; exact hR g.1.2.2.2.2.1
        by_cases n' : Q = 1 :: x.at V
        · refine q (cx (left hR n) ?_)
          rcases c with c | c
          · rw [n'] at c
            rcases List.suffix_cons_iff.mp c with c | c
            · exact .inr (c ▸ List.suffix_cons _ _)
            · exact .inl c
          · exact .inr ((List.suffix_cons _ _).trans (n' ▸ c))
        · have e : R = Q := c.elim (g.2 R Q (left hR n) (right hQ n'))
            fun c => (g.2 Q R (right hQ n') (left hR n) c).symm
          subst e
          exact (g.1.2.2.2.2.2.2 R).elim hR hQ
    rcases a with rfl | a
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨E, e⟩ := hole_part (V := V) (θ := θ) (T := t) h
        obtain ⟨R, hR, Rr⟩ := FPT.exists_root g.and.1.1 (e ▸ occurs_plug_root E hr :
          ((t.toOT V).rawFill θ).Occurs r)
        have q : R ≠ x.at V := by rintro rfl; exact hR g.1.2.2.2.2.1
        have n : R ≠ 0 :: x.at V := by
          rintro rfl
          have := (Rr.trans rz).length_le
          simp at this
        exact q (cx (left hR n) (.inl (Rr.trans rz)))
      · obtain ⟨E, e⟩ := hole_part (V := V) (θ := θ) (T := u) h
        obtain ⟨R, hR, Rr⟩ := FPT.exists_root g.and.2.1 (e ▸ occurs_plug_root E hr :
          ((u.toOT V).rawFill θ).Occurs r)
        have q : R ≠ x.at V := by rintro rfl; exact hR g.1.2.2.2.2.2.1
        have n : R ≠ 1 :: x.at V := by
          rintro rfl
          have := (Rr.trans rz).length_le
          simp at this
        exact q (cx (right hR n) (.inl (Rr.trans rz)))
    · rcases List.mem_append.mp h with h | h <;> rcases a with a | a
      · exact i₁ k.1 g.and.1 h a
      · obtain ⟨E, e⟩ := hole_part (V := V) (θ := θ) (T := t) h
        obtain ⟨R, hR, Rr⟩ := FPT.exists_root g.and.1.1 (e ▸ occurs_plug_root E hr :
          ((t.toOT V).rawFill θ).Occurs r)
        obtain ⟨Q, hQ, Qz⟩ := FPT.exists_root g.and.2.1 (acts_occurs k.2 a)
        exact cross hR hQ (List.suffix_or_suffix_of_suffix (Rr.trans rz) Qz)
      · obtain ⟨E, e⟩ := hole_part (V := V) (θ := θ) (T := u) h
        obtain ⟨R, hR, Rr⟩ := FPT.exists_root g.and.2.1 (e ▸ occurs_plug_root E hr :
          ((u.toOT V).rawFill θ).Occurs r)
        obtain ⟨Q, hQ, Qz⟩ := FPT.exists_root g.and.1.1 (acts_occurs k.1 a)
        exact cross hQ hR (List.suffix_or_suffix_of_suffix Qz (Rr.trans rz))
      · exact i₂ k.2 g.and.2 h a

variable {S : Schema} {N : ℕ}

/-- The addresses that a substitution treats specially are near the roots of the hole. -/
lemma hole_clear (kS : S.lhs.MarkFree) (near : Near N S) (I : RawInstance S V θ) {i : ℕ}
    {l : List Clause} (hl : (i, l) ∈ S.rhs.holes) (hi : (i, []) ∈ S.lhs.holes) :
    Clear (θ i) (edge V l) N := by
  intro r v hr lv m
  obtain ⟨c, mc, hc⟩ := List.mem_flatMap.mp m
  have reach : Reaches S c.src := by
    refine .inr ⟨(i, l), List.mem_append_right _ hl, ?_⟩
    cases c with
    | cone a b => exact ⟨b, .inl mc⟩
    | point a b => exact ⟨b, .inr (.inr (.inl mc))⟩
  obtain ⟨u, z, hz, e, lu⟩ := near V θ I _ reach
  have va : v ++ r <:+ c.src.at V := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with h | h
    · rw [h]
    · rw [h]; exact List.tail_suffix _
  have ra : r <:+ c.src.at V := (List.suffix_append v r).trans va
  have za : z <:+ c.src.at V := e ▸ List.suffix_append u z
  have zr : z <:+ r := (List.suffix_or_suffix_of_suffix za ra).resolve_right fun q =>
    acts_low kS I.left hi hr hz q
  have := va.length_le
  have := zr.length_le
  rw [e, List.length_append, List.length_append] at *
  omega

/-! ## Depth in a frame -/

lemma deep_frame (L : OT) (hw : (L.rawFill θ).WF) {h : ℕ × Option (Addr → Addr)} (hm : h ∈ L.holes)
    (d : Deep (OT.rawRead θ h) F n) : Deep (L.rawFill θ) F (n + L.rules) := by
  induction L with
  | hole i f => obtain rfl := List.mem_singleton.mp hm; exact d.mono (by omega)
  | ax | ident | star => cases hm
  | un r x L ih => exact (deep_un hw (ih hw.1 hm)).mono (by simp only [OT.rules]; omega)
  | wk x A L ih => exact (deep_wk hw (ih hw.1 hm)).mono (by simp only [OT.rules]; omega)
  | and x L₁ L₂ i₁ i₂ =>
    rcases List.mem_append.mp hm with hm | hm
    · exact (deep_andL hw (i₁ hw.1 hm)).mono (by simp only [OT.rules]; omega)
    · exact (deep_andR hw (i₂ hw.2.1 hm)).mono (by simp only [OT.rules]; omega)
  | mix L₁ L₂ i₁ i₂ =>
    rcases List.mem_append.mp hm with hm | hm
    · exact (deep_mixL hw (i₁ hw.1 hm)).mono (by simp only [OT.rules]; omega)
    · exact (deep_mixR hw (i₂ hw.2.1 hm)).mono (by simp only [OT.rules]; omega)

/-- A clique in a hole that sits at depth at most `m` crosses the redex. -/
lemma shallow (hs : 2 ≤ s) {L : OT} {b : FPT} (rl : m + L.rules ≤ s)
    (ga : FGood (L.rawFill θ)) (gb : FGood b) (ma : (L.rawFill θ).MarkFree) (mb : b.MarkFree)
    (iso : Full.Iso (L.rawFill θ) b) (ia : Inh (SigmaY s) (L.rawFill θ)) (ib : Inh (SigmaY s) b)
    (hab : (L.rawFill θ).concl = b.concl) {h : ℕ × Option (Addr → Addr)} (hm : h ∈ L.holes)
    (d : Deep (OT.rawRead θ h) (Yform s) m) : Clq s b :=
  caseR hs ga gb ma mb iso ia ib hab ((deep_frame L ga.1 hm d).mono rl)

/-! ## One step -/

/-- A bound on the size of a schema and on its clause lists. -/
structure Small (S : Schema) (n : ℕ) : Prop where
  lhs : S.lhs.size ≤ n
  rhs : S.rhs.size ≤ n
  explicit : ∀ i ∈ S.lhs.uses, (S.holes i).explicit.length ≤ n
  clauses : ∀ h ∈ S.rhs.holes, h.2.length ≤ n

/-- Deeper than this a clique moves as a whole. -/
def reach (n N : ℕ) : ℕ := (2 * n + 1) * (N + 1)

lemma mem_hole {T : Syn.Frame} {i : ℕ} (h : i ∈ T.uses) : ∃ l, (i, l) ∈ T.holes := by
  obtain ⟨⟨_, l⟩, m, rfl⟩ := List.mem_map.mp h
  exact ⟨l, m⟩

lemma toOT_mem {T : Syn.Frame} {i : ℕ} {l : List Clause} (h : (i, l) ∈ T.holes) :
    (i, if l = [] then none else some (subst V l)) ∈ (T.toOT V).holes := by
  induction T with
  | hole j k =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
    cases l <;> simp [Syn.Frame.toOT, OT.holes]
  | ax | star => cases h
  | un _ _ _ ih | wk _ _ _ ih | mark _ _ ih => exact ih h
  | and _ _ _ i j | mix _ _ i j =>
    rcases List.mem_append.mp h with h | h
    · exact List.mem_append_left _ (i h)
    · exact List.mem_append_right _ (j h)

lemma readdress_none (t : FPT) : t.readdress (subst V []) = t := by
  induction t <;> simp_all [FPT.readdress, subst]

lemma read_hole (i : ℕ) (l : List Clause) :
    OT.rawRead θ (i, if l = [] then none else some (subst V l)) = (θ i).readdress (subst V l) := by
  by_cases e : l = []
  · subst e; simp only [if_true]; exact (readdress_none _).symm
  · simp only [e, if_false]; rfl

section Step

variable (hS : S.Raw) (sm : Small S n) (near : Near N S) (I : RawInstance S V θ)
  (big : reach n N + n + 2 ≤ s) (iso : Full.Iso ((S.lhs.toOT V).rawFill θ) ((S.rhs.toOT V).rawFill θ))
  (ia : Inh (SigmaY s) ((S.lhs.toOT V).rawFill θ)) (ib : Inh (SigmaY s) ((S.rhs.toOT V).rawFill θ))
  (ma : ((S.lhs.toOT V).rawFill θ).MarkFree) (mb : ((S.rhs.toOT V).rawFill θ).MarkFree)
include hS sm near I big iso ia ib ma mb

/-- A clique of the left side is a clique of the right side. -/
lemma redex_there (c : Clq s ((S.lhs.toOT V).rawFill θ)) : Clq s ((S.rhs.toOT V).rawFill θ) := by
  rcases Raw.redex_case (by omega) ((toOT_rules V _).trans (sm.lhs.trans (by omega)))
    I.left I.right ma mb iso ia ib I.concl c with r | ⟨h, mh, r⟩
  · exact r
  obtain ⟨l, ml, el⟩ := toOT_holes V _ h mh
  obtain ⟨i, f⟩ := h
  obtain rfl : l = [] := hS.place _ ml
  simp only [if_true] at el ml
  subst el
  change CarriesClique (θ i) (Yform s) at r
  obtain ⟨E, eE⟩ := hole_part (V := V) (θ := θ) ml
  have gi : FGood (θ i) := Context.good (eE ▸ I.left)
  have ui : i ∈ S.lhs.uses := List.mem_map.mpr ⟨_, ml, rfl⟩
  by_cases ri : i ∈ S.rhs.uses
  · obtain ⟨l, ml'⟩ := mem_hole ri
    obtain ⟨E', eE'⟩ := Raw.part (θ := θ) (toOT_mem (V := V) ml')
    rw [read_hole] at eE'
    obtain ⟨C, p, z, e, k⟩ := carriesClique_iff_root.mp r
    obtain ⟨r₀, v, rfl, hr, d⟩ := deep_of_plug (e ▸ gi) k
    by_cases lv : v.length ≤ reach n N
    · refine shallow (θ := θ) (h := (i, none)) (by omega) (m := reach n N) ?_ I.left I.right ma mb iso ia ib
        I.concl (toOT_mem (V := V) ml) ?_
      · have := (toOT_rules V S.lhs).trans sm.lhs; omega
      · change Deep (θ i) _ _
        rw [e]; exact d.mono lv
    · have pos : N + 1 ≤ reach n N := Nat.le_mul_of_pos_left _ (by omega)
      cases v with
      | nil => simp at lv
      | cons j v =>
        have T : Mild (subst V l) (edge V l) :=
          ⟨hS.injective V I.conds _ ml', fun y hy d => subst_cons V l d y hy⟩
        have cl := hole_clear hS.markFree.1 near I ml' ml
        have far : Far (subst V l) (v ++ r₀) := T.far fun u => by
          rw [← List.append_assoc]
          refine cl r₀ (u ++ v) (by rw [e]; exact hr) ?_
          simp only [List.length_cons, List.length_append] at *
          omega
        rw [eE']
        refine cc_plug E' ?_
        rw [e]
        obtain ⟨C', eC⟩ := readdress_plug (subst V l) C p
        rw [eC]
        refine cc_plug C' (cc_of_full ((far.rootClq p [] j).mpr ?_))
        exact k
  · exfalso
    have ctx : (S.holes i).ctx = false := by
      cases q : (S.holes i).ctx with
      | false => rfl
      | true => exact absurd (hS.keep i ui q) ri
    have w := fits_width (I.fits i ui).2 ctx
    have := width_of_clq (by omega) gi (ia.sub (by rw [eE]; exact rootSub_plug E (eE ▸ I.left.1))) r
    have := sm.explicit i ui
    omega

/-- A clique of the right side is a clique of the left side. -/
lemma redex_back (c : Clq s ((S.rhs.toOT V).rawFill θ)) : Clq s ((S.lhs.toOT V).rawFill θ) := by
  rcases Raw.redex_case (by omega) ((toOT_rules V _).trans (sm.rhs.trans (by omega)))
    I.right I.left mb ma iso.symm ib ia I.concl.symm c with r | ⟨h, mh, r⟩
  · exact r
  obtain ⟨l, ml, el⟩ := toOT_holes V _ h mh
  obtain ⟨i, f⟩ := h
  simp only at el ml
  subst el
  rw [read_hole] at r
  obtain ⟨l', ml'⟩ := mem_hole (hS.uses i (List.mem_map.mpr ⟨_, ml, rfl⟩))
  obtain rfl : l' = [] := hS.place _ ml'
  obtain ⟨E, eE⟩ := hole_part (V := V) (θ := θ) ml'
  have gi : FGood (θ i) := Context.good (eE ▸ I.left)
  obtain ⟨E', eE'⟩ := Raw.part (θ := θ) mh
  rw [read_hole] at eE'
  have gi' : FGood ((θ i).readdress (subst V l)) := Context.good (eE' ▸ I.right)
  obtain ⟨C', p', z, e, k⟩ := carriesClique_iff_root.mp r
  obtain ⟨C, p, e₁, rfl⟩ := readdress_plug_inv (subst V l) C' e
  obtain ⟨r₀, v, rfl, hr, d⟩ := deep_of_plug (e ▸ gi') k
  by_cases lv : v.length ≤ reach n N
  · refine shallow (θ := θ) (by omega) (m := reach n N) ?_ I.right I.left mb ma iso.symm ib ia
      I.concl.symm mh ?_
    · have := (toOT_rules V S.rhs).trans sm.rhs; omega
    · rw [read_hole, e]; exact d.mono lv
  · have T : Mild (subst V l) (edge V l) :=
      ⟨hS.injective V I.conds _ ml, fun y hy d => subst_cons V l d y hy⟩
    have o : ((θ i).readdress (subst V l)).Occurs (v ++ r₀) := by
      rw [e]; exact occurs_plug_root C' (by rw [k.1]; simp)
    obtain ⟨y, u, j, far, ez⟩ := climb T gi gi' (hole_clear hS.markFree.1 near I ml ml')
      (by rw [e]; exact hr) o (by
        rw [edge_length]
        refine lt_of_le_of_lt (Nat.mul_le_mul_right _ ?_) (Nat.lt_of_not_le lv)
        have := sm.clauses _ ml
        simp only at this
        omega)
    rw [ez] at k
    rw [eE, e₁]
    exact cc_plug E (cc_plug C (cc_of_full ((far.rootClq p u j).mp k)))

end Step

/-! ## The verdict -/

lemma small_exists (S : Schema) : ∃ n, Small S n := by
  obtain ⟨a, ha⟩ : ∃ a, ∀ i ∈ S.lhs.uses, (S.holes i).explicit.length ≤ a :=
    ⟨(S.lhs.uses.map fun i => (S.holes i).explicit.length).sum, fun i m =>
      List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨i, m, rfl⟩)⟩
  obtain ⟨b, hb⟩ : ∃ b, ∀ h ∈ S.rhs.holes, h.2.length ≤ b :=
    ⟨(S.rhs.holes.map fun h => h.2.length).sum, fun i m =>
      List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨i, m, rfl⟩)⟩
  exact ⟨S.lhs.size + S.rhs.size + a + b, by omega, by omega,
    fun i m => (ha i m).trans (by omega), fun h m => (hb h m).trans (by omega)⟩

lemma Small.mono (h : Small S n) (k : n ≤ m) : Small S m :=
  ⟨h.lhs.trans k, h.rhs.trans k, fun i m => (h.explicit i m).trans k,
    fun i m => (h.clauses i m).trans k⟩

lemma small_all (𝓜 : List Schema) : ∃ n, ∀ S ∈ 𝓜, Small S n := by
  induction 𝓜 with
  | nil => exact ⟨0, fun _ k => nomatch k⟩
  | cons S 𝓜 ih =>
    obtain ⟨a, ha⟩ := small_exists S
    obtain ⟨b, hb⟩ := ih
    refine ⟨a + b, fun T k => ?_⟩
    rcases List.mem_cons.mp k with rfl | k
    · exact ha.mono (by omega)
    · exact (hb T k).mono (by omega)

/-- An application of a scheme that acts near the redex keeps and reflects the clique. -/
theorem near_step (hS : S.Raw) (snd : S.RawSound) (near : Near N S) (sm : Small S n)
    (big : reach n N + n + 2 ≤ s) {a b : FPT} (h : NVertex s a) (h' : NVertex s b)
    (st : RawApplies S a b) : Clq s a ↔ Clq s b := by
  obtain ⟨V, θ, C, I, rfl, rfl, -, -⟩ := st
  have iso := snd V θ I.conds I.fits I.left I.right I.concl
  have ma := (Context.markFree_plug.mp h.2).2
  have mb := (Context.markFree_plug.mp h'.2).2
  have ia := inh_of_plug C h.1
  have ib := inh_of_plug C h'.1
  exact ⟨Raw.context_case C h.1 h'.1 ma mb iso I.concl
      (redex_there hS sm near I big iso ia ib ma mb),
    Raw.context_case C h'.1 h.1 mb ma iso.symm I.concl.symm
      (redex_back hS sm near I big iso ia ib ma mb)⟩

/-- **c4 is false.** No finite family of sound raw schemes whose substitutions and side
conditions act at bounded distance from the rules of the redex is complete. -/
theorem c4 : ¬ Qc4 := by
  rintro ⟨N, 𝓜, h𝓜, complete⟩
  obtain ⟨n, hn⟩ := small_all 𝓜
  set s := reach n N + n + 4 with hs
  have path := (complete (SigmaY s) (piY s) (gc (piY s)) (piY_proves s) (gc_piY_proves s)
    (piY_ordinary s) (gc_piY_ordinary s)).mp (piY_hubIso s)
  obtain ⟨hp, hq, e⟩ := path
  refine not_clq_gc (s := s) (by omega) (?_ : Clq s (gc (piY s)))
  suffices H : ∀ a b : Subtype (fun t => FProves t (SigmaY s) ∧ t.MarkFree),
      Relation.EqvGen (fun u v : Subtype (fun t => FProves t (SigmaY s) ∧ t.MarkFree) =>
        (∃ S ∈ 𝓜, RawApplies S u.val v.val) ∨ GenMove u.val v.val) a b →
      (Clq s a.val ↔ Clq s b.val) from (H _ _ e).mp (clq_piY (by omega))
  intro a b e
  induction e with
  | rel u v d =>
    rcases d with ⟨S, mS, st⟩ | g
    · obtain ⟨r, snd, near⟩ := h𝓜 S mS
      exact near_step r snd near (hn S mS) (by omega) u.2 v.2 st
    · have st : BRepIso s u.val v.val ∨ BRepIso s v.val u.val :=
        g.brep.imp (fun b => (b.mono (by omega)).toIso) (fun b => (b.mono (by omega)).toIso)
      exact ⟨lemmaN2_iso (by omega) st u.2.1 v.2.1, lemmaN2_iso (by omega) st.symm v.2.1 u.2.1⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ i j => exact i.trans j

end PWS.LKStar.G12
