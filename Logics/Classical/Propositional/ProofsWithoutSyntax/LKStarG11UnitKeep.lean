import ProofsWithoutSyntax.LKStarG11UnitFixed

/-! # G11-b: which raw schemes keep the values

`Keep v G S`: scheme `S` keeps `ev v` on proofs whose formulas lie in `G`. The conditions on `v` and
`G` speak only about formulas. `not_joined` is the criterion: if all schemes of a family keep the
values, the family does not join two proofs with different values. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Weak.Full

open PWS.LKStar.Units PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm

variable {p q t u h ρ ρ' : FPT} {x y z a b c : Addr} {A B C D : Formula} {Γ : ASeq} {r s : URule}

namespace Val

variable {v : Vl} {G : Formula → Prop}

/-! ## Formulas of a proof -/

def In (G : Formula → Prop) (Γ : ASeq) : Prop := ∀ z A, Γ z = some A → G A

structure Closed (G : Formula → Prop) : Prop where
  conj : ∀ {A B}, G (.conj A B) → G A ∧ G B
  disj : ∀ {A B}, G (.disj A B) → G A ∧ G B

lemma In.un (c : Closed G) (w : (FPT.un r x p).WF) (k : In G (FPT.un r x p).concl) :
    In G p.concl := by
  intro z A e
  have s := k x
  simp only [FPT.concl,unOp_self] at s
  by_cases m : z ∈ Inputs r x
  · cases r with
    | or₀ B =>
      obtain rfl := List.mem_singleton.mp m
      exact (c.disj (s (.disj A B) (by simp [URule.fseq,e]))).1
    | or₁ B =>
      obtain rfl := List.mem_singleton.mp m
      exact (c.disj (s (.disj B A) (by simp [URule.fseq,e]))).2
    | or₂ =>
      obtain ⟨F,hF⟩ := Option.ne_none_iff_exists'.mp w.2.1
      obtain ⟨D,E,h₀,h₁,rfl⟩ := or2_fseq_some hF
      have d := c.disj (s _ hF)
      rcases List.mem_cons.mp m with rfl | m
      · rw [h₀] at e; cases e; exact d.1
      · obtain rfl := List.mem_singleton.mp m; rw [h₁] at e; cases e; exact d.2
    | ctr =>
      obtain ⟨D,h₂,h₃⟩ := fctr_seq_ne_none w.2.1
      have d := s _ (fctr_seq_eq h₂ h₃)
      rcases List.mem_cons.mp m with rfl | m
      · rw [h₂] at e; cases e; exact d
      · obtain rfl := List.mem_singleton.mp m; rw [h₃] at e; cases e; exact d
  · have n : z ≠ x := by rintro rfl; rw [w.2.2] at e; cases e
    exact k z A (by simp only [FPT.concl]; rwa [unOp_of_ne _ _ n m])

lemma In.wk (w : (FPT.wk x B p).WF) (k : In G (FPT.wk x B p).concl) : In G p.concl := by
  intro z A e
  have n : z ≠ x := by rintro rfl; rw [w.2] at e; cases e
  exact k z A (by simp [FPT.concl,addRoot,n,e])

lemma In.andL (c : Closed G) (w : (FPT.and x p q).WF) (k : In G (FPT.and x p q).concl) :
    In G p.concl := by
  intro z A e
  obtain ⟨E,hE⟩ := Option.ne_none_iff_exists'.mp w.2.2.2.1
  by_cases k₀ : z = 0::x
  · subst k₀; exact (c.conj (k x (.conj A E) (by simp [FPT.concl,andSeq,andV,e,hE]))).1
  have n : z ≠ x := by rintro rfl; rw [w.2.2.2.2.1] at e; cases e
  have k₁ : z ≠ 1::x := by
    rintro rfl; rcases w.2.2.2.2.2.2 (1::x) with f | f
    · rw [f] at e; cases e
    · exact w.2.2.2.1 f
  exact k z A (by rw [and_concl_of_ne n k₀ k₁,e]; rfl)

lemma In.andR (c : Closed G) (w : (FPT.and x p q).WF) (k : In G (FPT.and x p q).concl) :
    In G q.concl := by
  intro z A e
  obtain ⟨E,hE⟩ := Option.ne_none_iff_exists'.mp w.2.2.1
  by_cases k₁ : z = 1::x
  · subst k₁; exact (c.conj (k x (.conj E A) (by simp [FPT.concl,andSeq,andV,e,hE]))).2
  have n : z ≠ x := by rintro rfl; rw [w.2.2.2.2.2.1] at e; cases e
  have o : p.concl z = none := (w.2.2.2.2.2.2 z).resolve_right (by simp [e])
  have k₀ : z ≠ 0::x := by rintro rfl; exact w.2.2.1 o
  exact k z A (by rw [and_concl_of_ne n k₀ k₁,o,e]; rfl)

lemma In.plug (c : Closed G) {C : Context} (g : (C.plug p).WF) (k : In G (C.plug p).concl) :
    In G p.concl := by
  induction C with
  | hole => exact k
  | wk _ _ _ i => exact i g.1 (k.wk g)
  | un _ _ _ i => exact i g.1 (k.un c g)
  | mark _ _ i => exact i g.1 k
  | andL _ _ _ i => exact i g.1 (k.andL c g)
  | andR _ _ _ i => exact i g.2.1 (k.andR c g)
  | mixL _ _ i => exact i g.1 fun z A e => k z A (by simp [Context.plug,FPT.concl,mixOp,e])
  | mixR _ _ i => exact i g.2.1 fun z A e => k z A (by
      have o := (g.2.2 z).resolve_right (by simp [e])
      simp [Context.plug,FPT.concl,mixOp,e,o])

/-! ## The fixed moves -/

lemma ordinary_readdress {σ : Addr → Addr} : (t.readdress σ).Ordinary ↔ t.Ordinary := by
  induction t <;> simp_all [FPT.readdress,FPT.Ordinary]

lemma idt_ordinary (p q : Addr) (A : Formula) : (idt p q A).Ordinary := by
  cases A with
  | lit n b => cases b <;> trivial
  | _ => trivial

lemma plug_ordinary {C : Context} (e : p.Ordinary ↔ q.Ordinary) :
    (C.plug p).Ordinary ↔ (C.plug q).Ordinary := by
  induction C <;> simp_all [Context.plug,FPT.Ordinary]

/-- Proofs without a star stay so. -/
lemma gen_ordinary (m : LocalMove p q) : p.Ordinary ↔ q.Ordinary := by
  obtain ⟨C,m,-,-,-⟩ := m
  refine plug_ordinary ?_
  cases m with
  | rot m => cases m <;> simp only [FPT.Ordinary,ordinary_readdress] <;> tauto
  | eTop | eBot => exact Iff.rfl
  | eConj | eDisj => simp [FPT.Ordinary,idt_ordinary]
  | _ => simp only [FPT.Ordinary,ordinary_readdress] <;> tauto

lemma ev_gen (m : LocalMove p q) : ev v p = ev v q := by
  obtain ⟨C,m,g,-,-⟩ := m
  exact ev_plug C (ev_local m g)

/-! ## The schemes -/

section Schemes

open PWS.LKStar.Units.Structural.Syn

/-- The scheme keeps the values and the absence of stars. -/
def Keep (v : Vl) (G : Formula → Prop) (S : Schema) : Prop :=
  ∀ V θ, (∀ c ∈ S.conds, c.Holds V) → S.Fits V θ → FGood ((S.lhs.toOT V).rawFill θ) →
    FGood ((S.rhs.toOT V).rawFill θ) → In G ((S.lhs.toOT V).rawFill θ).concl →
    ev v ((S.lhs.toOT V).rawFill θ) = ev v ((S.rhs.toOT V).rawFill θ)

/-- The scheme keeps the absence of stars. -/
def Even (S : Schema) : Prop :=
  ∀ V θ, ((S.lhs.toOT V).rawFill θ).Ordinary ↔ ((S.rhs.toOT V).rawFill θ).Ordinary

lemma ev_mix_star : ev v (.mix .star t) = ev v t := by funext z; simp [ev]
lemma ev_star_mix : ev v (.mix t .star) = ev v t := by funext z; simp [ev]

theorem keep_unitL : Keep v G r_unitL := fun _ _ _ _ _ _ _ => ev_mix_star
theorem keep_unitR : Keep v G r_unitR := fun _ _ _ _ _ _ _ => ev_star_mix
theorem keep_wipeT : Keep v G r_wipeT := fun V _ _ _ g _ _ =>
  (ev_o4 g).trans (ev_plug (.wk (V.addr 0) (.conj (V.form 0) (V.form 1)) .hole) ev_mix_star)
theorem keep_wipeF : Keep v G r_wipeF := fun V _ _ _ g _ _ =>
  (ev_o4 g).trans (ev_plug (.wk (V.addr 0) (.conj (V.form 1) (V.form 0)) .hole) ev_star_mix)

/-- The literals that can count in a proof of `B, lit n β`. -/
def Vl.duo (v : Vl) (B : Formula) (n : ℕ) (β : Bool) (m : ℕ) (c : Bool) : Prop :=
  v.W m c ∨ (v.L m c ∧ (Leafs m (!c) B ∨ (n = m ∧ β = !c)))

/-- The deletion scheme keeps the values for these formulas. -/
def DelOK (v : Vl) (G : Formula → Prop) (s β : Bool) : Prop :=
  ∀ A B n, G (Raw.conjOf s A B) → G (.lit n β) → (v.duo B n β n β → v.W n β) ∧
    (v.op (v.w A) (v.val v.T (v.duo B n β) B) → v.op (v.w A) (v.w B)) ∧
    (v.op (v.val v.T (v.duo B n β) B) (v.w A) → v.op (v.w B) (v.w A))

lemma duo_bound {h : FPT} {n : ℕ} {β : Bool} {l z : Addr} (g : FGood h)
    (hc : ∀ w, h.concl w ≠ none → w = l ∨ w = z) (hz : h.concl z = some (.lit n β))
    (hB : h.concl l = some B) {w : Addr} {E : Formula} (e : h.concl w = some E) (k : ev v h w) :
    v.val v.T (v.duo B n β) E := by
  obtain ⟨F,f,l⟩ := ev_upper g.1 k
  rw [e] at f; cases f
  refine val_mono id (fun m c => Or.imp_right (And.imp_right ?_)) l
  rintro ⟨u,F,f,l⟩
  rcases hc u (by simp [f]) with rfl | rfl
  · rw [hB] at f; cases f; exact .inl l
  · rw [hz] at f; cases f; exact .inr l

theorem keep_delT {β : Bool} (k : DelOK v G true β) : Keep v G (r_delT β) := by
  intro V θ _ f g g' i
  have F := (f 0 (by simp [r_delT,Frame.uses,Frame.holes])).2
  change FGood (.and (V.addr 0) (.wk (0::V.addr 0) (V.form 0) .star) (θ 0)) at g
  have hB : (θ 0).concl (1::V.addr 0) = some (V.form 1) := F.1 _ (.head _)
  have hz : (θ 0).concl (V.addr 1) = some (.lit (V.name 0) β) := F.1 _ (.tail _ (.head _))
  have hc : ∀ w, (θ 0).concl w ≠ none → w = 1::V.addr 0 ∨ w = V.addr 1 := by
    intro w k
    obtain ⟨e,m,rfl⟩ := F.2 rfl w k
    rcases List.mem_cons.mp m with rfl | m
    · exact .inl rfl
    · obtain rfl := List.mem_singleton.mp m; exact .inr rfl
  have g₁ := g.and.2
  have n : V.addr 1 ≠ 1::V.addr 0 := by
    intro e
    have w : (FPT.wk (V.addr 0) (.conj (V.form 0) (V.form 1))
      (.wk (V.addr 1) (.lit (V.name 0) β) .star)) |> FGood := g'
    exact cons_ne_self 1 (V.addr 0) (w.2 _ _ (by simp [FPT.concl,addRoot])
      (by simp only [FPT.concl,addRoot]; split_ifs <;> simp) (e ▸ List.suffix_cons _ _) |>.trans e).symm
  have K := k (V.form 0) (V.form 1) (V.name 0) (i (V.addr 0) _ (by
      simp [r_delT,Frame.toOT,OT.rawFill,FPT.concl,andSeq,andV,ATm.at,FTm.at,addRoot,hB,Raw.conjOf]))
    (i (V.addr 1) _ (by
      have m : V.addr 1 ≠ V.addr 0 := by
        intro e; have := g.1.2.2.2.2.2.1; rw [← e,hz] at this; cases this
      have m₀ : V.addr 1 ≠ 0::V.addr 0 := by
        intro e; exact (g.1.2.2.2.2.2.2 (V.addr 1)).elim
          (by rw [e]; simp [FPT.concl,addRoot]) (by simp [hz])
      change (FPT.and (V.addr 0) (.wk (0::V.addr 0) (V.form 0) .star) (θ 0)).concl _ = _
      rw [and_concl_of_ne m m₀ n]
      simp [FPT.concl,addRoot,m₀,hz]))
  refine ev_deadR (v := v) (x := V.addr 0) (y := V.addr 1) (A := V.form 0) (D := V.form 1)
    (C := .lit (V.name 0) β) g.1 (ev_lower g₁.1 hB)
    ⟨fun e => K.1 (duo_bound g₁ hc hz hB hz e),fun e => ev_lower g₁.1 hz e⟩ n ?_ (by simp [hz]) ?_
  · intro w h₁ h₂ e; exact (hc w (ev_live g₁.1 e)).elim h₁ h₂
  · exact fun e => K.2.1 (op_mono id (duo_bound g₁ hc hz hB hB) e)

theorem keep_delF {β : Bool} (k : DelOK v G false β) : Keep v G (r_delF β) := by
  intro V θ _ f g g' i
  have F := (f 0 (by simp [r_delF,Frame.uses,Frame.holes])).2
  change FGood (.and (V.addr 0) (θ 0) (.wk (1::V.addr 0) (V.form 0) .star)) at g
  have hB : (θ 0).concl (0::V.addr 0) = some (V.form 1) := F.1 _ (.head _)
  have hz : (θ 0).concl (V.addr 1) = some (.lit (V.name 0) β) := F.1 _ (.tail _ (.head _))
  have hc : ∀ w, (θ 0).concl w ≠ none → w = 0::V.addr 0 ∨ w = V.addr 1 := by
    intro w k
    obtain ⟨e,m,rfl⟩ := F.2 rfl w k
    rcases List.mem_cons.mp m with rfl | m
    · exact .inl rfl
    · obtain rfl := List.mem_singleton.mp m; exact .inr rfl
  have g₁ := g.and.1
  have n : V.addr 1 ≠ 0::V.addr 0 := by
    intro e
    have w : (FPT.wk (V.addr 0) (.conj (V.form 1) (V.form 0))
      (.wk (V.addr 1) (.lit (V.name 0) β) .star)) |> FGood := g'
    exact cons_ne_self 0 (V.addr 0) (w.2 _ _ (by simp [FPT.concl,addRoot])
      (by simp only [FPT.concl,addRoot]; split_ifs <;> simp) (e ▸ List.suffix_cons _ _) |>.trans e).symm
  have K := k (V.form 0) (V.form 1) (V.name 0) (i (V.addr 0) _ (by
      simp [r_delF,Frame.toOT,OT.rawFill,FPT.concl,andSeq,andV,ATm.at,FTm.at,addRoot,hB,Raw.conjOf]))
    (i (V.addr 1) _ (by
      have m : V.addr 1 ≠ V.addr 0 := by
        intro e; have := g.1.2.2.2.2.1; rw [← e,hz] at this; cases this
      have m₀ : V.addr 1 ≠ 1::V.addr 0 := by
        intro e; exact (g.1.2.2.2.2.2.2 (V.addr 1)).elim (by simp [hz])
          (by rw [e]; simp [FPT.concl,addRoot])
      change (FPT.and (V.addr 0) (θ 0) (.wk (1::V.addr 0) (V.form 0) .star)).concl _ = _
      rw [and_concl_of_ne m n m₀]
      simp [hz]))
  refine ev_deadL (v := v) (x := V.addr 0) (y := V.addr 1) (B := V.form 0) (D := V.form 1)
    (C := .lit (V.name 0) β) g.1 (ev_lower g₁.1 hB)
    ⟨fun e => K.1 (duo_bound g₁ hc hz hB hz e),fun e => ev_lower g₁.1 hz e⟩ n ?_ (by simp [hz]) ?_
  · intro w h₁ h₂ e; exact (hc w (ev_live g₁.1 e)).elim h₁ h₂
  · exact fun e => K.2.2 (op_mono (duo_bound g₁ hc hz hB hB) id e)

/-- The literals that can count in a proof of `B` alone. -/
def Vl.solo (v : Vl) (B : Formula) (m : ℕ) (c : Bool) : Prop := v.W m c ∨ (v.L m c ∧ Leafs m (!c) B)

/-- The deletion of a conjunct with no other occurrence keeps the values for these formulas. -/
def OneOK (v : Vl) (G : Formula → Prop) (s : Bool) : Prop :=
  ∀ A B, G (Raw.conjOf s A B) →
    (v.op (v.w A) (v.val v.T (v.solo B) B) → v.op (v.w A) (v.w B)) ∧
    (v.op (v.val v.T (v.solo B) B) (v.w A) → v.op (v.w B) (v.w A))

lemma solo_bound {h : FPT} {l : Addr} (g : FGood h) (hc : ∀ w, h.concl w ≠ none → w = l)
    (hB : h.concl l = some B) (k : ev v h l) : v.val v.T (v.solo B) B := by
  obtain ⟨F,f,m⟩ := ev_upper g.1 k
  rw [hB] at f; cases f
  refine val_mono id (fun m c => Or.imp_right (And.imp_right ?_)) m
  rintro ⟨u,F,f,l⟩
  obtain rfl := hc u (by simp [f])
  rw [hB] at f; cases f; exact l

lemma keep_one {s : Bool} {h : FPT} (k : OneOK v G s) (g : FGood (Raw.dead s x A .star h))
    (hc : ∀ w, h.concl w ≠ none → w = Raw.live s :: x) (hB : h.concl (Raw.live s :: x) = some B)
    (i : In G (Raw.dead s x A .star h).concl) :
    ev v (Raw.dead s x A .star h) = ev v (.wk x (Raw.conjOf s A B) .star) := by
  have gh := (Raw.FGood.dead_parts g).1
  have o : G (Raw.conjOf s A B) := i x _ (by
    cases s <;> simp only [Raw.live,if_true,Bool.false_eq_true,if_false] at hB <;>
      simp [Raw.dead,Raw.conjOf,FPT.concl,andSeq,andV,addRoot,hB])
  have K := k A B o
  funext z; apply propext
  by_cases e : z = x
  · subst e
    have l := ev_lower (v := v) gh.1 hB
    have u := solo_bound (v := v) gh hc hB
    cases s
    · change ev v (.and z h (.wk (1::z) A .star)) z ↔ _
      rw [ev_and_self,ev_wk_self,ev_wk_self]
      exact ⟨fun e => K.2 (op_mono u id e),op_mono l id⟩
    · change ev v (.and z (.wk (0::z) A .star) h) z ↔ _
      rw [ev_and_self,ev_wk_self,ev_wk_self]
      exact ⟨fun e => K.1 (op_mono id u e),op_mono id l⟩
  rw [ev_wk_of e]
  refine iff_of_false ?_ id
  have no (n : z ≠ Raw.live s :: x) : ¬ ev v h z := fun e => n (hc z (ev_live gh.1 e))
  cases s
  · rintro (⟨f,-⟩ | ⟨-,n₀,n₁,f | f⟩)
    · exact e f
    · exact no n₀ f
    · exact ((ev_wk_of n₁).mp f).elim
  · rintro (⟨f,-⟩ | ⟨-,n₀,n₁,f | f⟩)
    · exact e f
    · exact ((ev_wk_of n₀).mp f).elim
    · exact no n₁ f

lemma alone {V : Syn.Val} {θ : ℕ → FPT} {a : ATm}
    (f : (⟨[(a, .var 1)], false⟩ : HoleSeq).Fits V (θ 0).concl) :
    (∀ w, (θ 0).concl w ≠ none → w = a.at V) ∧ (θ 0).concl (a.at V) = some (V.form 1) := by
  refine ⟨fun w k => ?_,f.1 _ (.head _)⟩
  obtain ⟨e,m,rfl⟩ := f.2 rfl w k
  obtain rfl := List.mem_singleton.mp m; rfl

theorem keep_oneT (k : OneOK v G true) : Keep v G r_oneT := by
  intro V θ _ f g g' i
  have F := alone (f 0 (by decide)).2
  exact keep_one (s := true) k g F.1 F.2 i

theorem keep_oneF (k : OneOK v G false) : Keep v G r_oneF := by
  intro V θ _ f g g' i
  have F := alone (f 0 (by decide)).2
  exact keep_one (s := false) k g F.1 F.2 i

end Schemes

end Val

end PWS.LKStar.Units.Structural.Weak.Full
