import ProofsWithoutSyntax.LKStarUnitDCanon

/-!
# G7d. LK* with units and weakening

The addressed syntax extends G4 by one constructor. A present empty graph
and a missing address are distinguished throughout token tracing.
-/

namespace PWS.LKStar.Units.Structural.Weak

-- Contraction of constants is a local choice of calculus.
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [pol : Policy]

open PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm

variable {ι κ : Type}

/-- Proof trees with principal addresses. `ax p q a` proves `a` at `p` and `¬a` at `q`. -/
inductive WPT where
  | one (p : Addr)
  | ax (pos neg : Addr) (a : ℕ)
  | un (r : URule) (x : Addr) (t : WPT)
  | and (x : Addr) (l r : WPT)
  | mix (l r : WPT)
  | wk (x : Addr) (A : Formula) (t : WPT)

def addRoot {α : Type} (x : Addr) (a : α) (N : Addr → Option α) : Addr → Option α :=
  fun z => if z = x then some a else N z

def WPT.concl : WPT → ASeq
  | .one p => oneOp p top
  | .ax p q a => axOp p q (lit a false) (lit a true)
  | .un r x t => unOp r x (r.seq x t.concl) t.concl
  | .and x t₁ t₂ => andOp x (andSeq x t₁.concl t₂.concl) t₁.concl t₂.concl
  | .wk x A t => addRoot x A t.concl
  | .mix t₁ t₂ => mixOp t₁.concl t₂.concl

/-- Well-formedness: inputs present, new addresses fresh, binary contexts disjoint. -/
def WPT.WF : WPT → Prop
  | .one _ => True
  | .ax p q _ => p ≠ q
  | .un r x t => t.WF ∧ r.seq x t.concl ≠ none ∧ t.concl x = none
  | .and x t₁ t₂ => t₁.WF ∧ t₂.WF ∧ t₁.concl (0 :: x) ≠ none ∧ t₂.concl (1 :: x) ≠ none ∧
      t₁.concl x = none ∧ t₂.concl x = none ∧ Disj t₁.concl t₂.concl
  | .mix t₁ t₂ => t₁.WF ∧ t₂.WF ∧ Disj t₁.concl t₂.concl
  | .wk x _ t => t.WF ∧ t.concl x = none

/-- A derivation of `Γ`: a well-formed tree with conclusion `Γ`, whose addresses are pairwise
incomparable. Incomparability then holds at every node (`WGood.un` etc.). -/
def WProves (t : WPT) (Γ : ASeq) : Prop := t.WF ∧ t.concl = Γ ∧ Incomp Γ

/-- Well-formed with incomparable conclusion. -/
def WGood (t : WPT) : Prop := t.WF ∧ Incomp t.concl
/-- One wire per axiom, tagged by the premise of origin at binary rules. -/
def WPT.Wire : WPT → Type
  | .one _ => Unit
  | .ax .. => Unit
  | .un _ _ t => t.Wire
  | .and _ t₁ t₂ => t₁.Wire ⊕ t₂.Wire
  | .mix t₁ t₂ => t₁.Wire ⊕ t₂.Wire
  | .wk _ _ t => t.Wire

lemma WGood.un {r : URule} {x : Addr} {t : WPT} (h : WGood (.un r x t)) : WGood t :=
  ⟨h.1.1, incomp_of_unOp h.2 h.1.2.1 h.1.2.2⟩

lemma andSeq_live {x : Addr} {t₁ t₂ : WPT} (h₁ : t₁.concl (0 :: x) ≠ none)
    (h₂ : t₂.concl (1 :: x) ≠ none) : andSeq x t₁.concl t₂.concl ≠ none := by
  unfold andSeq andV
  cases e₁ : t₁.concl (0 :: x) <;> cases e₂ : t₂.concl (1 :: x) <;> simp_all

lemma WGood.and {x : Addr} {t₁ t₂ : WPT} (h : WGood (.and x t₁ t₂)) : WGood t₁ ∧ WGood t₂ := by
  obtain ⟨⟨w₁, w₂, h₀, h₁, hx₁, hx₂, hd⟩, hi⟩ := h
  have := incomp_of_andOp hi (andSeq_live h₀ h₁) h₀ h₁ hx₁ hx₂ hd
  exact ⟨⟨w₁, this.1⟩, ⟨w₂, this.2⟩⟩

lemma WGood.mix {t₁ t₂ : WPT} (h : WGood (.mix t₁ t₂)) : WGood t₁ ∧ WGood t₂ := by
  have := incomp_of_mixOp h.2
  exact ⟨⟨h.1.1, this.1⟩, ⟨h.1.2.1, this.2⟩⟩
lemma WGood.wk {x : Addr} {A : Formula} {t : WPT} (h : WGood (.wk x A t)) : WGood t := by
  refine ⟨h.1.1,?_⟩
  have lift (z : Addr) (e : t.concl z ≠ none) : (WPT.wk x A t).concl z ≠ none := by
    by_cases eq : z = x <;> simp [WPT.concl, addRoot, eq,e]
  exact fun y z a b => h.2 y z (lift y a) (lift z b)

/-- Every address created in a tree: axiom ends and rule outputs. These are exactly the
addresses of the sequents of the derivation. -/
def WPT.Occurs : WPT → Addr → Prop
  | .one p, z => z = p
  | .ax p q _, z => z = p ∨ z = q
  | .un _ x t, z => z = x ∨ t.Occurs z
  | .and x t₁ t₂, z => z = x ∨ t₁.Occurs z ∨ t₂.Occurs z
  | .mix t₁ t₂, z => t₁.Occurs z ∨ t₂.Occurs z
  | .wk x _ t, z => z = x ∨ t.Occurs z

/-- The principal addresses of the unary rules and conjunctions of a tree. -/
def WPT.Principals : WPT → Addr → Prop
  | .one _, _ => False
  | .ax .., _ => False
  | .un _ x t, z => z = x ∨ t.Principals z
  | .and x t₁ t₂, z => z = x ∨ t₁.Principals z ∨ t₂.Principals z
  | .mix t₁ t₂, z => t₁.Principals z ∨ t₂.Principals z
  | .wk _ _ t, z => t.Principals z

lemma WPT.occurs_of_principals {t : WPT} {z : Addr} (h : t.Principals z) : t.Occurs z := by
  induction t with
  | one | ax => exact h.elim
  | un r x t ih => exact h.imp id ih
  | and x t₁ t₂ ih₁ ih₂ => exact h.imp id (Or.imp ih₁ ih₂)
  | mix t₁ t₂ ih₁ ih₂ => exact h.imp ih₁ ih₂
  | wk _ _ _ ih => exact .inr (ih h)

lemma wconcl_un_ne_none_of {r : URule} {x z : Addr} {t : WPT} (h : t.concl z ≠ none)
    (hz : z ∉ r.digits.map (· :: x)) (hx : t.concl x = none) : (WPT.un r x t).concl z ≠ none := by
  have : z ≠ x := fun e => h (e ▸ hx)
  simpa [WPT.concl, unOp, this, hz] using h

/-- Every created address lies below some occurrence of the conclusion. -/
lemma WPT.exists_root {t : WPT} (hw : t.WF) {z : Addr} (hz : t.Occurs z) :
    ∃ y, t.concl y ≠ none ∧ y <:+ z := by
  induction t generalizing z with
  | one p =>
    obtain rfl := hz
    exact ⟨_, by simp [WPT.concl,oneOp], List.suffix_refl _⟩
  | ax p q a =>
    rcases hz with rfl | rfl
    · exact ⟨z, by simp [WPT.concl, axOp], List.suffix_refl _⟩
    · refine ⟨z, ?_, List.suffix_refl _⟩
      by_cases h : z = p <;> simp [WPT.concl, axOp, h]
  | un r x t ih =>
    obtain ⟨wt, hs, hx⟩ := hw
    have hxx : (WPT.un r x t).concl x ≠ none := by simpa [WPT.concl, unOp] using hs
    rcases hz with rfl | hz
    · exact ⟨z, hxx, List.suffix_refl _⟩
    obtain ⟨y, hy, hyz⟩ := ih wt hz
    by_cases hin : y ∈ r.digits.map (· :: x)
    · obtain ⟨d, -, rfl⟩ := mem_inputs.mp hin
      exact ⟨x, hxx, suffix_of_cons_suffix hyz⟩
    · exact ⟨y, wconcl_un_ne_none_of hy hin hx, hyz⟩
  | and x t₁ t₂ ih₁ ih₂ =>
    obtain ⟨w₁, w₂, h₀, h₁, hx₁, hx₂, hd⟩ := hw
    have hxx : (WPT.and x t₁ t₂).concl x ≠ none := by
      simpa [WPT.concl, andOp] using andSeq_live h₀ h₁
    have lift : ∀ y, (t₁.concl y ≠ none ∨ t₂.concl y ≠ none) → y <:+ z →
        ∃ y, (WPT.and x t₁ t₂).concl y ≠ none ∧ y <:+ z := by
      intro y hy hyz
      by_cases h0 : y = 0 :: x
      · exact ⟨x, hxx, suffix_of_cons_suffix (h0 ▸ hyz)⟩
      by_cases h1 : y = 1 :: x
      · exact ⟨x, hxx, suffix_of_cons_suffix (h1 ▸ hyz)⟩
      have hyx : y ≠ x := by rintro rfl; simp_all
      refine ⟨y, ?_, hyz⟩
      simp only [WPT.concl, andOp, hyx, h0, h1, ite_false, ne_eq,
        Option.or_eq_none_iff, not_and]
      rcases hy with hy | hy
      · exact fun e => absurd e hy
      · exact fun _ => hy
    rcases hz with rfl | hz | hz
    · exact ⟨z, hxx, List.suffix_refl _⟩
    · obtain ⟨y, hy, hyz⟩ := ih₁ w₁ hz; exact lift y (.inl hy) hyz
    · obtain ⟨y, hy, hyz⟩ := ih₂ w₂ hz; exact lift y (.inr hy) hyz
  | mix t₁ t₂ ih₁ ih₂ =>
    obtain ⟨w₁, w₂, hd⟩ := hw
    have lift : ∀ y, (t₁.concl y ≠ none ∨ t₂.concl y ≠ none) → (WPT.mix t₁ t₂).concl y ≠ none := by
      intro y hy
      simp only [WPT.concl, mixOp, ne_eq, Option.or_eq_none_iff, not_and]
      rcases hy with hy | hy
      · exact fun e => absurd e hy
      · exact fun _ => hy
    rcases hz with hz | hz
    · obtain ⟨y, hy, hyz⟩ := ih₁ w₁ hz; exact ⟨y, lift y (.inl hy), hyz⟩
    · obtain ⟨y, hy, hyz⟩ := ih₂ w₂ hz; exact ⟨y, lift y (.inr hy), hyz⟩
  | wk x A t ih =>
    rcases hz with rfl | hz
    · exact ⟨z,by simp [WPT.concl,addRoot],List.suffix_refl _⟩
    obtain ⟨w,hw,hwz⟩ := ih hw.1 hz
    exact ⟨w,by by_cases eq : w = x <;> simp [WPT.concl,addRoot,eq,hw],hwz⟩

/-- **Fact (A).** In a derivation with incomparable conclusion, every address of every
sequent has exactly one root: an occurrence of the conclusion above or at it. -/
theorem wexists_unique_root {t : WPT} {Γ : ASeq} (h : WProves t Γ) {z : Addr} (hz : t.Occurs z) :
    ∃! y, Γ y ≠ none ∧ y <:+ z := by
  obtain ⟨hw, rfl, hi⟩ := h
  obtain ⟨y, hy, hyz⟩ := WPT.exists_root hw hz
  refine ⟨y, ⟨hy, hyz⟩, fun y' ⟨hy', hyz'⟩ => ?_⟩
  rcases List.suffix_or_suffix_of_suffix hyz' hyz with h' | h'
  · exact hi y' y hy' hy h'
  · exact (hi y y' hy hy' h').symm

/-- An address created in a good tree that lies above an occurrence of its conclusion is
that occurrence. -/
lemma WGood.eq_of_occurs {t : WPT} (h : WGood t) {w y : Addr} (hw : t.concl w ≠ none)
    (hy : t.Occurs y) (hyw : y <:+ w) : y = w := by
  obtain ⟨c, hc, hcy⟩ := WPT.exists_root h.1 hy
  have := h.2 c w hc hw (hcy.trans hyw)
  subst this
  exact suffix_antisymm hyw hcy

/-- No rule of the premise of a contraction at `x` acts at or above `x`. -/
lemma WGood.not_principal_above {r : URule} {x : Addr} {t : WPT} (h : WGood (.un r x t))
    {d : ℕ} (hd : d ∈ r.digits) {y : Addr} (hy : t.Principals y) : ¬ y <:+ x := by
  intro hyx
  have hg := h.un
  have hin : t.concl (d :: x) ≠ none := by
    obtain ⟨-, hs, -⟩ := h.1
    revert hs
    cases r <;> simp only [URule.digits, List.mem_cons, List.not_mem_nil, or_false] at hd <;>
      rcases hd with rfl | rfl <;> simp only [URule.seq] <;> intro hs e <;> simp [e] at hs
  have := hg.eq_of_occurs hin (WPT.occurs_of_principals hy) (hyx.trans (List.suffix_cons d x))
  subst this
  exact not_cons_suffix_self d x hyx
/-- Below an occurrence of a good conclusion there is nothing. -/
lemma WGood.child_none {t : WPT} (h : WGood t) {y : Addr} (hy : t.concl y ≠ none) (d : ℕ) :
    t.concl (d :: y) = none :=
  h.2.eq_none_below hy (List.suffix_cons d y) (cons_ne_self d y)

lemma WGood.un_seq {r : URule} {x : Addr} {t : WPT} (h : WGood (.un r x t)) :
    (WPT.un r x t).concl x ≠ none := by
  simpa [WPT.concl] using h.1.2.1

lemma WGood.and_self {x : Addr} {t₁ t₂ : WPT} (h : WGood (.and x t₁ t₂)) :
    (WPT.and x t₁ t₂).concl x ≠ none := by
  simpa [WPT.concl] using andSeq_live h.1.2.2.1 h.1.2.2.2.1

/-- Label each wire. Weakening creates a slot containing the empty graph. -/
def lax : (t : WPT) → (t.Wire → ι) → Addr → Option (Graph ι)
  | .one p, f => oneOp p (Graph.point (f ()) false)
  | .ax p q _, f => axOp p q (Graph.point (f ()) false) (Graph.point (f ()) true)
  | .un r x t, f => unOp r x (r.graph x (lax t f)) (lax t f)
  | .and x t₁ t₂, f => andOp x (andV (Graph.fork true) x (lax t₁ (f ∘ Sum.inl))
      (lax t₂ (f ∘ Sum.inr))) (lax t₁ (f ∘ Sum.inl)) (lax t₂ (f ∘ Sum.inr))
  | .mix t₁ t₂, f => mixOp (lax t₁ (f ∘ Sum.inl)) (lax t₂ (f ∘ Sum.inr))
  | .wk x _ t, f => addRoot x .empty (lax t f)

def Ilax (t : WPT) := lax t id

abbrev Drawing (ι : Type) := Addr → Option (Graph ι)

variable {t p q : WPT} {x y z : Addr} {r : URule} {A B : Formula} {f : t.Wire → ι}

lemma graph_inputs (h : r.seq x t.concl ≠ none) {N : Drawing ι}
    (e : ∀ z, N z = none ↔ t.concl z = none) : r.graph x N ≠ none := by
  have hn (i) (hi : i ∈ r.digits) : N (i :: x) ≠ none :=
    fun k => URule.input_ne_none h (mem_inputs.mpr ⟨i,hi,rfl⟩) ((e _).mp k)
  cases r with
  | or₀ B => simp [URule.graph, hn 0 (by simp [URule.digits])]
  | or₁ A => simp [URule.graph, hn 1 (by simp [URule.digits])]
  | or₂ =>
    obtain ⟨_,a⟩ := Option.ne_none_iff_exists'.mp (hn 0 (by simp [URule.digits]))
    obtain ⟨_,b⟩ := Option.ne_none_iff_exists'.mp (hn 1 (by simp [URule.digits]))
    simp [URule.graph,a,b]
  | ctr =>
    obtain ⟨_,a⟩ := Option.ne_none_iff_exists'.mp (hn 2 (by simp [URule.digits]))
    obtain ⟨_,b⟩ := Option.ne_none_iff_exists'.mp (hn 3 (by simp [URule.digits]))
    simp [URule.graph,a,b]

theorem lax_none (h : t.WF) : lax t f z = none ↔ t.concl z = none := by
  induction t generalizing z with
  | one => simp only [lax,WPT.concl,oneOp]; split_ifs <;> simp
  | ax => simp only [lax,WPT.concl,axOp]; split_ifs <;> simp
  | wk x A t ih =>
    change t.Wire → ι at f
    simp only [lax,WPT.concl,addRoot]; split_ifs
    · simp
    · exact ih h.1
  | un r x t ih =>
    change t.Wire → ι at f
    have hg := graph_inputs h.2.1 (N := lax t f) (fun z => ih h.1)
    simp only [lax,WPT.concl,unOp]; split_ifs <;> simp [hg,h.2.1,ih h.1]
  | mix p q ip iq =>
    simp [lax, WPT.concl,mixOp,Option.or_eq_none_iff,ip h.1,iq h.2.1]
  | and x p q ip iq =>
    obtain ⟨hp,hq,h0,h1,_⟩ := h
    have h₀ : lax p (f ∘ Sum.inl) (0 :: x) ≠ none := fun e => h0 ((ip hp).mp e)
    have h₁ : lax q (f ∘ Sum.inr) (1 :: x) ≠ none := fun e => h1 ((iq hq).mp e)
    obtain ⟨_,l⟩ := Option.ne_none_iff_exists'.mp h₀
    obtain ⟨_,r⟩ := Option.ne_none_iff_exists'.mp h₁
    simp only [lax,WPT.concl,andOp]; split_ifs
    · simp [andSeq_live h0 h1,andV,l,r]
    all_goals simp [Option.or_eq_none_iff,ip hp,iq hq]

def endsAt (N : Addr → Option (Graph ι)) (z : Addr) : Multiset (Token ι) :=
  ((N z).map Graph.support).getD 0

/-- UniqueEnds tokens: no repetition within a tree or across addresses, all labelled in `S`. -/
structure UniqueEnds (N : Addr → Option (Graph ι)) (S : Set ι) : Prop where
  nodup : ∀ z, (endsAt N z).Nodup
  disj : ∀ z z', z ≠ z' → Disjoint (endsAt N z) (endsAt N z')
  range : ∀ z w, w ∈ endsAt N z → w.1 ∈ S

lemma endsAt_of_none {N : Addr → Option (Graph ι)} {z : Addr} (h : N z = none) : endsAt N z = 0 := by
  simp [endsAt, h]

lemma endsAt_of_some {N : Addr → Option (Graph ι)} {z : Addr} {v : Graph ι} (h : N z = some v) :
    endsAt N z = v.support := by
  simp [endsAt, h]

lemma endsAt_or_disj {N M : Addr → Option (Graph ι)} {z : Addr} (h : N z = none ∨ M z = none) :
    endsAt (fun z => (N z).or (M z)) z = endsAt N z + endsAt M z := by
  rcases h with h | h
  · simp [endsAt, h]
  · cases hN : N z <;> simp [endsAt, h, hN]

lemma support_rule (r : URule) {N : Drawing ι} {v : Graph ι}
    (h : r.graph x N = some v) : v.support = (r.digits.map (fun d => endsAt N (d :: x))).sum := by
  cases r with
  | or₀ _ | or₁ _ =>
    simp only [URule.graph,Option.map_eq_some_iff] at h
    obtain ⟨_,he,rfl⟩ := h
    simp [endsAt,he,URule.digits]
  | or₂ | ctr =>
    simp only [URule.graph] at h
    split at h
    · cases h; simp_all [endsAt,URule.digits]
    · contradiction

lemma lax_bin {L R M : Addr → Option (Graph ι)} {SL SR S : Set ι} (hL : UniqueEnds L SL)
    (hR : UniqueEnds R SR) (hS : Disjoint SL SR) (hSS : SL ∪ SR ⊆ S) (α β : Addr → Addr)
    (hM : ∀ z, endsAt M z = endsAt L (α z) + endsAt R (β z) ∨ endsAt M z = 0)
    (hα : ∀ z z', z ≠ z' → endsAt M z ≠ 0 → endsAt M z' ≠ 0 → α z ≠ α z' ∧ β z ≠ β z') :
    UniqueEnds M S := by
  have cross : ∀ z z', Disjoint (endsAt L z) (endsAt R z') := by
    intro z z'
    rw [Multiset.disjoint_left]
    intro w h₁ h₂
    exact Set.disjoint_left.mp hS (hL.range z w h₁) (hR.range z' w h₂)
  refine ⟨fun z => ?_, fun z z' hzz => ?_, fun z w hw => ?_⟩
  · rcases hM z with h | h
    · rw [h, Multiset.nodup_add]
      exact ⟨hL.nodup _, hR.nodup _, cross _ _⟩
    · rw [h]; exact Multiset.nodup_zero
  · by_cases h0 : endsAt M z = 0
    · rw [h0]; exact Multiset.zero_disjoint _
    by_cases h0' : endsAt M z' = 0
    · rw [h0']; exact (Multiset.zero_disjoint _).symm
    obtain ⟨ha, hb⟩ := hα z z' hzz h0 h0'
    rw [(hM z).resolve_right h0, (hM z').resolve_right h0', Multiset.disjoint_add_left,
      Multiset.disjoint_add_right, Multiset.disjoint_add_right]
    exact ⟨⟨hL.disj _ _ ha, cross _ _⟩, ⟨(cross _ _).symm, hR.disj _ _ hb⟩⟩
  · rcases hM z with h | h
    · rw [h, Multiset.mem_add] at hw
      rcases hw with hw | hw
      · exact hSS (.inl (hL.range _ _ hw))
      · exact hSS (.inr (hR.range _ _ hw))
    · rw [h] at hw; simp at hw

/-- **Distinct tokens** in the graph of a well-formed tree with an injective labelling. -/
theorem distinct_lax {t : WPT} (hw : t.WF) {f : t.Wire → ι} (hf : Function.Injective f) :
    UniqueEnds (lax t f) (Set.range f) := by
  induction t with
  | one p =>
    have tz : ∀ z, endsAt (lax (.one p) f) z =
        if z = p then {(f (), false)} else 0 := by
      intro z
      simp only [lax, endsAt, oneOp]
      split_ifs <;> simp [Graph.support,Graph.point]
    refine ⟨fun z => ?_, fun z z' hzz => ?_, fun z w hw => ?_⟩
    · rw [tz]; split_ifs <;> simp
    · rw [tz, tz]
      split_ifs <;> simp_all
    · rw [tz] at hw
      split_ifs at hw <;> simp_all; exact ⟨(), rfl⟩
  | ax p q a =>
    have hpq : p ≠ q := hw
    have tz : ∀ z, endsAt (lax (.ax p q a) f) z =
        if z = p then {(f (), false)} else if z = q then {(f (), true)} else 0 := by
      intro z
      simp only [lax, endsAt, axOp]
      split_ifs <;> simp [Graph.support,Graph.point]
    refine ⟨fun z => ?_, fun z z' hzz => ?_, fun z w hw => ?_⟩
    · rw [tz]; split_ifs <;> simp
    · rw [tz, tz]
      split_ifs <;> simp_all
    · rw [tz] at hw
      split_ifs at hw <;> simp_all <;> exact ⟨(), rfl⟩
  | un r x t ih =>
    change t.Wire → ι at f
    obtain ⟨wt, hs, hx⟩ := hw
    have D := ih wt hf
    obtain ⟨v,hv⟩ := Option.ne_none_iff_exists'.mp
      (graph_inputs hs (N := lax t f) (fun z => lax_none wt))
    have hvt := support_rule r hv
    have tz : ∀ z, endsAt (lax (.un r x t) f) z =
        if z = x then (r.digits.map (fun d => endsAt (lax t f) (d :: x))).sum
        else if z ∈ r.digits.map (· :: x) then 0 else endsAt (lax t f) z := by
      intro z
      simp only [lax, endsAt, unOp]
      split_ifs <;> simp_all [endsAt]
    -- the inputs are distinct and disjoint from the other addresses
    have hdig : ∀ z, z ∉ r.digits.map (· :: x) → z ≠ x →
        Disjoint ((r.digits.map (fun d => endsAt (lax t f) (d :: x))).sum)
          (endsAt (lax t f) z) := by
      intro z hz hzx
      cases r <;> simp only [URule.digits, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, Multiset.disjoint_add_left] <;>
        simp only [URule.digits, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
          or_false, not_or] at hz
      · exact D.disj _ _ (Ne.symm hz)
      · exact D.disj _ _ (Ne.symm hz)
      · exact ⟨D.disj _ _ (Ne.symm hz.1), D.disj _ _ (Ne.symm hz.2)⟩
      · exact ⟨D.disj _ _ (Ne.symm hz.1), D.disj _ _ (Ne.symm hz.2)⟩
    have hnd : ((r.digits.map (fun d => endsAt (lax t f) (d :: x))).sum).Nodup := by
      cases r <;> simp only [URule.digits, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero]
      · exact D.nodup _
      · exact D.nodup _
      · rw [Multiset.nodup_add]; exact ⟨D.nodup _, D.nodup _, D.disj _ _ (by simp)⟩
      · rw [Multiset.nodup_add]; exact ⟨D.nodup _, D.nodup _, D.disj _ _ (by simp)⟩
    have hmem : ∀ w, w ∈ (r.digits.map (fun d => endsAt (lax t f) (d :: x))).sum →
        w.1 ∈ Set.range f := by
      intro w hw'
      cases r <;> simp only [URule.digits, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, Multiset.mem_add] at hw' <;>
        first | exact D.range _ _ hw' | (rcases hw' with hw' | hw' <;> exact D.range _ _ hw')
    refine ⟨fun z => ?_, fun z z' hzz => ?_, fun z w hw' => ?_⟩
    · rw [tz]; split_ifs
      · exact hnd
      · exact Multiset.nodup_zero
      · exact D.nodup _
    · rw [tz, tz]
      by_cases h1 : z = x
      · subst h1
        simp only [ite_true, Ne.symm hzz, ite_false]
        split_ifs with h3
        · exact (Multiset.zero_disjoint _).symm
        · exact hdig _ h3 (Ne.symm hzz)
      simp only [h1, ite_false]
      by_cases h2 : z' = x
      · subst h2
        simp only [ite_true]
        split_ifs with h3
        · exact Multiset.zero_disjoint _
        · exact (hdig _ h3 h1).symm
      simp only [h2, ite_false]
      split_ifs <;> first
        | exact Multiset.zero_disjoint _
        | exact (Multiset.zero_disjoint _).symm
        | exact D.disj _ _ hzz
    · rw [tz] at hw'
      split_ifs at hw'
      · exact hmem _ hw'
      · simp at hw'
      · exact D.range _ _ hw'
  | and x t₁ t₂ ih₁ ih₂ =>
    obtain ⟨w₁, w₂, h0, h1, hx₁, hx₂, hd⟩ := hw
    have D₁ := ih₁ w₁ (hf.comp Sum.inl_injective)
    have D₂ := ih₂ w₂ (hf.comp Sum.inr_injective)
    have hL0 : lax t₁ (f ∘ Sum.inl) (0 :: x) ≠ none := fun h => h0 ((lax_none w₁).mp h)
    have hR1 : lax t₂ (f ∘ Sum.inr) (1 :: x) ≠ none := fun h => h1 ((lax_none w₂).mp h)
    obtain ⟨v₀, hv₀⟩ := Option.ne_none_iff_exists'.mp hL0
    obtain ⟨v₁, hv₁⟩ := Option.ne_none_iff_exists'.mp hR1
    have hv : andV (Graph.fork true) x (lax t₁ (f ∘ Sum.inl)) (lax t₂ (f ∘ Sum.inr)) =
        some (Graph.fork true v₀ v₁) := by simp [andV, hv₀, hv₁]
    have hdis : ∀ z, lax t₁ (f ∘ Sum.inl) z = none ∨ lax t₂ (f ∘ Sum.inr) z = none :=
      fun z => (hd z).imp (lax_none w₁).mpr (lax_none w₂).mpr
    refine lax_bin D₁ D₂ ?_ ?_ (fun z => if z = x then 0 :: x else z)
      (fun z => if z = x then 1 :: x else z) (fun z => ?_) (fun z z' hzz hz hz' => ?_)
    · rw [Set.disjoint_left]
      rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
      exact Sum.inl_ne_inr (hf hj.symm)
    · rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩) <;> exact ⟨_, rfl⟩
    · by_cases hzx : z = x
      · subst hzx
        left
        simp only [lax, endsAt, andOp_self, hv, Option.map_some, Option.getD_some, ite_true]
        simp [hv₀,hv₁]
      by_cases hz0 : z = 0 :: x
      · subst hz0; right; simp [lax, endsAt]
      by_cases hz1 : z = 1 :: x
      · subst hz1; right; simp [lax, endsAt]
      left
      simp only [hzx, ite_false]
      have : lax (.and x t₁ t₂) f z =
          (lax t₁ (f ∘ Sum.inl) z).or (lax t₂ (f ∘ Sum.inr) z) := by
        simp only [lax]; exact andOp_of_ne _ _ _ hzx hz0 hz1
      rw [show endsAt (lax (.and x t₁ t₂) f) z = endsAt (fun z =>
        (lax t₁ (f ∘ Sum.inl) z).or (lax t₂ (f ∘ Sum.inr) z)) z from by
          simp only [endsAt, this], endsAt_or_disj (hdis z)]
    · have spec : ∀ w, endsAt (lax (.and x t₁ t₂) f) w ≠ 0 → w ≠ 0 :: x ∧ w ≠ 1 :: x := by
        intro w hw'
        constructor <;> rintro rfl <;> exact hw' (by simp [lax, endsAt])
      obtain ⟨a0, a1⟩ := spec z hz
      obtain ⟨b0, b1⟩ := spec z' hz'
      by_cases hzx : z = x
      · subst hzx
        have : z' ≠ z := Ne.symm hzz
        simp only [ite_true, this, ite_false]
        exact ⟨Ne.symm b0, Ne.symm b1⟩
      by_cases hz'x : z' = x
      · subst hz'x
        simp only [hzx, ite_false, ite_true]
        exact ⟨a0, a1⟩
      simp only [hzx, hz'x, ite_false]
      exact ⟨hzz, hzz⟩
  | mix t₁ t₂ ih₁ ih₂ =>
    obtain ⟨w₁, w₂, hd⟩ := hw
    have D₁ := ih₁ w₁ (hf.comp Sum.inl_injective)
    have D₂ := ih₂ w₂ (hf.comp Sum.inr_injective)
    have hdis : ∀ z, lax t₁ (f ∘ Sum.inl) z = none ∨ lax t₂ (f ∘ Sum.inr) z = none :=
      fun z => (hd z).imp (lax_none w₁).mpr (lax_none w₂).mpr
    refine lax_bin D₁ D₂ ?_ ?_ id id (fun z => .inl ?_) (fun z z' hzz _ _ => ⟨hzz, hzz⟩)
    · rw [Set.disjoint_left]
      rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
      exact Sum.inl_ne_inr (hf hj.symm)
    · rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩) <;> exact ⟨_, rfl⟩
    · exact endsAt_or_disj (hdis z)

  | wk x A t ih =>
    change t.Wire → ι at f
    have e : ∀ z, endsAt (lax (.wk x A t) f) z = endsAt (lax t f) z := by
      intro z
      by_cases hz : z = x
      · subst z
        simp [endsAt,lax,addRoot,(lax_none (f := f) hw.1).mpr hw.2]
      simp [endsAt,lax,addRoot,hz]
    have d := ih hw.1 hf
    exact ⟨fun z => (e z).symm ▸ d.nodup z,fun z w ne => by rw [e,e]; exact d.disj _ _ ne,
      fun z w hw => d.range z w (by rwa [← e])⟩

section Routing
variable {t₁ t₂ : WPT}

lemma lax_mix_left (hw : (WPT.mix t₁ t₂).WF) {f : (WPT.mix t₁ t₂).Wire → ι} {z : Addr} (hz : t₁.concl z ≠ none) :
    lax (.mix t₁ t₂) f z = lax t₁ (f ∘ Sum.inl) z := by
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (fun h => hz ((lax_none hw.1).mp h))
  show (lax t₁ (f ∘ Sum.inl) z).or _ = _
  rw [hv]; rfl

lemma lax_mix_right (hw : (WPT.mix t₁ t₂).WF) {f : (WPT.mix t₁ t₂).Wire → ι} {z : Addr}
    (hz : t₂.concl z ≠ none) : lax (.mix t₁ t₂) f z = lax t₂ (f ∘ Sum.inr) z := by
  show (lax t₁ (f ∘ Sum.inl) z).or _ = _
  rw [(lax_none hw.1).mpr ((hw.2.2 z).resolve_right hz)]; rfl

lemma lax_and_left (hw : (WPT.and x t₁ t₂).WF) {f : (WPT.and x t₁ t₂).Wire → ι} {z : Addr}
    (hz : t₁.concl z ≠ none) (h0 : z ≠ 0 :: x) :
    lax (.and x t₁ t₂) f z = lax t₁ (f ∘ Sum.inl) z := by
  obtain ⟨w₁, -, -, h1, hx, -, hd⟩ := hw
  have hzx : z ≠ x := by rintro rfl; exact hz hx
  have hz1 : z ≠ 1 :: x := by rintro rfl; exact ((hd _).resolve_left hz) |> fun h => h1 h
  show andOp x _ _ _ z = _
  rw [andOp_of_ne _ _ _ hzx h0 hz1]
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (fun h => hz ((lax_none w₁).mp h))
  rw [hv]; rfl

lemma lax_and_right (hw : (WPT.and x t₁ t₂).WF) {f : (WPT.and x t₁ t₂).Wire → ι} {z : Addr}
    (hz : t₂.concl z ≠ none) (h1 : z ≠ 1 :: x) :
    lax (.and x t₁ t₂) f z = lax t₂ (f ∘ Sum.inr) z := by
  obtain ⟨w₁, -, h0, -, -, hx, hd⟩ := hw
  have hzx : z ≠ x := by rintro rfl; exact hz hx
  have hz0 : z ≠ 0 :: x := by rintro rfl; exact ((hd _).resolve_right hz) |> fun h => h0 h
  show andOp x _ _ _ z = _
  rw [andOp_of_ne _ _ _ hzx hz0 h1, (lax_none w₁).mpr ((hd z).resolve_right hz)]; rfl


end Routing

lemma has_end_here (h : t.WF) {w : Token ι} (a : w ∈ endsAt (lax t f) z) : t.concl z ≠ none :=
  fun e => Multiset.notMem_zero w (by rwa [endsAt_of_none ((lax_none h).mpr e)] at a)

def WPT.atom : (t : WPT) → t.Wire → Option ℕ
  | .ax _ _ a, _ => some a
  | .one _, _ => none
  | .un _ _ t, w | .wk _ _ t, w => t.atom w
  | .mix p q, w | .and _ p q, w => Sum.elim p.atom q.atom w

/-- No live axiom end can disappear during lax tracing. -/
theorem end_exists (h : t.WF) (f : t.Wire → ι) (i : t.Wire) (b : Bool)
    (live : hasEnd (t.atom i) b) :
    ∃ z, (f i,b) ∈ endsAt (lax t f) z := by
  induction t with
  | one p =>
    change Unit at i
    cases i; cases b
    · exact ⟨p,by simp [lax,oneOp,endsAt,Graph.point,Graph.support]⟩
    · contradiction
  | ax p q a =>
    have ne : q ≠ p := Ne.symm h
    change Unit at i
    cases i; cases b
    · exact ⟨p,by simp [lax,axOp,endsAt,Graph.point,Graph.support]⟩
    · exact ⟨q,by simp [lax,axOp,ne,endsAt,Graph.point,Graph.support]⟩
  | wk x A t ih =>
    obtain ⟨z,hz⟩ := ih h.1 f i live
    have ne : z ≠ x := by rintro rfl; exact has_end_here h.1 hz h.2
    exact ⟨z,by simpa only [lax,addRoot,endsAt,ite_eq_right ne] using! hz⟩
  | un r x t ih =>
    obtain ⟨z,hz⟩ := ih h.1 f i live
    by_cases hi : z ∈ Inputs r x
    · obtain ⟨v,hv⟩ := Option.ne_none_iff_exists'.mp
        (graph_inputs h.2.1 (N := lax t f) (fun z => lax_none h.1))
      refine ⟨x,?_⟩
      have hx : lax (.un r x t) f x = some v := (unOp_self _ _).trans hv
      rw [endsAt_of_some hx,support_rule r hv]
      obtain ⟨d,hd,rfl⟩ := mem_inputs.mp hi
      cases r <;> simp [URule.digits] at hd ⊢ <;> rcases hd with rfl | rfl <;> simp [hz]
    have ne : z ≠ x := by rintro rfl; exact has_end_here h.1 hz h.2.2
    exact ⟨z,by simpa only [lax,endsAt,unOp_of_ne _ _ ne hi] using! hz⟩
  | mix p q ip iq =>
    change p.Wire ⊕ q.Wire at i
    cases i with
    | inl i =>
      obtain ⟨z,hz⟩ := ip h.1 (f ∘ Sum.inl) i live
      exact ⟨z,by simpa only [endsAt,lax_mix_left h (has_end_here h.1 hz)] using! hz⟩
    | inr i =>
      obtain ⟨z,hz⟩ := iq h.2.1 (f ∘ Sum.inr) i live
      exact ⟨z,by simpa only [endsAt,lax_mix_right h (has_end_here h.2.1 hz)] using! hz⟩
  | and x p q ip iq =>
    obtain ⟨hp,hq,h0,h1,_⟩ := id h
    have h₀ : lax p (f ∘ Sum.inl) (0 :: x) ≠ none := fun e => h0 ((lax_none hp).mp e)
    have h₁ : lax q (f ∘ Sum.inr) (1 :: x) ≠ none := fun e => h1 ((lax_none hq).mp e)
    obtain ⟨_,l⟩ := Option.ne_none_iff_exists'.mp h₀
    obtain ⟨_,r⟩ := Option.ne_none_iff_exists'.mp h₁
    have e : endsAt (lax (.and x p q) f) x = endsAt (lax p (f ∘ Sum.inl)) (0 :: x) +
        endsAt (lax q (f ∘ Sum.inr)) (1 :: x) := by simp [endsAt,lax,andV,l,r]
    change p.Wire ⊕ q.Wire at i
    cases i with
    | inl i =>
      obtain ⟨z,hz⟩ := ip hp (f ∘ Sum.inl) i live
      by_cases n : z = 0 :: x
      · subst z; exact ⟨x,by rw [e]; exact Multiset.mem_add.mpr (.inl hz)⟩
      exact ⟨z,by simpa only [endsAt,lax_and_left h (has_end_here hp hz) n] using! hz⟩
    | inr i =>
      obtain ⟨z,hz⟩ := iq hq (f ∘ Sum.inr) i live
      by_cases n : z = 1 :: x
      · subst z; exact ⟨x,by rw [e]; exact Multiset.mem_add.mpr (.inr hz)⟩
      exact ⟨z,by simpa only [endsAt,lax_and_right h (has_end_here hq hz) n] using! hz⟩

end PWS.LKStar.Units.Structural.Weak
