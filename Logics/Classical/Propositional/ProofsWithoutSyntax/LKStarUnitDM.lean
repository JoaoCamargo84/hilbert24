import ProofsWithoutSyntax.LKStarUnitDWAnnals

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Weak.Marked

-- Contraction of constants is a local choice of calculus.
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [pol : Policy]

open PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm

variable {ι κ : Type}

open PWS.LKStar.Graph

/-! # Marked LK*W

The extra nullary proof has no wires. A mark has a live address and
does not change the conclusion. Its effect on admissibility is recorded
separately from the ordinary lax drawing. -/

/-- Proof trees with principal addresses. `ax p q a` proves `a` at `p` and `¬a` at `q`. -/
inductive MPT where
  | one (p : Addr)
  | ax (pos neg : Addr) (a : ℕ)
  | un (r : URule) (x : Addr) (t : MPT)
  | and (x : Addr) (l r : MPT)
  | mix (l r : MPT)
  | wk (x : Addr) (A : Formula) (t : MPT)
  | star
  | mark (x : Addr) (t : MPT)

def MPT.concl : MPT → ASeq
  | .one p => oneOp p top
  | .ax p q a => axOp p q (lit a false) (lit a true)
  | .un r x t => unOp r x (r.seq x t.concl) t.concl
  | .and x t₁ t₂ => andOp x (andSeq x t₁.concl t₂.concl) t₁.concl t₂.concl
  | .wk x A t => addRoot x A t.concl
  | .mix t₁ t₂ => mixOp t₁.concl t₂.concl
  | .star => fun _ => none
  | .mark _ t => t.concl

/-- Well-formedness: inputs present, new addresses fresh, binary contexts disjoint. -/
def MPT.WF : MPT → Prop
  | .one _ => True
  | .ax p q _ => p ≠ q
  | .un r x t => t.WF ∧ r.seq x t.concl ≠ none ∧ t.concl x = none
  | .and x t₁ t₂ => t₁.WF ∧ t₂.WF ∧ t₁.concl (0 :: x) ≠ none ∧ t₂.concl (1 :: x) ≠ none ∧
      t₁.concl x = none ∧ t₂.concl x = none ∧ Disj t₁.concl t₂.concl
  | .mix t₁ t₂ => t₁.WF ∧ t₂.WF ∧ Disj t₁.concl t₂.concl
  | .wk x _ t => t.WF ∧ t.concl x = none
  | .star => True
  | .mark x t => t.WF ∧ t.concl x ≠ none

/-- A derivation of `Γ`: a well-formed tree with conclusion `Γ`, whose addresses are pairwise
incomparable. Incomparability then holds at every node (`MGood.un` etc.). -/
def MProves (t : MPT) (Γ : ASeq) : Prop := t.WF ∧ t.concl = Γ ∧ Incomp Γ

/-- Well-formed with incomparable conclusion. -/
def MGood (t : MPT) : Prop := t.WF ∧ Incomp t.concl
/-- One wire per axiom, tagged by the premise of origin at binary rules. -/
def MPT.Wire : MPT → Type
  | .one _ => Unit
  | .ax .. => Unit
  | .un _ _ t => t.Wire
  | .and _ t₁ t₂ => t₁.Wire ⊕ t₂.Wire
  | .mix t₁ t₂ => t₁.Wire ⊕ t₂.Wire
  | .wk _ _ t => t.Wire
  | .star => Empty
  | .mark _ t => t.Wire

lemma MGood.un {r : URule} {x : Addr} {t : MPT} (h : MGood (.un r x t)) : MGood t :=
  ⟨h.1.1, incomp_of_unOp h.2 h.1.2.1 h.1.2.2⟩

lemma andSeq_live {x : Addr} {t₁ t₂ : MPT} (h₁ : t₁.concl (0 :: x) ≠ none)
    (h₂ : t₂.concl (1 :: x) ≠ none) : andSeq x t₁.concl t₂.concl ≠ none := by
  unfold andSeq andV
  cases e₁ : t₁.concl (0 :: x) <;> cases e₂ : t₂.concl (1 :: x) <;> simp_all

lemma MGood.and {x : Addr} {t₁ t₂ : MPT} (h : MGood (.and x t₁ t₂)) : MGood t₁ ∧ MGood t₂ := by
  obtain ⟨⟨w₁, w₂, h₀, h₁, hx₁, hx₂, hd⟩, hi⟩ := h
  have := incomp_of_andOp hi (andSeq_live h₀ h₁) h₀ h₁ hx₁ hx₂ hd
  exact ⟨⟨w₁, this.1⟩, ⟨w₂, this.2⟩⟩

lemma MGood.mix {t₁ t₂ : MPT} (h : MGood (.mix t₁ t₂)) : MGood t₁ ∧ MGood t₂ := by
  have := incomp_of_mixOp h.2
  exact ⟨⟨h.1.1, this.1⟩, ⟨h.1.2.1, this.2⟩⟩
lemma MGood.wk {x : Addr} {A : Formula} {t : MPT} (h : MGood (.wk x A t)) : MGood t := by
  refine ⟨h.1.1,?_⟩
  have lift (z : Addr) (e : t.concl z ≠ none) : (MPT.wk x A t).concl z ≠ none := by
    by_cases eq : z = x <;> simp [MPT.concl, addRoot, eq,e]
  exact fun y z a b => h.2 y z (lift y a) (lift z b)

variable {x : Addr} {t : MPT} {Γ : ASeq}

lemma MGood.mark (h : MGood (.mark x t)) : MGood t := ⟨h.1.1,h.2⟩
lemma MProves.good (h : MProves t Γ) : MGood t := ⟨h.1,by rw [h.2.1]; exact h.2.2⟩

/-- Every address created in a tree: axiom ends and rule outputs. These are exactly the
addresses of the sequents of the derivation. -/
def MPT.Occurs : MPT → Addr → Prop
  | .one p, z => z = p
  | .ax p q _, z => z = p ∨ z = q
  | .un _ x t, z => z = x ∨ t.Occurs z
  | .and x t₁ t₂, z => z = x ∨ t₁.Occurs z ∨ t₂.Occurs z
  | .mix t₁ t₂, z => t₁.Occurs z ∨ t₂.Occurs z
  | .wk x _ t, z => z = x ∨ t.Occurs z
  | .star, _ => False
  | .mark _ t,z => t.Occurs z

/-- The principal addresses of the unary rules and conjunctions of a tree. -/
def MPT.Principals : MPT → Addr → Prop
  | .one _, _ => False
  | .ax .., _ => False
  | .un _ x t, z => z = x ∨ t.Principals z
  | .and x t₁ t₂, z => z = x ∨ t₁.Principals z ∨ t₂.Principals z
  | .mix t₁ t₂, z => t₁.Principals z ∨ t₂.Principals z
  | .wk _ _ t, z => t.Principals z
  | .star, _ => False
  | .mark _ t,z => t.Principals z

lemma MPT.occurs_of_principals {t : MPT} {z : Addr} (h : t.Principals z) : t.Occurs z := by
  induction t with
  | one | ax => exact h.elim
  | un r x t ih => exact h.imp id ih
  | and x t₁ t₂ ih₁ ih₂ => exact h.imp id (Or.imp ih₁ ih₂)
  | mix t₁ t₂ ih₁ ih₂ => exact h.imp ih₁ ih₂
  | wk _ _ _ ih => exact .inr (ih h)
  | star => cases h
  | mark _ _ ih => exact ih h

lemma wconcl_un_ne_none_of {r : URule} {x z : Addr} {t : MPT} (h : t.concl z ≠ none)
    (hz : z ∉ r.digits.map (· :: x)) (hx : t.concl x = none) : (MPT.un r x t).concl z ≠ none := by
  have : z ≠ x := fun e => h (e ▸ hx)
  simpa [MPT.concl, unOp, this, hz] using h

/-- Every created address lies below some occurrence of the conclusion. -/
lemma MPT.exists_root {t : MPT} (hw : t.WF) {z : Addr} (hz : t.Occurs z) :
    ∃ y, t.concl y ≠ none ∧ y <:+ z := by
  induction t generalizing z with
  | one p =>
    obtain rfl := hz
    exact ⟨_, by simp [MPT.concl,oneOp], List.suffix_refl _⟩
  | ax p q a =>
    rcases hz with rfl | rfl
    · exact ⟨z, by simp [MPT.concl, axOp], List.suffix_refl _⟩
    · refine ⟨z, ?_, List.suffix_refl _⟩
      by_cases h : z = p <;> simp [MPT.concl, axOp, h]
  | un r x t ih =>
    obtain ⟨wt, hs, hx⟩ := hw
    have hxx : (MPT.un r x t).concl x ≠ none := by simpa [MPT.concl, unOp] using hs
    rcases hz with rfl | hz
    · exact ⟨z, hxx, List.suffix_refl _⟩
    obtain ⟨y, hy, hyz⟩ := ih wt hz
    by_cases hin : y ∈ r.digits.map (· :: x)
    · obtain ⟨d, -, rfl⟩ := mem_inputs.mp hin
      exact ⟨x, hxx, suffix_of_cons_suffix hyz⟩
    · exact ⟨y, wconcl_un_ne_none_of hy hin hx, hyz⟩
  | and x t₁ t₂ ih₁ ih₂ =>
    obtain ⟨w₁, w₂, h₀, h₁, hx₁, hx₂, hd⟩ := hw
    have hxx : (MPT.and x t₁ t₂).concl x ≠ none := by
      simpa [MPT.concl, andOp] using andSeq_live h₀ h₁
    have lift : ∀ y, (t₁.concl y ≠ none ∨ t₂.concl y ≠ none) → y <:+ z →
        ∃ y, (MPT.and x t₁ t₂).concl y ≠ none ∧ y <:+ z := by
      intro y hy hyz
      by_cases h0 : y = 0 :: x
      · exact ⟨x, hxx, suffix_of_cons_suffix (h0 ▸ hyz)⟩
      by_cases h1 : y = 1 :: x
      · exact ⟨x, hxx, suffix_of_cons_suffix (h1 ▸ hyz)⟩
      have hyx : y ≠ x := by rintro rfl; simp_all
      refine ⟨y, ?_, hyz⟩
      simp only [MPT.concl, andOp, hyx, h0, h1, ite_false, ne_eq,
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
    have lift : ∀ y, (t₁.concl y ≠ none ∨ t₂.concl y ≠ none) → (MPT.mix t₁ t₂).concl y ≠ none := by
      intro y hy
      simp only [MPT.concl, mixOp, ne_eq, Option.or_eq_none_iff, not_and]
      rcases hy with hy | hy
      · exact fun e => absurd e hy
      · exact fun _ => hy
    rcases hz with hz | hz
    · obtain ⟨y, hy, hyz⟩ := ih₁ w₁ hz; exact ⟨y, lift y (.inl hy), hyz⟩
    · obtain ⟨y, hy, hyz⟩ := ih₂ w₂ hz; exact ⟨y, lift y (.inr hy), hyz⟩
  | wk x A t ih =>
    rcases hz with rfl | hz
    · exact ⟨z,by simp [MPT.concl,addRoot],List.suffix_refl _⟩
    obtain ⟨w,hw,hwz⟩ := ih hw.1 hz
    exact ⟨w,by by_cases eq : w = x <;> simp [MPT.concl,addRoot,eq,hw],hwz⟩

  | star => cases hz
  | mark _ _ ih => exact ih hw.1 hz

/-- **Fact (A).** In a derivation with incomparable conclusion, every address of every
sequent has exactly one root: an occurrence of the conclusion above or at it. -/
theorem wexists_unique_root {t : MPT} {Γ : ASeq} (h : MProves t Γ) {z : Addr} (hz : t.Occurs z) :
    ∃! y, Γ y ≠ none ∧ y <:+ z := by
  obtain ⟨hw, rfl, hi⟩ := h
  obtain ⟨y, hy, hyz⟩ := MPT.exists_root hw hz
  refine ⟨y, ⟨hy, hyz⟩, fun y' ⟨hy', hyz'⟩ => ?_⟩
  rcases List.suffix_or_suffix_of_suffix hyz' hyz with h' | h'
  · exact hi y' y hy' hy h'
  · exact (hi y y' hy hy' h').symm

/-- An address created in a good tree that lies above an occurrence of its conclusion is
that occurrence. -/
lemma MGood.eq_of_occurs {t : MPT} (h : MGood t) {w y : Addr} (hw : t.concl w ≠ none)
    (hy : t.Occurs y) (hyw : y <:+ w) : y = w := by
  obtain ⟨c, hc, hcy⟩ := MPT.exists_root h.1 hy
  have := h.2 c w hc hw (hcy.trans hyw)
  subst this
  exact suffix_antisymm hyw hcy

/-- No rule of the premise of a contraction at `x` acts at or above `x`. -/
lemma MGood.not_principal_above {r : URule} {x : Addr} {t : MPT} (h : MGood (.un r x t))
    {d : ℕ} (hd : d ∈ r.digits) {y : Addr} (hy : t.Principals y) : ¬ y <:+ x := by
  intro hyx
  have hg := h.un
  have hin : t.concl (d :: x) ≠ none := by
    obtain ⟨-, hs, -⟩ := h.1
    revert hs
    cases r <;> simp only [URule.digits, List.mem_cons, List.not_mem_nil, or_false] at hd <;>
      rcases hd with rfl | rfl <;> simp only [URule.seq] <;> intro hs e <;> simp [e] at hs
  have := hg.eq_of_occurs hin (MPT.occurs_of_principals hy) (hyx.trans (List.suffix_cons d x))
  subst this
  exact not_cons_suffix_self d x hyx
/-- Below an occurrence of a good conclusion there is nothing. -/
lemma MGood.child_none {t : MPT} (h : MGood t) {y : Addr} (hy : t.concl y ≠ none) (d : ℕ) :
    t.concl (d :: y) = none :=
  h.2.eq_none_below hy (List.suffix_cons d y) (cons_ne_self d y)

lemma MGood.un_seq {r : URule} {x : Addr} {t : MPT} (h : MGood (.un r x t)) :
    (MPT.un r x t).concl x ≠ none := by
  simpa [MPT.concl] using h.1.2.1

lemma MGood.and_self {x : Addr} {t₁ t₂ : MPT} (h : MGood (.and x t₁ t₂)) :
    (MPT.and x t₁ t₂).concl x ≠ none := by
  simpa [MPT.concl] using andSeq_live h.1.2.2.1 h.1.2.2.2.1

/-- Label each wire. Weakening creates a slot containing the empty graph. -/
def lax : (t : MPT) → (t.Wire → ι) → Addr → Option (Graph ι)
  | .one p, f => oneOp p (Graph.point (f ()) false)
  | .ax p q _, f => axOp p q (Graph.point (f ()) false) (Graph.point (f ()) true)
  | .un r x t, f => unOp r x (r.graph x (lax t f)) (lax t f)
  | .and x t₁ t₂, f => andOp x (andV (Graph.fork true) x (lax t₁ (f ∘ Sum.inl))
      (lax t₂ (f ∘ Sum.inr))) (lax t₁ (f ∘ Sum.inl)) (lax t₂ (f ∘ Sum.inr))
  | .mix t₁ t₂, f => mixOp (lax t₁ (f ∘ Sum.inl)) (lax t₂ (f ∘ Sum.inr))
  | .wk x _ t, f => addRoot x .empty (lax t f)
  | .star, _ => fun _ => none
  | .mark _ t, f => lax t f

def Ilax (t : MPT) := lax t id
variable {t p q : MPT} {x y z : Addr} {r : URule} {A B : Formula} {f : t.Wire → ι}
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
  | one => simp only [lax,MPT.concl,oneOp]; split_ifs <;> simp
  | ax => simp only [lax,MPT.concl,axOp]; split_ifs <;> simp
  | wk x A t ih =>
    change t.Wire → ι at f
    simp only [lax,MPT.concl,addRoot]; split_ifs
    · simp
    · exact ih h.1
  | un r x t ih =>
    change t.Wire → ι at f
    have hg := graph_inputs h.2.1 (N := lax t f) (fun z => ih h.1)
    simp only [lax,MPT.concl,unOp]; split_ifs <;> simp [hg,h.2.1,ih h.1]
  | mix p q ip iq =>
    simp [lax, MPT.concl,mixOp,Option.or_eq_none_iff,ip h.1,iq h.2.1]
  | and x p q ip iq =>
    obtain ⟨hp,hq,h0,h1,_⟩ := h
    have h₀ : lax p (f ∘ Sum.inl) (0 :: x) ≠ none := fun e => h0 ((ip hp).mp e)
    have h₁ : lax q (f ∘ Sum.inr) (1 :: x) ≠ none := fun e => h1 ((iq hq).mp e)
    obtain ⟨_,l⟩ := Option.ne_none_iff_exists'.mp h₀
    obtain ⟨_,r⟩ := Option.ne_none_iff_exists'.mp h₁
    simp only [lax,MPT.concl,andOp]; split_ifs
    · simp [andSeq_live h0 h1,andV,l,r]
    all_goals simp [Option.or_eq_none_iff,ip hp,iq hq]
  | star => simp [lax,MPT.concl]
  | mark _ _ ih => exact ih h.1
/-- **Distinct tokens** in the graph of a well-formed tree with an injective labelling. -/
theorem distinct_lax {t : MPT} (hw : t.WF) {f : t.Wire → ι} (hf : Function.Injective f) :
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
  | star =>
    constructor
    · intro z; exact Multiset.nodup_zero
    · intro z w _; simp [lax,endsAt]
    · intro z w; simp [lax,endsAt]
  | mark _ _ ih => exact ih hw.1 hf

section Routing
variable {t₁ t₂ : MPT}

lemma lax_mix_left (hw : (MPT.mix t₁ t₂).WF) {f : (MPT.mix t₁ t₂).Wire → ι} {z : Addr} (hz : t₁.concl z ≠ none) :
    lax (.mix t₁ t₂) f z = lax t₁ (f ∘ Sum.inl) z := by
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (fun h => hz ((lax_none hw.1).mp h))
  show (lax t₁ (f ∘ Sum.inl) z).or _ = _
  rw [hv]; rfl

lemma lax_mix_right (hw : (MPT.mix t₁ t₂).WF) {f : (MPT.mix t₁ t₂).Wire → ι} {z : Addr}
    (hz : t₂.concl z ≠ none) : lax (.mix t₁ t₂) f z = lax t₂ (f ∘ Sum.inr) z := by
  show (lax t₁ (f ∘ Sum.inl) z).or _ = _
  rw [(lax_none hw.1).mpr ((hw.2.2 z).resolve_right hz)]; rfl

lemma lax_and_left (hw : (MPT.and x t₁ t₂).WF) {f : (MPT.and x t₁ t₂).Wire → ι} {z : Addr}
    (hz : t₁.concl z ≠ none) (h0 : z ≠ 0 :: x) :
    lax (.and x t₁ t₂) f z = lax t₁ (f ∘ Sum.inl) z := by
  obtain ⟨w₁, -, -, h1, hx, -, hd⟩ := hw
  have hzx : z ≠ x := by rintro rfl; exact hz hx
  have hz1 : z ≠ 1 :: x := by rintro rfl; exact ((hd _).resolve_left hz) |> fun h => h1 h
  show andOp x _ _ _ z = _
  rw [andOp_of_ne _ _ _ hzx h0 hz1]
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (fun h => hz ((lax_none w₁).mp h))
  rw [hv]; rfl

lemma lax_and_right (hw : (MPT.and x t₁ t₂).WF) {f : (MPT.and x t₁ t₂).Wire → ι} {z : Addr}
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

/-- Proof contexts, including weakening and both sides of each binary rule. -/
inductive Context where
  | hole
  | wk (x : Addr) (A : Formula) (C : Context)
  | un (r : URule) (x : Addr) (C : Context)
  | andL (x : Addr) (C : Context) (q : MPT)
  | andR (x : Addr) (p : MPT) (C : Context)
  | mixL (C : Context) (q : MPT)
  | mixR (p : MPT) (C : Context)
  | mark (x : Addr) (C : Context)


def Context.plug : Context → MPT → MPT
  | .hole,t => t
  | .wk x A C,t => .wk x A (C.plug t)
  | .un r x C,t => .un r x (C.plug t)
  | .andL x C q,t => .and x (C.plug t) q
  | .andR x p C,t => .and x p (C.plug t)
  | .mixL C q,t => .mix (C.plug t) q
  | .mixR p C,t => .mix p (C.plug t)
  | .mark x C,t => .mark x (C.plug t)

lemma Context.good {C : Context} (h : MGood (C.plug p)) : MGood p := by
  induction C with
  | hole => exact h
  | wk _ _ _ ih => exact ih h.wk
  | un _ _ _ ih => exact ih h.un
  | andL _ _ _ ih => exact ih h.and.1
  | andR _ _ _ ih => exact ih h.and.2
  | mixL _ _ ih => exact ih h.mix.1
  | mixR _ _ ih => exact ih h.mix.2
  | mark _ _ ih => exact ih h.mark

/-- Atomic wires are unchanged by embedding ordinary derivations. -/
def embed : WPT → MPT
  | .one x => .one x
  | .ax x y n => .ax x y n
  | .un r x p => .un r x (embed p)
  | .and x p q => .and x (embed p) (embed q)
  | .mix p q => .mix (embed p) (embed q)
  | .wk x A p => .wk x A (embed p)

def embWire : (t : WPT) → (embed t).Wire ≃ t.Wire
  | .one _ | .ax .. => Equiv.refl _
  | .un _ _ p | .wk _ _ p => embWire p
  | .and _ p q | .mix p q => Equiv.sumCongr (embWire p) (embWire q)

@[simp] lemma embed_concl (p : WPT) : (embed p).concl = p.concl := by
  induction p <;> simp [embed,MPT.concl,WPT.concl, *]

@[simp] lemma embed_wf (p : WPT) : (embed p).WF ↔ p.WF := by
  induction p <;> simp [embed,MPT.WF,WPT.WF, *]

@[simp] lemma embed_good (p : WPT) : MGood (embed p) ↔ WGood p := by simp [MGood,WGood]

lemma embed_proves {p : WPT} : MProves (embed p) Γ ↔ WProves p Γ := by simp [MProves,WProves]

lemma embed_lax (p : WPT) (j : p.Wire → ι) :
    lax (embed p) (j ∘ embWire p) = Weak.lax p j := by
  induction p with
  | one | ax => rfl
  | un r x u ih => exact congrArg (fun m => unOp r x (r.graph x m) m) (ih j)
  | wk x A u ih => exact congrArg (addRoot x empty) (ih j)
  | and x u v l r =>
    exact congrArg₂ (fun m n => andOp x (andV (fork true) x m n) m n)
      (l (j ∘ Sum.inl)) (r (j ∘ Sum.inr))
  | mix u v l r => exact congrArg₂ mixOp (l (j ∘ Sum.inl)) (r (j ∘ Sum.inr))

/-- A signed token is forced exactly when its trace crosses a mark.
The two ends of the same wire need not cross the same marks. -/
def forced : (t : MPT) → (t.Wire → ι) → Set (Token ι)
  | .star, _ | .one _, _ | .ax .., _ => ∅
  | .wk _ _ p, f | .un _ _ p, f => forced p f
  | .and _ p q, f | .mix p q, f => forced p (f ∘ Sum.inl) ∪ forced q (f ∘ Sum.inr)
  | .mark x p, f => forced p f ∪ {u | u ∈ endsAt (lax p f) x}

def F (t : MPT) := forced t id

lemma forced_embed (t : WPT) (j : (embed t).Wire → ι) : forced (embed t) j = ∅ := by
  induction t with
  | one | ax => rfl
  | wk _ _ _ ih | un _ _ _ ih => exact ih j
  | mix _ _ i l | and _ _ _ i l =>
    exact (congrArg₂ (fun a b : Set (Token ι) => a ∪ b) (i (j ∘ Sum.inl)) (l (j ∘ Sum.inr))).trans
      (Set.empty_union _)

end PWS.LKStar.Units.Structural.Weak.Marked
end

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Weak.Marked

-- Contraction of constants is a local choice of calculus.
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [pol : Policy]

open PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm

variable {ι κ : Type}

open PWS.LKStar.Graph

variable {Γ Δ : ASeq} {N M : Drawing ι} {S : Set Addr} {K J : Set ι}
  {t p q : MPT} {x y z : Addr} {A B : Formula} {r : URule} {f : t.Wire → ι}
  {g k : Graph ι} {name : ι → Option ℕ}

variable {D E : Set (Token ι)}

def Clear (D : Set (Token ι)) (K : Set ι) := ∀ ⦃u⦄, u ∈ D → u.1 ∉ K

def Eligible (Γ : ASeq) (N : Drawing ι) (D : Set (Token ι)) (K : Set ι) :=
  Allowed Γ N ∅ K ∧ Clear D K

def pool (Γ : ASeq) (N : Drawing ι) (D : Set (Token ι)) : Set ι :=
  {i | ∃ K, Eligible Γ N D K ∧ i ∈ K}

theorem pool_valid (Γ : ASeq) (N : Drawing ι) (D : Set (Token ι)) :
    Eligible Γ N D (pool Γ N D) := by
  refine ⟨allowed_union (U := {K | Eligible Γ N D K}) (fun _ h => h.1), ?_⟩
  rintro u d ⟨K,h,i⟩
  exact h.2 d i

theorem Eligible.subset_pool (h : Eligible Γ N D K) : K ⊆ pool Γ N D :=
  fun _ i => ⟨K,h,i⟩

theorem pool_greatest (Γ : ASeq) (N : Drawing ι) (D : Set (Token ι)) :
    IsGreatest {K | Eligible Γ N D K} (pool Γ N D) :=
  ⟨pool_valid _ _ _, fun _ h => Eligible.subset_pool h⟩

def harvest (Γ : ASeq) (N : Drawing ι) (D : Set (Token ι)) := cut N (pool Γ N D)
def sem (t : MPT) (f : t.Wire → ι) := harvest t.concl (lax t f) (forced t f)

def markedCP (t : MPT) := sem t id

theorem sem_embed (p : WPT) (j : p.Wire → ι) :
    sem (embed p) (j ∘ embWire p) = collected p j ∅ := by
  simp [sem,harvest,embed_concl,embed_lax,forced_embed,pool,Eligible,Clear,Hub,collected]

theorem ordinaryCP (p : WPT) : sem (embed p) (embWire p) = Weak.CP p := sem_embed p id

def marks : List Addr → MPT → MPT
  | [], p => p
  | x :: l, p => .mark x (marks l p)

def markWire : (l : List Addr) → (t : MPT) → (marks l t).Wire ≃ t.Wire
  | [], _ => Equiv.refl _
  | _ :: l, p => markWire l p

@[simp] lemma marks_concl (l : List Addr) (t : MPT) : (marks l t).concl = t.concl := by
  induction l <;> simp [marks,MPT.concl, *]

@[simp] lemma marks_wf (l : List Addr) (t : MPT) :
    (marks l t).WF ↔ t.WF ∧ ∀ x ∈ l, t.concl x ≠ none := by
  induction l <;> simp [marks,MPT.WF, *,and_left_comm,and_comm]

lemma lax_marks (l : List Addr) (t : MPT) (f : t.Wire → ι) :
    lax (marks l t) (f ∘ markWire l t) = lax t f := by
  induction l with
  | nil => rfl
  | cons _ _ ih => exact ih

def passing (N : Drawing ι) (S : Set Addr) : Set (Token ι) :=
  {u | ∃ z ∈ S, u ∈ endsAt N z}

lemma forced_marks (l : List Addr) (t : MPT) (f : t.Wire → ι) :
    forced (marks l t) (f ∘ markWire l t) = forced t f ∪ passing (lax t f) {z | z ∈ l} := by
  induction l with
  | nil => simp [marks,markWire,passing]; rfl
  | cons x l ih =>
    change forced (marks l t) (f ∘ markWire l t) ∪ {u | u ∈ endsAt (lax (marks l t)
      (f ∘ markWire l t)) x} = _
    rw [ih,lax_marks]
    ext u
    simp [passing]
    grind

/-- Enumerate just the live roots of an arbitrary forced set. -/
def select (p : WPT) (S : Set Addr) : List Addr :=
  ((candidates p).filter fun z => z ∈ S ∧ p.concl z ≠ none).toList

@[simp] lemma mem_select (p : WPT) (S : Set Addr) (z : Addr) :
    z ∈ select p S ↔ z ∈ S ∧ p.concl z ≠ none := by
  simp only [select,Finset.mem_toList,Finset.mem_filter]
  exact ⟨And.right,fun h => ⟨covered h.2,h⟩⟩

lemma select_good {p : WPT} (h : WGood p) (S : Set Addr) : MGood (marks (select p S) (embed p)) := by
  simpa [MGood] using (show p.WF ∧ Incomp p.concl from h)

lemma eligible_passing {p : WPT} (h : p.WF) (j : p.Wire → ι) {l : List Addr}
    (hl : ∀ z, p.concl z ≠ none → (z ∈ l ↔ z ∈ S)) :
    Eligible p.concl (Weak.lax p j) (passing (Weak.lax p j) {z | z ∈ l}) K ↔
    Allowed p.concl (Weak.lax p j) S K := by
  constructor
  · rintro ⟨a,d⟩ z A g hz
    refine ⟨(a hz).1,?_⟩
    rintro ⟨u,m⟩ s
    obtain ⟨w,i⟩ := keep_token.mp m
    exact d (u := u) ⟨z,(hl z hz.live).mpr s,by simpa [endsAt,hz.2] using w⟩ i
  · intro a
    refine ⟨fun _ _ _ e => ⟨(a e).1,by simp⟩,?_⟩
    rintro u ⟨z,m,w⟩ i
    have n := Weak.has_end_here h w
    obtain ⟨A,g,e⟩ := Weak.slot_of h j n
    exact (a e).2 ⟨u,keep_token.mpr ⟨by simpa [endsAt,e.2] using w,i⟩⟩ ((hl z n).mp m)

theorem sem_marks {p : WPT} (h : p.WF) (j : p.Wire → ι) {l : List Addr}
    (hl : ∀ z, p.concl z ≠ none → (z ∈ l ↔ z ∈ S)) :
    sem (marks l (embed p)) ((j ∘ embWire p) ∘ markWire l (embed p)) = collected p j S := by
  unfold sem harvest collected
  rw [marks_concl,forced_marks,forced_embed,Set.empty_union,lax_marks,embed_lax,embed_concl]
  simp only [pool,Hub,eligible_passing h j hl]

theorem conclusion_marks {p : WPT} (h : WGood p) (S : Set Addr) :
    sem (marks (select p S) (embed p)) (embWire p ∘ markWire (select p S) (embed p)) =
      cut (Weak.Ilax p) (Hub p.concl (Weak.Ilax p) S) :=
  sem_marks h.1 id (fun z hz => by simp [hz])

end PWS.LKStar.Units.Structural.Weak.Marked
end
