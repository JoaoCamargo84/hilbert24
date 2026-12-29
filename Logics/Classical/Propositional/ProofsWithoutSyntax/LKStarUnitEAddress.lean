import ProofsWithoutSyntax.LKStarUnitDFExcEq

/-! # Transport of a unit proof along a map on its roots

Every address above a root is moved with that root and nothing else
changes. For incomparable images the transported proof is well formed,
has the renamed conclusion and the same lax drawing, the singletons of the
truth axioms included. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Weak.Full

open PWS.LKStar.Units PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm
open PWS.LKStar.Graph

variable {ι κ : Type} {p q t u v w : FPT} {x y z : Addr} {A B : Formula} {r : URule}

/-- Each leaf of an identity has an unsigned or negative end. A truth
leaf has it on the side where the constant is truth. -/
lemma id_end (A : Formula) (f : Leaf A → ι) (i : Leaf A) :
    (f i,false) ∈ (idPos A f).support ∨ (f i,false) ∈ (idNeg A f).support := by
  induction A with
  | top => exact .inl (by simp [idPos,support,point]; rfl)
  | bot => exact .inr (by simp [idNeg,support,point]; rfl)
  | lit a b =>
    cases b
    · exact .inl (by simp [idPos,support,point]; rfl)
    · exact .inr (by simp [idNeg,support,point]; rfl)
  | conj A B l r | disj A B l r =>
    simp only [idPos,idNeg,support_fork,Multiset.mem_add]
    cases i with
    | inl i => exact (l (f ∘ Sum.inl) i).imp .inl .inl
    | inr i => exact (r (f ∘ Sum.inr) i).imp .inr .inr

/-- Every wire, singletons included, keeps an end during lax tracing. -/
theorem end_exists (h : t.WF) (f : t.Wire → ι) (i : t.Wire) :
    ∃ z, (f i,false) ∈ endsAt (lax t f) z := by
  induction t with
  | one p =>
    change Unit at i
    cases i
    exact ⟨p,by simp [lax,oneOp,endsAt,Graph.point,Graph.support]⟩
  | ax p q a =>
    change Unit at i
    cases i
    exact ⟨p,by simp [lax,axOp,endsAt,Graph.point,Graph.support]⟩
  | ident p q A =>
    change Leaf A at i
    change Leaf A → ι at f
    have ne : q ≠ p := Ne.symm h.2
    rcases id_end A f i with m|m
    · refine ⟨p, ?_⟩
      simpa only [lax, axOp, endsAt, ite_true, Option.map_some, Option.getD_some] using m
    · refine ⟨q, ?_⟩
      simpa only [lax, axOp, endsAt, ne, ite_false, ite_true, Option.map_some,
        Option.getD_some] using m
  | wk x A t ih =>
    obtain ⟨z,hz⟩ := ih h.1 f i
    have ne : z ≠ x := by rintro rfl; exact has_end_here h.1 hz h.2
    exact ⟨z,by simpa only [lax,addRoot,endsAt,ite_eq_right ne] using! hz⟩
  | un r x t ih =>
    obtain ⟨z,hz⟩ := ih h.1 f i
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
      obtain ⟨z,hz⟩ := ip h.1 (f ∘ Sum.inl) i
      exact ⟨z,by simpa only [endsAt,lax_mix_left h (has_end_here h.1 hz)] using! hz⟩
    | inr i =>
      obtain ⟨z,hz⟩ := iq h.2.1 (f ∘ Sum.inr) i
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
      obtain ⟨z,hz⟩ := ip hp (f ∘ Sum.inl) i
      by_cases n : z = 0 :: x
      · subst z; exact ⟨x,by rw [e]; exact Multiset.mem_add.mpr (.inl hz)⟩
      exact ⟨z,by simpa only [endsAt,lax_and_left h (has_end_here hp hz) n] using! hz⟩
    | inr i =>
      obtain ⟨z,hz⟩ := iq hq (f ∘ Sum.inr) i
      by_cases n : z = 1 :: x
      · subst z; exact ⟨x,by rw [e]; exact Multiset.mem_add.mpr (.inr hz)⟩
      exact ⟨z,by simpa only [endsAt,lax_and_right h (has_end_here hq hz) n] using! hz⟩
  | star => exact Empty.elim i
  | mark _ _ ih => exact ih h.1 f i

lemma mem_append_of_closed {C : Set Addr} (hC : ∀ y ∈ C, ∀ d : ℕ, d :: y ∈ C) (l : Addr)
    {y : Addr} (hy : y ∈ C) : l ++ y ∈ C := by
  induction l with
  | nil => exact hy
  | cons d l ih => exact hC _ ih d

lemma readdress_id' (t : FPT) : t.readdress _root_.id = t := by
  induction t <;> simp_all [FPT.readdress]

/-- Derivations without marks. The empty proof `∗` is allowed. -/
def FPT.MarkFree : FPT → Prop
  | .one _ | .ax .. | .ident .. | .star => True
  | .un _ _ t | .wk _ _ t => t.MarkFree
  | .and _ t₁ t₂ | .mix t₁ t₂ => t₁.MarkFree ∧ t₂.MarkFree
  | .mark .. => False

lemma FPT.Ordinary.markFree {t : FPT} (o : t.Ordinary) : t.MarkFree := by
  induction t with
  | one | ax | ident => trivial
  | star | mark => exact o.elim
  | un _ _ _ ih | wk _ _ _ ih => exact ih o
  | and _ _ _ i j | mix _ _ i j => exact ⟨i o.1, j o.2⟩

@[simp] lemma markFree_readdress (σ : Addr → Addr) (t : FPT) :
    (t.readdress σ).MarkFree ↔ t.MarkFree := by
  induction t <;> simp [FPT.readdress, FPT.MarkFree, *]

/-- Readdressing of a mark-free tree depends only on the occurring addresses. -/
lemma readdress_occ_mf {σ τ : Addr → Addr} {t : FPT} (o : t.MarkFree)
    (h : ∀ z, t.Occurs z → σ z = τ z) : t.readdress σ = t.readdress τ := by
  induction t with
  | one x => simp [FPT.readdress, h x rfl]
  | ax x y n => simp [FPT.readdress, h x (.inl rfl), h y (.inr rfl)]
  | ident x y A => simp [FPT.readdress, h x (.inl rfl), h y (.inr rfl)]
  | un r x t ih =>
    simp [FPT.readdress, h x (.inl rfl), ih o fun z hz => h z (.inr hz)]
  | and x p q ihp ihq =>
    simp [FPT.readdress, h x (.inl rfl), ihp o.1 fun z hz => h z (.inr (.inl hz)),
      ihq o.2 fun z hz => h z (.inr (.inr hz))]
  | mix p q ihp ihq =>
    simp [FPT.readdress, ihp o.1 fun z hz => h z (.inl hz), ihq o.2 fun z hz => h z (.inr hz)]
  | wk x A t ih => simp [FPT.readdress, h x (.inl rfl), ih o fun z hz => h z (.inr hz)]
  | star => rfl
  | mark => exact o.elim

lemma URule.graph_shift (r : URule) {x x' : Addr} {G G' : Addr → Option (Graph ι)}
    (h : ∀ d ∈ r.digits, G' (d :: x') = G (d :: x)) : r.graph x' G' = r.graph x G := by
  cases r <;> simp only [URule.digits, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at h <;> simp only [URule.graph, h]

/-- Every conclusion address of a tree occurs in it. -/
lemma concl_occurs {t : FPT} {z : Addr} (h : t.concl z ≠ none) : t.Occurs z := by
  induction t with
  | one p =>
    simp only [FPT.concl, oneOp] at h
    split_ifs at h with a
    · exact a
    · exact (h rfl).elim
  | ax p q n | ident p q A =>
    simp only [FPT.concl, axOp] at h
    split_ifs at h with a b
    · exact .inl a
    · exact .inr b
    · exact (h rfl).elim
  | un r x t ih =>
    simp only [FPT.concl, unOp] at h
    split_ifs at h with a b
    · exact .inl a
    · exact (h rfl).elim
    · exact .inr (ih h)
  | and x p q ihp ihq =>
    simp only [FPT.concl, andOp] at h
    split_ifs at h with a b c
    · exact .inl a
    · exact (h rfl).elim
    · exact (h rfl).elim
    · by_cases ep : p.concl z = none
      · exact .inr (.inr (ihq (by simpa [ep] using h)))
      · exact .inr (.inl (ihp ep))
  | mix p q ihp ihq =>
    simp only [FPT.concl, mixOp] at h
    by_cases ep : p.concl z = none
    · exact .inr (ihq (by simpa [ep] using h))
    · exact .inl (ihp ep)
  | wk x A t ih =>
    simp only [FPT.concl, addRoot] at h
    split_ifs at h with a
    · exact .inl a
    · exact .inr (ih h)
  | star => exact (h rfl).elim
  | mark _ t ih => exact ih h

/-- `σ` is injective on `C`, commutes with prepending a digit there, and `C` is
closed under prepending digits. -/
structure Uni (σ : Addr → Addr) (C : Set Addr) : Prop where
  inj : Set.InjOn σ C
  cons : ∀ y ∈ C, ∀ d : ℕ, σ (d :: y) = d :: σ y
  closed : ∀ y ∈ C, ∀ d : ℕ, d :: y ∈ C

namespace Uni

variable {σ : Addr → Addr} {C : Set Addr} (U : Uni σ C)
include U

lemma mem_append (l : Addr) {y : Addr} (hy : y ∈ C) : l ++ y ∈ C :=
  mem_append_of_closed U.closed l hy

lemma append (l : Addr) {y : Addr} (hy : y ∈ C) : σ (l ++ y) = l ++ σ y := by
  induction l with
  | nil => rfl
  | cons d l ih => rw [List.cons_append, U.cons _ (U.mem_append l hy), ih, List.cons_append]

lemma eq_iff {y z : Addr} (hy : y ∈ C) (hz : z ∈ C) : σ y = σ z ↔ y = z :=
  ⟨fun e => U.inj hy hz e, congrArg σ⟩

lemma mem_inputs_iff {x z : Addr} (hx : x ∈ C) (hz : z ∈ C) (r : URule) :
    σ z ∈ Inputs r (σ x) ↔ z ∈ Inputs r x := by
  simp only [Inputs, mem_inputs]
  constructor
  · rintro ⟨d, hd, e⟩
    exact ⟨d, hd, (U.eq_iff hz (U.closed x hx d)).mp (by rw [U.cons x hx d]; exact e)⟩
  · rintro ⟨d, hd, rfl⟩
    exact ⟨d, hd, U.cons x hx d⟩

/-- Readdressing transports the conclusion. -/
lemma concl (t : FPT) (ht : ∀ z, t.Occurs z → z ∈ C) {z : Addr} (hz : z ∈ C) :
    (t.readdress σ).concl (σ z) = t.concl z := by
  induction t generalizing z with
  | one p => simp only [FPT.readdress, FPT.concl, oneOp, U.eq_iff hz (ht p rfl)]
  | ax p q n =>
    simp only [FPT.readdress, FPT.concl, axOp, U.eq_iff hz (ht p (.inl rfl)),
      U.eq_iff hz (ht q (.inr rfl))]
  | ident p q A =>
    simp only [FPT.readdress, FPT.concl, axOp, U.eq_iff hz (ht p (.inl rfl)),
      U.eq_iff hz (ht q (.inr rfl))]
  | un r x t ih =>
    have hx := ht x (.inl rfl)
    have ih' : ∀ {z}, z ∈ C → (t.readdress σ).concl (σ z) = t.concl z :=
      fun hz => ih (fun w hw => ht w (.inr hw)) hz
    have hin : ∀ d ∈ r.digits, (t.readdress σ).concl (d :: σ x) = t.concl (d :: x) :=
      fun d _ => by rw [← U.cons x hx d]; exact ih' (U.closed x hx d)
    have m := U.mem_inputs_iff hx hz r
    simp only [Inputs] at m
    simp only [FPT.readdress, FPT.concl, unOp, U.eq_iff hz hx, m, ih' hz,
      URule.fseq_shift r hin]
  | and x p q ihp ihq =>
    have hx := ht x (.inl rfl)
    have ip : ∀ {z}, z ∈ C → (p.readdress σ).concl (σ z) = p.concl z :=
      fun hz => ihp (fun w hw => ht w (.inr (.inl hw))) hz
    have iq : ∀ {z}, z ∈ C → (q.readdress σ).concl (σ z) = q.concl z :=
      fun hz => ihq (fun w hw => ht w (.inr (.inr hw))) hz
    have h0 : (p.readdress σ).concl (0 :: σ x) = p.concl (0 :: x) := by
      rw [← U.cons x hx 0]; exact ip (U.closed x hx 0)
    have h1 : (q.readdress σ).concl (1 :: σ x) = q.concl (1 :: x) := by
      rw [← U.cons x hx 1]; exact iq (U.closed x hx 1)
    have e0 : σ z = 0 :: σ x ↔ z = 0 :: x := by
      rw [← U.cons x hx 0]; exact U.eq_iff hz (U.closed x hx 0)
    have e1 : σ z = 1 :: σ x ↔ z = 1 :: x := by
      rw [← U.cons x hx 1]; exact U.eq_iff hz (U.closed x hx 1)
    simp only [FPT.readdress, FPT.concl, andOp, andSeq, andV, U.eq_iff hz hx, e0, e1, h0, h1,
      ip hz, iq hz]
  | mix p q ihp ihq =>
    simp only [FPT.readdress, FPT.concl, mixOp, ihp (fun w hw => ht w (.inl hw)) hz,
      ihq (fun w hw => ht w (.inr hw)) hz]
  | wk x A t ih =>
    simp only [FPT.readdress, FPT.concl, addRoot, U.eq_iff hz (ht x (.inl rfl)),
      ih (fun w hw => ht w (.inr hw)) hz]
  | star => rfl
  | mark _ t ih => exact ih ht hz

end Uni

/-! ## Uniform readdressing: image, well-formedness and drawing -/

namespace Uni

variable {σ : Addr → Addr} {C : Set Addr} (U : Uni σ C)
include U

lemma oneOp_shift {α : Type} (a : α) {p z : Addr} (hz : z ∈ C) (hp : p ∈ C) :
    oneOp (σ p) a (σ z) = oneOp p a z := by
  simp only [oneOp, U.eq_iff hz hp]

lemma axOp_shift {α : Type} (a b : α) {p q z : Addr} (hz : z ∈ C) (hp : p ∈ C) (hq : q ∈ C) :
    axOp (σ p) (σ q) a b (σ z) = axOp p q a b z := by
  simp only [axOp, U.eq_iff hz hp, U.eq_iff hz hq]

lemma unOp_shift {α : Type} (r : URule) {x z : Addr} (hx : x ∈ C) (hz : z ∈ C)
    {L L' : Addr → Option α} {v v' : Option α} (hv : v' = v)
    (k : ∀ z ∈ C, L' (σ z) = L z) : unOp r (σ x) v' L' (σ z) = unOp r x v L z := by
  have m := U.mem_inputs_iff hx hz r
  simp only [Inputs] at m
  simp only [unOp, U.eq_iff hz hx, m, k z hz, hv]

lemma andOp_shift {α : Type} {x z : Addr} (hx : x ∈ C) (hz : z ∈ C)
    {L L' R R' : Addr → Option α} {v v' : Option α} (hv : v' = v)
    (kl : ∀ z ∈ C, L' (σ z) = L z) (kr : ∀ z ∈ C, R' (σ z) = R z) :
    andOp (σ x) v' L' R' (σ z) = andOp x v L R z := by
  have e0 : σ z = 0 :: σ x ↔ z = 0 :: x := by
    rw [← U.cons x hx 0]; exact U.eq_iff hz (U.closed x hx 0)
  have e1 : σ z = 1 :: σ x ↔ z = 1 :: x := by
    rw [← U.cons x hx 1]; exact U.eq_iff hz (U.closed x hx 1)
  simp only [andOp, U.eq_iff hz hx, e0, e1, kl z hz, kr z hz, hv]

lemma andV_shift {α : Type} (c : α → α → α) {x : Addr} (hx : x ∈ C)
    {L L' R R' : Addr → Option α}
    (kl : ∀ z ∈ C, L' (σ z) = L z) (kr : ∀ z ∈ C, R' (σ z) = R z) :
    andV c (σ x) L' R' = andV c x L R := by
  have h0 : L' (0 :: σ x) = L (0 :: x) := by rw [← U.cons x hx 0]; exact kl _ (U.closed x hx 0)
  have h1 : R' (1 :: σ x) = R (1 :: x) := by rw [← U.cons x hx 1]; exact kr _ (U.closed x hx 1)
  simp only [andV, h0, h1]

lemma addRoot_shift {α : Type} (a : α) {x z : Addr} (hx : x ∈ C) (hz : z ∈ C)
    {L L' : Addr → Option α} (k : ∀ z ∈ C, L' (σ z) = L z) :
    addRoot (σ x) a L' (σ z) = addRoot x a L z := by
  simp only [addRoot, U.eq_iff hz hx, k z hz]

/-- Every conclusion address of the readdressed tree is an image. -/
lemma concl_image (t : FPT) (ht : ∀ z, t.Occurs z → z ∈ C) {w : Addr}
    (hw : (t.readdress σ).concl w ≠ none) : ∃ z, t.concl z ≠ none ∧ σ z = w := by
  induction t generalizing w with
  | one p =>
    simp only [FPT.readdress, FPT.concl, oneOp] at hw
    split_ifs at hw with a
    · exact ⟨p, by simp [FPT.concl, oneOp], a.symm⟩
    · exact (hw rfl).elim
  | ax p q n | ident p q A =>
    simp only [FPT.readdress, FPT.concl, axOp] at hw
    split_ifs at hw with a b
    · exact ⟨p, by simp [FPT.concl, axOp], a.symm⟩
    · refine ⟨q, ?_, b.symm⟩
      by_cases e : q = p <;> simp [FPT.concl, axOp, e]
    · exact (hw rfl).elim
  | un r x t ih =>
    have hx := ht x (.inl rfl)
    have ht' : ∀ z, t.Occurs z → z ∈ C := fun z hz => ht z (.inr hz)
    have hin : ∀ d ∈ r.digits, (t.readdress σ).concl (d :: σ x) = t.concl (d :: x) :=
      fun d _ => by rw [← U.cons x hx d]; exact U.concl t ht' (U.closed x hx d)
    simp only [FPT.readdress, FPT.concl, unOp] at hw
    split_ifs at hw with a b
    · refine ⟨x, ?_, a.symm⟩
      simpa [FPT.concl, unOp, ← URule.fseq_shift r hin] using hw
    · exact (hw rfl).elim
    · obtain ⟨z, hz, rfl⟩ := ih ht' hw
      have zx : z ≠ x := fun e => a (e ▸ rfl)
      have zi : z ∉ r.digits.map (· :: x) := by
        intro m
        obtain ⟨d, hd, rfl⟩ := mem_inputs.mp m
        exact b (by rw [U.cons x hx d]; exact List.mem_map.mpr ⟨d, hd, rfl⟩)
      exact ⟨z, by simpa [FPT.concl, unOp, zx, zi] using hz, rfl⟩
  | and x p q ihp ihq =>
    have hx := ht x (.inl rfl)
    have hp' : ∀ z, p.Occurs z → z ∈ C := fun z hz => ht z (.inr (.inl hz))
    have hq' : ∀ z, q.Occurs z → z ∈ C := fun z hz => ht z (.inr (.inr hz))
    simp only [FPT.readdress, FPT.concl, andOp] at hw
    split_ifs at hw with a b c
    · refine ⟨x, ?_, a.symm⟩
      have k := U.andV_shift conj hx (fun z hz => U.concl p hp' hz) (fun z hz => U.concl q hq' hz)
      simpa [FPT.concl, andOp, andSeq, ← k] using hw
    · exact (hw rfl).elim
    · exact (hw rfl).elim
    · have zne : ∀ z, σ z = w → z ≠ x ∧ z ≠ 0 :: x ∧ z ≠ 1 :: x := by
        rintro z rfl
        refine ⟨fun e => a (e ▸ rfl), fun e => b ?_, fun e => c ?_⟩
        · rw [e, U.cons x hx 0]
        · rw [e, U.cons x hx 1]
      cases ep : (p.readdress σ).concl w with
      | some _ =>
        obtain ⟨z, hz, rfl⟩ := ihp hp' (w := w) (by simp [ep])
        obtain ⟨n1, n2, n3⟩ := zne z rfl
        refine ⟨z, ?_, rfl⟩
        rw [and_concl_of_ne n1 n2 n3]
        exact or_ne_none_left hz
      | none =>
        rw [ep] at hw
        obtain ⟨z, hz, rfl⟩ := ihq hq' (w := w) (by simpa using hw)
        obtain ⟨n1, n2, n3⟩ := zne z rfl
        refine ⟨z, ?_, rfl⟩
        rw [and_concl_of_ne n1 n2 n3]
        cases p.concl z <;> simp_all
  | mix p q ihp ihq =>
    have hp' : ∀ z, p.Occurs z → z ∈ C := fun z hz => ht z (.inl hz)
    have hq' : ∀ z, q.Occurs z → z ∈ C := fun z hz => ht z (.inr hz)
    simp only [FPT.readdress, FPT.concl, mixOp] at hw
    cases ep : (p.readdress σ).concl w with
    | some _ =>
      obtain ⟨z, hz, rfl⟩ := ihp hp' (w := w) (by simp [ep])
      exact ⟨z, mix_ne_none_left hz, rfl⟩
    | none =>
      rw [ep] at hw
      obtain ⟨z, hz, rfl⟩ := ihq hq' (w := w) (by simpa using hw)
      exact ⟨z, mix_ne_none_right hz, rfl⟩
  | wk x A t ih =>
    simp only [FPT.readdress, FPT.concl, addRoot] at hw
    split_ifs at hw with a
    · exact ⟨x, by simp [FPT.concl, addRoot], a.symm⟩
    · obtain ⟨z, hz, rfl⟩ := ih (fun z hz => ht z (.inr hz)) hw
      have zx : z ≠ x := fun e => a (e ▸ rfl)
      exact ⟨z, by simpa [FPT.concl, addRoot, zx] using hz, rfl⟩
  | star => exact (hw rfl).elim
  | mark _ t ih => exact ih ht hw

lemma concl_none (t : FPT) (ht : ∀ z, t.Occurs z → z ∈ C) {w : Addr}
    (n : ∀ z, t.concl z ≠ none → σ z ≠ w) : (t.readdress σ).concl w = none := by
  by_contra hw
  obtain ⟨z, hz, e⟩ := U.concl_image t ht hw
  exact n z hz e

/-- Readdressing keeps well-formedness. -/
lemma wf (t : FPT) (ht : ∀ z, t.Occurs z → z ∈ C) (mf : t.MarkFree) (hw : t.WF) :
    (t.readdress σ).WF := by
  have disj : ∀ (p q : FPT), (∀ z, p.Occurs z → z ∈ C) → (∀ z, q.Occurs z → z ∈ C) →
      Disj p.concl q.concl → Disj (p.readdress σ).concl (q.readdress σ).concl := by
    intro p q hp hq d w
    by_cases e : (p.readdress σ).concl w = none
    · exact .inl e
    obtain ⟨z, hz, rfl⟩ := U.concl_image p hp e
    have zc : z ∈ C := hp z (concl_occurs hz)
    right
    rw [U.concl q hq zc]
    exact (d z).resolve_left hz
  induction t with
  | one => trivial
  | ax p q n =>
    exact fun e => hw ((U.eq_iff (ht p (.inl rfl)) (ht q (.inr rfl))).mp e)
  | ident p q A =>
    exact ⟨hw.1, fun e => hw.2 ((U.eq_iff (ht p (.inl rfl)) (ht q (.inr rfl))).mp e)⟩
  | un r x t ih =>
    have hx := ht x (.inl rfl)
    have ht' : ∀ z, t.Occurs z → z ∈ C := fun z hz => ht z (.inr hz)
    have hin : ∀ d ∈ r.digits, (t.readdress σ).concl (d :: σ x) = t.concl (d :: x) :=
      fun d _ => by rw [← U.cons x hx d]; exact U.concl t ht' (U.closed x hx d)
    refine ⟨ih ht' mf hw.1, ?_, ?_⟩
    · rw [URule.fseq_shift r hin]; exact hw.2.1
    · rw [U.concl t ht' hx]; exact hw.2.2
  | and x p q ihp ihq =>
    have hx := ht x (.inl rfl)
    have hp' : ∀ z, p.Occurs z → z ∈ C := fun z hz => ht z (.inr (.inl hz))
    have hq' : ∀ z, q.Occurs z → z ∈ C := fun z hz => ht z (.inr (.inr hz))
    obtain ⟨w₁, w₂, h₀, h₁, hx₁, hx₂, hd⟩ := hw
    refine ⟨ihp hp' mf.1 w₁, ihq hq' mf.2 w₂, ?_, ?_, ?_, ?_, disj p q hp' hq' hd⟩
    · rw [← U.cons x hx 0, U.concl p hp' (U.closed x hx 0)]; exact h₀
    · rw [← U.cons x hx 1, U.concl q hq' (U.closed x hx 1)]; exact h₁
    · rw [U.concl p hp' hx]; exact hx₁
    · rw [U.concl q hq' hx]; exact hx₂
  | mix p q ihp ihq =>
    have hp' : ∀ z, p.Occurs z → z ∈ C := fun z hz => ht z (.inl hz)
    have hq' : ∀ z, q.Occurs z → z ∈ C := fun z hz => ht z (.inr hz)
    exact ⟨ihp hp' mf.1 hw.1, ihq hq' mf.2 hw.2.1, disj p q hp' hq' hw.2.2⟩
  | wk x A t ih =>
    have ht' : ∀ z, t.Occurs z → z ∈ C := fun z hz => ht z (.inr hz)
    exact ⟨ih ht' mf hw.1, by rw [U.concl t ht' (ht x (.inl rfl))]; exact hw.2⟩
  | star => trivial
  | mark => exact mf.elim

/-- **Readdressing keeps the drawing**, up to the bijection of wires. -/
theorem draw (t : FPT) (ht : ∀ z, t.Occurs z → z ∈ C) :
    ∀ (h : (t.readdress σ).Wire → ι) (g : t.Wire → ι),
      (∀ w, h w = g (FPT.readdressWire σ t w)) →
      ∀ z ∈ C, lax (t.readdress σ) h (σ z) = lax t g z := by
  induction t with
  | one p =>
    intro h g e z hz
    have k : h () = g () := e ()
    show oneOp (σ p) (Graph.point (h ()) false) (σ z) = oneOp p (Graph.point (g ()) false) z
    rw [U.oneOp_shift _ hz (ht p rfl), k]
  | ax p q n =>
    intro h g e z hz
    have k : h () = g () := e ()
    show axOp (σ p) (σ q) (Graph.point (h ()) false) (Graph.point (h ()) true) (σ z) =
      axOp p q (Graph.point (g ()) false) (Graph.point (g ()) true) z
    rw [U.axOp_shift _ _ hz (ht p (.inl rfl)) (ht q (.inr rfl)), k]
  | ident p q A =>
    intro h g e z hz
    have k : h = g := funext e
    subst k
    show axOp (σ p) (σ q) (idPos A h) (idNeg A h) (σ z) = axOp p q (idPos A h) (idNeg A h) z
    rw [U.axOp_shift _ _ hz (ht p (.inl rfl)) (ht q (.inr rfl))]
  | un r x t ih =>
    intro h g e z hz
    have hx := ht x (.inl rfl)
    have k := ih (fun w hw => ht w (.inr hw)) h g e
    exact U.unOp_shift r hx hz (URule.graph_shift r fun d _ => by
      rw [← U.cons x hx d]; exact k _ (U.closed x hx d)) k
  | and x p q ihp ihq =>
    intro h g e z hz
    have hx := ht x (.inl rfl)
    have kl := ihp (fun w hw => ht w (.inr (.inl hw))) (h ∘ Sum.inl) (g ∘ Sum.inl)
      (fun w => e (Sum.inl w))
    have kr := ihq (fun w hw => ht w (.inr (.inr hw))) (h ∘ Sum.inr) (g ∘ Sum.inr)
      (fun w => e (Sum.inr w))
    exact U.andOp_shift hx hz (U.andV_shift _ hx kl kr) kl kr
  | mix p q ihp ihq =>
    intro h g e z hz
    have kl := ihp (fun w hw => ht w (.inl hw)) (h ∘ Sum.inl) (g ∘ Sum.inl)
      (fun w => e (Sum.inl w))
    have kr := ihq (fun w hw => ht w (.inr hw)) (h ∘ Sum.inr) (g ∘ Sum.inr)
      (fun w => e (Sum.inr w))
    show mixOp (lax (p.readdress σ) (h ∘ Sum.inl)) (lax (q.readdress σ) (h ∘ Sum.inr)) (σ z) =
      mixOp (lax p (g ∘ Sum.inl)) (lax q (g ∘ Sum.inr)) z
    simp only [mixOp, kl z hz, kr z hz]
  | wk x A t ih =>
    intro h g e z hz
    exact U.addRoot_shift _ (ht x (.inl rfl)) hz (ih (fun w hw => ht w (.inr hw)) h g e)
  | star => intro _ _ _ _ _; rfl
  | mark _ t ih => exact fun h g e z hz => ih ht h g e z hz

end Uni

/-! ## Transport -/

/-- The cone of a sequent: the addresses above one of its roots. -/
def cone (Γ : ASeq) : Set Addr := {w | ∃ z, Γ z ≠ none ∧ z <:+ w}

/-- The root below an address of the cone. -/
def rootOf (Γ : ASeq) (w : Addr) : Addr :=
  if h : ∃ z, Γ z ≠ none ∧ z <:+ w then Classical.choose h else w

/-- Move the stem of every address of the cone from its root `z` to `f z`. -/
def stem (Γ : ASeq) (f : Addr → Addr) (w : Addr) : Addr :=
  if w ∈ cone Γ then w.take (w.length - (rootOf Γ w).length) ++ f (rootOf Γ w) else w

/-- **Transport** of a derivation along a map on its root addresses: every address
`w ++ z` above a root `z` becomes `w ++ f z`, and nothing else changes. -/
def transport (f : Addr → Addr) (θ : FPT) : FPT := θ.readdress (stem θ.concl f)

/-- A map on the roots that is injective with pairwise incomparable images. -/
def TMap (Γ : ASeq) (f : Addr → Addr) : Prop :=
  ∀ y z, Γ y ≠ none → Γ z ≠ none → f y <:+ f z → y = z

lemma rootOf_eq {Γ : ASeq} (inc : Incomp Γ) {z w : Addr} (hz : Γ z ≠ none) (zw : z <:+ w) :
    rootOf Γ w = z := by
  have h : ∃ z, Γ z ≠ none ∧ z <:+ w := ⟨z, hz, zw⟩
  simp only [rootOf, h, ↓reduceDIte]
  obtain ⟨hy, yw⟩ := Classical.choose_spec h
  rcases List.suffix_or_suffix_of_suffix yw zw with k | k
  · exact inc _ _ hy hz k
  · exact (inc _ _ hz hy k).symm

lemma stem_app {Γ : ASeq} (inc : Incomp Γ) (f : Addr → Addr) {z : Addr} (hz : Γ z ≠ none)
    (l : Addr) : stem Γ f (l ++ z) = l ++ f z := by
  have m : l ++ z ∈ cone Γ := ⟨z, hz, List.suffix_append l z⟩
  simp only [stem, m, ↓reduceIte]
  rw [rootOf_eq inc hz (List.suffix_append l z)]
  simp

lemma stem_root {Γ : ASeq} (inc : Incomp Γ) (f : Addr → Addr) {z : Addr} (hz : Γ z ≠ none) :
    stem Γ f z = f z := stem_app inc f hz []

/-- The stem map is uniform and injective on the cone. -/
theorem uni_stem {Γ : ASeq} (inc : Incomp Γ) {f : Addr → Addr} (k : TMap Γ f) :
    Uni (stem Γ f) (cone Γ) where
  inj := by
    rintro y ⟨z, hz, ⟨l, rfl⟩⟩ w ⟨z', hz', ⟨m, rfl⟩⟩ e
    rw [stem_app inc f hz, stem_app inc f hz'] at e
    have s1 : f z <:+ l ++ f z := List.suffix_append l _
    have s2 : f z' <:+ l ++ f z := e ▸ List.suffix_append m _
    rcases List.suffix_or_suffix_of_suffix s1 s2 with a | a
    · obtain rfl := k _ _ hz hz' a
      rw [List.append_cancel_right e]
    · obtain rfl := k _ _ hz' hz a
      rw [List.append_cancel_right e]
  cons := by
    rintro y ⟨z, hz, ⟨l, rfl⟩⟩ d
    rw [← List.cons_append, stem_app inc f hz, stem_app inc f hz, List.cons_append]
  closed := by
    rintro y ⟨z, hz, zy⟩ d
    exact ⟨z, hz, zy.trans (List.suffix_cons d y)⟩

/-- Every address of a well-formed tree lies in the cone of its conclusion. -/
lemma occurs_cone {θ : FPT} (h : θ.WF) {w : Addr} (o : θ.Occurs w) : w ∈ cone θ.concl :=
  FPT.exists_root h o

variable {θ : FPT} {f : Addr → Addr}

/-- Transport only depends on the map at the roots. -/
lemma transport_congr (h : FGood θ) (mf : θ.MarkFree) {f' : Addr → Addr}
    (e : ∀ z, θ.concl z ≠ none → f z = f' z) : transport f θ = transport f' θ := by
  apply readdress_occ_mf mf
  intro w o
  obtain ⟨z, hz, ⟨l, rfl⟩⟩ := occurs_cone h.1 o
  rw [stem_app h.2 f hz, stem_app h.2 f' hz, e z hz]

/-- The identity transport changes nothing. -/
lemma transport_id (h : FGood θ) (mf : θ.MarkFree) : transport _root_.id θ = θ := by
  unfold transport
  rw [readdress_occ_mf mf (τ := _root_.id) fun w o => ?_, readdress_id']
  obtain ⟨z, hz, ⟨l, rfl⟩⟩ := occurs_cone h.1 o
  rw [stem_app h.2 _ hz]
  rfl

lemma transport_markFree (mf : θ.MarkFree) : (transport f θ).MarkFree :=
  (markFree_readdress _ _).mpr mf

section B5'

variable (h : FGood θ) (mf : θ.MarkFree) (k : TMap θ.concl f)
include h k

/-- **B5′, conclusion.** Transport renames the conclusion positions by `f`. -/
theorem transport_concl {z : Addr} (hz : θ.concl z ≠ none) :
    (transport f θ).concl (f z) = θ.concl z := by
  have U := uni_stem h.2 k
  rw [← stem_root h.2 f hz]
  exact U.concl θ (fun w o => occurs_cone h.1 o) ⟨z, hz, List.suffix_refl _⟩

theorem transport_concl_image {w : Addr} (hw : (transport f θ).concl w ≠ none) :
    ∃ z, θ.concl z ≠ none ∧ f z = w := by
  have U := uni_stem h.2 k
  obtain ⟨z, hz, rfl⟩ := U.concl_image θ (fun w o => occurs_cone h.1 o) hw
  exact ⟨z, hz, (stem_root h.2 f hz).symm⟩

include mf in
/-- **B5′, well-formedness.** -/
theorem transport_good : FGood (transport f θ) := by
  have U := uni_stem h.2 k
  refine ⟨U.wf θ (fun w o => occurs_cone h.1 o) mf h.1, ?_⟩
  intro a b ha hb ab
  obtain ⟨y, hy, rfl⟩ := transport_concl_image h k ha
  obtain ⟨z, hz, rfl⟩ := transport_concl_image h k hb
  rw [k y z hy hz ab]

/-- **B5′, drawing.** At the image of a root, the transported drawing is the
original one, along the bijection of wires; tokens and edges are kept. -/
theorem transport_lax (g : θ.Wire → ι) {z : Addr} (hz : θ.concl z ≠ none) :
    lax (transport f θ) (g ∘ FPT.readdressWire (stem θ.concl f) θ) (f z) = lax θ g z := by
  have U := uni_stem h.2 k
  rw [← stem_root h.2 f hz]
  exact U.draw θ (fun w o => occurs_cone h.1 o) _ g (fun _ => rfl) z ⟨z, hz, List.suffix_refl _⟩

theorem transport_ilax {z : Addr} (hz : θ.concl z ≠ none) :
    Ilax (transport f θ) (f z) =
      (Ilax θ z).map (Graph.rename (FPT.readdressWire (stem θ.concl f) θ).symm) := by
  have U := uni_stem h.2 k
  rw [Ilax, Ilax, ← lax_comp, ← stem_root h.2 f hz]
  exact U.draw θ (fun w o => occurs_cone h.1 o) _root_.id
    ((FPT.readdressWire (stem θ.concl f) θ).symm ∘ _root_.id) (fun w => by simp) z
    ⟨z, hz, List.suffix_refl _⟩

include mf in
/-- Away from the images of the roots, the transported drawing is empty. -/
theorem transport_lax_none (g : (transport f θ).Wire → ι) {w : Addr}
    (n : ∀ z, θ.concl z ≠ none → f z ≠ w) : lax (transport f θ) g w = none := by
  rw [lax_none (transport_good h mf k).1]
  by_contra hw
  obtain ⟨z, hz, e⟩ := transport_concl_image h k hw
  exact n z hz e

end B5'

end PWS.LKStar.Units.Structural.Weak.Full
