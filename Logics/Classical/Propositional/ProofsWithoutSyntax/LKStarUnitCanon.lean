import ProofsWithoutSyntax.LKStarUnitPerm
import ProofsWithoutSyntax.LKStarUnitAnnals

/-!
# Local canonicity for LK* with units

All conversions here are paths in the relation of LKStarUnitPerm. The intermediate
labellings take values in a common type, even for proper subproofs.
-/

namespace PWS.LKStar.Units.Perm

open PWS.LKStar.Units.Formula

variable {ι κ : Type} {t u v w l r p q : PT} {x y z : Addr} {s : URule}

namespace PermEq

theorem refl (t : PT) : PermEq t t := Relation.EqvGen.refl _
theorem symm (h : PermEq t u) : PermEq u t := Relation.EqvGen.symm _ _ h
theorem trans (h : PermEq t u) (k : PermEq u v) : PermEq t v := Relation.EqvGen.trans _ _ _ h k
theorem root (h : RStep t u) : PermEq t u := .rel _ _ (.root h)

lemma lift (f : PT → PT) (hf : ∀ {a b}, Step a b → Step (f a) (f b))
    (h : PermEq t u) : PermEq (f t) (f u) := by
  induction h with
  | rel _ _ h => exact .rel _ _ (hf h)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ik => exact ih.trans ik

lemma un (h : PermEq t u) (s : URule) (x : Addr) : PermEq (.un s x t) (.un s x u) :=
  h.lift (.un s x) Step.un
lemma mixL (h : PermEq t u) (v : PT) : PermEq (.mix t v) (.mix u v) :=
  h.lift (PT.mix · v) Step.mixL
lemma mixR (h : PermEq t u) (v : PT) : PermEq (.mix v t) (.mix v u) :=
  h.lift (.mix v) Step.mixR
lemma andL (h : PermEq t u) (x : Addr) (v : PT) : PermEq (.and x t v) (.and x u v) :=
  h.lift (PT.and x · v) Step.andL
lemma andR (h : PermEq t u) (x : Addr) (v : PT) : PermEq (.and x v t) (.and x v u) :=
  h.lift (.and x v) Step.andR
lemma mix (h : PermEq t u) (k : PermEq v w) : PermEq (.mix t v) (.mix u w) :=
  (h.mixL v).trans (k.mixR u)
lemma and (h : PermEq t u) (k : PermEq v w) (x : Addr) : PermEq (.and x t v) (.and x u w) :=
  (h.andL x v).trans (k.andR x u)

lemma good (e : PermEq t u) (h : Good t) : Good u :=
  ⟨e.sound.1.mp h.1, e.sound.2.1.symm ▸ h.2⟩

lemma labels (e : PermEq t u) {f : t.Wire → ι} (hf : Function.Injective f) :
    ∃ g : u.Wire → ι, Function.Injective g ∧ annotate u g = annotate t f := by
  obtain ⟨a, ha⟩ := e.symm.sound.2.2
  exact ⟨f ∘ a, hf.comp a.injective, (ha ι f).symm⟩

end PermEq

/-! ## Binary trees modulo commutativity and associativity -/

inductive Bracket (α : Type) where
  | leaf (a : α)
  | node (l r : Bracket α)

namespace Bracket
variable {α : Type} {a b c d : Bracket α}

def leaves : Bracket α → Multiset α
  | .leaf x => {x}
  | .node l r => l.leaves + r.leaves

inductive AC : Bracket α → Bracket α → Prop
  | refl (a : Bracket α) : AC a a
  | comm (a b : Bracket α) : AC (.node a b) (.node b a)
  | assoc (a b c : Bracket α) : AC (.node (.node a b) c) (.node a (.node b c))
  | left {a b : Bracket α} (c : Bracket α) : AC a b → AC (.node a c) (.node b c)
  | right {a b : Bracket α} (c : Bracket α) : AC a b → AC (.node c a) (.node c b)
  | trans {a b c : Bracket α} : AC a b → AC b c → AC a c

lemma AC.same (h : AC a b) : a.leaves = b.leaves := by
  induction h with
  | refl => rfl
  | comm => exact add_comm _ _
  | assoc => exact add_assoc _ _ _
  | left c _ ih => exact congrArg (· + c.leaves) ih
  | right c _ ih => exact congrArg (c.leaves + ·) ih
  | trans _ _ ih ik => exact ih.trans ik

lemma AC.revAssoc (a b c : Bracket α) : AC (.node a (.node b c)) (.node (.node a b) c) :=
  (AC.comm _ _).trans ((AC.left _ (.comm _ _)).trans
    ((AC.assoc _ _ _).trans ((AC.right _ (.comm _ _)).trans (.comm _ _))))

lemma AC.symm (h : AC a b) : AC b a := by
  induction h with
  | refl => exact .refl _
  | comm => exact .comm _ _
  | assoc => exact .revAssoc _ _ _
  | left _ _ ih => exact .left _ ih
  | right _ _ ih => exact .right _ ih
  | trans _ _ ih ik => exact ik.trans ih

lemma pull (x : α) (h : x ∈ a.leaves) :
    a = .leaf x ∨ ∃ b, AC a (.node (.leaf x) b) := by
  induction a with
  | leaf y =>
    have := Multiset.mem_singleton.mp h
    exact .inl (congrArg leaf this.symm)
  | node a b ia ib =>
    right
    rcases Multiset.mem_add.mp h with h | h
    · rcases ia h with rfl | ⟨u,e⟩
      · exact ⟨_,.refl _⟩
      · exact ⟨_,(AC.left b e).trans (.assoc _ _ _)⟩
    · rcases ib h with rfl | ⟨u,e⟩
      · exact ⟨_,.comm _ _⟩
      · exact ⟨_,(AC.comm _ _).trans ((AC.left a e).trans (.assoc _ _ _))⟩

lemma hasLeaf (a : Bracket α) : ∃ x, x ∈ a.leaves := by
  induction a with
  | leaf x => exact ⟨x, Multiset.mem_singleton_self _⟩
  | node a b ih _ =>
    obtain ⟨x,h⟩ := ih
    exact ⟨x, Multiset.mem_add.mpr (.inl h)⟩

lemma ne_zero (a : Bracket α) : a.leaves ≠ 0 := by
  obtain ⟨x,h⟩ := a.hasLeaf
  exact fun e => Multiset.notMem_zero x (e ▸ h)

/-- Equal multisets suffice even when labels are repeated. No logical rules are involved. -/
theorem connected {a b : Bracket α} (h : a.leaves = b.leaves) : AC a b := by
  obtain ⟨x,hx⟩ := a.hasLeaf
  have hy : x ∈ b.leaves := h ▸ hx
  rcases pull x hx with rfl | ⟨l,hl⟩ <;> rcases pull x hy with rfl | ⟨r,hr⟩
  · exact .refl _
  · exact (r.ne_zero (add_left_cancel ((h.trans hr.same).symm.trans (add_zero _).symm))).elim
  · exact (l.ne_zero (add_left_cancel ((hl.same.symm.trans h).trans (add_zero _).symm))).elim
  · have e : l.leaves = r.leaves := add_left_cancel (hl.same.symm.trans (h.trans hr.same))
    exact hl.trans ((AC.right _ (connected e)).trans hr.symm)
termination_by a.leaves.card
decreasing_by rw [hl.same, leaves, leaves, Multiset.card_add, Multiset.card_singleton]; omega

def mixTree : Bracket PT → PT
  | .leaf t => t
  | .node a b => .mix a.mixTree b.mixTree

/-- (E) Any two Mix trees on the same factors are connected. -/
theorem mix_connected {a b : Bracket PT} (h : Good a.mixTree) (e : a.leaves = b.leaves) :
    PermEq a.mixTree b.mixTree := by
  have k := connected e
  clear e
  induction k with
  | refl => exact .refl _
  | comm => exact .root (.mixComm h)
  | assoc => exact .root (.mixAssoc h)
  | left _ _ ih => exact (ih h.mix.1).mixL _
  | right _ _ ih => exact (ih h.mix.2).mixR _
  | trans _ _ ih ik => exact (ih h).trans (ik ((ih h).good h))

end Bracket

/-! ## Moving independent factors -/

abbrev Live (t : PT) (z : Addr) := t.concl z ≠ none
abbrev Inputs (s : URule) (x : Addr) := s.digits.map (· :: x)

lemma Good.indep (h : Good t) (a : Live t x) (b : Live t y) (n : x ≠ y) : Indep x y :=
  ⟨fun e => n (h.2 _ _ a b e), fun e => n (h.2 _ _ b a e).symm⟩

lemma live_mix : Live (.mix p q) z ↔ Live p z ∨ Live q z := by
  simp [Live, PT.concl, mixOp, Option.or_eq_none_iff]; tauto

lemma live_un (h : Good (.un s x t)) :
    Live (.un s x t) z ↔ z = x ∨ (z ∉ Inputs s x ∧ Live t z) := by
  by_cases e : z = x
  · subst z; exact iff_of_true h.un_seq (.inl rfl)
  by_cases i : z ∈ Inputs s x
  · simp [Live, PT.concl, unOp_input _ _ i, e, i]
  simp [Live, PT.concl, unOp_of_ne _ _ e i, e, i]

lemma live_and (h : Good (.and x p q)) :
    Live (.and x p q) z ↔ z = x ∨ (z ≠ 0 :: x ∧ Live p z) ∨ (z ≠ 1 :: x ∧ Live q z) := by
  obtain ⟨_,_,h0,h1,_,_,d⟩ := id h.1
  by_cases e : z = x
  · subst z; exact iff_of_true h.and_self (.inl rfl)
  by_cases e0 : z = 0 :: x
  · subst z
    simp [e, Live, PT.concl, (d _).resolve_left h0]
  by_cases e1 : z = 1 :: x
  · subst z
    simp [e, Live, PT.concl, (d _).resolve_right h1]
  simp [Live, and_concl_of_ne e e0 e1, e, e0, e1, Option.or_eq_none_iff]; tauto

lemma Good.live (h : Good t) : ∃ z, Live t z := by
  induction t with
  | one p => exact ⟨p, by simp [Live, PT.concl, oneOp]⟩
  | ax p q a => exact ⟨p, by simp [Live, PT.concl, axOp]⟩
  | un => exact ⟨_,h.un_seq⟩
  | and => exact ⟨_,h.and_self⟩
  | mix p q ih _ =>
    obtain ⟨z,hz⟩ := ih h.mix.1
    exact ⟨z,mix_ne_none_left hz⟩

lemma mix_swap (h : Good (.mix p q)) : PermEq (.mix p q) (.mix q p) :=
  .root (.mixComm h)

/-- (F) A Mix factor can enter either side of the conjunction. -/
lemma mix_into_left (h : Good (.mix (.and x p q) r)) :
    PermEq (.mix (.and x p q) r) (.and x (.mix p r) q) := .root (.ma00 h)
lemma mix_into_right (h : Good (.mix (.and x p q) r)) :
    PermEq (.mix (.and x p q) r) (.and x p (.mix q r)) := .root (.ma01 h)

lemma mix_out_left (h : Good (.and x (.mix p r) q)) (a : Live p (0 :: x)) :
    PermEq (.and x (.mix p r) q) (.mix (.and x p q) r) := by
  obtain ⟨⟨wp,wr,d⟩,wq,_,b,hx,hq,hd⟩ := id h.1
  have dpq : Disj p.concl q.concl := fun z =>
    (hd z).imp (fun e => eq_none_of_or_left e) id
  have dqr : Disj q.concl r.concl := fun z =>
    (hd z).symm.imp id (fun e => eq_none_of_or_right e)
  have nr : r.concl x = none := eq_none_of_or_right hx
  have eq : (PT.and x (.mix p r) q).concl = (PT.mix (.and x p q) r).concl :=
    rotv_ma00 conj _ _ _ nr ((d _).resolve_left a) ((dqr _).resolve_left b) dqr
  refine PermEq.symm (.root (.ma00 ⟨⟨⟨wp,wq,a,b,eq_none_of_or_left hx,hq,dpq⟩,wr,?_⟩,
    eq ▸ h.2⟩))
  intro z
  by_cases hz : r.concl z = none
  · exact .inr hz
  have ne : z ≠ x := by rintro rfl; contradiction
  left
  simp [PT.concl, andOp, ne, (d z).resolve_right hz, (dqr z).resolve_right hz]

lemma mix_out_right (h : Good (.and x p (.mix q r))) (b : Live q (1 :: x)) :
    PermEq (.and x p (.mix q r)) (.mix (.and x p q) r) := by
  obtain ⟨wp,⟨wq,wr,d⟩,a,_,hp,hx,hd⟩ := id h.1
  have dpq : Disj p.concl q.concl := fun z =>
    (hd z).imp id (fun e => eq_none_of_or_left e)
  have dpr : Disj p.concl r.concl := fun z =>
    (hd z).imp id (fun e => eq_none_of_or_right e)
  have nr : r.concl x = none := eq_none_of_or_right hx
  have eq : (PT.and x p (.mix q r)).concl = (PT.mix (.and x p q) r).concl :=
    rotv_ma01 conj _ _ _ nr ((dpr _).resolve_left a) ((d _).resolve_left b)
  refine PermEq.symm (.root (.ma01 ⟨⟨⟨wp,wq,a,b,hp,eq_none_of_or_left hx,dpq⟩,wr,?_⟩,
    eq ▸ h.2⟩))
  intro z
  by_cases hz : r.concl z = none
  · exact .inr hz
  have ne : z ≠ x := by rintro rfl; contradiction
  left
  simp [PT.concl, andOp, ne, (dpr z).resolve_right hz, (d z).resolve_right hz]

lemma un_into_mix (h : Good (.un s x (.mix p q)))
    (a : ∀ z ∈ Inputs s x, Live p z) :
    PermEq (.un s x (.mix p q)) (.mix (.un s x p) q) := by
  obtain ⟨⟨wp,wq,d⟩,b,n⟩ := id h.1
  have na : q.concl x = none := eq_none_of_or_right n
  have nq : ∀ z ∈ Inputs s x, q.concl z = none :=
    fun z hz => (d z).resolve_left (a z hz)
  have e : s.seq x (PT.mix p q).concl = s.seq x p.concl :=
    s.seq_congr (fun i hi => or_eq_left (nq _ (mem_inputs.mpr ⟨i,hi,rfl⟩)))
  have eq : (PT.un s x (.mix p q)).concl = (PT.mix (.un s x p) q).concl := by
    change unOp s x (s.seq x (PT.mix p q).concl) _ = _
    rw [e]; exact unOp_mixOp_left _ _ _ na nq
  refine PermEq.symm (.root (.mixL ⟨⟨⟨wp,e ▸ b,eq_none_of_or_left n⟩,wq,?_⟩,eq ▸ h.2⟩))
  intro z
  by_cases hz : q.concl z = none
  · exact .inr hz
  have ne : z ≠ x := by rintro rfl; contradiction
  left
  simp [PT.concl, unOp, ne, (d z).resolve_right hz]

/-! ## Monochrome factors -/

abbrev Paint := Addr → Bool

def Mono (C : Paint) (b : Bool) (t : PT) : Prop := ∀ z, Live t z → C z = b

variable {C : Paint} {b : Bool}

lemma Mono.mix (a : Mono C b p) (d : Mono C b q) : Mono C b (.mix p q) :=
  fun z hz => (live_mix.mp hz).elim (a z) (d z)

lemma Mono.back (e : PermEq t u) (a : Mono C b u) : Mono C b t := by
  intro z hz
  exact a z (by rw [Live,e.sound.2.1]; exact hz)

def Parts (C : Paint) (b : Bool) (t : PT) : Prop :=
  ∃ l r, PermEq t (.mix l r) ∧ Mono C b l ∧ Mono C (!b) r

def Separated (C : Paint) (t : PT) : Prop := (∃ b, Mono C b t) ∨ Parts C true t

lemma Parts.flip (h : Good t) (a : Parts C b t) : Parts C (!b) t := by
  obtain ⟨l,r,e,ml,mr⟩ := a
  exact ⟨r,l,e.trans (mix_swap (e.good h)),mr,by simpa using ml⟩

lemma Parts.sep (h : Good t) (a : Parts C b t) : Separated C t := by
  cases b
  · exact .inr (a.flip h)
  · exact .inr a

lemma Separated.back (e : PermEq t u) (a : Separated C u) : Separated C t := by
  rcases a with ⟨b,m⟩ | ⟨l,r,k,ml,mr⟩
  · exact .inl ⟨b,m.back e⟩
  · exact .inr ⟨l,r,e.trans k,ml,mr⟩

lemma Separated.atLive (a : Separated C t) (h : Good t) (hx : Live t x) (c : C x = b) :
    Mono C b t ∨ Parts C b t := by
  rcases a with ⟨d,m⟩ | k
  · exact .inl (((m x hx).symm.trans c) ▸ m)
  · cases b
    · exact .inr (k.flip h)
    · exact .inr k

lemma Parts.keep (e : PermEq t (.mix l r)) (mr : Mono C (!b) r)
    (a : Live t z) (c : C z = b) : Live l z := by
  have hz : Live (.mix l r) z := by rw [Live,e.sound.2.1]; exact a
  rcases live_mix.mp hz with h | h
  · exact h
  · have := (mr _ h).symm.trans c
    cases b <;> contradiction

lemma sep_pair (h : Good (.mix p q)) (mp : Mono C b p) {d : Bool} (mq : Mono C d q) :
    Separated C (.mix p q) := by
  by_cases e : b = d
  · subst d; exact .inl ⟨b,mp.mix mq⟩
  have n : d = !b := by cases b <;> cases d <;> simp_all
  exact Parts.sep (b := b) h ⟨p,q,.refl _,mp,n ▸ mq⟩

open PWS.LKStar.Units.Perm.Bracket in
lemma mix_three (h : Good (.mix p (.mix q r))) :
    PermEq (.mix p (.mix q r)) (.mix (.mix p q) r) :=
  mix_connected (a := .node (.leaf p) (.node (.leaf q) (.leaf r)))
    (b := .node (.node (.leaf p) (.leaf q)) (.leaf r)) h (by simp only [leaves, add_assoc])

open PWS.LKStar.Units.Perm.Bracket in
lemma mix_four (h : Good (.mix (.mix p q) (.mix u v))) :
    PermEq (.mix (.mix p q) (.mix u v)) (.mix (.mix p u) (.mix q v)) :=
  mix_connected (a := .node (.node (.leaf p) (.leaf q)) (.node (.leaf u) (.leaf v)))
    (b := .node (.node (.leaf p) (.leaf u)) (.node (.leaf q) (.leaf v))) h
    (by simp only [leaves]; ac_rfl)

lemma sep_add (h : Good (.mix p q)) (mp : Mono C b p) (a : Separated C q) :
    Separated C (.mix p q) := by
  rcases a with ⟨d,m⟩ | k
  · exact sep_pair h mp m
  have kb : Parts C b q := by
    cases b
    · exact k.flip h.mix.2
    · exact k
  obtain ⟨l,r,e,ml,mr⟩ := kb
  have v := e.mixR p
  exact Parts.sep (b := b) h ⟨_,_,v.trans (mix_three (v.good h)),mp.mix ml,mr⟩

lemma Separated.mix (h : Good (.mix p q)) (a : Separated C p) (d : Separated C q) :
    Separated C (.mix p q) := by
  rcases a with ⟨b,m⟩ | k
  · exact sep_add h m d
  rcases d with ⟨b,m⟩ | k'
  · have e := mix_swap h
    exact Separated.back e (sep_add (e.good h) m (.inr k))
  obtain ⟨l,r,e,ml,mr⟩ := k
  obtain ⟨u,v,f,mu,mv⟩ := k'
  have g := e.mix f
  exact .inr ⟨_,_,g.trans (mix_four (g.good h)),ml.mix mu,mr.mix mv⟩

def upUn (s : URule) (x z : Addr) := if z ∈ Inputs s x then x else z
def upAnd (i : ℕ) (x z : Addr) := if z = i :: x then x else z

lemma mono_un (h : Good (.un s x t)) (m : Mono (C ∘ upUn s x) (C x) t) :
    Mono C (C x) (.un s x t) := by
  intro z hz
  rcases (live_un h).mp hz with rfl | ⟨ne,k⟩
  · rfl
  · simpa [upUn,ne] using m z k

lemma mono_and (h : Good (.and x p q))
    (a : Mono (C ∘ upAnd 0 x) (C x) p) (d : Mono (C ∘ upAnd 1 x) (C x) q) :
    Mono C (C x) (.and x p q) := by
  intro z hz
  rcases (live_and h).mp hz with rfl | ⟨ne,k⟩ | ⟨ne,k⟩
  · rfl
  · simpa [upAnd,ne] using a z k
  · simpa [upAnd,ne] using d z k

lemma Mono.off {i : ℕ} (m : Mono (C ∘ upAnd i x) (!(C x)) t) : Mono C (!(C x)) t := by
  intro z hz
  have e := m z hz
  by_cases a : z = i :: x
  · simp [upAnd,a] at e
  · simpa [upAnd,a] using e

lemma sep_un (h : Good (.un s x t)) (a : Separated (C ∘ upUn s x) t) :
    Separated C (.un s x t) := by
  have act : ∀ z ∈ Inputs s x, Live t z := fun _ hz => URule.input_ne_none h.1.2.1 hz
  have col : ∀ z ∈ Inputs s x, (C ∘ upUn s x) z = C x := fun z hz => by simp [upUn,hz]
  obtain ⟨z,hz⟩ : ∃ z, z ∈ Inputs s x := by cases s <;> simp [Inputs,URule.digits]
  rcases a.atLive h.un (act z hz) (col z hz) with m | ⟨l,r,e,ml,mr⟩
  · exact .inl ⟨_,mono_un h m⟩
  have k := e.un s x
  have j := k.trans (un_into_mix (k.good h)
    (fun z hz => Parts.keep e mr (act z hz) (col z hz)))
  refine Parts.sep (b := C x) h ⟨_,_,j,mono_un (j.good h).mix.1 ml,?_⟩
  intro z hz
  by_cases i : z ∈ Inputs s x
  · have := (mr _ hz).symm.trans (col z i)
    simp at this
  · simpa [upUn,i] using mr z hz

lemma sep_and (h : Good (.and x p q))
    (a : Separated (C ∘ upAnd 0 x) p) (d : Separated (C ∘ upAnd 1 x) q) :
    Separated C (.and x p q) := by
  have hp : Live p (0 :: x) := h.1.2.2.1
  have hq : Live q (1 :: x) := h.1.2.2.2.1
  have e0 : (C ∘ upAnd 0 x) (0 :: x) = C x := by simp [upAnd]
  have e1 : (C ∘ upAnd 1 x) (1 :: x) = C x := by simp [upAnd]
  rcases a.atLive h.and.1 hp e0 with mp | ⟨l,r,e,ml,mr⟩ <;>
    rcases d.atLive h.and.2 hq e1 with mq | ⟨u,v,f,mu,mv⟩
  · exact .inl ⟨_,mono_and h mp mq⟩
  · have k := f.andR x p
    have j := k.trans (mix_out_right (k.good h) (Parts.keep f mv hq e1))
    exact Parts.sep (b := C x) h ⟨_,_,j,mono_and (j.good h).mix.1 mp mu,mv.off⟩
  · have k := e.andL x q
    have j := k.trans (mix_out_left (k.good h) (Parts.keep e mr hp e0))
    exact Parts.sep (b := C x) h ⟨_,_,j,mono_and (j.good h).mix.1 ml mq,mr.off⟩
  · have k := e.and f x
    have j := k.trans (mix_out_left (k.good h) (Parts.keep e mr hp e0))
    have i := j.trans ((mix_out_right (j.good h).mix.1 (Parts.keep f mv hq e1)).mixL r)
    have m := i.trans (.root (.mixAssoc (i.good h)))
    exact Parts.sep (b := C x) h
      ⟨_,_,m,mono_and (m.good h).mix.1 ml mu,mv.off.mix mr.off⟩

/-! A colour on wires is a useful witness to the compatibility of a colouring of slots.
Only labels which actually occur in the net constrain it. -/

abbrev NetAt (ι : Type) := Addr → Option (Val ι)

def Respects (N : NetAt ι) (C : Paint) : Prop :=
  ∀ z z' w w', w ∈ toksAt N z → w' ∈ toksAt N z' → w.1 = w'.1 → C z = C z'

def Painted (N : NetAt ι) (C : Paint) (D : ι → Bool) : Prop :=
  ∀ z w, w ∈ toksAt N z → D w.1 = C z

variable {N M : NetAt ι} {D : ι → Bool}

lemma Respects.paint (h : Respects N C) : ∃ D, Painted N C D := by
  classical
  let P (a : ι) := ∃ z w, w ∈ toksAt N z ∧ w.1 = a ∧ C z = true
  refine ⟨fun a => decide (P a), fun z w hw => ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff]
  exact ⟨fun ⟨y,v,hv,e,c⟩ => (h z y w v hw hv e.symm).trans c, fun c => ⟨z,w,hw,rfl,c⟩⟩

lemma Painted.respects (h : Painted N C D) : Respects N C := by
  intro z y a b ha hb e
  rw [← h z a ha, ← h y b hb, e]

lemma tok_live {f : t.Wire → ι} {w : Token ι} (h : w ∈ toksAt (annotate t f) z) : Live t z := by
  intro e
  rw [toksAt_of_none (annotate_eq_none.mpr e)] at h
  exact Multiset.notMem_zero _ h

lemma un_value (h : Good (.un s x t)) (f : t.Wire → ι) :
    ∃ v, s.net x (annotate t f) = some v := by
  apply Option.ne_none_iff_exists'.mp
  have a : annotate (.un s x t) f x ≠ none := fun e => h.un_seq (annotate_eq_none.mp e)
  simpa only [annotate,unOp_self] using a

lemma and_value (h : Good (.and x p q)) (f : (PT.and x p q).Wire → ι) :
    ∃ v, andNet x (annotate p (f ∘ Sum.inl)) (annotate q (f ∘ Sum.inr)) = some v := by
  apply Option.ne_none_iff_exists'.mp
  have a : annotate (.and x p q) f x ≠ none := fun e => h.and_self (annotate_eq_none.mp e)
  simpa only [annotate,andOp_self] using a

lemma tok_un (h : Good (.un s x t)) (f : t.Wire → ι) {w : Token ι}
    (a : w ∈ toksAt (annotate t f) z) :
    w ∈ toksAt (annotate (.un s x t) f) (upUn s x z) := by
  unfold upUn
  split
  next hz =>
    obtain ⟨v,e⟩ := un_value h f
    have eq : annotate (.un s x t) f x = some v := (unOp_self _ _).trans e
    rw [toksAt_of_some eq, Val.toks_net s e]
    obtain ⟨d,hd,rfl⟩ := mem_inputs.mp hz
    cases s <;> simp [URule.digits] at hd ⊢ <;>
      rcases hd with rfl | rfl <;> simp [a]
  next hz =>
    have n : z ≠ x := by rintro rfl; exact tok_live a h.1.2.2
    simpa only [toksAt,annotate,unOp_of_ne _ _ n hz] using a

lemma tok_andL (h : Good (.and x p q)) (f : (PT.and x p q).Wire → ι) {w : Token ι}
    (a : w ∈ toksAt (annotate p (f ∘ Sum.inl)) z) :
    w ∈ toksAt (annotate (.and x p q) f) (upAnd 0 x z) := by
  unfold upAnd
  split
  next e =>
    subst z
    obtain ⟨v,hv⟩ := and_value h f
    have eq : annotate (.and x p q) f x = some v := (andOp_self _ _ _).trans hv
    rw [toksAt_of_some eq, Val.toks_andNet hv]
    exact Multiset.mem_add.mpr (.inl a)
  next e => simpa only [toksAt,annotate_and_left h.1 (tok_live a) e] using a

lemma tok_andR (h : Good (.and x p q)) (f : (PT.and x p q).Wire → ι) {w : Token ι}
    (a : w ∈ toksAt (annotate q (f ∘ Sum.inr)) z) :
    w ∈ toksAt (annotate (.and x p q) f) (upAnd 1 x z) := by
  unfold upAnd
  split
  next e =>
    subst z
    obtain ⟨v,hv⟩ := and_value h f
    have eq : annotate (.and x p q) f x = some v := (andOp_self _ _ _).trans hv
    rw [toksAt_of_some eq, Val.toks_andNet hv]
    exact Multiset.mem_add.mpr (.inr a)
  next e => simpa only [toksAt,annotate_and_right h.1 (tok_live a) e] using a

lemma painted_ax {a : ℕ} {f : (PT.ax x y a).Wire → ι} (h : Good (.ax x y a))
    (c : Painted (annotate (.ax x y a) f) C D) : C x = C y := by
  change Unit → ι at f
  have ne : y ≠ x := Ne.symm h.1
  have pos := c x (f (),false) (by simp [toksAt, annotate, axOp, Val.toks_lit])
  have neg := c y (f (),true) (by simp [toksAt, annotate, axOp, ne, Val.toks_lit])
  exact pos.symm.trans neg

theorem separate (h : Good t) {f : t.Wire → ι} (c : Painted (annotate t f) C D) :
    Separated C t := by
  induction t generalizing C with
  | one x =>
    refine .inl ⟨C x, fun z hz => ?_⟩
    have : z = x := by simpa [Live, PT.concl, oneOp] using hz
    exact congrArg C this
  | ax x y a =>
    have e := painted_ax h c
    refine .inl ⟨C y, fun z hz => ?_⟩
    by_cases hx : z = x
    · exact hx ▸ e
    by_cases hy : z = y
    · exact congrArg C hy
    exact (hz (by simp [PT.concl,axOp,hx,hy])).elim
  | un s x t ih =>
    exact sep_un h (ih h.un (f := f) (fun _ _ hw => c _ _ (tok_un h f hw)))
  | and x p q ip iq =>
    exact sep_and h
      (ip h.and.1 (f := f ∘ Sum.inl) (fun _ _ hw => c _ _ (tok_andL h f hw)))
      (iq h.and.2 (f := f ∘ Sum.inr) (fun _ _ hw => c _ _ (tok_andR h f hw)))
  | mix p q ip iq =>
    refine Separated.mix h (ip h.mix.1 (f := f ∘ Sum.inl) ?_) (iq h.mix.2 (f := f ∘ Sum.inr) ?_)
    · intro z w hw
      exact c z w (by simpa only [toksAt,annotate_mix_left (tok_live hw)] using hw)
    · intro z w hw
      exact c z w (by simpa only [toksAt,annotate_mix_right h.1 (tok_live hw)] using hw)

def restrictTo {α : Type} (C : Paint) (b : Bool) (F : Addr → Option α) (z : Addr) :=
  if C z = b then F z else none

lemma restrict_mix {α : Type} {L R : Addr → Option α}
    (l : ∀ z, L z ≠ none → C z = true) (r : ∀ z, R z ≠ none → C z = false) :
    L = restrictTo C true (mixOp L R) ∧ R = restrictTo C false (mixOp L R) := by
  constructor <;> funext z <;> cases e : C z
  all_goals
    first
    | have k : L z = none := by by_contra n; exact Bool.false_ne_true (e.symm.trans (l z n))
      simp [restrictTo,mixOp,e,k]
    | have k : R z = none := by by_contra n; exact Bool.false_ne_true ((r z n).symm.trans e)
      simp [restrictTo,mixOp,e,k]

/-- MIX. The true part goes on the left. A label is used in exactly one of the
subproofs, but we keep the same ambient label type on both sides. -/
theorem separateMix (h : Good t) {f : t.Wire → ι} (hf : Function.Injective f)
    (c : Respects (annotate t f) C)
    (a : ∃ z, Live t z ∧ C z = true) (d : ∃ z, Live t z ∧ C z = false) :
    ∃ l r, PermEq t (.mix l r) ∧
      Proves l (restrictTo C true t.concl) ∧ Proves r (restrictTo C false t.concl) ∧
      ∃ g : (PT.mix l r).Wire → ι, Function.Injective g ∧ annotate (.mix l r) g = annotate t f ∧
        annotate l (g ∘ Sum.inl) = restrictTo C true (annotate t f) ∧
        annotate r (g ∘ Sum.inr) = restrictTo C false (annotate t f) := by
  obtain ⟨D,hD⟩ := c.paint
  rcases separate h hD with ⟨b,m⟩ | ⟨l,r,e,ml,mr⟩
  · obtain ⟨x,hx,cx⟩ := a
    obtain ⟨y,hy,cy⟩ := d
    exact (Bool.false_ne_true (cy.symm.trans ((m _ hy).trans ((m _ hx).symm.trans cx)))).elim
  have hg := (e.good h).mix
  obtain ⟨g,gi,ge⟩ := e.labels hf
  have k : l.concl = restrictTo C true t.concl ∧ r.concl = restrictTo C false t.concl := by
    rw [← e.sound.2.1]
    exact restrict_mix ml mr
  refine ⟨l,r,e,⟨hg.1.1,k.1,k.1 ▸ hg.1.2⟩,⟨hg.2.1,k.2,k.2 ▸ hg.2.2⟩,g,gi,ge,?_⟩
  rw [← ge]
  exact restrict_mix (L := annotate l (g ∘ Sum.inl)) (R := annotate r (g ∘ Sum.inr))
    (fun z n => ml z (fun h => n (annotate_eq_none.mpr h)))
    (fun z n => mr z (fun h => n (annotate_eq_none.mpr h)))

/-! ## F∨ and the common unary exposure step for FC -/

/-- A disjunction records the rule including any missing disjunct. At a sum the
outer inference is a contraction precisely when the sum is nontrivial. -/
def headRule : Val ι → Option URule
  | ⟨.top, _⟩ | ⟨.bot, _⟩ => none
  | ⟨.lit _ _, u⟩ => if u.terms.card = 1 then none else some .ctr
  | ⟨.conj _ _, u⟩ => if u.terms.card = 1 then none else some .ctr
  | ⟨.disj _ B, .left _⟩ => some (.or₀ B)
  | ⟨.disj A _, .right _⟩ => some (.or₁ A)
  | ⟨.disj _ _, .both ..⟩ => some .or₂

lemma plus_card_ne_one {α : Type} (a b : Expansion α) :
    (a.plus b).terms.card ≠ 1 := by
  have := Multiset.card_pos.mpr a.nonempty
  have := Multiset.card_pos.mpr b.nonempty
  rw [Expansion.plus, Multiset.card_add]
  omega

lemma head_ctr {a b v : Val ι} (e : ctrVal a b = some v) : headRule v = some .ctr := by
  obtain ⟨A,a⟩ := a
  obtain ⟨B,b⟩ := b
  by_cases h : B = A
  · subst B
    rw [ctrVal_same] at e
    cases A <;> cases e <;> exact ite_eq_right (plus_card_ne_one a b)
  · rw [ctrVal_ne _ _ h] at e; contradiction

lemma head_un {v : Val ι} (e : s.net x N = some v) : headRule v = some s := by
  cases s with
  | or₀ _ | or₁ _ =>
    simp only [URule.net, Option.map_eq_some_iff] at e
    obtain ⟨w,_,rfl⟩ := e
    rfl
  | or₂ =>
    simp only [URule.net] at e
    split at e
    · cases e; rfl
    · contradiction
  | ctr =>
    simp only [URule.net] at e
    split at e
    · exact head_ctr e
    · contradiction

lemma head_and (a b : Val ι) : headRule (andVal a b) = none := by
  simp [headRule,andVal,Expansion.one]

lemma side_un (h : Good (.un s x t)) (a : Live (.un s x t) y) (n : y ≠ x)
    (f : t.Wire → ι) : annotate (.un s x t) f y = annotate t f y :=
  unOp_of_ne _ _ n (((live_un h).mp a).resolve_left n).1

lemma read_live {f : t.Wire → ι} {v : Val ι} (e : annotate t f x = some v) : Live t x :=
  fun n => by rw [annotate_eq_none.mpr n] at e; contradiction

lemma read_un {f : t.Wire → ι} :
    annotate (.un s x t) f x = s.net x (annotate t f) := unOp_self _ _

lemma read_and {f : (PT.and x p q).Wire → ι} :
    annotate (.and x p q) f x = andNet x (annotate p (f ∘ Sum.inl))
      (annotate q (f ∘ Sum.inr)) := andOp_self _ _ _

/-- Move a selected unary introduction to the last position. This step changes
neither the partition at a contraction nor the names of any of the other roots. -/
lemma exposeUnary (h : Good t) {f : t.Wire → ι} {v : Val ι}
    (e : annotate t f x = some v) (k : headRule v = some s) :
    ∃ u, PermEq t (.un s x u) := by
  have a := read_live e
  induction t with
  | one y =>
    simp only [annotate,oneOp] at e
    split at e <;> cases e
    contradiction
  | ax y z n =>
    simp only [annotate,axOp] at e
    split_ifs at e <;> cases e <;> simp [headRule,Expansion.one] at k
  | un r y t ih =>
    by_cases n : x = y
    · subst y
      have rs := Option.some.inj ((head_un (read_un.symm.trans e)).symm.trans k)
      subst r
      exact ⟨_,.refl _⟩
    have d := h.indep h.un_seq a (Ne.symm n)
    have et := (side_un h a n f).symm.trans e
    obtain ⟨u,b⟩ := ih h.un et (read_live et)
    have j := b.un r y
    exact ⟨_,j.trans (.root (.uu d (j.good h)))⟩
  | and y p q ip iq =>
    by_cases n : x = y
    · subst y
      have hv := read_and.symm.trans e
      simp only [andNet,andV] at hv
      split at hv
      · cases hv; rw [head_and] at k; contradiction
      · contradiction
    have d := h.indep h.and_self a (Ne.symm n)
    rcases ((live_and h).mp a).resolve_left n with ⟨ne,hp⟩ | ⟨ne,hq⟩
    · have et := (annotate_and_left h.1 (f := f) hp ne).symm.trans e
      obtain ⟨u,b⟩ := ip h.and.1 et hp
      have j := b.andL y q
      exact ⟨_,j.trans (.root (.andL d (j.good h)))⟩
    · have et := (annotate_and_right h.1 (f := f) hq ne).symm.trans e
      obtain ⟨u,b⟩ := iq h.and.2 et hq
      have j := b.andR y p
      exact ⟨_,j.trans (.root (.andR d (j.good h)))⟩
  | mix p q ip iq =>
    rcases live_mix.mp a with hp | hq
    · obtain ⟨u,b⟩ := ip h.mix.1 ((annotate_mix_left (f := f) hp).symm.trans e) hp
      have j := b.mixL q
      exact ⟨_,j.trans (.root (.mixL (j.good h)))⟩
    · obtain ⟨u,b⟩ := iq h.mix.2 ((annotate_mix_right h.1 (f := f) hq).symm.trans e) hq
      have j := b.mixR p
      exact ⟨_,j.trans (.root (.mixR (j.good h)))⟩

/-- F∨, in a form that also identifies the inputs with those in any proposed
premise net M computing the required disjunction. -/
theorem forceOr (h : Good t) {f : t.Wire → ι} (hf : Function.Injective f)
    (hs : s ≠ .ctr) (e : annotate t f x = s.net x M) (a : Live t x) :
    ∃ u, PermEq t (.un s x u) ∧ ∃ g : u.Wire → ι, Function.Injective g ∧
      annotate (.un s x u) g = annotate t f ∧
      ∀ i ∈ s.digits, annotate u g (i :: x) = M (i :: x) := by
  obtain ⟨v,hv⟩ := Option.ne_none_iff_exists'.mp
    (show annotate t f x ≠ none from fun n => a (annotate_eq_none.mp n))
  obtain ⟨u,k⟩ := exposeUnary h hv (head_un (e.symm.trans hv))
  obtain ⟨g,gi,ge⟩ := k.labels hf
  have en := read_un.symm.trans ((congrFun ge x).trans e)
  exact ⟨u,k,g,gi,ge, URule.or_inputs hs
    (fun z => by have := en.trans (e.symm.trans hv); rw [z] at this; contradiction) en⟩

theorem exposeOr (h : Good t) {f : t.Wire → ι} (hf : Function.Injective f)
    {A B : Formula} (a : t.concl x = some (.disj A B)) :
    ∃ s u, s ≠ .ctr ∧ PermEq t (.un s x u) ∧ ∃ g : u.Wire → ι,
      Function.Injective g ∧ annotate (.un s x u) g = annotate t f ∧
      (annotate t f x).bind headRule = some s := by
  have eq := (fst_annotate t f x).trans a
  obtain ⟨⟨A',v⟩,hv,e⟩ := Option.map_eq_some_iff.mp eq
  change A' = .disj A B at e
  subst A'
  have : ∃ s, s ≠ .ctr ∧ headRule (ι := ι) ⟨.disj A B,v⟩ = some s := by
    cases v
    · exact ⟨.or₀ B,by simp,rfl⟩
    · exact ⟨.or₁ A,by simp,rfl⟩
    · exact ⟨.or₂,by simp,rfl⟩
  obtain ⟨s,hs,k⟩ := this
  obtain ⟨u,b⟩ := exposeUnary h hv k
  obtain ⟨g,gi,ge⟩ := b.labels hf
  exact ⟨s,u,hs,b,g,gi,ge,by rw [hv]; exact k⟩

/-! ## FC. Gathering a block of contractions -/

def PT.nodes : PT → ℕ
  | .one _ => 1
  | .ax .. => 1
  | .un _ _ t => t.nodes + 1
  | .mix p q | .and _ p q => p.nodes + q.nodes + 1

lemma PT.nodes_readdress (a : Addr → Addr) (t : PT) :
    (t.readdress a).nodes = t.nodes := by
  induction t <;> simp_all [PT.readdress, PT.nodes]

lemma PermEq.nodes (e : PermEq t u) : t.nodes = u.nodes := by
  induction e with
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ik => exact ih.trans ik
  | rel _ _ e =>
    induction e with
    | root k =>
      cases k <;> simp only [PT.nodes, PT.nodes_readdress] <;> omega
    | _ => simp_all only [PT.nodes]

lemma annotate_un_congr {f : t.Wire → ι} {g : u.Wire → ι}
    (e : annotate t f = annotate u g) (s : URule) (x : Addr) :
    annotate (.un s x t) f = annotate (.un s x u) g := by
  exact congrArg (fun N => unOp s x (s.net x N) N) e

/-- Read a block from the conclusion towards the axioms. Processing a marked slot
replaces it by both of its children. At the top all remaining marked sums are trivial. -/
inductive Block (ι : Type) : Set Addr → (t : PT) → (t.Wire → ι) → Prop
  | stop {O t f} :
      (∀ z ∈ O, (annotate t f z).bind headRule ≠ some .ctr) → Block ι O t f
  | next {O x t f} : x ∈ O →
      Block ι (insert (2 :: x) (insert (3 :: x) (O \ {x}))) t f →
      Block ι O (.un .ctr x t) f

/-- Gather all marked contractions. Each use of exposeUnary commutes one
contraction through independent rules. The number of nodes above the block drops. -/
theorem gather (O : Set Addr) (t : PT) (h : Good t) (f : t.Wire → ι)
    (hf : Function.Injective f) :
    ∃ u, PermEq t u ∧ ∃ g : u.Wire → ι, Function.Injective g ∧
      annotate u g = annotate t f ∧ Block ι O u g := by
  by_cases e : ∀ z ∈ O, (annotate t f z).bind headRule ≠ some .ctr
  · exact ⟨t,.refl _,f,hf,rfl,.stop e⟩
  push Not at e
  obtain ⟨x,hx,he⟩ := e
  obtain ⟨v,hv,k⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨u,a⟩ := exposeUnary h hv k
  obtain ⟨g,gi,ge⟩ := a.labels hf
  obtain ⟨w,b,j,ji,je,hb⟩ :=
    gather (insert (2 :: x) (insert (3 :: x) (O \ {x}))) u (a.good h).un g gi
  exact ⟨_,a.trans (b.un .ctr x),j,ji,(annotate_un_congr je .ctr x).trans ge,.next hx hb⟩
termination_by t.nodes
decreasing_by rw [a.nodes, PT.nodes]; omega

lemma gather_first (h : Good t) {f : t.Wire → ι} (hf : Function.Injective f)
    (k : (annotate t f x).bind headRule = some .ctr) :
    ∃ u, PermEq t (.un .ctr x u) ∧ ∃ g : u.Wire → ι, Function.Injective g ∧
      annotate (.un .ctr x u) g = annotate t f := by
  obtain ⟨w,a,g,gi,ge,hb⟩ := gather {x} t h f hf
  rw [← ge] at k
  cases hb with
  | stop he => exact (he x rfl k).elim
  | next hx _ =>
    have e := Set.mem_singleton_iff.mp hx
    subst_vars
    exact ⟨_,a,_,gi,ge⟩

/-! Both sorts of sums use the same regrouping argument. -/
namespace Bracket

variable {α : Type}

def total : Bracket α → Expansion α
  | .leaf a => .one a
  | .node l r => l.total.plus r.total

lemma total_terms (a : Bracket α) : a.total.terms = a.leaves := by
  induction a with
  | leaf => rfl
  | node a b ia ib => exact congrArg₂ (· + ·) ia ib

lemma total_eq {a b : Bracket α} (h : a.leaves = b.leaves) : a.total = b.total :=
  (Expansion.mk.injEq _ _ _ _).mpr ((total_terms a).trans (h.trans (total_terms b).symm))

lemma ofExpansion (s : Expansion α) : ∃ a : Bracket α, a.total = s := by
  obtain ⟨s,n⟩ := s
  induction s using Multiset.induction_on with
  | empty => contradiction
  | cons x m ih =>
    by_cases e : m = 0
    · subst m; exact ⟨.leaf x,rfl⟩
    obtain ⟨a,ha⟩ := ih e
    refine ⟨.node (.leaf x) a,?_⟩
    rw [total,ha]
    apply (Expansion.mk.injEq _ _ _ _).mpr
    exact Multiset.singleton_add _ _

end Bracket

/-- The two possible sorts of witnesses at an expansion root. -/
inductive Packing (ι : Type) : (α : Type) → (Expansion α → Val ι) → Prop
  | lit (a : ℕ) (b : Bool) : Packing ι ι (fun s => ⟨.lit a b,s⟩)
  | conj (A B : Formula) : Packing ι (Tree ι A × Tree ι B) (fun s => ⟨.conj A B,s⟩)

variable {α : Type} {pack : Expansion α → Val ι}

lemma Packing.plus (k : Packing ι α pack) (a b : Expansion α) :
    ctrVal (pack a) (pack b) = some (pack (a.plus b)) := by
  cases k <;> exact ctrVal_same _ _ _

lemma Packing.split (k : Packing ι α pack) {a : Expansion α}
    (e : URule.ctr.net x N = some (pack a)) :
    ∃ l r, N (2 :: x) = some (pack l) ∧ N (3 :: x) = some (pack r) ∧ a = l.plus r := by
  rw [net_ctr] at e
  rcases e2 : N (2 :: x) with _ | ⟨A,u⟩ <;> rcases e3 : N (3 :: x) with _ | ⟨B,v⟩ <;>
    rw [e2,e3] at e
  all_goals try contradiction
  by_cases h : B = A
  · subst B
    rw [ctrOpt_mk] at e
    obtain ⟨s,hs,hv⟩ := Option.map_eq_some_iff.mp e
    cases k <;> cases hv <;> cases hs <;> exact ⟨_,_,rfl,rfl,rfl⟩
  · have := ctrVal_ne u v h
    change ctrVal _ _ = _ at e
    rw [this] at e
    contradiction

/-- A requested ordered pair of input annotations, with the labelling carried
through the entire permutation. -/
def SplitAt (t : PT) (f : t.Wire → ι) (x : Addr) (a b : Val ι) : Prop :=
  ∃ u, PermEq t (.un .ctr x u) ∧ ∃ g : u.Wire → ι, Function.Injective g ∧
    annotate (.un .ctr x u) g = annotate t f ∧
    annotate u g (2 :: x) = some a ∧ annotate u g (3 :: x) = some b

private lemma read_shift (σ : Addr ≃ Addr) (u : PT)
    (hs : ∀ y, u.Principals y → ∀ d, σ (d :: y) = d :: σ y) (g : u.Wire → ι) (z : Addr) :
    annotate (u.readdress σ) (g ∘ PT.readdressWire σ u) z = annotate u g (σ.symm z) := by
  rw [annotate_readdress σ u hs]
  exact congrFun (annotate_congr (fun i => congrArg g ((PT.readdressWire σ u).apply_symm_apply i))) _

private lemma comm_admissible (h : Good (.un .ctr x u)) :
    ∀ y, u.Principals y → ∀ d, commMap x (d :: y) = d :: commMap x y := by
  intro y hy d
  have hy' := h.not_principal_above (d := 2) (by simp [URule.digits]) hy
  refine stemMap_cons x commR y d (fun w hw => commR_append _ d ?_)
    (fun e => hy' (e ▸ List.suffix_cons d y))
  intro h0
  rw [List.reverse_eq_nil_iff] at h0
  subst h0
  exact hy' (by simp [hw])

private lemma assoc_admissible (h : Good (.un .ctr x (.un .ctr (2 :: x) u))) :
    ∀ y, u.Principals y → ∀ d, assocMap x (d :: y) = d :: assocMap x y := by
  intro y hy d
  have hy' := h.un.not_principal_above (d := 2) (by simp [URule.digits]) hy
  refine stemMap_cons x assocR y d (fun w hw => assocR_append _ d ?_ ?_)
    (fun e => hy' ((e ▸ List.suffix_cons d y).trans (List.suffix_cons 2 x)))
  · intro h0
    rw [List.reverse_eq_nil_iff] at h0
    subst h0
    exact hy' (by simp [hw])
  · intro h0
    have hw' : w = [2] := by simpa using congrArg List.reverse h0
    subst w
    exact hy' (by simp [hw])

variable {a b c : Val ι} {f : t.Wire → ι}

lemma SplitAt.flip (h : Good t) (e : SplitAt t f x a b) : SplitAt t f x b a := by
  obtain ⟨u,k,g,gi,ge,g2,g3⟩ := e
  have hg := k.good h
  let j := PT.readdressWire (commMap x) u
  have rd := read_shift _ u (comm_admissible hg) g
  refine ⟨_,k.trans (.root (.ctrComm hg)),g ∘ j,gi.comp j.injective,?_,?_,?_⟩
  · refine ((sound_ctrComm hg).2 ι (g ∘ j)).trans (Eq.trans ?_ ge)
    exact annotate_congr (fun i => congrArg g (j.apply_symm_apply i))
  · exact (rd _).trans (by rw [commMap_symm_two,g3])
  · exact (rd _).trans (by rw [commMap_symm_three,g2])

private lemma read_sibling (x : Addr) (g : t.Wire → ι) :
    annotate (.un .ctr (2 :: x) t) g (3 :: x) = annotate t g (3 :: x) := by
  exact unOp_of_ne _ _ (by simp) (by
    rw [mem_ctr_inputs]
    exact fun e => e.elim (ne_of_length_ne (by simp)) (ne_of_length_ne (by simp)))

private lemma read_sibling' (x : Addr) (g : t.Wire → ι) :
    annotate (.un .ctr (3 :: x) t) g (2 :: x) = annotate t g (2 :: x) := by
  exact unOp_of_ne _ _ (by simp) (by
    rw [mem_ctr_inputs]
    exact fun e => e.elim (ne_of_length_ne (by simp)) (ne_of_length_ne (by simp)))

/-- With parent and left child adjacent, one associativity step produces the
specified new inputs. Every descendant is transported by the existing assocMap. -/
private lemma turn (h : Good (.un .ctr x (.un .ctr (2 :: x) t)))
    (hf : Function.Injective f) {d : Val ι} (bc : ctrVal b c = some d)
    (ha : annotate t f (2 :: 2 :: x) = some a)
    (hb : annotate t f (3 :: 2 :: x) = some b)
    (hc : annotate t f (3 :: x) = some c) :
    SplitAt (.un .ctr x (.un .ctr (2 :: x) t)) f x a d := by
  let j := PT.readdressWire (assocMap x) t
  have rd := read_shift _ t (assoc_admissible h) f
  refine ⟨_,.root (.ctrAssoc h),f ∘ j,hf.comp j.injective,?_,?_,?_⟩
  · refine ((sound_ctrAssoc h).2 ι (f ∘ j)).trans ?_
    exact annotate_congr (fun i => congrArg f (j.apply_symm_apply i))
  · exact (read_sibling' x (f ∘ j)).trans ((rd _).trans (by rw [assocMap_symm_2,ha]))
  · refine read_un.trans ?_
    change URule.ctr.net (3 :: x) (annotate (t.readdress (assocMap x)) (f ∘ j)) = _
    unfold j
    rw [net_ctr,rd,rd,assocMap_symm_23,assocMap_symm_33,hb,hc]
    exact bc

lemma SplitAt.back {g : u.Wire → ι} (e : PermEq t u) (he : annotate u g = annotate t f)
    (k : SplitAt u g x a b) : SplitAt t f x a b := by
  obtain ⟨w,j,l,li,le,h2,h3⟩ := k
  exact ⟨_,e.trans j,l,li,le.trans he,h2,h3⟩

/-- Only the immediate split is prescribed. A leaf has no split to impose. -/
private def Displays (t : PT) (f : t.Wire → ι) (x : Addr) (pack : Expansion α → Val ι) :
    Bracket α → Prop
  | .leaf _ => True
  | .node l r => SplitAt t f x (pack l.total) (pack r.total)

private def Smaller (n : ℕ) (pack : Expansion α → Val ι) : Prop :=
  ∀ (u : PT), u.nodes < n → Good u → ∀ (g : u.Wire → ι), Function.Injective g →
    ∀ (y : Addr) (l r : Bracket α),
      annotate u g y = some (pack (l.total.plus r.total)) →
      SplitAt u g y (pack l.total) (pack r.total)

/-- Lift the combinatorial AC proof one step at a time. Changes internal to one
child keep the requested split. For a root rotation, first expose the required
left child at the top of the remaining block, commuting past the other copies. -/
private lemma regroup (h : Good t) (k : Packing ι α pack)
    (ih : Smaller t.nodes pack) {a b : Bracket α} (e : a.AC b) :
    Displays t f x pack a → Displays t f x pack b := by
  induction e with
  | refl => exact id
  | comm => exact fun z => SplitAt.flip h z
  | left _ w _ | right _ w _ =>
    simp only [Displays, Bracket.total_eq w.same, imp_self]
  | trans _ _ i j => exact fun z => j (i z)
  | assoc a b c =>
    rintro ⟨u,d,g,gi,ge,g2,g3⟩
    have hg := d.good h
    have lt : u.nodes < t.nodes := by rw [d.nodes,PT.nodes]; omega
    obtain ⟨v,j,m,mi,me,m2,m3⟩ := ih u lt hg.un g gi (2 :: x) a b g2
    have dc := d.trans (j.un .ctr x)
    have e := (annotate_un_congr me .ctr x).trans ge
    have mc := (read_sibling x m).symm.trans ((congrFun me _).trans g3)
    exact SplitAt.back dc e (turn (dc.good h) mi (k.plus b.total c.total) m2 m3 mc)

private theorem exposeTree (k : Packing ι α pack) (t : PT) (h : Good t)
    (f : t.Wire → ι) (hf : Function.Injective f) (x : Addr) (l r : Bracket α)
    (e : annotate t f x = some (pack (l.total.plus r.total))) :
    SplitAt t f x (pack l.total) (pack r.total) := by
  have ih : Smaller t.nodes pack := by
    intro u lt hu g gi y a b en
    exact exposeTree k u hu g gi y a b en
  have key : (annotate t f x).bind headRule = some .ctr := by
    rw [e]
    exact head_ctr (k.plus l.total r.total)
  obtain ⟨u,d,g,gi,ge⟩ := gather_first h hf key
  have he := read_un.symm.trans ((congrFun ge x).trans e)
  obtain ⟨m,n,hm,hn,eq⟩ := k.split he
  obtain ⟨a,rfl⟩ := Bracket.ofExpansion m
  obtain ⟨b,rfl⟩ := Bracket.ofExpansion n
  have el : (Bracket.node a b).leaves = (Bracket.node l r).leaves := by
    rw [← Bracket.total_terms, ← Bracket.total_terms, Bracket.total, Bracket.total, eq]
  exact regroup (f := f) (x := x) h k ih (Bracket.connected el) ⟨u,d,g,gi,ge,hm,hn⟩
termination_by t.nodes

/-- FC. The two nonempty multisets are ordered. Each conjunction witness remains
an indivisible pair of annotated subtrees. -/
theorem forceCtr (h : Good t) (hf : Function.Injective f) (k : Packing ι α pack)
    (l r : Expansion α) (e : annotate t f x = some (pack (l.plus r))) :
    SplitAt t f x (pack l) (pack r) := by
  obtain ⟨a,rfl⟩ := Bracket.ofExpansion l
  obtain ⟨b,rfl⟩ := Bracket.ofExpansion r
  exact exposeTree k t h f hf x a b e

/-- The version using the two slots of a proposed last contraction. -/
theorem forceCtrInputs (h : Good t) (hf : Function.Injective f)
    (e : annotate t f x = URule.ctr.net x M) (a : Live t x) :
    ∃ u, PermEq t (.un .ctr x u) ∧ ∃ g : u.Wire → ι, Function.Injective g ∧
      annotate (.un .ctr x u) g = annotate t f ∧
      ∀ i ∈ URule.ctr.digits, annotate u g (i :: x) = M (i :: x) := by
  have hn : URule.ctr.net x M ≠ none := fun n => a (annotate_eq_none.mp (e.trans n))
  rw [net_ctr] at hn e
  rcases h2 : M (2 :: x) with _ | ⟨A,l⟩ <;> rcases h3 : M (3 :: x) with _ | ⟨B,r⟩ <;>
    rw [h2,h3] at hn e
  all_goals try exact (hn rfl).elim
  by_cases he : B = A
  · subst B
    have target : SplitAt t f x ⟨A,l⟩ ⟨A,r⟩ := by
      cases A with
      | lit n b => exact forceCtr h hf (.lit n b) l r (e.trans (ctrVal_same _ _ _))
      | conj A B => exact forceCtr h hf (.conj A B) l r (e.trans (ctrVal_same _ _ _))
      | top | bot => exact (hn (ctrVal_same _ _ _)).elim
      | disj A B => exact (hn (ctrVal_same _ _ _)).elim
    obtain ⟨u,d,g,gi,ge,g2,g3⟩ := target
    refine ⟨u,d,g,gi,ge,fun i hi => ?_⟩
    simp [URule.digits] at hi
    rcases hi with rfl | rfl
    · exact g2.trans h2.symm
    · exact g3.trans h3.symm
  · exact (hn (ctrVal_ne l r he)).elim

/-! ## AND. Bringing a specified tensor and its ordered partition to the end -/

lemma un_into_andL (h : Good (.un s y (.and x p q))) (d : Indep x y)
    (a : ∀ z ∈ Inputs s y, Live p z) :
    PermEq (.un s y (.and x p q)) (.and x (.un s y p) q) := by
  obtain ⟨⟨wp,wq,p0,q1,px,qx,hpq⟩,hs,ny⟩ := id h.1
  rw [and_concl_of_ne d.symm.ne (d.symm.ne_cons 0) (d.symm.ne_cons 1),
    Option.or_eq_none_iff] at ny
  have nq : ∀ z ∈ Inputs s y, q.concl z = none :=
    fun z hz => (hpq z).resolve_left (a z hz)
  have ue : s.seq y (PT.and x p q).concl = s.seq y p.concl := by
    apply s.seq_congr
    intro i hi
    rw [and_concl_of_ne (d.symm.cons_ne i) (d.symm.cons_ne_cons i 0)
      (d.symm.cons_ne_cons i 1),or_eq_left (nq _ (mem_inputs.mpr ⟨i,hi,rfl⟩))]
  have h0 : (PT.un s y p).concl (0 :: x) = p.concl (0 :: x) :=
    unOp_of_ne _ _ (d.cons_ne 0) (d.cons_not_mem_inputs 0)
  have eq : (PT.un s y (.and x p q)).concl = (PT.and x (.un s y p) q).concl := by
    have av : andSeq x (PT.un s y p).concl q.concl = andSeq x p.concl q.concl :=
      andV_congr _ h0 rfl
    change unOp s y (s.seq y (PT.and x p q).concl) _ =
      andOp x (andSeq x (PT.un s y p).concl q.concl) _ _
    rw [av,ue]
    exact unOp_andOp_left d _ _ _ _ ny.2 nq
  refine PermEq.symm (.root (.andL d ⟨⟨⟨wp,ue ▸ hs,ny.1⟩,wq,h0 ▸ p0,q1,
    (unOp_of_ne _ _ d.ne (d.not_mem_inputs s)).trans px,qx,?_⟩,eq ▸ h.2⟩))
  intro z
  by_cases hz : q.concl z = none
  · exact .inr hz
  have ne : z ≠ y := fun e => hz (e.symm ▸ ny.2)
  exact .inl (by simp [PT.concl,unOp,ne,(hpq z).resolve_right hz])

lemma un_into_andR (h : Good (.un s y (.and x p q))) (d : Indep x y)
    (a : ∀ z ∈ Inputs s y, Live q z) :
    PermEq (.un s y (.and x p q)) (.and x p (.un s y q)) := by
  obtain ⟨⟨wp,wq,p0,q1,px,qx,hpq⟩,hs,ny⟩ := id h.1
  rw [and_concl_of_ne d.symm.ne (d.symm.ne_cons 0) (d.symm.ne_cons 1),
    Option.or_eq_none_iff] at ny
  have np : ∀ z ∈ Inputs s y, p.concl z = none :=
    fun z hz => (hpq z).resolve_right (a z hz)
  have ue : s.seq y (PT.and x p q).concl = s.seq y q.concl := by
    apply s.seq_congr
    intro i hi
    rw [and_concl_of_ne (d.symm.cons_ne i) (d.symm.cons_ne_cons i 0)
      (d.symm.cons_ne_cons i 1),or_eq_right (np _ (mem_inputs.mpr ⟨i,hi,rfl⟩))]
  have h1 : (PT.un s y q).concl (1 :: x) = q.concl (1 :: x) :=
    unOp_of_ne _ _ (d.cons_ne 1) (d.cons_not_mem_inputs 1)
  have eq : (PT.un s y (.and x p q)).concl = (PT.and x p (.un s y q)).concl := by
    have av : andSeq x p.concl (PT.un s y q).concl = andSeq x p.concl q.concl :=
      andV_congr _ rfl h1
    change unOp s y (s.seq y (PT.and x p q).concl) _ =
      andOp x (andSeq x p.concl (PT.un s y q).concl) _ _
    rw [av,ue]
    exact unOp_andOp_right d _ _ _ _ ny.1 np
  refine PermEq.symm (.root (.andR d ⟨⟨wp,⟨wq,ue ▸ hs,ny.2⟩,p0,h1 ▸ q1,px,
    (unOp_of_ne _ _ d.ne (d.not_mem_inputs s)).trans qx,?_⟩,eq ▸ h.2⟩))
  intro z
  by_cases hz : p.concl z = none
  · exact .inl hz
  have ne : z ≠ y := fun e => hz (e.symm ▸ ny.1)
  exact .inr (by simp [PT.concl,unOp,ne,(hpq z).resolve_left hz])

/-- The selected conjunction can be made last, with every premise root on its
assigned side. The labels will be transported once along the resulting path. -/
def Ends (C : Paint) (x : Addr) (t : PT) : Prop :=
  ∃ l r, PermEq t (.and x l r) ∧ Mono C true l ∧ Mono C false r

lemma Ends.back (e : PermEq t u) (k : Ends C x u) : Ends C x t := by
  obtain ⟨l,r,z,ml,mr⟩ := k
  exact ⟨l,r,e.trans z,ml,mr⟩

lemma Ends.addMono {b : Bool} (k : Ends C x t) (h : Good (.mix t u)) (m : Mono C b u) :
    Ends C x (.mix t u) := by
  obtain ⟨l,r,e,ml,mr⟩ := k
  have j := e.mixL u
  cases b
  · exact ⟨_,_,j.trans (mix_into_right (j.good h)),ml,mr.mix m⟩
  · exact ⟨_,_,j.trans (mix_into_left (j.good h)),ml.mix m,mr⟩

lemma Ends.add (k : Ends C x t) (h : Good (.mix t u)) (m : Separated C u) :
    Ends C x (.mix t u) := by
  rcases m with ⟨_,mu⟩ | ⟨l,r,e,ml,mr⟩
  · exact k.addMono h mu
  have j := e.mixR t
  have i := j.trans (mix_three (j.good h))
  have hg := i.good h
  exact Ends.back i ((k.addMono hg.mix.1 ml).addMono hg mr)

lemma ends_here (h : Good (.and x p q)) (cl : C (0 :: x) = true) (cr : C (1 :: x) = false)
    (a : Separated C p) (b : Separated C q) : Ends C x (.and x p q) := by
  have hp : Live p (0 :: x) := h.1.2.2.1
  have hq : Live q (1 :: x) := h.1.2.2.2.1
  rcases a.atLive h.and.1 hp cl with mp | ⟨l,r,e,ml,mr⟩ <;>
    rcases b.atLive h.and.2 hq cr with mq | ⟨u,v,f,mu,mv⟩
  · exact ⟨_,_,.refl _,mp,mq⟩
  · have k := f.andR x p
    have j := k.trans (mix_out_right (k.good h) (Parts.keep f mv hq cr))
    exact Ends.back j ((show Ends C x (.and x p u) from ⟨_,_,.refl _,mp,mu⟩).addMono (j.good h) mv)
  · have k := e.andL x q
    have j := k.trans (mix_out_left (k.good h) (Parts.keep e mr hp cl))
    exact Ends.back j ((show Ends C x (.and x l q) from ⟨_,_,.refl _,ml,mq⟩).addMono (j.good h) mr)
  · have k := e.and f x
    have j := k.trans (mix_out_left (k.good h) (Parts.keep e mr hp cl))
    have i := j.trans ((mix_out_right (j.good h).mix.1 (Parts.keep f mv hq cr)).mixL r)
    have hh := i.good h
    have base : Ends C x (.and x l u) := ⟨_,_,.refl _,ml,mu⟩
    exact Ends.back i ((base.addMono hh.mix.1 mv).addMono hh mr)

lemma Mono.off_un (m : Mono (C ∘ upUn s y) (!(C y)) t) : Mono C (!(C y)) t := by
  intro z hz
  have e := m z hz
  by_cases a : z ∈ Inputs s y
  · simp [upUn,a] at e
  · simpa [upUn,a] using e

lemma ends_un (h : Good (.un s y t)) (d : Indep x y)
    (k : Ends (C ∘ upUn s y) x t) : Ends C x (.un s y t) := by
  obtain ⟨l,r,e,ml,mr⟩ := k
  have i := e.un s y
  have j := i.good h
  have act (z) (hz : z ∈ Inputs s y) : Live l z ∨ Live r z := by
    have hz' := URule.input_ne_none j.1.2.1 hz
    rcases (live_and j.un).mp hz' with rfl | h' | h'
    · exact (d.not_mem_inputs s hz).elim
    · exact .inl h'.2
    · exact .inr h'.2
  cases cy : C y
  · have a := un_into_andR j d (fun z hz => (act z hz).resolve_left
      (fun b => by have := ml z b; simp [upUn,hz,cy] at this))
    have m := mono_un (C := C) (a.good j).and.2 (by rw [cy]; exact mr)
    have n := Mono.off_un (C := C) (s := s) (y := y) (t := l) (by rw [cy]; exact ml)
    exact ⟨_,_,i.trans a,by simpa [cy] using n,by simpa [cy] using m⟩
  · have a := un_into_andL j d (fun z hz => (act z hz).resolve_right
      (fun b => by have := mr z b; simp [upUn,hz,cy] at this))
    have m := mono_un (C := C) (a.good j).and.1 (by rw [cy]; exact ml)
    have n := Mono.off_un (C := C) (s := s) (y := y) (t := r) (by rw [cy]; exact mr)
    exact ⟨_,_,i.trans a,by simpa [cy] using m,by simpa [cy] using n⟩

/- The four possible locations of the other principal's input determine
exactly which conjunction rotation applies. -/
lemma ends_andL_core (h : Good (.and y p q)) (d : Indep y x)
    (k : Ends (C ∘ upAnd 0 y) x p) (mq : Mono (C ∘ upAnd 1 y) (C y) q) :
    Ends C x (.and y p q) := by
  obtain ⟨l,r,e,ml,mr⟩ := k
  have i := e.andL y q
  have j := i.good h
  have a : Live l (0 :: y) ∨ Live r (0 :: y) := by
    rcases (live_and j.and.1).mp j.1.2.2.1 with eq | a | a
    · exact (d.cons_ne 0 eq).elim
    · exact .inl a.2
    · exact .inr a.2
  cases cy : C y
  · have hr := a.resolve_left (fun b => by have := ml _ b; simp [upAnd,cy] at this)
    have v := PermEq.root (.aa01 d hr j)
    have m := mono_and (C := C) (v.good j).and.2 (by rw [cy]; exact mr) mq
    have n := Mono.off (C := C) (i := 0) (x := y) (t := l) (by rw [cy]; exact ml)
    exact ⟨_,_,i.trans v,by simpa [cy] using n,by simpa [cy] using m⟩
  · have hl := a.resolve_right (fun b => by have := mr _ b; simp [upAnd,cy] at this)
    have v := PermEq.root (.aa00 d hl j)
    have m := mono_and (C := C) (v.good j).and.1 (by rw [cy]; exact ml) mq
    have n := Mono.off (C := C) (i := 0) (x := y) (t := r) (by rw [cy]; exact mr)
    exact ⟨_,_,i.trans v,by simpa [cy] using m,by simpa [cy] using n⟩

lemma ends_andR_core (h : Good (.and y p q)) (d : Indep y x)
    (mp : Mono (C ∘ upAnd 0 y) (C y) p) (k : Ends (C ∘ upAnd 1 y) x q) :
    Ends C x (.and y p q) := by
  obtain ⟨l,r,e,ml,mr⟩ := k
  have i := e.andR y p
  have j := i.good h
  have a : Live l (1 :: y) ∨ Live r (1 :: y) := by
    rcases (live_and j.and.2).mp j.1.2.2.2.1 with eq | a | a
    · exact (d.cons_ne 1 eq).elim
    · exact .inl a.2
    · exact .inr a.2
  cases cy : C y
  · have hr := a.resolve_left (fun b => by have := ml _ b; simp [upAnd,cy] at this)
    have v := PermEq.root (.aa11 d hr j)
    have m := mono_and (C := C) (v.good j).and.2 mp (by rw [cy]; exact mr)
    have n := Mono.off (C := C) (i := 1) (x := y) (t := l) (by rw [cy]; exact ml)
    exact ⟨_,_,i.trans v,by simpa [cy] using n,by simpa [cy] using m⟩
  · have hl := a.resolve_right (fun b => by have := mr _ b; simp [upAnd,cy] at this)
    have v := PermEq.root (.aa10 d hl j)
    have m := mono_and (C := C) (v.good j).and.1 mp (by rw [cy]; exact ml)
    have n := Mono.off (C := C) (i := 1) (x := y) (t := r) (by rw [cy]; exact mr)
    exact ⟨_,_,i.trans v,by simpa [cy] using m,by simpa [cy] using n⟩

lemma ends_andL (h : Good (.and y p q)) (d : Indep y x)
    (k : Ends (C ∘ upAnd 0 y) x p) (b : Separated (C ∘ upAnd 1 y) q) :
    Ends C x (.and y p q) := by
  have a : Live q (1 :: y) := h.1.2.2.2.1
  have c : (C ∘ upAnd 1 y) (1 :: y) = C y := by simp [upAnd]
  rcases b.atLive h.and.2 a c with m | ⟨l,r,e,ml,mr⟩
  · exact ends_andL_core h d k m
  have i := e.andR y p
  have j := i.trans (mix_out_right (i.good h) (Parts.keep e mr a c))
  exact Ends.back j ((ends_andL_core (j.good h).mix.1 d k ml).addMono (j.good h) mr.off)

lemma ends_andR (h : Good (.and y p q)) (d : Indep y x)
    (b : Separated (C ∘ upAnd 0 y) p) (k : Ends (C ∘ upAnd 1 y) x q) :
    Ends C x (.and y p q) := by
  have a : Live p (0 :: y) := h.1.2.2.1
  have c : (C ∘ upAnd 0 y) (0 :: y) = C y := by simp [upAnd]
  rcases b.atLive h.and.1 a c with m | ⟨l,r,e,ml,mr⟩
  · exact ends_andR_core h d m k
  have i := e.andL y q
  have j := i.trans (mix_out_left (i.good h) (Parts.keep e mr a c))
  exact Ends.back j ((ends_andR_core (j.good h).mix.1 d ml k).addMono (j.good h) mr.off)

/-- Replace the single conjunction witness by its two inputs. The colouring is
specified on this forest, so it can distinguish the two ends at the principal. -/
def openAt (N : NetAt ι) (x : Addr) (a b : Val ι) : NetAt ι := fun z =>
  if z = 0 :: x then some a else if z = 1 :: x then some b else if z = x then none else N z

lemma and_inputs {g : (PT.and x p q).Wire → ι}
    (e : annotate (.and x p q) g x = some (andVal a b)) :
    annotate p (g ∘ Sum.inl) (0 :: x) = some a ∧
    annotate q (g ∘ Sum.inr) (1 :: x) = some b := by
  have he := read_and.symm.trans e
  simp only [andNet,andV] at he
  split at he
  next v w hv hw =>
    obtain ⟨rfl,rfl⟩ := andVal_inj (Option.some.inj he)
    exact ⟨hv,hw⟩
  next => contradiction

lemma open_and {g : (PT.and x p q).Wire → ι} (h : Good (.and x p q))
    (e : annotate (.and x p q) g x = some (andVal a b)) :
    openAt (annotate (.and x p q) g) x a b =
      mixOp (annotate p (g ∘ Sum.inl)) (annotate q (g ∘ Sum.inr)) := by
  obtain ⟨a₀,b₁⟩ := and_inputs e
  obtain ⟨_,_,px,qx,_,p₁,_⟩ := h.and_facts
  funext z
  unfold openAt mixOp
  split_ifs with h₀ h₁ hx
  · subst z; rw [a₀]; rfl
  · subst z; rw [annotate_eq_none.mpr p₁,b₁]; rfl
  · subst z; rw [annotate_eq_none.mpr px,annotate_eq_none.mpr qx]; rfl
  · exact andOp_of_ne _ _ _ hx h₀ h₁

def Around (N : NetAt ι) (C : Paint) (D : ι → Bool) (x : Addr) : Prop :=
  ∀ z, z ≠ x → ∀ w ∈ toksAt N z, D w.1 = C z

lemma Around.paint (c : Around (annotate t f) C D x) (n : t.concl x = none) :
    Painted (annotate t f) C D := by
  intro z w hw
  exact c z (by rintro rfl; exact tok_live hw n) w hw

lemma Around.andL {g : (PT.and y p q).Wire → ι} (h : Good (.and y p q))
    (c : Around (annotate (.and y p q) g) C D x) (n : x ≠ y) :
    Around (annotate p (g ∘ Sum.inl)) (C ∘ upAnd 0 y) D x := by
  intro z nz w hw
  exact c _ (by unfold upAnd; split; exact Ne.symm n; exact nz) w (tok_andL h g hw)

lemma Around.andR {g : (PT.and y p q).Wire → ι} (h : Good (.and y p q))
    (c : Around (annotate (.and y p q) g) C D x) (n : x ≠ y) :
    Around (annotate q (g ∘ Sum.inr)) (C ∘ upAnd 1 y) D x := by
  intro z nz w hw
  exact c _ (by unfold upAnd; split; exact Ne.symm n; exact nz) w (tok_andR h g hw)

lemma Around.mixL {g : (PT.mix p q).Wire → ι} (c : Around (annotate (.mix p q) g) C D x) :
    Around (annotate p (g ∘ Sum.inl)) C D x := by
  intro z nz w hw
  exact c z nz w (by simpa only [toksAt,annotate_mix_left (tok_live hw)] using hw)

lemma Around.mixR {g : (PT.mix p q).Wire → ι} (h : Good (.mix p q))
    (c : Around (annotate (.mix p q) g) C D x) :
    Around (annotate q (g ∘ Sum.inr)) C D x := by
  intro z nz w hw
  exact c z nz w (by simpa only [toksAt,annotate_mix_right h.1 (tok_live hw)] using hw)

lemma Painted.left {L R : NetAt ι} (c : Painted (mixOp L R) C D) :
    Painted L C D := by
  intro z w hw
  apply c
  cases e : L z with
  | none => rw [toksAt_of_none e] at hw; exact (Multiset.notMem_zero _ hw).elim
  | some v => simpa [toksAt,mixOp,e] using hw

lemma Painted.right {L R : NetAt ι} (c : Painted (mixOp L R) C D)
    (d : ∀ z, L z = none ∨ R z = none) : Painted R C D := by
  intro z w hw
  apply c
  rcases d z with e | e
  · simpa [toksAt,mixOp,e] using hw
  · rw [toksAt_of_none e] at hw; exact (Multiset.notMem_zero _ hw).elim

lemma paint_open (c : Around N C D x) (cl : C (0 :: x) = true) (cr : C (1 :: x) = false)
    (la : ∀ w ∈ a.toks, D w.1 = true) (lb : ∀ w ∈ b.toks, D w.1 = false) :
    Painted (openAt N x a b) C D := by
  intro z w hw
  by_cases h₀ : z = 0 :: x
  · subst z; rw [cl]; exact la w (by simpa [toksAt,openAt] using hw)
  by_cases h₁ : z = 1 :: x
  · subst z; rw [cr]; exact lb w (by simpa [toksAt,openAt] using hw)
  by_cases hx : z = x
  · subst z; simp [toksAt,openAt] at hw
  exact c z hx w (by simpa only [toksAt,openAt,ite_eq_right h₀,ite_eq_right h₁,ite_eq_right hx] using hw)

lemma ends_of_paint (h : Good t) (e : annotate t f x = some (andVal a b))
    (cl : C (0 :: x) = true) (cr : C (1 :: x) = false)
    (side : Around (annotate t f) C D x)
    (la : ∀ w ∈ a.toks, D w.1 = true) (lb : ∀ w ∈ b.toks, D w.1 = false) :
    Ends C x t := by
  induction t generalizing C with
  | one y =>
    simp only [annotate,oneOp] at e
    split at e <;> simp [andVal] at e
    cases congrArg Sigma.fst e
  | ax y z n =>
    simp only [annotate,axOp] at e
    split_ifs at e <;> simp [andVal] at e <;> cases congrArg Sigma.fst e
  | un s y t ih =>
    have hx := read_live e
    by_cases n : x = y
    · subst y
      have u := head_un (read_un.symm.trans e)
      rw [head_and] at u; contradiction
    have d := h.indep hx h.un_seq n
    have c (i) : upUn s y (i :: x) = i :: x := ite_eq_right (d.cons_not_mem_inputs i)
    apply ends_un h d
    refine ih h.un ((side_un h hx n f).symm.trans e) (by simpa [c] using cl)
      (by simpa [c] using cr) ?_
    intro z nz w hw
    exact side _ (by unfold upUn; split; exact Ne.symm n; exact nz) w (tok_un h f hw)
  | and y p q ip iq =>
    have hx := read_live e
    obtain ⟨_,_,_,_,disj,_⟩ := h.and_facts
    by_cases n : x = y
    · subst y
      have cp := paint_open side cl cr la lb
      rw [open_and h e] at cp
      exact ends_here h cl cr (separate h.and.1 cp.left)
        (separate h.and.2 (cp.right fun z => (disj z).imp annotate_eq_none.mpr annotate_eq_none.mpr))
    have d := h.indep hx h.and_self n
    have c (i j) : upAnd j y (i :: x) = i :: x := ite_eq_right (d.cons_ne_cons i j)
    rcases ((live_and h).mp hx).resolve_left n with ⟨ne,hp⟩ | ⟨ne,hq⟩
    · refine ends_andL h d.symm ?_ (separate h.and.2 ((side.andR h n).paint ((disj x).resolve_left hp)))
      exact ip h.and.1 ((annotate_and_left h.1 (f := f) hp ne).symm.trans e)
        (by simpa [c] using cl) (by simpa [c] using cr) (side.andL h n)
    · refine ends_andR h d.symm (separate h.and.1 ((side.andL h n).paint ((disj x).resolve_right hq))) ?_
      exact iq h.and.2 ((annotate_and_right h.1 (f := f) hq ne).symm.trans e)
        (by simpa [c] using cl) (by simpa [c] using cr) (side.andR h n)
  | mix p q ip iq =>
    rcases live_mix.mp (read_live e) with hp | hq
    · have k := ip h.mix.1 ((annotate_mix_left (f := f) hp).symm.trans e) cl cr side.mixL
      exact k.add h (separate h.mix.2 ((side.mixR h).paint ((h.1.2.2 x).resolve_left hp)))
    · have k := iq h.mix.2 ((annotate_mix_right h.1 (f := f) hq).symm.trans e) cl cr (side.mixR h)
      have j := mix_swap h
      exact Ends.back j (k.add (j.good h) (separate h.mix.1 (side.mixL.paint ((h.1.2.2 x).resolve_right hq))))

/-- AND. A wire-respecting assignment of the opened net, with the two inputs on
opposite sides, can be realised by the last conjunction and its premise nets. -/
theorem forceAnd (h : Good t) (hf : Function.Injective f)
    (e : annotate t f x = some (andVal a b))
    (cl : C (0 :: x) = true) (cr : C (1 :: x) = false)
    (c : Respects (openAt (annotate t f) x a b) C) :
    ∃ l r, PermEq t (.and x l r) ∧ Mono C true l ∧ Mono C false r ∧
      ∃ g : (PT.and x l r).Wire → ι, Function.Injective g ∧ annotate (.and x l r) g = annotate t f ∧
        annotate l (g ∘ Sum.inl) = restrictTo C true (openAt (annotate t f) x a b) ∧
        annotate r (g ∘ Sum.inr) = restrictTo C false (openAt (annotate t f) x a b) := by
  obtain ⟨D,hD⟩ := c.paint
  have side : Around (annotate t f) C D x := by
    intro z nz w hw
    have ne (i) : z ≠ i :: x := by rintro rfl; exact tok_live hw (h.child_none (read_live e) i)
    exact hD z w (by simpa [toksAt,openAt,nz,ne] using hw)
  have la : ∀ w ∈ a.toks, D w.1 = true :=
    fun w hw => (hD (0 :: x) w (by simpa [toksAt,openAt] using hw)).trans cl
  have lb : ∀ w ∈ b.toks, D w.1 = false :=
    fun w hw => (hD (1 :: x) w (by simpa [toksAt,openAt] using hw)).trans cr
  obtain ⟨l,r,k,ml,mr⟩ := ends_of_paint h e cl cr side la lb
  obtain ⟨g,gi,ge⟩ := k.labels hf
  refine ⟨l,r,k,ml,mr,g,gi,ge,?_⟩
  rw [← ge,open_and (k.good h) ((congrFun ge x).trans e)]
  exact restrict_mix (fun z n => ml z (fun h => n (annotate_eq_none.mpr h)))
    (fun z n => mr z (fun h => n (annotate_eq_none.mpr h)))

/-! ## G7b. Matching the last inference -/

lemma same_concl {g : u.Wire → ι} (e : annotate t f = annotate u g) :
    t.concl = u.concl := by
  funext z
  rw [← fst_annotate t f,← fst_annotate u g,e]

/-- Colour the roots by premise of origin. Both Mix and the opened conjunction
give the same disjoint union, including the labels on each side. -/
lemma binarySplit (hp : p.WF) (hq : q.WF) (hd : Disj p.concl q.concl)
    {g : p.Wire ⊕ q.Wire → ι} (hg : Function.Injective g) :
    ∃ C, Mono C true p ∧ Mono C false q ∧
      Respects (mixOp (annotate p (g ∘ Sum.inl)) (annotate q (g ∘ Sum.inr))) C := by
  classical
  let C : Paint := fun z => decide (Live p z)
  have ml : Mono C true p := fun _ hz => decide_eq_true hz
  have mr : Mono C false q := fun z hz => decide_eq_false (not_not.mpr ((hd z).resolve_right hz))
  obtain ⟨el,er⟩ := restrict_mix (C := C)
    (L := annotate p (g ∘ Sum.inl)) (R := annotate q (g ∘ Sum.inr))
    (fun z n => ml z (fun h => n (annotate_eq_none.mpr h)))
    (fun z n => mr z (fun h => n (annotate_eq_none.mpr h)))
  refine ⟨C,ml,mr,?_⟩
  intro z y w v hw hv e
  cases cz : C z <;> cases cy : C y
  · rfl
  · exact (premise_wires_disjoint hp hq hg
      (z := y) (z' := z) (w := v) (w' := w)
      (by rw [el]; simpa [toksAt,restrictTo,cy] using hv)
      (by rw [er]; simpa [toksAt,restrictTo,cz] using hw) e.symm).elim
  · exact (premise_wires_disjoint hp hq hg
      (z := z) (z' := y) (w := w) (w' := v)
      (by rw [el]; simpa [toksAt,restrictTo,cz] using hw)
      (by rw [er]; simpa [toksAt,restrictTo,cy] using hv) e).elim
  · rfl

lemma ax_eq_of_concl {i j : ℕ} {z w : Addr} (h : Good (.ax x y i))
    (e : (PT.ax x y i).concl = (PT.ax z w j).concl) : PT.ax x y i = PT.ax z w j := by
  have l := congrFun e x
  have r := congrFun e y
  have n : y ≠ x := Ne.symm h.1
  simp [PT.concl,axOp,n] at l r
  split_ifs at l <;> simp_all

lemma ax_of_equal {i : ℕ} {g : (PT.ax x y i).Wire → ι} (h : Good (.ax x y i))
    (ht : Good t) (hf : Function.Injective f)
    (e : annotate (.ax x y i) g = annotate t f) : PT.ax x y i = t := by
  cases t with
  | one z =>
    have hx := congrFun (same_concl e) x
    simp [PT.concl,axOp,oneOp] at hx
  | ax z w j => exact ax_eq_of_concl h (same_concl e)
  | un s z t =>
    obtain ⟨v,hv⟩ := un_value ht f
    have k := head_un hv
    have eq := (congrFun e z).trans (read_un.trans hv)
    simp only [annotate,axOp] at eq
    split_ifs at eq <;> cases eq <;> simp [headRule,Expansion.one] at k
  | and z p q =>
    obtain ⟨v,hv⟩ := and_value ht f
    have eq := (congrFun e z).trans (read_and.trans hv)
    simp only [andNet,andV] at hv
    split at hv
    · cases hv
      simp only [annotate,axOp] at eq
      split_ifs at eq <;> simp [andVal] at eq <;> cases congrArg Sigma.fst eq
    · contradiction
  | mix p q =>
    obtain ⟨C,ml,mr,hc⟩ := binarySplit ht.mix.1.1 ht.mix.2.1 ht.1.2.2 (g := f) hf
    have c : Respects (annotate (.ax x y i) g) C := by rw [e]; exact hc
    obtain ⟨D,hD⟩ := c.paint
    have ce := painted_ax h hD
    have m : Mono C (C y) (.mix p q) := by
      intro z hz
      rw [Live,← same_concl e] at hz
      by_cases l : z = x
      · exact l ▸ ce
      by_cases r : z = y
      · exact congrArg C r
      exact (hz (by simp [PT.concl,axOp,l,r])).elim
    obtain ⟨a,ha⟩ := ht.mix.1.live
    obtain ⟨b,hb⟩ := ht.mix.2.live
    have ca := (m a (live_mix.mpr (.inl ha))).symm.trans (ml a ha)
    have cb := (m b (live_mix.mpr (.inr hb))).symm.trans (mr b hb)
    exact (Bool.false_ne_true (cb.symm.trans ca)).elim

/-- No unary rule introduces the truth constant. A Mix would need two
disjoint live root sets, even when both premises have only singleton classes. -/
lemma one_of_equal {g : (PT.one x).Wire → ι} (ht : Good t)
    (e : annotate (.one x) g = annotate t f) : PT.one x = t := by
  have hx := congrFun (same_concl e) x
  cases t with
  | one z =>
    by_cases b : x = z
    · rw [b]
    · simp [PT.concl,oneOp,b] at hx
  | ax y z a =>
    simp only [PT.concl,oneOp,axOp] at hx
    split_ifs at hx <;> cases hx
  | un s z t =>
    obtain ⟨v,hv⟩ := un_value ht f
    have k := head_un hv
    have eq := (congrFun e z).trans (read_un.trans hv)
    simp only [annotate,oneOp] at eq
    split at eq <;> cases eq
    contradiction
  | and z p q =>
    obtain ⟨v,hv⟩ := and_value ht f
    have eq := (congrFun e z).trans (read_and.trans hv)
    simp only [andNet,andV] at hv
    split at hv
    · cases hv
      simp only [annotate,oneOp] at eq
      split at eq <;> simp [andVal] at eq
      cases congrArg Sigma.fst eq
    · contradiction
  | mix p q =>
    have only (z : Addr) (hz : Live (.mix p q) z) : z = x := by
      rw [Live,← same_concl e] at hz
      simpa [PT.concl,oneOp] using hz
    obtain ⟨a,ha⟩ := ht.mix.1.live
    obtain ⟨b,hb⟩ := ht.mix.2.live
    have ab := (only a (live_mix.mpr (.inl ha))).trans (only b (live_mix.mpr (.inr hb))).symm
    subst b
    exact (hb ((ht.1.2.2 a).resolve_left ha)).elim

lemma match_un {g : u.Wire → ι} (h : Good (.un s x t)) (k : Good u)
    (hg : Function.Injective g) (he : annotate (.un s x t) f = annotate u g) :
    ∃ v, PermEq u (.un s x v) ∧ ∃ j : v.Wire → ι, Function.Injective j ∧
      annotate t f = annotate v j := by
  have hz : Live u x := by rw [Live,← same_concl he]; exact h.un_seq
  have ea : annotate u g x = s.net x (annotate t f) := (congrFun he x).symm.trans read_un
  have m : ∃ v, PermEq u (.un s x v) ∧ ∃ j : v.Wire → ι, Function.Injective j ∧
      annotate (.un s x v) j = annotate u g ∧
      ∀ i ∈ s.digits, annotate v j (i :: x) = annotate t f (i :: x) := by
    by_cases hs : s = .ctr
    · subst s; exact forceCtrInputs k hg ea hz
    exact forceOr k hg hs ea hz
  obtain ⟨v,r,j,hj,je,ji⟩ := m
  exact ⟨v,r,j,hj,premise_un h.1 (r.good k).1 (he.trans je.symm) (fun i hi => (ji i hi).symm)⟩

lemma match_mix {i : (PT.mix p q).Wire → ι} {g : u.Wire → ι}
    (h : Good (.mix p q)) (k : Good u) (hi : Function.Injective i)
    (hg : Function.Injective g) (he : annotate (.mix p q) i = annotate u g) :
    ∃ l r, PermEq u (.mix l r) ∧ ∃ j : (PT.mix l r).Wire → ι, Function.Injective j ∧
      annotate p (i ∘ Sum.inl) = annotate l (j ∘ Sum.inl) ∧
      annotate q (i ∘ Sum.inr) = annotate r (j ∘ Sum.inr) := by
  obtain ⟨C,ml,mr,c⟩ := binarySplit h.mix.1.1 h.mix.2.1 h.1.2.2 (g := i) hi
  obtain ⟨a,ha⟩ := h.mix.1.live
  obtain ⟨b,hb⟩ := h.mix.2.live
  have au : Live u a := by rw [Live,← same_concl he]; exact live_mix.mpr (.inl ha)
  have bu : Live u b := by rw [Live,← same_concl he]; exact live_mix.mpr (.inr hb)
  obtain ⟨l,r,e,hl,_,j,hj,je,_⟩ := separateMix (C := C) k hg (by rw [← he]; exact c)
    ⟨a,au,ml a ha⟩ ⟨b,bu,mr b hb⟩
  have left : p.concl = l.concl := by
    rw [hl.2.1,← same_concl he]
    exact (restrict_mix ml mr).1
  exact ⟨l,r,e,j,hj,premise_mix h.1 (e.good k).1 (he.trans je.symm) (fun z => by rw [left])⟩

/-- Away from the consumed input, the left context is read off the conclusion
by deleting the principal and keeping the roots of colour true. -/
lemma and_left_context (h : Good (.and x p q)) (ml : Mono C true p) (mr : Mono C false q)
    (n : z ≠ 0 :: x) : Live p z ↔ Live (.and x p q) z ∧ z ≠ x ∧ C z = true := by
  rw [live_and h]
  constructor
  · intro hz
    exact ⟨.inr (.inl ⟨n,hz⟩),by rintro rfl; exact hz h.and_facts.2.2.1,ml z hz⟩
  · rintro ⟨hz,ne,cz⟩
    rcases hz.resolve_left ne with a | a
    · exact a.2
    exact (Bool.false_ne_true ((mr _ a.2).symm.trans cz)).elim

lemma match_and {i : (PT.and x p q).Wire → ι} {g : u.Wire → ι}
    (h : Good (.and x p q)) (k : Good u) (hi : Function.Injective i)
    (hg : Function.Injective g) (he : annotate (.and x p q) i = annotate u g) :
    ∃ l r, PermEq u (.and x l r) ∧ ∃ j : (PT.and x l r).Wire → ι, Function.Injective j ∧
      annotate p (i ∘ Sum.inl) = annotate l (j ∘ Sum.inl) ∧
      annotate q (i ∘ Sum.inr) = annotate r (j ∘ Sum.inr) := by
  obtain ⟨p₀,q₁,_,_,disj,_⟩ := h.and_facts
  obtain ⟨C,ml,mr,c⟩ := binarySplit h.and.1.1 h.and.2.1 disj (g := i) hi
  obtain ⟨v,hv⟩ := and_value h i
  have av : ∃ a b, annotate (.and x p q) i x = some (andVal a b) := by
    have ev := read_and.trans hv
    simp only [andNet,andV] at hv
    split at hv
    · cases hv; exact ⟨_,_,ev⟩
    · contradiction
  obtain ⟨a,b,eq⟩ := av
  have eu := (congrFun he x).symm.trans eq
  have op := open_and h eq
  rw [he] at op
  obtain ⟨l,r,e,nl,nr,j,hj,je,_⟩ := forceAnd k hg eu (ml _ p₀) (mr _ q₁) (by rw [op]; exact c)
  have he' := he.trans je.symm
  refine ⟨l,r,e,j,hj,premise_and h.1 (e.good k).1 he' ?_⟩
  intro z n
  apply not_iff_not.mp
  change Live p z ↔ Live l z
  rw [and_left_context h ml mr n,and_left_context (e.good k) nl nr n,Live,Live,same_concl he']

/-- With common injective labels there is no relabelling to choose in the induction.
Only the first derivation decreases. The second may be permuted before each call. -/
theorem permEq_of_annotate {g : u.Wire → ι} (h : Good t) (k : Good u)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (he : annotate t f = annotate u g) : PermEq t u := by
  induction t generalizing u with
  | one x => exact (one_of_equal k he) ▸ PermEq.refl _
  | ax x y i => exact (ax_of_equal h k hg he) ▸ PermEq.refl _
  | un s x t ih =>
    obtain ⟨v,e,j,hj,je⟩ := match_un h k hg he
    exact ((ih h.un (e.good k).un hf hj je).un s x).trans e.symm
  | and x p q ip iq =>
    obtain ⟨l,r,e,j,hj,el,er⟩ := match_and h k hf hg he
    have a := ip h.and.1 (e.good k).and.1 (hf.comp Sum.inl_injective) (hj.comp Sum.inl_injective) el
    have b := iq h.and.2 (e.good k).and.2 (hf.comp Sum.inr_injective) (hj.comp Sum.inr_injective) er
    exact (a.and b x).trans e.symm
  | mix p q ip iq =>
    obtain ⟨l,r,e,j,hj,el,er⟩ := match_mix h k hf hg he
    have a := ip h.mix.1 (e.good k).mix.1 (hf.comp Sum.inl_injective) (hj.comp Sum.inl_injective) el
    have b := iq h.mix.2 (e.good k).mix.2 (hf.comp Sum.inr_injective) (hj.comp Sum.inr_injective) er
    exact (a.mix b).trans e.symm

variable {Γ : ASeq} {t' : PT}

/-- G4c. Completeness of the 24 permutation families for LK* with units. -/
theorem permEq_of_netIso (h : Proves t Γ) (h' : Proves t' Γ)
    (hn : NetIso (EN t) (EN t')) : PermEq t t' := by
  obtain ⟨e,he⟩ := hn
  exact permEq_of_annotate ⟨h.1,h.2.1.symm ▸ h.2.2⟩ ⟨h'.1,h'.2.1.symm ▸ h'.2.2⟩
    e.injective Function.injective_id (funext fun z => (annotate_comp t id e z).trans (he z))

theorem netIso_iff_permEq (h : Proves t Γ) (h' : Proves t' Γ) :
    NetIso (EN t) (EN t') ↔ PermEq t t' :=
  ⟨permEq_of_netIso h h',permEq_netIso⟩

/-- Local canonicity over a fixed addressed sequent. -/
theorem cpIso_iff_permEq (h : Proves t Γ) (h' : Proves t' Γ) :
    CPIso (I t) (I t') ↔ PermEq t t' :=
  (cpIso_iff_netIso h h').trans (netIso_iff_permEq h h')

/-! ## Returning to derivations with exchange -/

section Erasure

variable {Δ : Seq} {T : Formula → Type} {V : Type}

/-- Placement is faithful at any list of distinct addresses. At the head address
both tails vanish. Elsewhere equality of the placed forests gives equality of tails. -/
theorem forestAt_injective (mk : (A : Formula) → T A → V) (hm : ∀ A, Function.Injective (mk A))
    {as : List Addr} (hl : as.length = Δ.length) (hd : as.Nodup) :
    Function.Injective (forestAt mk Δ as) := by
  induction Δ generalizing as with
  | nil => exact fun a b _ => Subsingleton.elim (α := Unit) a b
  | cons A Δ ih =>
    obtain _ | ⟨z,as⟩ := as
    · simp at hl
    have len : as.length = Δ.length := by simpa using hl
    obtain ⟨hz,nd⟩ := List.nodup_cons.mp hd
    intro a b he
    apply Prod.ext
    · apply hm A
      simpa [forestAt] using congrFun he z
    · apply ih len nd
      funext y
      by_cases hy : y = z
      · subst y; rw [forestAt_none mk len _ hz, forestAt_none mk len _ hz]
      simpa [forestAt,hy] using congrFun he y

theorem forestAt_roots_injective (mk : (A : Formula) → T A → V)
    (hm : ∀ A, Function.Injective (mk A)) :
    Function.Injective (forestAt mk Δ (roots Δ.length)) :=
  forestAt_injective mk hm (roots_length _) (nice_roots _).nodup

lemma typed_slot (A : Formula) :
    Function.Injective (fun t : Tree ι A => (⟨A,t⟩ : Val ι)) :=
  fun _ _ e => eq_of_heq (Sigma.mk.inj e).2

lemma deriv_annotate_comp (p : Deriv Δ) (i : p.Wire → ι) (j : ι → κ) :
    Forest.map (Tree.rename j) (PWS.LKStar.Units.annotate p i) = PWS.LKStar.Units.annotate p (j ∘ i) := by
  apply forestAt_roots_injective (fun A t => (⟨A,t⟩ : Val κ)) typed_slot
  funext z
  calc
    _ = (forestAt (fun A t => (⟨A,t⟩ : Val ι)) Δ (roots Δ.length)
        (PWS.LKStar.Units.annotate p i) z).map (Val.rename j) := by
      rw [forestAt_forestMap,forestAt_map]; rfl
    _ = _ := by
      rw [← annotate_toPT p (roots_length _) (nice_roots _),
        ← annotate_toPT p (roots_length _) (nice_roots _),← annotate_comp]; rfl

lemma deriv_direct_comp (p : Deriv Δ) (i : p.Wire → ι) (j : ι → κ) :
    Forest.map (fun _ => Graph.rename j) (PWS.LKStar.Units.direct p i) =
      PWS.LKStar.Units.direct p (j ∘ i) := by
  rw [direct_eq_extract, direct_eq_extract, E_rename, deriv_annotate_comp]

lemma forestAt_const {U : Formula → Type} (n : Forest T Δ) (m : Forest U Δ) (as : List Addr) :
    forestAt (fun A _ => A) Δ as n = forestAt (fun A _ => A) Δ as m := by
  induction Δ generalizing as with
  | nil => rfl
  | cons A Δ ih =>
    funext z
    simp only [forestAt, ih n.2 m.2 as.tail]

lemma proves_erase_same (p q : Deriv Δ) :
    Proves (erase q) (forestAt (fun A _ => A) Δ (roots Δ.length)
      (PWS.LKStar.Units.annotate p (fun _ => ()))) := by
  rw [forestAt_const _ (PWS.LKStar.Units.annotate q (fun _ => ()))]
  exact proves_erase q

/-- Changing the two wire types by arbitrary bijections conjugates the
isomorphism. Used for both expansion nets and combinatorial proofs. -/
lemma change_labels {X Y X' Y' : Type} {F : Type → Type} (s : X ≃ X') (r : Y ≃ Y')
    (P : ∀ {α : Type}, (X → α) → F α) (Q : ∀ {α : Type}, (Y → α) → F α)
    (act : ∀ {α β : Type}, (α → β) → F α → F β)
    (hp : ∀ {α β : Type} (i : X → α) (j : α → β), act j (P i) = P (j ∘ i))
    (hq : ∀ {α β : Type} (i : Y → α) (j : α → β), act j (Q i) = Q (j ∘ i)) :
    (∃ e : X' ≃ Y', act e (P s) = Q r) ↔ (∃ e : X ≃ Y, act e (P id) = Q id) := by
  constructor
  · rintro ⟨e,h⟩
    refine ⟨(s.trans e).trans r.symm,?_⟩
    have k := congrArg (act r.symm) h
    rw [hp,hp,hq] at k
    rw [hp]
    simp [Function.comp_def] at k ⊢
    exact k
  · rintro ⟨e,h⟩
    refine ⟨(s.symm.trans e).trans r,?_⟩
    have k := congrArg (act r) h
    rw [hp,hp,hq] at k
    rw [hp]
    simp [Function.comp_def] at k ⊢
    exact k

theorem netIso_erase_iff (p q : Deriv Δ) :
    NetIso (EN (erase p)) (EN (erase q)) ↔
      PWS.LKStar.Units.NetIso (PWS.LKStar.Units.EN p) (PWS.LKStar.Units.EN q) := by
  rw [EN_erase,EN_erase]
  refine Iff.trans ?_ (change_labels (F := fun α => Net α Δ)
    (toPTWire p (roots Δ.length)).symm (toPTWire q (roots Δ.length)).symm
    (PWS.LKStar.Units.annotate p) (PWS.LKStar.Units.annotate q)
    (fun j => Forest.map (Tree.rename j)) (deriv_annotate_comp p) (deriv_annotate_comp q))
  apply exists_congr
  intro e
  unfold erase
  rw [← (forestAt_roots_injective (Δ := Δ) (fun A t => (⟨A,t⟩ : Val (toPT q (roots Δ.length)).Wire))
    typed_slot).eq_iff, funext_iff]
  apply forall_congr'
  intro z
  rw [forestAt_map,forestAt_forestMap]; rfl

theorem cpIso_erase_iff (p q : Deriv Δ) :
    CPIso (I (erase p)) (I (erase q)) ↔
      PWS.LKStar.Units.CPIso (PWS.LKStar.Units.I p) (PWS.LKStar.Units.I q) := by
  rw [I_erase,I_erase]
  refine Iff.trans ?_ (change_labels (F := fun α => CP α Δ)
    (toPTWire p (roots Δ.length)).symm (toPTWire q (roots Δ.length)).symm
    (PWS.LKStar.Units.direct p) (PWS.LKStar.Units.direct q)
    (fun j => Forest.map (fun _ => Graph.rename j)) (deriv_direct_comp p) (deriv_direct_comp q))
  apply exists_congr
  intro e
  unfold erase
  rw [← (forestAt_roots_injective (Δ := Δ) (T := fun _ => Graph (toPT q (roots Δ.length)).Wire)
    (fun _ g => g) (fun _ => Function.injective_id)).eq_iff, funext_iff]
  apply forall_congr'
  intro z
  rw [forestAt_map,forestAt_forestMap]

theorem deriv_netIso_iff_permEq (p q : Deriv Δ) :
    PWS.LKStar.Units.NetIso (PWS.LKStar.Units.EN p) (PWS.LKStar.Units.EN q) ↔ PermEq (erase p) (erase q) :=
  (netIso_erase_iff p q).symm.trans (netIso_iff_permEq (proves_erase p) (proves_erase_same p q))

/-- Local canonicity for list derivations, with exchange
absorbed by the root addressing. -/
theorem deriv_cpIso_iff_permEq (p q : Deriv Δ) :
    PWS.LKStar.Units.CPIso (PWS.LKStar.Units.I p) (PWS.LKStar.Units.I q) ↔ PermEq (erase p) (erase q) :=
  (cpIso_erase_iff p q).symm.trans (cpIso_iff_permEq (proves_erase p) (proves_erase_same p q))

/-- Local canonicity for the data of Hughes's Definition 4.1 over the fixed sequent graph. -/
theorem annalsIso_iff_permEq (p q : Deriv Δ) :
    (toCombinatorialProof p).toData.Iso (toCombinatorialProof q).toData ↔
      PermEq (erase p) (erase q) :=
  (annalsIso_iff_netIso p q).trans (deriv_netIso_iff_permEq p q)

end Erasure

end PWS.LKStar.Units.Perm

namespace PWS.LKStar.Units

open PWS.LKStar.Units.Perm (PermEq erase)

theorem annalsIso_iff_permEq {Γ : Seq} (p q : Deriv Γ) :
    (toCombinatorialProof p).toData.Iso (toCombinatorialProof q).toData ↔
      PermEq (erase p) (erase q) :=
  Perm.annalsIso_iff_permEq p q

end PWS.LKStar.Units
