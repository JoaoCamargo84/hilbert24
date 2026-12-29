import ProofsWithoutSyntax.LKStarFOrd

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Full

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Weak.Marked (Clear Eligible pool pool_valid pool_greatest harvest passing)

variable {ι κ : Type}

open PWS.LKStar.Graph

variable {Γ Δ : ASeq} {N M : Drawing ι} {S : Set Addr} {K J : Set ι}
  {t p q : FPT} {x y z : Addr} {A B : Formula} {r : URule} {f : t.Wire → ι}
  {g k : Graph ι} {name : ι → ℕ}

lemma mark_and {i : (FPT.and x p q).Wire → ι} (h : FGood (.and x p q)) :
    endsAt (lax (.and x p q) i) x =
      endsAt (lax p (i ∘ Sum.inl)) (0::x) + endsAt (lax q (i ∘ Sum.inr)) (1::x) := by
  obtain ⟨_,_,a⟩ := slot_of h.and.1.1 (i ∘ Sum.inl) h.1.2.2.1
  obtain ⟨_,_,b⟩ := slot_of h.and.2.1 (i ∘ Sum.inr) h.1.2.2.2.1
  rw [endsAt_of_some (and_main (i:=i) a b).2,endsAt_of_some a.2,endsAt_of_some b.2,support_fork]

lemma mark_un (h : FGood (.un r x p)) (l : p.Wire → ι) :
    {u | u ∈ endsAt (lax (.un r x p) l) x} =
    passing (lax p l) {z | z ∈ Inputs r x} := by
  obtain ⟨A,g,e⟩ := slot_of h.1 l h.un_seq
  have w : r.graph x (lax p l) = some g := by simpa [lax] using e.2
  rw [endsAt_of_some e.2,support_rule r w]
  ext u
  cases r <;> simp [passing,Inputs,URule.digits]

theorem law_m2un : Law (.mark x (.un r x p)) (.un r x (marks (Inputs r x) p)) := by
  intro h
  have m : (marks (Inputs r x) p).WF := (marks_wf _ _).mpr
    ⟨h.mark.1.1,fun _ a => r.finput_ne_none h.mark.1.2.1 a⟩
  have c : (FPT.un r x (marks (Inputs r x) p)).concl = (FPT.un r x p).concl := by
    simp [FPT.concl]
  let e := markWire (Inputs r x) p
  refine ⟨⟨m,by simpa using h.mark.1.2.1,by simpa using h.mark.1.2.2⟩,c,
    iso_id c.symm e e.injective ?_ ?_⟩
  · exact congrArg (fun N => unOp r x (r.graph x N) N) (lax_marks (Inputs r x) p id).symm
  exact (congrArg (forced p id ∪ ·) (mark_un h.mark id)).trans (forced_marks _ p id).symm

theorem law_m2side (n : y ≠ x) : Law (.mark y (.un r x p)) (.un r x (.mark y p)) := by
  intro h
  have a := h.1.2
  change (FPT.un r x p).concl y ≠ none at a
  simp only [FPT.concl,unOp,ite_eq_right n] at a
  split at a
  · contradiction
  next b =>
    refine ⟨⟨⟨h.mark.1.1,a⟩,h.mark.1.2⟩,rfl,iso_id rfl id Function.injective_id rfl ?_⟩
    exact congrArg (fun v => forced p id ∪ {u | u ∈ (v.map Graph.support).getD 0})
      (unOp_of_ne _ _ n b)

theorem law_m2wk (n : y ≠ x) : Law (.mark y (.wk x A p)) (.wk x A (.mark y p)) := by
  intro h
  have a : p.concl y ≠ none := by simpa [FPT.concl,addRoot,n] using h.1.2
  refine ⟨⟨⟨h.mark.1.1,a⟩,h.mark.1.2⟩,rfl,iso_id rfl id Function.injective_id rfl ?_⟩
  simp only [forced,lax,endsAt,addRoot,ite_eq_right n]; rfl

theorem law_m2and : Law (.mark x (.and x p q)) (.and x (.mark (0::x) p) (.mark (1::x) q)) := by
  intro h
  obtain ⟨a,b,l,r,w⟩ := h.mark.1
  refine ⟨⟨⟨a,l⟩,⟨b,r⟩,l,r,w⟩,rfl,iso_id rfl id Function.injective_id rfl ?_⟩
  have e := mark_and (i:=id) h.mark
  change forced p Sum.inl ∪ forced q Sum.inr ∪
    {u | u ∈ endsAt (lax (.and x p q) id) x} =
    (forced p Sum.inl ∪ {u | u ∈ endsAt (lax p Sum.inl) (0::x)}) ∪
    (forced q Sum.inr ∪ {u | u ∈ endsAt (lax q Sum.inr) (1::x)})
  change endsAt (lax (.and x p q) id) x = endsAt (lax p Sum.inl) (0::x) +
    endsAt (lax q Sum.inr) (1::x) at e
  rw [e]
  ext u
  change (_ ∨ u ∈ endsAt (lax p Sum.inl) (0::x) + endsAt (lax q Sum.inr) (1::x)) ↔ _
  rw [Multiset.mem_add]
  simp only [Set.mem_union,Set.mem_ofPred_eq]; tauto

theorem law_m2mixL (a : p.concl y ≠ none) :
    Law (.mark y (.mix p q)) (.mix (.mark y p) q) := by
  intro h
  obtain ⟨l,r,w⟩ := h.mark.1
  refine ⟨⟨⟨l,a⟩,r,w⟩,rfl,iso_id rfl id Function.injective_id rfl ?_⟩
  change (forced p Sum.inl ∪ forced q Sum.inr) ∪ {u | u ∈ endsAt (lax (.mix p q) id) y} =
    (forced p Sum.inl ∪ {u | u ∈ endsAt (lax p Sum.inl) y}) ∪ forced q Sum.inr
  simp only [endsAt,lax_mix_left h.mark.1 a]
  ext u; simp only [Set.mem_union]; tauto

theorem law_m2mixR (a : q.concl y ≠ none) :
    Law (.mark y (.mix p q)) (.mix p (.mark y q)) := by
  intro h
  obtain ⟨l,r,w⟩ := h.mark.1
  refine ⟨⟨l,⟨r,a⟩,w⟩,rfl,iso_id rfl id Function.injective_id rfl ?_⟩
  change (forced p Sum.inl ∪ forced q Sum.inr) ∪ {u | u ∈ endsAt (lax (.mix p q) id) y} =
    forced p Sum.inl ∪ (forced q Sum.inr ∪ {u | u ∈ endsAt (lax q Sum.inr) y})
  simp only [endsAt,lax_mix_right h.mark.1 a]
  ext u; simp only [Set.mem_union]; tauto

theorem law_m2andL (a : p.concl y ≠ none) (n : y ≠ 0::x) :
    Law (.mark y (.and x p q)) (.and x (.mark y p) q) := by
  intro h
  obtain ⟨l,r,w⟩ := h.mark.1
  refine ⟨⟨⟨l,a⟩,r,w⟩,rfl,iso_id rfl id Function.injective_id rfl ?_⟩
  change (forced p Sum.inl ∪ forced q Sum.inr) ∪ {u | u ∈ endsAt (lax (.and x p q) id) y} =
    (forced p Sum.inl ∪ {u | u ∈ endsAt (lax p Sum.inl) y}) ∪ forced q Sum.inr
  simp only [endsAt,lax_and_left h.mark.1 a n]
  ext u; simp only [Set.mem_union]; tauto

theorem law_m2andR (a : q.concl y ≠ none) (n : y ≠ 1::x) :
    Law (.mark y (.and x p q)) (.and x p (.mark y q)) := by
  intro h
  obtain ⟨l,r,w⟩ := h.mark.1
  refine ⟨⟨l,⟨r,a⟩,w⟩,rfl,iso_id rfl id Function.injective_id rfl ?_⟩
  change (forced p Sum.inl ∪ forced q Sum.inr) ∪ {u | u ∈ endsAt (lax (.and x p q) id) y} =
    forced p Sum.inl ∪ (forced q Sum.inr ∪ {u | u ∈ endsAt (lax q Sum.inr) y})
  simp only [endsAt,lax_and_right h.mark.1 a n]
  ext u; simp only [Set.mem_union]; tauto

theorem law_m2comm : Law (.mark y (.mark x p)) (.mark x (.mark y p)) := by
  intro h
  refine ⟨⟨⟨h.1.1.1,h.1.2⟩,h.1.1.2⟩,rfl,iso_id rfl id Function.injective_id rfl ?_⟩
  exact Set.union_right_comm _ _ _

theorem law_m2idem : Law (.mark x (.mark x p)) (.mark x p) := by
  intro h
  refine ⟨h.1.1,rfl,iso_id rfl id Function.injective_id rfl ?_⟩
  change forced p id ∪ {u | u ∈ endsAt (lax p id) x} ∪ {u | u ∈ endsAt (lax p id) x} =
    forced p id ∪ {u | u ∈ endsAt (lax p id) x}
  rw [Set.union_assoc,Set.union_self]

theorem law_m3 : Law (.mark x (.wk x A p)) (.wk x A p) := by
  intro h
  refine ⟨h.1.1,rfl,iso_id rfl id Function.injective_id rfl ?_⟩
  simp [forced,lax,endsAt,addRoot,empty,support]; rfl

theorem law_m5L : Law (.mix .star p) p := by
  intro h
  refine law_paint h h.1.2.1 ⟨Equiv.emptySum Empty p.Wire,?_,?_⟩
  · intro ι f
    change paint p f = mixOp (fun _ => none) (paint p f)
    rfl
  intro ι f
  exact (Set.empty_union _).symm

theorem law_m5R : Law (.mix p .star) p := by
  intro h
  refine law_paint h h.1.1 ⟨Equiv.sumEmpty p.Wire Empty,?_,?_⟩
  · intro ι f
    change paint p f = mixOp (paint p f) (fun _ => none)
    funext z; simp [mixOp]
  intro ι f
  exact (Set.union_empty _).symm

lemma clear_slot {l : p.Wire → ι} (a : At p l z A g) (v : ¬(keep K g).Active)
    {u : Token ι} (w : u ∈ endsAt (lax p l) z) : u.1 ∉ K :=
  fun i => v ⟨u,keep_token.mpr ⟨(endsAt_of_some a.2) ▸ w,i⟩⟩

theorem law_m1R : Law (.and x (.wk (0::x) A p) q)
    (.and x (.wk (0::x) A p) (.mark (1::x) q)) := by
  intro h
  obtain ⟨a,b,l,r,w⟩ := h.1
  refine ⟨⟨a,⟨b,r⟩,l,r,w⟩,rfl,iso_step rfl (l:=id) (j:=id)
    Function.injective_id Function.injective_id rfl ?_⟩
  intro K
  constructor
  · intro v
    have e : At (.wk (0::x) A p) (id ∘ Sum.inl : p.Wire → p.Wire ⊕ q.Wire) (0::x) A empty :=
      (wk_slot h.and.1).mpr (.inl ⟨rfl,rfl,rfl⟩)
    obtain ⟨_,_,d⟩ := slot_of b (id ∘ Sum.inr : q.Wire → p.Wire ⊕ q.Wire) r
    have k := (lemmaK h Function.injective_id v.1 e d).1 inactive_empty
    refine ⟨v.1,?_⟩
    rintro u (m | m | m)
    · exact v.2 (.inl m)
    · exact v.2 (.inr m)
    exact clear_slot d k m
  rintro ⟨v,s⟩
  refine ⟨v,?_⟩
  rintro u (m|m)
  · exact s (.inl m)
  exact s (.inr (.inl m))

theorem law_m1L : Law (.and x p (.wk (1::x) B q))
    (.and x (.mark (0::x) p) (.wk (1::x) B q)) := by
  intro h
  obtain ⟨a,b,l,r,w⟩ := h.1
  refine ⟨⟨⟨a,l⟩,b,l,r,w⟩,rfl,iso_step rfl (l:=id) (j:=id)
    Function.injective_id Function.injective_id rfl ?_⟩
  intro K
  constructor
  · intro v
    have e : At (.wk (1::x) B q) (id ∘ Sum.inr : q.Wire → p.Wire ⊕ q.Wire) (1::x) B empty :=
      (wk_slot h.and.2).mpr (.inl ⟨rfl,rfl,rfl⟩)
    obtain ⟨_,_,d⟩ := slot_of a (id ∘ Sum.inl : p.Wire → p.Wire ⊕ q.Wire) l
    have k := (lemmaK h Function.injective_id v.1 d e).2 inactive_empty
    refine ⟨v.1,?_⟩
    rintro u ((m|m)|m)
    · exact v.2 (.inl m)
    · exact clear_slot d k m
    exact v.2 (.inr m)
  rintro ⟨v,s⟩
  refine ⟨v,?_⟩
  rintro u (m|m)
  · exact s (.inl (.inl m))
  exact s (.inr m)

def axPad (x y : Addr) (n : ℕ) : FPT := .wk x (.lit n false) (.wk y (.lit n true) .star)

theorem law_m4 {n : ℕ} (b : z = x ∨ z = y) :
    Law (.mark z (.ax x y n)) (axPad x y n) := by
  intro h
  have w : x ≠ y := h.1.1
  refine ⟨by simp [axPad,FPT.WF,FPT.concl,addRoot,w],rfl,?_⟩
  let l : (FPT.mark z (.ax x y n)).Wire → Unit := id
  let j : (axPad x y n).Wire → Unit := Empty.elim
  refine ⟨_,l,j,Function.injective_id,fun u => Empty.elim u,?_⟩
  let K := pool (FPT.mark z (.ax x y n)).concl (lax (.mark z (.ax x y n)) l)
    (forced (.mark z (.ax x y n)) l)
  have a : () ∉ K := by
    rcases b with rfl|rfl
    · exact (pool_valid _ _ _).2 (u:=((),false)) (.inr
        (by simp [l,lax,endsAt,axOp,support,point]; rfl))
    exact (pool_valid _ _ _).2 (u:=((),true)) (.inr
      (by simp [l,lax,endsAt,axOp,w.symm,support,point]; rfl))
  have dead (b : Bool) : keep K (point () b) = empty := by simp [keep,empty,a]
  funext v
  change (axOp x y (point () false) (point () true) v).map (keep K) =
    ((addRoot x empty (addRoot y empty (fun _ => none))) v).map (keep _)
  by_cases d : v = x <;> by_cases e : v = y <;> simp [axOp,addRoot,d,e,dead,w.symm]

lemma keep_idPos_dead {A : Formula} {f : Leaf A → ι} (h : ∀ w, f w ∉ K) :
    keep K (idPos A f) = empty := by
  induction A with
  | lit a b =>
    change keep K (point (f ()) b) = empty
    simp [h ()]
  | conj A B iA iB | disj A B iA iB =>
    change keep K (fork _ (idPos A (f ∘ Sum.inl)) (idPos B (f ∘ Sum.inr))) = empty
    rw [keep_fork, iA (f := f ∘ Sum.inl) (fun w => h _), iB (f := f ∘ Sum.inr) (fun w => h _)]
    simp [fork, empty, Multiset.product]

lemma keep_idNeg_dead {A : Formula} {f : Leaf A → ι} (h : ∀ w, f w ∉ K) :
    keep K (idNeg A f) = empty := by
  induction A with
  | lit a b =>
    change keep K (point (f ()) (!b)) = empty
    simp [h ()]
  | conj A B iA iB | disj A B iA iB =>
    change keep K (fork _ (idNeg A (f ∘ Sum.inl)) (idNeg B (f ∘ Sum.inr))) = empty
    rw [keep_fork, iA (f := f ∘ Sum.inl) (fun w => h _), iB (f := f ∘ Sum.inr) (fun w => h _)]
    simp [fork, empty, Multiset.product]

/-- The two weakenings left by M4 on a compound identity. -/
def idPad (x y : Addr) (A : Formula) : FPT := .wk x A (.wk y A.dual .star)

/-- M4 on a compound identity. Every wire of `η_A` has one end at each port,
so marking either port kills every wire. -/
theorem law_m4id (b : z = x ∨ z = y) :
    Law (.mark z (.ident x y A)) (idPad x y A) := by
  intro h
  have w : x ≠ y := h.1.1.2
  refine ⟨by simp [idPad,FPT.WF,FPT.concl,addRoot,w],rfl,?_⟩
  let l : (FPT.mark z (.ident x y A)).Wire → Leaf A := _root_.id
  let j : (idPad x y A).Wire → Leaf A := Empty.elim
  refine ⟨_,l,j,Function.injective_id,fun u => Empty.elim u,?_⟩
  let K := pool (FPT.mark z (.ident x y A)).concl (lax (.mark z (.ident x y A)) l)
    (forced (.mark z (.ident x y A)) l)
  have a : ∀ v, l v ∉ K := by
    intro v
    rcases b with rfl|rfl
    · refine (pool_valid _ _ _).2 (u:=(v, leafSign A v)) (.inr ?_)
      change (v, leafSign A v) ∈ endsAt (axOp z y (idPos A l) (idNeg A l)) z
      simp only [endsAt, axOp, ite_true, Option.map_some, Option.getD_some]
      exact mem_idPos.mpr ⟨v, rfl⟩
    · refine (pool_valid _ _ _).2 (u:=(v, !leafSign A v)) (.inr ?_)
      change (v, !leafSign A v) ∈ endsAt (axOp x z (idPos A l) (idNeg A l)) z
      simp only [endsAt, axOp, w.symm, ite_false, ite_true, Option.map_some, Option.getD_some]
      exact mem_idNeg.mpr ⟨v, rfl⟩
  funext v
  change (axOp x y (idPos A l) (idNeg A l) v).map (keep K) =
    ((addRoot x empty (addRoot y empty (fun _ => none))) v).map (keep _)
  by_cases d : v = x <;> by_cases e : v = y <;>
    simp [axOp,addRoot,d,e,keep_idPos_dead a,keep_idNeg_dead a,w.symm]

lemma Law.good (l : Law p q) (h : FGood p) : FGood q :=
  ⟨(l h).1,by rw [(l h).2.1]; exact h.2⟩

lemma Law.trans (l : Law p t) (d : Law t q) : Law p q := by
  intro h
  obtain ⟨w,c,a⟩ := d (l.good h)
  exact ⟨w,c.trans (l h).2.1,(l h).2.2.trans a⟩

theorem Law.context (C : Context) (l : Law p q) : Law (C.plug p) (C.plug q) := by
  intro h
  obtain ⟨w,c,a⟩ := l (Context.good h)
  have hq := (plug_good C c.symm (iff_of_true (Context.good h).1 w)).mp h
  exact ⟨hq.1,plug_concl C c,a.context C c.symm h hq⟩

lemma Law.wk (l : Law p q) : Law (.wk x A p) (.wk x A q) := l.context (.wk x A .hole)

lemma Law.andL (l : Law p q) : Law (.and x p t) (.and x q t) := l.context (.andL x .hole t)

lemma Law.andR (l : Law p q) : Law (.and x t p) (.and x t q) := l.context (.andR x t .hole)

theorem law_rot (a : Rotation p q) : Law p q :=
  fun _ => ⟨a.sound.2.1,a.sound.2.2.concl,a.iso⟩

def axAt (x y : Addr) (n : ℕ) (b : Bool) : FPT :=
  if b then .ax y x n else .ax x y n

theorem law_m4at (b : Bool) (n : ℕ) : Law (.mark x (axAt x y n b))
    (.wk x (lit n b) (.wk y (lit n (!b)) .star)) := by
  cases b
  · exact law_m4 (.inl rfl)
  exact (law_m4 (.inr rfl)).trans law_ww

theorem law_o5R (b : Bool) (n : ℕ) :
    Law (.and x (.wk (0::x) A p) (axAt (1::x) y n b))
      (.wk x (.conj A (lit n b)) (.wk y (lit n (!b)) p)) := by
  apply law_m1R.trans
  apply ((law_m4at b n).andR).trans
  apply law_o4.trans
  apply law_wmixR.wk.trans
  exact law_m5R.wk.wk

theorem law_o5L (b : Bool) (n : ℕ) :
    Law (.and x (axAt (0::x) y n b) (.wk (1::x) B q))
      (.wk x (.conj (lit n b) B) (.wk y (lit n (!b)) q)) := by
  apply law_m1L.trans
  apply ((law_m4at b n).andL).trans
  apply law_o4.trans
  apply law_wmixL.wk.trans
  exact law_m5L.wk.wk
