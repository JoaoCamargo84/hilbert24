import ProofsWithoutSyntax.LKStarUnitDFRotate

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Weak.Full

open PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm

variable {ι κ : Type}

open PWS.LKStar.Graph

variable {Γ Δ : ASeq} {N M : Drawing ι} {S : Set Addr} {K J : Set ι}
  {t p q : FPT} {x y z : Addr} {A B : Formula} {r : URule} {f : t.Wire → ι}
  {g k : Graph ι} {name : ι → Option ℕ}

/-- The conclusion and the hub are preserved on all well-formed instances. -/
def Law (p q : FPT) := FGood p → q.WF ∧ q.concl = p.concl ∧ Iso p q

/-- Preservation of the painted trace: the conclusion and the entire lax drawing,
up to a bijection of wires, together with the forced tokens. -/
def PLaw (p q : FPT) := FGood p → q.WF ∧ PaintEq p q

lemma plaw_paint (_ : FGood p) (w : q.WF) (e : PaintEq p q) : q.WF ∧ PaintEq p q := ⟨w, e⟩

lemma law_paint (h : FGood p) (w : q.WF) (e : PaintEq p q) :
    q.WF ∧ q.concl = p.concl ∧ Iso p q := ⟨w,e.concl,e.iso h.1 w⟩

lemma PLaw.law (l : PLaw p q) : Law p q := fun h => law_paint h (l h).1 (l h).2

def Copies (d c : ℕ) := (d = 2 ∧ c = 3) ∨ (d = 3 ∧ c = 2)

lemma only_copy {d c : ℕ} (b : Copies d c)
    (h : FGood (.un .ctr x (.wk (d::x) A p))) :
    Sole p.concl x c ∧ p.concl (c::x) = some A := by
  obtain ⟨B,a,f⟩ := fctr_seq_ne_none h.1.2.1
  have eq : p.concl (c::x) = some A := by
    rcases b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [FPT.concl,addRoot] at a f <;> grind
  refine ⟨⟨by simp [eq],?_⟩,eq⟩
  intro z m n
  have nd : z ≠ d::x := by rintro rfl; exact m h.un.1.2
  have w : (FPT.wk (d::x) A p).concl z ≠ none := by simpa [FPT.concl,addRoot,nd]
  have nx : z ≠ x := by rintro rfl; exact w h.1.2.2
  have e : z ∈ URule.ctr.digits.map (· :: x) :=
    by_contra fun e => w (h.cone_none n nx e)
  rw [mem_ctr_inputs] at e
  unfold Copies at b; grind

theorem plaw_o2 {d c : ℕ} (b : Copies d c) :
    PLaw (.un .ctr x (.wk (d::x) A p)) (p.readdress (dropCopy x c)) := by
  intro h
  obtain ⟨s,a⟩ := only_copy b h
  have hp := h.un.wk
  rw [readdress_drop hp s]
  let σ := promote p x c
  have hs := promote_children hp s
  have m : σ.symm x = c::x := (σ.symm_apply_eq).mpr (promote_main p x c).symm
  refine plaw_paint h ((wf_readdress σ p hs).mpr hp.1)
    ⟨(FPT.readdressWire σ p).symm,?_,fun _ f => forced_readdress σ p hp.1 hs f⟩
  intro ι f
  refine (paint_readdress σ p hs f).trans ?_
  let j := f ∘ (FPT.readdressWire σ p).symm
  let N := paint p j
  let L := addRoot (d::x) (A,empty) N
  change (fun w => N (σ.symm w)) = unOp .ctr x (URule.ctr.fink x L) L
  funext w
  by_cases hw : w = x
  · subst w
    have e : (N (c::x)).map Prod.fst = some A := (fst_paint p j _).trans a
    obtain ⟨⟨_,g⟩,v,rfl⟩ := Option.map_eq_some_iff.mp e
    rw [unOp_self,m,fink_ctr]
    rcases b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [L,addRoot,v,fctrInk,fsumInk,merge,empty]
  by_cases n : x <:+ w
  · have e : p.concl (σ.symm w) = none := by
      by_contra a
      exact hw (σ.symm.injective ((s.only _ a (stemEquiv_symm_cone _ n)).trans m.symm))
    have l : N (σ.symm w) = none := ann_none e
    rw [l]
    by_cases i : w ∈ URule.ctr.digits.map (· :: x)
    · rw [unOp_input _ _ i]
    rw [unOp_of_ne _ _ hw i]
    have r : (FPT.wk (d::x) A p).concl w = none := h.cone_none n hw i
    exact (ann_none (t:=.wk (d::x) A p) (g:=j) r).symm
  have i : w ∉ URule.ctr.digits.map (· :: x) := by
    intro i
    obtain ⟨u,_,rfl⟩ := mem_inputs.mp i
    exact n (List.suffix_cons _ _)
  have nd : w ≠ d::x := by rintro rfl; exact n (List.suffix_cons _ _)
  have eq : σ.symm w = w := stemEquiv_symm_of_not _ n
  simp only [unOp_of_ne _ _ hw i,L,addRoot,ite_eq_right nd,eq]

theorem law_o2 {d c : ℕ} (b : Copies d c) :
    Law (.un .ctr x (.wk (d::x) A p)) (p.readdress (dropCopy x c)) :=
  (plaw_o2 b).law

lemma wk_apart (h : (FPT.wk x A p).concl y = none) : y ≠ x ∧ p.concl y = none := by
  by_cases n : y = x <;> simp [FPT.concl,addRoot,n] at h ⊢; tauto

lemma wk_disj (h : Disj (FPT.wk x A p).concl q.concl) :
    q.concl x = none ∧ Disj p.concl q.concl :=
  ⟨(h x).resolve_left (by simp [FPT.concl,addRoot]),fun z => (h z).imp_left (fun e => (wk_apart e).2)⟩

theorem plaw_ww : PLaw (.wk y B (.wk x A p)) (.wk x A (.wk y B p)) := by
  intro h
  obtain ⟨n,e⟩ := wk_apart h.1.2
  refine plaw_paint h ⟨⟨h.1.1.1,e⟩,by simp [FPT.concl,addRoot,n.symm,h.1.1.2]⟩
    ⟨Equiv.refl _,?_,fun _ _ => rfl⟩
  intro ι f
  change p.Wire → ι at f
  change addRoot x (A,empty) (addRoot y (B,empty) (paint p f)) =
    addRoot y (B,empty) (addRoot x (A,empty) (paint p f))
  funext z; unfold addRoot; split_ifs <;> grind

theorem law_ww : Law (.wk y B (.wk x A p)) (.wk x A (.wk y B p)) :=
  (plaw_ww).law

theorem plaw_wun (b : y ∉ Inputs r x) : PLaw (.un r x (.wk y A p)) (.wk y A (.un r x p)) := by
  intro h
  obtain ⟨n,e⟩ := wk_apart h.1.2.2
  have nb (d) (m : d ∈ r.digits) : d :: x ≠ y :=
    fun k => b (mem_inputs.mpr ⟨_,m,k.symm⟩)
  have a := r.fseq_congr (x:=x) (Γ:=(FPT.wk y A p).concl) (Γ':=p.concl)
    (fun d m => by simp [FPT.concl,addRoot,nb d m])
  refine plaw_paint h ⟨⟨h.1.1.1,a ▸ h.1.2.1,e⟩,?_⟩ ⟨Equiv.refl _,?_,fun _ _ => rfl⟩
  · exact (unOp_of_ne _ _ n.symm b).trans h.1.1.2
  intro ι f
  change p.Wire → ι at f
  let N := paint p f
  let L := addRoot y (A,empty) N
  change addRoot y (A,empty) (unOp r x (r.fink x N) N) = unOp r x (r.fink x L) L
  have v := r.fink_congr (x:=x) (N:=L) (N':=N) (fun d m => by simp [L,addRoot,nb d m])
  rw [v]
  funext z
  by_cases k : z = y
  · subst z; rw [unOp_of_ne _ _ n.symm b]; simp [L,addRoot]
  simp [L,unOp,addRoot,k]

theorem law_wun (b : y ∉ Inputs r x) : Law (.un r x (.wk y A p)) (.wk y A (.un r x p)) :=
  (plaw_wun b).law

theorem plaw_wmixL : PLaw (.mix (.wk x A p) q) (.wk x A (.mix p q)) := by
  intro h
  obtain ⟨k,d⟩ := wk_disj h.1.2.2
  refine plaw_paint h ⟨⟨h.1.1.1,h.1.2.1,d⟩,by simp [FPT.concl,mixOp,h.1.1.2,k]⟩
    ⟨Equiv.refl _,?_,fun _ _ => rfl⟩
  intro ι f
  change p.Wire ⊕ q.Wire → ι at f
  funext z; by_cases n : z = x
  · simp [paint,addRoot,mixOp,n]
  simp only [paint,addRoot,mixOp,ite_eq_right n]; rfl

theorem law_wmixL : Law (.mix (.wk x A p) q) (.wk x A (.mix p q)) :=
  (plaw_wmixL).law

theorem plaw_wmixR : PLaw (.mix p (.wk x A q)) (.wk x A (.mix p q)) := by
  intro h
  obtain ⟨k,d⟩ := wk_disj (p:=q) (q:=p) (x:=x) (A:=A) (fun z => (h.1.2.2 z).symm)
  refine plaw_paint h ⟨⟨h.1.1,h.1.2.1.1,fun z => (d z).symm⟩,by simp [FPT.concl,mixOp,h.1.2.1.2,k]⟩
    ⟨Equiv.refl _,?_,fun _ _ => rfl⟩
  intro ι f
  change p.Wire ⊕ q.Wire → ι at f
  funext z; by_cases n : z = x
  · simp [paint,addRoot,mixOp,n,ann_none k]
  simp only [paint,addRoot,mixOp,ite_eq_right n]; rfl

theorem law_wmixR : Law (.mix p (.wk x A q)) (.wk x A (.mix p q)) :=
  (plaw_wmixR).law

theorem plaw_wandL (b : y ≠ 0::x) :
    PLaw (.and x (.wk y A p) q) (.wk y A (.and x p q)) := by
  intro h
  obtain ⟨l,r,v,w,d,_,_⟩ := h.and_facts
  obtain ⟨a,s⟩ := wk_disj d
  obtain ⟨n,e⟩ := wk_apart v
  have u : y ≠ 1::x := by rintro rfl; exact r a
  have l' : p.concl (0::x) ≠ none := by simpa [FPT.concl,addRoot,b.symm] using l
  refine plaw_paint h ⟨⟨h.1.1.1,h.1.2.1,l',r,e,w,s⟩,?_⟩ ⟨Equiv.refl _,?_,fun _ _ => rfl⟩
  · simp [FPT.concl,andOp,n.symm,b,u,a,h.1.1.2]
  intro ι f
  change p.Wire ⊕ q.Wire → ι at f
  funext z
  by_cases k : z = y
  · subst z; simp [paint,andOp,addRoot,n.symm,b,u]
  simp only [paint,andOp,inkAnd,andV,addRoot,ite_eq_right k,ite_eq_right b.symm]
  rfl

theorem law_wandL (b : y ≠ 0::x) :
    Law (.and x (.wk y A p) q) (.wk y A (.and x p q)) :=
  (plaw_wandL b).law

theorem plaw_wandR (b : y ≠ 1::x) :
    PLaw (.and x p (.wk y B q)) (.wk y B (.and x p q)) := by
  intro h
  obtain ⟨l,r,v,w,d,_,_⟩ := h.and_facts
  obtain ⟨a,s⟩ := wk_disj (p:=q) (q:=p) (x:=y) (A:=B) (fun z => (d z).symm)
  obtain ⟨n,e⟩ := wk_apart w
  have u : y ≠ 0::x := by rintro rfl; exact l a
  have r' : q.concl (1::x) ≠ none := by simpa [FPT.concl,addRoot,b.symm] using r
  refine plaw_paint h ⟨⟨h.1.1,h.1.2.1.1,l,r',v,e,fun z => (s z).symm⟩,?_⟩
    ⟨Equiv.refl _,?_,fun _ _ => rfl⟩
  · simp [FPT.concl,andOp,n.symm,b,u,a,h.1.2.1.2]
  intro ι f
  change p.Wire ⊕ q.Wire → ι at f
  funext z
  by_cases k : z = y
  · subst z; simp [paint,andOp,addRoot,n.symm,b,u,ann_none a]
  simp only [paint,andOp,inkAnd,andV,addRoot,ite_eq_right k,ite_eq_right b.symm]
  rfl

theorem law_wandR (b : y ≠ 1::x) :
    Law (.and x p (.wk y B q)) (.wk y B (.and x p q)) :=
  (plaw_wandR b).law

@[simp] lemma fork_empty (b : Bool) : fork b (empty : Graph ι) empty = empty := by
  cases b <;> simp [fork,empty,Multiset.product]

theorem plaw_o4 :
    PLaw (.and x (.wk (0::x) A p) (.wk (1::x) B q)) (.wk x (.conj A B) (.mix p q)) := by
  intro h
  obtain ⟨_,_,v,w,d,_,_⟩ := h.and_facts
  obtain ⟨a,s⟩ := wk_disj d
  obtain ⟨b,e⟩ := wk_disj (p:=q) (q:=p) (x:=1::x) (A:=B) (fun z => (s z).symm)
  refine plaw_paint h ⟨⟨h.1.1.1,h.1.2.1.1,fun z => (e z).symm⟩,?_⟩
    ⟨Equiv.refl _,?_,fun _ _ => rfl⟩
  · simp [FPT.concl,mixOp,(wk_apart v).2,(wk_apart w).2]
  intro ι f
  change p.Wire ⊕ q.Wire → ι at f
  funext z
  by_cases n : z = x
  · simp [paint,addRoot,n,inkAnd,andV,combineInk]
  by_cases l : z = 0::x
  · simp [paint,addRoot,l,mixOp,ann_none h.1.1.2,ann_none (wk_apart a).2]
  by_cases r : z = 1::x
  · simp [paint,addRoot,r,mixOp,ann_none h.1.2.1.2,ann_none b]
  simp only [paint,mixOp,andOp,addRoot,ite_eq_right n,ite_eq_right l,ite_eq_right r]; rfl

theorem law_o4 :
    Law (.and x (.wk (0::x) A p) (.wk (1::x) B q)) (.wk x (.conj A B) (.mix p q)) :=
  (plaw_o4).law

theorem plaw_o3a : PLaw (.un .or₂ x (.wk (0::x) A p)) (.un (.or₁ A) x p) := by
  intro h
  have k := (wk_apart h.1.2.2).2
  have a : p.concl (1::x) ≠ none := by
    have u := URule.finput_ne_none h.1.2.1 (z:=1::x) (by simp [URule.digits])
    simpa [FPT.concl,addRoot] using u
  refine plaw_paint h ⟨h.1.1.1,by simp [URule.fseq,a],k⟩ ⟨Equiv.refl _,?_,fun _ _ => rfl⟩
  intro ι f
  change p.Wire → ι at f
  funext z
  change paint (FPT.un ( .or₁ A) x p) f z = paint (FPT.un .or₂ x (FPT.wk (0::x) A p)) f z
  by_cases n : z = x
  · subst z
    cases e : paint p f (1::x) <;> simp [paint,URule.fink,addRoot,e]
  by_cases l : z = 0::x
  · subst z; simp [paint,unOp,URule.digits,ann_none h.1.1.2]
  simp [paint,unOp,URule.digits,addRoot,l,n]

theorem law_o3a : Law (.un .or₂ x (.wk (0::x) A p)) (.un (.or₁ A) x p) :=
  (plaw_o3a).law

theorem plaw_o3b : PLaw (.un .or₂ x (.wk (1::x) B p)) (.un (.or₀ B) x p) := by
  intro h
  have k := (wk_apart h.1.2.2).2
  have a : p.concl (0::x) ≠ none := by
    have u := URule.finput_ne_none h.1.2.1 (z:=0::x) (by simp [URule.digits])
    simpa [FPT.concl,addRoot] using u
  refine plaw_paint h ⟨h.1.1.1,by simp [URule.fseq,a],k⟩ ⟨Equiv.refl _,?_,fun _ _ => rfl⟩
  intro ι f
  change p.Wire → ι at f
  funext z
  change paint (FPT.un ( .or₀ B) x p) f z = paint (FPT.un .or₂ x (FPT.wk (1::x) B p)) f z
  by_cases n : z = x
  · subst z
    cases e : paint p f (0::x) <;> simp [paint,URule.fink,addRoot,e]
  by_cases l : z = 1::x
  · subst z; simp [paint,unOp,URule.digits,ann_none h.1.1.2]
  simp [paint,unOp,URule.digits,addRoot,l,n]

theorem law_o3b : Law (.un .or₂ x (.wk (1::x) B p)) (.un (.or₀ B) x p) :=
  (plaw_o3b).law

theorem plaw_o3c : PLaw (.un (.or₀ B) x (.wk (0::x) A p)) (.wk x (.disj A B) p) := by
  intro h
  have k := (wk_apart h.1.2.2).2
  refine plaw_paint h ⟨h.1.1.1,k⟩ ⟨Equiv.refl _,?_,fun _ _ => rfl⟩
  intro ι f
  change p.Wire → ι at f
  funext z
  change paint (FPT.wk x ( .disj A B) p) f z = paint (FPT.un ( .or₀ B) x (FPT.wk (0::x) A p)) f z
  by_cases n : z = x
  · subst z
    simp only [paint,unOp_self,URule.fink,addRoot,↓reduceIte]
    simp
  by_cases l : z = 0::x
  · subst z; simp [paint,unOp,URule.digits,addRoot,ann_none h.1.1.2]
  simp [paint,unOp,URule.digits,addRoot,l,n]

theorem law_o3c : Law (.un (.or₀ B) x (.wk (0::x) A p)) (.wk x (.disj A B) p) :=
  (plaw_o3c).law

theorem plaw_o3d : PLaw (.un (.or₁ A) x (.wk (1::x) B p)) (.wk x (.disj A B) p) := by
  intro h
  have k := (wk_apart h.1.2.2).2
  refine plaw_paint h ⟨h.1.1.1,k⟩ ⟨Equiv.refl _,?_,fun _ _ => rfl⟩
  intro ι f
  change p.Wire → ι at f
  funext z
  change paint (FPT.wk x ( .disj A B) p) f z = paint (FPT.un ( .or₁ A) x (FPT.wk (1::x) B p)) f z
  by_cases n : z = x
  · subst z
    simp only [paint,unOp_self,URule.fink,addRoot,↓reduceIte]
    simp
  by_cases l : z = 1::x
  · subst z; simp [paint,unOp,URule.digits,addRoot,ann_none h.1.1.2]
  simp [paint,unOp,URule.digits,addRoot,l,n]


theorem law_o3d : Law (.un (.or₁ A) x (.wk (1::x) B p)) (.wk x (.disj A B) p) :=
  (plaw_o3d).law

end PWS.LKStar.Units.Structural.Weak.Full
end

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Weak.Full

open PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm
open PWS.LKStar.Units.Structural.Weak.Marked (Clear Eligible pool pool_valid pool_greatest harvest passing)

variable {ι κ : Type}

open PWS.LKStar.Graph

variable {Γ Δ : ASeq} {N M : Drawing ι} {S : Set Addr} {K J : Set ι}
  {t p q : FPT} {x y z : Addr} {A B : Formula} {r : URule} {f : t.Wire → ι}
  {g k : Graph ι} {name : ι → Option ℕ}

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



/-- A marked nullary truth has just one end. Its ordinary conclusion
is retained as a weakening on the auxiliary empty proof. -/
theorem law_truth : Law (.mark x (.one x)) (.wk x top .star) := by
  intro h
  refine ⟨by simp [FPT.WF,FPT.concl],rfl,?_⟩
  let l : (FPT.mark x (.one x)).Wire → Unit := id
  let j : (FPT.wk x top .star).Wire → Unit := Empty.elim
  refine ⟨_,l,j,Function.injective_id,fun u => Empty.elim u,?_⟩
  let K := pool (FPT.mark x (.one x)).concl (lax (.mark x (.one x)) l)
    (forced (.mark x (.one x)) l)
  have a : () ∉ K := by
    exact (pool_valid _ _ _).2 (u:=((),false)) (.inr
      (by simp [l,lax,endsAt,oneOp,support,point]; rfl))
  have dead : keep K (point () false) = empty := by simp [keep,empty,a]
  funext v
  change (oneOp x (point () false) v).map (keep K) =
    (addRoot x empty (fun _ => none) v).map (keep _)
  by_cases d : v = x <;> simp [oneOp,addRoot,d,dead]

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

end PWS.LKStar.Units.Structural.Weak.Full
end
