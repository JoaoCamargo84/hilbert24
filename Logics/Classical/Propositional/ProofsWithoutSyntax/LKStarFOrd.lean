import ProofsWithoutSyntax.LKStarFDrop

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Full

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm

variable {ι κ : Type}

open PWS.LKStar.Graph

variable {Γ Δ : ASeq} {N M : Drawing ι} {S : Set Addr} {K J : Set ι}
  {t p q : FPT} {x y z : Addr} {A B : Formula} {r : URule} {f : t.Wire → ι}
  {g k : Graph ι} {name : ι → ℕ}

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