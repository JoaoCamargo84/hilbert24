import ProofsWithoutSyntax.LKStarUnitDMRotate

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

def bound : MPT → ℕ
  | .star => 0
  | .wk _ _ t | .mark _ t => bound t
  | .one _ | .ax .. => 0
  | .un _ y u => max y.length (bound u)
  | .and y u v => max y.length (max (bound u) (bound v))
  | .mix u v => max (bound u) (bound v)

lemma principal_bound {u : MPT} (h : u.Principals z) : z.length ≤ bound u := by
  induction u with
  | one | ax | star => cases h
  | wk _ _ _ ih | mark _ _ ih => exact ih h
  | un r y u ih =>
    rcases h with rfl|h
    · simp [bound]
    exact le_max_of_le_right (ih h)
  | and y u v i j =>
    rcases h with rfl|h|h
    · simp [bound]
    · exact le_max_of_le_right (le_max_of_le_left (i h))
    exact le_max_of_le_right (le_max_of_le_right (j h))
  | mix u v i j => exact h.elim (fun h => le_max_of_le_left (i h)) (fun h => le_max_of_le_right (j h))

def promote (u : MPT) (x : Addr) (c : ℕ) := liftCopy x c (bound u + 1)

lemma promote_main (u : MPT) (x : Addr) (c : ℕ) : promote u x c (c::x) = x :=
  liftCopy_eq x c _ [] (by simp)

lemma promote_out (u : MPT) (c : ℕ) (n : ¬ x <:+ z) : promote u x c z = z :=
  stemMap_of_not _ n

lemma promote_children {u : MPT} {c : ℕ} (h : MGood u) (s : Sole u.concl x c)
    (y : Addr) (hy : u.Principals y) (d : ℕ) :
    promote u x c (d :: y) = d :: promote u x c y := by
  obtain ⟨z,hz,zy⟩ := MPT.exists_root h.1 (MPT.occurs_of_principals hy)
  by_cases n : x <:+ y
  · have eq : z = c :: x := by
      rcases List.suffix_or_suffix_of_suffix n zy with e|e
      · exact s.only _ hz e
      exact h.2 z _ hz s.main (e.trans (List.suffix_cons c x))
    subst z
    obtain ⟨l,rfl⟩ := zy
    have len := principal_bound hy
    simp only [List.length_append,List.length_cons] at len
    unfold promote
    rw [show d :: (l ++ c :: x) = (d :: l) ++ c :: x from rfl,
      liftCopy_eq x c _ (d::l) (by simp; omega), liftCopy_eq x c _ l (by omega)]
    rfl
  have n' : ¬ x <:+ d :: y := by
    intro e
    rcases List.suffix_cons_iff.mp e with rfl|e
    · have eq := h.2 z _ hz s.main (zy.trans ((List.suffix_cons d y).trans (List.suffix_cons c _)))
      subst z
      exact not_cons_suffix_self d y (suffix_of_cons_suffix zy)
    exact n e
  rw [promote_out u c n', promote_out u c n]
/-- The fixed substitution removing one copy digit. -/
def dropCopy (x : Addr) (c : ℕ) (z : Addr) : Addr :=
  if c :: x <:+ z then z.take (z.length - (c :: x).length) ++ x else z

lemma drop_append (x : Addr) (c : ℕ) (l : Addr) :
    dropCopy x c (l ++ c::x) = l ++ x := by
  simp [dropCopy, List.suffix_append]

lemma drop_out {c : ℕ} (n : ¬ x <:+ z) : dropCopy x c z = z := by
  simp [dropCopy,show ¬c :: x <:+ z from fun e => n (suffix_of_cons_suffix e)]

lemma drop_children {c : ℕ} (h : MGood t) (s : Sole t.concl x c)
    (y : Addr) (hy : t.Principals y) (d : ℕ) :
    dropCopy x c (d :: y) = d :: dropCopy x c y := by
  obtain ⟨z,hz,zy⟩ := MPT.exists_root h.1 (MPT.occurs_of_principals hy)
  by_cases n : x <:+ y
  · have eq : z = c :: x := by
      rcases List.suffix_or_suffix_of_suffix n zy with e|e
      · exact s.only _ hz e
      exact h.2 z _ hz s.main (e.trans (List.suffix_cons c x))
    subst z
    obtain ⟨l,rfl⟩ := zy
    rw [show d :: (l ++ c :: x) = (d :: l) ++ c :: x from rfl,
      drop_append,drop_append]
    rfl
  have n' : ¬ x <:+ d :: y := by
    intro e
    rcases List.suffix_cons_iff.mp e with rfl|e
    · have eq := h.2 z _ hz s.main (zy.trans ((List.suffix_cons d y).trans (List.suffix_cons c _)))
      subst z
      exact not_cons_suffix_self d y (suffix_of_cons_suffix zy)
    exact n e
  rw [drop_out n',drop_out n]

lemma readdress_congr {σ τ : Addr → Addr} (h : t.WF)
    (s : ∀ y, t.Principals y → ∀ d, σ (d::y) = d :: σ y)
    (r : ∀ y, t.Principals y → ∀ d, τ (d::y) = d :: τ y)
    (e : ∀ z, t.concl z ≠ none → σ z = τ z) : t.readdress σ = t.readdress τ := by
  induction t with
  | star => rfl
  | one x => simp [MPT.readdress,e x (by simp [MPT.concl,oneOp])]
  | ax x y n =>
    have l := e x (by simp [MPT.concl,axOp])
    have b := e y (by simp [MPT.concl,axOp, show y ≠ x from Ne.symm h])
    simp [MPT.readdress,l,b]
  | mark x p ih =>
    simp only [MPT.readdress,e x h.2,ih h.1 s r e]
  | wk x A p ih =>
    have m := e x (by simp [MPT.concl,addRoot])
    refine congrArg₂ (fun y u => MPT.wk y A u) m (ih h.1 s r ?_)
    intro z a
    apply e
    by_cases k : z = x <;> simp [MPT.concl,addRoot,k,a]
  | mix p q l b =>
    exact congrArg₂ MPT.mix (l h.1 (fun y m => s y (.inl m)) (fun y m => r y (.inl m))
      (fun z a => e z (mix_ne_none_left a)))
      (b h.2.1 (fun y m => s y (.inr m)) (fun y m => r y (.inr m))
      (fun z a => e z (mix_ne_none_right a)))
  | un u x p ih =>
    have m := e x (by simpa [MPT.concl] using h.2.1)
    refine congrArg₂ (MPT.un u) m (ih h.1 (fun y a => s y (.inr a)) (fun y a => r y (.inr a)) ?_)
    intro z a
    by_cases n : z ∈ Inputs u x
    · obtain ⟨d,_,rfl⟩ := mem_inputs.mp n
      rw [s x (.inl rfl),r x (.inl rfl),m]
    exact e z (wconcl_un_ne_none_of a n h.2.2)
  | and x p q l b =>
    have m := e x (by simpa [MPT.concl] using andSeq_live h.2.2.1 h.2.2.2.1)
    have v (z : Addr) (a : p.concl z ≠ none ∨ q.concl z ≠ none) : σ z = τ z := by
      by_cases k : z = x
      · exact k.symm ▸ m
      by_cases k0 : z = 0::x
      · rw [k0,s x (.inl rfl),r x (.inl rfl),m]
      by_cases k1 : z = 1::x
      · rw [k1,s x (.inl rfl),r x (.inl rfl),m]
      apply e
      simp only [MPT.concl,andOp_of_ne _ _ _ k k0 k1,ne_eq,Option.or_eq_none_iff]
      tauto
    exact congrArg₂ (fun y u => MPT.and y u (q.readdress σ)) m
      (l h.1 (fun y a => s y (.inr (.inl a))) (fun y a => r y (.inr (.inl a)))
        (fun z a => v z (.inl a))) |>.trans
      (congrArg (MPT.and (τ x) (p.readdress τ))
        (b h.2.1 (fun y a => s y (.inr (.inr a))) (fun y a => r y (.inr (.inr a)))
        (fun z a => v z (.inr a))))

lemma readdress_drop {c : ℕ} (h : MGood t) (s : Sole t.concl x c) :
    t.readdress (dropCopy x c) = t.readdress (promote t x c) := by
  apply readdress_congr h.1 (drop_children h s) (promote_children h s)
  intro z a
  by_cases n : x <:+ z
  · rw [s.only z a n,promote_main]
    exact drop_append x c []
  rw [drop_out n,promote_out _ _ n]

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

/-- The conclusion and the hub are preserved on all well-formed instances. -/
def Law (p q : MPT) := MGood p → q.WF ∧ q.concl = p.concl ∧ Iso p q

lemma law_paint (h : MGood p) (w : q.WF) (e : PaintEq p q) :
    q.WF ∧ q.concl = p.concl ∧ Iso p q := ⟨w,e.concl,e.iso h.1 w⟩

def Copies (d c : ℕ) := (d = 2 ∧ c = 3) ∨ (d = 3 ∧ c = 2)

lemma only_copy {d c : ℕ} (b : Copies d c)
    (h : MGood (.un .ctr x (.wk (d::x) A p))) :
    Sole p.concl x c ∧ p.concl (c::x) = some A ∧ contractible A = true := by
  obtain ⟨B,a,f,k⟩ := ctr_seq_ne_none h.1.2.1
  have eq : p.concl (c::x) = some A ∧ contractible A = true := by
    rcases b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [MPT.concl,addRoot] at a f <;> grind
  refine ⟨⟨by simp [eq.1],?_⟩,eq⟩
  intro z m n
  have nd : z ≠ d::x := by rintro rfl; exact m h.un.1.2
  have w : (MPT.wk (d::x) A p).concl z ≠ none := by simpa [MPT.concl,addRoot,nd]
  have nx : z ≠ x := by rintro rfl; exact w h.1.2.2
  have e : z ∈ URule.ctr.digits.map (· :: x) :=
    by_contra fun e => w (h.cone_none n nx e)
  rw [mem_ctr_inputs] at e
  unfold Copies at b; grind

theorem law_o2 {d c : ℕ} (b : Copies d c) :
    Law (.un .ctr x (.wk (d::x) A p)) (p.readdress (dropCopy x c)) := by
  intro h
  obtain ⟨s,a,k⟩ := only_copy b h
  have hp := h.un.wk
  rw [readdress_drop hp s]
  let σ := promote p x c
  have hs := promote_children hp s
  have m : σ.symm x = c::x := (σ.symm_apply_eq).mpr (promote_main p x c).symm
  refine law_paint h ((wf_readdress σ p hs).mpr hp.1)
    ⟨(MPT.readdressWire σ p).symm,?_,fun _ f => forced_readdress σ p hp.1 hs f⟩
  intro ι f
  refine (paint_readdress σ p hs f).trans ?_
  let j := f ∘ (MPT.readdressWire σ p).symm
  let N := paint p j
  let L := addRoot (d::x) (A,empty) N
  change (fun w => N (σ.symm w)) = unOp .ctr x (URule.ctr.ink x L) L
  funext w
  by_cases hw : w = x
  · subst w
    have e : (N (c::x)).map Prod.fst = some A := (fst_paint p j _).trans a
    obtain ⟨⟨_,g⟩,v,rfl⟩ := Option.map_eq_some_iff.mp e
    rw [unOp_self,m,ink_ctr]
    rcases b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [L,addRoot,v,ctrInk,sumInk,k,merge,empty]
  by_cases n : x <:+ w
  · have e : p.concl (σ.symm w) = none := by
      by_contra a
      exact hw (σ.symm.injective ((s.only _ a (stemEquiv_symm_cone _ n)).trans m.symm))
    have l : N (σ.symm w) = none := ann_none e
    rw [l]
    by_cases i : w ∈ URule.ctr.digits.map (· :: x)
    · rw [unOp_input _ _ i]
    rw [unOp_of_ne _ _ hw i]
    have r : (MPT.wk (d::x) A p).concl w = none := h.cone_none n hw i
    exact (ann_none (t:=.wk (d::x) A p) (g:=j) r).symm
  have i : w ∉ URule.ctr.digits.map (· :: x) := by
    intro i
    obtain ⟨u,_,rfl⟩ := mem_inputs.mp i
    exact n (List.suffix_cons _ _)
  have nd : w ≠ d::x := by rintro rfl; exact n (List.suffix_cons _ _)
  have eq : σ.symm w = w := stemEquiv_symm_of_not _ n
  simp only [unOp_of_ne _ _ hw i,L,addRoot,ite_eq_right nd,eq]

lemma wk_apart (h : (MPT.wk x A p).concl y = none) : y ≠ x ∧ p.concl y = none := by
  by_cases n : y = x <;> simp [MPT.concl,addRoot,n] at h ⊢; tauto

lemma wk_disj (h : Disj (MPT.wk x A p).concl q.concl) :
    q.concl x = none ∧ Disj p.concl q.concl :=
  ⟨(h x).resolve_left (by simp [MPT.concl,addRoot]),fun z => (h z).imp_left (fun e => (wk_apart e).2)⟩

theorem law_ww : Law (.wk y B (.wk x A p)) (.wk x A (.wk y B p)) := by
  intro h
  obtain ⟨n,e⟩ := wk_apart h.1.2
  refine law_paint h ⟨⟨h.1.1.1,e⟩,by simp [MPT.concl,addRoot,n.symm,h.1.1.2]⟩
    ⟨Equiv.refl _,?_,fun _ _ => rfl⟩
  intro ι f
  change p.Wire → ι at f
  change addRoot x (A,empty) (addRoot y (B,empty) (paint p f)) =
    addRoot y (B,empty) (addRoot x (A,empty) (paint p f))
  funext z; unfold addRoot; split_ifs <;> grind

theorem law_wun (b : y ∉ Inputs r x) : Law (.un r x (.wk y A p)) (.wk y A (.un r x p)) := by
  intro h
  obtain ⟨n,e⟩ := wk_apart h.1.2.2
  have nb (d) (m : d ∈ r.digits) : d :: x ≠ y :=
    fun k => b (mem_inputs.mpr ⟨_,m,k.symm⟩)
  have a := r.seq_congr (x:=x) (Γ:=(MPT.wk y A p).concl) (Γ':=p.concl)
    (fun d m => by simp [MPT.concl,addRoot,nb d m])
  refine law_paint h ⟨⟨h.1.1.1,a ▸ h.1.2.1,e⟩,?_⟩ ⟨Equiv.refl _,?_,fun _ _ => rfl⟩
  · exact (unOp_of_ne _ _ n.symm b).trans h.1.1.2
  intro ι f
  change p.Wire → ι at f
  let N := paint p f
  let L := addRoot y (A,empty) N
  change addRoot y (A,empty) (unOp r x (r.ink x N) N) = unOp r x (r.ink x L) L
  have v := r.ink_congr (x:=x) (N:=L) (N':=N) (fun d m => by simp [L,addRoot,nb d m])
  rw [v]
  funext z
  by_cases k : z = y
  · subst z; rw [unOp_of_ne _ _ n.symm b]; simp [L,addRoot]
  simp [L,unOp,addRoot,k]

theorem law_wmixL : Law (.mix (.wk x A p) q) (.wk x A (.mix p q)) := by
  intro h
  obtain ⟨k,d⟩ := wk_disj h.1.2.2
  refine law_paint h ⟨⟨h.1.1.1,h.1.2.1,d⟩,by simp [MPT.concl,mixOp,h.1.1.2,k]⟩
    ⟨Equiv.refl _,?_,fun _ _ => rfl⟩
  intro ι f
  change p.Wire ⊕ q.Wire → ι at f
  funext z; by_cases n : z = x
  · simp [paint,addRoot,mixOp,n]
  simp only [paint,addRoot,mixOp,ite_eq_right n]; rfl

theorem law_wmixR : Law (.mix p (.wk x A q)) (.wk x A (.mix p q)) := by
  intro h
  obtain ⟨k,d⟩ := wk_disj (p:=q) (q:=p) (x:=x) (A:=A) (fun z => (h.1.2.2 z).symm)
  refine law_paint h ⟨⟨h.1.1,h.1.2.1.1,fun z => (d z).symm⟩,by simp [MPT.concl,mixOp,h.1.2.1.2,k]⟩
    ⟨Equiv.refl _,?_,fun _ _ => rfl⟩
  intro ι f
  change p.Wire ⊕ q.Wire → ι at f
  funext z; by_cases n : z = x
  · simp [paint,addRoot,mixOp,n,ann_none k]
  simp only [paint,addRoot,mixOp,ite_eq_right n]; rfl

theorem law_wandL (b : y ≠ 0::x) :
    Law (.and x (.wk y A p) q) (.wk y A (.and x p q)) := by
  intro h
  obtain ⟨l,r,v,w,d,_,_⟩ := h.and_facts
  obtain ⟨a,s⟩ := wk_disj d
  obtain ⟨n,e⟩ := wk_apart v
  have u : y ≠ 1::x := by rintro rfl; exact r a
  have l' : p.concl (0::x) ≠ none := by simpa [MPT.concl,addRoot,b.symm] using l
  refine law_paint h ⟨⟨h.1.1.1,h.1.2.1,l',r,e,w,s⟩,?_⟩ ⟨Equiv.refl _,?_,fun _ _ => rfl⟩
  · simp [MPT.concl,andOp,n.symm,b,u,a,h.1.1.2]
  intro ι f
  change p.Wire ⊕ q.Wire → ι at f
  funext z
  by_cases k : z = y
  · subst z; simp [paint,andOp,addRoot,n.symm,b,u]
  simp only [paint,andOp,inkAnd,andV,addRoot,ite_eq_right k,ite_eq_right b.symm]
  rfl

theorem law_wandR (b : y ≠ 1::x) :
    Law (.and x p (.wk y B q)) (.wk y B (.and x p q)) := by
  intro h
  obtain ⟨l,r,v,w,d,_,_⟩ := h.and_facts
  obtain ⟨a,s⟩ := wk_disj (p:=q) (q:=p) (x:=y) (A:=B) (fun z => (d z).symm)
  obtain ⟨n,e⟩ := wk_apart w
  have u : y ≠ 0::x := by rintro rfl; exact l a
  have r' : q.concl (1::x) ≠ none := by simpa [MPT.concl,addRoot,b.symm] using r
  refine law_paint h ⟨⟨h.1.1,h.1.2.1.1,l,r',v,e,fun z => (s z).symm⟩,?_⟩
    ⟨Equiv.refl _,?_,fun _ _ => rfl⟩
  · simp [MPT.concl,andOp,n.symm,b,u,a,h.1.2.1.2]
  intro ι f
  change p.Wire ⊕ q.Wire → ι at f
  funext z
  by_cases k : z = y
  · subst z; simp [paint,andOp,addRoot,n.symm,b,u,ann_none a]
  simp only [paint,andOp,inkAnd,andV,addRoot,ite_eq_right k,ite_eq_right b.symm]
  rfl

@[simp] lemma fork_empty (b : Bool) : fork b (empty : Graph ι) empty = empty := by
  cases b <;> simp [fork,empty,Multiset.product]

theorem law_o4 :
    Law (.and x (.wk (0::x) A p) (.wk (1::x) B q)) (.wk x (.conj A B) (.mix p q)) := by
  intro h
  obtain ⟨_,_,v,w,d,_,_⟩ := h.and_facts
  obtain ⟨a,s⟩ := wk_disj d
  obtain ⟨b,e⟩ := wk_disj (p:=q) (q:=p) (x:=1::x) (A:=B) (fun z => (s z).symm)
  refine law_paint h ⟨⟨h.1.1.1,h.1.2.1.1,fun z => (e z).symm⟩,?_⟩
    ⟨Equiv.refl _,?_,fun _ _ => rfl⟩
  · simp [MPT.concl,mixOp,(wk_apart v).2,(wk_apart w).2]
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

theorem law_o3a : Law (.un .or₂ x (.wk (0::x) A p)) (.un (.or₁ A) x p) := by
  intro h
  have k := (wk_apart h.1.2.2).2
  have a : p.concl (1::x) ≠ none := by
    have u := URule.input_ne_none h.1.2.1 (z:=1::x) (by simp [URule.digits])
    simpa [MPT.concl,addRoot] using u
  refine law_paint h ⟨h.1.1.1,by simp [URule.seq,a],k⟩ ⟨Equiv.refl _,?_,fun _ _ => rfl⟩
  intro ι f
  change p.Wire → ι at f
  funext z
  change paint (MPT.un ( .or₁ A) x p) f z = paint (MPT.un .or₂ x (MPT.wk (0::x) A p)) f z
  by_cases n : z = x
  · subst z
    cases e : paint p f (1::x) <;> simp [paint,URule.ink,addRoot,e]
  by_cases l : z = 0::x
  · subst z; simp [paint,unOp,URule.digits,ann_none h.1.1.2]
  simp [paint,unOp,URule.digits,addRoot,l,n]

theorem law_o3b : Law (.un .or₂ x (.wk (1::x) B p)) (.un (.or₀ B) x p) := by
  intro h
  have k := (wk_apart h.1.2.2).2
  have a : p.concl (0::x) ≠ none := by
    have u := URule.input_ne_none h.1.2.1 (z:=0::x) (by simp [URule.digits])
    simpa [MPT.concl,addRoot] using u
  refine law_paint h ⟨h.1.1.1,by simp [URule.seq,a],k⟩ ⟨Equiv.refl _,?_,fun _ _ => rfl⟩
  intro ι f
  change p.Wire → ι at f
  funext z
  change paint (MPT.un ( .or₀ B) x p) f z = paint (MPT.un .or₂ x (MPT.wk (1::x) B p)) f z
  by_cases n : z = x
  · subst z
    cases e : paint p f (0::x) <;> simp [paint,URule.ink,addRoot,e]
  by_cases l : z = 1::x
  · subst z; simp [paint,unOp,URule.digits,ann_none h.1.1.2]
  simp [paint,unOp,URule.digits,addRoot,l,n]

theorem law_o3c : Law (.un (.or₀ B) x (.wk (0::x) A p)) (.wk x (.disj A B) p) := by
  intro h
  have k := (wk_apart h.1.2.2).2
  refine law_paint h ⟨h.1.1.1,k⟩ ⟨Equiv.refl _,?_,fun _ _ => rfl⟩
  intro ι f
  change p.Wire → ι at f
  funext z
  change paint (MPT.wk x ( .disj A B) p) f z = paint (MPT.un ( .or₀ B) x (MPT.wk (0::x) A p)) f z
  by_cases n : z = x
  · subst z
    simp only [paint,unOp_self,URule.ink,addRoot,↓reduceIte]
    simp
  by_cases l : z = 0::x
  · subst z; simp [paint,unOp,URule.digits,addRoot,ann_none h.1.1.2]
  simp [paint,unOp,URule.digits,addRoot,l,n]

theorem law_o3d : Law (.un (.or₁ A) x (.wk (1::x) B p)) (.wk x (.disj A B) p) := by
  intro h
  have k := (wk_apart h.1.2.2).2
  refine law_paint h ⟨h.1.1.1,k⟩ ⟨Equiv.refl _,?_,fun _ _ => rfl⟩
  intro ι f
  change p.Wire → ι at f
  funext z
  change paint (MPT.wk x ( .disj A B) p) f z = paint (MPT.un ( .or₁ A) x (MPT.wk (1::x) B p)) f z
  by_cases n : z = x
  · subst z
    simp only [paint,unOp_self,URule.ink,addRoot,↓reduceIte]
    simp
  by_cases l : z = 1::x
  · subst z; simp [paint,unOp,URule.digits,addRoot,ann_none h.1.1.2]
  simp [paint,unOp,URule.digits,addRoot,l,n]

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

lemma mark_and {i : (MPT.and x p q).Wire → ι} (h : MGood (.and x p q)) :
    endsAt (lax (.and x p q) i) x =
      endsAt (lax p (i ∘ Sum.inl)) (0::x) + endsAt (lax q (i ∘ Sum.inr)) (1::x) := by
  obtain ⟨_,_,a⟩ := slot_of h.and.1.1 (i ∘ Sum.inl) h.1.2.2.1
  obtain ⟨_,_,b⟩ := slot_of h.and.2.1 (i ∘ Sum.inr) h.1.2.2.2.1
  rw [endsAt_of_some (and_main (i:=i) a b).2,endsAt_of_some a.2,endsAt_of_some b.2,support_fork]

lemma mark_un (h : MGood (.un r x p)) (l : p.Wire → ι) :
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
    ⟨h.mark.1.1,fun _ a => r.input_ne_none h.mark.1.2.1 a⟩
  have c : (MPT.un r x (marks (Inputs r x) p)).concl = (MPT.un r x p).concl := by
    simp [MPT.concl]
  let e := markWire (Inputs r x) p
  refine ⟨⟨m,by simpa using h.mark.1.2.1,by simpa using h.mark.1.2.2⟩,c,
    iso_id c.symm e e.injective ?_ ?_⟩
  · exact congrArg (fun N => unOp r x (r.graph x N) N) (lax_marks (Inputs r x) p id).symm
  exact (congrArg (forced p id ∪ ·) (mark_un h.mark id)).trans (forced_marks _ p id).symm

theorem law_m2side (n : y ≠ x) : Law (.mark y (.un r x p)) (.un r x (.mark y p)) := by
  intro h
  have a := h.1.2
  change (MPT.un r x p).concl y ≠ none at a
  simp only [MPT.concl,unOp,ite_eq_right n] at a
  split at a
  · contradiction
  next b =>
    refine ⟨⟨⟨h.mark.1.1,a⟩,h.mark.1.2⟩,rfl,iso_id rfl id Function.injective_id rfl ?_⟩
    exact congrArg (fun v => forced p id ∪ {u | u ∈ (v.map Graph.support).getD 0})
      (unOp_of_ne _ _ n b)

theorem law_m2wk (n : y ≠ x) : Law (.mark y (.wk x A p)) (.wk x A (.mark y p)) := by
  intro h
  have a : p.concl y ≠ none := by simpa [MPT.concl,addRoot,n] using h.1.2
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

def axPad (x y : Addr) (n : ℕ) : MPT := .wk x (.lit n false) (.wk y (.lit n true) .star)

theorem law_m4 {n : ℕ} (b : z = x ∨ z = y) :
    Law (.mark z (.ax x y n)) (axPad x y n) := by
  intro h
  have w : x ≠ y := h.1.1
  refine ⟨by simp [axPad,MPT.WF,MPT.concl,addRoot,w],rfl,?_⟩
  let l : (MPT.mark z (.ax x y n)).Wire → Unit := id
  let j : (axPad x y n).Wire → Unit := Empty.elim
  refine ⟨_,l,j,Function.injective_id,fun u => Empty.elim u,?_⟩
  let K := pool (MPT.mark z (.ax x y n)).concl (lax (.mark z (.ax x y n)) l)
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

lemma Law.good (l : Law p q) (h : MGood p) : MGood q :=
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

def axAt (x y : Addr) (n : ℕ) (b : Bool) : MPT :=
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

/-- A marked nullary truth has just one end. Its ordinary conclusion
is retained as a weakening on the auxiliary empty proof. -/
theorem law_truth : Law (.mark x (.one x)) (.wk x top .star) := by
  intro h
  refine ⟨by simp [MPT.WF,MPT.concl],rfl,?_⟩
  let l : (MPT.mark x (.one x)).Wire → Unit := id
  let j : (MPT.wk x top .star).Wire → Unit := Empty.elim
  refine ⟨_,l,j,Function.injective_id,fun u => Empty.elim u,?_⟩
  let K := pool (MPT.mark x (.one x)).concl (lax (.mark x (.one x)) l)
    (forced (.mark x (.one x)) l)
  have a : () ∉ K := by
    exact (pool_valid _ _ _).2 (u:=((),false)) (.inr
      (by simp [l,lax,endsAt,oneOp,support,point]; rfl))
  have dead : keep K (point () false) = empty := by simp [keep,empty,a]
  funext v
  change (oneOp x (point () false) v).map (keep K) =
    (addRoot x empty (fun _ => none) v).map (keep _)
  by_cases d : v = x <;> simp [oneOp,addRoot,d,dead]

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

/-! Single root patterns O1–O4 and M1–M5. The two binary side conditions
only specify which premise contains the marked occurrence. -/

inductive Rule : MPT → MPT → Prop where
  | o2 {x : Addr} {A : Formula} {p : MPT} {d c : ℕ} (b : Copies d c) :
      Rule (.un .ctr x (.wk (d::x) A p)) (p.readdress (dropCopy x c))
  | ww {x : Addr} {y : Addr} {A : Formula} {B : Formula} {p : MPT} :
      Rule (.wk y B (.wk x A p)) (.wk x A (.wk y B p))
  | wun {x : Addr} {y : Addr} {A : Formula} {r : URule} {p : MPT} (b : y ∉ Inputs r x) :
      Rule (.un r x (.wk y A p)) (.wk y A (.un r x p))
  | wmixL {x : Addr} {A : Formula} {p : MPT} {q : MPT} :
      Rule (.mix (.wk x A p) q) (.wk x A (.mix p q))
  | wmixR {x : Addr} {A : Formula} {p : MPT} {q : MPT} :
      Rule (.mix p (.wk x A q)) (.wk x A (.mix p q))
  | wandL {x : Addr} {y : Addr} {A : Formula} {p : MPT} {q : MPT} (b : y ≠ 0::x) :
      Rule (.and x (.wk y A p) q) (.wk y A (.and x p q))
  | wandR {x : Addr} {y : Addr} {B : Formula} {p : MPT} {q : MPT} (b : y ≠ 1::x) :
      Rule (.and x p (.wk y B q)) (.wk y B (.and x p q))
  | o4 {x : Addr} {A : Formula} {B : Formula} {p : MPT} {q : MPT} :
      Rule (.and x (.wk (0::x) A p) (.wk (1::x) B q)) (.wk x (.conj A B) (.mix p q))
  | o3a {x : Addr} {A : Formula} {p : MPT} :
      Rule (.un .or₂ x (.wk (0::x) A p)) (.un (.or₁ A) x p)
  | o3b {x : Addr} {B : Formula} {p : MPT} :
      Rule (.un .or₂ x (.wk (1::x) B p)) (.un (.or₀ B) x p)
  | o3c {x : Addr} {A : Formula} {B : Formula} {p : MPT} :
      Rule (.un (.or₀ B) x (.wk (0::x) A p)) (.wk x (.disj A B) p)
  | o3d {x : Addr} {A : Formula} {B : Formula} {p : MPT} :
      Rule (.un (.or₁ A) x (.wk (1::x) B p)) (.wk x (.disj A B) p)
  | m2un {x : Addr} {r : URule} {p : MPT} :
      Rule (.mark x (.un r x p)) (.un r x (marks (Inputs r x) p))
  | m2side {x : Addr} {y : Addr} {r : URule} {p : MPT} (n : y ≠ x) :
      Rule (.mark y (.un r x p)) (.un r x (.mark y p))
  | m2wk {x : Addr} {y : Addr} {A : Formula} {p : MPT} (n : y ≠ x) :
      Rule (.mark y (.wk x A p)) (.wk x A (.mark y p))
  | m2and {x : Addr} {p : MPT} {q : MPT} :
      Rule (.mark x (.and x p q)) (.and x (.mark (0::x) p) (.mark (1::x) q))
  | m2mixL {y : Addr} {p : MPT} {q : MPT} (a : p.concl y ≠ none) :
      Rule (.mark y (.mix p q)) (.mix (.mark y p) q)
  | m2mixR {y : Addr} {p : MPT} {q : MPT} (a : q.concl y ≠ none) :
      Rule (.mark y (.mix p q)) (.mix p (.mark y q))
  | m2andL {x : Addr} {y : Addr} {p : MPT} {q : MPT} (a : p.concl y ≠ none) (n : y ≠ 0::x) :
      Rule (.mark y (.and x p q)) (.and x (.mark y p) q)
  | m2andR {x : Addr} {y : Addr} {p : MPT} {q : MPT} (a : q.concl y ≠ none) (n : y ≠ 1::x) :
      Rule (.mark y (.and x p q)) (.and x p (.mark y q))
  | m2comm {x : Addr} {y : Addr} {p : MPT} :
      Rule (.mark y (.mark x p)) (.mark x (.mark y p))
  | m2idem {x : Addr} {p : MPT} :
      Rule (.mark x (.mark x p)) (.mark x p)
  | m3 {x : Addr} {A : Formula} {p : MPT} :
      Rule (.mark x (.wk x A p)) (.wk x A p)
  | m5L {p : MPT} :
      Rule (.mix .star p) p
  | m5R {p : MPT} :
      Rule (.mix p .star) p
  | m1R {x : Addr} {A : Formula} {p : MPT} {q : MPT} :
      Rule (.and x (.wk (0::x) A p) q) (.and x (.wk (0::x) A p) (.mark (1::x) q))
  | m1L {x : Addr} {B : Formula} {p : MPT} {q : MPT} :
      Rule (.and x p (.wk (1::x) B q)) (.and x (.mark (0::x) p) (.wk (1::x) B q))
  | mTruth {x : Addr} : Rule (.mark x (.one x)) (.wk x .top .star)
  | m4 {x : Addr} {y : Addr} {z : Addr} {n : ℕ} (b : z = x ∨ z = y) :
      Rule (.mark z (.ax x y n)) (axPad x y n)

theorem Rule.law (a : Rule p q) : Law p q := by
  cases a with
  | o2 b => exact law_o2 b
  | ww => exact law_ww
  | wun b => exact law_wun b
  | wmixL => exact law_wmixL
  | wmixR => exact law_wmixR
  | wandL b => exact law_wandL b
  | wandR b => exact law_wandR b
  | o4 => exact law_o4
  | o3a => exact law_o3a
  | o3b => exact law_o3b
  | o3c => exact law_o3c
  | o3d => exact law_o3d
  | m2un => exact law_m2un
  | m2side n => exact law_m2side n
  | m2wk n => exact law_m2wk n
  | m2and => exact law_m2and
  | m2mixL a => exact law_m2mixL a
  | m2mixR a => exact law_m2mixR a
  | m2andL a n => exact law_m2andL a n
  | m2andR a n => exact law_m2andR a n
  | m2comm => exact law_m2comm
  | m2idem => exact law_m2idem
  | m3 => exact law_m3
  | m5L => exact law_m5L
  | m5R => exact law_m5R
  | m1R => exact law_m1R
  | m1L => exact law_m1L
  | mTruth => exact law_truth
  | m4 b => exact law_m4 b

/-- With the flag off we have precisely the moves used in Lemma R.
With it on we also allow all the rotation families. -/
inductive Step : Bool → MPT → MPT → Prop where
  | localRule {b : Bool} {p q : MPT} : Rule p q → MGood p → Step b p q
  | perm {p q : MPT} : Rotation p q → Step true p q
  | ctx {b : Bool} {p q : MPT} (C : Context) : Step b p q → Step b (C.plug p) (C.plug q)

variable {b : Bool}

lemma Step.structural (a : Step b p q) : (p.WF ↔ q.WF) ∧ p.concl = q.concl := by
  induction a with
  | localRule m h => exact ⟨iff_of_true h.1 (m.law h).1,(m.law h).2.1.symm⟩
  | perm h => exact ⟨iff_of_true h.sound.1.1 h.good.1,h.sound.2.2.concl.symm⟩
  | ctx C _ ih => exact ⟨plug_wf C ih.2 ih.1,plug_concl C ih.2⟩

/-- Proposition S. The result includes arbitrary marked contexts. -/
theorem propositionS (a : Step b p q) : Law p q := by
  induction a with
  | localRule m _ => exact m.law
  | perm m => exact law_rot m
  | ctx C _ ih => exact ih.context C

def Steps (b : Bool) : MPT → MPT → Prop := Relation.EqvGen (Step b)
abbrev LocalEq := Steps false
abbrev MarkedEq := Steps true

namespace Steps

lemma one (a : Step b p q) : Steps b p q := .rel _ _ a
lemma refl (p : MPT) : Steps b p p := Relation.EqvGen.refl _
lemma symm (a : Steps b p q) : Steps b q p := Relation.EqvGen.symm _ _ a
lemma trans (a : Steps b p q) (d : Steps b q t) : Steps b p t := Relation.EqvGen.trans _ _ _ a d

lemma ctx (C : Context) (a : Steps b p q) : Steps b (C.plug p) (C.plug q) := by
  induction a with
  | rel _ _ m => exact one (.ctx C m)
  | refl => exact refl _
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j

lemma structural (a : Steps b p q) : (p.WF ↔ q.WF) ∧ p.concl = q.concl := by
  induction a with
  | rel _ _ m => exact m.structural
  | refl => exact ⟨Iff.rfl,rfl⟩
  | symm _ _ _ i => exact ⟨i.1.symm,i.2.symm⟩
  | trans _ _ _ _ _ i j => exact ⟨i.1.trans j.1,i.2.trans j.2⟩

lemma good (a : Steps b p q) (h : MGood p) : MGood q :=
  ⟨a.structural.1.mp h.1,by rw [← a.structural.2]; exact h.2⟩

theorem sound (a : Steps b p q) (h : MGood p) : Iso p q := by
  induction a with
  | rel _ _ m => exact (propositionS m h).2.2
  | refl => exact Iso.refl _
  | symm _ _ e i => exact (i ((Steps.symm e).good h)).symm
  | trans _ _ _ e _ i j => exact (i h).trans (j (good e h))

lemma promote (a : Steps false p q) : Steps true p q := by
  have lift {b : Bool} {t u : MPT} (a : Step b t u) : Step true t u := by
    induction a with
    | localRule m h => exact .localRule m h
    | perm m => exact .perm m
    | ctx C _ i => exact .ctx C i
  induction a with
  | rel _ _ m => exact one (lift m)
  | refl => exact refl _
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j

end Steps

/-- A local derivation applicable to every well-formed instance of its source. -/
def Travel (p q : MPT) : Prop := MGood p → LocalEq p q

lemma Travel.single (m : Rule p q) : Travel p q := fun h => Steps.one (.localRule m h)
lemma Travel.trans (a : Travel p q) (d : Travel q t) : Travel p t :=
  fun h => (a h).trans (d ((a h).good h))
lemma Travel.ctx (C : Context) (a : Travel p q) : Travel (C.plug p) (C.plug q) :=
  fun h => (a (Context.good h)).ctx C
lemma Travel.wk (a : Travel p q) : Travel (.wk x A p) (.wk x A q) := a.ctx (.wk x A .hole)
lemma Travel.andL (a : Travel p q) : Travel (.and x p t) (.and x q t) := a.ctx (.andL x .hole t)
lemma Travel.andR (a : Travel p q) : Travel (.and x t p) (.and x t q) := a.ctx (.andR x t .hole)

/-! O5 is derived, including both orientations of the axiom. -/

theorem derive_m4at (b : Bool) (n : ℕ) : Travel (.mark x (axAt x y n b))
    (.wk x (lit n b) (.wk y (lit n (!b)) .star)) := by
  cases b
  · exact Travel.single (.m4 (.inl rfl))
  exact (Travel.single (.m4 (.inr rfl))).trans (Travel.single .ww)

theorem derive_o5R (b : Bool) (n : ℕ) :
    Travel (.and x (.wk (0::x) A p) (axAt (1::x) y n b))
      (.wk x (.conj A (lit n b)) (.wk y (lit n (!b)) p)) := by
  apply (Travel.single .m1R).trans
  apply ((derive_m4at b n).andR).trans
  apply (Travel.single .o4).trans
  apply (Travel.single .wmixR).wk.trans
  exact (Travel.single .m5R).wk.wk

theorem derive_o5L (b : Bool) (n : ℕ) :
    Travel (.and x (axAt (0::x) y n b) (.wk (1::x) B q))
      (.wk x (.conj (lit n b) B) (.wk y (lit n (!b)) q)) := by
  apply (Travel.single .m1L).trans
  apply ((derive_m4at b n).andL).trans
  apply (Travel.single .o4).trans
  apply (Travel.single .wmixL).wk.trans
  exact (Travel.single .m5L).wk.wk

end PWS.LKStar.Units.Structural.Weak.Marked
end
