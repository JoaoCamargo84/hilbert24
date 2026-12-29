import ProofsWithoutSyntax.LKStarUnitDWFusion

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Weak

-- Contraction of constants is a local choice of calculus.
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [pol : Policy]

open PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm

variable {ι κ : Type}

open PWS.LKStar.Graph

variable {Γ Δ : ASeq} {N M : Drawing ι} {S : Set Addr} {K J : Set ι}
  {t p q : WPT} {x y z : Addr} {A B : Formula} {r : URule} {f : t.Wire → ι}
  {g k : Graph ι} {name : ι → Option ℕ}

/-! Readdressing a sole contraction input.  At the finitely many relevant
depths this is prefix deletion. We extend it to a permutation only to use
the G4 transport lemmas. The extension can move unused addresses. -/

def liftTail (e : Addr ≃ Addr) : Addr ≃ Addr where
  toFun l := match l with | [] => [] | d :: s => d :: e s
  invFun l := match l with | [] => [] | d :: s => d :: e.symm s
  left_inv l := by cases l <;> simp
  right_inv l := by cases l <;> simp

def shorten (c : ℕ) : ℕ → Addr ≃ Addr
  | 0 => Equiv.swap [c] []
  | n+1 => (Equiv.swap [c] []).trans (liftTail (shorten c n))

lemma shorten_apply (c n : ℕ) (l : Addr) (h : l.length ≤ n) :
    shorten c n (l ++ [c]) = l := by
  induction n generalizing l with
  | zero =>
    obtain rfl : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact Equiv.swap_apply_left _ _
  | succ n ih =>
    cases l with
    | nil => simp [shorten,liftTail]
    | cons d l =>
      have ne : d :: (l ++ [c]) ≠ [c] := by simp
      rw [shorten,List.cons_append,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne ne (by simp)]
      exact congrArg (List.cons d) (ih l (by simpa using h))

def backwards : Addr ≃ Addr :=
  ⟨List.reverse,List.reverse,List.reverse_reverse,List.reverse_reverse⟩

def liftCopy (x : Addr) (c n : ℕ) :=
  stemEquiv x (backwards.trans ((shorten c n).trans backwards))

lemma liftCopy_eq (x : Addr) (c n : ℕ) (l : Addr) (h : l.length ≤ n) :
    liftCopy x c n (l ++ c :: x) = l ++ x := by
  rw [show l ++ c :: x = (l ++ [c]) ++ x by simp]
  unfold liftCopy stemEquiv
  simp only [Equiv.coe_fn_mk,stemMap_append,Equiv.trans_apply,backwards,List.reverse_reverse]
  rw [shorten_apply c n l h]

def bound : PT → ℕ
  | .one _ | .ax .. => 0
  | .un _ y u => max y.length (bound u)
  | .and y u v => max y.length (max (bound u) (bound v))
  | .mix u v => max (bound u) (bound v)

lemma principal_bound {u : PT} (h : u.Principals z) : z.length ≤ bound u := by
  induction u with
  | one | ax => cases h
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

def promote (u : PT) (x : Addr) (c : ℕ) := liftCopy x c (bound u + 1)

lemma promote_main (u : PT) (x : Addr) (c : ℕ) : promote u x c (c::x) = x :=
  liftCopy_eq x c _ [] (by simp)

lemma promote_out (u : PT) (c : ℕ) (n : ¬ x <:+ z) : promote u x c z = z :=
  stemMap_of_not _ n

structure Sole (Γ : ASeq) (x : Addr) (c : ℕ) : Prop where
  main : Γ (c :: x) ≠ none
  only : ∀ z, Γ z ≠ none → x <:+ z → z = c :: x

lemma promote_children {u : PT} {c : ℕ} (h : Good u) (s : Sole u.concl x c)
    (y : Addr) (hy : u.Principals y) (d : ℕ) :
    promote u x c (d :: y) = d :: promote u x c y := by
  obtain ⟨z,hz,zy⟩ := PT.exists_root h.1 (PT.occurs_of_principals hy)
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

lemma direct_readdress (σ : Addr ≃ Addr) (u : PT) (hw : u.WF)
    (hs : ∀ y, u.Principals y → ∀ d, σ (d :: y) = d :: σ y) (j : u.Wire → ι) (z : Addr) :
    Perm.direct (u.readdress σ) (j ∘ PT.readdressWire σ u) z = Perm.direct u j (σ.symm z) := by
  rw [direct_eq_E ((wf_readdress σ u hs).mpr hw),direct_eq_E hw,annotate_readdress σ u hs]
  simp [Perm.E,Function.comp_def]

/-! The labelled output contains only the surviving axioms. -/
inductive Part (ι : Type) where
  | zero
  | tree (u : PT) (j : u.Wire → ι)

namespace Part

variable {a b : Part ι}

def proof : Part ι → Option PT
  | .zero => none
  | .tree u _ => some u

def concl : Part ι → ASeq
  | .zero => fun _ => none
  | .tree u _ => u.concl

def draw : Part ι → Drawing ι
  | .zero => fun _ => none
  | .tree u j => Perm.direct u j

def wires : Part ι → Set ι
  | .zero => ∅
  | .tree _ j => Set.range j

def OK : Part ι → Prop
  | .zero => True
  | .tree u j => u.WF ∧ Function.Injective j

def join : Part ι → Part ι → Part ι
  | .zero, a => a
  | a, .zero => a
  | .tree u j, .tree v l => .tree (.mix u v) (Sum.elim j l)

def pair (x : Addr) : Part ι → Part ι → Part ι
  | .tree u j, .tree v l => .tree (.and x u v) (Sum.elim j l)
  | _, _ => .zero

def unary (r : URule) (x : Addr) : Part ι → Part ι
  | .zero => .zero
  | .tree u j => .tree (.un r x u) j

def rise (x : Addr) (c : ℕ) : Part ι → Part ι
  | .zero => .zero
  | .tree u j => .tree (u.readdress (promote u x c)) (j ∘ PT.readdressWire (promote u x c) u)

lemma rise_spec {c : ℕ} (h : a.OK) (inc : Incomp a.concl) (s : Sole a.concl x c) :
    (a.rise x c).OK ∧ (a.rise x c).wires = a.wires ∧
    (a.rise x c).concl x = a.concl (c::x) ∧ (a.rise x c).draw x = a.draw (c::x) ∧
    ∀ z, z ≠ x → (a.rise x c).concl z = (if z = c::x then none else a.concl z) ∧
      (a.rise x c).draw z = (if z = c::x then none else a.draw z) := by
  cases a with
  | zero => exact (s.main rfl).elim
  | tree u j =>
    let σ := promote u x c
    have hs := promote_children (u:=u) ⟨h.1,inc⟩ s
    have m : σ.symm x = c::x := (σ.symm_apply_eq).mpr (promote_main u x c).symm
    refine ⟨⟨(wf_readdress σ u hs).mpr h.1,h.2.comp (PT.readdressWire σ u).injective⟩,?_,
      (concl_readdress σ u hs x).trans (congrArg u.concl m),
      (direct_readdress σ u h.1 hs j x).trans (congrArg (Perm.direct u j) m),?_⟩
    · change Set.range (j ∘ PT.readdressWire σ u) = Set.range j
      rw [Set.range_comp,Equiv.range_eq_univ,Set.image_univ]
    intro z n
    simp only [rise,concl,draw,concl_readdress _ _ hs,direct_readdress _ _ h.1 hs]
    by_cases l : x <:+ z
    · have d : u.concl (σ.symm z) = none := by
        by_contra e
        have q := s.only _ e (stemEquiv_symm_cone _ l)
        exact n ((σ.symm.injective) (q.trans m.symm))
      have k : Perm.direct u j (σ.symm z) = none := by
        rw [direct_eq_E h.1]
        simp [Perm.E,annotate_eq_none,d]
      by_cases b : z = c::x
      · simp only [ite_eq_left b]; exact ⟨d,k⟩
      have e : u.concl z = none := by by_contra f; exact b (s.only _ f l)
      have w : Perm.direct u j z = none := by
        rw [direct_eq_E h.1]
        simp [Perm.E,annotate_eq_none,e]
      simp only [ite_eq_right b]
      exact ⟨d.trans e.symm,k.trans w.symm⟩
    have b : z ≠ c::x := by rintro rfl; exact l (List.suffix_cons _ _)
    have e : (promote u x c).symm z = z := stemEquiv_symm_of_not _ l
    simp [b,e]

end Part

end PWS.LKStar.Units.Structural.Weak
end

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Weak

-- Contraction of constants is a local choice of calculus.
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [pol : Policy]

open PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm

variable {ι κ : Type}

open PWS.LKStar.Graph

variable {Γ Δ : ASeq} {N M : Drawing ι} {S : Set Addr} {K J : Set ι}
  {t p q : WPT} {x y z : Addr} {A B : Formula} {r : URule} {f : t.Wire → ι}
  {g k : Graph ι} {name : ι → Option ℕ}

/-! Restricting closed sub-couplings through the rules. A forced set may
contain irrelevant addresses, which have no effect. -/

abbrev Valid (t : WPT) (f : t.Wire → ι) := Allowed t.concl (lax t f)
abbrev Pass (S : Set Addr) (K : Set ι) (z : Addr) (A : Formula) (g : Graph ι) :=
  Skew A (keep K g) ∧ ((keep K g).Active → z ∉ S)

def pull (S : Set Addr) (r : URule) (x : Addr) : Set Addr :=
  {z | if z ∈ Inputs r x then x ∈ S else z ∈ S}

def force (S : Set Addr) (y : Addr) (D : Prop) : Set Addr :=
  {z | if z = y then D else z ∈ S}

lemma typed_any (h : WGood t) (hf : Function.Injective f) :
    Each t.concl (lax t f) (fun _ => Typed (Function.extend f t.atom (fun _ => none))) :=
  typed_lax h hf (fun _ => hf.extend_apply _ _ _)

lemma slot_range (h : WGood t) (hf : Function.Injective f) (a : At t f z A g)
    {u : Token ι} (m : u ∈ g.support) : u.1 ∈ Set.range f :=
  (distinct_lax h.1 hf).range z u ((endsAt_of_some a.2).symm ▸ m)

lemma keep_of_range (h : WGood t) (hf : Function.Injective f)
    (e : ∀ i, f i ∈ K ↔ f i ∈ J) (a : At t f z A g) : keep K g = keep J g := by
  apply keep_congr _ (typed_any h hf a).closed
  intro u m
  obtain ⟨i,hi⟩ := slot_range h hf a m
  rw [← hi]; exact e i

lemma valid_congr (h : WGood t) (hf : Function.Injective f)
    (e : ∀ i, f i ∈ K ↔ f i ∈ J) (v : Valid t f S K) : Valid t f S J := by
  intro z A g a
  rw [← keep_of_range h hf e a]
  exact v a

lemma valid_wk (h : WGood (.wk x A t)) :
    Valid (.wk x A t) f S K ↔ Valid t f S K := by
  constructor
  · intro v z B g a
    exact v ((wk_slot h).mpr (.inr a))
  intro v z B g a
  rcases (wk_slot h).mp a with ⟨_,_,rfl⟩|a
  · rw [keep_empty]; exact ⟨empty_lifts,fun m => (inactive_empty m).elim⟩
  exact v a

lemma valid_mix {i : (WPT.mix p q).Wire → ι} (h : WGood (.mix p q)) :
    Valid (.mix p q) i S K ↔ Valid p (i ∘ Sum.inl) S K ∧ Valid q (i ∘ Sum.inr) S K :=
  ⟨fun v => ⟨fun _ _ _ a => v ((mix_slot h).mpr (.inl a)),
    fun _ _ _ b => v ((mix_slot h).mpr (.inr b))⟩,
   fun v _ _ _ d => ((mix_slot h).mp d).elim (fun a => v.1 a) (fun b => v.2 b)⟩

lemma pass_or (hg : Typed name A g) (hk : Typed name B k)
    (d : (fork false g k).support.Nodup) :
    Pass S K x (.disj A B) (fork false g k) ↔ Pass S K x A g ∧ Pass S K x B k := by
  rw [support_fork] at d
  have ll : Skew (.disj A B) (fork false (keep K g) (keep K k)) ↔ _ :=
    ulifts_fork (b:=false) (hg.keep K) (hk.keep K) (dkeep (Multiset.disjoint_of_nodup_add d) K)
      (leaf_nonempty A) (leaf_nonempty B)
  simp only [Pass,keep_fork,ll,active_fork,Bool.false_eq_true,IsEmpty.forall_iff,Skew]
  tauto

lemma pass_merge (hg : Typed name A g) (hk : Typed name A k)
    (d : (merge g k).support.Nodup) :
    Pass S K x A (merge g k) ↔ Pass S K x A g ∧ Pass S K x A k := by
  rw [support_merge] at d
  have ll := ulifts_merge (hg.keep K) (hk.keep K) (dkeep (Multiset.disjoint_of_nodup_add d) K)
  simp only [Pass,keep_merge,Skew,ll,active_merge]
  tauto

lemma pass_empty : Pass S K x A (empty : Graph ι) := by
  rw [Pass,keep_empty]; exact ⟨empty_lifts,fun m => (inactive_empty m).elim⟩

lemma pass_un (h : WGood (.un r x t)) (hf : Function.Injective f)
    (a : At (.un r x t) f x A g) :
    Pass S K x A g ↔ ∀ z ∈ Inputs r x, ∀ B k, At t f z B k → Pass S K x B k := by
  have l := typed_any h.un hf
  have d := a.nodup h.1 hf
  have localize {z B k} (e : At t f z B k) :
      (∀ C m, At t f z C m → Pass S K x C m) ↔ Pass S K x B k :=
    ⟨fun v => v _ _ e,fun v _ _ w => by obtain ⟨rfl,rfl⟩ := w.unique e; exact v⟩
  cases r with
  | or₀ B =>
    obtain ⟨_,_,b⟩ := input_slot h f 0 (by simp [URule.digits])
    obtain ⟨rfl,rfl⟩ := a.unique (or0_slot B b)
    simp [Inputs,URule.digits,localize b]
    exact (pass_or (S:=S) (K:=K) (x:=x) (B:=B) (l b) ushape_empty d).trans (and_iff_left pass_empty)
  | or₁ A =>
    obtain ⟨_,_,b⟩ := input_slot h f 1 (by simp [URule.digits])
    obtain ⟨rfl,rfl⟩ := a.unique (or1_slot A b)
    simp [Inputs,URule.digits,localize b]
    exact (pass_or (S:=S) (K:=K) (x:=x) (A:=A) ushape_empty (l b) d).trans (and_iff_right pass_empty)
  | or₂ =>
    obtain ⟨_,_,b⟩ := input_slot h f 0 (by simp [URule.digits])
    obtain ⟨_,_,c⟩ := input_slot h f 1 (by simp [URule.digits])
    obtain ⟨rfl,rfl⟩ := a.unique (or2_slot b c)
    simp only [Inputs,URule.digits,List.map_cons,List.map_nil,List.forall_mem_cons,
      List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,localize b,localize c]
    exact pass_or (l b) (l c) d
  | ctr =>
    obtain ⟨_,_,_,b,c,w⟩ := split_ctr h f
    obtain ⟨rfl,rfl⟩ := a.unique (ctr_slot b c w)
    simp only [Inputs,URule.digits,List.map_cons,List.map_nil,List.forall_mem_cons,
      List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,localize b,localize c]
    exact pass_merge (l b) (l c) d

lemma valid_un (h : WGood (.un r x t)) (hf : Function.Injective f) :
    Valid (.un r x t) f S K ↔ Valid t f (pull S r x) K := by
  constructor
  · intro v z A g a
    by_cases n : z ∈ Inputs r x
    · obtain ⟨_,_,e⟩ := slot_of h.1 f h.un_seq
      simpa only [pull,Set.mem_ofPred_eq,ite_eq_left n] using
        ((pass_un h hf e (S:=S) (K:=K)).mp (v e) z n _ _ a)
    have m : z ≠ x := by rintro rfl; exact a.live h.1.2.2
    simpa only [pull,Set.mem_ofPred_eq,ite_eq_right n] using
      v ((un_side m).mpr ⟨a,n⟩)
  intro v z A g a
  by_cases n : z = x
  · subst z
    apply (pass_un h hf a).mpr
    intro y l B k b
    simpa only [pull,Set.mem_ofPred_eq,ite_eq_left l] using v b
  obtain ⟨e,l⟩ := (un_side n).mp a
  simpa only [pull,Set.mem_ofPred_eq,ite_eq_right l] using v e

lemma pass_and (hg : Typed name A g) (hk : Typed name B k)
    (d : (fork true g k).support.Nodup) :
    Pass S K x (.conj A B) (fork true g k) ↔ Pass S K x A g ∧ Pass S K x B k ∧
      ((keep K g).Active ↔ (keep K k).Active) := by
  rw [support_fork] at d
  have ll : Skew (.conj A B) (fork true (keep K g) (keep K k)) ↔ _ :=
    ulifts_fork (b:=true) (hg.keep K) (hk.keep K) (dkeep (Multiset.disjoint_of_nodup_add d) K)
      (leaf_nonempty A) (leaf_nonempty B)
  simp only [Pass,keep_fork,ll,active_fork,Skew]
  tauto

lemma valid_and {i : (WPT.and x p q).Wire → ι} (h : WGood (.and x p q))
    (hi : Function.Injective i)
    (a : At p (i ∘ Sum.inl) (0::x) A g) (b : At q (i ∘ Sum.inr) (1::x) B k) :
    Valid (.and x p q) i S K ↔
      Valid p (i ∘ Sum.inl) (force S (0::x) (x ∈ S)) K ∧
      Valid q (i ∘ Sum.inr) (force S (1::x) (x ∈ S)) K ∧
      ((keep K g).Active ↔ (keep K k).Active) := by
  have c := and_main (i:=i) a b
  let nm := Function.extend i (WPT.and x p q).atom (fun _ => none)
  have hn (w) : nm (i w) = (WPT.and x p q).atom w := hi.extend_apply _ _ _
  have l := typed_lax h.and.1 (hi.comp Sum.inl_injective) (name:=nm) (fun w => hn (.inl w)) a
  have m := typed_lax h.and.2 (hi.comp Sum.inr_injective) (name:=nm) (fun w => hn (.inr w)) b
  have pa : Pass S K x (.conj A B) (fork true g k) ↔ _ :=
    pass_and l m (c.nodup h.1 hi)
  constructor
  · intro v
    obtain ⟨d,e,w⟩ := pa.mp (v c)
    refine ⟨?_,?_,w⟩
    · intro z C j u
      by_cases n : z = 0 :: x
      · subst z
        obtain ⟨rfl,rfl⟩ := u.unique a
        simpa [force,Pass] using d
      have ne : z ≠ x := by rintro rfl; exact u.live h.1.2.2.2.2.1
      simpa [force,n] using v ((and_side h ne).mpr (.inl ⟨u,n⟩))
    intro z C j u
    by_cases n : z = 1 :: x
    · subst z
      obtain ⟨rfl,rfl⟩ := u.unique b
      simpa [force,Pass] using e
    have ne : z ≠ x := by rintro rfl; exact u.live h.1.2.2.2.2.2.1
    simpa [force,n] using v ((and_side h ne).mpr (.inr ⟨u,n⟩))
  rintro ⟨d,e,w⟩ z C j u
  by_cases n : z = x
  · subst z
    obtain ⟨rfl,rfl⟩ := u.unique c
    exact pa.mpr ⟨by simpa [force,Pass] using d a,by simpa [force,Pass] using e b,w⟩
  rcases (and_side h n).mp u with ⟨u,y⟩|⟨u,y⟩
  · simpa [force,y] using d u
  simpa [force,y] using e u

lemma valid_force {D E : Prop} (a : At t f z A g)
    (v : Valid t f (force S z D) K)
    (w : (keep K g).Active → ¬ E) : Valid t f (force S z E) K := by
  intro y B k b
  by_cases n : y = z
  · subst y
    obtain ⟨rfl,rfl⟩ := b.unique a
    exact ⟨(v a).1,by simpa [force] using w⟩
  simpa [force,n] using v b

lemma valid_erase (a : At t f z A g) (v : Valid t f (force S z True) K) :
    ¬(keep K g).Active := fun m => (v a).2 m (by simp [force])

lemma valid_shrink {T : Set Addr} (v : Valid t f S K) (e : T ⊆ S) : Valid t f T K :=
  fun _ _ _ a => ⟨(v a).1,fun w l => (v a).2 w (e l)⟩

end PWS.LKStar.Units.Structural.Weak
end
