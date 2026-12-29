import ProofsWithoutSyntax.LKStarG12Dead
import ProofsWithoutSyntax.LKStarG11Clear

/-! # c3: steps that follow from a copy of the whole sequent

`globalise`: if a relation holds beside a dead proof, then it holds everywhere. The roots that are
disjunctions are opened first. Then every root is contracted from two copies, and the weakened
copies become a dead proof (`dead`). `wandL` follows. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Erase

variable [Fam]

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Weak (addRoot)
open PWS.LKStar.Weak.Marked
open PWS.LKStar.Weak.Marked.Small (Two)
open PWS.LKStar.Weak.Marked.Slim (pushTo pushTo_main pushTo_out pushTo_concl pushTo_respects)
open PWS.LKStar.Syn.Need (Nm R sch)

variable {p q t t' u P Q e : MPT} {x y z a b : Addr} {A B D : Formula} {r : URule} {n : ℕ}
  {k l L : List (Addr × Formula)} {Γ : ASeq}

/-! ## Opening a disjunction -/

lemma fillBoth (h : MGood (.wk x (.disj A B) p)) :
    W (.wk x (.disj A B) p) (.un .or₂ x (.wk (0::x) A (.wk (1::x) B p))) := by
  have g : MGood (.un .or₂ x (.wk (0::x) A (.wk (1::x) B p))) := by
    have c (i) : p.concl (i::x) = none := by
      have := h.child_none h.wk_self i
      simpa [MPT.concl,addRoot] using this
    refine h.build ⟨⟨⟨h.1.1,c 1⟩,by simp [MPT.concl,addRoot,c]⟩,by simp [URule.seq,MPT.concl,addRoot],
      by simp [MPT.concl,addRoot,h.1.2]⟩ ?_
    funext z
    by_cases e : z = x
    · subst e; simp [MPT.concl,unOp,URule.seq,addRoot]
    by_cases e₀ : z = 0::x
    · subst e₀; simp [MPT.concl,unOp,URule.digits,addRoot,c]
    by_cases e₁ : z = 1::x
    · subst e₁; simp [MPT.concl,unOp,URule.digits,addRoot,c]
    simp [MPT.concl,unOp,URule.digits,addRoot,e,e₀,e₁]
  exact (((keep .o3a).trans (keep .o3d)) g).symm

theorem open_or (h : MGood p) (f : p.StarFree) (e : p.concl x = some (.disj A B)) :
    ∃ q, q.StarFree ∧ W p (.un .or₂ x q) := by
  induction p with
  | ax a b n =>
    simp only [MPT.concl,axOp] at e
    split_ifs at e <;> cases e
  | star => exact f.elim
  | mark y p i =>
    obtain ⟨q,g,w⟩ := i h.mark f e
    have a := w.mark (x := y)
    by_cases s : y = x
    · subst s; exact ⟨.mark (0::y) (.mark (1::y) q),g,a.trans (m2un (.inl rfl) (Route.good a h))⟩
    · exact ⟨.mark y q,g,a.trans (m2side (.inl rfl) s (Route.good a h))⟩
  | wk y D p i =>
    by_cases d : x = y
    · subst d
      simp only [MPT.concl,addRoot,if_true] at e
      cases e
      exact ⟨.wk (0::x) A (.wk (1::x) B p),f,fillBoth h⟩
    · obtain ⟨q,g,w⟩ := i h.wk f (by simpa [MPT.concl,addRoot,d] using e)
      have a := w.wk (x := y) (A := D)
      exact ⟨.wk y D q,g,a.trans (intoUn' g (Route.good a h))⟩
  | mix p₁ p₂ i j =>
    simp only [MPT.concl,mixOp] at e
    rcases h.1.2.2 x with c | c
    · obtain ⟨q,g,w⟩ := j h.mix.2 f.2 (by simpa [c] using e)
      have a := w.mixR (t := p₁)
      exact ⟨.mix p₁ q,⟨f.1,g⟩,a.trans (.perm (.mixR (Route.good a h)))⟩
    · obtain ⟨q,g,w⟩ := i h.mix.1 f.1 (by simpa [c] using e)
      have a := w.mixL (t := p₂)
      exact ⟨.mix q p₂,⟨g,f.2⟩,a.trans (.perm (.mixL (Route.good a h)))⟩
  | un r y p i =>
    by_cases d : x = y
    · subst d
      cases r with
      | or₀ D => exact ⟨.wk (1::x) D p,f,fillR h⟩
      | or₁ D => exact ⟨.wk (0::x) D p,f,fillL h⟩
      | or₂ => exact ⟨p,f,.refl _⟩
      | ctr =>
        obtain ⟨D,l,k,u⟩ := ctr_seq_ne_none h.1.2.1
        rw [MPT.concl,unOp_self,ctr_seq_eq l k u] at e
        cases Option.some.inj e
        contradiction
    have l := roots_indep h.2 h.un_seq (show (MPT.un r y p).concl x ≠ none by rw [e]; simp) (Ne.symm d)
    obtain ⟨q,g,w⟩ := i h.un f (by
      simpa only [MPT.concl,unOp_of_ne _ _ d (l.symm.not_mem_inputs r)] using e)
    have a := w.un (r := r) (x := y)
    exact ⟨.un r y q,g,a.trans (.perm (.uu l (Route.good a h)))⟩
  | and y p₁ p₂ i j =>
    by_cases d : x = y
    · subst d
      simp only [MPT.concl,andOp_self,andSeq,andV] at e
      split at e <;> cases e
    have l := roots_indep h.2 h.and_self (show (MPT.and y p₁ p₂).concl x ≠ none by rw [e]; simp)
      (Ne.symm d)
    have c' := (Weak.Marked.and_concl_of_ne d (l.symm.ne_cons 0) (l.symm.ne_cons 1)).symm.trans e
    rcases h.1.2.2.2.2.2.2 x with c | c
    · obtain ⟨q,g,w⟩ := j h.and.2 f.2 (by simpa [c] using c')
      have a := w.andR (x := y) (t := p₁)
      exact ⟨.and y p₁ q,⟨f.1,g⟩,a.trans (.perm (.andR l (Route.good a h)))⟩
    · obtain ⟨q,g,w⟩ := i h.and.1 f.1 (by simpa [c] using c')
      have a := w.andL (x := y) (t := p₂)
      exact ⟨.and y q p₂,⟨g,f.2⟩,a.trans (.perm (.andL l (Route.good a h)))⟩

/-! ## A copy of one root -/

lemma dup_good (h : MGood p) (m : p.concl x = some A) (cA : contractible A = true)
    (b : bound p < n) :
    MGood (.un .ctr x (.wk (3::x) A (p.readdress (pushTo 2 x n)))) := by
  have k : p.concl x ≠ none := by simp [m]
  have a := pushTo_concl (i := 2) h m b
  refine h.build ⟨⟨(wf_readdress _ _ (pushTo_respects h k b)).mpr h.1,by simp [a,h.child_none k 3]⟩,
    by simp [URule.seq,MPT.concl,addRoot,a,cA],by simp [MPT.concl,addRoot,a]⟩ ?_
  funext y
  by_cases e : y = x
  · simp [MPT.concl,addRoot,e,URule.seq,cA,a,m]
  by_cases f : y = 2::x
  · simp [MPT.concl,unOp,URule.digits,f,h.child_none k 2]
  by_cases g : y = 3::x
  · simp [MPT.concl,unOp,URule.digits,g,h.child_none k 3]
  simp [MPT.concl,unOp,URule.digits,addRoot,e,f,g,a]

lemma dup_walk (h : MGood p) (m : p.concl x = some A) (cA : contractible A = true)
    (b₁ : bound p < n) :
    W (.un .ctr x (.wk (3::x) A (p.readdress (pushTo 2 x n)))) p := by
  have w := dup_good h m cA b₁
  have e := (keep .o2b) w
  have d := (only_copy (c:=2) (.inr ⟨rfl,rfl⟩) w).1
  have a := drop_children w.un.wk d
  have k : p.concl x ≠ none := by simp [m]
  have child := pushTo_respects (i := 2) h k b₁
  have pri (y) (o : p.Principals y) :
      (p.readdress (pushTo 2 x n)).Principals (pushTo 2 x n y) := by
    clear h w e d a m k b₁ child
    induction p <;> simp only [MPT.readdress,MPT.Principals,Equiv.apply_eq_iff_eq] at * <;> tauto
  have i : p.readdress id = p := by
    clear h w e d a m k b₁ child pri
    induction p <;> simp [MPT.readdress, *]
  have eq : (p.readdress (pushTo 2 x n)).readdress (dropCopy x 2) = p := by
    rw [readdress_twice]
    refine Eq.trans ?_ i
    apply readdress_congr h.1 _ (fun _ _ _ => rfl)
    · intro y v
      change dropCopy x 2 (pushTo 2 x n y) = y
      by_cases f : x <:+ y
      · rw [← h.2 x y k v f,pushTo_main]
        exact drop_append x 2 []
      rw [pushTo_out n f,drop_out f]
    intro y o j
    simp only [Function.comp_apply, child y o j,a _ (pri y o)]
  rw [eq] at e
  exact e

lemma wks_fresh (h : MGood (wks l p)) (m : (z,B) ∈ l) : p.concl z = none := by
  have a : ∀ l : List (Addr × Formula), (wks l p).concl z = none → p.concl z = none := by
    intro l
    induction l with
    | nil => exact id
    | cons e l i =>
      intro h
      refine i ?_
      by_cases c : z = e.1
      · simp [MPT.concl,addRoot,c] at h
      · simpa [MPT.concl,addRoot,c] using h
  induction l with
  | nil => cases m
  | cons e l i =>
    rcases List.mem_cons.mp m with rfl | m
    · exact a l h.1.2
    · exact i h.wk m

/-! ## The general argument -/

/-- No root is a disjunction. -/
def Bare (p : MPT) : Prop := ∀ z B, p.concl z = some B → contractible B = true

/-- A relation between proofs of one sequent that is kept by readdressing. -/
structure Near (𝓡 : MPT → MPT → Prop) : Prop where
  free {t t' : MPT} : 𝓡 t t' → t.StarFree ∧ t'.StarFree
  good {t t' : MPT} : 𝓡 t t' → MGood t → MGood t' ∧ t'.concl = t.concl
  move {t t' : MPT} {σ : Addr ≃ Addr} : 𝓡 t t' → MGood t → Respects σ t →
    𝓡 (t.readdress σ) (t'.readdress σ)
  beside {t t' e : MPT} : 𝓡 t t' → MGood (.mix e t) → e.StarFree → Bare e →
    W (.mix e t) (.mix e t')

structure Steps (𝓡 : MPT → MPT → Prop) : Prop extends Near 𝓡 where
  opened {t t' : MPT} {z : Addr} {A B : Formula} : 𝓡 t t' → MGood t → t.concl z = some (.disj A B) →
    ∃ s s', W t (.un .or₂ z s) ∧ W t' (.un .or₂ z s') ∧ Relation.ReflTransGen 𝓡 s s'

variable {𝓡 : MPT → MPT → Prop}

/-- All roots of some proof occur in the stack. -/
def Stocked (k : List (Addr × Formula)) : Prop :=
  ∃ e, MGood e ∧ e.StarFree ∧ ∀ z B, e.concl z = some B → (z,B) ∈ k ∧ contractible B = true

lemma stack_step (S : Near 𝓡) (h : 𝓡 t t') (F : Stocked k) (g : MGood (wks k t)) :
    W (wks k t) (wks k t') := by
  obtain ⟨e,he,f,c⟩ := F
  obtain ⟨L,hL,d⟩ := dead he f
  have sub : L ⊆ k := fun ⟨z,B⟩ m => (c z B ((hL.2 z B).mp m)).1
  obtain ⟨L',pL,sL⟩ := (hL.1.of_map _).subperm sub
  obtain ⟨k',pe₀⟩ := sL.exists_perm_append
  have pe : k.Perm (L ++ k') := pe₀.trans (pL.append_right _)
  have pe' : k.Perm (k' ++ L) := pe.trans List.perm_append_comm
  have a := wks_perm pe' (S.free h).1 g
  have g₁ := Route.good a g
  have gt' := S.good h (wks_good g)
  have cc : (wks k t).concl = (wks k t').concl := by
    have : ∀ k, (wks k t).concl = (wks k t').concl := by
      intro k
      induction k with
      | nil => exact gt'.2.symm
      | cons _ _ i => simp only [wks_cons,MPT.concl,i]
    exact this k
  have g' : MGood (wks k t') := by
    refine g.build ?_ cc.symm
    have : ∀ k, (wks k t).WF → (wks k t').WF := by
      intro k
      induction k with
      | nil => exact fun _ => gt'.1.1
      | cons v l i =>
        refine fun w => ⟨i w.1,?_⟩
        have e : (wks l t).concl = (wks l t').concl := by
          clear * - gt'
          induction l with
          | nil => exact gt'.2.symm
          | cons _ _ i => simp only [wks_cons,MPT.concl,i]
        have o : (wks l t').concl v.1 = none := by rw [← e]; exact w.2
        exact o
    exact this k g.1
  have a' := wks_perm pe' (S.free h).2 g'
  have g₁' := Route.good a' g'
  rw [wks_append] at a a' g₁ g₁'
  have hL' : Lists L (dull e).concl := by rw [dull_concl]; exact hL
  have m := good_unstack hL' (dull_wf.mpr he.1) (wks_good g₁)
  have m' := good_unstack hL' (dull_wf.mpr he.1) (wks_good g₁')
  have b := d t (S.free h).1 m
  have b' := d t' (S.free h).2 m'
  have c := S.beside h m (dull_free.mpr f) (fun z B e' => (c z B (by rwa [dull_concl] at e')).2)
  exact a.trans ((wks_walk (b.symm.trans (c.trans b')) k').trans a'.symm)

lemma Stocked.perm (h : Stocked k) (e : k.Perm l) : Stocked l := by
  obtain ⟨ρ,a,b,c⟩ := h
  exact ⟨ρ,a,b,fun z B m => ⟨e.subset (c z B m).1,(c z B m).2⟩⟩

/-- One listed root is replaced by a copy. -/
lemma Stocked.copy (h : Stocked ((x,A)::l)) (o : ∀ B, (x,B) ∉ l) (i : ℕ) :
    Stocked ((i::x,A)::l) := by
  obtain ⟨ρ,g,f,c⟩ := h
  by_cases m : ρ.concl x = none
  · refine ⟨ρ,g,f,fun z B e => ⟨?_,(c z B e).2⟩⟩
    rcases List.mem_cons.mp (c z B e).1 with e' | m'
    · cases e'; rw [m] at e; cases e
    · exact List.mem_cons_of_mem _ m'
  · obtain ⟨B,e⟩ := Option.ne_none_iff_exists'.mp m
    obtain rfl : B = A := by
      rcases List.mem_cons.mp (c x B e).1 with e' | m'
      · cases e'; rfl
      · exact (o _ m').elim
    let n := bound ρ + 1
    have b : bound ρ < n := Nat.lt_succ_self _
    have r := pushTo_respects (i := i) g m b
    have cc := pushTo_concl (i := i) g e b
    refine ⟨ρ.readdress (pushTo i x n),?_,(starFree_readdress _ _).mpr f,?_⟩
    · refine ⟨(wf_readdress _ _ r).mpr g.1,?_⟩
      intro y z hy hz s
      rw [concl_readdress _ _ r] at hy hz
      have k : ∀ y z : Addr, ρ.concl ((pushTo i x n).symm y) ≠ none → ρ.concl ((pushTo i x n).symm z) ≠ none →
          y <:+ z → y = z := by
        intro y z hy hz s
        have q : ∀ y, ρ.concl ((pushTo i x n).symm y) ≠ none →
            (y = i::x ∨ (y = (pushTo i x n).symm y ∧ Indep x y)) := by
          intro y hy
          by_cases e₁ : (pushTo i x n).symm y = x
          · left; rw [Equiv.symm_apply_eq] at e₁; rw [e₁,pushTo_main]
          · right
            have d := roots_indep g.2 m hy (Ne.symm e₁)
            have : pushTo i x n ((pushTo i x n).symm y) = (pushTo i x n).symm y := pushTo_out n d.1
            rw [Equiv.apply_symm_apply] at this
            exact ⟨this,by rw [this]; exact d⟩
        rcases q y hy with e₁ | ⟨e₁,d₁⟩ <;> rcases q z hz with e₂ | ⟨e₂,d₂⟩
        · rw [e₁,e₂]
        · subst e₁
          exact (d₂.1 ((List.suffix_cons _ _).trans s)).elim
        · subst e₂
          rcases List.suffix_cons_iff.mp s with e | s
          · exact (d₁.1 (e ▸ List.suffix_cons _ _)).elim
          · exact (d₁.2 s).elim
        · rw [← e₁] at hy; rw [← e₂] at hz
          exact g.2 y z hy hz s
      exact k y z hy hz s
    · intro z C e₁
      rw [cc] at e₁
      split_ifs at e₁ with h₁ h₂
      · cases e₁; subst h₁; exact ⟨by simp,(c x _ e).2⟩
      · refine ⟨?_,(c z C e₁).2⟩
        rcases List.mem_cons.mp (c z C e₁).1 with e' | m'
        · cases e'; contradiction
        · exact List.mem_cons_of_mem _ m'

theorem copies (S : Near 𝓡) (l k : List (Addr × Formula)) (e : 𝓡 t t') (h : MGood (wks k t))
    (nd : (l.map Prod.fst).Nodup) (hl : ∀ e ∈ l, t.concl e.1 = some e.2)
    (co : ∀ e ∈ l, contractible e.2 = true) (F : Stocked (l ++ k)) : W (wks k t) (wks k t') := by
  induction l generalizing k t t' with
  | nil => exact stack_step S e F h
  | cons e₀ l ih =>
    obtain ⟨x,A⟩ := e₀
    have cA : contractible A = true := co (x,A) (by simp)
    have g := wks_good h
    obtain ⟨g',cc⟩ := S.good e g
    have m : t.concl x = some A := hl (x,A) (by simp)
    have m' : t'.concl x = some A := by rw [cc]; exact m
    have k₀ : t.concl x ≠ none := by simp [m]
    let n := max (bound t) (bound t') + 1
    have b₁ : bound t < n := Nat.lt_succ_of_le (le_max_left _ _)
    have b₂ : bound t' < n := Nat.lt_succ_of_le (le_max_right _ _)
    have rs := pushTo_respects (i := 2) g k₀ b₁
    have ⟨f,f'⟩ := S.free e
    have fs := (starFree_readdress (pushTo 2 x n) t).mpr f
    have fs' := (starFree_readdress (pushTo 2 x n) t').mpr f'
    have d := wks_walk (dup_walk g m cA b₁).symm k
    have d' := wks_walk (dup_walk g' m' cA b₂).symm k
    have hd := Route.good d h
    have h' : MGood (wks k t') := by
      have : ∀ k, (MGood (wks k t) → MGood (wks k t')) ∧ (wks k t').concl = (wks k t).concl := by
        intro k
        induction k with
        | nil => exact ⟨fun _ => g',cc⟩
        | cons v k i =>
          have c : (wks (v::k) t').concl = (wks (v::k) t).concl := by
            simp only [wks_cons,MPT.concl,i.2]
          refine ⟨fun h => h.build ⟨(i.1 h.wk).1,?_⟩ c,c⟩
          change (wks k t').concl v.1 = none
          rw [i.2]; exact h.1.2
      exact (this k).1 h
    have hd' := Route.good d' h'
    have o := wks_un (r := .ctr) (x := x) (p := .wk (3::x) A (t.readdress (pushTo 2 x n))) fs hd
    have o' := wks_un (r := .ctr) (x := x) (p := .wk (3::x) A (t'.readdress (pushTo 2 x n))) fs' hd'
    have ho := (Route.good o hd).un
    have ho' := (Route.good o' hd').un
    have pe : (k ++ [(3::x,A)]).Perm ((3::x,A)::k) := List.perm_append_singleton _ _
    have s := wks_perm pe (p := t.readdress (pushTo 2 x n)) fs (by rw [wks_append]; exact ho)
    have s' := wks_perm pe (p := t'.readdress (pushTo 2 x n)) fs' (by rw [wks_append]; exact ho')
    rw [wks_append] at s s'
    have hs := Route.good s ho
    have nl : x ∉ l.map Prod.fst := (List.nodup_cons.mp nd).1
    have fresh : ∀ B, (x,B) ∉ l ++ k := by
      intro B i
      rcases List.mem_append.mp i with i | i
      · exact nl (List.mem_map.mpr ⟨_,i,rfl⟩)
      · exact k₀ (wks_fresh h i)
    have F₁ : Stocked (l ++ ((3::x,A)::k)) :=
      (Stocked.copy (l := l ++ k) F fresh 3).perm List.perm_middle.symm
    have r := ih ((3::x,A)::k) (S.move e g rs) hs (List.nodup_cons.mp nd).2 (by
        intro e₁ i
        rw [pushTo_concl g m b₁]
        have q := hl e₁ (by simp [i])
        have n₁ : e₁.1 ≠ x := fun f => nl (f ▸ List.mem_map.mpr ⟨_,i,rfl⟩)
        have n₂ : e₁.1 ≠ 2::x := by
          intro f; rw [f,g.child_none k₀ 2] at q; cases q
        simp [n₁,n₂,q]) (fun e₁ i => co e₁ (by simp [i])) F₁
    exact d.trans (o.trans ((s.trans (r.trans s'.symm)).un.trans (o'.symm.trans d'.symm)))

/-- The number of disjunctions in a list of formulas. -/
def ors : Formula → ℕ
  | .lit _ _ => 0
  | .conj _ _ => 0
  | .disj A B => ors A + ors B + 1

def weight (l : List (Addr × Formula)) : ℕ := (l.map fun e => ors e.2).sum

lemma lists (h : MGood p) (f : p.StarFree) : ∃ L, Lists L p.concl :=
  let ⟨L,a,_⟩ := dead h f; ⟨L,a⟩

lemma Lists.unique (h : Lists l Γ) (h' : Lists k Γ) : l.Perm k :=
  (List.perm_ext_iff_of_nodup (h.1.of_map _) (h'.1.of_map _)).mpr fun ⟨z,B⟩ =>
    (h.2 z B).trans (h'.2 z B).symm

lemma weight_perm (h : l.Perm k) : weight l = weight k := (h.map _).sum_eq

lemma weight_open (hl : Lists l (MPT.un .or₂ z p).concl) (hk : Lists k p.concl)
    (h : MGood (.un .or₂ z p)) : weight k < weight l := by
  obtain ⟨D,s⟩ := Option.ne_none_iff_exists'.mp h.1.2.1
  have s' := s
  simp only [URule.seq] at s
  split at s
  · rename_i A B a a'
    cases s
    obtain ⟨l₁,e₁⟩ := hk.first a
    obtain ⟨m,e₂⟩ := perm_first (L := l₁) (z := 1::z) (B := B)
      (by have := (e₁.mem_iff).mp ((hk.2 _ _).mpr a'); simpa using this)
    have e := e₁.trans (e₂.cons _)
    have q := un_lists (r := .or₂) (D := .disj A B) (I := [(0::z,A),(1::z,B)]) (hk.perm e) h.1.2.2
      (by simp [URule.digits,eq_comm])
    simp only [MPT.concl,s'] at hl
    rw [weight_perm e,weight_perm (hl.unique q)]
    simp [weight,ors]; omega
  · cases s

/-- The walk for proofs without a disjunction at a root. -/
theorem bare_walk (S : Near 𝓡) (e : 𝓡 t t') (h : MGood t) (b : Bare t) : W t t' := by
  obtain ⟨L,hL⟩ := lists h (S.free e).1
  exact copies S L [] e h hL.1 (fun e m => (hL.2 _ _).mp m) (fun ⟨z,B⟩ m => b z B ((hL.2 z B).mp m))
    ⟨t,h,(S.free e).1,fun z B m => ⟨by simpa using (hL.2 z B).mpr m,b z B m⟩⟩

/-- Disjunctions at the roots can be opened first. -/
theorem open_all (free : ∀ {t t'}, 𝓡 t t' → t.StarFree ∧ t'.StarFree)
    (good : ∀ {t t'}, 𝓡 t t' → MGood t → MGood t' ∧ t'.concl = t.concl)
    (opened : ∀ {t t' z A B}, 𝓡 t t' → MGood t → t.concl z = some (.disj A B) →
      ∃ s s', W t (.un .or₂ z s) ∧ W t' (.un .or₂ z s') ∧ Relation.ReflTransGen 𝓡 s s')
    (bare : ∀ {t t'}, 𝓡 t t' → MGood t → Bare t → W t t')
    (e : 𝓡 t t') (h : MGood t) : W t t' := by
  suffices ∀ N, ∀ t t' L, Lists L t.concl → weight L < N → 𝓡 t t' → MGood t → W t t' by
    obtain ⟨L,hL⟩ := lists h (free e).1
    exact this _ t t' L hL (Nat.lt_succ_self _) e h
  intro N
  induction N with
  | zero => intro _ _ _ _ h; omega
  | succ N i =>
    intro t t' L hL wt e h
    by_cases d : ∃ z A B, t.concl z = some (.disj A B)
    · obtain ⟨z,A,B,m⟩ := d
      obtain ⟨s,s',a,a',c⟩ := opened e h m
      have hs := Route.good a h
      have lt {s} (g : MGood (.un .or₂ z s)) (f : s.StarFree) (c : (MPT.un .or₂ z s).concl = t.concl) :
          ∃ K, Lists K s.concl ∧ weight K < N := by
        obtain ⟨K,hK⟩ := lists g.un f
        have := weight_open (by rw [c]; exact hL) hK g
        exact ⟨K,hK,by omega⟩
      have fs : s.StarFree := (a.free core_sub).mp (free e).1
      have cs := (a.old core_sub).structural.2
      suffices ∀ u, Relation.ReflTransGen 𝓡 s u → MGood u ∧ u.concl = s.concl ∧ u.StarFree ∧ W s u from
        a.trans ((this s' c).2.2.2.un.trans a'.symm)
      intro u c
      induction c with
      | refl => exact ⟨hs.un,rfl,fs,.refl _⟩
      | @tail v u _ r j =>
        obtain ⟨g,cv,_,w⟩ := j
        have g' := good r g
        obtain ⟨K,hK⟩ := lists hs.un fs
        have := weight_open (by rw [← cs]; exact hL) hK hs
        exact ⟨g'.1,g'.2.trans cv,(free r).2,w.trans (i v u K (by rw [cv]; exact hK) (by omega) r g)⟩
    · push Not at d
      refine bare e h fun z B c => ?_
      cases B with
      | disj A B => exact (d z A B c).elim
      | lit | conj => rfl

/-- **A relation that holds beside dead proofs holds everywhere.** -/
theorem globalise (S : Steps 𝓡) (e : 𝓡 t t') (h : MGood t) : W t t' :=
  open_all S.free S.good S.opened (bare_walk S.toNear) e h

/-! ## Relations below weakenings -/

/-- A relation closed under weakenings. -/
inductive Under (𝓠 : MPT → MPT → Prop) : MPT → MPT → Prop
  | base {p q : MPT} : 𝓠 p q → Under 𝓠 p q
  | wk {x : Addr} {A : Formula} {p q : MPT} : Under 𝓠 p q → Under 𝓠 (.wk x A p) (.wk x A q)

/-- What has to be checked of a relation. -/
structure Base (𝓠 : MPT → MPT → Prop) : Prop where
  free {t t' : MPT} : 𝓠 t t' → t.StarFree ∧ t'.StarFree
  good {t t' : MPT} : 𝓠 t t' → MGood t → MGood t' ∧ t'.concl = t.concl
  move {t t' : MPT} {σ : Addr ≃ Addr} : 𝓠 t t' → MGood t → Respects σ t →
    𝓠 (t.readdress σ) (t'.readdress σ)
  beside {t t' e : MPT} : 𝓠 t t' → MGood (.mix e t) → e.StarFree → W (.mix e t) (.mix e t')
  opened {t t' : MPT} {z : Addr} {A B : Formula} : 𝓠 t t' → MGood t → t.concl z = some (.disj A B) →
    ∃ s s', W t (.un .or₂ z s) ∧ W t' (.un .or₂ z s') ∧ Relation.ReflTransGen (Under 𝓠) s s'

lemma wk_beside (h : MGood (.mix e (.wk y A p))) : W (.mix e (.wk y A p)) (.wk y A (.mix e p)) :=
  (comm.trans ((keep .wmixL).trans comm.wk)) h

variable {𝓠 : MPT → MPT → Prop}

lemma Under.good (S : Base 𝓠) (h : Under 𝓠 t t') : MGood t → MGood t' ∧ t'.concl = t.concl := by
  induction h with
  | base h => exact S.good h
  | @wk x A p q _ i =>
    intro g
    obtain ⟨a,b⟩ := i g.wk
    have c : (MPT.wk x A q).concl = (MPT.wk x A p).concl := congrArg (addRoot x A) b
    exact ⟨g.build ⟨a.1,by rw [b]; exact g.1.2⟩ c,c⟩

theorem Base.steps (S : Base 𝓠) : Steps (Under 𝓠) where
  free h := by
    induction h with
    | base h => exact S.free h
    | wk _ i => exact i
  good h := h.good S
  move h g d := by
    induction h with
    | base h => exact .base (S.move h g d)
    | wk _ i => exact .wk (i g.wk d)
  beside {t t' e} h := by
    intro g f _
    induction h with
    | base h => exact S.beside h g f
    | @wk x A p q h i =>
      have c := wk_beside g
      have k := (i (Route.good c g).wk).wk (x := x) (A := A)
      have g' := Route.good k (Route.good c g)
      exact c.trans (k.trans ((intoMixR) g'))
  opened {t t' z A B} h := by
    intro g m
    induction h with
    | base h => exact S.opened h g m
    | @wk y D p q h i =>
      have g' := ((Under.wk (x := y) (A := D) h).good S g).1
      by_cases zy : z = y
      · subst zy
        obtain rfl : D = .disj A B := by simpa [MPT.concl,addRoot] using m
        exact ⟨_,_,fillBoth g,fillBoth g',.single (.wk (.wk h))⟩
      · obtain ⟨s,s',a,a',c⟩ := i g.wk (by simpa [MPT.concl,addRoot,zy] using m)
        have ff : p.StarFree ∧ q.StarFree := by
          clear * - S h
          induction h with
          | base h => exact S.free h
          | wk _ i => exact i
        have f : s.StarFree := (a.free core_sub).mp ff.1
        have f' : s'.StarFree := (a'.free core_sub).mp ff.2
        have b := a.wk (x := y) (A := D)
        have b' := a'.wk (x := y) (A := D)
        refine ⟨_,_,b.trans (intoUn' f (Route.good b g)),b'.trans (intoUn' f' (Route.good b' g')),?_⟩
        clear * - c
        induction c with
        | refl => exact .refl
        | tail _ r j => exact j.tail (.wk r)

/-! ## The scheme `wandL` -/

inductive HopL : MPT → MPT → Prop
  | mk {x y : Addr} {A : Formula} {p q : MPT} : y ≠ 0::x → p.StarFree → q.StarFree →
      HopL (.and x (.wk y A p) q) (.wk y A (.and x p q))

theorem hopL : Base HopL where
  free h := by obtain ⟨_,a,b⟩ := h; exact ⟨⟨a,b⟩,⟨a,b⟩⟩
  good h g := by
    obtain ⟨n,_,_⟩ := h
    have l := (FRule.wandL n).law g
    exact ⟨g.build l.1 l.2.1,l.2.1⟩
  move {t t' σ} h g d := by
    obtain @⟨x,y,A,p,q,n,a,b⟩ := h
    refine .mk (fun e => n (σ.injective ?_)) ((starFree_readdress _ _).mpr a)
      ((starFree_readdress _ _).mpr b)
    rw [e,d x (.inl rfl) 0]
  beside {t t' e} h g f := by
    obtain @⟨x,y,A,p,q,n,a,b⟩ := h
    have l := (FRule.wandL n).law g.mix.2
    have g' : MGood (.mix e (.wk y A (.and x p q))) := by
      refine g.build ⟨g.1.1,l.1,?_⟩ ?_
      · rw [l.2.1]; exact g.1.2.2
      · exact congrArg (mixOp _) l.2.1
    have c₁ : W _ (.and x (.mix e (.wk y A p)) q) := .perm (.ma10 g)
    have g₁ := Route.good c₁ g
    have c₂ := wk_beside g₁.and.1
    have c₃ := intoMixL (Route.good c₂ g₁.and.1)
    have d₁ := wk_beside g'
    have k₁ := Route.good d₁ g'
    have d₂ := intoMixL k₁
    have d₃ : W _ (.and x (.mix (.wk y A e) p) q) := .perm (.ma10 (Route.good d₂ k₁))
    exact (c₁.trans (c₂.trans c₃).andL).trans (d₁.trans (d₂.trans d₃)).symm
  opened {t t' z A B} h g m := by
    obtain @⟨x,y,D,p,q,n,a,b⟩ := h
    have l := (FRule.wandL n).law g
    have g' : MGood (.wk y D (.and x p q)) := g.build l.1 l.2.1
    have m' : (MPT.wk y D (.and x p q)).concl z = some (.disj A B) := by rw [l.2.1]; exact m
    have zx : z ≠ x := by
      rintro rfl
      simp only [MPT.concl,andOp_self,andSeq,andV] at m
      split at m <;> cases m
    have I := roots_indep g.2 g.and_self (by rw [m]; simp) zx.symm
    by_cases zy : z = y
    · subst zy
      obtain rfl : D = .disj A B := by simpa [MPT.concl,addRoot] using m'
      have c₁ := (fillBoth g.and.1).andL (x := x) (t := q)
      have c₂ : W _ (.un .or₂ z (.and x _ q)) := .perm (.andL I (Route.good c₁ g))
      refine ⟨_,_,c₁.trans c₂,fillBoth g',?_⟩
      have o (i) : i::z ≠ 0::x := fun e => zx (List.cons_injective.eq_iff.mp
        (by rw [(List.cons.inj e).1] at e; exact e))
      exact (Relation.ReflTransGen.single (.base (.mk (o 0) a b))).tail (.wk (.base (.mk (o 1) a b)))
    have e := (Weak.Marked.and_concl_of_ne zx (I.symm.ne_cons 0) (I.symm.ne_cons 1)).symm.trans
      (show (MPT.and x p q).concl z = _ by simpa [MPT.concl,addRoot,zy] using m')
    rcases g'.wk.1.2.2.2.2.2.2 z with c | c
    · obtain ⟨q',f,w⟩ := open_or g.and.2 b (by simpa [c] using e)
      have c₁ := w.andR (x := x) (t := .wk y D p)
      have c₂ : W _ (.un .or₂ z (.and x _ q')) := .perm (.andR I (Route.good c₁ g))
      have d₁ := (w.andR (x := x) (t := p)).wk (x := y) (A := D)
      have k₁ := Route.good d₁ g'
      have d₂ := (Walk.perm (𝓜 := core) (.andR I k₁.wk)).wk (x := y) (A := D)
      have d₃ := intoUn' (show (MPT.and x p q').StarFree from ⟨a,f⟩) (Route.good d₂ k₁)
      exact ⟨_,_,c₁.trans c₂,d₁.trans (d₂.trans d₃),.single (.base (.mk n a f))⟩
    · obtain ⟨p',f,w⟩ := open_or g'.wk.and.1 a (by simpa [c] using e)
      have c₀ := w.wk (x := y) (A := D)
      have c₀' := intoUn' f (Route.good c₀ g.and.1)
      have c₁ := (c₀.trans c₀').andL (x := x) (t := q)
      have c₂ : W _ (.un .or₂ z (.and x _ q)) := .perm (.andL I (Route.good c₁ g))
      have d₁ := (w.andL (x := x) (t := q)).wk (x := y) (A := D)
      have k₁ := Route.good d₁ g'
      have d₂ := (Walk.perm (𝓜 := core) (.andL I k₁.wk)).wk (x := y) (A := D)
      have d₃ := intoUn' (show (MPT.and x p' q).StarFree from ⟨f,b⟩) (Route.good d₂ k₁)
      exact ⟨_,_,c₁.trans c₂,d₁.trans (d₂.trans d₃),.single (.base (.mk n f b))⟩

/-- `wandL` follows from the core. -/
theorem wandL (n : y ≠ 0::x) (a : p.StarFree) (b : q.StarFree)
    (h : MGood (.and x (.wk y A p) q)) : W (.and x (.wk y A p) q) (.wk y A (.and x p q)) :=
  globalise hopL.steps (.base (.mk n a b)) h

/-! ## The scheme `wandR` -/

inductive HopR : MPT → MPT → Prop
  | mk {x y : Addr} {A : Formula} {p q : MPT} : y ≠ 1::x → p.StarFree → q.StarFree →
      HopR (.and x p (.wk y A q)) (.wk y A (.and x p q))

theorem hopR : Base HopR where
  free h := by obtain ⟨_,a,b⟩ := h; exact ⟨⟨a,b⟩,⟨a,b⟩⟩
  good h g := by
    obtain ⟨n,_,_⟩ := h
    have l := (FRule.wandR n).law g
    exact ⟨g.build l.1 l.2.1,l.2.1⟩
  move {t t' σ} h g d := by
    obtain @⟨x,y,A,p,q,n,a,b⟩ := h
    refine .mk (fun e => n (σ.injective ?_)) ((starFree_readdress _ _).mpr a)
      ((starFree_readdress _ _).mpr b)
    rw [e,d x (.inl rfl) 1]
  beside {t t' e} h g f := by
    obtain @⟨x,y,A,p,q,n,a,b⟩ := h
    have l := (FRule.wandR n).law g.mix.2
    have g' : MGood (.mix e (.wk y A (.and x p q))) := by
      refine g.build ⟨g.1.1,l.1,?_⟩ ?_
      · rw [l.2.1]; exact g.1.2.2
      · exact congrArg (mixOp _) l.2.1
    have c₁ : W _ (.and x p (.mix e (.wk y A q))) := .perm (.ma11 g)
    have g₁ := Route.good c₁ g
    have c₂ := wk_beside g₁.and.2
    have c₃ := intoMixL (Route.good c₂ g₁.and.2)
    have d₁ := wk_beside g'
    have k₁ := Route.good d₁ g'
    have d₂ := intoMixL k₁
    have d₃ : W _ (.and x p (.mix (.wk y A e) q)) := .perm (.ma11 (Route.good d₂ k₁))
    exact (c₁.trans (c₂.trans c₃).andR).trans (d₁.trans (d₂.trans d₃)).symm
  opened {t t' z A B} h g m := by
    obtain @⟨x,y,D,p,q,n,a,b⟩ := h
    have l := (FRule.wandR n).law g
    have g' : MGood (.wk y D (.and x p q)) := g.build l.1 l.2.1
    have m' : (MPT.wk y D (.and x p q)).concl z = some (.disj A B) := by rw [l.2.1]; exact m
    have zx : z ≠ x := by
      rintro rfl
      simp only [MPT.concl,andOp_self,andSeq,andV] at m
      split at m <;> cases m
    have I := roots_indep g.2 g.and_self (by rw [m]; simp) zx.symm
    by_cases zy : z = y
    · subst zy
      obtain rfl : D = .disj A B := by simpa [MPT.concl,addRoot] using m'
      have c₁ := (fillBoth g.and.2).andR (x := x) (t := p)
      have c₂ : W _ (.un .or₂ z (.and x p _)) := .perm (.andR I (Route.good c₁ g))
      refine ⟨_,_,c₁.trans c₂,fillBoth g',?_⟩
      have o (i) : i::z ≠ 1::x := fun e => zx (List.cons_injective.eq_iff.mp
        (by rw [(List.cons.inj e).1] at e; exact e))
      exact (Relation.ReflTransGen.single (.base (.mk (o 0) a b))).tail (.wk (.base (.mk (o 1) a b)))
    have e := (Weak.Marked.and_concl_of_ne zx (I.symm.ne_cons 0) (I.symm.ne_cons 1)).symm.trans
      (show (MPT.and x p q).concl z = _ by simpa [MPT.concl,addRoot,zy] using m')
    rcases g'.wk.1.2.2.2.2.2.2 z with c | c
    · obtain ⟨q',f,w⟩ := open_or g'.wk.and.2 b (by simpa [c] using e)
      have c₀ := w.wk (x := y) (A := D)
      have c₀' := intoUn' f (Route.good c₀ g.and.2)
      have c₁ := (c₀.trans c₀').andR (x := x) (t := p)
      have c₂ : W _ (.un .or₂ z (.and x p _)) := .perm (.andR I (Route.good c₁ g))
      have d₁ := (w.andR (x := x) (t := p)).wk (x := y) (A := D)
      have k₁ := Route.good d₁ g'
      have d₂ := (Walk.perm (𝓜 := core) (.andR I k₁.wk)).wk (x := y) (A := D)
      have d₃ := intoUn' (show (MPT.and x p q').StarFree from ⟨a,f⟩) (Route.good d₂ k₁)
      exact ⟨_,_,c₁.trans c₂,d₁.trans (d₂.trans d₃),.single (.base (.mk n a f))⟩
    · obtain ⟨p',f,w⟩ := open_or g.and.1 a (by simpa [c] using e)
      have c₁ := w.andL (x := x) (t := .wk y D q)
      have c₂ : W _ (.un .or₂ z (.and x p' _)) := .perm (.andL I (Route.good c₁ g))
      have d₁ := (w.andL (x := x) (t := q)).wk (x := y) (A := D)
      have k₁ := Route.good d₁ g'
      have d₂ := (Walk.perm (𝓜 := core) (.andL I k₁.wk)).wk (x := y) (A := D)
      have d₃ := intoUn' (show (MPT.and x p' q).StarFree from ⟨f,b⟩) (Route.good d₂ k₁)
      exact ⟨_,_,c₁.trans c₂,d₁.trans (d₂.trans d₃),.single (.base (.mk n f b))⟩

/-- `wandR` follows from the core. -/
theorem wandR (n : y ≠ 1::x) (a : p.StarFree) (b : q.StarFree)
    (h : MGood (.and x p (.wk y A q))) : W (.and x p (.wk y A q)) (.wk y A (.and x p q)) :=
  globalise hopR.steps (.base (.mk n a b)) h

/-! ## Unary rules with one input -/

lemma good_un (h : MGood (.wk y A (.un r x p))) (f : p.StarFree) : MGood (.un r x (.wk y A p)) :=
  Route.good (intoUn' f h) h

lemma wun' (f : p.StarFree) (e : FRule (.un r x (.wk y A p)) (.wk y A (.un r x p)))
    (h : MGood (.un r x (.wk y A p))) : W (.un r x (.wk y A p)) (.wk y A (.un r x p)) :=
  (intoUn' f (law e h)).symm

lemma one_mark {i j : ℕ} (f : p.StarFree) (h : MGood (.mark (i::x) (.mark (j::x) (.wk (j::x) A p))))
    (n : i ≠ j) : W (.mark (i::x) (.mark (j::x) (.wk (j::x) A p))) (.wk (j::x) A (.mark (i::x) p)) := by
  have a := ((keep .m3) h.mark).mark (x := i::x)
  exact a.trans (m2wk (by simpa using n) (Route.good a h) f)

lemma m2side0 (f : p.StarFree) (n : y ≠ x) (h : MGood (.mark y (.un (.or₀ B) x p))) :
    W (.mark y (.un (.or₀ B) x p)) (.un (.or₀ B) x (.mark y p)) := by
  have a := fillR.mark h
  have g := Route.good a h
  have b := m2side (.inl rfl) n g
  have g' := Route.good b g
  have c := (m2wk (h.mark_ne_child n 1) g'.un f).un (r := .or₂) (x := x)
  exact a.trans (b.trans (c.trans ((keep .o3b) (Route.good c g'))))

lemma m2side1 (f : p.StarFree) (n : y ≠ x) (h : MGood (.mark y (.un (.or₁ B) x p))) :
    W (.mark y (.un (.or₁ B) x p)) (.un (.or₁ B) x (.mark y p)) := by
  have a := fillL.mark h
  have g := Route.good a h
  have b := m2side (.inl rfl) n g
  have g' := Route.good b g
  have c := (m2wk (h.mark_ne_child n 0) g'.un f).un (r := .or₂) (x := x)
  exact a.trans (b.trans (c.trans ((keep .o3a) (Route.good c g'))))

lemma m2un0 (f : p.StarFree) (h : MGood (.mark x (.un (.or₀ B) x p))) :
    W (.mark x (.un (.or₀ B) x p)) (.un (.or₀ B) x (.mark (0::x) p)) := by
  have a := fillR.mark h
  have g := Route.good a h
  have b := m2un (.inl rfl) g
  have g' := Route.good b g
  have c := (one_mark (i := 0) (j := 1) f g'.un (by simp)).un (r := .or₂) (x := x)
  exact a.trans (b.trans (c.trans ((keep .o3b) (Route.good c g'))))

lemma m2un1 (f : p.StarFree) (h : MGood (.mark x (.un (.or₁ B) x p))) :
    W (.mark x (.un (.or₁ B) x p)) (.un (.or₁ B) x (.mark (1::x) p)) := by
  have a := fillL.mark h
  have g := Route.good a h
  have b := m2un (.inl rfl) g
  have g' := Route.good b g
  have c := (m2wk (y := 1::x) (x := 0::x) (by simp) g'.un.mark f).mark (x := 0::x)
  have k := Route.good c g'.un
  have d := ((c.trans ((keep .m3) k))).un (r := .or₂) (x := x)
  exact a.trans (b.trans (d.trans ((keep .o3a) (Route.good d g'))))

end PWS.LKStar.G12.Erase
