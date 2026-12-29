import ProofsWithoutSyntax.LKStarWShift

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm

variable {ι κ : Type}

open PWS.LKStar.Graph

variable {Γ Δ : ASeq} {N M : Drawing ι} {S : Set Addr} {K J : Set ι}
  {t p q : WPT} {x y z : Addr} {A B : Formula} {r : URule} {f : t.Wire → ι}
  {g k : Graph ι} {name : ι → ℕ}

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
    Each t.concl (lax t f) (fun _ => Typed (Function.extend f t.atom (fun _ => 0))) :=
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
    lifts_fork (b:=false) (hg.keep K) (hk.keep K) (dkeep (Multiset.disjoint_of_nodup_add d) K)
      (leaf_nonempty A) (leaf_nonempty B)
  simp only [Pass,keep_fork,ll,active_fork,Bool.false_eq_true,IsEmpty.forall_iff,Skew]
  tauto

lemma pass_merge (hg : Typed name A g) (hk : Typed name A k)
    (d : (merge g k).support.Nodup) :
    Pass S K x A (merge g k) ↔ Pass S K x A g ∧ Pass S K x A k := by
  rw [support_merge] at d
  have ll := lifts_merge (hg.keep K) (hk.keep K) (dkeep (Multiset.disjoint_of_nodup_add d) K)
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
    exact (pass_or (S:=S) (K:=K) (x:=x) (B:=B) (l b) shape_empty d).trans (and_iff_left pass_empty)
  | or₁ A =>
    obtain ⟨_,_,b⟩ := input_slot h f 1 (by simp [URule.digits])
    obtain ⟨rfl,rfl⟩ := a.unique (or1_slot A b)
    simp [Inputs,URule.digits,localize b]
    exact (pass_or (S:=S) (K:=K) (x:=x) (A:=A) shape_empty (l b) d).trans (and_iff_right pass_empty)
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
    lifts_fork (b:=true) (hg.keep K) (hk.keep K) (dkeep (Multiset.disjoint_of_nodup_add d) K)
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
  let nm := Function.extend i (WPT.and x p q).atom (fun _ => 0)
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
