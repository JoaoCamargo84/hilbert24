import ProofsWithoutSyntax.LKStarUnitDM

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

@[instance_reducible] def MPT.fintype : (t : MPT) → Fintype t.Wire
  | .star => inferInstanceAs (Fintype Empty)
  | .mark _ t => t.fintype
  | .one _ | .ax .. => inferInstanceAs (Fintype Unit)
  | .wk _ _ t | .un _ _ t => t.fintype
  | .and _ p q | .mix p q =>
    letI := p.fintype
    letI := q.fintype
    inferInstanceAs (Fintype (p.Wire ⊕ q.Wire))

attribute [instance] MPT.fintype

lemma slot_of (h : t.WF) (f : t.Wire → ι) (n : t.concl x ≠ none) :
    ∃ A g, Slot t.concl (lax t f) x A g := by
  obtain ⟨A,a⟩ := Option.ne_none_iff_exists'.mp n
  obtain ⟨g,e⟩ := Option.ne_none_iff_exists'.mp
    (show lax t f x ≠ none from fun e => n ((lax_none h).mp e))
  exact ⟨A,g,a,e⟩

lemma nodup_slot {g : Graph ι} (e : Slot t.concl (lax t f) x A g)
    (hw : t.WF) (hf : Function.Injective f) : g.support.Nodup := by
  rw [← endsAt_of_some e.2]; exact (distinct_lax hw hf).nodup _

abbrev At (t : MPT) (f : t.Wire → ι) := Slot t.concl (lax t f)

lemma wk_slot (h : MGood (.wk x B t)) :
    At (.wk x B t) f z A g ↔ (z = x ∧ A = B ∧ g = empty) ∨ At t f z A g := by
  by_cases hz : z = x
  · subst z
    simp [At,Slot,MPT.concl,lax,addRoot,h.1.2,eq_comm]
  simp [At,Slot,MPT.concl,lax,addRoot,hz]

lemma mix_slot {i : (MPT.mix p q).Wire → ι} (h : MGood (.mix p q)) :
    At (.mix p q) i z A g ↔ At p (i ∘ Sum.inl) z A g ∨ At q (i ∘ Sum.inr) z A g := by
  rcases h.1.2.2 z with e | e
  · simp [At,Slot,MPT.concl,lax,mixOp,e,(lax_none h.1.1).mpr e]
  · simp [At,Slot,MPT.concl,lax,mixOp,e,(lax_none h.1.2.1).mpr e]

lemma and_main {i : (MPT.and x p q).Wire → ι}
    (a : At p (i ∘ Sum.inl) (0 :: x) A g) (b : At q (i ∘ Sum.inr) (1 :: x) B k) :
    At (.and x p q) i x (.conj A B) (fork true g k) := by
  simp [At,Slot,MPT.concl,lax,andSeq,andV,a.1,b.1,a.2,b.2]

lemma and_side {i : (MPT.and x p q).Wire → ι} (h : MGood (.and x p q)) (n : z ≠ x) :
    At (.and x p q) i z A g ↔ (At p (i ∘ Sum.inl) z A g ∧ z ≠ 0 :: x) ∨
      (At q (i ∘ Sum.inr) z A g ∧ z ≠ 1 :: x) := by
  obtain ⟨hp,hq,h0,h1,_,_,d⟩ := id h.1
  by_cases a : z = 0 :: x
  · subst z
    simp [At,Slot,MPT.concl,lax,(d _).resolve_left h0]
  by_cases b : z = 1 :: x
  · subst z
    simp [At,Slot,MPT.concl,lax,(d _).resolve_right h1]
  rcases d z with e | e
  · simp [At,Slot,MPT.concl,lax,andOp_of_ne _ _ _ n a b,a,b,e,(lax_none hp).mpr e]
  · simp [At,Slot,MPT.concl,lax,andOp_of_ne _ _ _ n a b,a,b,e,(lax_none hq).mpr e]

lemma un_side (n : z ≠ x) :
    At (.un r x t) f z A g ↔ At t f z A g ∧ z ∉ Inputs r x := by
  by_cases a : z ∈ Inputs r x
  · simp [At,Slot,MPT.concl,lax,unOp_input _ _ a,a]
  simp [At,Slot,MPT.concl,lax,unOp_of_ne _ _ n a,a]

lemma un_main (s : r.seq x t.concl = some A) (a : r.graph x (lax t f) = some g) :
    At (.un r x t) f x A g := by simp [At,Slot,lax,MPT.concl,s,a]

lemma input_slot (h : MGood (.un r x t)) (f : t.Wire → ι) (d : ℕ) (hd : d ∈ r.digits) :
    ∃ A g, At t f (d :: x) A g :=
  slot_of h.1.1 f (URule.input_ne_none h.1.2.1 (mem_inputs.mpr ⟨d,hd,rfl⟩))

lemma split_ctr (h : MGood (.un .ctr x t)) (f : t.Wire → ι) :
    ∃ A g k, At t f (2 :: x) A g ∧ At t f (3 :: x) A k ∧ contractible A = true := by
  obtain ⟨A,a,b,c⟩ := ctr_seq_ne_none h.1.2.1
  obtain ⟨_,g,v⟩ := input_slot h f 2 (by simp [URule.digits])
  obtain ⟨_,k,w⟩ := input_slot h f 3 (by simp [URule.digits])
  exact ⟨A,g,k,⟨a,v.2⟩,⟨b,w.2⟩,c⟩

lemma or0_slot (B : Formula) (s : At t f (0 :: x) A g) :
    At (.un (.or₀ B) x t) f x (.disj A B) (fork false g empty) :=
  un_main (by simp [URule.seq,s.1]) (by simp [URule.graph,s.2])
lemma or1_slot (A : Formula) (s : At t f (1 :: x) B k) :
    At (.un (.or₁ A) x t) f x (.disj A B) (fork false empty k) :=
  un_main (by simp [URule.seq,s.1]) (by simp [URule.graph,s.2])
lemma or2_slot (s : At t f (0 :: x) A g) (d : At t f (1 :: x) B k) :
    At (.un .or₂ x t) f x (.disj A B) (fork false g k) :=
  un_main (by simp [URule.seq,s.1,d.1]) (by simp [URule.graph,s.2,d.2])
lemma ctr_slot (s : At t f (2 :: x) A g) (d : At t f (3 :: x) A k) (c : contractible A = true) :
    At (.un .ctr x t) f x A (merge g k) :=
  un_main (ctr_seq_eq s.1 d.1 c) (by simp [URule.graph,s.2,d.2])

def MPT.atom : (t : MPT) → t.Wire → Option ℕ
  | .one _, _ => none
  | .ax _ _ a, _ => some a
  | .un _ _ t, w | .wk _ _ t, w => t.atom w
  | .mix p q, w | .and _ p q, w => Sum.elim p.atom q.atom w
  | .star, w => Empty.elim w
  | .mark _ t, w => t.atom w

theorem typed_lax (h : MGood t) (hf : Function.Injective f) (hn : ∀ w, name (f w) = t.atom w) :
    Each t.concl (lax t f) (fun _ => Typed name) := by
  induction t with
  | star => intro z A g e; simp [Slot,MPT.concl] at e
  | mark _ _ ih => exact ih h.mark hf hn
  | one p =>
    intro z A g e
    simp only [Slot,lax,MPT.concl,oneOp] at e
    split_ifs at e <;> simp at e
    obtain ⟨rfl,rfl⟩ := e
    exact shape_truth _ (hn ())
  | ax p q a =>
    intro z A g e
    simp only [Slot,lax,MPT.concl,axOp] at e
    split_ifs at e <;> try simp only [Option.some.injEq] at e
    · obtain ⟨rfl,rfl⟩ := e; exact shape_point _ _ (hn ()) _
    · obtain ⟨rfl,rfl⟩ := e; exact shape_point _ _ (hn ()) _
    · simp at e
  | wk x A t ih =>
    intro z B g e
    rcases (wk_slot h).mp e with ⟨_,rfl,rfl⟩ | e
    · exact ushape_empty
    exact ih h.wk hf hn e
  | mix p q ip iq =>
    intro z A g e
    rcases (mix_slot h).mp e with a | b
    · exact ip h.mix.1 (hf.comp Sum.inl_injective) (fun w => hn (.inl w)) a
    · exact iq h.mix.2 (hf.comp Sum.inr_injective) (fun w => hn (.inr w)) b
  | and x p q ip iq =>
    intro z A g e
    have l := ip h.and.1 (hf.comp Sum.inl_injective) (fun w => hn (.inl w))
    have r := iq h.and.2 (hf.comp Sum.inr_injective) (fun w => hn (.inr w))
    by_cases n : z = x
    · subst z
      obtain ⟨_,_,a⟩ := slot_of h.and.1.1 (f ∘ Sum.inl) h.1.2.2.1
      obtain ⟨_,_,b⟩ := slot_of h.and.2.1 (f ∘ Sum.inr) h.1.2.2.2.1
      obtain ⟨rfl,rfl⟩ := e.unique (and_main (i := f) a b)
      exact shape_and (l a) (r b) (nodup_slot e h.1 hf)
    exact ((and_side h n).mp e).elim (fun a => l a.1) (fun a => r a.1)
  | un r x t ih =>
    intro z A g e
    change t.Wire → ι at f
    have l := ih h.un hf hn
    by_cases n : z = x
    · subst z
      cases r with
      | or₀ B =>
        obtain ⟨_,_,a⟩ := input_slot h f 0 (by simp [URule.digits])
        obtain ⟨rfl,rfl⟩ := e.unique (or0_slot B a)
        exact shape_or (l a) ushape_empty (nodup_slot e h.1 hf)
      | or₁ A =>
        obtain ⟨_,_,a⟩ := input_slot h f 1 (by simp [URule.digits])
        obtain ⟨rfl,rfl⟩ := e.unique (or1_slot A a)
        exact shape_or ushape_empty (l a) (nodup_slot e h.1 hf)
      | or₂ =>
        obtain ⟨_,_,a⟩ := input_slot h f 0 (by simp [URule.digits])
        obtain ⟨_,_,b⟩ := input_slot h f 1 (by simp [URule.digits])
        obtain ⟨rfl,rfl⟩ := e.unique (or2_slot a b)
        exact shape_or (l a) (l b) (nodup_slot e h.1 hf)
      | ctr =>
        obtain ⟨_,_,_,a,b,c⟩ := split_ctr h f
        obtain ⟨rfl,rfl⟩ := e.unique (ctr_slot a b c)
        exact (l a).merge (l b) (Multiset.disjoint_of_nodup_add
          (support_merge _ _ ▸ nodup_slot e h.1 hf))
    exact l ((un_side n).mp e).1

theorem typed_I (h : MGood t) : Each t.concl (Ilax t) (fun _ => Typed t.atom) :=
  typed_lax h Function.injective_id (fun _ => rfl)

abbrev Valid (t : MPT) (f : t.Wire → ι) := Allowed t.concl (lax t f)
lemma typed_any (h : MGood t) (hf : Function.Injective f) :
    Each t.concl (lax t f) (fun _ => Typed (Function.extend f t.atom (fun _ => none))) :=
  typed_lax h hf (fun _ => hf.extend_apply _ _ _)

lemma slot_range (h : MGood t) (hf : Function.Injective f) (a : At t f z A g)
    {u : Token ι} (m : u ∈ g.support) : u.1 ∈ Set.range f :=
  (distinct_lax h.1 hf).range z u ((endsAt_of_some a.2).symm ▸ m)

lemma keep_of_range (h : MGood t) (hf : Function.Injective f)
    (e : ∀ i, f i ∈ K ↔ f i ∈ J) (a : At t f z A g) : keep K g = keep J g := by
  apply keep_congr _ (typed_any h hf a).closed
  intro u m
  obtain ⟨i,hi⟩ := slot_range h hf a m
  rw [← hi]; exact e i

lemma valid_congr (h : MGood t) (hf : Function.Injective f)
    (e : ∀ i, f i ∈ K ↔ f i ∈ J) (v : Valid t f S K) : Valid t f S J := by
  intro z A g a
  rw [← keep_of_range h hf e a]
  exact v a

lemma valid_wk (h : MGood (.wk x A t)) :
    Valid (.wk x A t) f S K ↔ Valid t f S K := by
  constructor
  · intro v z B g a
    exact v ((wk_slot h).mpr (.inr a))
  intro v z B g a
  rcases (wk_slot h).mp a with ⟨_,_,rfl⟩|a
  · rw [keep_empty]; exact ⟨empty_lifts,fun m => (inactive_empty m).elim⟩
  exact v a

lemma valid_mix {i : (MPT.mix p q).Wire → ι} (h : MGood (.mix p q)) :
    Valid (.mix p q) i S K ↔ Valid p (i ∘ Sum.inl) S K ∧ Valid q (i ∘ Sum.inr) S K :=
  ⟨fun v => ⟨fun _ _ _ a => v ((mix_slot h).mpr (.inl a)),
    fun _ _ _ b => v ((mix_slot h).mpr (.inr b))⟩,
   fun v _ _ _ d => ((mix_slot h).mp d).elim (fun a => v.1 a) (fun b => v.2 b)⟩

lemma pass_un (h : MGood (.un r x t)) (hf : Function.Injective f)
    (a : At (.un r x t) f x A g) :
    Pass S K x A g ↔ ∀ z ∈ Inputs r x, ∀ B k, At t f z B k → Pass S K x B k := by
  have l := typed_any h.un hf
  have d := nodup_slot a h.1 hf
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

lemma valid_un (h : MGood (.un r x t)) (hf : Function.Injective f) :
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

lemma valid_and {i : (MPT.and x p q).Wire → ι} (h : MGood (.and x p q))
    (hi : Function.Injective i)
    (a : At p (i ∘ Sum.inl) (0::x) A g) (b : At q (i ∘ Sum.inr) (1::x) B k) :
    Valid (.and x p q) i S K ↔
      Valid p (i ∘ Sum.inl) (force S (0::x) (x ∈ S)) K ∧
      Valid q (i ∘ Sum.inr) (force S (1::x) (x ∈ S)) K ∧
      ((keep K g).Active ↔ (keep K k).Active) := by
  have c := and_main (i:=i) a b
  let nm := Function.extend i (MPT.and x p q).atom (fun _ => none)
  have hn (w) : nm (i w) = (MPT.and x p q).atom w := hi.extend_apply _ _ _
  have l := typed_lax h.and.1 (hi.comp Sum.inl_injective) (name:=nm) (fun w => hn (.inl w)) a
  have m := typed_lax h.and.2 (hi.comp Sum.inr_injective) (name:=nm) (fun w => hn (.inr w)) b
  have pa : Pass S K x (.conj A B) (fork true g k) ↔ _ :=
    pass_and l m (nodup_slot c h.1 hi)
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

lemma valid_shrink {T : Set Addr} (v : Valid t f S K) (e : T ⊆ S) : Valid t f T K :=
  fun _ _ _ a => ⟨(v a).1,fun w l => (v a).2 w (e l)⟩

lemma cut_range (h : MGood t) (hf : Function.Injective f)
    (e : ∀ i, f i ∈ K ↔ f i ∈ J) : cut (lax t f) K = cut (lax t f) J := by
  funext z
  by_cases n : t.concl z = none
  · simp [cut,(lax_none h.1).mpr n]
  obtain ⟨A,g,a⟩ := slot_of h.1 f n
  simp only [cut,a.2,Option.map_some,keep_of_range h hf e a]

lemma cut_self (h : MGood t) (hf : Function.Injective f) (s : Set.range f ⊆ K) :
    cut (lax t f) K = lax t f :=
  (cut_range h hf (J:=Set.univ) (fun i => iff_of_true (s ⟨i,rfl⟩) trivial)).trans (keep_univ _)


theorem lax_comp (t : MPT) (f : t.Wire → ι) (g : ι → κ) (z : Addr) :
    lax t (g ∘ f) z = (lax t f z).map (Graph.rename g) := by
  induction t generalizing z with
  | star => rfl
  | mark _ _ ih => exact ih f z
  | one p => simp only [lax, oneOp]; split <;> rfl
  | ax p q a =>
    simp only [lax, map_axOp]
    rfl
  | un r x t ih =>
    have h : (fun z => lax t (g ∘ f) z) = fun z => (lax t f z).map (Graph.rename g) :=
      funext (ih f)
    simp only [lax, map_unOp, rename_graph]
    simp only [← h]
    rfl
  | and x t₁ t₂ ih₁ ih₂ =>
    have e₁ : lax t₁ ((g ∘ f) ∘ Sum.inl) =
        fun z => (lax t₁ (f ∘ Sum.inl) z).map (Graph.rename g) := funext (ih₁ (f ∘ Sum.inl))
    have e₂ : lax t₂ ((g ∘ f) ∘ Sum.inr) =
        fun z => (lax t₂ (f ∘ Sum.inr) z).map (Graph.rename g) := funext (ih₂ (f ∘ Sum.inr))
    simp only [lax, e₁, e₂, map_andOp, rename_andV]
  | mix t₁ t₂ ih₁ ih₂ =>
    have e₁ : lax t₁ ((g ∘ f) ∘ Sum.inl) =
        fun z => (lax t₁ (f ∘ Sum.inl) z).map (Graph.rename g) := funext (ih₁ (f ∘ Sum.inl))
    have e₂ : lax t₂ ((g ∘ f) ∘ Sum.inr) =
        fun z => (lax t₂ (f ∘ Sum.inr) z).map (Graph.rename g) := funext (ih₂ (f ∘ Sum.inr))
    simp only [lax, e₁, e₂, map_mixOp]

  | wk x A t ih =>
    by_cases n : z = x
    · simp [lax,addRoot,n,Graph.rename,empty]
    simp only [lax,addRoot,ite_eq_right n]
    exact ih f z

lemma ends_map (j : ι → κ) (f : t.Wire → ι) (z : Addr) :
    endsAt (lax t (j ∘ f)) z = (endsAt (lax t f) z).map (Prod.map j id) := by
  unfold endsAt
  rw [lax_comp]
  cases lax t f z <;> simp [Graph.rename,support,Prod.map]

lemma forced_range (h : MGood t) (hf : Function.Injective f) {u : Token ι}
    (a : u ∈ forced t f) : u.1 ∈ Set.range f := by
  induction t with
  | one | ax | star => exact False.elim a
  | wk _ _ _ ih => exact ih h.wk hf a
  | un _ _ _ ih => exact ih h.un hf a
  | mark x p ih =>
    rcases a with a|a
    · exact ih h.mark hf a
    exact (distinct_lax h.mark.1 hf).range x u a
  | mix p q l r =>
    rcases a with a|a
    · obtain ⟨w,e⟩ := l h.mix.1 (hf.comp Sum.inl_injective) a
      exact ⟨.inl w,e⟩
    obtain ⟨w,e⟩ := r h.mix.2 (hf.comp Sum.inr_injective) a
    exact ⟨.inr w,e⟩
  | and x p q l r =>
    rcases a with a|a
    · obtain ⟨w,e⟩ := l h.and.1 (hf.comp Sum.inl_injective) a
      exact ⟨.inl w,e⟩
    obtain ⟨w,e⟩ := r h.and.2 (hf.comp Sum.inr_injective) a
    exact ⟨.inr w,e⟩

/-- Lemma K in both directions, even before imposing marks. -/
theorem lemmaK {i : (MPT.and x p q).Wire → ι} (h : MGood (.and x p q))
    (hi : Function.Injective i) (v : Valid (.and x p q) i S K)
    (a : At p (i ∘ Sum.inl) (0::x) A g) (b : At q (i ∘ Sum.inr) (1::x) B k) :
    (¬g.Active → ¬(keep K k).Active) ∧ (¬k.Active → ¬(keep K g).Active) := by
  have e := ((valid_and h hi a b).mp v).2.2
  have sub : ∀ {d : Graph ι}, (keep K d).Active → d.Active := by
    rintro d ⟨u,m⟩
    exact ⟨u,(keep_token.mp m).1⟩
  exact ⟨fun n m => n (sub (e.mpr m)), fun n m => n (sub (e.mp m))⟩

abbrev Accept (t : MPT) (f : t.Wire → ι) := Eligible t.concl (lax t f) (forced t f)

lemma accept_and {i : (MPT.and x p q).Wire → ι} (h : MGood (.and x p q))
    (hi : Function.Injective i) (v : Accept (.and x p q) i K) :
    Accept p (i ∘ Sum.inl) K ∧ Accept q (i ∘ Sum.inr) K := by
  obtain ⟨_,_,a⟩ := slot_of h.and.1.1 (i ∘ Sum.inl) h.1.2.2.1
  obtain ⟨_,_,b⟩ := slot_of h.and.2.1 (i ∘ Sum.inr) h.1.2.2.2.1
  have c := (valid_and h hi a b).mp v.1
  exact ⟨⟨valid_shrink c.1 (Set.empty_subset _),fun _ w => v.2 (.inl w)⟩,
    ⟨valid_shrink c.2.1 (Set.empty_subset _),fun _ w => v.2 (.inr w)⟩⟩

lemma accept_mix {i : (MPT.mix p q).Wire → ι} (h : MGood (.mix p q))
    (v : Accept (.mix p q) i K) :
    Accept p (i ∘ Sum.inl) K ∧ Accept q (i ∘ Sum.inr) K := by
  have c := (valid_mix h).mp v.1
  exact ⟨⟨c.1,fun _ w => v.2 (.inl w)⟩,⟨c.2,fun _ w => v.2 (.inr w)⟩⟩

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

/-- The two ingredients a context acts on before taking its greatest sub-coupling. -/
structure Trace (ι : Type) where
  net : Drawing ι
  dead : Set (Token ι)

def raw (p : MPT) (f : p.Wire → ι) : Trace ι := ⟨lax p f, forced p f⟩
def tidy (p : MPT) (f : p.Wire → ι) : Trace ι := ⟨sem p f, ∅⟩

namespace Trace
variable (X Y : Trace ι)

def cap (J : Set ι) : Trace ι := ⟨cut X.net J, {u | u ∈ X.dead ∧ u.1 ∈ J}⟩
def read (Γ : ASeq) := harvest Γ X.net X.dead
def un (r : URule) (x : Addr) : Trace ι := ⟨unOp r x (r.graph x X.net) X.net, X.dead⟩
def wk (x : Addr) : Trace ι := ⟨addRoot x empty X.net, X.dead⟩
def mark (x : Addr) : Trace ι := ⟨X.net, X.dead ∪ {u | u ∈ endsAt X.net x}⟩
def mix : Trace ι := ⟨mixOp X.net Y.net, X.dead ∪ Y.dead⟩
def pair (x : Addr) : Trace ι :=
  ⟨andOp x (andV (fork true) x X.net Y.net) X.net Y.net, X.dead ∪ Y.dead⟩

lemma cap_un (J : Set ι) : (X.un r x).cap J = (X.cap J).un r x := by
  refine congrArg (fun m => Trace.mk m _) ?_
  funext z
  simp only [cut,un,map_unOp,keep_un]
  rfl

lemma cap_wk (J : Set ι) : (X.wk x).cap J = (X.cap J).wk x := by
  simp only [cap,wk,Trace.mk.injEq,and_true]
  funext z
  by_cases n : z = x <;> simp [addRoot,cut,n]

lemma cap_mark (J : Set ι) : (X.mark x).cap J = (X.cap J).mark x := by
  simp only [cap,mark,Trace.mk.injEq,true_and]
  ext u
  cases e : X.net x <;> simp [endsAt,cut,e]; tauto

lemma cap_mix (J : Set ι) : (X.mix Y).cap J = (X.cap J).mix (Y.cap J) := by
  simp only [cap,mix,Trace.mk.injEq]
  constructor
  · funext z; simp only [cut,map_mixOp]; rfl
  ext u; simp

lemma cap_pair (J : Set ι) : (X.pair Y x).cap J = (X.cap J).pair (Y.cap J) x := by
  simp only [cap,pair,Trace.mk.injEq]
  constructor
  · funext z; simp only [cut,map_andOp,keep_and]; rfl
  ext u; simp

lemma eligible_cap : Eligible Γ (X.cap J).net (X.cap J).dead K ↔
    Eligible Γ X.net X.dead (J ∩ K) := by
  simp only [Eligible,cap,allowed_cut,Clear,Set.mem_ofPred_eq,Set.mem_inter_iff]
  grind

lemma read_cap (a : ∀ K, Eligible Γ X.net X.dead K → K ⊆ J) :
    (X.cap J).read Γ = X.read Γ := by
  change cut (cut X.net J) _ = cut X.net _
  rw [cut_twice]
  congr 1
  apply Set.Subset.antisymm
  · exact ((X.eligible_cap).mp (pool_valid _ _ _)).subset_pool
  have h := pool_valid Γ X.net X.dead
  have s := a _ h
  exact Set.subset_inter s ((X.eligible_cap.mpr (by rw [Set.inter_eq_right.mpr s]; exact h)).subset_pool)

end Trace

lemma raw_cap (h : MGood t) (hf : Function.Injective f) (s : Set.range f ⊆ J) :
    (raw t f).cap J = raw t f := by
  simp only [raw,Trace.cap,cut_self h hf s,Trace.mk.injEq,true_and]
  ext u
  exact ⟨And.left,fun m => ⟨m,s (forced_range h hf m)⟩⟩

def Trim (p : MPT) (f : p.Wire → ι) (X : Trace ι) : Prop :=
  ∃ J : Set ι, (Set.range f)ᶜ ⊆ J ∧ X = (raw p f).cap J ∧ (∀ K, Accept p f K → K ⊆ J)

lemma trim_tidy (h : MGood t) (hf : Function.Injective f) : Trim t f (tidy t f) := by
  let K := pool t.concl (lax t f) (forced t f)
  refine ⟨K ∪ (Set.range f)ᶜ,Set.subset_union_right,?_,fun _ v => v.subset_pool.trans
    Set.subset_union_left⟩
  have e := cut_range h hf (K := K) (J := K ∪ (Set.range f)ᶜ)
    (fun i => (or_iff_left (fun a => a ⟨i,rfl⟩)).symm)
  refine congrArg₂ Trace.mk e ?_
  ext u
  exact ⟨False.elim, fun ⟨m,a⟩ => a.elim (fun b => (pool_valid _ _ _).2 m b)
    (fun b => b (forced_range h hf m))⟩

lemma Trim.up {X : Trace ι} {i : p.Wire → ι} (h : Trim t f X)
    (B : Trace ι → Trace ι) (r : Set.range f ⊆ Set.range i)
    (a : ∀ K, Accept p i K → Accept t f K)
    (c : ∀ J, (Set.range f)ᶜ ⊆ J → ((raw p i).cap J) = B ((raw t f).cap J)) :
    Trim p i (B X) := by
  obtain ⟨J,s,rfl,d⟩ := h
  exact ⟨J,(Set.compl_subset_compl.mpr r).trans s,(c J s).symm,fun K v => d K (a K v)⟩

def Context.fill (p : MPT) (B : (p.Wire → ι) → Trace ι) :
    (C : Context) → ((C.plug p).Wire → ι) → Trace ι
  | .hole, f => B f
  | .wk x _ C, f => (C.fill p B f).wk x
  | .un r x C, f => (C.fill p B f).un r x
  | .mark x C, f => (C.fill p B f).mark x
  | .andL x C q, f => (C.fill p B (f ∘ Sum.inl)).pair (raw q (f ∘ Sum.inr)) x
  | .andR x q C, f => (raw q (f ∘ Sum.inl)).pair (C.fill p B (f ∘ Sum.inr)) x
  | .mixL C q, f => (C.fill p B (f ∘ Sum.inl)).mix (raw q (f ∘ Sum.inr))
  | .mixR q C, f => (raw q (f ∘ Sum.inl)).mix (C.fill p B (f ∘ Sum.inr))

variable {C : Context} {i : (C.plug p).Wire → ι}

theorem Context.fill_raw (C : Context) (p : MPT) (f : (C.plug p).Wire → ι) :
    C.fill p (raw p) f = raw (C.plug p) f := by
  induction C with
  | hole => rfl
  | wk x _ _ ih => exact congrArg (fun X => X.wk x) (ih f)
  | un r x _ ih => exact congrArg (fun X => X.un r x) (ih f)
  | mark x _ ih => exact congrArg (fun X => X.mark x) (ih f)
  | andL x _ q ih => exact congrArg (fun X => X.pair (raw q (f ∘ Sum.inr)) x) (ih (f ∘ Sum.inl))
  | andR x q _ ih => exact congrArg (fun X => (raw q (f ∘ Sum.inl)).pair X x) (ih (f ∘ Sum.inr))
  | mixL _ q ih => exact congrArg (fun X => X.mix (raw q (f ∘ Sum.inr))) (ih (f ∘ Sum.inl))
  | mixR q _ ih => exact congrArg (fun X => (raw q (f ∘ Sum.inl)).mix X) (ih (f ∘ Sum.inr))

lemma Context.fill_tidy (h : MGood (C.plug p)) (hi : Function.Injective i) :
    Trim (C.plug p) i (C.fill p (tidy p) i) := by
  induction C with
  | hole => exact trim_tidy h hi
  | wk x A C ih =>
    exact (ih h.wk hi).up (fun X => X.wk x) (Set.Subset.refl _)
      (fun _ v => ⟨(valid_wk h).mp v.1,v.2⟩) (fun J _ => Trace.cap_wk (raw (C.plug p) i) (x:=x) J)
  | mark x C ih =>
    exact (ih h.mark hi).up (fun X => X.mark x) (Set.Subset.refl _)
      (fun _ v => ⟨v.1,fun _ a => v.2 (.inl a)⟩) (fun J _ => Trace.cap_mark (raw (C.plug p) i) (x:=x) J)
  | un r x C ih =>
    exact (ih h.un hi).up (fun X => X.un r x) (Set.Subset.refl _)
      (fun _ v => ⟨valid_shrink ((valid_un h hi).mp v.1) (Set.empty_subset _),v.2⟩)
      (fun J _ => Trace.cap_un (raw (C.plug p) i) (x:=x) (r:=r) J)
  | andL x C q ih =>
    have hi' := hi.comp Sum.inl_injective
    refine (ih h.and.1 hi').up (fun X => X.pair (raw q (i ∘ Sum.inr)) x)
      (by rintro _ ⟨w,rfl⟩; exact ⟨.inl w,rfl⟩)
      (fun _ v => (accept_and h hi v).1) ?_
    intro J a
    have e := raw_cap h.and.2 (hi.comp Sum.inr_injective) (J:=J) (by
      rintro _ ⟨w,rfl⟩
      apply a
      rintro ⟨u,d⟩
      cases hi d)
    exact (Trace.cap_pair (raw (C.plug p) (i ∘ Sum.inl)) (raw q (i ∘ Sum.inr)) (x:=x) J).trans
      (congrArg (fun Y => ((raw (C.plug p) (i ∘ Sum.inl)).cap J).pair Y x) e)
  | andR x q C ih =>
    have hi' := hi.comp Sum.inr_injective
    refine (ih h.and.2 hi').up (fun X => (raw q (i ∘ Sum.inl)).pair X x)
      (by rintro _ ⟨w,rfl⟩; exact ⟨.inr w,rfl⟩)
      (fun _ v => (accept_and h hi v).2) ?_
    intro J a
    have e := raw_cap h.and.1 (hi.comp Sum.inl_injective) (J:=J) (by
      rintro _ ⟨w,rfl⟩
      apply a
      rintro ⟨u,d⟩
      cases hi d)
    exact (Trace.cap_pair (raw q (i ∘ Sum.inl)) (raw (C.plug p) (i ∘ Sum.inr)) (x:=x) J).trans
      (congrArg (fun Y => Y.pair ((raw (C.plug p) (i ∘ Sum.inr)).cap J) x) e)
  | mixL C q ih =>
    have hi' := hi.comp Sum.inl_injective
    refine (ih h.mix.1 hi').up (fun X => X.mix (raw q (i ∘ Sum.inr)))
      (by rintro _ ⟨w,rfl⟩; exact ⟨.inl w,rfl⟩)
      (fun _ v => (accept_mix h v).1) ?_
    intro J a
    have e := raw_cap h.mix.2 (hi.comp Sum.inr_injective) (J:=J) (by
      rintro _ ⟨w,rfl⟩
      apply a
      rintro ⟨u,d⟩
      cases hi d)
    exact (Trace.cap_mix (raw (C.plug p) (i ∘ Sum.inl)) (raw q (i ∘ Sum.inr)) J).trans
      (congrArg (fun Y => ((raw (C.plug p) (i ∘ Sum.inl)).cap J).mix Y) e)
  | mixR q C ih =>
    have hi' := hi.comp Sum.inr_injective
    refine (ih h.mix.2 hi').up (fun X => (raw q (i ∘ Sum.inl)).mix X)
      (by rintro _ ⟨w,rfl⟩; exact ⟨.inr w,rfl⟩)
      (fun _ v => (accept_mix h v).2) ?_
    intro J a
    have e := raw_cap h.mix.1 (hi.comp Sum.inl_injective) (J:=J) (by
      rintro _ ⟨w,rfl⟩
      apply a
      rintro ⟨u,d⟩
      cases hi d)
    exact (Trace.cap_mix (raw q (i ∘ Sum.inl)) (raw (C.plug p) (i ∘ Sum.inr)) J).trans
      (congrArg (fun Y => Y.mix ((raw (C.plug p) (i ∘ Sum.inr)).cap J)) e)

/-- Lemma G‡. The outer hub sees only the marks of the context when its
hole has already been evaluated. -/
theorem lemmaG (h : MGood (C.plug p)) (hi : Function.Injective i) :
    sem (C.plug p) i = (C.fill p (tidy p) i).read (C.plug p).concl := by
  obtain ⟨J,_,e,a⟩ := Context.fill_tidy h hi
  rw [e]
  exact ((raw (C.plug p) i).read_cap a).symm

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

variable {j : ι → κ}

lemma forced_comp (t : MPT) (f : t.Wire → ι) (j : ι → κ) :
    forced t (j ∘ f) = Prod.map j id '' forced t f := by
  induction t with
  | star | one | ax => simp [forced]
  | wk _ _ _ ih | un _ _ _ ih => exact ih f
  | mix _ _ l r | and _ _ _ l r =>
    simp only [forced,Set.image_union]
    exact congrArg₂ (· ∪ ·) (l (f ∘ Sum.inl)) (r (f ∘ Sum.inr))
  | mark x p ih =>
    change p.Wire → ι at f
    simp only [forced,Set.image_union]
    refine congrArg₂ (· ∪ ·) (ih f) ?_
    change {u | u ∈ endsAt (lax p (j ∘ f)) x} = Prod.map j id '' {u | u ∈ endsAt (lax p f) x}
    rw [ends_map]
    ext u; simp [Multiset.mem_map]

lemma keep_rename (j : ι → κ) (K : Set κ) (g : Graph ι) :
    keep K (g.rename j) = (keep (j ⁻¹' K) g).rename j := by
  simp only [keep,Graph.rename,Multiset.filter_map,Function.comp_def]
  rfl

lemma skew_rename_iff (hj : Function.Injective j) : Skew A (g.rename j) ↔ Skew A g := by
  refine ⟨skew_of_rename hj,?_⟩
  intro h u a m b e
  obtain ⟨⟨w,s⟩,r,d⟩ := Multiset.mem_map.mp m
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj d
  obtain ⟨v,c,n,l,k⟩ := h r b e
  refine ⟨Prod.map j id v,c,Multiset.mem_map.mpr ⟨_,n,rfl⟩,?_,k⟩
  rcases l with l|l
  · exact .inl (Multiset.mem_map.mpr ⟨_,l,rfl⟩)
  exact .inr (Multiset.mem_map.mpr ⟨_,l,rfl⟩)

lemma accept_comp (hj : Function.Injective j) {L : Set κ} :
    Accept t (j ∘ f) L ↔ Accept t f (j ⁻¹' L) := by
  constructor
  · rintro ⟨h,d⟩
    refine ⟨?_,fun u m => d (u:=Prod.map j id u) (by rw [forced_comp]; exact Set.mem_image_of_mem _ m)⟩
    intro z A g a
    have b : At t (j ∘ f) z A (g.rename j) :=
      ⟨a.1, by rw [lax_comp,a.2]; rfl⟩
    exact ⟨(skew_rename_iff hj).mp (keep_rename _ _ _ ▸ (h b).1),by simp⟩
  rintro ⟨h,d⟩
  constructor
  · intro z A g a
    have w := a.2
    rw [lax_comp] at w
    obtain ⟨k,e,rfl⟩ := Option.map_eq_some_iff.mp w
    rw [keep_rename]
    exact ⟨(skew_rename_iff hj).mpr (h ⟨a.1,e⟩).1,by simp⟩
  rw [forced_comp]
  rintro _ ⟨u,m,rfl⟩
  exact d m

theorem sem_comp (t : MPT) (f : t.Wire → ι) (hj : Function.Injective j) (z : Addr) :
    sem t (j ∘ f) z = (sem t f z).map (Graph.rename j) := by
  let L := pool t.concl (lax t (j ∘ f)) (forced t (j ∘ f))
  let K := pool t.concl (lax t f) (forced t f)
  have eq : j ⁻¹' L = K := by
    apply Set.Subset.antisymm
    · exact ((accept_comp hj).mp (show Accept t (j ∘ f) L from pool_valid _ _ _)).subset_pool
    have h : Accept t (j ∘ f) (j '' K) := (accept_comp hj).mpr (by
      rw [Set.preimage_image_eq _ hj]; exact pool_valid _ _ _)
    exact fun _ a => h.subset_pool (Set.mem_image_of_mem j a)
  change (lax t (j ∘ f) z).map (keep L) = ((lax t f z).map (keep K)).map _
  rw [lax_comp]
  cases lax t f z <;> simp only [Option.map_some,Option.map_none,keep_rename,eq]

/-- Common injective names compare exactly the surviving labelled drawings.
Unused names and erased wires need not match. -/
def Iso (p q : MPT) : Prop := ∃ (ι : Type) (l : p.Wire → ι) (j : q.Wire → ι),
  Function.Injective l ∧ Function.Injective j ∧ sem p l = sem q j

lemma Iso.refl (p : MPT) : Iso p p := ⟨_,id,id,Function.injective_id,Function.injective_id,rfl⟩
lemma Iso.symm (h : Iso p q) : Iso q p := by
  obtain ⟨ι,l,j,a,b,e⟩ := h
  exact ⟨ι,j,l,b,a,e.symm⟩

lemma amalgamate {α : Type} {l : α → ι} {r : α → κ}
    (hl : Function.Injective l) (hr : Function.Injective r) :
    ∃ v : κ → ι ⊕ κ, Function.Injective v ∧ Sum.inl ∘ l = v ∘ r := by
  let v := fun y : κ => if e : y ∈ Set.range r then Sum.inl (l e.choose) else Sum.inr y
  refine ⟨v,?_,?_⟩
  · intro a b e
    simp only [v] at e
    split_ifs at e with h k k
    · exact h.choose_spec.symm.trans ((congrArg r (hl (Sum.inl.inj e))).trans k.choose_spec)
    exact Sum.inr.inj e
  funext x
  have e : r x ∈ Set.range r := ⟨x,rfl⟩
  simp only [Function.comp_apply,v,dite_eq_left e,hr e.choose_spec]

lemma sem_post {l : p.Wire → ι} {m : q.Wire → ι}
    (e : sem p l = sem q m) (hj : Function.Injective j) :
    sem p (j ∘ l) = sem q (j ∘ m) := by
  funext z; rw [sem_comp p _ hj,sem_comp q _ hj,e]

lemma Iso.trans (a : Iso p q) (b : Iso q t) : Iso p t := by
  obtain ⟨ι,i,l,hi,hl,e⟩ := a
  obtain ⟨κ,r,k,hr,hk,d⟩ := b
  obtain ⟨v,hv,c⟩ := amalgamate hl hr
  refine ⟨_,Sum.inl ∘ i,v ∘ k,Sum.inl_injective.comp hi,hv.comp hk,?_⟩
  exact (sem_post e Sum.inl_injective).trans ((congrArg (sem q) c).trans (sem_post d hv))

lemma plug_concl (C : Context) (c : p.concl = q.concl) : (C.plug p).concl = (C.plug q).concl := by
  induction C <;> simp [Context.plug,MPT.concl, *]

lemma plug_wf (C : Context) (c : p.concl = q.concl) (w : p.WF ↔ q.WF) :
    (C.plug p).WF ↔ (C.plug q).WF := by
  induction C <;> simp only [Context.plug,MPT.WF,plug_concl _ c, *]

lemma plug_good (C : Context) (c : p.concl = q.concl) (w : p.WF ↔ q.WF) :
    MGood (C.plug p) ↔ MGood (C.plug q) := by
  simp only [MGood,plug_wf C c w,plug_concl C c]

lemma layer {C : Context} (c : p.concl = q.concl) (hp : MGood (C.plug p)) (hq : MGood (C.plug q))
    {l : (C.plug p).Wire → ι} {j : (C.plug q).Wire → ι}
    (hl : Function.Injective l) (hj : Function.Injective j)
    (e : C.fill p (tidy p) l = C.fill q (tidy q) j) : Iso (C.plug p) (C.plug q) := by
  refine ⟨_,l,j,hl,hj,?_⟩
  rw [lemmaG hp hl,lemmaG hq hj,e,plug_concl C c]

lemma injL {α β : Type} {l : α → ι} (hl : Function.Injective l) :
    Function.Injective (Sum.elim (Sum.inl ∘ l) (Sum.inr : β → ι ⊕ β)) := by
  apply sum_inj (Sum.inl_injective.comp hl) Sum.inr_injective
  rw [Set.disjoint_left]
  rintro _ ⟨a,rfl⟩ ⟨b,e⟩; cases e

lemma injR {α β : Type} {l : α → ι} (hl : Function.Injective l) :
    Function.Injective (Sum.elim (Sum.inr : β → ι ⊕ β) (Sum.inl ∘ l)) := by
  apply sum_inj Sum.inr_injective (Sum.inl_injective.comp hl)
  rw [Set.disjoint_left]
  rintro _ ⟨a,rfl⟩ ⟨b,e⟩; cases e

lemma tidy_eq {l : p.Wire → ι} {j : q.Wire → ι} (e : sem p l = sem q j) : tidy p l = tidy q j :=
  congrArg (fun N => Trace.mk N ∅) e

theorem Iso.context (C : Context) (c : p.concl = q.concl) (a : Iso p q)
    (hp : MGood (C.plug p)) (hq : MGood (C.plug q)) : Iso (C.plug p) (C.plug q) := by
  induction C with
  | hole => exact a
  | wk x A C ih =>
    obtain ⟨ι,l,j,hl,hj,e⟩ := ih hp.wk hq.wk
    refine layer (C:=.wk x A .hole) (p:=C.plug p) (q:=C.plug q)
      (plug_concl C c) hp hq (l:=l) (j:=j) hl hj ?_
    exact congrArg (fun X : Trace ι => X.wk x) (tidy_eq e)
  | mark x C ih =>
    obtain ⟨ι,l,j,hl,hj,e⟩ := ih hp.mark hq.mark
    refine layer (C:=.mark x .hole) (p:=C.plug p) (q:=C.plug q)
      (plug_concl C c) hp hq (l:=l) (j:=j) hl hj ?_
    exact congrArg (fun X : Trace ι => X.mark x) (tidy_eq e)
  | un r x C ih =>
    obtain ⟨ι,l,j,hl,hj,e⟩ := ih hp.un hq.un
    refine layer (C:=.un r x .hole) (p:=C.plug p) (q:=C.plug q)
      (plug_concl C c) hp hq (l:=l) (j:=j) hl hj ?_
    exact congrArg (fun X : Trace ι => X.un r x) (tidy_eq e)
  | andL x C t ih =>
    obtain ⟨ι,l,j,hl,hj,e⟩ := ih hp.and.1 hq.and.1
    refine layer (C:=.andL x .hole t) (p:=C.plug p) (q:=C.plug q)
      (plug_concl C c) hp hq (l:=(Sum.elim (Sum.inl ∘ l) Sum.inr)) (j:=(Sum.elim (Sum.inl ∘ j) Sum.inr)) (injL hl) (injL hj) ?_
    exact congrArg (fun X : Trace (ι ⊕ t.Wire) => X.pair (raw t Sum.inr) x) (tidy_eq (sem_post e Sum.inl_injective))
  | andR x t C ih =>
    obtain ⟨ι,l,j,hl,hj,e⟩ := ih hp.and.2 hq.and.2
    refine layer (C:=.andR x t .hole) (p:=C.plug p) (q:=C.plug q)
      (plug_concl C c) hp hq (l:=(Sum.elim Sum.inr (Sum.inl ∘ l))) (j:=(Sum.elim Sum.inr (Sum.inl ∘ j))) (injR hl) (injR hj) ?_
    exact congrArg (fun X : Trace (ι ⊕ t.Wire) => (raw t Sum.inr).pair X x) (tidy_eq (sem_post e Sum.inl_injective))
  | mixL C t ih =>
    obtain ⟨ι,l,j,hl,hj,e⟩ := ih hp.mix.1 hq.mix.1
    refine layer (C:=.mixL .hole t) (p:=C.plug p) (q:=C.plug q)
      (plug_concl C c) hp hq (l:=(Sum.elim (Sum.inl ∘ l) Sum.inr)) (j:=(Sum.elim (Sum.inl ∘ j) Sum.inr)) (injL hl) (injL hj) ?_
    exact congrArg (fun X : Trace (ι ⊕ t.Wire) => X.mix (raw t Sum.inr)) (tidy_eq (sem_post e Sum.inl_injective))
  | mixR t C ih =>
    obtain ⟨ι,l,j,hl,hj,e⟩ := ih hp.mix.2 hq.mix.2
    refine layer (C:=.mixR t .hole) (p:=C.plug p) (q:=C.plug q)
      (plug_concl C c) hp hq (l:=(Sum.elim Sum.inr (Sum.inl ∘ l))) (j:=(Sum.elim Sum.inr (Sum.inl ∘ j))) (injR hl) (injR hj) ?_
    exact congrArg (fun X : Trace (ι ⊕ t.Wire) => (raw t Sum.inr).mix X) (tidy_eq (sem_post e Sum.inl_injective))

theorem Iso.ordinary {p q : WPT} (a : Iso (embed p) (embed q)) (hp : WGood p) (hq : WGood q) :
    HubIso p q := by
  obtain ⟨ι,l,j,hl,hj,e⟩ := a
  obtain ⟨u,hu,d⟩ := gc_labels hp (hl.comp (embWire p).symm.injective)
  obtain ⟨v,hv,b⟩ := gc_labels hq (hj.comp (embWire q).symm.injective)
  rw [← sem_embed] at d b
  simp only [Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id] at d b
  exact (hubIso_iff_gc hp hq).mpr (iso_of_lax (gc_proves hp).good (gc_proves hq).good
    hu hv (d.trans (e.trans b.symm)))

lemma iso_raw (c : p.concl = q.concl)
    {l : p.Wire → ι} {j : q.Wire → ι}
    (hl : Function.Injective l) (hj : Function.Injective j)
    (v : lax p l = lax q j) (d : forced p l = forced q j) : Iso p q :=
  ⟨_,l,j,hl,hj,by unfold sem; rw [c,v,d]⟩

lemma iso_id (c : p.concl = q.concl) (j : q.Wire → p.Wire)
    (hj : Function.Injective j) (v : lax p id = lax q j) (d : forced p id = forced q j) :
    Iso p q := iso_raw c Function.injective_id hj v d

lemma iso_step {l : p.Wire → ι} {j : q.Wire → ι} (_c : p.concl = q.concl)
    (hl : Function.Injective l) (hj : Function.Injective j)
    (v : lax p l = lax q j) (a : ∀ K, Accept p l K ↔ Accept q j K) : Iso p q := by
  have e : pool p.concl (lax p l) (forced p l) = pool q.concl (lax q j) (forced q j) := by
    ext u
    exact exists_congr fun K => and_congr_left fun _ => a K
  exact ⟨_,l,j,hl,hj,by unfold sem harvest; rw [e,v]⟩

end PWS.LKStar.Units.Structural.Weak.Marked
end
