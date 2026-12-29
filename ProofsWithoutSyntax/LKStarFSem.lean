import ProofsWithoutSyntax.LKStarF

/-! # Marked semantics of the full syntax

The hub is the greatest admissible set of wires avoiding forced tokens, as in
G5d. The drawing and the forced tokens are those of `LKStarF`. Contraction on a
disjunction merges the two typed graphs leaf by leaf, so `pass_merge` applies
unchanged. A compound identity contributes two typed slots.
-/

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
def sem (t : FPT) (f : t.Wire → ι) := harvest t.concl (lax t f) (forced t f)

def markedCP (t : FPT) := sem t id

def marks : List Addr → FPT → FPT
  | [], p => p
  | x :: l, p => .mark x (marks l p)

def markWire : (l : List Addr) → (t : FPT) → (marks l t).Wire ≃ t.Wire
  | [], _ => Equiv.refl _
  | _ :: l, p => markWire l p

@[simp] lemma marks_concl (l : List Addr) (t : FPT) : (marks l t).concl = t.concl := by
  induction l <;> simp [marks,FPT.concl, *]

@[simp] lemma marks_wf (l : List Addr) (t : FPT) :
    (marks l t).WF ↔ t.WF ∧ ∀ x ∈ l, t.concl x ≠ none := by
  induction l <;> simp [marks,FPT.WF, *,and_left_comm,and_comm]

lemma lax_marks (l : List Addr) (t : FPT) (f : t.Wire → ι) :
    lax (marks l t) (f ∘ markWire l t) = lax t f := by
  induction l with
  | nil => rfl
  | cons _ _ ih => exact ih

def passing (N : Drawing ι) (S : Set Addr) : Set (Token ι) :=
  {u | ∃ z ∈ S, u ∈ endsAt N z}

lemma forced_marks (l : List Addr) (t : FPT) (f : t.Wire → ι) :
    forced (marks l t) (f ∘ markWire l t) = forced t f ∪ passing (lax t f) {z | z ∈ l} := by
  induction l with
  | nil => simp [marks,markWire,passing]; rfl
  | cons x l ih =>
    change forced (marks l t) (f ∘ markWire l t) ∪ {u | u ∈ endsAt (lax (marks l t)
      (f ∘ markWire l t)) x} = _
    rw [ih,lax_marks]
    ext u
    simp [passing]
    grind


@[instance_reducible] def FPT.fintype : (t : FPT) → Fintype t.Wire
  | .star => inferInstanceAs (Fintype Empty)
  | .mark _ t => t.fintype
  | .ax .. => inferInstanceAs (Fintype Unit)
  | .ident _ _ A => Leaf.fintype A
  | .wk _ _ t | .un _ _ t => t.fintype
  | .and _ p q | .mix p q =>
    letI := p.fintype
    letI := q.fintype
    inferInstanceAs (Fintype (p.Wire ⊕ q.Wire))

attribute [instance] FPT.fintype

lemma slot_of (h : t.WF) (f : t.Wire → ι) (n : t.concl x ≠ none) :
    ∃ A g, Slot t.concl (lax t f) x A g := by
  obtain ⟨A,a⟩ := Option.ne_none_iff_exists'.mp n
  obtain ⟨g,e⟩ := Option.ne_none_iff_exists'.mp
    (show lax t f x ≠ none from fun e => n ((lax_none h).mp e))
  exact ⟨A,g,a,e⟩

lemma nodup_slot {g : Graph ι} (e : Slot t.concl (lax t f) x A g)
    (hw : t.WF) (hf : Function.Injective f) : g.support.Nodup := by
  rw [← endsAt_of_some e.2]; exact (distinct_lax hw hf).nodup _

abbrev At (t : FPT) (f : t.Wire → ι) := Slot t.concl (lax t f)

lemma wk_slot (h : FGood (.wk x B t)) :
    At (.wk x B t) f z A g ↔ (z = x ∧ A = B ∧ g = empty) ∨ At t f z A g := by
  by_cases hz : z = x
  · subst z
    simp [At,Slot,FPT.concl,lax,addRoot,h.1.2,eq_comm]
  simp [At,Slot,FPT.concl,lax,addRoot,hz]

lemma mix_slot {i : (FPT.mix p q).Wire → ι} (h : FGood (.mix p q)) :
    At (.mix p q) i z A g ↔ At p (i ∘ Sum.inl) z A g ∨ At q (i ∘ Sum.inr) z A g := by
  rcases h.1.2.2 z with e | e
  · simp [At,Slot,FPT.concl,lax,mixOp,e,(lax_none h.1.1).mpr e]
  · simp [At,Slot,FPT.concl,lax,mixOp,e,(lax_none h.1.2.1).mpr e]

lemma and_main {i : (FPT.and x p q).Wire → ι}
    (a : At p (i ∘ Sum.inl) (0 :: x) A g) (b : At q (i ∘ Sum.inr) (1 :: x) B k) :
    At (.and x p q) i x (.conj A B) (fork true g k) := by
  simp [At,Slot,FPT.concl,lax,andSeq,andV,a.1,b.1,a.2,b.2]

lemma and_side {i : (FPT.and x p q).Wire → ι} (h : FGood (.and x p q)) (n : z ≠ x) :
    At (.and x p q) i z A g ↔ (At p (i ∘ Sum.inl) z A g ∧ z ≠ 0 :: x) ∨
      (At q (i ∘ Sum.inr) z A g ∧ z ≠ 1 :: x) := by
  obtain ⟨hp,hq,h0,h1,_,_,d⟩ := id h.1
  by_cases a : z = 0 :: x
  · subst z
    simp [At,Slot,FPT.concl,lax,(d _).resolve_left h0]
  by_cases b : z = 1 :: x
  · subst z
    simp [At,Slot,FPT.concl,lax,(d _).resolve_right h1]
  rcases d z with e | e
  · simp [At,Slot,FPT.concl,lax,andOp_of_ne _ _ _ n a b,a,b,e,(lax_none hp).mpr e]
  · simp [At,Slot,FPT.concl,lax,andOp_of_ne _ _ _ n a b,a,b,e,(lax_none hq).mpr e]

lemma un_side (n : z ≠ x) :
    At (.un r x t) f z A g ↔ At t f z A g ∧ z ∉ Inputs r x := by
  by_cases a : z ∈ Inputs r x
  · simp [At,Slot,FPT.concl,lax,unOp_input _ _ a,a]
  simp [At,Slot,FPT.concl,lax,unOp_of_ne _ _ n a,a]

lemma un_main (s : r.fseq x t.concl = some A) (a : r.graph x (lax t f) = some g) :
    At (.un r x t) f x A g := by simp [At,Slot,lax,FPT.concl,s,a]

lemma input_slot (h : FGood (.un r x t)) (f : t.Wire → ι) (d : ℕ) (hd : d ∈ r.digits) :
    ∃ A g, At t f (d :: x) A g :=
  slot_of h.1.1 f (URule.finput_ne_none h.1.2.1 (mem_inputs.mpr ⟨d,hd,rfl⟩))

lemma split_ctr (h : FGood (.un .ctr x t)) (f : t.Wire → ι) :
    ∃ A g k, At t f (2 :: x) A g ∧ At t f (3 :: x) A k := by
  obtain ⟨A,a,b⟩ := fctr_seq_ne_none h.1.2.1
  obtain ⟨_,g,v⟩ := input_slot h f 2 (by simp [URule.digits])
  obtain ⟨_,k,w⟩ := input_slot h f 3 (by simp [URule.digits])
  exact ⟨A,g,k,⟨a,v.2⟩,⟨b,w.2⟩⟩

lemma or0_slot (B : Formula) (s : At t f (0 :: x) A g) :
    At (.un (.or₀ B) x t) f x (.disj A B) (fork false g empty) :=
  un_main (by simp [URule.fseq,s.1]) (by simp [URule.graph,s.2])
lemma or1_slot (A : Formula) (s : At t f (1 :: x) B k) :
    At (.un (.or₁ A) x t) f x (.disj A B) (fork false empty k) :=
  un_main (by simp [URule.fseq,s.1]) (by simp [URule.graph,s.2])
lemma or2_slot (s : At t f (0 :: x) A g) (d : At t f (1 :: x) B k) :
    At (.un .or₂ x t) f x (.disj A B) (fork false g k) :=
  un_main (by simp [URule.fseq,s.1,d.1]) (by simp [URule.graph,s.2,d.2])
lemma ctr_slot (s : At t f (2 :: x) A g) (d : At t f (3 :: x) A k) :
    At (.un .ctr x t) f x A (merge g k) :=
  un_main (fctr_seq_eq s.1 d.1) (by simp [URule.graph,s.2,d.2])

def FPT.atom : (t : FPT) → t.Wire → ℕ
  | .ax _ _ a, _ => a
  | .ident _ _ A, w => leafAtom A w
  | .un _ _ t, w | .wk _ _ t, w => t.atom w
  | .mix p q, w | .and _ p q, w => Sum.elim p.atom q.atom w
  | .star, w => Empty.elim w
  | .mark _ t, w => t.atom w

theorem typed_lax (h : FGood t) (hf : Function.Injective f) (hn : ∀ w, name (f w) = t.atom w) :
    Each t.concl (lax t f) (fun _ => Typed name) := by
  induction t with
  | star => intro z A g e; simp [Slot,FPT.concl] at e
  | mark _ _ ih => exact ih h.mark hf hn
  | ax p q a =>
    intro z A g e
    simp only [Slot,lax,FPT.concl,axOp] at e
    split_ifs at e <;> try simp only [Option.some.injEq] at e
    · obtain ⟨rfl,rfl⟩ := e; exact shape_point _ _ (hn ()) _
    · obtain ⟨rfl,rfl⟩ := e; exact shape_point _ _ (hn ()) _
    · simp at e
  | ident p q A =>
    change Leaf A → ι at f
    intro z B g e
    simp only [Slot,lax,FPT.concl,axOp] at e
    split_ifs at e <;> try simp only [Option.some.injEq] at e
    · obtain ⟨rfl,rfl⟩ := e; exact typed_idPos hf hn
    · obtain ⟨rfl,rfl⟩ := e; exact typed_idNeg hf hn
    · simp at e
  | wk x A t ih =>
    intro z B g e
    rcases (wk_slot h).mp e with ⟨_,rfl,rfl⟩ | e
    · exact shape_empty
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
        exact shape_or (l a) shape_empty (nodup_slot e h.1 hf)
      | or₁ A =>
        obtain ⟨_,_,a⟩ := input_slot h f 1 (by simp [URule.digits])
        obtain ⟨rfl,rfl⟩ := e.unique (or1_slot A a)
        exact shape_or shape_empty (l a) (nodup_slot e h.1 hf)
      | or₂ =>
        obtain ⟨_,_,a⟩ := input_slot h f 0 (by simp [URule.digits])
        obtain ⟨_,_,b⟩ := input_slot h f 1 (by simp [URule.digits])
        obtain ⟨rfl,rfl⟩ := e.unique (or2_slot a b)
        exact shape_or (l a) (l b) (nodup_slot e h.1 hf)
      | ctr =>
        obtain ⟨_,_,_,a,b⟩ := split_ctr h f
        obtain ⟨rfl,rfl⟩ := e.unique (ctr_slot a b)
        exact (l a).merge (l b) (Multiset.disjoint_of_nodup_add
          (support_merge _ _ ▸ nodup_slot e h.1 hf))
    exact l ((un_side n).mp e).1

theorem typed_I (h : FGood t) : Each t.concl (Ilax t) (fun _ => Typed t.atom) :=
  typed_lax h Function.injective_id (fun _ => rfl)

abbrev Valid (t : FPT) (f : t.Wire → ι) := Allowed t.concl (lax t f)
lemma typed_any (h : FGood t) (hf : Function.Injective f) :
    Each t.concl (lax t f) (fun _ => Typed (Function.extend f t.atom (fun _ => 0))) :=
  typed_lax h hf (fun _ => hf.extend_apply _ _ _)

lemma slot_range (h : FGood t) (hf : Function.Injective f) (a : At t f z A g)
    {u : Token ι} (m : u ∈ g.support) : u.1 ∈ Set.range f :=
  (distinct_lax h.1 hf).range z u ((endsAt_of_some a.2).symm ▸ m)

lemma keep_of_range (h : FGood t) (hf : Function.Injective f)
    (e : ∀ i, f i ∈ K ↔ f i ∈ J) (a : At t f z A g) : keep K g = keep J g := by
  apply keep_congr _ (typed_any h hf a).closed
  intro u m
  obtain ⟨i,hi⟩ := slot_range h hf a m
  rw [← hi]; exact e i

lemma valid_congr (h : FGood t) (hf : Function.Injective f)
    (e : ∀ i, f i ∈ K ↔ f i ∈ J) (v : Valid t f S K) : Valid t f S J := by
  intro z A g a
  rw [← keep_of_range h hf e a]
  exact v a

lemma valid_wk (h : FGood (.wk x A t)) :
    Valid (.wk x A t) f S K ↔ Valid t f S K := by
  constructor
  · intro v z B g a
    exact v ((wk_slot h).mpr (.inr a))
  intro v z B g a
  rcases (wk_slot h).mp a with ⟨_,_,rfl⟩|a
  · rw [keep_empty]; exact ⟨empty_lifts,fun m => (inactive_empty m).elim⟩
  exact v a

lemma valid_mix {i : (FPT.mix p q).Wire → ι} (h : FGood (.mix p q)) :
    Valid (.mix p q) i S K ↔ Valid p (i ∘ Sum.inl) S K ∧ Valid q (i ∘ Sum.inr) S K :=
  ⟨fun v => ⟨fun _ _ _ a => v ((mix_slot h).mpr (.inl a)),
    fun _ _ _ b => v ((mix_slot h).mpr (.inr b))⟩,
   fun v _ _ _ d => ((mix_slot h).mp d).elim (fun a => v.1 a) (fun b => v.2 b)⟩

lemma pass_un (h : FGood (.un r x t)) (hf : Function.Injective f)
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
    obtain ⟨_,_,_,b,c⟩ := split_ctr h f
    obtain ⟨rfl,rfl⟩ := a.unique (ctr_slot b c)
    simp only [Inputs,URule.digits,List.map_cons,List.map_nil,List.forall_mem_cons,
      List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,localize b,localize c]
    exact pass_merge (l b) (l c) d

lemma valid_un (h : FGood (.un r x t)) (hf : Function.Injective f) :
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

lemma valid_and {i : (FPT.and x p q).Wire → ι} (h : FGood (.and x p q))
    (hi : Function.Injective i)
    (a : At p (i ∘ Sum.inl) (0::x) A g) (b : At q (i ∘ Sum.inr) (1::x) B k) :
    Valid (.and x p q) i S K ↔
      Valid p (i ∘ Sum.inl) (force S (0::x) (x ∈ S)) K ∧
      Valid q (i ∘ Sum.inr) (force S (1::x) (x ∈ S)) K ∧
      ((keep K g).Active ↔ (keep K k).Active) := by
  have c := and_main (i:=i) a b
  let nm := Function.extend i (FPT.and x p q).atom (fun _ => 0)
  have hn (w) : nm (i w) = (FPT.and x p q).atom w := hi.extend_apply _ _ _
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

lemma cut_range (h : FGood t) (hf : Function.Injective f)
    (e : ∀ i, f i ∈ K ↔ f i ∈ J) : cut (lax t f) K = cut (lax t f) J := by
  funext z
  by_cases n : t.concl z = none
  · simp [cut,(lax_none h.1).mpr n]
  obtain ⟨A,g,a⟩ := slot_of h.1 f n
  simp only [cut,a.2,Option.map_some,keep_of_range h hf e a]

lemma cut_self (h : FGood t) (hf : Function.Injective f) (s : Set.range f ⊆ K) :
    cut (lax t f) K = lax t f :=
  (cut_range h hf (J:=Set.univ) (fun i => iff_of_true (s ⟨i,rfl⟩) trivial)).trans (keep_univ _)


theorem lax_comp (t : FPT) (f : t.Wire → ι) (g : ι → κ) (z : Addr) :
    lax t (g ∘ f) z = (lax t f z).map (Graph.rename g) := by
  induction t generalizing z with
  | star => rfl
  | mark _ _ ih => exact ih f z
  | ax p q a =>
    simp only [lax, map_axOp]
    rfl
  | ident p q A =>
    change Leaf A → ι at f
    simp only [lax, map_axOp, rename_idPos, rename_idNeg]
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

lemma forced_range (h : FGood t) (hf : Function.Injective f) {u : Token ι}
    (a : u ∈ forced t f) : u.1 ∈ Set.range f := by
  induction t with
  | ax | ident | star => exact False.elim a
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
theorem lemmaK {i : (FPT.and x p q).Wire → ι} (h : FGood (.and x p q))
    (hi : Function.Injective i) (v : Valid (.and x p q) i S K)
    (a : At p (i ∘ Sum.inl) (0::x) A g) (b : At q (i ∘ Sum.inr) (1::x) B k) :
    (¬g.Active → ¬(keep K k).Active) ∧ (¬k.Active → ¬(keep K g).Active) := by
  have e := ((valid_and h hi a b).mp v).2.2
  have sub : ∀ {d : Graph ι}, (keep K d).Active → d.Active := by
    rintro d ⟨u,m⟩
    exact ⟨u,(keep_token.mp m).1⟩
  exact ⟨fun n m => n (sub (e.mpr m)), fun n m => n (sub (e.mp m))⟩

abbrev Accept (t : FPT) (f : t.Wire → ι) := Eligible t.concl (lax t f) (forced t f)

lemma accept_and {i : (FPT.and x p q).Wire → ι} (h : FGood (.and x p q))
    (hi : Function.Injective i) (v : Accept (.and x p q) i K) :
    Accept p (i ∘ Sum.inl) K ∧ Accept q (i ∘ Sum.inr) K := by
  obtain ⟨_,_,a⟩ := slot_of h.and.1.1 (i ∘ Sum.inl) h.1.2.2.1
  obtain ⟨_,_,b⟩ := slot_of h.and.2.1 (i ∘ Sum.inr) h.1.2.2.2.1
  have c := (valid_and h hi a b).mp v.1
  exact ⟨⟨valid_shrink c.1 (Set.empty_subset _),fun _ w => v.2 (.inl w)⟩,
    ⟨valid_shrink c.2.1 (Set.empty_subset _),fun _ w => v.2 (.inr w)⟩⟩

lemma accept_mix {i : (FPT.mix p q).Wire → ι} (h : FGood (.mix p q))
    (v : Accept (.mix p q) i K) :
    Accept p (i ∘ Sum.inl) K ∧ Accept q (i ∘ Sum.inr) K := by
  have c := (valid_mix h).mp v.1
  exact ⟨⟨c.1,fun _ w => v.2 (.inl w)⟩,⟨c.2,fun _ w => v.2 (.inr w)⟩⟩
