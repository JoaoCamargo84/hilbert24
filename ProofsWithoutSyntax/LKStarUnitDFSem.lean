import ProofsWithoutSyntax.LKStarUnitDF

/-! # Marked semantics of the full syntax

The hub is the greatest admissible set of wires avoiding forced tokens, as in
G5d. The drawing and the forced tokens are those of `LKStarUnitDF`. Contraction on a
disjunction merges the two typed graphs leaf by leaf, so `pass_merge` applies
unchanged. A compound identity contributes two typed slots.
-/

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
  | .one _ | .ax .. => inferInstanceAs (Fintype Unit)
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

def FPT.atom : (t : FPT) → t.Wire → Option ℕ
  | .one _, _ => none
  | .ax _ _ a, _ => some a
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
  | one p =>
    intro z A g e
    simp only [Slot,lax,FPT.concl,oneOp] at e
    split_ifs at e <;> simp at e
    obtain ⟨rfl,rfl⟩ := e
    exact shape_truth _ (hn ())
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
        obtain ⟨_,_,_,a,b⟩ := split_ctr h f
        obtain ⟨rfl,rfl⟩ := e.unique (ctr_slot a b)
        exact (l a).merge (l b) (Multiset.disjoint_of_nodup_add
          (support_merge _ _ ▸ nodup_slot e h.1 hf))
    exact l ((un_side n).mp e).1

theorem typed_I (h : FGood t) : Each t.concl (Ilax t) (fun _ => Typed t.atom) :=
  typed_lax h Function.injective_id (fun _ => rfl)

abbrev Valid (t : FPT) (f : t.Wire → ι) := Allowed t.concl (lax t f)
lemma typed_any (h : FGood t) (hf : Function.Injective f) :
    Each t.concl (lax t f) (fun _ => Typed (Function.extend f t.atom (fun _ => none))) :=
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
  let nm := Function.extend i (FPT.and x p q).atom (fun _ => none)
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
  | one p => simp only [lax, oneOp]; split <;> rfl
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
  | one | ax | ident | star => exact False.elim a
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

end PWS.LKStar.Units.Structural.Weak.Full
end

/-! # Lemma G‡ and isomorphism for the full syntax

A context acts on the drawing and the forced tokens of its hole through the
generic operations of `Marked.Trace`. The hub of a plugged tree depends only on
the evaluated hub of the hole. Contexts may contain contraction on any
formula and compound identities.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Weak.Full

open PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm
open PWS.LKStar.Units.Structural.Weak.Marked (Clear Eligible pool pool_valid pool_greatest harvest passing Trace
  keep_rename skew_rename_iff amalgamate injL injR)

variable {ι κ : Type}

open PWS.LKStar.Graph

variable {Γ Δ : ASeq} {N M : Drawing ι} {S : Set Addr} {K J : Set ι}
  {t p q : FPT} {x y z : Addr} {A B : Formula} {r : URule} {f : t.Wire → ι}
  {g k : Graph ι} {name : ι → Option ℕ}

def raw (p : FPT) (f : p.Wire → ι) : Trace ι := ⟨lax p f, forced p f⟩
def tidy (p : FPT) (f : p.Wire → ι) : Trace ι := ⟨sem p f, ∅⟩

lemma raw_cap (h : FGood t) (hf : Function.Injective f) (s : Set.range f ⊆ J) :
    (raw t f).cap J = raw t f := by
  simp only [raw,Trace.cap,cut_self h hf s,Trace.mk.injEq,true_and]
  ext u
  exact ⟨And.left,fun m => ⟨m,s (forced_range h hf m)⟩⟩

def Trim (p : FPT) (f : p.Wire → ι) (X : Trace ι) : Prop :=
  ∃ J : Set ι, (Set.range f)ᶜ ⊆ J ∧ X = (raw p f).cap J ∧ (∀ K, Accept p f K → K ⊆ J)

lemma trim_tidy (h : FGood t) (hf : Function.Injective f) : Trim t f (tidy t f) := by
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

def Context.fill (p : FPT) (B : (p.Wire → ι) → Trace ι) :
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

theorem Context.fill_raw (C : Context) (p : FPT) (f : (C.plug p).Wire → ι) :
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

lemma Context.fill_tidy (h : FGood (C.plug p)) (hi : Function.Injective i) :
    Trim (C.plug p) i (C.fill p (tidy p) i) := by
  induction C with
  | hole => exact trim_tidy h hi
  | wk x A C ih =>
    exact (ih h.wk hi).up (fun X => X.wk x) (Set.Subset.refl _)
      (fun _ v => ⟨(valid_wk h).mp v.1,v.2⟩) (fun J _ => Marked.Trace.cap_wk (raw (C.plug p) i) (x:=x) J)
  | mark x C ih =>
    exact (ih h.mark hi).up (fun X => X.mark x) (Set.Subset.refl _)
      (fun _ v => ⟨v.1,fun _ a => v.2 (.inl a)⟩) (fun J _ => Marked.Trace.cap_mark (raw (C.plug p) i) (x:=x) J)
  | un r x C ih =>
    exact (ih h.un hi).up (fun X => X.un r x) (Set.Subset.refl _)
      (fun _ v => ⟨valid_shrink ((valid_un h hi).mp v.1) (Set.empty_subset _),v.2⟩)
      (fun J _ => Marked.Trace.cap_un (raw (C.plug p) i) (x:=x) (r:=r) J)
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
    exact (Marked.Trace.cap_pair (raw (C.plug p) (i ∘ Sum.inl)) (raw q (i ∘ Sum.inr)) (x:=x) J).trans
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
    exact (Marked.Trace.cap_pair (raw q (i ∘ Sum.inl)) (raw (C.plug p) (i ∘ Sum.inr)) (x:=x) J).trans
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
    exact (Marked.Trace.cap_mix (raw (C.plug p) (i ∘ Sum.inl)) (raw q (i ∘ Sum.inr)) J).trans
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
    exact (Marked.Trace.cap_mix (raw q (i ∘ Sum.inl)) (raw (C.plug p) (i ∘ Sum.inr)) J).trans
      (congrArg (fun Y => Y.mix ((raw (C.plug p) (i ∘ Sum.inr)).cap J)) e)

/-- Lemma G‡. The outer hub sees only the marks of the context when its
hole has already been evaluated. -/
theorem lemmaG (h : FGood (C.plug p)) (hi : Function.Injective i) :
    sem (C.plug p) i = (C.fill p (tidy p) i).read (C.plug p).concl := by
  obtain ⟨J,_,e,a⟩ := Context.fill_tidy h hi
  rw [e]
  exact ((raw (C.plug p) i).read_cap a).symm
variable {j : ι → κ}

lemma forced_comp (t : FPT) (f : t.Wire → ι) (j : ι → κ) :
    forced t (j ∘ f) = Prod.map j id '' forced t f := by
  induction t with
  | star | one | ax | ident => simp [forced]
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

theorem sem_comp (t : FPT) (f : t.Wire → ι) (hj : Function.Injective j) (z : Addr) :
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
def Iso (p q : FPT) : Prop := ∃ (ι : Type) (l : p.Wire → ι) (j : q.Wire → ι),
  Function.Injective l ∧ Function.Injective j ∧ sem p l = sem q j

lemma Iso.refl (p : FPT) : Iso p p := ⟨_,id,id,Function.injective_id,Function.injective_id,rfl⟩
lemma Iso.symm (h : Iso p q) : Iso q p := by
  obtain ⟨ι,l,j,a,b,e⟩ := h
  exact ⟨ι,j,l,b,a,e.symm⟩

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
  induction C <;> simp [Context.plug,FPT.concl, *]

lemma plug_wf (C : Context) (c : p.concl = q.concl) (w : p.WF ↔ q.WF) :
    (C.plug p).WF ↔ (C.plug q).WF := by
  induction C <;> simp only [Context.plug,FPT.WF,plug_concl _ c, *]

lemma plug_good (C : Context) (c : p.concl = q.concl) (w : p.WF ↔ q.WF) :
    FGood (C.plug p) ↔ FGood (C.plug q) := by
  simp only [FGood,plug_wf C c w,plug_concl C c]

lemma layer {C : Context} (c : p.concl = q.concl) (hp : FGood (C.plug p)) (hq : FGood (C.plug q))
    {l : (C.plug p).Wire → ι} {j : (C.plug q).Wire → ι}
    (hl : Function.Injective l) (hj : Function.Injective j)
    (e : C.fill p (tidy p) l = C.fill q (tidy q) j) : Iso (C.plug p) (C.plug q) := by
  refine ⟨_,l,j,hl,hj,?_⟩
  rw [lemmaG hp hl,lemmaG hq hj,e,plug_concl C c]

lemma tidy_eq {l : p.Wire → ι} {j : q.Wire → ι} (e : sem p l = sem q j) : tidy p l = tidy q j :=
  congrArg (fun N => Trace.mk N ∅) e

theorem Iso.context (C : Context) (c : p.concl = q.concl) (a : Iso p q)
    (hp : FGood (C.plug p)) (hq : FGood (C.plug q)) : Iso (C.plug p) (C.plug q) := by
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

end PWS.LKStar.Units.Structural.Weak.Full
end

/-! # Typed traces and readdressing for the full syntax

`URule.fink` is `URule.ink` with the full contraction typing. A compound
identity paints its two typed η-graphs. These projections are exactly the
conclusion and the lax drawing, so the forest identities of G4 apply.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Weak.Full

open PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm

variable {ι κ : Type}

open PWS.LKStar.Graph

variable {Γ Δ : ASeq} {N M : Drawing ι} {S : Set Addr} {K J : Set ι}
  {t p q : FPT} {x y z : Addr} {A B : Formula} {r : URule} {f : t.Wire → ι}
  {g k : Graph ι} {name : ι → Option ℕ}

def fsumInk (v w : Ink ι) : Option (Ink ι) :=
  if w.1 = v.1 then some (v.1,merge v.2 w.2) else none

def _root_.PWS.LKStar.Units.Structural.Perm.URule.fink (x : Addr) (N : Addr → Option (Ink ι)) :
    URule → Option (Ink ι)
  | .or₀ B => (N (0 :: x)).map (fun v => (disj v.1 B, fork false v.2 empty))
  | .or₁ A => (N (1 :: x)).map (fun v => (disj A v.1, fork false empty v.2))
  | .or₂ => match N (0 :: x), N (1 :: x) with
    | some v, some w => some (disj v.1 w.1, fork false v.2 w.2)
    | _, _ => none
  | .ctr => match N (2 :: x), N (3 :: x) with
    | some v, some w => fsumInk v w
    | _, _ => none

lemma fst_fsumInk (v w : Ink ι) :
    (fsumInk v w).map Prod.fst = if w.1 = v.1 then some v.1 else none := by
  unfold fsumInk; split <;> rfl

lemma fst_fink (r : URule) (x : Addr) (N : Addr → Option (Ink ι)) :
    (r.fink x N).map Prod.fst = r.fseq x (fun z => (N z).map Prod.fst) := by
  cases r with
  | or₀ B => simp [URule.fink, URule.fseq, Option.map_map, Function.comp_def]
  | or₁ A => simp [URule.fink, URule.fseq, Option.map_map, Function.comp_def]
  | or₂ =>
    simp only [URule.fink, URule.fseq]
    cases N (0 :: x) <;> cases N (1 :: x) <;> rfl
  | ctr =>
    simp only [URule.fink, URule.fseq]
    cases N (2 :: x) <;> cases N (3 :: x) <;> simp [fst_fsumInk]

lemma _root_.PWS.LKStar.Units.Structural.Perm.URule.fink_congr (r : URule) {x : Addr}
    {N N' : Addr → Option (Ink ι)}
    (h : ∀ d ∈ r.digits, N (d :: x) = N' (d :: x)) : r.fink x N = r.fink x N' := by
  cases r <;> simp only [URule.digits, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at h <;> simp only [URule.fink, h]

lemma _root_.PWS.LKStar.Units.Structural.Perm.URule.fink_shift {ι : Type} (r : URule) {x x' : Addr}
    {N N' : Addr → Option (Ink ι)}
    (h : ∀ d ∈ r.digits, N' (d :: x') = N (d :: x)) : r.fink x' N' = r.fink x N := by
  cases r <;> simp only [URule.digits, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at h <;> simp only [URule.fink, h]

lemma snd_fink (r : URule) (x : Addr) (N : Addr → Option (Ink ι))
    (e : r.fink x N ≠ none) :
    (r.fink x N).map Prod.snd = r.graph x (fun z => (N z).map Prod.snd) := by
  cases r with
  | or₀ B => cases k : N (0::x) <;> simp [URule.fink,URule.graph,k]
  | or₁ A => cases k : N (1::x) <;> simp [URule.fink,URule.graph,k]
  | or₂ =>
    cases l : N (0::x) <;> cases k : N (1::x) <;> simp [URule.fink,URule.graph,k,l]
  | ctr =>
    cases l : N (2::x) <;> cases k : N (3::x) <;> simp [URule.fink,URule.graph,k,l] at e ⊢
    unfold fsumInk at e ⊢
    split <;> simp_all

lemma fun_shift_gen {ι : Type} (σ : Addr ≃ Addr) (r : URule) (x : Addr)
    (N : Addr → Option (Ink ι)) (hx : ∀ d, σ (d :: x) = d :: σ x) :
    unOp r (σ x) (r.fink (σ x) (fun w => N (σ.symm w))) (fun w => N (σ.symm w)) =
      fun w => unOp r x (r.fink x N) N (σ.symm w) := by
  rw [r.fink_shift (x := x) (N := N) (fun d _ => by rw [← hx d, Equiv.symm_apply_apply])]
  exact unOp_shift σ r x _ _ hx

def fctrInk (a b : Option (Ink ι)) : Option (Ink ι) :=
  match a, b with
  | some v, some w => fsumInk v w
  | _, _ => none

lemma fink_ctr (x : Addr) (N : Addr → Option (Ink ι)) :
    URule.ctr.fink x N = fctrInk (N (2 :: x)) (N (3 :: x)) := rfl

@[simp] lemma fctrInk_none_left (b : Option (Ink ι)) : fctrInk none b = none := rfl

@[simp] lemma fctrInk_none_right (a : Option (Ink ι)) : fctrInk a none = none := by
  cases a <;> rfl

lemma fctrInk_comm (a b : Option (Ink ι)) : fctrInk a b = fctrInk b a := by
  rcases a with _|⟨A,g⟩ <;> rcases b with _|⟨B,k⟩ <;> try rfl
  by_cases n : B = A
  · subst B
    simp [fctrInk,fsumInk,merge,add_comm]
  simp [fctrInk,fsumInk,n,Ne.symm n]

lemma fctrInk_assoc (a b c : Option (Ink ι)) :
    fctrInk (fctrInk a b) c = fctrInk a (fctrInk b c) := by
  rcases a with _|⟨A,g⟩
  · simp
  rcases b with _|⟨B,k⟩
  · simp
  rcases c with _|⟨C,m⟩
  · simp
  by_cases n : B = A
  · subst B
    by_cases e : C = A
    · subst C
      simp [fctrInk,fsumInk,merge,add_assoc]
    simp [fctrInk,fsumInk,e]
  by_cases e : C = B
  · subst C
    simp [fctrInk,fsumInk,n]
  simp [fctrInk,fsumInk,n,e]

def paint : (t : FPT) → (t.Wire → ι) → Addr → Option (Ink ι)
  | .one p, f => oneOp p (top, point (f ()) false)
  | .ax p q a, f => axOp p q (lit a false,point (f ()) false) (lit a true,point (f ()) true)
  | .ident p q A, f => axOp p q (A, idPos A f) (A.dual, idNeg A f)
  | .un r x t, f => unOp r x (r.fink x (paint t f)) (paint t f)
  | .and x p q, f => andOp x (inkAnd x (paint p (f ∘ Sum.inl)) (paint q (f ∘ Sum.inr)))
      (paint p (f ∘ Sum.inl)) (paint q (f ∘ Sum.inr))
  | .mix p q, f => mixOp (paint p (f ∘ Sum.inl)) (paint q (f ∘ Sum.inr))
  | .wk x A t, f => addRoot x (A,empty) (paint t f)
  | .star,_ => fun _ => none
  | .mark _ t,f => paint t f

theorem fst_paint (t : FPT) (f : t.Wire → ι) (z : Addr) :
    (paint t f z).map Prod.fst = t.concl z := by
  induction t generalizing z with
  | star => rfl
  | mark _ _ ih => exact ih f z
  | one p => simp only [paint, FPT.concl, oneOp]; split <;> rfl
  | ax p q a => simp only [paint, FPT.concl, map_axOp]
  | ident p q A => simp only [paint, FPT.concl, map_axOp]
  | un r x t ih =>
    have h : (fun z => (paint t f z).map Prod.fst) = t.concl := funext (ih f)
    simp only [paint, FPT.concl, map_unOp, fst_fink, h]
  | and x t₁ t₂ ih₁ ih₂ =>
    simp only [paint, FPT.concl, map_andOp, fst_inkAnd, ih₁, ih₂]
  | mix t₁ t₂ ih₁ ih₂ =>
    simp only [paint, FPT.concl, map_mixOp, ih₁, ih₂]
  | wk x A t ih =>
    by_cases e : z = x
    · simp [paint,FPT.concl,addRoot,e]
    simp only [paint,FPT.concl,addRoot,ite_eq_right e]
    exact ih f z

lemma paint_eq_none {t : FPT} {f : t.Wire → ι} {z : Addr} :
    paint t f z = none ↔ t.concl z = none := by
  rw [← fst_paint t f z, Option.map_eq_none_iff]

def PaintEq (t t' : FPT) : Prop :=
  ∃ e : t.Wire ≃ t'.Wire, (∀ (ι : Type) (f : t'.Wire → ι), paint t' f = paint t (f ∘ e)) ∧
    ∀ (ι : Type) (f : t'.Wire → ι), forced t' f = forced t (f ∘ e)

lemma paint_congr {ι : Type} {t : FPT} {f g : t.Wire → ι} (h : ∀ w, f w = g w) :
    paint t f = paint t g := by
  rw [funext h]

theorem snd_paint (h : t.WF) (f : t.Wire → ι) (z : Addr) :
    (paint t f z).map Prod.snd = lax t f z := by
  induction t generalizing z with
  | one p => simp only [paint, lax, oneOp]; split <;> rfl
  | ax p q n => simp only [paint,lax,map_axOp]
  | ident p q A => simp only [paint,lax,map_axOp]
  | wk x A t ih =>
    by_cases e : z = x
    · simp [paint,lax,addRoot,e]
    simp only [paint,lax,addRoot,ite_eq_right e]
    exact ih h.1 f z
  | un r x t ih =>
    change t.Wire → ι at f
    have eq : (fun z => (paint t f z).map Prod.snd) = lax t f := funext (ih h.1 f)
    have m : r.fink x (paint t f) ≠ none := by
      intro n
      have e := fst_fink r x (paint t f)
      simp only [fst_paint,n,Option.map_none] at e
      exact h.2.1 e.symm
    simp only [paint,lax,map_unOp,snd_fink _ _ _ m,eq]
  | and x p q l r =>
    simp only [paint,lax,map_andOp,snd_inkAnd,l h.1,r h.2.1]
  | mix p q l r => simp only [paint,lax,map_mixOp,l h.1,r h.2.1]
  | star => rfl
  | mark _ _ ih => exact ih h.1 f z

def FPT.readdress (σ : Addr → Addr) : FPT → FPT
  | .one p => .one (σ p)
  | .ax p q a => .ax (σ p) (σ q) a
  | .ident p q A => .ident (σ p) (σ q) A
  | .un r x t => .un r (σ x) (t.readdress σ)
  | .and x t₁ t₂ => .and (σ x) (t₁.readdress σ) (t₂.readdress σ)
  | .mix t₁ t₂ => .mix (t₁.readdress σ) (t₂.readdress σ)
  | .wk x A t => .wk (σ x) A (t.readdress σ)
  | .star => .star
  | .mark x t => .mark (σ x) (t.readdress σ)

/-- Readdressing keeps the wires. -/
def FPT.readdressWire (σ : Addr → Addr) : (t : FPT) → (t.readdress σ).Wire ≃ t.Wire
  | .one _ | .ax _ _ _ => Equiv.refl Unit
  | .ident _ _ A => Equiv.refl (Leaf A)
  | .un _ _ t => FPT.readdressWire σ t
  | .and _ t₁ t₂ => Equiv.sumCongr (FPT.readdressWire σ t₁) (FPT.readdressWire σ t₂)
  | .mix t₁ t₂ => Equiv.sumCongr (FPT.readdressWire σ t₁) (FPT.readdressWire σ t₂)
  | .wk _ _ t => FPT.readdressWire σ t
  | .star => Equiv.refl Empty
  | .mark _ t => FPT.readdressWire σ t

theorem paint_readdress {ι : Type} (σ : Addr ≃ Addr) (t : FPT)
    (hσ : ∀ y, t.Principals y → ∀ d, σ (d :: y) = d :: σ y)
    (f : (t.readdress σ).Wire → ι) :
    paint (t.readdress σ) f =
      fun w => paint t (f ∘ (FPT.readdressWire σ t).symm) (σ.symm w) := by
  induction t with
  | star => rfl
  | mark _ _ ih => exact ih hσ f
  | one p =>
    funext w
    simp only [FPT.readdress, paint, oneOp, Equiv.symm_apply_eq]
    split <;> rfl
  | ax p q a =>
    simp only [FPT.readdress, paint]
    exact axOp_shift σ p q _ _
  | ident p q A =>
    simp only [FPT.readdress, paint]
    exact axOp_shift σ p q _ _
  | un r x t ih =>
    have e := ih (fun y hy => hσ y (.inr hy)) f
    exact (congrArg (fun M => unOp r (σ x) (r.fink (σ x) M) M) e).trans
      (fun_shift_gen σ r x _ (hσ x (.inl rfl)))
  | and x t₁ t₂ ih₁ ih₂ =>
    have e₁ := ih₁ (fun y hy => hσ y (.inr (.inl hy))) (f ∘ Sum.inl)
    have e₂ := ih₂ (fun y hy => hσ y (.inr (.inr hy))) (f ∘ Sum.inr)
    exact (congrArg₂ (fun M₁ M₂ => andOp (σ x) (inkAnd (σ x) M₁ M₂) M₁ M₂) e₁ e₂).trans
      (and_shift_gen σ x _ _ (hσ x (.inl rfl)))
  | mix t₁ t₂ ih₁ ih₂ =>
    have e₁ := ih₁ (fun y hy => hσ y (.inl hy)) (f ∘ Sum.inl)
    have e₂ := ih₂ (fun y hy => hσ y (.inr hy)) (f ∘ Sum.inr)
    exact congrArg₂ (fun M₁ M₂ => mixOp M₁ M₂) e₁ e₂
  | wk x A t ih =>
    have e := ih hσ f
    refine (congrArg (addRoot (σ x) (A,empty)) e).trans ?_
    funext z
    simp only [addRoot,← Equiv.symm_apply_eq]
    rfl

lemma concl_readdress (σ : Addr ≃ Addr) (t : FPT)
    (hσ : ∀ y, t.Principals y → ∀ d, σ (d :: y) = d :: σ y) (w : Addr) :
    (t.readdress σ).concl w = t.concl (σ.symm w) := by
  rw [← fst_paint (t.readdress σ) (fun _ => ()) w, paint_readdress σ t hσ,
    fst_paint]
lemma wf_readdress (σ : Addr ≃ Addr) (t : FPT)
    (hσ : ∀ y, t.Principals y → ∀ d, σ (d :: y) = d :: σ y) :
    (t.readdress σ).WF ↔ t.WF := by
  induction t with
  | one p => rfl
  | ax p q a => exact σ.injective.ne_iff
  | ident p q A => exact and_congr_right fun _ => σ.injective.ne_iff
  | un r x t ih =>
    have hx' : ∀ d, σ.symm (d :: σ x) = d :: x := fun d => by
      rw [← hσ x (.inl rfl) d, Equiv.symm_apply_apply]
    have hc := funext (concl_readdress σ t (fun y hy => hσ y (.inr hy)))
    simp only [FPT.readdress, FPT.WF, ih (fun y hy => hσ y (.inr hy)), hc, Equiv.symm_apply_apply]
    rw [r.fseq_shift (x := x) (Γ := t.concl) (fun d _ => by simp only [hx'])]
  | and x t₁ t₂ ih₁ ih₂ =>
    have hx' : ∀ d, σ.symm (d :: σ x) = d :: x := fun d => by
      rw [← hσ x (.inl rfl) d, Equiv.symm_apply_apply]
    have hc₁ := funext (concl_readdress σ t₁ (fun y hy => hσ y (.inr (.inl hy))))
    have hc₂ := funext (concl_readdress σ t₂ (fun y hy => hσ y (.inr (.inr hy))))
    simp only [FPT.readdress, FPT.WF, ih₁ (fun y hy => hσ y (.inr (.inl hy))),
      ih₂ (fun y hy => hσ y (.inr (.inr hy))), hc₁, hc₂, hx', Equiv.symm_apply_apply, disj_shift]
  | mix t₁ t₂ ih₁ ih₂ =>
    have hc₁ := funext (concl_readdress σ t₁ (fun y hy => hσ y (.inl hy)))
    have hc₂ := funext (concl_readdress σ t₂ (fun y hy => hσ y (.inr hy)))
    simp only [FPT.readdress, FPT.WF, ih₁ (fun y hy => hσ y (.inl hy)),
      ih₂ (fun y hy => hσ y (.inr hy)), hc₁, hc₂, disj_shift]
  | wk x A t ih =>
    simp only [FPT.readdress,FPT.WF,ih hσ,concl_readdress σ t hσ,Equiv.symm_apply_apply]
  | star => rfl
  | mark _ t ih => simp only [FPT.readdress,FPT.WF,ih hσ,concl_readdress σ t hσ,Equiv.symm_apply_apply]

lemma PaintEq.concl {t' : FPT} (h : PaintEq t t') : t'.concl = t.concl := by
  obtain ⟨e, he, _⟩ := h
  funext z
  rw [← fst_paint t' id z, he, fst_paint]

lemma PaintEq.iso (h : PaintEq p q) (hp : p.WF) (hq : q.WF) : Iso p q := by
  have c := h.concl
  obtain ⟨e,l,d⟩ := h
  refine (iso_id c e e.injective ?_ (d _ id)).symm
  funext z
  rw [← snd_paint hq,← snd_paint hp,l]
  rfl

lemma lax_readdress (σ : Addr ≃ Addr) (t : FPT) (hw : t.WF)
    (hσ : ∀ y, t.Principals y → ∀ d, σ (d :: y) = d :: σ y)
    (f : (t.readdress σ).Wire → ι) (z : Addr) :
    lax (t.readdress σ) f z = lax t (f ∘ (FPT.readdressWire σ t).symm) (σ.symm z) := by
  rw [← snd_paint ((wf_readdress σ t hσ).mpr hw),paint_readdress σ t hσ,snd_paint hw]

theorem forced_readdress (σ : Addr ≃ Addr) (t : FPT) (hw : t.WF)
    (hσ : ∀ y, t.Principals y → ∀ d, σ (d :: y) = d :: σ y)
    (f : (t.readdress σ).Wire → ι) :
    forced (t.readdress σ) f = forced t (f ∘ (FPT.readdressWire σ t).symm) := by
  induction t with
  | star | one | ax | ident => rfl
  | un _ _ _ ih => exact ih hw.1 (fun y m => hσ y (.inr m)) f
  | wk _ _ _ ih => exact ih hw.1 hσ f
  | mix _ _ l r =>
    exact congrArg₂ (· ∪ ·) (l hw.1 (fun y m => hσ y (.inl m)) (f ∘ Sum.inl))
      (r hw.2.1 (fun y m => hσ y (.inr m)) (f ∘ Sum.inr))
  | and _ _ _ l r =>
    exact congrArg₂ (· ∪ ·)
      (l hw.1 (fun y m => hσ y (.inr (.inl m))) (f ∘ Sum.inl))
      (r hw.2.1 (fun y m => hσ y (.inr (.inr m))) (f ∘ Sum.inr))
  | mark x p ih =>
    change (p.readdress σ).Wire → ι at f
    refine congrArg₂ (· ∪ ·) (ih hw.1 hσ f) ?_
    change {u | u ∈ endsAt (lax (p.readdress σ) f) (σ x)} =
      {u | u ∈ endsAt (lax p (f ∘ (FPT.readdressWire σ p).symm)) x}
    simp only [endsAt,lax_readdress σ p hw.1 hσ,Equiv.symm_apply_apply]

end PWS.LKStar.Units.Structural.Weak.Full
end
