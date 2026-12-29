import ProofsWithoutSyntax.LKStarUnitDWHub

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

/-! ## Routing labelled occurrences through an inference -/

abbrev At (t : WPT) (f : t.Wire → ι) := Slot t.concl (lax t f)

lemma wk_slot (h : WGood (.wk x B t)) :
    At (.wk x B t) f z A g ↔ (z = x ∧ A = B ∧ g = empty) ∨ At t f z A g := by
  by_cases hz : z = x
  · subst z
    simp [At,Slot,WPT.concl,lax,addRoot,h.1.2,eq_comm]
  simp [At,Slot,WPT.concl,lax,addRoot,hz]

lemma mix_slot {i : (WPT.mix p q).Wire → ι} (h : WGood (.mix p q)) :
    At (.mix p q) i z A g ↔ At p (i ∘ Sum.inl) z A g ∨ At q (i ∘ Sum.inr) z A g := by
  rcases h.1.2.2 z with e | e
  · simp [At,Slot,WPT.concl,lax,mixOp,e,(lax_none h.1.1).mpr e]
  · simp [At,Slot,WPT.concl,lax,mixOp,e,(lax_none h.1.2.1).mpr e]

lemma and_main {i : (WPT.and x p q).Wire → ι}
    (a : At p (i ∘ Sum.inl) (0 :: x) A g) (b : At q (i ∘ Sum.inr) (1 :: x) B k) :
    At (.and x p q) i x (.conj A B) (fork true g k) := by
  simp [At,Slot,WPT.concl,lax,andSeq,andV,a.1,b.1,a.2,b.2]

lemma and_side {i : (WPT.and x p q).Wire → ι} (h : WGood (.and x p q)) (n : z ≠ x) :
    At (.and x p q) i z A g ↔ (At p (i ∘ Sum.inl) z A g ∧ z ≠ 0 :: x) ∨
      (At q (i ∘ Sum.inr) z A g ∧ z ≠ 1 :: x) := by
  obtain ⟨hp,hq,h0,h1,_,_,d⟩ := id h.1
  by_cases a : z = 0 :: x
  · subst z
    simp [At,Slot,WPT.concl,lax,(d _).resolve_left h0]
  by_cases b : z = 1 :: x
  · subst z
    simp [At,Slot,WPT.concl,lax,(d _).resolve_right h1]
  rcases d z with e | e
  · simp [At,Slot,WPT.concl,lax,andOp_of_ne _ _ _ n a b,a,b,e,(lax_none hp).mpr e]
  · simp [At,Slot,WPT.concl,lax,andOp_of_ne _ _ _ n a b,a,b,e,(lax_none hq).mpr e]

lemma un_side (n : z ≠ x) :
    At (.un r x t) f z A g ↔ At t f z A g ∧ z ∉ Inputs r x := by
  by_cases a : z ∈ Inputs r x
  · simp [At,Slot,WPT.concl,lax,unOp_input _ _ a,a]
  simp [At,Slot,WPT.concl,lax,unOp_of_ne _ _ n a,a]

lemma un_main (s : r.seq x t.concl = some A) (a : r.graph x (lax t f) = some g) :
    At (.un r x t) f x A g := by simp [At,Slot,lax,WPT.concl,s,a]

lemma input_slot (h : WGood (.un r x t)) (f : t.Wire → ι) (d : ℕ) (hd : d ∈ r.digits) :
    ∃ A g, At t f (d :: x) A g :=
  slot_of h.1.1 f (URule.input_ne_none h.1.2.1 (mem_inputs.mpr ⟨d,hd,rfl⟩))

lemma split_ctr (h : WGood (.un .ctr x t)) (f : t.Wire → ι) :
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

lemma shape_point (a : ℕ) (i : ι) (e : name i = some a) (b : Bool) :
    Typed name (.lit a b) (point i b) := by
  constructor
  · intro u t h
    have he : (u, t) = ((i, b), []) := Multiset.mem_singleton.mp h
    cases he
    cases b <;> exact ⟨(), rfl, by simp [unitLabel,e]; rfl⟩
  · exact Multiset.nodup_zero
  · intro u v e
    exact (Multiset.notMem_zero _ e).elim

lemma shape_truth (i : ι) (e : name i = none) :
    Typed name .top (point i false) := by
  constructor
  · intro u t h
    have he : (u, t) = ((i, false), []) := Multiset.mem_singleton.mp h
    cases he
    exact ⟨(), rfl, by simp [unitLabel,e]; rfl⟩
  · exact Multiset.nodup_zero
  · intro u v e'
    exact (Multiset.notMem_zero _ e').elim

lemma shape_or (hg : Typed name A g) (hk : Typed name B k)
    (nd : (fork false g k).support.Nodup) : Typed name (.disj A B) (fork false g k) :=
  ushape_fork false hg hk nd
lemma shape_and (hg : Typed name A g) (hk : Typed name B k)
    (nd : (fork true g k).support.Nodup) : Typed name (.conj A B) (fork true g k) :=
  ushape_fork true hg hk nd

theorem typed_lax (h : WGood t) (hf : Function.Injective f) (hn : ∀ w, name (f w) = t.atom w) :
    Each t.concl (lax t f) (fun _ => Typed name) := by
  induction t with
  | one p =>
    intro z A g e
    simp only [Slot,lax,WPT.concl,oneOp] at e
    split_ifs at e <;> simp at e
    obtain ⟨rfl,rfl⟩ := e
    exact shape_truth _ (hn ())
  | ax p q a =>
    intro z A g e
    simp only [Slot,lax,WPT.concl,axOp] at e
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
      exact shape_and (l a) (r b) (e.nodup h.1 hf)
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
        exact shape_or (l a) ushape_empty (e.nodup h.1 hf)
      | or₁ A =>
        obtain ⟨_,_,a⟩ := input_slot h f 1 (by simp [URule.digits])
        obtain ⟨rfl,rfl⟩ := e.unique (or1_slot A a)
        exact shape_or ushape_empty (l a) (e.nodup h.1 hf)
      | or₂ =>
        obtain ⟨_,_,a⟩ := input_slot h f 0 (by simp [URule.digits])
        obtain ⟨_,_,b⟩ := input_slot h f 1 (by simp [URule.digits])
        obtain ⟨rfl,rfl⟩ := e.unique (or2_slot a b)
        exact shape_or (l a) (l b) (e.nodup h.1 hf)
      | ctr =>
        obtain ⟨_,_,_,a,b,c⟩ := split_ctr h f
        obtain ⟨rfl,rfl⟩ := e.unique (ctr_slot a b c)
        exact (l a).merge (l b) (Multiset.disjoint_of_nodup_add
          (support_merge _ _ ▸ e.nodup h.1 hf))
    exact l ((un_side n).mp e).1

theorem typed_I (h : WGood t) : Each t.concl (Ilax t) (fun _ => Typed t.atom) :=
  typed_lax h Function.injective_id (fun _ => rfl)
