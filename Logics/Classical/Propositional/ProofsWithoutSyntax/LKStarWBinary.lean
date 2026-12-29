import ProofsWithoutSyntax.LKStarWExcise

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm

variable {ι κ : Type}

open PWS.LKStar.Graph

variable {Γ Δ : ASeq} {N M : Drawing ι} {S : Set Addr} {K J : Set ι}
  {t p q : WPT} {x y z : Addr} {A B : Formula} {r : URule} {f : t.Wire → ι}
  {g k : Graph ι} {name : ι → ℕ}

/-! Joining labelled fragments. The disjoint images of the injections
let us check closure and maximality separately on the two premises. -/

variable {a b c : Part ι} {L R : Set Addr} {i : p.Wire ⊕ q.Wire → ι}

structure Joined (a b c : Part ι) (D : Addr → Prop) : Prop where
  ok : c.OK
  wires : c.wires = a.wires ∪ b.wires
  side : ∀ z, D z → c.concl z = (a.concl z).or (b.concl z) ∧ c.draw z = (a.draw z).or (b.draw z)

lemma sum_inj {α β : Type} {l : α → ι} {r : β → ι} (hl : Function.Injective l)
    (hr : Function.Injective r) (d : Disjoint (Set.range l) (Set.range r)) :
    Function.Injective (Sum.elim l r) := by
  rintro (x|x) (y|y) e
  · exact congrArg Sum.inl (hl e)
  · exact (Set.disjoint_left.mp d ⟨x,rfl⟩ ⟨y,e.symm⟩).elim
  · exact (Set.disjoint_left.mp d ⟨y,e.symm⟩ ⟨x,rfl⟩).elim
  exact congrArg Sum.inr (hr e)

lemma sum_range {α β : Type} (l : α → ι) (r : β → ι) :
    Set.range (Sum.elim l r) = Set.range l ∪ Set.range r := by
  ext w
  constructor
  · rintro ⟨x|x,rfl⟩
    · exact .inl ⟨_,rfl⟩
    exact .inr ⟨_,rfl⟩
  rintro (⟨x,rfl⟩|⟨x,rfl⟩)
  · exact ⟨.inl x,rfl⟩
  exact ⟨.inr x,rfl⟩

lemma joined_mix (ha : a.OK) (hb : b.OK) (d : Disj a.concl b.concl)
    (w : Disjoint a.wires b.wires) : Joined a b (a.join b) (fun _ => True) := by
  cases a with
  | zero =>
    refine ⟨hb,by simp [Part.join,Part.wires],?_⟩
    intro z _
    simp [Part.join,Part.concl,Part.draw]
  | tree u j =>
    cases b with
    | zero =>
      refine ⟨ha,by simp [Part.join,Part.wires],?_⟩
      intro z _
      simp [Part.join,Part.concl,Part.draw]
    | tree v k =>
      exact ⟨⟨⟨ha.1,hb.1,d⟩,sum_inj ha.2 hb.2 w⟩,sum_range j k,fun _ _ => ⟨rfl,rfl⟩⟩

def Remote (x z : Addr) := z ≠ x ∧ z ≠ 0::x ∧ z ≠ 1::x

lemma joined_pair (ha : a.OK) (hb : b.OK) (d : Disj a.concl b.concl)
    (w : Disjoint a.wires b.wires) (m : a.concl x = none) (n : b.concl x = none)
    (e : Slot a.concl a.draw (0::x) A g) (l : Slot b.concl b.draw (1::x) B k) :
    Joined a b (a.pair x b) (Remote x) ∧
    Slot (a.pair x b).concl (a.pair x b).draw x (.conj A B) (fork true g k) ∧
    (a.pair x b).concl (0::x) = none ∧ (a.pair x b).concl (1::x) = none := by
  cases a with
  | zero => exact (e.live rfl).elim
  | tree u j =>
    cases b with
    | zero => exact (l.live rfl).elim
    | tree v i =>
      refine ⟨⟨⟨⟨ha.1,hb.1,e.live,l.live,m,n,d⟩,sum_inj ha.2 hb.2 w⟩,
        sum_range j i,?_⟩,?_,by simp [Part.pair,Part.concl,PT.concl],by simp [Part.pair,Part.concl,PT.concl]⟩
      · rintro z ⟨p,q,r⟩
        exact ⟨andOp_of_ne _ _ _ p q r,andOp_of_ne _ _ _ p q r⟩
      simp only [Part.concl,Part.draw,Slot] at e l
      constructor
      · simp [Part.concl,Part.pair,PT.concl,andSeq,andV,e.1,l.1]
      · change andOp x (andV (fork true) x (Perm.direct u j) (Perm.direct v i))
          (Perm.direct u j) (Perm.direct v i) x = some (fork true g k)
        simp [andV,e.2,l.2]

structure Twin (p q : WPT) (i : p.Wire ⊕ q.Wire → ι) (L R : Set Addr) (a b : Part ι) : Prop where
  hp : WGood p
  hq : WGood q
  inj : Function.Injective i
  d : Disj p.concl q.concl
  l : Result p (i ∘ Sum.inl) L a
  r : Result q (i ∘ Sum.inr) R b

namespace Twin

variable {D : Addr → Prop} (h : Twin p q i L R a b)
include h

lemma disj : Disj a.concl b.concl :=
  fun z => (h.d z).imp (h.l.absent z) (h.r.absent z)

lemma sep : Disjoint a.wires b.wires := by
  apply Set.disjoint_left.mpr
  intro w hw he
  obtain ⟨u,rfl⟩ := h.l.sub hw
  obtain ⟨v,e⟩ := h.r.sub he
  cases h.inj e

lemma mix : Joined a b (a.join b) (fun _ => True) := joined_mix h.l.ok h.r.ok h.disj h.sep

lemma sub (e : c.wires = a.wires ∪ b.wires) : c.wires ⊆ Set.range i := by
  rw [e]
  rintro w (m|m)
  · obtain ⟨u,rfl⟩ := h.l.sub m; exact ⟨.inl u,rfl⟩
  obtain ⟨v,rfl⟩ := h.r.sub m; exact ⟨.inr v,rfl⟩

lemma left (e : c.wires = a.wires ∪ b.wires) (u : p.Wire) :
    i (.inl u) ∈ c.wires ↔ i (.inl u) ∈ a.wires := by
  rw [e]
  refine or_iff_left ?_
  intro m
  obtain ⟨_,l⟩ := h.r.sub m
  cases h.inj l

lemma right (e : c.wires = a.wires ∪ b.wires) (v : q.Wire) :
    i (.inr v) ∈ c.wires ↔ i (.inr v) ∈ b.wires := by
  rw [e]
  refine or_iff_right ?_
  intro m
  obtain ⟨_,l⟩ := h.l.sub m
  cases h.inj l

lemma kl (e : c.wires = a.wires ∪ b.wires) (u : At p (i ∘ Sum.inl) z A g) :
    keep c.wires g = keep a.wires g :=
  keep_of_range h.hp (h.inj.comp Sum.inl_injective) (h.left e) u

lemma kr (e : c.wires = a.wires ∪ b.wires) (u : At q (i ∘ Sum.inr) z A g) :
    keep c.wires g = keep b.wires g :=
  keep_of_range h.hq (h.inj.comp Sum.inr_injective) (h.right e) u

lemma vl (e : c.wires = a.wires ∪ b.wires) : Valid p (i ∘ Sum.inl) L c.wires :=
  valid_congr h.hp (h.inj.comp Sum.inl_injective) (fun w => (h.left e w).symm) h.l.valid

lemma vr (e : c.wires = a.wires ∪ b.wires) : Valid q (i ∘ Sum.inr) R c.wires :=
  valid_congr h.hq (h.inj.comp Sum.inr_injective) (fun w => (h.right e w).symm) h.r.valid

lemma greatest (e : c.wires = a.wires ∪ b.wires) (l : Valid p (i ∘ Sum.inl) L K)
    (r : Valid q (i ∘ Sum.inr) R K) (w) : i w ∈ K → i w ∈ c.wires := by
  cases w with
  | inl u => exact fun m => (h.left e u).mpr (h.l.max K l u m)
  | inr v => exact fun m => (h.right e v).mpr (h.r.max K r v m)

lemma absent (m : Joined a b c D) (y : D z) (l : p.concl z = none) (r : q.concl z = none) :
    c.concl z = none := by
  rw [(m.side z y).1,h.l.absent _ l,h.r.absent _ r]; rfl

lemma side (m : Joined a b c D) (y : D z)
    (v : At p (i ∘ Sum.inl) z A g ∨ At q (i ∘ Sum.inr) z A g) :
    c.Shows z A (keep c.wires g) := by
  obtain ⟨d,w⟩ := m.side z y
  rcases v with e|e
  · have n := h.r.absent z ((h.d z).resolve_left e.live)
    rw [h.kl m.wires e]
    exact (h.l.shows e).transfer (by rw [d,n]; simp) (by rw [w,h.r.ok.none.mpr n]; simp)
  have n := h.l.absent z ((h.d z).resolve_right e.live)
  rw [h.kr m.wires e]
  exact (h.r.shows e).transfer (by rw [d,n]; rfl) (by rw [w,h.l.ok.none.mpr n]; rfl)

lemma finish_and (w : WGood (.and x p q)) (m : Joined a b c (Remote x))
    (e : At p (i ∘ Sum.inl) (0::x) A g) (u : At q (i ∘ Sum.inr) (1::x) B k)
    (l : c.concl (0::x) = none) (r : c.concl (1::x) = none)
    (v : Valid (.and x p q) i S c.wires)
    (d : ∀ J, Valid (.and x p q) i S J →
      Valid p (i ∘ Sum.inl) L J ∧ Valid q (i ∘ Sum.inr) R J)
    (s : c.Shows x (.conj A B) (fork true (keep a.wires g) (keep b.wires k))) :
    Result (.and x p q) i S c := by
  refine ⟨m.ok,h.sub m.wires,v,fun J n => h.greatest m.wires (d J n).1 (d J n).2,?_,?_⟩
  · intro z n
    have ne : z ≠ x := by rintro rfl; exact w.and_self n
    by_cases j : z = 0 :: x
    · subst z; exact l
    by_cases y : z = 1 :: x
    · subst z; exact r
    simp only [WPT.concl,andOp_of_ne _ _ _ ne j y,Option.or_eq_none_iff] at n
    exact h.absent m ⟨ne,j,y⟩ n.1 n.2
  intro z C o t
  by_cases n : z = x
  · subst z
    obtain ⟨rfl,rfl⟩ := t.unique (and_main (i:=i) e u)
    rw [keep_fork,h.kl m.wires e,h.kr m.wires u]
    exact s
  have t₀ : z ≠ 0::x := by rintro rfl; exact t.live (w.child_none w.and_self 0)
  have t₁ : z ≠ 1::x := by rintro rfl; exact t.live (w.child_none w.and_self 1)
  exact h.side m ⟨n,t₀,t₁⟩ (((and_side w n).mp t).imp And.left And.left)

end Twin

lemma result_mix (h : WGood (.mix p q)) (hi : Function.Injective i)
    (l : Result p (i ∘ Sum.inl) S a) (r : Result q (i ∘ Sum.inr) S b) :
    Result (.mix p q) i S (a.join b) := by
  have u : Twin p q i S S a b := ⟨h.mix.1,h.mix.2,hi,h.1.2.2,l,r⟩
  have m := u.mix
  refine ⟨m.ok,u.sub m.wires,(valid_mix h).mpr ⟨u.vl m.wires,u.vr m.wires⟩,?_,?_,?_⟩
  · intro J v
    obtain ⟨j,k⟩ := (valid_mix h).mp v
    exact u.greatest m.wires j k
  · intro z d
    simp only [WPT.concl,mixOp,Option.or_eq_none_iff] at d
    exact u.absent m trivial d.1 d.2
  intro z A g v
  exact u.side m trivial ((mix_slot h).mp v)

lemma result_and_dead (h : WGood (.and x p q)) (hi : Function.Injective i)
    (e : At p (i ∘ Sum.inl) (0::x) A g) (u : At q (i ∘ Sum.inr) (1::x) B k)
    {D E : Prop} (l : Result p (i ∘ Sum.inl) (force S (0::x) D) a)
    (r : Result q (i ∘ Sum.inr) (force S (1::x) E) b)
    (n : ¬ (keep a.wires g).Active) (y : ¬ (keep b.wires k).Active)
    (maximal : ∀ J, Valid (.and x p q) i S J →
      Valid p (i ∘ Sum.inl) (force S (0::x) D) J ∧
      Valid q (i ∘ Sum.inr) (force S (1::x) E) J) :
    Result (.and x p q) i S (a.join b) := by
  have t : Twin p q i _ _ a b := ⟨h.and.1,h.and.2,hi,h.1.2.2.2.2.2.2,l,r⟩
  have m := t.mix
  have m' : Joined a b (a.join b) (Remote x) := ⟨m.ok,m.wires,fun z _ => m.side z trivial⟩
  refine t.finish_and h m' e u ?_ ?_ ?_ maximal ?_
  · rw [(m.side _ trivial).1,(l.shows e).2 n,r.absent _ ((t.d _).resolve_left e.live)]; rfl
  · rw [(m.side _ trivial).1,(r.shows u).2 y,l.absent _ ((t.d _).resolve_right u.live)]; rfl
  · apply (valid_and h hi e u).mpr
    have dn : ¬ (keep (a.join b).wires g).Active := by rw [t.kl m.wires e]; exact n
    have dy : ¬ (keep (a.join b).wires k).Active := by rw [t.kr m.wires u]; exact y
    exact ⟨valid_force e (t.vl m.wires) (fun w => (dn w).elim),
      valid_force u (t.vr m.wires) (fun w => (dy w).elim),iff_of_false dn dy⟩
  exact ⟨fun w => (not_or.mpr ⟨n,y⟩ ((active_fork _).mp w)).elim,
    fun _ => t.absent m trivial h.1.2.2.2.2.1 h.1.2.2.2.2.2.1⟩

lemma result_and_live (h : WGood (.and x p q)) (hi : Function.Injective i)
    (e : At p (i ∘ Sum.inl) (0::x) A g) (u : At q (i ∘ Sum.inr) (1::x) B k)
    (l : Result p (i ∘ Sum.inl) (force S (0::x) (x ∈ S)) a)
    (r : Result q (i ∘ Sum.inr) (force S (1::x) (x ∈ S)) b)
    (n : (keep a.wires g).Active) (y : (keep b.wires k).Active) :
    Result (.and x p q) i S (a.pair x b) := by
  have t : Twin p q i _ _ a b := ⟨h.and.1,h.and.2,hi,h.1.2.2.2.2.2.2,l,r⟩
  obtain ⟨m,c,j,o⟩ := joined_pair l.ok r.ok t.disj t.sep
    (l.absent x h.1.2.2.2.2.1) (r.absent x h.1.2.2.2.2.2.1) ((l.shows e).1 n) ((r.shows u).1 y)
  refine t.finish_and h m e u j o ?_ ?_ ⟨fun _ => c,fun d => (d ((active_fork _).mpr (.inl n))).elim⟩
  · apply (valid_and h hi e u).mpr
    refine ⟨t.vl m.wires,t.vr m.wires,?_⟩
    rw [t.kl m.wires e,t.kr m.wires u]
    exact iff_of_true n y
  intro J v
  obtain ⟨v₁,v₂,_⟩ := (valid_and h hi e u).mp v
  exact ⟨v₁,v₂⟩

/-- Syntactic excision, proved correct for any injective common labelling. -/
theorem prune_result (h : WGood t) (hf : Function.Injective f) (S : Set Addr) :
    Result t f S (prune t f S) := by
  induction t generalizing S with
  | ax x y n => exact result_ax h hf S
  | wk x A t ih => exact (ih h.wk hf S).wk h
  | un r x t ih => exact (ih h.un hf (pull S r x)).un h hf
  | mix p q ip iq =>
    exact result_mix h hf (ip h.mix.1 (hf.comp Sum.inl_injective) S)
      (iq h.mix.2 (hf.comp Sum.inr_injective) S)
  | and x p q ip iq =>
    change p.Wire ⊕ q.Wire → ι at f
    obtain ⟨_,_,e⟩ := slot_of h.and.1.1 (f ∘ Sum.inl) h.1.2.2.1
    obtain ⟨_,_,u⟩ := slot_of h.and.2.1 (f ∘ Sum.inr) h.1.2.2.2.1
    have lp := ip h.and.1 (hf.comp Sum.inl_injective)
    have rq := iq h.and.2 (hf.comp Sum.inr_injective)
    have l := lp (force S (0::x) (x ∈ S))
    have r := rq (force S (1::x) (x ∈ S))
    simp only [prune]
    split
    next m =>
      have v := rq (force S (1::x) True)
      have n := (l.shows e).dead.mp m
      refine result_and_dead h hf e u l v n (valid_erase u v.valid) ?_
      intro J d
      obtain ⟨a,b,c⟩ := (valid_and h hf e u).mp d
      exact ⟨a,valid_force u b (fun w => (n (l.max_active h.and.1
        (hf.comp Sum.inl_injective) a e (c.mpr w))).elim)⟩
    next m =>
      split
      next j =>
        have v := lp (force S (0::x) True)
        have n := (r.shows u).dead.mp j
        refine result_and_dead h hf e u v r (valid_erase e v.valid) n ?_
        intro J d
        obtain ⟨a,b,c⟩ := (valid_and h hf e u).mp d
        exact ⟨valid_force e a (fun w => (n (r.max_active h.and.2
          (hf.comp Sum.inr_injective) b u (c.mp w))).elim),b⟩
      next j =>
        exact result_and_live h hf e u l r (not_not.mp (mt (l.shows e).dead.mpr m))
          (not_not.mp (mt (r.shows u).dead.mpr j))
