import ProofsWithoutSyntax.LKStarUnitDWRotate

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

/-! Relabelling the surviving wires and the contextual restriction argument. -/

def Part.map (j : ι → κ) : Part ι → Part κ
  | .zero => .zero
  | .tree u l => .tree u (j ∘ l)

namespace Part
variable (j : ι → κ) (a b : Part ι)

@[simp] lemma concl_map : (a.map j).concl = a.concl := by cases a <;> rfl
@[simp] lemma map_join : (a.join b).map j = (a.map j).join (b.map j) := by
  cases a <;> cases b <;> simp [join,map]
  congr 1
  funext w
  cases w <;> rfl

@[simp] lemma map_pair : (a.pair x b).map j = (a.map j).pair x (b.map j) := by
  cases a <;> cases b <;> simp [pair,map]
  congr 1
  funext w
  cases w <;> rfl

@[simp] lemma map_unary : (a.unary r x).map j = (a.map j).unary r x := by cases a <;> rfl
@[simp] lemma map_rise {c : ℕ} : (a.rise x c).map j = (a.map j).rise x c := by cases a <;> rfl
@[simp] lemma map_rebuild : (a.rebuild r x Γ).map j = (a.map j).rebuild r x Γ := by
  cases r <;> simp only [rebuild,concl_map] <;> split_ifs <;> simp

end Part

lemma prune_map (t : WPT) (f : t.Wire → ι) (j : ι → κ) (S : Set Addr) :
    prune t (j ∘ f) S = (prune t f S).map j := by
  induction t generalizing S with
  | one | ax => rw [prune,prune]; split <;> rfl
  | un r x t ih =>
    rw [prune,prune,Part.map_rebuild]
    exact congrArg (Part.rebuild _ _ _) (ih f _)
  | wk x A t ih => exact ih f S
  | mix p q ip iq =>
    rw [prune,prune,Part.map_join]
    exact congrArg₂ Part.join (ip (f ∘ Sum.inl) S) (iq (f ∘ Sum.inr) S)
  | and x p q ip iq =>
    have l (T) : prune p ((j ∘ f) ∘ Sum.inl) T =
        (prune p (f ∘ Sum.inl) T).map j := ip _ _
    have m (T) : prune q ((j ∘ f) ∘ Sum.inr) T =
        (prune q (f ∘ Sum.inr) T).map j := iq _ _
    simp only [prune,l,m,Part.concl_map]
    split_ifs <;> simp

lemma core_labels (t : WPT) (f : t.Wire → ι) :
    ∃ j : (core t).Wire → ι, prune t f ∅ = .tree (core t) j := by
  have e := ε_core t
  unfold ε excise at e
  have m : prune t f ∅ = (prune t id ∅).map f := prune_map t id f ∅
  cases w : prune t id ∅ with
  | zero => simp [w,Part.proof] at e
  | tree u j =>
    simp only [w,Part.proof,Option.some.injEq] at e
    subst u
    rw [w] at m
    exact ⟨_,m⟩

lemma cut_range (h : WGood t) (hf : Function.Injective f)
    (e : ∀ i, f i ∈ K ↔ f i ∈ J) : cut (lax t f) K = cut (lax t f) J := by
  funext z
  by_cases n : t.concl z = none
  · simp [cut,(lax_none h.1).mpr n]
  obtain ⟨A,g,a⟩ := slot_of h.1 f n
  simp only [cut,a.2,Option.map_some,keep_of_range h hf e a]

lemma cut_self (h : WGood t) (hf : Function.Injective f) (s : Set.range f ⊆ K) :
    cut (lax t f) K = lax t f :=
  (cut_range h hf (J:=Set.univ) (fun i => iff_of_true (s ⟨i,rfl⟩) trivial)).trans (keep_univ _)

lemma cut_twice (N : Drawing ι) (K J : Set ι) :
    cut (cut N K) J = cut N (K ∩ J) := by
  funext z; cases e : N z <;> simp [cut,e,keep_keep]

lemma allowed_cut :
    Allowed Γ (cut N J) S K ↔ Allowed Γ N S (J ∩ K) := by
  constructor
  · intro h z A g a
    have b : Slot Γ (cut N J) z A (keep J g) := ⟨a.1,by simp [cut,a.2]⟩
    simpa only [keep_keep] using h b
  intro h z A g a
  obtain ⟨k,b,rfl⟩ := Option.map_eq_some_iff.mp a.2
  rw [keep_keep]
  exact h ⟨a.1,b⟩

/-- A restriction of a drawing retaining every closed sub-coupling of
the original. The sets of labels are recorded to allow disjoint sums. -/
structure Minor (p : WPT) (l : p.Wire → ι) (q : WPT) (j : q.Wire → ι) : Prop where
  inj : Function.Injective j
  sub : Set.range j ⊆ Set.range l
  eq : lax q j = cut (lax p l) (Set.range j)
  all : ∀ K, Valid p l ∅ K → ∀ i, l i ∈ K → l i ∈ Set.range j

variable {l : p.Wire → ι} {j : q.Wire → ι}

lemma Minor.collected_eq (h : Minor p l q j) (hp : WGood p) (hl : Function.Injective l)
    (c : q.concl = p.concl) :
    collected p l ∅ = collected q j ∅ := by
  let H := Hub p.concl (lax p l) ∅
  let T := Hub p.concl (cut (lax p l) (Set.range j)) ∅
  have r : Set.range j ∩ T ⊆ H :=
    (allowed_cut.mp (hub_allowed _ _ _)).subset_hub
  have a (i) : l i ∈ H → l i ∈ Set.range j := h.all H (hub_allowed _ _ _) i
  have b : H ⊆ T := by
    apply Allowed.subset_hub
    apply allowed_cut.mpr
    exact valid_congr hp hl (fun i => ⟨fun e => ⟨a i e,e⟩,And.right⟩) (hub_allowed _ _ _)
  unfold collected
  rw [c,h.eq,cut_twice]
  exact cut_range hp hl (fun i => ⟨fun e => ⟨a i e,b e⟩,fun m => r m⟩)

def Reduces (p q : WPT) : Prop :=
  ∀ (ι : Type) (f : p.Wire → ι), Function.Injective f → ∃ j : q.Wire → ι, Minor p f q j

lemma reduces_gc (h : WGood t) : Reduces t (gc t) := by
  intro ι f hf
  obtain ⟨u,e⟩ := core_labels t f
  have w := prune_result h hf ∅
  rw [e] at w
  have eq : Set.range (u ∘ gcWire t) = (Part.tree (core t) u).wires := by
    rw [Set.range_comp,Equiv.range_eq_univ,Set.image_univ]; rfl
  refine ⟨u ∘ gcWire t, w.ok.2.comp (gcWire t).injective,by rw [eq]; exact w.sub,?_,?_⟩
  · rw [eq,(gc_spec h u).2]
    exact (w.pad h hf).symm.trans (cut_range h hf w.mem)
  intro K v i m
  rw [eq]
  exact w.max K v i m

lemma Reduces.refl (h : WGood t) : Reduces t t := by
  intro ι f hf
  exact ⟨f,hf,Set.Subset.rfl,(cut_self h hf Set.Subset.rfl).symm,fun _ _ i _ => ⟨i,rfl⟩⟩

lemma Rotation.reduces (h : Rotation p q) : Reduces p q := by
  obtain ⟨hp,hq,d⟩ := h.sound
  obtain ⟨e,v⟩ := d.lax_eq hp.1 hq
  intro ι f hf
  have eq : Set.range (f ∘ e.symm) = Set.range f := by
    rw [Set.range_comp,Equiv.range_eq_univ,Set.image_univ]
  refine ⟨f ∘ e.symm,hf.comp e.symm.injective,eq.subset,?_,fun _ _ i _ => eq.symm ▸ Set.mem_range_self i⟩
  rw [v,cut_self hp hf eq.symm.subset]
  exact congrArg (lax p) (funext (fun i => by simp))

lemma keep_un (K : Set ι) (r : URule) (x : Addr) (N : Drawing ι) :
    (r.graph x N).map (keep K) = r.graph x (cut N K) := by
  cases r with
  | or₀ => cases e : N (0::x) <;> simp [URule.graph,cut,e]
  | or₁ => cases e : N (1::x) <;> simp [URule.graph,cut,e]
  | or₂ => cases e : N (0::x) <;> cases d : N (1::x) <;> simp [URule.graph,cut,d,e]
  | ctr => cases e : N (2::x) <;> cases d : N (3::x) <;> simp [URule.graph,cut,d,e]

lemma keep_and (K : Set ι) (x : Addr) (L R : Drawing ι) :
    (andV (fork true) x L R).map (keep K) = andV (fork true) x (cut L K) (cut R K) := by
  cases e : L (0::x) <;> cases d : R (1::x) <;> simp [andV,cut,d,e]

lemma Reduces.un (h : Reduces p q) (w : WGood (.un r x p)) :
    Reduces (.un r x p) (.un r x q) := by
  intro ι f hf
  change p.Wire → ι at f
  obtain ⟨j,m⟩ := h ι f hf
  refine ⟨j,m.inj,m.sub,?_,fun K v => m.all K (valid_shrink ((valid_un w hf).mp v) (Set.empty_subset _))⟩
  funext z
  simp only [lax,m.eq,cut,map_unOp,keep_un]
  rfl

lemma Reduces.wk (h : Reduces p q) (w : WGood (.wk x A p)) :
    Reduces (.wk x A p) (.wk x A q) := by
  intro ι f hf
  change p.Wire → ι at f
  obtain ⟨j,m⟩ := h ι f hf
  refine ⟨j,m.inj,m.sub,?_,?_⟩
  · funext z
    by_cases n : z = x
    · simp [lax,addRoot,n,cut]
    simp only [lax,m.eq,cut,addRoot,ite_eq_right n]
    rfl
  intro K v
  exact m.all K ((valid_wk w).mp v)

variable {p' q' : WPT} {i : p.Wire ⊕ q.Wire → ι}
  {u : p'.Wire → ι} {v : q'.Wire → ι}

structure SumMinor (p q p' q' : WPT) (i : p.Wire ⊕ q.Wire → ι)
    (u : p'.Wire → ι) (v : q'.Wire → ι) : Prop where
  hp : WGood p
  hq : WGood q
  inj : Function.Injective i
  left : Minor p (i ∘ Sum.inl) p' u
  right : Minor q (i ∘ Sum.inr) q' v

namespace SumMinor
variable (m : SumMinor p q p' q' i u v)
include m

lemma sep : Disjoint (Set.range u) (Set.range v) := by
  apply Set.disjoint_left.mpr
  intro w a b
  obtain ⟨l,rfl⟩ := m.left.sub a
  obtain ⟨r,e⟩ := m.right.sub b
  cases m.inj e

lemma injective : Function.Injective (Sum.elim u v) := sum_inj m.left.inj m.right.inj m.sep

lemma sub : Set.range (Sum.elim u v) ⊆ Set.range i := by
  rw [sum_range]
  rintro w (a|a)
  · obtain ⟨l,rfl⟩ := m.left.sub a; exact ⟨.inl l,rfl⟩
  obtain ⟨r,rfl⟩ := m.right.sub a; exact ⟨.inr r,rfl⟩

lemma cut_left : lax p' u = cut (lax p (i ∘ Sum.inl)) (Set.range (Sum.elim u v)) := by
  rw [m.left.eq,sum_range]
  apply cut_range m.hp (m.inj.comp Sum.inl_injective)
  intro w
  refine (or_iff_left ?_).symm
  intro a
  obtain ⟨_,e⟩ := m.right.sub a
  cases m.inj e

lemma cut_right : lax q' v = cut (lax q (i ∘ Sum.inr)) (Set.range (Sum.elim u v)) := by
  rw [m.right.eq,sum_range]
  apply cut_range m.hq (m.inj.comp Sum.inr_injective)
  intro w
  refine (or_iff_right ?_).symm
  intro a
  obtain ⟨_,e⟩ := m.left.sub a
  cases m.inj e

lemma all (a : Valid p (i ∘ Sum.inl) ∅ K) (b : Valid q (i ∘ Sum.inr) ∅ K) :
    ∀ w, i w ∈ K → i w ∈ Set.range (Sum.elim u v) := by
  rw [sum_range]
  rintro (l|r) e
  · exact .inl (m.left.all K a l e)
  exact .inr (m.right.all K b r e)
end SumMinor

lemma Reduces.mix (a : Reduces p p') (b : Reduces q q') (h : WGood (.mix p q)) :
    Reduces (.mix p q) (.mix p' q') := by
  intro ι i hi
  change p.Wire ⊕ q.Wire → ι at i
  obtain ⟨u,l⟩ := a ι (i ∘ Sum.inl) (hi.comp Sum.inl_injective)
  obtain ⟨v,r⟩ := b ι (i ∘ Sum.inr) (hi.comp Sum.inr_injective)
  have m : SumMinor p q p' q' i u v := ⟨h.mix.1,h.mix.2,hi,l,r⟩
  refine ⟨Sum.elim u v,m.injective,m.sub,?_,?_⟩
  · funext z
    exact (congrArg₂ (fun L R => mixOp L R z) m.cut_left m.cut_right).trans
      (map_mixOp _ _ _ _).symm
  intro K s
  obtain ⟨x,y⟩ := (valid_mix h).mp s
  exact m.all x y

lemma Reduces.and (a : Reduces p p') (b : Reduces q q') (h : WGood (.and x p q)) :
    Reduces (.and x p q) (.and x p' q') := by
  intro ι i hi
  change p.Wire ⊕ q.Wire → ι at i
  obtain ⟨u,l⟩ := a ι (i ∘ Sum.inl) (hi.comp Sum.inl_injective)
  obtain ⟨v,r⟩ := b ι (i ∘ Sum.inr) (hi.comp Sum.inr_injective)
  have m : SumMinor p q p' q' i u v := ⟨h.and.1,h.and.2,hi,l,r⟩
  refine ⟨Sum.elim u v,m.injective,m.sub,?_,?_⟩
  · funext z
    refine (congrArg₂ (fun L R => andOp x (andV (fork true) x L R) L R z)
      m.cut_left m.cut_right).trans ?_
    simp only [lax,cut,map_andOp,keep_and]
    rfl
  intro K s
  obtain ⟨_,_,e⟩ := slot_of h.and.1.1 (i ∘ Sum.inl) h.1.2.2.1
  obtain ⟨_,_,d⟩ := slot_of h.and.2.1 (i ∘ Sum.inr) h.1.2.2.2.1
  obtain ⟨n,o,_⟩ := (valid_and h hi e d).mp s
  exact m.all (valid_shrink n (Set.empty_subset _)) (valid_shrink o (Set.empty_subset _))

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

/-! Isomorphism with exactly the surviving wires.

The extension to all original wire names allows the use of Graph.rename.
Only its restriction to the surviving sets must be a bijection. -/

abbrev LiveWires (t : WPT) := Hub t.concl (Ilax t) ∅

def HubIso (p q : WPT) : Prop :=
  ∃ j : p.Wire → q.Wire, Set.BijOn j (LiveWires p) (LiveWires q) ∧
    ∀ z, (CP p z).map (Graph.rename j) = CP q z

lemma WProves.good (h : WProves t Γ) : WGood t := ⟨h.1,by rw [h.2.1]; exact h.2.2⟩

def firstWire : (t : WPT) → t.Wire
  | .one _ | .ax .. => ()
  | .un _ _ t | .wk _ _ t => firstWire t
  | .and _ p _ | .mix p _ => Sum.inl (firstWire p)

lemma iso_of_lax {l : p.Wire → ι} {j : q.Wire → ι} (hp : WGood p) (hq : WGood q)
    (hl : Function.Injective l) (hj : Function.Injective j)
    (d : lax p l = lax q j) : Perm.CPIso (Ilax p) (Ilax q) := by
  let : Nonempty q.Wire := ⟨firstWire q⟩
  have sub {p q : WPT} {l : p.Wire → ι} {j : q.Wire → ι} (hp : WGood p) (hq : WGood q)
      (hj : Function.Injective j) (d : lax p l = lax q j) (w) : l w ∈ Set.range j := by
    obtain ⟨z,m⟩ := end_exists hp.1 l w false (by simp [hasEnd])
    rw [d] at m
    exact (distinct_lax hq.1 hj).range _ _ m
  let e := Function.invFun j ∘ l
  have le : Function.LeftInverse (Function.invFun j) j := Function.leftInverse_invFun hj
  have eq (w) : j (e w) = l w := by
    obtain ⟨v,hv⟩ := sub hp hq hj d w
    unfold e; rw [Function.comp_apply,← hv,le v]
  have bi : Function.Bijective e := by
    constructor
    · intro x y h
      exact hl ((eq x).symm.trans ((congrArg j h).trans (eq y)))
    intro v
    obtain ⟨w,k⟩ := sub hq hp hl d.symm v
    exact ⟨w,hj ((eq w).trans k)⟩
  refine ⟨Equiv.ofBijective e bi,fun z => ?_⟩
  refine (lax_comp p id e z).symm.trans ?_
  have a := lax_comp p l (Function.invFun j) z
  rw [d,← lax_comp] at a
  have m : Function.invFun j ∘ j = id := funext le
  rw [m] at a
  exact a

lemma iso_lax_eq (h : Perm.CPIso (Ilax p) (Ilax q)) :
    ∃ e : p.Wire ≃ q.Wire, lax p e = Ilax q := by
  obtain ⟨e,m⟩ := h
  exact ⟨e,funext fun z => (lax_comp p id e z).trans (m z)⟩

lemma extend_bij {α β γ δ : Type} [Nonempty α]
    (l : α ↪ β) (k : γ ↪ δ) (e : α ≃ γ) :
    ∃ j : β → δ, Set.BijOn j (Set.range l) (Set.range k) ∧ j ∘ l = k ∘ e := by
  let j := k ∘ e ∘ Function.invFun l
  have v (a) : j (l a) = k (e a) := by simp [j,Function.leftInverse_invFun l.injective a]
  refine ⟨j,⟨?_,?_,?_⟩,funext v⟩
  · rintro _ ⟨a,rfl⟩; exact ⟨e a,(v a).symm⟩
  · rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ h
    rw [v,v] at h
    exact congrArg l (e.injective (k.injective h))
  rintro _ ⟨c,rfl⟩
  obtain ⟨a,rfl⟩ := e.surjective c
  exact ⟨l a,⟨a,rfl⟩,v a⟩

theorem hubIso_iff_gc (hp : WGood p) (hq : WGood q) :
    HubIso p q ↔ Perm.CPIso (Ilax (gc p)) (Ilax (gc q)) := by
  obtain ⟨l,rl,a⟩ := corollaryA'' hp
  obtain ⟨k,rk,b⟩ := corollaryA'' hq
  unfold HubIso LiveWires
  rw [← rl,← rk,a,b]
  constructor
  · rintro ⟨j,v,d⟩
    have inj : Function.Injective (j ∘ l) :=
      fun x y e => l.injective (v.2.1 ⟨x,rfl⟩ ⟨y,rfl⟩ e)
    exact iso_of_lax (gc_proves hp).good (gc_proves hq).good inj k.injective
      (funext fun z => (lax_comp _ l j z).trans (d z))
  intro m
  let : Nonempty (gc p).Wire := ⟨firstWire _⟩
  obtain ⟨e,d⟩ := iso_lax_eq m
  obtain ⟨j,v,c⟩ := extend_bij l k e
  refine ⟨j,v,fun z => ?_⟩
  rw [← lax_comp,c,lax_comp,d]
  exact (lax_comp (gc q) id k z).symm

lemma gc_labels (h : WGood t) (hf : Function.Injective f) :
    ∃ j : (gc t).Wire → ι, Function.Injective j ∧ lax (gc t) j = collected t f ∅ := by
  obtain ⟨u,e⟩ := core_labels t f
  have w := prune_result h hf ∅
  rw [e] at w
  exact ⟨u ∘ gcWire t,w.ok.2.comp (gcWire t).injective,(gc_spec h u).2.trans (w.pad h hf).symm⟩

theorem Reduces.iso (d : Reduces p q) (hp : WGood p) (hq : WGood q)
    (c : q.concl = p.concl) : HubIso p q := by
  obtain ⟨v,m⟩ := d _ id Function.injective_id
  obtain ⟨l,hl,a⟩ := gc_labels hp Function.injective_id
  obtain ⟨j,hj,b⟩ := gc_labels hq m.inj
  apply (hubIso_iff_gc hp hq).mpr
  exact iso_of_lax (gc_proves hp).good (gc_proves hq).good hl hj
    (a.trans ((m.collected_eq hp Function.injective_id c).trans b.symm))

lemma core_sub (h : WGood t) (z) : (core t).concl z = none ∨ (core t).concl z = t.concl z :=
  (excise_spec h (ε_core t)).2.1 z

lemma direct_none {u : PT} (h : u.WF) (f : u.Wire → ι) :
    Perm.direct u f z = none ↔ u.concl z = none := by
  rw [direct_eq_E h]; simp [Perm.E,annotate_eq_none]

lemma direct_not_empty {u : PT} (h : u.WF) (f : u.Wire → ι) :
    Perm.direct u f z ≠ some empty := by
  rw [direct_eq_E h]
  intro e
  obtain ⟨⟨A,w⟩,_,d⟩ := Option.map_eq_some_iff.mp e
  have a : extract A w = empty := d
  obtain ⟨_,b⟩ := extract_nonempty A w
  rw [a,support_empty] at b
  exact Multiset.notMem_zero _ b

def strip (N : Drawing ι) : Drawing ι :=
  fun z => if N z = some empty then none else N z

lemma strip_core (h : WGood t) (f : (core t).Wire → ι) :
    strip (pad t.concl (Perm.direct (core t) f)) = Perm.direct (core t) f := by
  funext z
  have w := (core_proves h).1
  by_cases m : t.concl z = none
  · have e : (core t).concl z = none := (core_sub h z).elim id (fun a => a.trans m)
    simp [strip,pad,m,(direct_none w f).mpr e]
  have d := direct_not_empty (z:=z) w f
  cases b : Perm.direct (core t) f z with
  | none => simp [strip,pad,m,b]
  | some g =>
    have n : g ≠ empty := fun e => d (e ▸ b)
    simp [strip,pad,m,b,n]

theorem HubIso.core_iso (m : HubIso p q) (hp : WGood p) (hq : WGood q)
    (c : q.concl = p.concl) :
    (core q).concl = (core p).concl ∧ Perm.CPIso (Perm.I (core p)) (Perm.I (core q)) := by
  obtain ⟨e,d⟩ := iso_lax_eq ((hubIso_iff_gc hp hq).mp m)
  let v := (gcWire p).symm.trans (e.trans (gcWire q))
  have pd : pad p.concl (Perm.direct (core p) v) = pad q.concl (Perm.direct (core q) id) := by
    rw [← (gc_spec hp v).2,← (gc_spec hq id).2]
    have a : v ∘ gcWire p = gcWire q ∘ e := by funext i; simp [v]
    rw [a]
    funext z
    rw [lax_comp,d]
    exact (lax_comp (gc q) id (gcWire q) z).symm
  have eq := congrArg strip pd
  rw [strip_core hp,strip_core hq] at eq
  refine ⟨?_,v,fun z => (direct_comp (core p) id v z).symm.trans (congrFun eq z)⟩
  funext z
  have a : (core p).concl z = none ↔ (core q).concl z = none := by
    rw [← direct_none (core_proves hp).1 v,← direct_none (core_proves hq).1 id,eq]
  by_cases b : (core p).concl z = none
  · exact (a.mp b).trans b.symm
  rw [(core_sub hp z).resolve_left b,(core_sub hq z).resolve_left (mt a.mpr b),c]

theorem HubIso.core_perm (m : HubIso p q) (hp : WGood p) (hq : WGood q)
    (c : q.concl = p.concl) : Perm.PermEq (core p) (core q) := by
  obtain ⟨a,b⟩ := m.core_iso hp hq c
  exact (Perm.cpIso_iff_permEq (core_proves hp) ⟨(core_proves hq).1,a,(core_proves hp).2.2⟩).mp b

lemma gc_iso_refl (t : WPT) : Perm.CPIso (Ilax t) (Ilax t) :=
  ⟨Equiv.refl _,fun z => (lax_comp t id id z).symm⟩

lemma gc_iso_symm (e : Perm.CPIso (Ilax p) (Ilax q)) : Perm.CPIso (Ilax q) (Ilax p) := by
  obtain ⟨j,m⟩ := iso_lax_eq e
  refine ⟨j.symm,fun z => ?_⟩
  rw [← m,← lax_comp,Equiv.symm_comp_self]
  rfl

lemma gc_iso_trans {r : WPT} (e : Perm.CPIso (Ilax p) (Ilax q))
    (d : Perm.CPIso (Ilax q) (Ilax r)) : Perm.CPIso (Ilax p) (Ilax r) := by
  obtain ⟨j,m⟩ := iso_lax_eq e
  obtain ⟨k,n⟩ := iso_lax_eq d
  refine ⟨j.trans k,fun z => ?_⟩
  refine (lax_comp p id (k ∘ j) z).symm.trans ?_
  exact (lax_comp p j k z).trans (by rw [m]; exact (lax_comp q id k z).symm.trans (congrFun n z))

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

/-! The equivalence generated in all contexts by the 24 families and
the single whole-subproof garbage collection equation. -/

inductive Move : WPT → WPT → Prop
  | root {t t' : WPT} : Rotation t t' → Move t t'
  | gc {t : WPT} : WGood t → Move t (Weak.gc t)
  | wk {x : Addr} {A : Formula} {t t' : WPT} : Move t t' → Move (.wk x A t) (.wk x A t')
  | un {r : URule} {x : Addr} {t t' : WPT} : Move t t' → Move (.un r x t) (.un r x t')
  | andL {x : Addr} {t t' u : WPT} : Move t t' → Move (.and x t u) (.and x t' u)
  | andR {x : Addr} {t u u' : WPT} : Move u u' → Move (.and x t u) (.and x t u')
  | mixL {t t' u : WPT} : Move t t' → Move (.mix t u) (.mix t' u)
  | mixR {t u u' : WPT} : Move u u' → Move (.mix t u) (.mix t u')
def ExcEq : WPT → WPT → Prop := Relation.EqvGen Move

lemma Move.structural (m : Move p q) : (p.WF ↔ q.WF) ∧ q.concl = p.concl := by
  induction m with
  | root r =>
    obtain ⟨hp,w,c⟩ := r.sound
    exact ⟨iff_of_true hp.1 w,c.concl⟩
  | gc h => exact ⟨iff_of_true h.1 (gc_proves h).1,(gc_proves h).2.1⟩
  | wk _ ih | un _ ih | andL _ ih | andR _ ih | mixL _ ih | mixR _ ih =>
    exact ⟨by simp only [WPT.WF,ih.1,ih.2],by simp only [WPT.concl,ih.2]⟩

lemma Move.proves (m : Move p q) : WProves p Γ ↔ WProves q Γ := by
  obtain ⟨w,c⟩ := m.structural
  simp only [WProves,w,c]

lemma Move.reduces (m : Move p q) (h : WGood p) : Reduces p q := by
  induction m with
  | root r => exact r.reduces
  | gc h => exact reduces_gc h
  | wk _ ih => exact (ih h.wk).wk h
  | un _ ih => exact (ih h.un).un h
  | andL _ ih => exact (ih h.and.1).and (Reduces.refl h.and.2) h
  | andR _ ih => exact (Reduces.refl h.and.1).and (ih h.and.2) h
  | mixL _ ih => exact (ih h.mix.1).mix (Reduces.refl h.mix.2) h
  | mixR _ ih => exact (Reduces.refl h.mix.1).mix (ih h.mix.2) h

lemma Move.good (m : Move p q) (h : WGood p) : WGood q :=
  ⟨m.structural.1.mp h.1,by rw [m.structural.2]; exact h.2⟩

theorem Move.sound (m : Move p q) (h : WGood p) : HubIso p q :=
  (m.reduces h).iso h (m.good h) m.structural.2

theorem Rotation.sound_hub (m : Rotation p q) : HubIso p q :=
  (Move.root m).sound m.sound.1

/-- Proof contexts, including weakening and both sides of each binary rule. -/
inductive Context where
  | hole
  | wk (x : Addr) (A : Formula) (C : Context)
  | un (r : URule) (x : Addr) (C : Context)
  | andL (x : Addr) (C : Context) (q : WPT)
  | andR (x : Addr) (p : WPT) (C : Context)
  | mixL (C : Context) (q : WPT)
  | mixR (p : WPT) (C : Context)

def Context.plug : Context → WPT → WPT
  | .hole,t => t
  | .wk x A C,t => .wk x A (C.plug t)
  | .un r x C,t => .un r x (C.plug t)
  | .andL x C q,t => .and x (C.plug t) q
  | .andR x p C,t => .and x p (C.plug t)
  | .mixL C q,t => .mix (C.plug t) q
  | .mixR p C,t => .mix p (C.plug t)

lemma Context.move (C : Context) (m : Move p q) : Move (C.plug p) (C.plug q) := by
  induction C with
  | hole => exact m
  | wk _ _ _ ih => exact .wk ih
  | un _ _ _ ih => exact .un ih
  | andL _ _ _ ih => exact .andL ih
  | andR _ _ _ ih => exact .andR ih
  | mixL _ _ ih => exact .mixL ih
  | mixR _ _ ih => exact .mixR ih

lemma Context.good {C : Context} (h : WGood (C.plug p)) : WGood p := by
  induction C with
  | hole => exact h
  | wk _ _ _ ih => exact ih h.wk
  | un _ _ _ ih => exact ih h.un
  | andL _ _ _ ih => exact ih h.and.1
  | andR _ _ _ ih => exact ih h.and.2
  | mixL _ _ ih => exact ih h.mix.1
  | mixR _ _ ih => exact ih h.mix.2

/-- Lemma G, with the original conclusion preserved. -/
theorem lemmaG (C : Context) (h : WGood (C.plug p)) :
    WProves (C.plug (gc p)) (C.plug p).concl ∧ HubIso (C.plug p) (C.plug (gc p)) := by
  have m := C.move (Move.gc (Context.good h))
  exact ⟨m.proves.mp ⟨h.1,rfl,h.2⟩,m.sound h⟩

theorem ExcEq.proves (m : ExcEq p q) : WProves p Γ ↔ WProves q Γ := by
  induction m with
  | rel _ _ h => exact h.proves
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ i j => exact i.trans j

theorem ExcEq.sound (m : ExcEq p q) (h : WProves p Γ) : HubIso p q := by
  induction m with
  | rel _ _ e => exact e.sound h.good
  | refl u => exact (hubIso_iff_gc h.good h.good).mpr (gc_iso_refl _)
  | symm u v e ih =>
    have w := (ExcEq.proves e).mpr h
    exact (hubIso_iff_gc h.good w.good).mpr
      (gc_iso_symm ((hubIso_iff_gc w.good h.good).mp (ih w)))
  | trans u v w e d i j =>
    have k := (ExcEq.proves e).mp h
    have l := (ExcEq.proves d).mp k
    exact (hubIso_iff_gc h.good l.good).mpr (gc_iso_trans
      ((hubIso_iff_gc h.good k.good).mp (i h)) ((hubIso_iff_gc k.good l.good).mp (j k)))

lemma strong_readdress (σ : Addr → Addr) (u : PT) :
    strong (u.readdress σ) = (strong u).readdress σ := by
  induction u <;> simp [PT.readdress,WPT.readdress,strong, *]

lemma strong_rotation {u v : PT} (m : Perm.RStep u v) : Rotation (strong u) (strong v) := by
  cases m with
  | uu h w => exact .uu h ((strong_good _).mpr w)
  | andL h w => exact .andL h ((strong_good _).mpr w)
  | andR h w => exact .andR h ((strong_good _).mpr w)
  | mixL w => exact .mixL ((strong_good _).mpr w)
  | mixR w => exact .mixR ((strong_good _).mpr w)
  | mixComm w => exact .mixComm ((strong_good _).mpr w)
  | mixAssoc w => exact .mixAssoc ((strong_good _).mpr w)
  | ma00 w => exact .ma00 ((strong_good _).mpr w)
  | ma01 w => exact .ma01 ((strong_good _).mpr w)
  | ma10 w => exact .ma10 ((strong_good _).mpr w)
  | ma11 w => exact .ma11 ((strong_good _).mpr w)
  | aa00 h d w => exact .aa00 h (by rw [strong_concl]; exact d) ((strong_good _).mpr w)
  | aa01 h d w => exact .aa01 h (by rw [strong_concl]; exact d) ((strong_good _).mpr w)
  | aa10 h d w => exact .aa10 h (by rw [strong_concl]; exact d) ((strong_good _).mpr w)
  | aa11 h d w => exact .aa11 h (by rw [strong_concl]; exact d) ((strong_good _).mpr w)
  | ctrComm w =>
    simp only [strong,strong_readdress]
    exact .ctrComm ((strong_good _).mpr w)
  | ctrAssoc w =>
    simp only [strong,strong_readdress]
    exact .ctrAssoc ((strong_good _).mpr w)

lemma strong_move {u v : PT} (m : Perm.Step u v) : Move (strong u) (strong v) := by
  induction m with
  | root r => exact .root (strong_rotation r)
  | un _ ih => exact .un ih
  | andL _ ih => exact .andL ih
  | andR _ ih => exact .andR ih
  | mixL _ ih => exact .mixL ih
  | mixR _ ih => exact .mixR ih

lemma strong_perm {u v : PT} (m : Perm.PermEq u v) : ExcEq (strong u) (strong v) := by
  induction m with
  | rel _ _ h => exact .rel _ _ (strong_move h)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ i j => exact .trans _ _ _ i j

lemma ExcEq.restore (m : ExcEq p q) (Γ : ASeq) (l : List Addr) :
    ExcEq (Weak.restore Γ l p) (Weak.restore Γ l q) := by
  induction m with
  | rel p q h =>
    apply Relation.EqvGen.rel
    induction l generalizing p q with
    | nil => exact h
    | cons x l ih => exact ih _ _ (Move.wk (A:=(Γ x).getD (.lit 0 false)) (x:=x) h)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ i j => exact .trans _ _ _ i j

/-- Theorem B, local canonicity for LK with units*W. -/
theorem theoremB (h : WProves p Γ) (w : WProves q Γ) : HubIso p q ↔ ExcEq p q := by
  refine ⟨fun e => ?_,fun m => m.sound h⟩
  have c := w.2.1.trans h.2.1.symm
  have a := e.core_perm h.good w.good c
  have b : (core q).concl = (core p).concl := a.sound.2.1
  have g : ExcEq (gc p) (gc q) := by
    rw [gc,gc,c,dead_eq c b]
    exact (strong_perm a).restore _ _
  exact .trans _ _ _ (.rel _ _ (.gc h.good))
    (.trans _ _ _ g (.symm _ _ (.rel _ _ (.gc w.good))))

end PWS.LKStar.Units.Structural.Weak
end
