import ProofsWithoutSyntax.LKStarWRotate

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm

variable {ι κ : Type}

open PWS.LKStar.Graph

variable {Γ Δ : ASeq} {N M : Drawing ι} {S : Set Addr} {K J : Set ι}
  {t p q : WPT} {x y z : Addr} {A B : Formula} {r : URule} {f : t.Wire → ι}
  {g k : Graph ι} {name : ι → ℕ}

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
  | ax => rw [prune,prune]; split <;> rfl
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
