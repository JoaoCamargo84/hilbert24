import ProofsWithoutSyntax.LKStarWMinor

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm

variable {ι κ : Type}

open PWS.LKStar.Graph

variable {Γ Δ : ASeq} {N M : Drawing ι} {S : Set Addr} {K J : Set ι}
  {t p q : WPT} {x y z : Addr} {A B : Formula} {r : URule} {f : t.Wire → ι}
  {g k : Graph ι} {name : ι → ℕ}

/-! Isomorphism with exactly the surviving wires.

The extension to all original wire names allows the use of Graph.rename.
Only its restriction to the surviving sets must be a bijection. -/

abbrev LiveWires (t : WPT) := Hub t.concl (Ilax t) ∅

def HubIso (p q : WPT) : Prop :=
  ∃ j : p.Wire → q.Wire, Set.BijOn j (LiveWires p) (LiveWires q) ∧
    ∀ z, (CP p z).map (Graph.rename j) = CP q z

lemma WProves.good (h : WProves t Γ) : WGood t := ⟨h.1,by rw [h.2.1]; exact h.2.2⟩

def firstWire : (t : WPT) → t.Wire
  | .ax .. => ()
  | .un _ _ t | .wk _ _ t => firstWire t
  | .and _ p _ | .mix p _ => Sum.inl (firstWire p)

lemma iso_of_lax {l : p.Wire → ι} {j : q.Wire → ι} (hp : WGood p) (hq : WGood q)
    (hl : Function.Injective l) (hj : Function.Injective j)
    (d : lax p l = lax q j) : Perm.CPIso (Ilax p) (Ilax q) := by
  let : Nonempty q.Wire := ⟨firstWire q⟩
  have sub {p q : WPT} {l : p.Wire → ι} {j : q.Wire → ι} (hp : WGood p) (hq : WGood q)
      (hj : Function.Injective j) (d : lax p l = lax q j) (w) : l w ∈ Set.range j := by
    obtain ⟨z,m⟩ := end_exists hp.1 l w false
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
