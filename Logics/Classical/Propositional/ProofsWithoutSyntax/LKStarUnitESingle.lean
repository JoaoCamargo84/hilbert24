import ProofsWithoutSyntax.LKStarUnitEFollow
import ProofsWithoutSyntax.LKStarUnitECompoundPanel
import ProofsWithoutSyntax.LKStarUnitEGentzenPaint

/-! G7e. Forests with one wire over every truth leaf.

A row in which every family of truth wires is a single wire is determined
by its shade, up to the names of the wires. Choosing one wire of each
family gives such a row and keeps the shade. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Compound

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val NetAt)
open Cell

variable {ι κ : Type} {A B : Formula} {K : Set ι}

/-! ## The families in one slot -/

def Cell.fams : Cell ι → Set (Multiset ι)
  | gap _ => ∅
  | hit v => panels v.1 v.2

@[simp] lemma fams_gap (A : Formula) : (gap (ι:=ι) A).fams = ∅ := rfl

lemma fams_top (s : Tree ι top) :
    (hit ⟨top,s⟩).fams = {Expansion.terms (α:=ι) s} := rfl

lemma fams_par (x y : Cell ι) : (par x y).fams = x.fams ∪ y.fams := by
  cases x <;> cases y <;> simp [par,Cell.fams,left,right,both,panels]

lemma fams_and (a b : Val ι) :
    (hit (Perm.andVal a b)).fams = (hit a).fams ∪ (hit b).fams := by
  ext p; simp [Cell.fams,Perm.andVal,panels,Expansion.one]

lemma AddCell.fams {x y z : Cell ι} (h : AddCell x y z) (n : x.ty = conj A B) :
    z.fams = x.fams ∪ y.fams := by
  cases h with
  | left => simp
  | right => simp
  | plus C s t =>
    change C = _ at n
    subst n
    ext p
    simp only [Cell.fams,panels,Atomic.glue,Expansion.plus,Multiset.mem_add,Set.mem_union,
      Set.mem_ofPred_eq,or_and_right,exists_or]

/-- Every family is a single wire. -/
def Cell.Single (x : Cell ι) : Prop := ∀ p ∈ x.fams, ∃ i, p = {i}

lemma single_of {x y z : Cell ι} (h : z.fams = x.fams ∪ y.fams) :
    z.Single ↔ x.Single ∧ y.Single := by
  simp only [Cell.Single,h,Set.mem_union,or_imp,forall_and]

/-! ## Renaming the wires in use -/

lemma rename_and (f : ι → κ) (a b : Val ι) : (hit (Perm.andVal a b)).rename f =
    hit (Perm.andVal (a.rename f) (b.rename f)) := by
  simp only [Cell.rename,Perm.Val.rename,Perm.andVal,Tree.rename,Expansion.map,Expansion.one,
    Multiset.map_singleton]
  rfl

lemma rename_congr {f g : ι → κ} {x : Cell ι} (h : ∀ u ∈ x.draw.support, f u.1 = g u.1) :
    x.rename f = x.rename g := by
  induction x using cell_induct with
  | gap => rfl
  | lit a b s =>
    rw [ink_lit] at h
    exact congrArg (fun s : Expansion κ => hit ⟨lit a b,s⟩) (exp_ext
      (Multiset.map_congr rfl fun i m => h (i,b) (Multiset.mem_map_of_mem (·,b) m)))
  | top s =>
    rw [ink_top] at h
    exact congrArg (fun s : Expansion κ => hit ⟨top,s⟩) (exp_ext
      (Multiset.map_congr rfl fun i m => h (i,false) (Multiset.mem_map_of_mem (·,false) m)))
  | par x y i j =>
    rw [ink_par] at h
    rw [Gentzen.tag_par,Gentzen.tag_par,i fun u m => h u (Multiset.mem_add.mpr (.inl m)),
      j fun u m => h u (Multiset.mem_add.mpr (.inr m))]
  | tensor a b i j =>
    rw [ink_and] at h
    have i := i fun u m => h u (Multiset.mem_add.mpr (.inl m))
    have j := j fun u m => h u (Multiset.mem_add.mpr (.inr m))
    rw [rename_and,rename_and,Cell.hit.inj i,Cell.hit.inj j]
  | add A B s t i j =>
    have a := AddCell.plus _ s t
    rw [a.ink] at h
    refine (Gentzen.tag_add f a).unique ?_
    rw [i fun u m => h u (Multiset.mem_add.mpr (.inl m)),
      j fun u m => h u (Multiset.mem_add.mpr (.inr m))]
    exact Gentzen.tag_add g a

lemma rename_twice {μ : Type} (g : κ → μ) (f : ι → κ) (x : Cell ι) :
    (x.rename f).rename g = x.rename (g ∘ f) := by
  induction x using cell_induct with
  | gap => rfl
  | lit | top => exact congrArg hit (congrArg (Sigma.mk _) (exp_ext (Multiset.map_map ..)))
  | par x y i j => rw [Gentzen.tag_par,Gentzen.tag_par,Gentzen.tag_par,i,j]
  | tensor a b i j =>
    rw [rename_and,rename_and,rename_and]
    exact congrArg₂ (fun a b => hit (Perm.andVal a b)) (Cell.hit.inj i) (Cell.hit.inj j)
  | add A B s t i j =>
    have a := AddCell.plus _ s t
    refine (Gentzen.tag_add g (Gentzen.tag_add f a)).unique ?_
    rw [i,j]
    exact Gentzen.tag_add _ a

/-! ## Matching two single rows with the same shade -/

variable {name : ℕ → Option ℕ} {F G : ℕ → ℕ} {x x' : Slot} {l l' : Rows}

/-- The tokens of P are literal tokens, listed in P', or truth tokens. -/
def Split (name : ℕ → Option ℕ) (P P' : Token ℕ → Prop) : Prop :=
  (∀ u, P u → P' u ∨ name u.1 = none ∧ u.2 = false) ∧ ∀ u, P' u → name u.1 ≠ none

lemma Named.divide (n : Named name x) : Split name (· ∈ x.draw.support) (· ∈ x.lits) :=
  ⟨fun _ m => named_ink n m,fun _ m => named_lit n m⟩

/-- Two partial renamings which agree on literal wires can be joined. -/
lemma weld {P P' Q Q' : Token ℕ → Prop} (iG : Function.Injective G) (p : Split name P P')
    (q : Split name Q Q') (d : ∀ u, P u → ¬ Q u) {h k : ℕ → ℕ}
    (e : ∀ u, P' u → G (h u.1) = F u.1) (e' : ∀ u, Q' u → G (k u.1) = F u.1) :
    ∃ r : ℕ → ℕ, (∀ u, P u → r u.1 = h u.1) ∧ ∀ u, Q u → r u.1 = k u.1 := by
  refine ⟨fun i => if ∃ u, P u ∧ u.1 = i then h i else k i,
    fun u m => ite_eq_left ⟨u,m,rfl⟩,fun v m => ?_⟩
  by_cases w : ∃ u, P u ∧ u.1 = v.1
  · refine (ite_eq_left w).trans ?_
    obtain ⟨u,n,o⟩ := w
    rcases p.1 u n with a|a
    · rcases q.1 v m with b|b
      · have := (e u a).trans ((congrArg F o).trans (e' v b).symm)
        rw [← o]
        exact (iG this).trans (congrArg k o.symm)
      · exact (p.2 u a (o ▸ b.1)).elim
    · rcases q.1 v m with b|b
      · exact (q.2 v b (o ▸ a.1)).elim
      · exact (d u n (by rwa [show u = v from Prod.ext o (a.2.trans b.2.symm)])).elim
  · exact ite_eq_right w

/-- Two single slots with the same shade differ by a renaming. On literal
wires the renaming is prescribed by the shades. -/
theorem match_cells (iG : Function.Injective G) (e : shade F x = shade G x') (n : Named name x)
    (nd : x.draw.support.Nodup) (s : x.Single) (s' : x'.Single) :
    ∃ h : ℕ → ℕ, x.rename h = x' ∧ ∀ u ∈ x.lits, G (h u.1) = F u.1 := by
  induction x using cell_induct generalizing x' with
  | gap A => exact ⟨id,(gap_shade e).symm,by simp⟩
  | lit a b r =>
    obtain ⟨⟨D,t⟩,rfl,q⟩ := hit_shade e
    cases congrArg Sigma.fst q
    have e : (Expansion.terms (α:=ℕ) r).map F = (Expansion.terms (α:=ℕ) t).map G :=
      congrArg Expansion.terms (eq_of_heq (Sigma.mk.inj q).2)
    have back {i : ℕ} (m : i ∈ Expansion.terms (α:=ℕ) r) : ∃ j, G j = F i := by
      have := Multiset.mem_map_of_mem F m
      rw [e] at this
      obtain ⟨j,_,k⟩ := Multiset.mem_map.mp this
      exact ⟨j,k⟩
    let h : ℕ → ℕ := fun i => if w : ∃ j, G j = F i then w.choose else 0
    have spec {i : ℕ} (m : i ∈ Expansion.terms (α:=ℕ) r) : G (h i) = F i := by
      simp only [h,dite_eq_left (back m)]
      exact (back m).choose_spec
    refine ⟨h,congrArg (fun s : Expansion ℕ => hit ⟨lit a b,s⟩) (exp_ext ?_),fun u m => ?_⟩
    · refine Multiset.map_injective iG ?_
      change Multiset.map G (Multiset.map h (Expansion.terms (α:=ℕ) r)) = _
      rw [Multiset.map_map,← e]
      exact Multiset.map_congr rfl fun i m => spec m
    · obtain ⟨i,k,rfl⟩ := Multiset.mem_map.mp m
      exact spec k
  | top t =>
    obtain ⟨⟨D,t'⟩,rfl,q⟩ := hit_shade e
    cases congrArg Sigma.fst q
    obtain ⟨i,hi⟩ := s _ rfl
    obtain ⟨j,hj⟩ := s' _ rfl
    refine ⟨fun _ => j,congrArg (fun s : Expansion ℕ => hit ⟨top,s⟩) (exp_ext ?_),fun u m => ?_⟩
    · change Multiset.map _ (Expansion.terms (α:=ℕ) t) = Expansion.terms (α:=ℕ) t'
      rw [hi,hj,Multiset.map_singleton]
    · exact (Multiset.notMem_zero _ m).elim
  | par x y i j =>
    obtain ⟨x₁,x₂,_,_,rfl⟩ := split_par (z:=x') (by rw [← shade_ty G,← e,shade_ty]; exact par_ty _ _)
    rw [shade_par,shade_par,par_inj] at e
    rw [ink_par,Multiset.nodup_add] at nd
    obtain ⟨s₁,s₂⟩ := (single_of (fams_par _ _)).mp s
    obtain ⟨t₁,t₂⟩ := (single_of (fams_par _ _)).mp s'
    obtain ⟨h,a,p⟩ := i e.1 n.pair.1 nd.1 s₁ t₁
    obtain ⟨k,b,q⟩ := j e.2 n.pair.2 nd.2.1 s₂ t₂
    obtain ⟨r,c,d⟩ := weld iG n.pair.1.divide n.pair.2.divide
      (fun u m => Multiset.disjoint_left.mp nd.2.2 m) p q
    refine ⟨r,?_,fun u m => ?_⟩
    · rw [Gentzen.tag_par,rename_congr c,rename_congr d,a,b]
    · rcases Multiset.mem_add.mp (lits_par x y ▸ m) with m|m
      · rw [c u (lits_ink m),p u m]
      · rw [d u (lits_ink m),q u m]
  | tensor a b i j =>
    obtain ⟨a',b',rfl,e₁,e₂⟩ := and_shade e
    rw [ink_and,Multiset.nodup_add] at nd
    obtain ⟨s₁,s₂⟩ := (single_of (fams_and _ _)).mp s
    obtain ⟨t₁,t₂⟩ := (single_of (fams_and _ _)).mp s'
    obtain ⟨h,a₁,p⟩ := i e₁ n.and.1 nd.1 s₁ t₁
    obtain ⟨k,b₁,q⟩ := j e₂ n.and.2 nd.2.1 s₂ t₂
    obtain ⟨r,c,d⟩ := weld iG n.and.1.divide n.and.2.divide
      (fun u m => Multiset.disjoint_left.mp nd.2.2 m) p q
    refine ⟨r,?_,fun u m => ?_⟩
    · rw [rename_and,Cell.hit.inj ((rename_congr c).trans a₁),
        Cell.hit.inj ((rename_congr d).trans b₁)]
    · rcases Multiset.mem_add.mp (lits_and a b ▸ m) with m|m
      · rw [c u (lits_ink m),p u m]
      · rw [d u (lits_ink m),q u m]
  | add A B t₀ t₁ i j =>
    obtain ⟨⟨D,t⟩,rfl,w₀⟩ := hit_shade e
    cases congrArg Sigma.fst w₀
    obtain ⟨r₁,r₂,rfl,f₁,f₂⟩ := split_exp (α:=Tree ℕ A × Tree ℕ B) (β:=Tree ℕ A × Tree ℕ B)
      _ _ t₀ t₁ t (eq_of_heq (Sigma.mk.inj w₀).2)
    have w := AddCell.plus (conj A B) t₀ t₁
    have w' := AddCell.plus (conj A B) r₁ r₂
    rw [w.ink,Multiset.nodup_add] at nd
    obtain ⟨s₁,s₂⟩ := (single_of (w.fams rfl)).mp s
    obtain ⟨t₁',t₂'⟩ := (single_of (w'.fams rfl)).mp s'
    obtain ⟨h,a,p⟩ := i (x':=hit ⟨conj A B,r₁⟩) (congrArg (fun s => hit ⟨conj A B,s⟩) f₁) n.sum.1 nd.1 s₁ t₁'
    obtain ⟨k,b,q⟩ := j (x':=hit ⟨conj A B,r₂⟩) (congrArg (fun s => hit ⟨conj A B,s⟩) f₂) n.sum.2 nd.2.1 s₂ t₂'
    obtain ⟨r,c,d⟩ := weld iG n.sum.1.divide n.sum.2.divide
      (fun u m => Multiset.disjoint_left.mp nd.2.2 m) p q
    refine ⟨r,?_,fun u m => ?_⟩
    · refine (Gentzen.tag_add r w).unique ?_
      rw [rename_congr c,rename_congr d,a,b]
      exact w'
    · rcases Multiset.mem_add.mp (w.lits ▸ m) with m|m
      · rw [c u (lits_ink m),p u m]
      · rw [d u (lits_ink m),q u m]

theorem match_rows (iG : Function.Injective G) (e : shades F l = shades G l')
    (n : ∀ c ∈ l, Named name c) (nd : (ends l).Nodup) (s : ∀ c ∈ l, c.Single)
    (s' : ∀ c ∈ l', c.Single) :
    ∃ h : ℕ → ℕ, tag h l = l' ∧ ∀ c ∈ l, ∀ u ∈ c.lits, G (h u.1) = F u.1 := by
  induction l generalizing l' with
  | nil => cases l' with
    | nil => exact ⟨id,rfl,by simp⟩
    | cons => cases e
  | cons x l ih => cases l' with
    | nil => cases e
    | cons x' l' =>
      obtain ⟨e₁,e₂⟩ := List.cons.inj e
      rw [ends_cons,Multiset.nodup_add] at nd
      obtain ⟨n₁,n₂⟩ := List.forall_mem_cons.mp n
      obtain ⟨s₁,s₂⟩ := List.forall_mem_cons.mp s
      obtain ⟨t₁,t₂⟩ := List.forall_mem_cons.mp s'
      obtain ⟨h,a,p⟩ := match_cells iG e₁ n₁ nd.1 s₁ t₁
      obtain ⟨k,b,q⟩ := ih e₂ n₂ nd.2.1 s₂ t₂
      obtain ⟨r,c,d⟩ := weld (Q:=fun u => ∃ c ∈ l, u ∈ c.draw.support)
        (Q':=fun u => ∃ c ∈ l, u ∈ c.lits) iG n₁.divide
        ⟨fun u ⟨c,m,w⟩ => ((n₂ c m).divide.1 u w).imp_left fun w => ⟨c,m,w⟩,
          fun u ⟨c,m,w⟩ => (n₂ c m).divide.2 u w⟩
        (fun u m ⟨c,mc,w⟩ => Multiset.disjoint_left.mp nd.2.2 m (ends_mem mc w)) p
        (fun u ⟨c,m,w⟩ => q c m u w)
      refine ⟨r,?_,List.forall_mem_cons.mpr ⟨fun u m => ?_,fun c' mc u m => ?_⟩⟩
      · refine congrArg₂ List.cons ((rename_congr c).trans a) (Eq.trans ?_ b)
        exact List.map_congr_left fun c' mc => rename_congr fun u m => d u ⟨c',mc,m⟩
      · rw [c u (lits_ink m),p u m]
      · rw [d u ⟨c',mc,lits_ink m⟩,q c' mc u m]

/-- Two sound single rows which are akin are equal up to injective
renamings of their wires. -/
theorem Akin.names (k : Akin l l') (a : Sound l) (b : Sound l') (s : ∀ c ∈ l, c.Single)
    (s' : ∀ c ∈ l', c.Single) :
    ∃ f g : ℕ → ℕ, Function.Injective f ∧ Function.Injective g ∧ tag f l = tag g l' := by
  obtain ⟨F,G,_,iG,e⟩ := k
  obtain ⟨name,r⟩ := a.raw
  have n : ∀ c ∈ l, Named name c := fun c m => sound_named r m
  obtain ⟨h,t,_⟩ := match_rows iG e n a.nd s s'
  -- every wire in use has an end without sign
  have plain {u : Token ℕ} (m : u ∈ ends l) : (u.1,false) ∈ ends l := by
    rcases u with ⟨i,_|_⟩
    · exact m
    · have live : (name i).isSome := by
        obtain ⟨v,mv,mu⟩ := bag_mem.mp m
        obtain ⟨c,mc,e⟩ := List.mem_filterMap.mp mv
        have w : (i,true) ∈ c.draw.support := by
          cases c with
          | gap => cases e
          | hit => cases e; exact mu
        rcases named_ink (n c mc) w with w|w
        · exact Option.isSome_iff_ne_none.mpr (named_lit (n c mc) w)
        · cases w.2
      exact r.paired _ m live
  have nd := b.nd
  rw [← t,ends_tag] at nd
  have inj {u v : Token ℕ} (m : u ∈ ends l) (m' : v ∈ ends l) (o : h u.1 = h v.1) :
      u.1 = v.1 := by
    have := Multiset.inj_on_of_nodup_map nd _ (plain m) _ (plain m') (Prod.ext o rfl)
    exact (Prod.mk.inj this).1
  let f : ℕ → ℕ := fun i => if ∃ u ∈ ends l, u.1 = i then 2 * h i else 2 * i + 1
  refine ⟨f,fun i => 2 * i,?_,fun i j e => by dsimp only at e; omega,?_⟩
  · intro i j o
    simp only [f] at o
    split at o <;> split at o
    · rename_i p q
      obtain ⟨u,m,rfl⟩ := p
      obtain ⟨v,m',rfl⟩ := q
      exact inj m m' (by omega)
    all_goals omega
  · rw [← t]
    simp only [tag,List.map_map]
    refine List.map_congr_left fun c mc => ?_
    rw [Function.comp_apply,rename_twice]
    exact rename_congr fun u m => ite_eq_left ⟨u,ends_mem mc m,rfl⟩

/-! ## Choosing one wire of each family -/

/-- The choice of Picks, read in one slot. -/
def Cell.Picked (K : Set ι) (x : Cell ι) : Prop :=
  (∀ u ∈ x.lits, u.1 ∈ K) ∧ ∀ p ∈ x.fams, ∃! i, i ∈ p ∧ i ∈ K

lemma lits_literals {t : Tree ι A} {u : Token ι} (h : u ∈ litTree A t) : u.1 ∈ literals A t := by
  induction A with
  | lit a b => obtain ⟨i,m,rfl⟩ := Multiset.mem_map.mp h; exact m
  | top => exact (Multiset.notMem_zero _ h).elim
  | bot => exact Empty.elim t
  | conj A B i j =>
    obtain ⟨t',m,h⟩ := Multiset.mem_bind.mp h
    exact ⟨t',m,(Multiset.mem_add.mp h).imp i j⟩
  | disj A B i j =>
    cases t with
    | left => exact i h
    | right => exact j h
    | both => exact (Multiset.mem_add.mp h).imp i j

lemma Picks.picked {v : Val ι} (h : Picks K v.2) : (hit v).Picked K :=
  ⟨fun _ m => h.1 _ (lits_literals m),h.2⟩

lemma picked_of {x y z : Cell ι} (l : z.lits = x.lits + y.lits) (f : z.fams = x.fams ∪ y.fams) :
    z.Picked K ↔ x.Picked K ∧ y.Picked K := by
  simp only [Cell.Picked,l,f,Multiset.mem_add,Set.mem_union,or_imp,forall_and]
  tauto

/-- Such a choice keeps the shade and leaves single wires over truth. -/
theorem pick_trim {x : Cell ι} (h : x.Picked K) (nd : x.draw.support.Nodup) (f : ι → ℕ) :
    shade f (trim K K x) = shade f x ∧ (trim K K x).Single := by
  induction x using cell_induct with
  | gap => exact ⟨rfl,fun _ m => m.elim⟩
  | lit a b s =>
    rw [trim_lit_of fun i m => h.1 (i,b) (Multiset.mem_map_of_mem (·,b) m)]
    exact ⟨rfl,fun _ m => m.elim⟩
  | top s =>
    obtain ⟨i,⟨mi,ki⟩,un⟩ := h.2 _ rfl
    have n : (Expansion.terms (α:=ι) s).Nodup := by
      rw [ink_top] at nd; exact Multiset.Nodup.of_map _ nd
    have e : (Expansion.terms (α:=ι) s).filter (· ∈ K) = {i} := by
      refine (Multiset.Nodup.ext (n.filter _) (Multiset.nodup_singleton i)).mpr fun j => ?_
      rw [Multiset.mem_filter,Multiset.mem_singleton]
      exact ⟨fun k => un j k,fun k => k ▸ ⟨mi,ki⟩⟩
    have t : trim K K (hit ⟨top,s⟩) = hit (truth i) := by
      change (wrap (Multiset.filter (· ∈ K) (Expansion.terms (α:=ι) s))).elim (gap top)
        (fun t => hit ⟨top,t⟩) = _
      rw [e]
      exact congrArg (fun r => r.elim (gap top) fun t => hit ⟨top,t⟩)
        (wrap_terms (α:=ι) (Expansion.one i))
    rw [t]
    exact ⟨rfl,fun p m => ⟨i,m⟩⟩
  | par x y i j =>
    rw [ink_par,Multiset.nodup_add] at nd
    obtain ⟨h₁,h₂⟩ := (picked_of (lits_par _ _) (fams_par _ _)).mp h
    obtain ⟨a,b⟩ := i h₁ nd.1
    obtain ⟨c,d⟩ := j h₂ nd.2.1
    rw [trim_par]
    exact ⟨by rw [shade_par,shade_par,a,c],(single_of (fams_par _ _)).mpr ⟨b,d⟩⟩
  | tensor a b i j =>
    rw [ink_and,Multiset.nodup_add] at nd
    obtain ⟨h₁,h₂⟩ := (picked_of (lits_and _ _) (fams_and _ _)).mp h
    obtain ⟨e₁,s₁⟩ := i h₁ nd.1
    obtain ⟨e₂,s₂⟩ := j h₂ nd.2.1
    rcases trim_and K K a b with ⟨c,d,p,q,r⟩|⟨n|n,_⟩
    · rw [p] at e₁ s₁
      rw [q] at e₂ s₂
      rw [r]
      refine ⟨?_,(single_of (fams_and _ _)).mpr ⟨s₁,s₂⟩⟩
      rw [shade_and,shade_and]
      exact congrArg₂ (fun a b => hit (Perm.andVal a b)) (Cell.hit.inj e₁) (Cell.hit.inj e₂)
    · rw [n] at e₁; cases e₁
    · rw [n] at e₂; cases e₂
  | add A B s t i j =>
    have w := AddCell.plus (conj A B) s t
    rw [w.ink,Multiset.nodup_add] at nd
    obtain ⟨h₁,h₂⟩ := (picked_of w.lits (w.fams rfl)).mp h
    obtain ⟨e₁,s₁⟩ := i h₁ nd.1
    obtain ⟨e₂,s₂⟩ := j h₂ nd.2.1
    have w' := w.trim K K
    exact ⟨shade_add w' w e₁ e₂,(single_of (w'.fams (trim_ty ..))).mpr ⟨s₁,s₂⟩⟩

theorem choose_rows {l m : Row ι} (h : Chooses K l) (s : Slices K l m) (nd : (ends l).Nodup)
    (f : ι → ℕ) : shades f m = shades f l ∧ ∀ c ∈ m, c.Single := by
  have p : ∀ x ∈ l, x.Picked K := by
    intro x m
    cases x with
    | gap => exact ⟨by simp,fun _ m => m.elim⟩
    | hit v => exact (h v (List.mem_filterMap.mpr ⟨_,m,rfl⟩)).picked
  clear h
  induction s with
  | nil => exact ⟨rfl,by simp⟩
  | @cons x y l m a s ih =>
    rw [ends_cons,Multiset.nodup_add] at nd
    obtain ⟨p₁,p₂⟩ := List.forall_mem_cons.mp p
    obtain ⟨e₁,s₁⟩ := pick_trim p₁ nd.1 f
    obtain ⟨e₂,s₂⟩ := ih nd.2.1 p₂
    rw [← slice_trim a] at e₁ s₁
    exact ⟨congrArg₂ List.cons e₁ e₂,List.forall_mem_cons.mpr ⟨s₁,s₂⟩⟩

end PWS.LKStar.Units.Structural.Compound
