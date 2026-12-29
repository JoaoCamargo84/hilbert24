import ProofsWithoutSyntax.LKStarUnitETrim

/-! G7e. The rows left by a damaged tensor depend only on their shades.

The surviving wires of a damaged row are determined by its literal wires.
Forests with the same shade have the same survivors at every literal, and
blanking truth leaves outside tensors changes neither side. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Compound

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val NetAt)
open Cell

variable {ι κ : Type} {A B : Formula} {S T K : Set ι} {x y z c d : Cell ι} {l m : Row ι}
  {u v : Token ι} {name : ι → Option ℕ} {f g : ι → ℕ} {σ : Mask}

/-! ## Restriction and shades -/

lemma trim_congr (h : ∀ u ∈ x.lits, u.1 ∈ S ↔ u.1 ∈ T) :
    trim S Set.univ x = trim T Set.univ x := by
  induction x using cell_induct with
  | gap => rfl
  | lit a b s =>
    have e : (Expansion.terms (α:=ι) s).filter (· ∈ S) =
        (Expansion.terms (α:=ι) s).filter (· ∈ T) :=
      Multiset.filter_congr fun i m => h (i,b) (Multiset.mem_map_of_mem (·,b) m)
    change (wrap (Multiset.filter (· ∈ S) (Expansion.terms (α:=ι) s))).elim (gap (lit a b))
      (fun t => hit ⟨lit a b,t⟩) = _
    rw [e]; rfl
  | top s => rw [trim_top,trim_top]
  | par x y i j =>
    rw [lits_par] at h
    rw [trim_par,trim_par,i fun u m => h u (Multiset.mem_add.mpr (.inl m)),
      j fun u m => h u (Multiset.mem_add.mpr (.inr m))]
  | tensor a b i j =>
    rw [lits_and] at h
    have i := i fun u m => h u (Multiset.mem_add.mpr (.inl m))
    have j := j fun u m => h u (Multiset.mem_add.mpr (.inr m))
    rcases trim_and T Set.univ a b with ⟨p,q,e,g,k⟩|⟨n,k⟩
    · rw [k]; exact trim_and_hit (i.trans e) (j.trans g)
    · rw [k]; exact trim_and_gap (n.imp i.trans j.trans)
  | add A B s t i j =>
    have a := AddCell.plus _ s t
    rw [a.lits] at h
    refine (a.trim S Set.univ).unique ?_
    rw [i fun u m => h u (Multiset.mem_add.mpr (.inl m)),
      j fun u m => h u (Multiset.mem_add.mpr (.inr m))]
    exact a.trim T Set.univ

lemma trim_lit_of {a : ℕ} {b : Bool} {s : Tree ι (lit a b)}
    (h : ∀ i ∈ Expansion.terms (α:=ι) s, i ∈ S) :
    trim S T (hit ⟨lit a b,s⟩) = hit ⟨lit a b,s⟩ := by
  change (wrap (Multiset.filter (· ∈ S) (Expansion.terms (α:=ι) s))).elim (gap (lit a b))
    (fun t => hit ⟨lit a b,t⟩) = _
  rw [Multiset.filter_eq_self.mpr h]
  exact congrArg (fun r => r.elim (gap (lit a b)) fun t => hit ⟨lit a b,t⟩)
    (wrap_terms (α:=ι) s)

lemma trim_univ (x : Cell ι) : trim Set.univ Set.univ x = x := by
  induction x using cell_induct with
  | gap => rfl
  | lit a b s =>
    exact trim_lit_of fun i _ => Set.mem_univ i
  | top s => exact trim_top s
  | par x y i j => rw [trim_par,i,j]
  | tensor a b i j => exact trim_and_hit i j
  | add A B s t i j =>
    have a := (AddCell.plus _ s t).trim Set.univ Set.univ
    rw [i,j] at a
    exact a.unique (.plus _ s t)

lemma trim_wipe (σ : Mask) (x : Cell ι) :
    trim S Set.univ (wipe σ x) = wipe σ (trim S Set.univ x) := by
  induction x using cell_induct generalizing σ with
  | gap => rfl
  | lit | tensor | add =>
    refine Eq.symm (wipe_solid ?_ ?_) <;> rw [trim_ty]
    · exact fun _ _ h => nomatch h
    · exact fun h => nomatch h
  | top s => rw [trim_top,wipe_top]; split <;> simp
  | par x y i j => rw [wipe_par,trim_par,trim_par,wipe_par,i,j]

/-- Away from disjunctions and truth, a sum of shades is a sum. -/
lemma AddCell.solid (h : AddCell x y z) (n : ∀ A B, x.ty ≠ disj A B) (t : x.ty ≠ top)
    (f : ι → ℕ) : AddCell (Compound.shade f x) (Compound.shade f y) (Compound.shade f z) := by
  cases h with
  | left => have := AddCell.left (Compound.shade f y); rwa [shade_ty] at this
  | right => have := AddCell.right (Compound.shade f x); rwa [shade_ty] at this
  | plus C r s =>
    cases C with
    | top => exact (t rfl).elim
    | bot => exact Empty.elim r
    | disj A B => exact (n A B rfl).elim
    | lit a b =>
      have e : dye f (lit a b) (Atomic.glue _ r s) = Atomic.glue _ (dye f _ r) (dye f _ s) :=
        exp_ext (Multiset.map_add ..)
      change AddCell _ _ (hit ⟨_,_⟩)
      rw [e]; exact .plus ..
    | conj A B =>
      have e : dye f (conj A B) (Atomic.glue _ r s) = Atomic.glue _ (dye f _ r) (dye f _ s) :=
        exp_ext (Multiset.map_add ..)
      change AddCell _ _ (hit ⟨_,_⟩)
      rw [e]; exact .plus ..

theorem shade_trim (f : ι → ℕ) (S : Set ℕ) (x : Cell ι) :
    shade f (trim (f ⁻¹' S) Set.univ x) = trim S Set.univ (shade f x) := by
  have sum {x y z : Cell ι} (a : AddCell x y z) (n : ∀ A B, x.ty ≠ disj A B) (t : x.ty ≠ top)
      (i : shade f (trim (f ⁻¹' S) Set.univ x) = trim S Set.univ (shade f x))
      (j : shade f (trim (f ⁻¹' S) Set.univ y) = trim S Set.univ (shade f y)) :
      shade f (trim (f ⁻¹' S) Set.univ z) = trim S Set.univ (shade f z) := by
    have b := (a.trim (f ⁻¹' S) Set.univ).solid (by simpa using n) (by simpa using t) f
    rw [i,j] at b
    exact b.unique ((a.solid n t f).trim S Set.univ)
  induction x using cell_induct with
  | gap => rfl
  | lit a b s =>
    change Expansion ι at s
    obtain ⟨q,rfl⟩ := Perm.Bracket.ofExpansion s
    induction q with
    | leaf i =>
      change shade f (trim _ _ (hit (atom a b i))) = trim _ _ (hit (atom a b (f i)))
      rw [trim_atom,trim_atom]
      by_cases h : f i ∈ S
      · rw [ite_eq_left h,ite_eq_left (show i ∈ f ⁻¹' S from h)]; rfl
      · rw [ite_eq_right h,ite_eq_right (show i ∉ f ⁻¹' S from h)]; rfl
    | node p q i j =>
      exact sum (AddCell.plus (lit a b) p.total q.total) (fun _ _ h => nomatch h)
        (fun h => nomatch h) i j
  | top s => rw [trim_top]; exact (trim_top _).symm
  | par x y i j => rw [trim_par,shade_par,shade_par,trim_par,i,j]
  | tensor a b i j =>
    rw [shade_and]
    rcases trim_and (f ⁻¹' S) Set.univ a b with ⟨p,q,e,g,k⟩|⟨n,k⟩
    · rw [e] at i; rw [g] at j
      rw [k,shade_and]
      exact (trim_and_hit i.symm j.symm).symm
    · rw [k]
      refine Eq.symm (trim_and_gap (a:=⟨a.1,dye f a.1 a.2⟩) (b:=⟨b.1,dye f b.1 b.2⟩)
        (n.imp (fun n => ?_) fun n => ?_))
      · rw [n] at i; exact i.symm
      · rw [n] at j; exact j.symm
  | add A B s t i j =>
    exact sum (AddCell.plus (conj A B) s t) (fun _ _ h => nomatch h) (fun h => nomatch h) i j

/-! ## Names of literal wires -/

/-- The labels of a live slot agree with the names. -/
def Named (name : ι → Option ℕ) (x : Cell ι) : Prop := ∀ v, x.val = some v → Labelled name v

lemma Named.gap (A : Formula) : Named name (gap A) := fun _ e => nomatch e

lemma Named.hit {a : Val ι} (h : Labelled name a) : Named name (hit a) :=
  fun _ e => Option.some.inj e ▸ h

lemma Named.pair (h : Named name (par x y)) : Named name x ∧ Named name y := by
  rcases x with A|a <;> rcases y with B|b
  · exact ⟨.gap _,.gap _⟩
  · exact ⟨.gap _,.hit (h _ rfl).right⟩
  · exact ⟨.hit (h _ rfl).left,.gap _⟩
  · exact ⟨.hit (h _ rfl).both.1,.hit (h _ rfl).both.2⟩

lemma Named.and {a b : Val ι} (h : Named name (Cell.hit (Perm.andVal a b))) :
    Named name (Cell.hit a) ∧ Named name (Cell.hit b) :=
  ⟨.hit (h _ rfl).and_left,.hit (h _ rfl).and_right⟩

lemma Named.sum {C : Formula} {s t : Tree ι C}
    (h : Named name (Cell.hit ⟨C,Atomic.glue C s t⟩)) :
    Named name (Cell.hit ⟨C,s⟩) ∧ Named name (Cell.hit ⟨C,t⟩) := by
  have h := h _ rfl
  have e : graph ⟨C,Atomic.glue C s t⟩ = _ := (AddCell.plus C s t).draw
  unfold Labelled at h
  rw [e] at h
  exact ⟨.hit fun u w m => h u w (Multiset.mem_add.mpr (.inl m)),
    .hit fun u w m => h u w (Multiset.mem_add.mpr (.inr m))⟩

/-- Induction down to single wires. -/
theorem cell_rec {P : Cell ι → Prop} (gap : ∀ A, P (gap A))
    (atom : ∀ a b i, P (hit (atom a b i))) (truth : ∀ i, P (hit (truth i)))
    (par : ∀ x y, P x → P y → P (par x y))
    (tensor : ∀ a b, P (hit a) → P (hit b) → P (hit (Perm.andVal a b)))
    (add : ∀ C (s t : Tree ι C), P (hit ⟨_,s⟩) → P (hit ⟨_,t⟩) →
      P (hit ⟨_,Atomic.glue _ s t⟩)) (x : Cell ι) : P x := by
  induction x using cell_induct with
  | gap A => exact gap A
  | lit a b s =>
    change Expansion ι at s
    obtain ⟨q,rfl⟩ := Perm.Bracket.ofExpansion s
    induction q with
    | leaf i => exact atom a b i
    | node p q i j => exact add (lit a b) _ _ i j
  | top s =>
    change Expansion ι at s
    obtain ⟨q,rfl⟩ := Perm.Bracket.ofExpansion s
    induction q with
    | leaf i => exact truth i
    | node p q i j => exact add top _ _ i j
  | par x y i j => exact par x y i j
  | tensor a b i j => exact tensor a b i j
  | add A B s t i j => exact add _ s t i j

lemma lits_atom (a : ℕ) (b : Bool) (i : ι) : (hit (atom a b i)).lits = {(i,b)} := rfl

lemma lits_truth (i : ι) : (hit (truth i)).lits = 0 := rfl

lemma ink_atom (a : ℕ) (b : Bool) (i : ι) : (hit (atom a b i)).draw.support = {(i,b)} :=
  ink_lit a b (Expansion.one i)

lemma ink_truth (i : ι) : (hit (truth i)).draw.support = {(i,false)} :=
  ink_top (Expansion.one i)

lemma named_lit (h : Named name x) (m : u ∈ x.lits) : name u.1 ≠ none := by
  induction x using cell_rec with
  | gap => simp at m
  | atom a b i =>
    rw [lits_atom,Multiset.mem_singleton] at m
    subst m
    rw [(h _ rfl).atom_name]; exact Option.some_ne_none _
  | truth i => rw [lits_truth] at m; exact (Multiset.notMem_zero _ m).elim
  | par x y i j =>
    rw [lits_par] at m
    exact (Multiset.mem_add.mp m).elim (i h.pair.1) (j h.pair.2)
  | tensor a b i j =>
    rw [lits_and] at m
    exact (Multiset.mem_add.mp m).elim (i h.and.1) (j h.and.2)
  | add C s t i j =>
    rw [(AddCell.plus C s t).lits] at m
    exact (Multiset.mem_add.mp m).elim (i h.sum.1) (j h.sum.2)

/-- Every remaining token is a literal token or a truth token. -/
lemma named_trim (h : Named name x) (m : u ∈ (trim S T x).draw.support) :
    u ∈ (trim S T x).lits ∨ name u.1 = none ∧ u.2 = false := by
  induction x using cell_rec with
  | gap => exact (Multiset.notMem_zero _ m).elim
  | atom a b i =>
    by_cases k : i ∈ S
    · rw [trim_atom,ite_eq_left k,ink_atom] at m
      rw [trim_atom,ite_eq_left k]; exact .inl m
    · rw [trim_atom,ite_eq_right k] at m; exact (Multiset.notMem_zero _ m).elim
  | truth i =>
    have m := ink_trim m
    rw [ink_truth,Multiset.mem_singleton] at m
    subst m
    exact .inr ⟨(h _ rfl).truth_name,rfl⟩
  | par x y i j =>
    rw [trim_par,ink_par] at m
    rw [trim_par,lits_par]
    rcases Multiset.mem_add.mp m with m|m
    · exact (i h.pair.1 m).imp_left fun m => Multiset.mem_add.mpr (.inl m)
    · exact (j h.pair.2 m).imp_left fun m => Multiset.mem_add.mpr (.inr m)
  | tensor a b i j =>
    rcases trim_and S T a b with ⟨c,d,e,g,k⟩|⟨_,k⟩
    · rw [e] at i; rw [g] at j
      rw [k,ink_and] at m
      rw [k,lits_and]
      rcases Multiset.mem_add.mp m with m|m
      · exact (i h.and.1 m).imp_left fun m => Multiset.mem_add.mpr (.inl m)
      · exact (j h.and.2 m).imp_left fun m => Multiset.mem_add.mpr (.inr m)
    · rw [k] at m; exact (Multiset.notMem_zero _ m).elim
  | add C s t i j =>
    have a := (AddCell.plus C s t).trim S T
    rw [a.ink] at m
    rw [a.lits]
    rcases Multiset.mem_add.mp m with m|m
    · exact (i h.sum.1 m).imp_left fun m => Multiset.mem_add.mpr (.inl m)
    · exact (j h.sum.2 m).imp_left fun m => Multiset.mem_add.mpr (.inr m)

lemma named_ink (h : Named name x) (m : u ∈ x.draw.support) :
    u ∈ x.lits ∨ name u.1 = none ∧ u.2 = false := by
  have := named_trim (S:=Set.univ) (T:=Set.univ) h (u:=u)
  rw [trim_univ] at this
  exact this m

/-! ## Stable sets of literal wires -/

/-- A stable set avoids the lost slot, and its literal wires survive the
restriction of every other slot to it. -/
def Stable (S : Set ι) (x : Cell ι) (l : Row ι) : Prop :=
  (∀ u ∈ x.lits, u.1 ∉ S) ∧
    ∀ c ∈ l, ∀ u ∈ c.lits, u.1 ∈ S → u ∈ (trim S Set.univ c).lits

/-- All wires which remain after restriction to S. -/
def remains (S : Set ι) (l : Row ι) : Set ι :=
  {i | ∃ c ∈ l, ∃ u ∈ (trim S Set.univ c).draw.support, u.1 = i}

lemma ends_mem (m : c ∈ l) (h : u ∈ c.draw.support) : u ∈ ends l := by
  induction l with
  | nil => cases m
  | cons x l ih =>
    rw [ends_cons,Multiset.mem_add]
    rcases List.mem_cons.mp m with rfl|m
    · exact .inl h
    · exact .inr (ih m)

lemma ends_nd (m : c ∈ l) (h : (ends l).Nodup) : c.draw.support.Nodup := by
  induction l with
  | nil => cases m
  | cons x l ih =>
    rw [ends_cons,Multiset.nodup_add] at h
    rcases List.mem_cons.mp m with rfl|m
    · exact h.1
    · exact ih m h.2.1

/-- A token lies in one slot only. -/
lemma ends_once (h : (ends l).Nodup) (a : c ∈ l) (b : d ∈ l) (p : u ∈ c.draw.support)
    (q : u ∈ d.draw.support) : c = d := by
  induction l with
  | nil => cases a
  | cons x l ih =>
    rw [ends_cons,Multiset.nodup_add] at h
    have no {v : Token ι} (a : v ∈ x.draw.support) (b : v ∈ ends l) : False :=
      Multiset.disjoint_left.mp h.2.2 a b
    rcases List.mem_cons.mp a with e|a' <;> rcases List.mem_cons.mp b with e'|b'
    · exact e.trans e'.symm
    · exact (no (e ▸ p) (ends_mem b' q)).elim
    · exact (no (e' ▸ q) (ends_mem a' p)).elim
    · exact ih h.2.1 a' b'

lemma sound_named (h : Raw name (live l)) (m : c ∈ l) : Named name c := fun v e =>
  h.labels v (List.mem_filterMap.mpr ⟨c,m,e⟩)

theorem Stable.closed (s : Stable S x l) (h : Sound (x :: l)) :
    ClosedAway x l (remains S l) := by
  obtain ⟨name,r⟩ := h.raw
  have nd := h.nd
  rw [ends_cons,Multiset.nodup_add] at nd
  have nx : Named name x := sound_named r (List.mem_cons_self ..)
  have nl {c} (m : c ∈ l) : Named name c := sound_named r (List.mem_cons_of_mem _ m)
  refine ⟨fun t => ?_,fun c m => ?_⟩
  · obtain ⟨u,a,c,m,v,b,e⟩ := touch_iff.mp t
    rcases named_trim (nl m) b with q|⟨q,k⟩
    · have some := named_lit (nl m) (lits_trim q).1
      rcases named_ink nx a with a|⟨a,_⟩
      · exact s.1 u a (e ▸ (lits_trim q).2)
      · exact some (e ▸ a)
    · rcases named_ink nx a with a|⟨_,a'⟩
      · exact named_lit nx a (e ▸ q)
      · have : v = u := Prod.ext e (k.trans a'.symm)
        subst this
        exact Multiset.disjoint_left.mp nd.2.2 a (ends_mem m (ink_trim b))
  · refine balanced_trim (S:=S) (ends_nd m nd.2.1) (fun u a => ⟨c,m,u,a,rfl⟩) fun u a k => ?_
    obtain ⟨d,n,v,b,e⟩ := k
    rcases named_trim (nl n) b with q|⟨q,k⟩
    · have some := named_lit (nl n) (lits_trim q).1
      rcases named_ink (nl m) a with a|⟨a,_⟩
      · exact lits_ink (s.2 c m u a (e ▸ (lits_trim q).2))
      · exact (some (e ▸ a)).elim
    · rcases named_ink (nl m) a with a|⟨_,a'⟩
      · exact (named_lit (nl m) a (e ▸ q)).elim
      · have : v = u := Prod.ext e (k.trans a'.symm)
        subst this
        rwa [ends_once nd.2.1 m n a (ink_trim b)]

theorem Stable.survives (s : Stable S x l) (h : Sound (x :: l)) (m : c ∈ l) (a : u ∈ c.lits)
    (b : u.1 ∈ S) : u.1 ∈ survivor x l :=
  (survivor_greatest x l).2 _ (s.closed h) ⟨c,m,u,lits_ink (s.2 c m u a b),rfl⟩

theorem survivor_stable (x : Cell ι) (l : Row ι) : Stable (survivor x l) x l := by
  obtain ⟨a,b⟩ := (survivor_greatest x l).1
  exact ⟨fun u m k => a (touch_iff.mpr ⟨u,lits_ink m,k⟩),fun c m u h k => trim_keeps (b c m) h k⟩

/-- Pruning computed from the literal wires of the survivor. -/
theorem prune_trim (h : Sound (x :: l)) (p : Prune x l m) :
    m = l.map (trim (survivor x l) Set.univ) := by
  have c := (survivor_greatest x l).2 _ ((survivor_stable x l).closed h)
  have e : l.map (trim (survivor x l) Set.univ) =
      l.map (trim (survivor x l) (survivor x l)) :=
    List.map_congr_left fun d m => (trim_same fun u a => c ⟨d,m,u,a,rfl⟩).symm
  rw [e]
  change Slices _ _ _ at p
  generalize survivor x l = K at p
  clear h c e
  induction p with
  | nil => rfl
  | cons a _ ih => exact congrArg₂ List.cons (slice_trim a) ih

/-! ## Survivors of two forests with the same shade -/

lemma Stable.move {f : ι → ℕ} {g : κ → ℕ} (hf : Function.Injective f)
    (hg : Function.Injective g) {x : Cell ι} {l : Row ι} {x' : Cell κ} {l' : Row κ} {S : Set ι}
    (e : shade f x = shade g x')
    (a : ∀ c' ∈ l', ∃ c ∈ l, ∃ σ τ, shade f (wipe σ c) = shade g (wipe τ c'))
    (s : Stable S x l) : Stable (g ⁻¹' (f '' S)) x' l' := by
  constructor
  · rintro u m ⟨k,ks,ke⟩
    have m := Multiset.mem_map_of_mem (Prod.map g id) m
    rw [← lits_shade,← e,lits_shade] at m
    obtain ⟨v,n,h⟩ := Multiset.mem_map.mp m
    have : f v.1 = f k := (congrArg Prod.fst h).trans ke.symm
    exact s.1 v n (hf this ▸ ks)
  · rintro c' m' u m ⟨k,ks,ke⟩
    obtain ⟨c,mc,σ,τ,h⟩ := a c' m'
    have m := Multiset.mem_map_of_mem (Prod.map g id) m
    rw [← lits_wipe τ,← lits_shade,← h,lits_shade,lits_wipe] at m
    obtain ⟨v,n,q⟩ := Multiset.mem_map.mp m
    have w : v.1 = k := hf ((congrArg Prod.fst q).trans ke.symm)
    have n := Multiset.mem_map_of_mem (Prod.map f id) (s.2 c mc v n (w ▸ ks))
    rw [q,← lits_wipe σ,← trim_wipe,← lits_shade] at n
    have pre : f ⁻¹' (f '' S) = S := Set.preimage_image_eq S hf
    have t : shade f (trim S Set.univ (wipe σ c)) =
        shade g (trim (g ⁻¹' (f '' S)) Set.univ (wipe τ c')) := by
      rw [shade_trim,← h,← shade_trim,pre]
    rw [t,lits_shade,trim_wipe,lits_wipe] at n
    obtain ⟨w,n,q⟩ := Multiset.mem_map.mp n
    have : w = u := Prod.ext (hg (congrArg Prod.fst q)) (show w.2 = u.2 from (congrArg Prod.snd q :))
    exact this ▸ n

theorem survivors_agree {f : ι → ℕ} {g : κ → ℕ} (hf : Function.Injective f)
    (hg : Function.Injective g) {x : Cell ι} {l : Row ι} {x' : Cell κ} {l' : Row κ}
    (h : Sound (x :: l)) (h' : Sound (x' :: l')) (e : shade f x = shade g x')
    (a : ∀ c ∈ l, ∃ c' ∈ l', ∃ σ, shade f (wipe σ c) = shade g c')
    (b : ∀ c' ∈ l', ∃ c ∈ l, ∃ σ, shade f (wipe σ c) = shade g c')
    {c : Cell ι} {c' : Cell κ} {σ : Mask} (m : c ∈ l) (m' : c' ∈ l')
    (q : shade f (wipe σ c) = shade g c') :
    shade f (wipe σ (trim (survivor x l) Set.univ c)) =
      shade g (trim (survivor x' l') Set.univ c') := by
  have s := (survivor_stable x l).move hf hg (l':=l') e fun c' m' => by
    obtain ⟨c,m,σ,q⟩ := b c' m'
    exact ⟨c,m,σ,Mask.none,by rw [wipe_none]; exact q⟩
  have t := (survivor_stable x' l').move hg hf (l':=l) e.symm fun c m => by
    obtain ⟨c',m',σ,q⟩ := a c m
    exact ⟨c',m',Mask.none,σ,by rw [wipe_none]; exact q.symm⟩
  have w : trim (survivor x' l') Set.univ c' =
      trim (g ⁻¹' (f '' survivor x l)) Set.univ c' := by
    refine trim_congr fun u n => ⟨fun k => ?_,fun k => s.survives h' m' n k⟩
    have n := Multiset.mem_map_of_mem (Prod.map g id) n
    rw [← lits_shade,← q,lits_shade,lits_wipe] at n
    obtain ⟨v,n,r⟩ := Multiset.mem_map.mp n
    have r : f v.1 = g u.1 := congrArg Prod.fst r
    exact ⟨v.1,t.survives h m n ⟨u.1,k,r.symm⟩,r⟩
  rw [w,shade_trim,← q,← shade_trim,Set.preimage_image_eq _ hf,trim_wipe]

/-! ## Rows -/

/-- Shades slot by slot. -/
def shades (f : ι → ℕ) (l : Row ι) : Rows := l.map (shade f)

/-- Blank truth leaves slot by slot. Slots without a mask are kept. -/
def wipes : List Mask → Row ι → Row ι
  | [],l => l
  | _ :: _,[] => []
  | σ :: s,x :: l => wipe σ x :: wipes s l

@[simp] lemma shades_nil (f : ι → ℕ) : shades f [] = [] := rfl

@[simp] lemma shades_cons (f : ι → ℕ) (x : Cell ι) (l : Row ι) :
    shades f (x :: l) = shade f x :: shades f l := rfl

@[simp] lemma shades_app (f : ι → ℕ) (l m : Row ι) :
    shades f (l ++ m) = shades f l ++ shades f m := List.map_append

@[simp] lemma wipes_nil (l : Row ι) : wipes [] l = l := by cases l <;> rfl

@[simp] lemma wipes_empty (s : List Mask) : wipes s ([] : Row ι) = [] := by cases s <;> rfl

@[simp] lemma wipes_cons (σ : Mask) (s : List Mask) (x : Cell ι) (l : Row ι) :
    wipes (σ :: s) (x :: l) = wipe σ x :: wipes s l := rfl

lemma shades_ctx (f : ι → ℕ) (l : Row ι) : ctx (shades f l) = ctx l := by
  induction l with
  | nil => rfl
  | cons x l ih => exact congrArg₂ List.cons (shade_ty f x) ih

@[simp] lemma wipes_ctx (s : List Mask) (l : Row ι) : ctx (wipes s l) = ctx l := by
  induction l generalizing s with
  | nil => simp
  | cons x l ih => cases s with
    | nil => rfl
    | cons σ s => exact congrArg₂ List.cons (wipe_ty σ x) (ih s)

lemma shades_wipes (f : ι → ℕ) (s : List Mask) (l : Row ι) :
    shades f (wipes s l) = wipes s (shades f l) := by
  induction l generalizing s with
  | nil => simp
  | cons x l ih => cases s with
    | nil => simp
    | cons σ s => exact congrArg₂ List.cons (shade_wipe f σ x) (ih s)

lemma wipes_app {s t : List Mask} {l m : Row ι} (h : s.length = l.length) :
    wipes (s ++ t) (l ++ m) = wipes s l ++ wipes t m := by
  induction l generalizing s with
  | nil => cases s with
    | nil => simp
    | cons => cases h
  | cons x l ih => cases s with
    | nil => cases h
    | cons σ s => exact congrArg _ (ih (Nat.succ.inj h))

lemma wipes_blanks (s : List Mask) (Δ : Seq) : wipes s (blanks (ι:=ι) Δ) = blanks Δ := by
  induction Δ generalizing s with
  | nil => exact wipes_empty s
  | cons A Δ ih => cases s with
    | nil => rfl
    | cons σ s => exact congrArg _ (ih s)

lemma shades_ctx_eq {f : ι → ℕ} {g : κ → ℕ} {l : Row ι} {m : Row κ}
    (h : shades f l = shades g m) : ctx l = ctx m := by
  rw [← shades_ctx f,h,shades_ctx]

/-- Matched rows give a matched slot on both sides. -/
lemma shades_match {f : ι → ℕ} {g : κ → ℕ} {s : List Mask} {l : Row ι} {l' : Row κ}
    (h : shades f (wipes s l) = shades g l') :
    (∀ c ∈ l, ∃ c' ∈ l', ∃ σ, shade f (wipe σ c) = shade g c') ∧
      ∀ c' ∈ l', ∃ c ∈ l, ∃ σ, shade f (wipe σ c) = shade g c' := by
  induction l generalizing s l' with
  | nil =>
    cases l' with
    | nil => simp
    | cons => rw [wipes_empty] at h; cases h
  | cons x l ih =>
    obtain ⟨σ,t,e⟩ : ∃ σ t, wipes s (x :: l) = wipe σ x :: wipes t l := by
      cases s with
      | nil => exact ⟨Mask.none,[],by simp⟩
      | cons σ t => exact ⟨σ,t,rfl⟩
    rw [e] at h
    cases l' with
    | nil => cases h
    | cons y l' =>
      obtain ⟨a,b⟩ := List.cons.inj h
      obtain ⟨p,q⟩ := ih b
      constructor
      · intro c m
        rcases List.mem_cons.mp m with rfl|m
        · exact ⟨y,List.mem_cons_self ..,σ,a⟩
        · obtain ⟨c',n,r⟩ := p c m; exact ⟨c',List.mem_cons_of_mem _ n,r⟩
      · intro c m
        rcases List.mem_cons.mp m with rfl|m
        · exact ⟨x,List.mem_cons_self ..,σ,a⟩
        · obtain ⟨c',n,r⟩ := q c m; exact ⟨c',List.mem_cons_of_mem _ n,r⟩

/-- Rows with the same shade are pruned to rows with the same shade. Blanking
truth leaves outside tensors commutes with pruning. -/
theorem prune_shade {f : ι → ℕ} {g : κ → ℕ} (hf : Function.Injective f)
    (hg : Function.Injective g) {x : Cell ι} {l m : Row ι} {x' : Cell κ} {l' m' : Row κ}
    {s : List Mask} (h : Sound (x :: l)) (h' : Sound (x' :: l')) (e : shade f x = shade g x')
    (a : shades f (wipes s l) = shades g l') (p : Prune x l m) (p' : Prune x' l' m') :
    shades f (wipes s m) = shades g m' := by
  obtain ⟨b₁,b₂⟩ := shades_match a
  have key {c c' σ} := survivors_agree hf hg h h' e b₁ b₂ (c:=c) (c':=c') (σ:=σ)
  rw [prune_trim h p,prune_trim h' p']
  generalize trim (survivor x l) Set.univ = T at key
  generalize trim (survivor x' l') Set.univ = T' at key
  clear b₁ b₂ h h' e p p'
  induction l generalizing s l' with
  | nil =>
    cases l' with
    | nil => simp
    | cons => rw [wipes_empty] at a; cases a
  | cons y l ih =>
    cases l' with
    | nil => cases s <;> cases a
    | cons y' l' =>
      cases s with
      | nil =>
        obtain ⟨a,b⟩ := List.cons.inj a
        refine congrArg₂ List.cons ?_ ?_
        · have := key (σ:=Mask.none) (List.mem_cons_self ..) (List.mem_cons_self ..)
            (by rw [wipe_none]; exact a)
          rwa [wipe_none] at this
        · have := ih (s:=[]) (l':=l') (by rw [wipes_nil]; exact b)
            fun m m' => key (List.mem_cons_of_mem _ m) (List.mem_cons_of_mem _ m')
          rw [wipes_nil] at this; exact this
      | cons σ s =>
        obtain ⟨a,b⟩ := List.cons.inj a
        exact congrArg₂ List.cons (key (List.mem_cons_self ..) (List.mem_cons_self ..) a)
          (ih b fun m m' => key (List.mem_cons_of_mem _ m) (List.mem_cons_of_mem _ m'))

lemma balanced_full (x : Cell ι) : Balanced Set.univ x := by
  induction x using cell_induct with
  | gap | lit | top => exact fun _ m => m.elim
  | par x y i j => exact (balanced_par x y).mpr ⟨i,j⟩
  | tensor a b i j =>
    obtain ⟨u,m⟩ := ink_live a
    obtain ⟨v,n⟩ := ink_live b
    exact (balanced_tensor a b).mpr ⟨i,j,iff_of_true ⟨u,m,Set.mem_univ _⟩ ⟨v,n,Set.mem_univ _⟩⟩
  | add A B s t i j => exact (balanced_sum (.plus _ s t)).mpr ⟨i,j⟩

/-- Nothing is lost next to an empty slot. -/
lemma prune_gap {A : Formula} (h : Sound l) (p : Prune (gap A) l m) : m = l := by
  have c : ClosedAway (gap A) l Set.univ := by
    refine ⟨fun t => ?_,fun y _ => balanced_full y⟩
    obtain ⟨u,a,_⟩ := touch_iff.mp t
    exact Multiset.notMem_zero _ a
  have e : survivor (gap A) l = Set.univ :=
    Set.eq_univ_of_univ_subset ((survivor_greatest _ _).2 _ c)
  rw [prune_trim (h.gap A) p,e]
  exact List.map_id'' trim_univ l

end PWS.LKStar.Units.Structural.Compound
