import ProofsWithoutSyntax.LKStarUnitECompoundFreeRun
import ProofsWithoutSyntax.LKStarUnitECompoundWeak

/-! G7e. The compound cut with units restricts to the unit-free one.

Fix unit-free sequents, premises and a residual placement. The embedded data
have the same frames, and the same calculation relates them. Every Annals
proof over an embedded target is the embedding of one, so there are no other
outputs. Nothing on the target is moved: an address keeps its formula up to
the inclusion of unit-free formulas, and each vertex keeps its address and
leaf path. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Compound.Free

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val NetAt)
open PWS.LKStar.Units.UnitFree (formula)
open PWS.LKStar.Units.Image (Site Annals JoinOK UnitOK Covers Collapse Plain row shape
  shape_formula units_formula pairs singles joins target)
open PWS.LKStar.Units.Structural.FromFree (seq annals site site_path annals_iso_iff
  Located formula_sites formula_inj)
open PWS.LKStar.Units.Structural.Image (FiniteRoots)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)

abbrev FSeq := PWS.LKStar.Perm.ASeq
abbrev FAnnals := PWS.LKStar.Image.Annals

variable {ι : Type} {Γ Δ Ω : FSeq} {i j : Addr} {A : LKStar.Formula}

/-! ## Every proof over an embedded target is embedded -/

lemma sites_apply (u : LKStar.Weak.Site Γ) : FromFree.sites Γ u = site u := rfl

/-- The unit-free proof with the same source and colours. -/
def unembed (Z : Annals (seq Γ)) : FAnnals Γ where
  W := Z.W
  C := Z.C
  colouring := Z.colouring
  h := (FromFree.sites Γ).symm ∘ Z.h
  isCograph := Z.isCograph
  isColouring := Z.isColouring
  isNice := Z.isNice
  isSkewFibration := by
    have eq (x) : site ((FromFree.sites Γ).symm (Z.h x)) = Z.h x :=
      (FromFree.sites Γ).apply_symm_apply _
    refine ⟨fun x y e => (FromFree.sites_adj _ _).mp ?_,?_⟩
    · simp only [Function.comp_apply,eq]; exact Z.isSkewFibration.1 e
    · intro u y e
      obtain ⟨w,m,n⟩ := Z.isSkewFibration.2 u (site y) (by
        have k := (FromFree.sites_adj _ _).mpr e
        simpa only [Function.comp_apply,eq] using k)
      refine ⟨w,m,fun k => n ?_⟩
      have k := (FromFree.sites_adj _ _).mpr k
      simpa only [Function.comp_apply,eq] using k
  axiomatic := by
    intro u
    have eq (x) : ((FromFree.sites Γ).symm (Z.h x)).label = (Z.h x).label :=
      (FromFree.site_label _).symm.trans (congrArg Site.label ((FromFree.sites Γ).apply_symm_apply _))
    simpa only [IsAxiomatic,Function.comp_apply,eq] using Z.axiomatic u

theorem annals_unembed (Z : Annals (seq Γ)) : (annals (unembed Z)).toData.Iso Z.toData :=
  ⟨Equiv.refl _,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,
    fun x => ((FromFree.sites Γ).apply_symm_apply (Z.h x)).symm⟩

theorem annals_onto (Z : Annals (seq Γ)) : ∃ Z' : FAnnals Γ, (annals Z').toData.Iso Z.toData :=
  ⟨_,annals_unembed Z⟩

/-! ## The image tests -/

lemma row_free (X : FAnnals Γ) (z : Addr) :
    row (annals X).h z = PWS.LKStar.Image.row X.h z := by
  funext x s
  exact propext (and_congr_right fun _ => by
    change (site (X.h x)).path = s ↔ _
    rw [site_path])

theorem join_free (X : FAnnals Γ) : JoinOK (annals X) ↔ PWS.LKStar.Image.JoinOK X := by
  constructor
  · intro h z A a
    have k := h z (formula A) (by simp [seq,a])
    rw [shape_formula,row_free] at k
    exact k
  · intro h z A a
    obtain ⟨B,b,rfl⟩ := Option.map_eq_some_iff.mp a
    rw [shape_formula,row_free]
    exact h z B b

theorem unit_free (X : FAnnals Γ) : UnitOK (annals X) := by
  intro z A a
  obtain ⟨B,_,rfl⟩ := Option.map_eq_some_iff.mp a
  exact units_formula _ _ _

theorem covers_free (X : FAnnals Γ) : Covers (annals X) ↔ PWS.LKStar.Image.Covers X :=
  forall_congr' fun z => imp_congr (by simp [seq]) Iff.rfl

theorem singles_free (X : FAnnals Γ) : singles (annals X) = 0 := by
  apply (Set.ncard_eq_zero (Set.toFinite _)).mpr
  apply Set.eq_empty_of_forall_notMem
  intro x m
  exact PWS.LKStar.Image.label_ne_one (X.h x) ((FromFree.site_label _).symm.trans m)

theorem joins_free (X : FAnnals Γ) : joins (annals X) = PWS.LKStar.Image.joins X := by
  apply finsum_congr
  intro z
  rw [row_free]
  unfold seq
  cases Γ z with
  | none => rfl
  | some A => simp only [Option.map_some,Option.getD_some,shape_formula]; rfl

/-! ## Labels and soundness of the slots -/

lemma leaf_of (A : LKStar.Formula) (t : LKStar.Tree ι A) {u : Token ι} {s : Path}
    (m : (u,s) ∈ (LKStar.extract A t).vertices) : ∃ w, LKStar.fmPath A w = s := by
  induction A generalizing u s with
  | lit a b =>
    obtain ⟨i,_,h⟩ := Multiset.mem_bind.mp m
    have h := congrArg Prod.snd (Multiset.mem_singleton.mp h)
    change s = [] at h
    subst s
    cases b <;> exact ⟨(),rfl⟩
  | conj A B i j =>
    obtain ⟨a,_,h⟩ := Multiset.mem_bind.mp m
    rcases Multiset.mem_add.mp h with h|h
    · obtain ⟨⟨u,s⟩,n,e⟩ := Multiset.mem_map.mp h
      cases e
      obtain ⟨w,rfl⟩ := i _ n
      exact ⟨.inl w,rfl⟩
    · obtain ⟨⟨u,s⟩,n,e⟩ := Multiset.mem_map.mp h
      cases e
      obtain ⟨w,rfl⟩ := j _ n
      exact ⟨.inr w,rfl⟩
  | disj A B i j =>
    have l {t : LKStar.Tree ι A} {g : Graph ι}
        (m : (u,s) ∈ (fork false (LKStar.extract A t) g).vertices)
        (o : (u,s) ∈ g.vertices.map (Prod.map id (true :: ·)) → ∃ w, LKStar.fmPath (.disj A B) w = s) :
        ∃ w, LKStar.fmPath (.disj A B) w = s := by
      rcases Multiset.mem_add.mp m with h|h
      · obtain ⟨⟨u,s⟩,n,e⟩ := Multiset.mem_map.mp h
        cases e
        obtain ⟨w,rfl⟩ := i _ n
        exact ⟨.inl w,rfl⟩
      · exact o h
    have r {t : LKStar.Tree ι B}
        (h : (u,s) ∈ (LKStar.extract B t).vertices.map (Prod.map id (true :: ·))) :
        ∃ w, LKStar.fmPath (.disj A B) w = s := by
      obtain ⟨⟨u,s⟩,n,e⟩ := Multiset.mem_map.mp h
      cases e
      obtain ⟨w,rfl⟩ := j _ n
      exact ⟨.inr w,rfl⟩
    cases t with
    | left a => exact l m fun h => by simp [Graph.empty] at h
    | right b =>
      rcases Multiset.mem_add.mp m with h|h
      · simp [Graph.empty] at h
      · exact r h
    | both a b => exact l m r

lemma pure_sites {B : Formula} (h : Pure B) :
    (⟨FG B,fmPath B⟩ : Located) = ⟨LKStar.Weak.FG (shape B),LKStar.fmPath (shape B)⟩ := by
  have k := formula_sites (shape B)
  rwa [formula_shape h] at k

lemma label_transfer {n : ι → Option ℕ} {B : Formula} {A : LKStar.Formula} {g : Graph ι}
    (e : (⟨FG B,fmPath B⟩ : Located) = ⟨LKStar.Weak.FG A,LKStar.fmPath A⟩) :
    (∀ (u : Token ι) (w : (FG B).V), (u,fmPath B w) ∈ g.vertices →
      (FG B).label w = unitLabel n u) ↔
    ∀ (u : Token ι) (w : (LKStar.Weak.FG A).V), (u,LKStar.fmPath A w) ∈ g.vertices →
      (LKStar.Weak.FG A).label w = unitLabel n u := by
  constructor
  · intro h u w m
    refine (FromFree.trans_label e w).symm.trans (h u (FromFree.transport e w) ?_)
    rwa [show fmPath B (FromFree.transport e w) = LKStar.fmPath A w from FromFree.trans_path e w]
  · intro h u w m
    obtain ⟨w,rfl⟩ := (FromFree.transport e).surjective w
    refine (FromFree.trans_label e w).trans (h u w ?_)
    rwa [show fmPath B (FromFree.transport e w) = LKStar.fmPath A w from
      FromFree.trans_path e w] at m

variable {l : List (LKStar.Perm.Val ι)} {r : List (Val ι)}

lemma toks_val (v : LKStar.Perm.Val ι) : (val v).toks = v.toks :=
  congrArg Graph.support (extract_tree _ _)
lemma toks_unval (v : Val ι) : (unval v).toks = v.toks :=
  congrArg Graph.support (extract_trim _ _)

lemma bag_val (l : List (LKStar.Perm.Val ι)) : bag (l.map val) = PWS.LKStar.Image.bag l := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    rw [List.map_cons,bag_cons,PWS.LKStar.Image.bag_cons,ih,toks_val]

lemma bag_unval (r : List (Val ι)) : PWS.LKStar.Image.bag (r.map unval) = bag r := by
  induction r with
  | nil => rfl
  | cons v l ih =>
    rw [List.map_cons,bag_cons,PWS.LKStar.Image.bag_cons,ih,toks_unval]

lemma link_val (u v : Token ι) : Link (l.map val) u v ↔ PWS.LKStar.Image.Link l u v := by
  unfold Link PWS.LKStar.Image.Link
  simp only [List.mem_map,exists_exists_and_eq_and]
  exact exists_congr fun a => and_congr_right fun _ => by
    rw [show graph (val a) = PWS.LKStar.Image.graph a from extract_tree _ _]

lemma link_unval (u v : Token ι) : PWS.LKStar.Image.Link (r.map unval) u v ↔ Link r u v := by
  unfold Link PWS.LKStar.Image.Link
  simp only [List.mem_map,exists_exists_and_eq_and]
  exact exists_congr fun a => and_congr_right fun _ => by
    rw [show PWS.LKStar.Image.graph (unval a) = graph a from extract_trim _ _]

lemma raw_val {n : ι → ℕ} (h : PWS.LKStar.Image.Raw n l) : Raw (some ∘ n) (l.map val) where
  distinct := by rw [bag_val]; exact h.distinct
  labels := by
    intro v m
    obtain ⟨a,q,rfl⟩ := List.mem_map.mp m
    refine (label_transfer (formula_sites a.1)).mpr fun u w k => ?_
    refine (h.labels a q u w ?_).trans ?_
    · rwa [show graph (val a) = PWS.LKStar.Image.graph a from extract_tree _ _] at k
    · rfl
  paired := by
    intro x m _
    rw [bag_val] at m ⊢
    exact h.paired x m
  proper := fun u v k => h.proper ((link_val u v).mp k)
  nice := by
    intro U n f k
    exact h.nice U n f (by simpa only [link_val] using k)

/-- Names occurring without constants belong to literal pairs. -/
lemma named {n : ι → Option ℕ} {v : Val ι} (p : Pure v.1) (h : Labelled n v) {x : Token ι}
    (m : x ∈ v.toks) : (n x.1).isSome := by
  obtain ⟨s,m⟩ := mem_support.mp m
  have k : (x,s) ∈ (PWS.LKStar.extract (shape v.1) (trim v.1 v.2)).vertices := by
    rw [extract_trim]; exact m
  obtain ⟨w,rfl⟩ := leaf_of _ _ k
  have e := (label_transfer (pure_sites p)).mp h x w m
  cases o : n x.1 with
  | some => rfl
  | none =>
    rw [unitLabel,o] at e
    have never (A : LKStar.Formula) (x : (LKStar.Weak.FG A).V) :
        (LKStar.Weak.FG A).label x ≠ .one := by
      induction A with
      | lit a b => cases b <;> intro e <;> cases e
      | conj A B i j | disj A B i j =>
        rcases x with x|x
        · exact i x
        · exact j x
    exact (never _ _ e).elim

lemma raw_unval {n : ι → Option ℕ} (p : ∀ v ∈ r, Pure v.1) (h : Raw n r) :
    PWS.LKStar.Image.Raw (fun i => (n i).getD 0) (r.map unval) where
  distinct := by rw [bag_unval]; exact h.distinct
  labels := by
    intro v m
    obtain ⟨a,q,rfl⟩ := List.mem_map.mp m
    intro u w k
    have k : (u,LKStar.fmPath (shape a.1) w) ∈ (graph a).vertices := by
      rwa [show PWS.LKStar.Image.graph (unval a) = graph a from extract_trim _ _] at k
    refine ((label_transfer (pure_sites (p a q))).mp (h.labels a q) u w k).trans ?_
    obtain ⟨b,e⟩ := Option.isSome_iff_exists.mp
      (named (p a q) (h.labels a q) (mem_support.mpr ⟨_,k⟩))
    obtain ⟨u,s⟩ := u
    change n u = some b at e
    cases s <;> simp [unitLabel,litLabel,e]
  paired := by
    intro x m
    rw [bag_unval] at m ⊢
    obtain ⟨v,k,q⟩ := bag_mem.mp m
    exact h.paired x m (named (p v k) (h.labels v k) q)
  proper := fun u v k => h.proper ((link_unval u v).mp k)
  nice := by
    intro U n f k
    exact h.nice U n f (by simpa only [link_unval] using k)

lemma live_cells (l : List (FCell ι)) : live (cells l) = (PWS.LKStar.Compound.live l).map val := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases x with
    | gap => exact ih
    | hit v => exact congrArg (List.cons (val v)) ih

lemma live_plains (r : Row ι) : PWS.LKStar.Compound.live (plains r) = (live r).map unval := by
  induction r with
  | nil => rfl
  | cons x l ih =>
    cases x with
    | gap => exact ih
    | hit v => exact congrArg (List.cons (unval v)) ih

theorem sound_cells {l : List (FCell ι)} (h : PWS.LKStar.Compound.Sound l) : Sound (cells l) := by
  obtain ⟨⟨n,h⟩,e⟩ := h
  refine ⟨⟨some ∘ n,?_⟩,?_⟩
  · rw [live_cells]; exact raw_val h
  · rw [live_cells]; simpa using e

theorem sound_plains {l : Rows} (c : Clean l) (h : Sound l) :
    PWS.LKStar.Compound.Sound (plains l) := by
  obtain ⟨⟨n,h⟩,e⟩ := h
  refine ⟨⟨fun i => (n i).getD 0,?_⟩,?_⟩
  · rw [live_plains]
    refine raw_unval (fun v m => ?_) h
    obtain ⟨x,m,k⟩ := List.mem_filterMap.mp m
    cases x with
    | gap => cases k
    | hit w =>
      cases k
      exact c _ (List.mem_map_of_mem (f:=Cell.ty) m)
  · rw [live_plains]; simpa using e

/-! ## Views -/

lemma toks_draw {N : PWS.LKStar.Perm.NetAt ι} {M : NetAt ι}
    (e : ∀ z, Perm.E M z = PWS.LKStar.Perm.E N z) (z : Addr) :
    Perm.toksAt M z = PWS.LKStar.Perm.toksAt N z := by
  have k := congrArg (fun g => (g.map Graph.support).getD 0) (e z)
  simp only [Perm.E,PWS.LKStar.Perm.E,Option.map_map] at k
  exact k

theorem picture_free {N : PWS.LKStar.Perm.NetAt ℕ} {M : NetAt ℕ} (X : FAnnals Γ)
    (e : ∀ z, Perm.E M z = PWS.LKStar.Perm.E N z) :
    Picture (annals X) M ↔ PWS.LKStar.Compound.Picture X N := by
  have u (v : Token ℕ) : Used M v ↔ PWS.LKStar.Image.Used N v :=
    exists_congr fun z => by rw [toks_draw e]
  have g : Perm.E M = PWS.LKStar.Perm.E N := funext e
  let s : Vertices M ≃ PWS.LKStar.Compound.Vertices N := Equiv.subtypeEquivRight u
  have r (z : Addr) (x : X.W) (p : Path) :
      row (annals X).h z x p ↔ PWS.LKStar.Image.row X.h z x p :=
    iff_of_eq (congrFun (congrFun (row_free X z) x) p)
  constructor
  · rintro ⟨f,a,b,c⟩
    refine ⟨s.symm.trans f,fun v w => ?_,fun v w => b (s.symm v) (s.symm w),fun v z p => ?_⟩
    · rw [← g]; exact a (s.symm v) (s.symm w)
    · rw [← g]; exact (c (s.symm v) z p).trans (r z _ p)
  · rintro ⟨f,a,b,c⟩
    refine ⟨s.trans f,fun v w => ?_,fun v w => b (s v) (s w),fun v z p => ?_⟩
    · rw [g]; exact a (s v) (s w)
    · rw [g]; exact (c (s v) z p).trans (r z _ p).symm

variable {zs ws : List Addr}

lemma fits_cells {l : FRows} (h : PWS.LKStar.Compound.FitsAt Γ zs l) :
    FitsAt (seq Γ) zs (cells l) := by
  unfold FitsAt
  rw [cells_ctx,show zs.map (seq Γ) = (zs.map Γ).map (Option.map formula) by
    rw [List.map_map]; rfl]
  rw [show zs.map Γ = _ from h,List.map_map,List.map_map]
  rfl

lemma fits_clean {l : Rows} (h : FitsAt (seq Γ) zs l) : Clean l := by
  intro A m
  have k : some A ∈ zs.map (seq Γ) := by rw [h]; exact List.mem_map_of_mem m
  obtain ⟨z,_,e⟩ := List.mem_map.mp k
  obtain ⟨B,_,rfl⟩ := Option.map_eq_some_iff.mp e
  exact pure_formula B

lemma fits_plains {l : Rows} (h : FitsAt (seq Γ) zs l) :
    PWS.LKStar.Compound.FitsAt Γ zs (plains l) := by
  unfold PWS.LKStar.Compound.FitsAt
  rw [plains_ctx]
  have k := congrArg (List.map (Option.map shape)) (show zs.map (seq Γ) = _ from h)
  rw [List.map_map,List.map_map] at k
  rw [List.map_map]
  refine Eq.trans (List.map_congr_left fun z _ => ?_) k
  change Γ z = ((Γ z).map formula).map shape
  cases Γ z with
  | none => rfl
  | some A => exact congrArg some (shape_formula A).symm

theorem view_cells {X : FAnnals Γ} {l : FRows} (v : PWS.LKStar.Compound.View X zs l) :
    View (annals X) zs (cells l) := by
  obtain ⟨t,N,d,p⟩ := v
  refine ⟨fits_cells t,fun z => (N z).map val,⟨?_,fun z n => by rw [d.off z n]; rfl⟩,
    (picture_free X fun z => ?_).mpr p⟩
  · rw [show zs.map (fun z => (N z).map val) = (zs.map N).map (Option.map val) by
      rw [List.map_map]; rfl,d.slots,cells,List.map_map,List.map_map]
    exact List.map_congr_left fun x _ => by cases x <;> rfl
  · change ((N z).map val).map _ = (N z).map _
    cases N z with
    | none => rfl
    | some a => exact congrArg some (extract_tree a.1 a.2)

theorem view_plains {X : FAnnals Γ} {l : Rows} (v : View (annals X) zs l) :
    PWS.LKStar.Compound.View X zs (plains l) := by
  obtain ⟨t,N,d,p⟩ := v
  refine ⟨fits_plains t,fun z => (N z).map unval,⟨?_,fun z n => by rw [d.off z n]; rfl⟩,
    (picture_free X fun z => ?_).mp p⟩
  · rw [show zs.map (fun z => (N z).map unval) = (zs.map N).map (Option.map unval) by
      rw [List.map_map]; rfl,d.slots,plains,List.map_map,List.map_map]
    exact List.map_congr_left fun x _ => by cases x <;> rfl
  · change (N z).map _ = ((N z).map unval).map _
    cases N z with
    | none => rfl
    | some a => exact congrArg some (extract_trim a.1 a.2).symm

/-! ## Frames -/

lemma none_free {z : Addr} : seq Γ z ≠ none ↔ Γ z ≠ none := by simp [seq]
lemma eq_free {z : Addr} : seq Γ z = seq Δ z ↔ Γ z = Δ z :=
  (Option.map_injective formula_inj).eq_iff

lemma some_free {z : Addr} : seq Γ z = some (formula A) ↔ Γ z = some A := by
  change (Γ z).map formula = (some A).map formula ↔ _
  exact (Option.map_injective formula_inj).eq_iff

/-- The embedded configuration is a frame exactly when the original is one.
All residual addresses are the same. -/
theorem frame_free : Frame (seq Γ) (seq Δ) (seq Ω) i j (formula A) ↔
    PWS.LKStar.Compound.Frame Γ Δ Ω i j A := by
  constructor
  · intro h
    exact ⟨some_free.mp h.first,some_free.mp (by rw [← FromFree.dual]; exact h.second),
      fun n m => eq_free.mp (h.left n (none_free.mpr m)),
      fun n m => eq_free.mp (h.right n (none_free.mpr m)),
      fun n m p q => h.apart n (none_free.mpr m) p (none_free.mpr q),
      fun m => (h.cover (none_free.mpr m)).imp (And.imp_right none_free.mp)
        (And.imp_right none_free.mp)⟩
  · intro h
    exact ⟨some_free.mpr h.first,by rw [FromFree.dual]; exact some_free.mpr h.second,
      fun n m => eq_free.mpr (h.left n (none_free.mp m)),
      fun n m => eq_free.mpr (h.right n (none_free.mp m)),
      fun n m p q => h.apart n (none_free.mp m) p (none_free.mp q),
      fun m => (h.cover (none_free.mp m)).imp (And.imp_right none_free.mpr)
        (And.imp_right none_free.mpr)⟩

lemma enumerates_free : Enumerates (seq Γ) zs ↔ PWS.LKStar.Image.Enumerates Γ zs :=
  and_congr_right fun _ => forall_congr' fun _ => iff_congr Iff.rfl none_free

theorem target_free : Target (seq Γ) ↔ PWS.LKStar.Compound.Target Γ := by
  constructor
  · rintro ⟨a,b⟩
    refine ⟨by simpa [Perm.Incomp,PWS.LKStar.Perm.Incomp,seq] using a,b.subset fun z m => ?_⟩
    exact none_free.mpr m
  · rintro ⟨a,b⟩
    exact ⟨FromFree.incomp a,b.subset fun z m => none_free.mp m⟩

/-! ## The calculation -/

variable {X : FAnnals Γ} {Y : FAnnals Δ} {Z : FAnnals Ω}

theorem large_free (f : PWS.LKStar.Compound.Frame Γ Δ Ω i j A) :
    Large graphs i j (annals X) (annals Y) (annals Z) ↔
      PWS.LKStar.Compound.Large PWS.LKStar.Compound.graphs i j X Y Z := by
  rw [operations_agree,PWS.LKStar.Compound.operations_agree]
  constructor
  · rintro ⟨zs,ws,x,l,y,m,p,q,e,d,u,s,v,t,k,w⟩
    have g := frame_free.mpr f
    have cx := fits_clean u.1
    have cy := fits_clean v.1
    have k := calculate_plains k
      (by rw [(g.tail e u.1).1,(g.swap.tail d v.1).1]) cx cy
    have w := view_plains w
    rw [plains_app] at w
    exact ⟨zs,ws,plain x,plains l,plain y,plains m,plains p,plains q,enumerates_free.mp e,
      enumerates_free.mp d,view_plains u,sound_plains cx s,view_plains v,sound_plains cy t,k,w⟩
  · rintro ⟨zs,ws,x,l,y,m,p,q,e,d,u,s,v,t,k,w⟩
    have w := view_cells w
    rw [cells_app] at w
    exact ⟨zs,ws,cell x,cells l,cell y,cells m,cells p,cells q,enumerates_free.mpr e,
      enumerates_free.mpr d,view_cells u,sound_cells s,view_cells v,sound_cells t,
      calculate_cells k,w⟩

/-- An embedded premise with a literal at the port. The two signings of the
same proof may use different wire names. -/
lemma same_free {a : ℕ} {s : Bool} (m : Γ i = some (.lit a s)) (X : FAnnals Γ) :
    Atomic.Same (Atomic.Free.port (PWS.LKStar.Atomic.Port.of X m))
      (Atomic.Port.of (annals X) (some_free (A:=.lit a s).mpr m)) :=
  ⟨rfl,rfl,iso_refl _⟩

theorem reduce_free (f : Frame (seq Γ) (seq Δ) (seq Ω) i j (formula A)) :
    Reduce f (annals X) (annals Y) (annals Z) ↔
      PWS.LKStar.Compound.Reduce (frame_free.mp f) X Y Z := by
  have g := frame_free.mp f
  cases A with
  | conj | disj => exact large_free g
  | lit a s =>
    let L := PWS.LKStar.Atomic.Port.of X g.first
    let R := PWS.LKStar.Atomic.Port.of Y (a:=a) (s:=!s) g.second
    have h : PWS.LKStar.Atomic.Frame L R Ω := g.atom X Y
    have h' := Atomic.Free.frame_iff.mpr h
    have one {L R : PWS.LKStar.Atomic.Port} (h : PWS.LKStar.Atomic.Frame L R Ω)
        (h' : Atomic.Frame (Atomic.Free.port L) (Atomic.Free.port R) (seq Ω)) :
        Go h' (annals Z) ↔ PWS.LKStar.Compound.Go h Z := by
      constructor
      · rintro ⟨k,e⟩
        have k' := Atomic.Free.allowed_iff.mp k
        exact ⟨k',(Atomic.Free.compose_free_iff h k' h' k Z).mp e⟩
      · rintro ⟨k,e⟩
        have k' := Atomic.Free.allowed_iff.mpr k
        exact ⟨k',(Atomic.Free.compose_free_iff h k h' k' Z).mpr e⟩
    change G8a (f.atom (annals X) (annals Y)) (annals Z) ↔ PWS.LKStar.Compound.G8a h Z
    refine (G8a.congr h' (f.atom (annals X) (annals Y)) (same_free g.first X)
      (same_free (a:=a) (s:=!s) g.second Y)).symm.trans (or_congr (one h h') ?_)
    exact one h.swap h'.swap

/-- All outputs over the embedded target are embedded unit-free outputs. -/
theorem outputs_free (f : Frame (seq Γ) (seq Δ) (seq Ω) i j (formula A)) (W : Annals (seq Ω)) :
    Reduce f (annals X) (annals Y) W ↔
      ∃ Z, PWS.LKStar.Compound.Reduce (frame_free.mp f) X Y Z ∧ (annals Z).toData.Iso W.toData := by
  constructor
  · intro h
    obtain ⟨Z,e⟩ := annals_onto W
    exact ⟨Z,(reduce_free f).mp (h.map (iso_refl _) (iso_refl _) (iso_symm e)),e⟩
  · rintro ⟨Z,h,e⟩
    exact ((reduce_free f).mpr h).map (iso_refl _) (iso_refl _) e

/-! ## The weak calculus

An embedded proof has no singletons, so no two vertices can be merged. -/

lemma plain_free (X : FAnnals Γ) : Plain (annals X) :=
  Units.Image.plain_of_pairs (singles_free X)

theorem weak_free (f : Frame (seq Γ) (seq Δ) (seq Ω) i j (formula A)) :
    WeakReduce f (annals X) (annals Y) (annals Z) ↔
      PWS.LKStar.Compound.Reduce (frame_free.mp f) X Y Z := by
  constructor
  · rintro ⟨U,h,k⟩
    obtain ⟨U',h,e⟩ := (outputs_free f U).mp h
    have k := k.map (iso_symm e) (iso_refl _)
    exact h.map (iso_refl _) (iso_refl _)
      ((annals_iso_iff _ _).mp ((Units.Image.collapse_self (plain_free U')).mp k))
  · intro h
    exact ⟨_,(reduce_free f).mpr h,(Units.Image.collapse_self (plain_free Z)).mpr (iso_refl _)⟩

end PWS.LKStar.Units.Structural.Compound.Free
