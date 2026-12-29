import ProofsWithoutSyntax.LKStarG6Seq

namespace PWS.LKStar.Image

open Perm (Val andVal)
open PWS.LKStar.Formula Graph
open Ports (flip)

variable {ι : Type} {name : ι → ℕ} {A B : Formula}
  {l m k : List (Val ι)} {a b v : Val ι} {x y : Token ι}

open Perm (Addr NetAt PT ASeq)
open Weak (Edge)
variable {N : NetAt ι} {S : Set ι} {z : Addr} {zs : List Addr}

/-- Occupied roots and tokens used in an addressed forest. -/
def rootsOf {V : Type} (F : Addr → Option V) := {z | F z ≠ none}
def Used (N : NetAt ι) (x : Token ι) := ∃ z, x ∈ Perm.toksAt N z
def targetOf (N : NetAt ι) : ASeq := fun z => (N z).map Sigma.fst

lemma used_iff : Used N x ↔ ∃ z a, N z = some a ∧ x ∈ a.toks := by
  constructor
  · rintro ⟨z,m⟩
    cases e : N z with
    | none => rw [Perm.toksAt_of_none e] at m; simp at m
    | some a => exact ⟨z,a,e,(Perm.toksAt_of_some e) ▸ m⟩
  · rintro ⟨z,a,e,m⟩
    exact ⟨z,(Perm.toksAt_of_some e).symm ▸ m⟩

/-- Proper colouring and the induced-matching prohibition, stated on
an edge relation in an ambient type with possibly unused wire names. -/
structure Legal (r : Token ι → Token ι → Prop) : Prop where
  proper : ∀ ⦃x y⦄, r x y → x.1 ≠ y.1
  nice : ∀ U : Set (Token ι), U.Nonempty → (∀ x ∈ U, flip x ∈ U) →
    ¬ ∀ x ∈ U, ∃! y, y ∈ U ∧ r x y

lemma legal_of_nice {r : Token ι → Token ι → Prop}
    {G : SimpleGraph (Token ι)} (h : Weak.NiceGraph G (wireColour ι))
    (e : ∀ x y, G.Adj x y ↔ r x y) : Legal r := by
  refine ⟨fun u v m t => h.2.1 t ((e _ _).mpr m),?_⟩
  intro U ne c mt
  apply h.2.2.2 U
  · intro x m
    rw [wire_class]
    constructor
    · simp
    · have k := c x m
      rcases x with ⟨i,_|_⟩ <;> simp [Set.insert_subset_iff,Ports.flip] at * <;> tauto
  · exact ⟨ne,fun u hu => by simpa only [e] using mt u hu⟩

lemma Legal.map {κ : Type} {r : Token ι → Token ι → Prop}
    {s : Token κ → Token κ → Prop} (h : Legal r)
    {f : ι → κ} (inj : Function.Injective f)
    (e : ∀ a b, s a b ↔ ∃ u v, r u v ∧ Prod.map f id u = a ∧ Prod.map f id v = b) :
    Legal s := by
  let g : Token ι → Token κ := Prod.map f id
  have ig : Function.Injective g := inj.prodMap Function.injective_id
  have eq (x y) : s (g x) (g y) ↔ r x y := by
    refine ⟨fun z => ?_,fun z => (e _ _).mpr ⟨x,y,z,rfl,rfl⟩⟩
    obtain ⟨u,v,w,a,b⟩ := (e _ _).mp z
    rwa [← ig a,← ig b]
  constructor
  · intro x y edge b
    obtain ⟨u,v,w,rfl,rfl⟩ := (e _ _).mp edge
    exact h.proper w (inj b)
  intro U ne c mat
  have range (x) (m : x ∈ U) : ∃ u, g u = x := by
    obtain ⟨y,⟨_,w⟩,_⟩ := mat x m
    obtain ⟨u,_,_,a,_⟩ := (e _ _).mp w
    exact ⟨u,a⟩
  obtain ⟨x,hx⟩ := ne
  obtain ⟨u,rfl⟩ := range _ hx
  apply h.nice (g ⁻¹' U) ⟨u,hx⟩ (fun v m => c (g v) m)
  intro a m
  obtain ⟨y,⟨my,w⟩,unique⟩ := mat (g a) m
  obtain ⟨b,rfl⟩ := range y my
  exact ⟨b,⟨my,(eq a b).mp w⟩,fun v l => ig (unique (g v) ⟨l.1,(eq _ _).mpr l.2⟩)⟩

/-- Intrinsic conditions on a finite addressed expansion forest. -/
structure Ready (name : ι → ℕ) (N : NetAt ι) : Prop where
  finite : (rootsOf N).Finite
  ne : (rootsOf N).Nonempty
  inc : Perm.Incomp N
  distinct : Perm.Distinct N Set.univ
  labels : ∀ z v, N z = some v → Labelled name v
  paired : ∀ u, Used N u → Used N (flip u)
  legal : Legal (Edge (Perm.E N))

def Enumerates {V : Type} (N : Addr → Option V) (zs : List Addr) : Prop :=
  zs.Nodup ∧ ∀ z, z ∈ zs ↔ N z ≠ none

lemma enumerate {V : Type} {N : Addr → Option V} (h : (rootsOf N).Finite) :
    ∃ zs, Enumerates N zs := by
  classical
  exact ⟨h.toFinset.toList,Finset.nodup_toList _,fun z => by simp [rootsOf]⟩

lemma Enumerates.nice (e : Enumerates N zs) (h : Perm.Incomp N) : Perm.Nice zs := by
  suffices ∀ l : List Addr, l.Nodup → (∀ z ∈ l, N z ≠ none) → Perm.Nice l from
    this zs e.1 (fun z m => (e.2 z).mp m)
  intro l
  induction l with
  | nil => exact fun _ _ => .nil
  | cons x l ih =>
    intro d m
    obtain ⟨n,g⟩ := List.nodup_cons.mp d
    obtain ⟨mx,r⟩ := List.forall_mem_cons.mp m
    refine .cons ?_ (ih g r)
    intro y my
    exact ⟨fun eq => n ((h _ _ mx (r y my) eq).symm ▸ my),
           fun eq => n ((h _ _ (r y my) mx eq) ▸ my)⟩

lemma packed_at (N : NetAt ι) (live : ∀ z ∈ zs, N z ≠ none) :
    zs.length = (tys (zs.filterMap N)).length ∧
    ∀ z ∈ zs, Perm.forestAt (fun A v => (⟨A,v⟩ : Val ι)) _ zs (pack (zs.filterMap N)) z = N z := by
  induction zs with
  | nil => exact ⟨rfl,by simp⟩
  | cons a zs ih =>
    obtain ⟨v,hv⟩ := Option.ne_none_iff_exists'.mp (live a (by simp))
    obtain ⟨len,t⟩ := ih (fun z m => live z (List.mem_cons_of_mem _ m))
    rw [List.filterMap_cons,hv]
    refine ⟨congrArg Nat.succ len,?_⟩
    intro z m
    change (if z = a then some v else Perm.forestAt _ _ zs (pack (zs.filterMap N)) z) = N z
    split
    · subst z; exact hv.symm
    · exact t z ((List.mem_cons.mp m).resolve_left (by assumption))

lemma Enumerates.pack_eq (e : Enumerates N zs) :
    zs.length = (tys (zs.filterMap N)).length ∧
    Perm.forestAt (fun A v => (⟨A,v⟩ : Val ι)) _ zs (pack (zs.filterMap N)) = N := by
  obtain ⟨d,h⟩ := packed_at N (fun z m => (e.2 z).mp m)
  refine ⟨d,funext fun z => ?_⟩
  by_cases m : z ∈ zs
  · exact h z m
  exact (Perm.forestAt_none _ d _ m).trans (not_not.mp (mt (e.2 z).mpr m)).symm

lemma member_at (h : a ∈ zs.filterMap N) : ∃ z ∈ zs, N z = some a :=
  List.mem_filterMap.mp h

lemma Enumerates.bag (e : Enumerates N zs) : x ∈ bag (zs.filterMap N) ↔ Used N x := by
  rw [bag_mem,used_iff]
  constructor
  · rintro ⟨v,hv,m⟩
    obtain ⟨z,_,k⟩ := member_at hv
    exact ⟨z,v,k,m⟩
  · rintro ⟨z,v,k,m⟩
    exact ⟨v,List.mem_filterMap.mpr ⟨z,(e.2 z).mpr (by simp [k]),k⟩,m⟩

lemma Enumerates.link (e : Enumerates N zs) :
    Link (zs.filterMap N) x y ↔ Edge (Perm.E N) x y := by
  constructor
  · rintro ⟨v,hv,m⟩
    obtain ⟨z,_,k⟩ := member_at hv
    exact ⟨z,graph v,by rw [Perm.E,k]; rfl,m⟩
  · rintro ⟨z,g,k,m⟩
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp k
    exact ⟨v,List.mem_filterMap.mpr ⟨z,(e.2 z).mpr (by simp [hv]),hv⟩,m⟩

lemma bag_distinct (d : Perm.Distinct N S) (n : zs.Nodup) :
    (bag (zs.filterMap N)).Nodup := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp n
    rw [List.filterMap_cons]
    cases e : N z with
    | none => exact ih nd
    | some v =>
      have a := d.nodup z
      rw [Perm.toksAt_of_some e] at a
      refine Multiset.nodup_add.mpr ⟨a,ih nd,Multiset.disjoint_left.mpr ?_⟩
      intro x hx k
      obtain ⟨w,mw,r⟩ := bag_mem.mp k
      obtain ⟨y,my,b⟩ := member_at mw
      have l := d.disj z y (fun eq => no (eq.symm ▸ my))
      rw [Perm.toksAt_of_some e,Perm.toksAt_of_some b] at l
      exact Multiset.disjoint_left.mp l hx r

lemma Ready.raw (h : Ready name N) (e : Enumerates N zs) : Raw name (zs.filterMap N) := by
  refine ⟨bag_distinct h.distinct e.1,?_,fun u m => e.bag.mpr (h.paired u (e.bag.mp m)),
    fun _ _ m => h.legal.proper (e.link.mp m),?_⟩
  · intro v hv
    obtain ⟨z,_,g⟩ := member_at hv
    exact h.labels z v g
  · intro U ne c m
    exact h.legal.nice U ne c (by simpa only [e.link] using m)

lemma target_incomp (h : Perm.Incomp N) : Perm.Incomp (targetOf N) := by
  simpa only [Perm.Incomp,targetOf,ne_eq,Option.map_eq_none_iff] using h

/-- Sequentialization with arbitrary addresses and an ambient set of wire labels. -/
theorem sequentialize_at (h : Ready name N) :
    ∃ (t : PT) (f : t.Wire → ι), Perm.Proves t (targetOf N) ∧
      Function.Injective f ∧ Perm.annotate t f = N ∧
      ∀ u, Used N u ↔ u.1 ∈ Set.range f := by
  obtain ⟨zs,e⟩ := enumerate h.finite
  obtain ⟨d,k⟩ := e.pack_eq
  have nc := e.nice h.inc
  obtain ⟨p,f,i,r,m⟩ := sequentialize (pack (zs.filterMap N))
    (by rw [vals_pack]; exact h.raw e) (by
      rw [vals_pack]
      obtain ⟨z,hz⟩ := h.ne
      obtain ⟨v,hv⟩ := Option.ne_none_iff_exists'.mp hz
      exact List.ne_nil_of_mem (List.mem_filterMap.mpr ⟨z,(e.2 z).mpr hz,hv⟩))
  let t := Perm.toPT p zs
  let w := Perm.toPTWire p zs
  have a : Perm.annotate t (f ∘ w) = N := by
    rw [show Perm.annotate t (f ∘ w) = _ from Perm.annotate_toPT p d nc f,r,k]
  have b : t.concl = targetOf N := by
    funext z
    rw [← Perm.fst_annotate t (f ∘ w),a]; rfl
  refine ⟨t,f ∘ w,⟨Perm.wf_toPT p d nc,b,target_incomp h.inc⟩,i.comp w.injective,a,?_⟩
  rw [vals_pack] at m
  intro u
  rw [← e.bag,m,Set.range_comp,w.range_eq_univ,Set.image_univ]

theorem sequentialize_all (h : Ready name N) (all : ∀ u, Used N u) :
    ∃ (t : PT) (f : t.Wire ≃ ι), Perm.Proves t (targetOf N) ∧ Perm.annotate t f = N := by
  obtain ⟨t,f,p,i,e,m⟩ := sequentialize_at h
  have s : Function.Surjective f := fun w => (m (w,false)).mp (all _)
  exact ⟨t,Equiv.ofBijective f ⟨i,s⟩,p,e⟩

lemma ends_extract (N : NetAt ι) (z : Addr) :
    Weak.endsAt (Perm.E N) z = Perm.toksAt N z := by
  simp only [Weak.endsAt,Perm.E,Perm.toksAt,Option.map_map]
  rfl

lemma strong_trace {t : PT} (h : t.WF) (f : t.Wire → ι) :
    Perm.E (Perm.annotate t f) = Weak.lax (Weak.strong t) (f ∘ Weak.strongWire t) :=
  (Perm.direct_eq_E h f).symm.trans (Weak.strong_lax t f).symm

lemma legal_lax {w : Weak.WPT} (h : Weak.WGood w) {f : w.Wire → ι} (i : Function.Injective f) :
    Legal (Edge (Weak.lax w f)) :=
  (legal_of_nice (Weak.source_nice h) (Weak.source_adj h)).map i
    (fun _ _ => Weak.edge_map (f := id) (j := f))

lemma roots_finite (t : PT) : (rootsOf t.concl).Finite := by
  apply (Weak.candidates (Weak.strong t)).finite_toSet.subset
  intro z m
  apply Weak.covered
  rw [Weak.strong_concl]
  exact m

lemma annotation_used {t : PT} (hw : t.WF) {f : t.Wire → ι} (i : Function.Injective f) :
    Used (Perm.annotate t f) x ↔ x.1 ∈ Set.range f := by
  constructor
  · rintro ⟨z,m⟩
    exact (Perm.distinct_annotate hw i).range z x m
  · rintro ⟨v,e⟩
    obtain ⟨z,m⟩ := Weak.end_exists ((Weak.strong_wf t).mpr hw) (f ∘ Weak.strongWire t)
      ((Weak.strongWire t).symm v) x.2
    refine ⟨z,?_⟩
    rw [← ends_extract,strong_trace hw]
    simpa only [Function.comp_apply,Equiv.apply_symm_apply,e,Prod.mk.eta] using m

/-- The converse, for arbitrary injective labels of an existing proof. -/
theorem ready_of_good {t : PT} (h : Perm.Good t) {f : t.Wire → ι} (i : Function.Injective f) :
    ∃ name : ι → ℕ, Ready name (Perm.annotate t f) := by
  have hw := (Weak.strong_good t).mpr h
  have fi := i.comp (Weak.strongWire t).injective
  let name := Function.extend (f ∘ Weak.strongWire t) (Weak.strong t).atom (fun _ => 0)
  have same : rootsOf (Perm.annotate t f) = rootsOf t.concl := by
    ext z
    simp only [rootsOf,ne_eq,Set.mem_ofPred_eq,Perm.annotate_eq_none]
  have d := Perm.distinct_annotate h.1 i
  refine ⟨name,⟨same.symm ▸ roots_finite t,?_,?_,⟨d.nodup,d.disj,fun _ _ _ => trivial⟩,
    ?_,?_,?_⟩⟩
  · rw [same]
    exact h.live
  · simpa only [Perm.Incomp,ne_eq,Perm.annotate_eq_none] using h.2
  · intro z v m u w k
    have a : Weak.At (Weak.strong t) (f ∘ Weak.strongWire t) z v.1 (graph v) := by
      constructor
      · rw [Weak.strong_concl,← Perm.fst_annotate t f,m]; rfl
      · rw [← strong_trace h.1,Perm.E,m]; rfl
    obtain ⟨w',e,g⟩ := (Weak.typed_any hw fi a).typed k
    exact (fmPath_injective _ e) ▸ g
  · intro u m
    exact (annotation_used h.1 i).mpr ((annotation_used (x := u) h.1 i).mp m)
  · rw [strong_trace h.1]
    exact legal_lax hw fi

theorem ready_iff {N : NetAt ι} :
    (∃ name, Ready name N) ↔
      ∃ (t : PT) (f : t.Wire → ι), Perm.Proves t (targetOf N) ∧
        Function.Injective f ∧ Perm.annotate t f = N := by
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨t,f,p,i,e,_⟩ := sequentialize_at h
    exact ⟨t,f,p,i,e⟩
  · rintro ⟨t,f,p,i,e⟩
    rw [← e]
    exact ready_of_good ⟨p.1,p.2.1.symm ▸ p.2.2⟩ i

/-- Place an ordered forest at a list of root addresses. -/
def place {Γ : Seq} (zs : List Addr) (n : Net ι Γ) : NetAt ι :=
  Perm.forestAt (fun A v => (⟨A,v⟩ : Val ι)) Γ zs n

lemma place_enum {Γ : Seq} (n : Net ι Γ) (d : zs.length = Γ.length) (nd : zs.Nodup) :
    Enumerates (place zs n) zs :=
  ⟨nd,fun _ => ⟨Perm.forestAt_ne_none _ d n,fun h => by
    by_contra j
    exact h (Perm.forestAt_none _ d n j)⟩⟩

lemma place_list {Γ : Seq} (n : Net ι Γ) (d : zs.length = Γ.length) (nd : zs.Nodup) :
    zs.filterMap (place zs n) = vals n := by
  induction Γ generalizing zs with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp d
    rfl
  | cons A Γ ih =>
    obtain _ | ⟨z,zs⟩ := zs
    · simp at d
    obtain ⟨h,k⟩ := List.nodup_cons.mp nd
    have eq : zs.filterMap (place (z :: zs) n) = zs.filterMap (place zs n.2) := by
      apply List.filterMap_congr
      intro a ma
      have ne : a ≠ z := fun e => h (e ▸ ma)
      simp only [place,Perm.forestAt,List.headD_cons,List.tail_cons,ne,↓reduceIte]
    rw [List.filterMap_cons,eq,ih n.2 (by simpa using d) k]
    simp only [place,Perm.forestAt,List.headD_cons,↓reduceIte,vals]

lemma raw_of_annotate {Γ : Seq} (p : Deriv Γ) {f : p.Wire → ι} (i : Function.Injective f) :
    ∃ name, Raw name (vals (annotate p f)) ∧ vals (annotate p f) ≠ [] := by
  let as := Perm.roots Γ.length
  have n : Perm.Nice as := Perm.nice_roots _
  have d : as.length = Γ.length := Perm.roots_length _
  have q := Perm.proves_erase p
  have g : Perm.Good (Perm.toPT p as) :=
    ⟨q.1,by change Perm.Incomp (Perm.erase p).concl; rw [q.2.1]; exact q.2.2⟩
  obtain ⟨name,h⟩ := ready_of_good g (i.comp (Perm.toPTWire p as).injective)
  rw [Perm.annotate_toPT p d n] at h
  have e := place_enum (annotate p f) d n.nodup
  rw [← place_list (annotate p f) d n.nodup]
  refine ⟨name,h.raw e,?_⟩
  obtain ⟨z,m⟩ := h.ne
  obtain ⟨v,mv⟩ := Option.ne_none_iff_exists'.mp m
  exact List.ne_nil_of_mem (List.mem_filterMap.mpr ⟨z,(e.2 z).mpr m,mv⟩)

theorem raw_iff_built {Γ : Seq} (n : Net ι Γ) :
    (∃ name, Raw name (vals n) ∧ vals n ≠ []) ↔
      ∃ (p : Deriv Γ) (f : p.Wire → ι), Function.Injective f ∧ annotate p f = n := by
  constructor
  · rintro ⟨_,h,k⟩
    obtain ⟨p,f,i,r,_⟩ := sequentialize _ h k
    exact ⟨p,f,i,r⟩
  · rintro ⟨p,f,i,rfl⟩
    exact raw_of_annotate p i

end PWS.LKStar.Image
