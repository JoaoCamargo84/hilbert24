import ProofsWithoutSyntax.LKStarUnitEMass

/-! G7e. Forests of actual proofs satisfy the wide sequentialization test.

This is the converse of the reconstruction of G7d, for arbitrary injective
labels. The type of names may contain names used by no axiom. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Wide

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Image (Site Annals Signing Matches)
open PWS.LKStar.Units.Structural.Perm (Addr ASeq NetAt Val PT)
open PWS.LKStar.Image (hit hit_recs recs Legal)
open PWS.LKStar.Weak (Edge Record)
open Ports (flip)

variable {ι κ : Type} {Γ : ASeq} {X : Annals Γ} {z : Addr} {N : NetAt ι} {t : PT}
  {name : ι → Option ℕ} {f : ι → κ} {u v : Token ι} {s : Path}

/-! ## Names that are not used -/

def spread (f : ι → κ) (name : ι → Option ℕ) : κ → Option ℕ :=
  Function.extend f name (fun _ => none)

lemma spread_at (i : Function.Injective f) (w : ι) : spread f name (f w) = name w :=
  i.extend_apply _ _ _

lemma graph_rename (v : Val ι) (f : ι → κ) : graph (v.rename f) = (graph v).rename f :=
  (extract_rename f v.1 v.2).symm

lemma toks_rename (v : Val ι) (f : ι → κ) : (v.rename f).toks = v.toks.map (Prod.map f id) := by
  change (graph (v.rename f)).support = Multiset.map (Prod.map f id) (graph v).support
  rw [graph_rename]
  simp only [support,Graph.rename,Multiset.map_map]
  rfl

lemma Labelled.rename {v : Val ι} (h : Labelled name v) (i : Function.Injective f) :
    Labelled (spread f name) (v.rename f) := by
  intro u w m
  rw [graph_rename] at m
  obtain ⟨⟨⟨x,b⟩,p⟩,a,e⟩ := Multiset.mem_map.mp m
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  refine (h (x,b) w a).trans ?_
  change unitLabel name (x,b) = unitLabel (spread f name) (f x,b)
  simp only [unitLabel,spread_at i]

def move (f : ι → κ) (N : NetAt ι) : NetAt κ := fun z => (N z).map (Val.rename f)

lemma move_live : move f N z ≠ none ↔ N z ≠ none := by simp [move]

lemma toksAt_move : Perm.toksAt (move f N) z = (Perm.toksAt N z).map (Prod.map f id) := by
  unfold Perm.toksAt move
  cases N z with
  | none => simp
  | some v => exact toks_rename v f

lemma edge_move {x y : Token κ} : Edge (Perm.E (move f N)) x y ↔
    ∃ u v, Edge (Perm.E N) u v ∧ Prod.map f id u = x ∧ Prod.map f id v = y := by
  have key (a : Val ι) (x y : Token κ) : (graph (a.rename f)).Linked x y ↔
      ∃ u v, (graph a).Linked u v ∧ Prod.map f id u = x ∧ Prod.map f id v = y := by
    rw [graph_rename]
    constructor
    · rintro (m|m) <;> obtain ⟨⟨u,v⟩,a,e⟩ := Multiset.mem_map.mp m <;>
        obtain ⟨p,q⟩ := Prod.mk.inj e
      · exact ⟨u,v,.inl a,p,q⟩
      · exact ⟨v,u,.inr a,q,p⟩
    · rintro ⟨u,v,m|m,rfl,rfl⟩
      · exact .inl (Multiset.mem_map.mpr ⟨_,m,rfl⟩)
      · exact .inr (Multiset.mem_map.mpr ⟨_,m,rfl⟩)
  constructor
  · rintro ⟨z,g,n,m⟩
    obtain ⟨a,e,rfl⟩ := Option.map_eq_some_iff.mp n
    obtain ⟨b,k,rfl⟩ := Option.map_eq_some_iff.mp e
    obtain ⟨u,v,r,p,q⟩ := (key b x y).mp m
    exact ⟨u,v,⟨z,_,by rw [Perm.E,k]; rfl,r⟩,p,q⟩
  · rintro ⟨u,v,⟨z,g,n,m⟩,p,q⟩
    obtain ⟨a,e,rfl⟩ := Option.map_eq_some_iff.mp n
    exact ⟨z,_,by rw [Perm.E,move,e]; rfl,(key a x y).mpr ⟨u,v,m,p,q⟩⟩

theorem Ready.move (h : Ready name N) (i : Function.Injective f) :
    Ready (spread f name) (move f N) := by
  have inj : Function.Injective (Prod.map f id : Token ι → Token κ) :=
    i.prodMap Function.injective_id
  have same : rootsOf (Wide.move f N) = rootsOf N := Set.ext fun _ => move_live
  refine ⟨same.symm ▸ h.finite,same.symm ▸ h.ne,
    fun x y a b => h.inc x y (move_live.mp a) (move_live.mp b),⟨?_,?_,fun _ _ _ => trivial⟩,?_,?_,
    h.legal.map i (fun _ _ => edge_move)⟩
  · intro z
    rw [toksAt_move]
    exact (h.distinct.nodup z).map inj
  · intro z w ne
    rw [toksAt_move,toksAt_move]
    exact Multiset.disjoint_map_map.mpr (fun a m b n e =>
      Multiset.disjoint_left.mp (h.distinct.disj z w ne) m (inj e ▸ n))
  · intro z v m
    obtain ⟨a,e,rfl⟩ := Option.map_eq_some_iff.mp m
    exact (h.labels z a e).rename i
  · rintro u ⟨z,m⟩ live
    rw [toksAt_move] at m
    obtain ⟨⟨x,b⟩,a,rfl⟩ := Multiset.mem_map.mp m
    change (spread f name (f x)).isSome at live
    rw [spread_at i] at live
    obtain ⟨w,n⟩ := h.paired (x,b) ⟨z,a⟩ live
    refine ⟨w,?_⟩
    rw [toksAt_move]
    exact Multiset.mem_map.mpr ⟨_,n,rfl⟩

/-! ## The forest of an actual proof -/

lemma ready_matches {d : Signing X ι} (m : Matches d (Perm.E N))
    (finite : (rootsOf N).Finite) (ne : (rootsOf N).Nonempty) (inc : Perm.Incomp N)
    (distinct : Perm.Distinct N Set.univ) (type : ∀ z a, N z = some a → Γ z = some a.1) :
    Ready d.name N := by
  have used (u : Token ι) : Used N u ↔ hasEnd (d.name u.1) u.2 := by
    rw [← d.live]
    constructor
    · rintro ⟨z,k⟩
      cases e : N z with
      | none => rw [Perm.toksAt_of_none e] at k; exact (Multiset.notMem_zero _ k).elim
      | some a =>
        rw [Perm.toksAt_of_some e] at k
        obtain ⟨s,r⟩ := mem_support.mp k
        obtain ⟨x,p,_⟩ := (m.records u z s).mp ⟨_,by rw [Perm.E,e]; rfl,r⟩
        exact ⟨x,p⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨g,n,r⟩ := (m.records (d.e x) _ _).mpr ⟨x,rfl,rfl,rfl⟩
      obtain ⟨a,e,rfl⟩ := Option.map_eq_some_iff.mp n
      refine ⟨(X.h x).z,?_⟩
      rw [Perm.toksAt_of_some e]
      exact mem_support.mpr ⟨_,r⟩
  refine ⟨finite,ne,inc,distinct,?_,?_,?_⟩
  · intro z a e u v k
    obtain ⟨x,rfl,p⟩ := (m.records u z _).mp ⟨_,by rw [Perm.E,e]; rfl,k⟩
    have b : X.h x = ⟨z,a.1,type z a e,v⟩ := Site.unique p.1 p.2
    exact (congrArg Site.label b).symm.trans (d.label x)
  · intro u _ live
    exact (used _).mpr (by simp [hasEnd,Ports.flip,live])
  · rw [show Edge (Perm.E N) = d.C.Adj from funext fun _ => funext fun _ => propext (m.edges _ _)]
    exact d.legal

theorem strong_matching (h : Perm.Proves t Γ) (f : t.Wire ≃ ι) :
    ∃ d : Signing (Weak.toCombinatorialProof (Structural.Image.strong_proves h)) ι,
      Matches d (Perm.E (Perm.annotate t f)) := by
  have key := Structural.Image.core_matching (Structural.Image.strong_proves h) (ι:=ι)
  rw [Structural.Image.core_strong h.1] at key
  obtain ⟨d,m⟩ := key f
  exact ⟨d,Perm.direct_eq_E h.1 f ▸ m⟩

/-- Every addressed proof, under any injective labelling, is ready. -/
theorem ready_of_good (h : Perm.Good t) {f : t.Wire → ι} (i : Function.Injective f) :
    ∃ name, Ready name (Perm.annotate t f) := by
  obtain ⟨d,m⟩ := strong_matching (t:=t) ⟨h.1,rfl,h.2⟩ (Equiv.refl _)
  have live (z) : Perm.annotate t (Equiv.refl t.Wire) z ≠ none ↔ t.concl z ≠ none :=
    not_congr Perm.annotate_eq_none
  have r : Ready d.name (Perm.annotate t (Equiv.refl t.Wire)) := by
    refine ready_matches m ?_ ?_ (fun x y a b => h.2 x y ((live _).mp a) ((live _).mp b)) ?_ ?_
    · exact (roots_finite t).subset fun z a => (live z).mp a
    · obtain ⟨u⟩ := (Weak.toCombinatorialProof
        (Structural.Image.strong_proves (t:=t) ⟨h.1,rfl,h.2⟩)).isCograph.1
      exact ⟨_,(live _).mpr (by rw [((Weak.toCombinatorialProof _).h u).live]; simp)⟩
    · have e := Perm.distinct_annotate h.1 (Equiv.refl t.Wire).injective
      exact ⟨e.nodup,e.disj,fun _ _ _ => trivial⟩
    · intro z a e
      rw [← Perm.fst_annotate t (Equiv.refl t.Wire) z,e]
      rfl
  refine ⟨spread f d.name,?_⟩
  have eq : Perm.annotate t f = Wide.move f (Perm.annotate t (Equiv.refl t.Wire)) :=
    funext fun z => Perm.annotate_comp t (Equiv.refl t.Wire) f z
  rw [eq]
  exact r.move i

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

/-! ## Ordered forests -/

lemma rename_plus {α β : Type} (g : α → β) (x y : Expansion α) :
    Expansion.map g (Expansion.plus x y) = Expansion.plus (Expansion.map g x) (Expansion.map g y) := by
  simp [Expansion.map,Expansion.plus]

lemma rename_contract {A : Formula} (g : ι → κ) (c : Contractible A) (x y : Tree ι A) :
    Tree.rename g A (contract c x y) = contract c (Tree.rename g A x) (Tree.rename g A y) := by
  cases c <;> exact rename_plus _ _ _

lemma rename_one {α β : Type} (g : α → β) (a : α) :
    Expansion.map g (Expansion.one a) = Expansion.one (g a) := by
  simp [Expansion.map,Expansion.one]

/-- Renaming the labels commutes with annotation, for arbitrary maps. -/
theorem annotate_rename {Γ : Seq} (p : Deriv Γ) (f : p.Wire → ι) (g : ι → κ) :
    Forest.map (Tree.rename g) (annotate p f) = annotate p (g ∘ f) := by
  induction p with
  | one => exact congrArg (fun a => (a,())) (rename_one g _)
  | ax a => exact congrArg₂ (fun a b => (a,b,())) (rename_one g _) (rename_one g _)
  | ex s p ih =>
    change p.Wire → ι at f
    exact (Forest.map_exchange _ s (annotate p f)).trans (congrArg (Forest.exchange s) (ih f))
  | @or₀ Γ A B p ih =>
    exact congrArg (fun n : Net κ (A :: Γ) => ((OrTree.left n.1 : OrTree _ (Tree κ B)),n.2)) (ih f)
  | @or₁ Γ B A p ih =>
    exact congrArg (fun n : Net κ (B :: Γ) => ((OrTree.right n.1 : OrTree (Tree κ A) _),n.2)) (ih f)
  | @or₂ Γ A B p ih =>
    exact congrArg (fun n : Net κ (A :: B :: Γ) => (OrTree.both n.1 n.2.1,n.2.2)) (ih f)
  | @and Γ Δ A B p q ih ik =>
    change p.Wire ⊕ q.Wire → ι at f
    let join : Net κ (A :: Γ) → Net κ (B :: Δ) → Net κ (conj A B :: (Γ ++ Δ)) :=
      fun u w => (Expansion.one (u.1,w.1),Forest.append u.2 w.2)
    exact (congrArg₂ Prod.mk (rename_one _ _) (Forest.map_append _ _ _)).trans
      (congrArg₂ join (ih (f ∘ Sum.inl)) (ik (f ∘ Sum.inr)))
  | mix p q ih ik =>
    change p.Wire ⊕ q.Wire → ι at f
    exact (Forest.map_append _ _ _).trans
      (congrArg₂ Forest.append (ih (f ∘ Sum.inl)) (ik (f ∘ Sum.inr)))
  | @ctr Γ A c p ih =>
    have a := rename_contract g c (annotate p f).1 (annotate p f).2.1
    exact (congrArg (fun t => (t,Forest.map (Tree.rename g) (annotate p f).2.2)) a).trans
      (congrArg (fun n : Net κ (A :: A :: Γ) => (contract c n.1 n.2.1,n.2.2)) (ih f))

variable {zs : List Addr}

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

end PWS.LKStar.Units.Structural.Wide
