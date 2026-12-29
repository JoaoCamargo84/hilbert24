import ProofsWithoutSyntax.LKStarMcKinleyNodes
import ProofsWithoutSyntax.LKStarG6Listed

/-!
# AC-correctness, expansion nets and Annals proofs

McKinley's Definition 26 on the typed forests of `LKStar.lean`, and his Theorem 49. The proof of
`correct_iff_nice` does not sequentialize: a cycle of a switching gives a
shortest alternating cycle, and that one carries an induced matching.
-/

namespace PWS.LKStar.McKinley

open PWS.LKStar.Formula PWS.LKStar.Image PWS.LKStar.Graph
open Perm (Val)
open Relation

variable {ι : Type} {l : List (Val ι)} {Γ : Seq} {n : Net ι Γ} {name : ι → ℕ}

/-! ## Definition 26 -/

/-- A switching chooses a successor of every expansion and every disjunction node. The
witnesses are not switched. -/
def Switching (l : List (Val ι)) (σ : Node ι → Node ι) : Prop :=
  ∀ ⦃m n⦄, m.wit = false → Arc l m n → Arc l m (σ m)

/-- The graph of a switching. It has the chosen arcs, all arcs from witnesses and an edge
between the two ends of every wire. -/
def switchGraph (l : List (Val ι)) (σ : Node ι → Node ι) : SimpleGraph (Node ι) where
  Adj m n := (Arc l m n ∧ (m.wit = true ∨ n = σ m)) ∨ (Arc l n m ∧ (n.wit = true ∨ m = σ n)) ∨
    ∃ u, IsLeaf l u m ∧ IsLeaf l (Ports.flip u) n
  symm := ⟨by
    rintro m n (h|h|⟨u,h,k⟩)
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr ⟨_,k,by rwa [Ports.flip_flip]⟩)⟩
  loopless := ⟨by
    rintro m (h|h|⟨u,h,k⟩)
    · exact h.1.deep.false
    · exact h.1.deep.false
    · have := h.toks.symm.trans k.toks
      exact Ports.flip_ne u (Multiset.singleton_inj.mp this).symm⟩

/-- Every switching graph is acyclic. -/
def ACCorrect (l : List (Val ι)) : Prop := ∀ σ, Switching l σ → (switchGraph l σ).IsAcyclic

/-! ## The comparison with niceness -/

/-- The forest as a shape. Its leaves are the wire ends that occur. -/
noncomputable def shape (d : (bag l).Nodup) (p : Paired l) : Shape (Node ι) {u // u ∈ bag l} where
  arc := Arc l
  tens m := m.wit = true
  leaf u := (exists_leaf u.property).choose
  depth := Node.depth
  w u := ⟨Ports.flip u.1,p _ u.2⟩
  one := Arc.one d
  deep := Arc.deep
  stop := fun {u _} => (exists_leaf u.property).choose_spec.stop d
  inj := fun u v e => Subtype.ext (Multiset.singleton_inj.mp
    ((exists_leaf u.property).choose_spec.toks.symm.trans
      ((congrArg Node.toks e).trans (exists_leaf v.property).choose_spec.toks)))
  live := fun h => h.live.imp_left fun ⟨u,i⟩ =>
    ⟨⟨u,i.mem⟩,i.unique d (exists_leaf i.mem).choose_spec⟩
  hung := fun u => (exists_leaf u.property).choose_spec.hung
  two := fun {m x y z} t a b c => by
    obtain ⟨A,B,p,s,w,_,_,_,all⟩ := a.kids d t
    rcases all x a with e|e <;> rcases all y b with f|f <;> rcases all z c with g|g <;>
      subst e f g <;> simp
  fin := nodes_finite l
  invol := fun u => Subtype.ext (Ports.flip_flip u.1)
  free := fun u e => Ports.flip_ne u.1 (congrArg Subtype.val e)

lemma shape_leaf (d : (bag l).Nodup) (p : Paired l) (u : {u // u ∈ bag l}) :
    IsLeaf l u.1 ((shape d p).leaf u) := (exists_leaf u.property).choose_spec

lemma shape_graph (d : (bag l).Nodup) (p : Paired l) (σ : Node ι → Node ι) :
    (shape d p).graph σ = switchGraph l σ := by
  ext m n
  refine or_congr Iff.rfl (or_congr Iff.rfl ⟨?_,?_⟩)
  · rintro ⟨u,rfl,rfl⟩
    exact ⟨u.1,shape_leaf d p u,shape_leaf d p ((shape d p).w u)⟩
  · rintro ⟨u,h,k⟩
    exact ⟨⟨u,h.mem⟩,h.unique d (shape_leaf d p ⟨u,h.mem⟩),
      k.unique d (shape_leaf d p ((shape d p).w ⟨u,h.mem⟩))⟩

lemma shape_correct (d : (bag l).Nodup) (p : Paired l) : (shape d p).Correct ↔ ACCorrect l := by
  refine forall_congr' fun σ => imp_congr ?_ (by rw [shape_graph])
  exact ⟨fun h m n t a => h (by change ¬ m.wit = true; simp [t]) a,
    fun h m n t a => h (Bool.eq_false_iff.mpr t) a⟩

lemma shape_sep (d : (bag l).Nodup) (p : Paired l) (u v : {u // u ∈ bag l}) :
    (∃ n, (shape d p).Sep n u v) ↔ Link l u.1 v.1 := by
  rw [link_iff d]
  constructor
  · rintro ⟨n,t,x,y,ne,a,b,h,k⟩
    exact ⟨n,x,y,t,ne,a,b,(Arc.below d a (shape_leaf d p u)).mp h,
      (Arc.below d b (shape_leaf d p v)).mp k⟩
  · rintro ⟨n,x,y,t,ne,a,b,h,k⟩
    exact ⟨n,t,x,y,ne,a,b,(Arc.below d a (shape_leaf d p u)).mpr h,
      (Arc.below d b (shape_leaf d p v)).mpr k⟩

lemma link_bag {u v : Token ι} (h : Link l u v) : u ∈ bag l ∧ v ∈ bag l := by
  obtain ⟨a,m,e⟩ := h
  have c := extract_closed a.1 a.2
  rcases e with e|e
  · exact ⟨bag_mem.mpr ⟨a,m,(c e).1⟩,bag_mem.mpr ⟨a,m,(c e).2⟩⟩
  · exact ⟨bag_mem.mpr ⟨a,m,(c e).2⟩,bag_mem.mpr ⟨a,m,(c e).1⟩⟩

/-- With distinct and paired wire ends, AC-correctness is the niceness of the extraction. -/
theorem correct_iff_nice (d : (bag l).Nodup) (p : Paired l) : ACCorrect l ↔ NoMatching l := by
  rw [← shape_correct d p,Shape.correct_iff]
  constructor
  · intro h U ne cl m
    have mem {u} (hu : u ∈ U) : u ∈ bag l := by
      obtain ⟨v,⟨_,a⟩,_⟩ := m u hu
      exact (link_bag a).1
    obtain ⟨u₀,h₀⟩ := ne
    refine h {u | u.1 ∈ U} ⟨⟨u₀,mem h₀⟩,h₀⟩ (fun u hu => cl _ hu) ?_
    intro u hu
    obtain ⟨v,⟨hv,a⟩,all⟩ := m u.1 hu
    refine ⟨⟨v,mem hv⟩,⟨hv,(shape_sep d p _ _).mpr a⟩,?_⟩
    rintro w ⟨hw,b⟩
    exact Subtype.ext (all _ ⟨hw,(shape_sep d p _ _).mp b⟩)
  · intro h U ne cl m
    refine h (Subtype.val '' U) (ne.image _) ?_ ?_
    · rintro _ ⟨u,hu,rfl⟩
      exact ⟨_,cl u hu,rfl⟩
    · rintro _ ⟨u,hu,rfl⟩
      obtain ⟨v,⟨hv,a⟩,all⟩ := m u hu
      refine ⟨v.1,⟨⟨v,hv,rfl⟩,(shape_sep d p _ _).mp a⟩,?_⟩
      rintro _ ⟨⟨w,hw,rfl⟩,b⟩
      exact congrArg _ (all w ⟨hw,(shape_sep d p _ _).mpr b⟩)

lemma link_irrefl (d : (bag l).Nodup) (p : Paired l) {u : Token ι} : ¬ Link l u u := by
  intro h
  obtain ⟨n,a⟩ := (shape_sep d p ⟨u,(link_bag h).1⟩ ⟨u,(link_bag h).1⟩).mpr h
  exact (shape d p).sides.two a a a

lemma link_symm {u v : Token ι} (h : Link l u v) : Link l v u := by
  obtain ⟨a,m,e⟩ := h
  exact ⟨a,m,e.symm⟩

/-- Niceness forbids an edge between the two ends of a wire. -/
lemma proper_of_nice (d : (bag l).Nodup) (p : Paired l) (c : NoMatching l) {u v : Token ι}
    (a : Link l u v) : u.1 ≠ v.1 := by
  intro e
  rcases Ports.same_pair u v e with rfl|rfl
  · exact link_irrefl d p a
  · refine c {Ports.flip v,v} ⟨v,by simp⟩ ?_ ?_
    · rintro _ (rfl|rfl) <;> simp
    · rintro _ (rfl|rfl)
      · refine ⟨v,⟨by simp,a⟩,?_⟩
        rintro _ ⟨rfl|rfl,b⟩
        · exact (link_irrefl d p b).elim
        · rfl
      · refine ⟨Ports.flip _,⟨by simp,link_symm a⟩,?_⟩
        rintro _ ⟨rfl|rfl,b⟩
        · rfl
        · exact (link_irrefl d p b).elim

/-! ## Theorem 49 -/

/-- A typed forest whose wire symbols are all used, once with each sign, and
join dual atoms: McKinley's e-annotated sequents. -/
structure Annotated (name : ι → ℕ) (n : Net ι Γ) : Prop where
  ne : Γ ≠ []
  distinct : (bag (vals n)).Nodup
  all : ∀ u, u ∈ bag (vals n)
  labels : ∀ v ∈ vals n, Labelled name v

lemma vals_ne (h : Γ ≠ []) (n : Net ι Γ) : vals n ≠ [] := by
  cases Γ with
  | nil => exact (h rfl).elim
  | cons => simp [vals]

/-- An annotated sequent is an expansion net iff it is AC-correct. -/
theorem theorem49 (h : Annotated name n) : IsExpansionNet n ↔ ACCorrect (vals n) := by
  have p : Paired (vals n) := fun _ _ => h.all _
  rw [correct_iff_nice h.distinct p]
  constructor
  · rintro ⟨q,f,e⟩
    obtain ⟨_,r,_⟩ := (raw_iff_built n).mpr ⟨q,f,f.injective,e⟩
    exact r.nice
  · intro c
    exact expansion_of_raw (name:=name) n ⟨h.distinct,h.labels,p,
      fun _ _ a => proper_of_nice h.distinct p c a,c⟩ (vals_ne h.ne n) h.all

/-! ## The Annals data of the extraction -/

lemma flat_link {n : Net ι Γ} {u v : Token ι} : (flatten (E n)).Linked u v ↔ Link (vals n) u v := by
  induction Γ with
  | nil => simp [flatten,Linked,Graph.empty,Link,vals]
  | cons A Γ ih =>
    rw [vals,link_cons,← ih (n:=n.2)]
    change (Graph.fork false (extract A n.1) (flatten (E n.2))).Linked u v ↔ _
    simp only [Linked,Graph.fork,graph,Bool.false_eq_true,ite_false,add_zero,Multiset.mem_add]
    tauto

/-- X has the graph, the colouring and the leaf map read off from the forest n. -/
def Presents (X : Listed Γ) (n : Net ι Γ) : Prop :=
  ∃ φ : Token ι ≃ X.W, (∀ u v, X.C.Adj (φ u) (φ v) ↔ (flatten (E n)).Linked u v) ∧
    (∀ u v, X.colouring.r (φ u) (φ v) ↔ u.1 = v.1) ∧
    ∀ u, (u,seqPath Γ (X.h (φ u))) ∈ (flatten (E n)).vertices

/-- The data of a derivation present its annotated conclusion. -/
lemma presents_annotate (p : Deriv Γ) (f : p.Wire ≃ ι) :
    Presents (toCombinatorialProof p) (annotate p f) := by
  have eq : flatten (E (annotate p f)) = (flatten (I p)).rename f := by
    rw [← flatten_rename,← direct_eq_extract]
    exact (congrArg flatten (Perm.deriv_direct_comp p id f)).symm
  let e : Token p.Wire ≃ Token ι := f.prodCongr (Equiv.refl _)
  have edge (u v : Token p.Wire) : (e u,e v) ∈ ((flatten (I p)).rename f).edges ↔
      (u,v) ∈ (flatten (I p)).edges :=
    Multiset.mem_map_of_injective (f:=Prod.map e e) (e.injective.prodMap e.injective) (a:=(u,v))
  refine ⟨e.symm,?_,?_,?_⟩
  · intro u v
    obtain ⟨u,rfl⟩ := e.surjective u
    obtain ⟨v,rfl⟩ := e.surjective v
    have key : (proofGraph p).Adj (e.symm (e u)) (e.symm (e v)) ↔
        (flatten (E (annotate p f))).Linked (e u) (e v) := by
      rw [eq,e.symm_apply_apply,e.symm_apply_apply]
      exact (or_congr (edge u v) (edge v u)).symm
    exact key
  · intro u v
    obtain ⟨u,rfl⟩ := e.surjective u
    obtain ⟨v,rfl⟩ := e.surjective v
    have key : (e.symm (e u)).1 = (e.symm (e v)).1 ↔ (e u).1 = (e v).1 := by
      rw [e.symm_apply_apply,e.symm_apply_apply]
      exact f.injective.eq_iff.symm
    exact key
  · intro u
    obtain ⟨u,rfl⟩ := e.surjective u
    have key : (e u,seqPath Γ (leaf p (e.symm (e u)))) ∈ (flatten (E (annotate p f))).vertices := by
      rw [eq,e.symm_apply_apply]
      exact Multiset.mem_map.mpr ⟨_,leaf_record p u,rfl⟩
    exact key

/-- A forest with distinct wires presents at most one Annals proof. -/
theorem presents_unique {X Y : Listed Γ} (d : (bag (vals n)).Nodup) (h : Presents X n)
    (k : Presents Y n) : X.toData.Iso Y.toData := by
  obtain ⟨φ,a,c,r⟩ := h
  obtain ⟨ψ,b,e,s⟩ := k
  have back (u) : ψ (φ.symm (φ u)) = ψ u := congrArg ψ (φ.symm_apply_apply u)
  refine ⟨φ.symm.trans ψ,?_,?_,?_⟩
  · intro u v
    obtain ⟨u,rfl⟩ := φ.surjective u
    obtain ⟨v,rfl⟩ := φ.surjective v
    have key : X.C.Adj (φ u) (φ v) ↔ Y.C.Adj (ψ (φ.symm (φ u))) (ψ (φ.symm (φ v))) := by
      rw [back,back]
      exact (a u v).trans (b u v).symm
    exact key
  · intro u v
    obtain ⟨u,rfl⟩ := φ.surjective u
    obtain ⟨v,rfl⟩ := φ.surjective v
    have key : X.colouring.r (φ u) (φ v) ↔
        Y.colouring.r (ψ (φ.symm (φ u))) (ψ (φ.symm (φ v))) := by
      rw [back,back]
      exact (c u v).trans (e u v).symm
    exact key
  · intro u
    obtain ⟨u,rfl⟩ := φ.surjective u
    have nd : (flatten (E n)).support.Nodup := by rwa [flatten_support,← bag_vals]
    have := (Multiset.nodup_map_iff_inj_on (Multiset.Nodup.of_map Prod.fst nd)).mp nd _ (s u) _
      (r u) rfl
    have key : Y.h (ψ (φ.symm (φ u))) = X.h (φ u) := by
      rw [back]
      exact seqPath_injective Γ (congrArg Prod.snd this)
    exact key

/-- The data of an Annals proof are nice. -/
lemma nice_of_presents {X : Listed Γ} (h : Presents X n) : NoMatching (vals n) := by
  obtain ⟨φ,a,c,_⟩ := h
  intro U ne cl m
  refine X.isNice.2 (φ '' U) ?_ ⟨ne.image _,?_⟩
  · rintro _ ⟨u,hu,rfl⟩
    have e : colourClass X.colouring (φ u) = φ '' {u,Ports.flip u} := by
      ext w
      obtain ⟨w,rfl⟩ := φ.surjective w
      rw [φ.injective.mem_set_image]
      have : φ w ∈ colourClass X.colouring (φ u) ↔ w.1 = u.1 := by
        exact (c u w).trans eq_comm
      rw [this]
      constructor
      · intro e
        exact Ports.same_pair w u e
      · rintro (rfl|rfl) <;> rfl
    rw [e]
    refine ⟨?_,Set.image_mono (Set.insert_subset hu (Set.singleton_subset_iff.mpr (cl u hu)))⟩
    rw [Set.ncard_image_of_injective _ φ.injective,Set.ncard_pair (Ports.flip_ne u).symm]
  · rintro _ ⟨u,hu,rfl⟩
    obtain ⟨v,⟨hv,e⟩,all⟩ := m u hu
    refine ⟨φ v,⟨⟨v,hv,rfl⟩,(a u v).mpr (flat_link.mpr e)⟩,?_⟩
    rintro _ ⟨⟨w,hw,rfl⟩,k⟩
    exact congrArg φ (all w ⟨hw,flat_link.mp ((a u w).mp k)⟩)

/-- An annotated sequent is AC-correct iff its extraction is the data of an Annals
proof that passes the component test and uses every root. -/
theorem correct_iff_annals (h : Annotated name n) : ACCorrect (vals n) ↔
    ∃ X : Listed Γ, Presents X n ∧ ListJoinOK X ∧ ListCovers X := by
  constructor
  · intro c
    obtain ⟨p,f,rfl⟩ := (theorem49 h).mpr c
    have t := (list_image_iff (toCombinatorialProof p)).mp ⟨p,iso_refl _⟩
    exact ⟨_,presents_annotate p f,t.2,t.1⟩
  · rintro ⟨X,k,_⟩
    exact (correct_iff_nice h.distinct fun _ _ => h.all _).mpr (nice_of_presents k)

/-- Both tests hold for every Annals proof that comes from a forest. So AC-correctness
adds niceness and nothing else. -/
theorem tests_of_presents (h : Annotated name n) {X : Listed Γ} (k : Presents X n) :
    ListJoinOK X ∧ ListCovers X := by
  obtain ⟨p,f,rfl⟩ := (theorem49 h).mpr
    ((correct_iff_nice h.distinct fun _ _ => h.all _).mpr (nice_of_presents k))
  exact ((list_image_iff X).mp ⟨p,presents_unique h.distinct k (presents_annotate p f)⟩).symm

end PWS.LKStar.McKinley
