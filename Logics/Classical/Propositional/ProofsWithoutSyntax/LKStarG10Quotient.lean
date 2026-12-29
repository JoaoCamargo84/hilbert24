import ProofsWithoutSyntax.LKStarG6Image

/-!
# The quotient theorem over a fixed target (G10)

A `System` over a labelled graph has proofs, their translation, an equation and a test. The two
fields `kernel` and `image` are B and C of the A–D programme. They are proved for every concrete
calculus in the modules that follow. Here the equivalence

  proofs up to the equation  ≃  Hughes proofs that pass the test, up to isomorphism

is derived from them. `CombinatorialProof` lives in `Type 1`, since its set of vertices is an
arbitrary finite type. The left side stays in the universe of the proofs.
-/

noncomputable section

namespace PWS.LKStar.Unified

open PWS (CombinatorialProof)
open Image (iso_refl iso_symm iso_trans)

universe u

/-- A calculus over one fixed labelled target. -/
structure System {V : Type} (P : SimpleGraph V) (ℓ : V → Atom ℕ) where
  /-- The ordinary cut-free proofs of the target. -/
  Proof : Type u
  /-- The translation. -/
  cp : Proof → CombinatorialProof P ℓ
  /-- The equation of proofs, given by syntactic moves. -/
  eqv : Proof → Proof → Prop
  /-- The test on Hughes proofs. It does not mention proofs. -/
  test : CombinatorialProof P ℓ → Prop
  /-- **B.** -/
  kernel : ∀ p q, (cp p).toData.Iso (cp q).toData ↔ eqv p q
  /-- **C.** -/
  image : ∀ X, (∃ p, X.toData.Iso (cp p).toData) ↔ test X

namespace System

variable {V : Type} {P : SimpleGraph V} {ℓ : V → Atom ℕ} (S : System.{u} P ℓ)
  {X Y : CombinatorialProof P ℓ} {p q : S.Proof}

theorem equivalence : Equivalence S.eqv where
  refl p := (S.kernel p p).mp (iso_refl _)
  symm h := (S.kernel _ _).mp (iso_symm ((S.kernel _ _).mpr h))
  trans h k := (S.kernel _ _).mp (iso_trans ((S.kernel _ _).mpr h) ((S.kernel _ _).mpr k))

/-- The test only depends on the class over the fixed target. -/
theorem test_congr (i : X.toData.Iso Y.toData) : S.test X ↔ S.test Y := by
  rw [← S.image,← S.image]
  exact exists_congr fun _ => ⟨iso_trans (iso_symm i),iso_trans i⟩

theorem test_cp (p : S.Proof) : S.test (S.cp p) := (S.image _).mp ⟨p,iso_refl _⟩

/-- The Hughes proofs that pass the test. -/
def Graph := {X : CombinatorialProof P ℓ // S.test X}

/-- Syntactic equality as a setoid. -/
def proofs : Setoid S.Proof := ⟨S.eqv,S.equivalence⟩

/-- Isomorphism over the entire target, on the graphs that pass the test. The two vertex types
may be different. -/
def graphs : Setoid S.Graph where
  r X Y := X.1.toData.Iso Y.1.toData
  iseqv := ⟨fun _ => iso_refl _,iso_symm,iso_trans⟩

def ProofClass := Quotient S.proofs
def GraphClass := Quotient S.graphs

/-- The class of a proof, and the class of a graph that passes the test. -/
def proof (p : S.Proof) : S.ProofClass := Quotient.mk S.proofs p
def graph (X : CombinatorialProof P ℓ) (h : S.test X) : S.GraphClass := Quotient.mk S.graphs ⟨X,h⟩

variable {S}

theorem proof_eq : S.proof p = S.proof q ↔ S.eqv p q :=
  ⟨fun h => Quotient.exact (s:=S.proofs) h,fun h => Quotient.sound (s:=S.proofs) h⟩

theorem graph_eq {h : S.test X} {k : S.test Y} :
    S.graph X h = S.graph Y k ↔ X.toData.Iso Y.toData :=
  ⟨fun e => Quotient.exact (s:=S.graphs) e,fun e => Quotient.sound (s:=S.graphs) e⟩

theorem proof_surj (a : S.ProofClass) : ∃ p, S.proof p = a := Quotient.exists_rep a

theorem graph_surj (a : S.GraphClass) : ∃ X h, S.graph X h = a := by
  obtain ⟨⟨X,h⟩,e⟩ := Quotient.exists_rep a
  exact ⟨X,h,e⟩

variable (S)

/-! ## The two maps -/

/-- The translation on classes. No choice is made. -/
def translate : S.ProofClass → S.GraphClass :=
  Quotient.lift (fun p => S.graph (S.cp p) (S.test_cp p))
    fun p q h => graph_eq.mpr ((S.kernel p q).mpr h)

@[simp] theorem translate_proof (p : S.Proof) :
    S.translate (S.proof p) = S.graph (S.cp p) (S.test_cp p) := rfl

/-- A chosen sequentialization. -/
def sequentialize (X : CombinatorialProof P ℓ) (h : S.test X) : S.Proof :=
  ((S.image X).mpr h).choose

theorem sequentialize_iso (X : CombinatorialProof P ℓ) (h : S.test X) :
    X.toData.Iso (S.cp (S.sequentialize X h)).toData := ((S.image X).mpr h).choose_spec

/-- Sequentialization on classes. -/
def recover : S.GraphClass → S.ProofClass :=
  Quotient.lift (fun X => S.proof (S.sequentialize X.1 X.2)) fun X Y h =>
    proof_eq.mpr ((S.kernel _ _).mp (iso_trans (iso_symm (S.sequentialize_iso X.1 X.2))
      (iso_trans h (S.sequentialize_iso Y.1 Y.2))))

/-- **Independence of the reconstruction.** Every proof that realizes X gives the value of the
inverse, however it has been found. -/
theorem recover_graph {h : S.test X} (i : X.toData.Iso (S.cp p).toData) :
    S.recover (S.graph X h) = S.proof p :=
  proof_eq.mpr ((S.kernel _ _).mp (iso_trans (iso_symm (S.sequentialize_iso X h)) i))

theorem recover_translate (a : S.ProofClass) : S.recover (S.translate a) = a := by
  obtain ⟨p,rfl⟩ := proof_surj a
  exact S.recover_graph (iso_refl _)

theorem translate_recover (a : S.GraphClass) : S.translate (S.recover a) = a := by
  obtain ⟨X,h,rfl⟩ := graph_surj a
  rw [S.recover_graph (S.sequentialize_iso X h),translate_proof]
  exact graph_eq.mpr (iso_symm (S.sequentialize_iso X h))

/-- **The central statement.** -/
def classes : S.ProofClass ≃ S.GraphClass :=
  ⟨S.translate,S.recover,S.recover_translate,S.translate_recover⟩

@[simp] theorem classes_proof (p : S.Proof) :
    S.classes (S.proof p) = S.graph (S.cp p) (S.test_cp p) := rfl

theorem classes_symm {h : S.test X} (i : X.toData.Iso (S.cp p).toData) :
    S.classes.symm (S.graph X h) = S.proof p := S.recover_graph i

theorem classes_eq_iff {h : S.test X} :
    S.classes (S.proof p) = S.graph X h ↔ (S.cp p).toData.Iso X.toData := graph_eq

/-- The equivalence is determined by the translation. -/
theorem classes_unique (e : S.ProofClass ≃ S.GraphClass)
    (h : ∀ p, e (S.proof p) = S.graph (S.cp p) (S.test_cp p)) : e = S.classes := by
  ext a
  obtain ⟨p,rfl⟩ := proof_surj a
  exact h p

/-- Any function that realizes graphs induces the inverse. -/
theorem recover_unique (g : ∀ X, S.test X → S.Proof)
    (h : ∀ (X : CombinatorialProof P ℓ) (t : S.test X), X.toData.Iso (S.cp (g X t)).toData)
    (t : S.test X) :
    S.proof (g X t) = S.classes.symm (S.graph X t) := (S.recover_graph (h X t)).symm

/-- **Independence of names.** Isomorphic graphs give the same class of proofs. The two graphs may
have different types of vertices, and their tests may have different proofs. -/
theorem recover_congr {h : S.test X} {k : S.test Y} (i : X.toData.Iso Y.toData) :
    S.proof (S.sequentialize X h) = S.proof (S.sequentialize Y k) :=
  proof_eq.mpr ((S.kernel _ _).mp (iso_trans (iso_symm (S.sequentialize_iso X h))
    (iso_trans i (S.sequentialize_iso Y k))))

/-! ## Several syntactic presentations of the same classes -/

/-- The same calculus with another complete set of moves. -/
def withMoves (r : S.Proof → S.Proof → Prop) (h : ∀ p q, S.eqv p q ↔ r p q) : System.{u} P ℓ :=
  { S with eqv := r, kernel := fun p q => (S.kernel p q).trans (h p q) }

/-- A part of the proofs, cut out by a property k. The new test is given. -/
def restrict (k : S.Proof → Prop) (t : CombinatorialProof P ℓ → Prop)
    (h : ∀ X, (∃ p, k p ∧ X.toData.Iso (S.cp p).toData) ↔ t X) : System.{u} P ℓ where
  Proof := {p // k p}
  cp p := S.cp p.1
  eqv p q := S.eqv p.1 q.1
  test := t
  kernel p q := S.kernel p.1 q.1
  image X := by rw [← h X]; exact ⟨fun ⟨p,i⟩ => ⟨p.1,p.2,i⟩,fun ⟨p,k,i⟩ => ⟨⟨p,k⟩,i⟩⟩

end System

/-! ## Maps between calculi over the same target -/

/-- A translation of proofs that does not change the Hughes proof. -/
structure Hom {V : Type} {P : SimpleGraph V} {ℓ : V → Atom ℕ} (S T : System.{u} P ℓ) where
  map : S.Proof → T.Proof
  same : ∀ p, (S.cp p).toData.Iso (T.cp (map p)).toData

namespace Hom

variable {V : Type} {P : SimpleGraph V} {ℓ : V → Atom ℕ} {S T U : System.{u} P ℓ}
  {X : CombinatorialProof P ℓ}

theorem eqv_iff (f : Hom S T) (p q : S.Proof) : S.eqv p q ↔ T.eqv (f.map p) (f.map q) := by
  rw [← S.kernel,← T.kernel]
  exact ⟨fun i => iso_trans (iso_symm (f.same p)) (iso_trans i (f.same q)),
    fun i => iso_trans (f.same p) (iso_trans i (iso_symm (f.same q)))⟩

theorem test (f : Hom S T) (h : S.test X) : T.test X := by
  obtain ⟨p,i⟩ := (S.image X).mpr h
  exact (T.image X).mp ⟨f.map p,iso_trans i (f.same p)⟩

def onProofs (f : Hom S T) : S.ProofClass → T.ProofClass :=
  Quotient.lift (fun p => T.proof (f.map p)) fun p q h =>
    System.proof_eq.mpr ((f.eqv_iff p q).mp h)

def onGraphs (f : Hom S T) : S.GraphClass → T.GraphClass :=
  Quotient.lift (fun X => T.graph X.1 (f.test X.2)) fun _ _ h => System.graph_eq.mpr h

@[simp] theorem onProofs_proof (f : Hom S T) (p : S.Proof) :
    f.onProofs (S.proof p) = T.proof (f.map p) := rfl

@[simp] theorem onGraphs_graph (f : Hom S T) (h : S.test X) :
    f.onGraphs (S.graph X h) = T.graph X (f.test h) := rfl

/-- The square with the two quotient equivalences commutes. -/
theorem square (f : Hom S T) (a : S.ProofClass) :
    T.classes (f.onProofs a) = f.onGraphs (S.classes a) := by
  obtain ⟨p,rfl⟩ := System.proof_surj a
  exact System.graph_eq.mpr (iso_symm (f.same p))

/-- The smaller calculus never identifies less or more than the larger one. -/
theorem injective (f : Hom S T) : Function.Injective f.onProofs := by
  intro a b h
  obtain ⟨p,rfl⟩ := System.proof_surj a
  obtain ⟨q,rfl⟩ := System.proof_surj b
  exact System.proof_eq.mpr ((f.eqv_iff p q).mpr (System.proof_eq.mp h))

/-- A class of the larger calculus comes from the smaller one exactly if its graph passes the
smaller test. -/
theorem range_iff (f : Hom S T) (q : T.Proof) :
    T.proof q ∈ Set.range f.onProofs ↔ S.test (T.cp q) := by
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨p,rfl⟩ := System.proof_surj a
    have e := (T.kernel _ _).mpr (System.proof_eq.mp h)
    exact (S.test_congr (iso_trans (f.same p) e)).mp (S.test_cp p)
  · intro h
    obtain ⟨p,i⟩ := (S.image _).mpr h
    exact ⟨S.proof p,System.proof_eq.mpr ((T.kernel _ _).mp
      (iso_trans (iso_symm (f.same p)) (iso_symm i)))⟩

/-- Two calculi with the same test have the same classes. -/
def equiv (f : Hom S T) (h : ∀ X, T.test X → S.test X) : S.ProofClass ≃ T.ProofClass :=
  Equiv.ofBijective f.onProofs ⟨f.injective,fun a => by
    obtain ⟨q,rfl⟩ := System.proof_surj a
    exact (f.range_iff q).mpr (h _ (T.test_cp q))⟩

end Hom

/-! ## Changing the target

A relabelling is a bijection of the target vertices that keeps edges and labels. It moves Hughes
proofs and whole calculi. The occurrences move with it: a relabelling of a target onto itself
need not fix the classes. -/

structure Relabel {V V' : Type} (P : SimpleGraph V) (ℓ : V → Atom ℕ) (P' : SimpleGraph V')
    (ℓ' : V' → Atom ℕ) where
  e : V ≃ V'
  adj : ∀ x y, P.Adj x y ↔ P'.Adj (e x) (e y)
  label : ∀ x, ℓ' (e x) = ℓ x

namespace Relabel

variable {V V' : Type} {P : SimpleGraph V} {ℓ : V → Atom ℕ} {P' : SimpleGraph V'}
  {ℓ' : V' → Atom ℕ} (r : Relabel P ℓ P' ℓ')

def symm : Relabel P' ℓ' P ℓ where
  e := r.e.symm
  adj x y := by rw [r.adj]; simp
  label x := by rw [← r.label]; simp

/-- The same coloured graph, read over the new target. -/
def push (X : CombinatorialProof P ℓ) : CombinatorialProof P' ℓ' where
  W := X.W
  C := X.C
  colouring := X.colouring
  h := r.e ∘ X.h
  isCograph := X.isCograph
  isColouring := X.isColouring
  isNice := X.isNice
  isSkewFibration := by
    refine ⟨fun _ _ e => (r.adj _ _).mp (X.isSkewFibration.1 e),?_⟩
    intro u y e
    obtain ⟨v,rfl⟩ := r.e.surjective y
    obtain ⟨w,m,n⟩ := X.isSkewFibration.2 u v ((r.adj _ _).mpr e)
    exact ⟨w,m,fun k => n ((r.adj _ _).mpr k)⟩
  axiomatic := by
    intro u
    simpa only [IsAxiomatic,Function.comp_apply,r.label] using X.axiomatic u

theorem push_iso {X Y : CombinatorialProof P ℓ} :
    (r.push X).toData.Iso (r.push Y).toData ↔ X.toData.Iso Y.toData := by
  constructor
  · rintro ⟨e,a,b,c⟩
    exact ⟨e,a,b,fun u => r.e.injective (c u)⟩
  · rintro ⟨e,a,b,c⟩
    exact ⟨e,a,b,fun u => congrArg r.e (c u)⟩

theorem push_symm (X : CombinatorialProof P' ℓ') : (r.push (r.symm.push X)).toData.Iso X.toData :=
  ⟨Equiv.refl _,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,fun u => (r.e.apply_symm_apply (X.h u)).symm⟩

theorem symm_push (X : CombinatorialProof P ℓ) : (r.symm.push (r.push X)).toData.Iso X.toData :=
  ⟨Equiv.refl _,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,fun u => (r.e.symm_apply_apply (X.h u)).symm⟩

end Relabel

namespace System

variable {V V' : Type} {P : SimpleGraph V} {ℓ : V → Atom ℕ} {P' : SimpleGraph V'}
  {ℓ' : V' → Atom ℕ} (S : System.{u} P ℓ) (r : Relabel P ℓ P' ℓ')

/-- The calculus read over the new target, with the same proofs and the same moves. -/
def along : System.{u} P' ℓ' where
  Proof := S.Proof
  cp p := r.push (S.cp p)
  eqv := S.eqv
  test X := S.test (r.symm.push X)
  kernel p q := r.push_iso.trans (S.kernel p q)
  image X := by
    rw [← S.image]
    refine exists_congr fun p => ?_
    rw [← r.push_iso]
    exact ⟨iso_trans (r.push_symm X),iso_trans (iso_symm (r.push_symm X))⟩

theorem along_test (X : CombinatorialProof P ℓ) : (S.along r).test (r.push X) ↔ S.test X :=
  S.test_congr (r.symm_push X)

end System

/-! ## Outcomes

An outcome relation on Hughes proofs that respects isomorphism is a relation on classes. The
syntactic relation on representatives gives the same relation. -/

namespace System

variable {V : Type} {P : SimpleGraph V} {ℓ : V → Atom ℕ} (S : System.{u} P ℓ)

/-- The set of classes of the graphs with a property. -/
def graphSet (R : CombinatorialProof P ℓ → Prop) : Set S.GraphClass :=
  {z | ∃ X h, R X ∧ S.graph X h = z}

/-- The set of classes of the proofs with a property. -/
def proofSet (R : S.Proof → Prop) : Set S.ProofClass := {z | ∃ p, R p ∧ S.proof p = z}

variable {S} {R : CombinatorialProof P ℓ → Prop} {Q : S.Proof → Prop}

theorem mem_graphSet (c : ∀ {X Y}, X.toData.Iso Y.toData → R X → R Y)
    {X : CombinatorialProof P ℓ} {h : S.test X} : S.graph X h ∈ S.graphSet R ↔ R X :=
  ⟨fun ⟨_,_,r,e⟩ => c (graph_eq.mp e) r,fun r => ⟨X,h,r,rfl⟩⟩

/-- **D, in general form.** If a graph is an outcome exactly when some syntactic outcome realizes
it, then the equivalence carries the syntactic outcomes onto the graph outcomes. -/
theorem outcomes (h : ∀ X, R X ↔ ∃ p, Q p ∧ (S.cp p).toData.Iso X.toData)
    (z : S.ProofClass) : z ∈ S.proofSet Q ↔ S.classes z ∈ S.graphSet R := by
  constructor
  · rintro ⟨p,k,rfl⟩
    exact ⟨S.cp p,S.test_cp p,(h _).mpr ⟨p,k,iso_refl _⟩,rfl⟩
  · rintro ⟨X,t,r,e⟩
    obtain ⟨p,k,i⟩ := (h X).mp r
    refine ⟨p,k,S.classes.injective ?_⟩
    rw [← e]
    exact graph_eq.mpr i

theorem outcomes_image (h : ∀ X, R X ↔ ∃ p, Q p ∧ (S.cp p).toData.Iso X.toData) :
    S.classes '' S.proofSet Q = S.graphSet R := by
  ext z
  constructor
  · rintro ⟨a,m,rfl⟩; exact (outcomes h a).mp m
  · intro m
    exact ⟨S.classes.symm z,(outcomes h _).mpr (by simpa using m),by simp⟩

end System

/-! ## Outcomes of several inputs

A diagram has one proof at every place v, over its own target. Its outcomes are proofs over the
residual target. Both sides are relations on classes, not functions. -/

namespace System

variable {I : Type} {V : I → Type} {P : ∀ i, SimpleGraph (V i)} {ℓ : ∀ i, V i → Atom ℕ}
  (S : ∀ i, System.{u} (P i) (ℓ i)) {V' : Type} {P' : SimpleGraph V'} {ℓ' : V' → Atom ℕ}
  (U : System.{u} P' ℓ')

/-- The graph c is an outcome of some representatives of the classes a. -/
def GraphOutcome (R : (∀ i, (S i).Graph) → CombinatorialProof P' ℓ' → Prop)
    (a : ∀ i, (S i).GraphClass) (c : U.GraphClass) : Prop :=
  ∃ X : ∀ i, (S i).Graph, (∀ i, (S i).graph (X i).1 (X i).2 = a i) ∧
    ∃ Z h, R X Z ∧ U.graph Z h = c

/-- The proof c is an outcome of some representatives of the classes a. -/
def ProofOutcome (Q : (∀ i, (S i).Proof) → U.Proof → Prop)
    (a : ∀ i, (S i).ProofClass) (c : U.ProofClass) : Prop :=
  ∃ p : ∀ i, (S i).Proof, (∀ i, (S i).proof (p i) = a i) ∧ ∃ r, Q p r ∧ U.proof r = c

/-- What has to be known about a cut elimination on both sides. -/
structure Agrees (R : (∀ i, (S i).Graph) → CombinatorialProof P' ℓ' → Prop)
    (Q : (∀ i, (S i).Proof) → U.Proof → Prop) : Prop where
  /-- The graph rules respect isomorphism over the fixed targets. -/
  congr : ∀ {X Y Z W}, (∀ i, (X i).1.toData.Iso (Y i).1.toData) → Z.toData.Iso W.toData →
    R X Z → R Y W
  /-- For given proofs the graph outcomes are the graphs of the syntactic outcomes. -/
  same : ∀ p Z, R (fun i => ⟨(S i).cp (p i),(S i).test_cp (p i)⟩) Z ↔
    ∃ r, Q p r ∧ (U.cp r).toData.Iso Z.toData

variable {S U} {R : (∀ i, (S i).Graph) → CombinatorialProof P' ℓ' → Prop}
  {Q : (∀ i, (S i).Proof) → U.Proof → Prop}

/-- Any representatives give the whole set of graph outcomes. -/
theorem Agrees.graph_iff (h : Agrees S U R Q) (X : ∀ i, (S i).Graph)
    (Z : CombinatorialProof P' ℓ') (t : U.test Z) :
    GraphOutcome S U R (fun i => (S i).graph (X i).1 (X i).2) (U.graph Z t) ↔ R X Z := by
  constructor
  · rintro ⟨Y,e,W,_,r,g⟩
    exact h.congr (fun i => graph_eq.mp (e i)) (graph_eq.mp g) r
  · exact fun r => ⟨X,fun _ => rfl,Z,t,r,rfl⟩

/-- **Independence of the representatives** on the syntactic side. -/
theorem Agrees.proof_iff (h : Agrees S U R Q) (p : ∀ i, (S i).Proof) (c : U.ProofClass) :
    ProofOutcome S U Q (fun i => (S i).proof (p i)) c ↔ ∃ r, Q p r ∧ U.proof r = c := by
  constructor
  · rintro ⟨q,e,r,k,rfl⟩
    have a := (h.same q (U.cp r)).mpr ⟨r,k,iso_refl _⟩
    obtain ⟨s,b,i⟩ := (h.same p (U.cp r)).mp
      (h.congr (fun i => ((S i).kernel _ _).mpr (proof_eq.mp (e i))) (iso_refl _) a)
    exact ⟨s,b,proof_eq.mpr ((U.kernel _ _).mp i)⟩
  · exact fun k => ⟨p,fun _ => rfl,k⟩

/-- **D.** The equivalences of the inputs and of the output carry one relation to the other, in
both directions. -/
theorem Agrees.classes (h : Agrees S U R Q) (a : ∀ i, (S i).ProofClass) (c : U.ProofClass) :
    ProofOutcome S U Q a c ↔ GraphOutcome S U R (fun i => (S i).classes (a i)) (U.classes c) := by
  choose p e using fun i => proof_surj (a i)
  obtain rfl : (fun i => (S i).proof (p i)) = a := funext e
  obtain ⟨r,rfl⟩ := proof_surj c
  rw [h.proof_iff]
  refine Iff.trans ?_ (h.graph_iff (fun i => ⟨(S i).cp (p i),(S i).test_cp (p i)⟩) _
    (U.test_cp r)).symm
  rw [h.same]
  exact exists_congr fun s => and_congr_right fun _ => proof_eq.trans (U.kernel _ _).symm

/-- Every graph outcome that passes the output test is the image of a syntactic one. -/
theorem Agrees.surj (h : Agrees S U R Q) (a : ∀ i, (S i).ProofClass) (c : U.GraphClass) :
    GraphOutcome S U R (fun i => (S i).classes (a i)) c ↔ ProofOutcome S U Q a (U.classes.symm c) := by
  rw [h.classes,Equiv.apply_symm_apply]

/-- If the graph rules always have a result then so do the classes. -/
theorem Agrees.total (h : Agrees S U R Q) (t : ∀ X, ∃ Z, R X Z) (a : ∀ i, (S i).ProofClass) :
    ∃ c, ProofOutcome S U Q a c := by
  choose p e using fun i => proof_surj (a i)
  obtain rfl : (fun i => (S i).proof (p i)) = a := funext e
  obtain ⟨Z,r⟩ := t fun i => ⟨(S i).cp (p i),(S i).test_cp (p i)⟩
  obtain ⟨s,k,_⟩ := (h.same p Z).mp r
  exact ⟨U.proof s,(h.proof_iff p _).mpr ⟨s,k,rfl⟩⟩

/-- **The restriction of D to smaller calculi.** Suppose that the inputs lie in smaller calculi
and that every graph outcome passes the test of a smaller output calculus. Then D holds for the
smaller calculi. The run itself takes place in the larger calculus, and its last proof is read up
to the moves of that calculus. Without the hypothesis `closed` an output may belong only to the
larger calculus. -/
theorem Agrees.restrict (h : Agrees S U R Q) {T : ∀ i, System.{u} (P i) (ℓ i)}
    {W : System.{u} P' ℓ'} (f : ∀ i, Hom (T i) (S i)) (g : Hom W U)
    (closed : ∀ (X : ∀ i, (T i).Graph) Z,
      R (fun i => ⟨(X i).1,(f i).test (X i).2⟩) Z → W.test Z) :
    Agrees T W (fun X Z => R (fun i => ⟨(X i).1,(f i).test (X i).2⟩) Z)
      (fun p r => ∃ s, Q (fun i => (f i).map (p i)) s ∧ U.eqv s (g.map r)) where
  congr a i r := h.congr a i r
  same p Z := by
    have c {Z Y : CombinatorialProof P' ℓ'} (i : Z.toData.Iso Y.toData) :
        R (fun i => ⟨(T i).cp (p i),(f i).test ((T i).test_cp (p i))⟩) Z ↔
        R (fun i => ⟨(S i).cp ((f i).map (p i)),(S i).test_cp _⟩) Y :=
      ⟨h.congr (fun i => (f i).same (p i)) i,
        h.congr (fun i => iso_symm ((f i).same (p i))) (iso_symm i)⟩
    constructor
    · intro r
      obtain ⟨s,q,i⟩ := (h.same _ Z).mp ((c (iso_refl _)).mp r)
      obtain ⟨w,j⟩ := (W.image Z).mpr (closed (fun i => ⟨(T i).cp (p i),(T i).test_cp (p i)⟩) Z r)
      exact ⟨w,⟨s,q,(U.kernel _ _).mp (iso_trans i (iso_trans j (g.same w)))⟩,iso_symm j⟩
    · rintro ⟨w,⟨s,q,e⟩,i⟩
      exact (c (iso_refl _)).mpr ((h.same _ Z).mpr
        ⟨s,q,iso_trans ((U.kernel _ _).mpr e) (iso_trans (iso_symm (g.same w)) i)⟩)

end System

/-! ## One statement for a verified fragment -/

/-- **The main theorem for one calculus.** `valid` is the propositional reading of its target.
The four clauses are soundness, the kernel, the image, and the quotient equivalence, which is
determined by the translation. -/
structure Identity {V : Type} {P : SimpleGraph V} {ℓ : V → Atom ℕ} (S : System.{u} P ℓ)
    (valid : Prop) : Prop where
  sound : S.Proof → valid
  kernel : ∀ p q, (S.cp p).toData.Iso (S.cp q).toData ↔ S.eqv p q
  image : ∀ X : CombinatorialProof P ℓ, (∃ p, X.toData.Iso (S.cp p).toData) ↔ S.test X
  classes : ∃! e : S.ProofClass ≃ S.GraphClass, ∀ p, e (S.proof p) = S.graph (S.cp p) (S.test_cp p)

theorem System.identity {V : Type} {P : SimpleGraph V} {ℓ : V → Atom ℕ} (S : System.{u} P ℓ)
    {valid : Prop} (h : S.Proof → valid) : Identity S valid where
  sound := h
  kernel := S.kernel
  image := S.image
  classes := ⟨S.classes,fun _ => rfl,fun e k => S.classes_unique e k⟩

end PWS.LKStar.Unified
