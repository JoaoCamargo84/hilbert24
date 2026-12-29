import ProofsWithoutSyntax.LKStarG10Free
import ProofsWithoutSyntax.LKStarGentzenReplay
import ProofsWithoutSyntax.LKStarDerivationLaws
import ProofsWithoutSyntax.LKStarDerivationRecover
import ProofsWithoutSyntax.LKStarUnweakenedGentzen

/-!
# Cut elimination on classes, without units (G10, stages II and IV)

The classes are those of full LK. By `weakFullEquiv` they are also the classes of LK\*W.

* `Cut`. One cut. `Reduce` of G8b against one complete phase of the strategy of G8e.
* `Tree`. A finite tree of cuts and a prescribed order of its edges. The graph procedure of G8c
  against the programs of G8e. The assembly of the term is chosen after the order.
* `Fixed`. One derivation with cuts anywhere. Its value of G8g against the programs along any
  legal schedule. Here the term is given and the outcomes do not depend on the schedule.

In each case an outcome is a class in a relation. No normal form is singled out.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Unified

open Perm (ASeq Addr)
open Image
open Compound (Frame Reduce ForestReduce Target)
open Gentzen (Paper Elim)

theorem Finitary.target {Γ : ASeq} (h : Finitary Γ) : Target Γ := ⟨h.inc,h.fin⟩
theorem finitary {Γ : ASeq} (h : Target Γ) : Finitary Γ := ⟨h.inc,h.fin⟩

/-! ## One cut -/

namespace Cut

variable {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula}

/-- The two premises, as a family over `Bool`. -/
def seqs (Γ Δ : ASeq) : Bool → ASeq := fun b => cond b Δ Γ

variable (hΓ : Finitary Γ) (hΔ : Finitary Δ) (hΩ : Finitary Ω)

def premises : ∀ b, System.{0} (Weak.target (seqs Γ Δ b)) (Weak.Site.label (Γ:=seqs Γ Δ b))
  | false => full Γ hΓ
  | true => full Δ hΔ

def pair {F : Bool → Type*} (x : F false) (y : F true) : ∀ b, F b
  | false => x
  | true => y

variable (f : Frame Γ Δ Ω i j A)

theorem agrees : System.Agrees (premises hΓ hΔ) (full Ω hΩ)
    (fun X Z => Reduce f (X false).1 (X true).1 Z) (fun p r => Elim f (p false) (p true) r) where
  congr a b r := r.map (a false) (a true) b
  same _ _ := (Gentzen.reach_iff f hΓ.target hΔ.target hΩ.inc).symm

/-- The cut on classes of proofs, and on classes of graphs. -/
def Proofs (a : (full Γ hΓ).ProofClass) (b : (full Δ hΔ).ProofClass)
    (c : (full Ω hΩ).ProofClass) : Prop :=
  System.ProofOutcome (premises hΓ hΔ) (full Ω hΩ)
    (fun p r => Elim f (p false) (p true) r) (pair (F:=fun b => (premises hΓ hΔ b).ProofClass) a b) c

def Graphs (a : (full Γ hΓ).GraphClass) (b : (full Δ hΔ).GraphClass)
    (c : (full Ω hΩ).GraphClass) : Prop :=
  System.GraphOutcome (premises hΓ hΔ) (full Ω hΩ)
    (fun X Z => Reduce f (X false).1 (X true).1 Z)
    (pair (F:=fun b => (premises hΓ hΔ b).GraphClass) a b) c

/-- **D for one cut.** -/
theorem classes (a : (full Γ hΓ).ProofClass) (b : (full Δ hΔ).ProofClass)
    (c : (full Ω hΩ).ProofClass) : Proofs hΓ hΔ hΩ f a b c ↔
      Graphs hΓ hΔ hΩ f ((full Γ hΓ).classes a) ((full Δ hΔ).classes b) ((full Ω hΩ).classes c) := by
  refine ((agrees hΓ hΔ hΩ f).classes _ c).trans (iff_of_eq (congrArg (fun k =>
    System.GraphOutcome (premises hΓ hΔ) (full Ω hΩ) _ k _) (funext fun b => ?_)))
  cases b <;> rfl

/-- On representatives this is the phase itself. -/
theorem proofs_iff (p : Paper Γ) (q : Paper Δ) (r : Paper Ω) :
    Proofs hΓ hΔ hΩ f ((full Γ hΓ).proof p) ((full Δ hΔ).proof q) ((full Ω hΩ).proof r) ↔
      Elim f p q r := by
  have e : pair (F:=fun b => (premises hΓ hΔ b).ProofClass) ((full Γ hΓ).proof p)
      ((full Δ hΔ).proof q) = fun b => (premises hΓ hΔ b).proof
        (pair (F:=fun b => (premises hΓ hΔ b).Proof) p q b) := by
    funext b; cases b <;> rfl
  rw [Proofs,e,(agrees hΓ hΔ hΩ f).proof_iff]
  constructor
  · rintro ⟨s,k,g⟩
    exact k.change (.refl _) (.refl _) (((full_moves hΩ s r).2.2.1).mp (System.proof_eq.mp g))
  · exact fun k => ⟨r,k,rfl⟩

/-- On representatives this is the graph calculation, and also the calculation on forests. -/
theorem graphs_iff {X : Annals Γ} {Y : Annals Δ} {Z : Annals Ω} (x : JoinOK X) (y : JoinOK Y)
    (z : JoinOK Z) : (Graphs hΓ hΔ hΩ f ((full Γ hΓ).graph X x) ((full Δ hΔ).graph Y y)
      ((full Ω hΩ).graph Z z) ↔ Reduce f X Y Z) ∧ (Reduce f X Y Z ↔ ForestReduce f X Y Z) := by
  have e : pair (F:=fun b => (premises hΓ hΔ b).GraphClass) ((full Γ hΓ).graph X x)
      ((full Δ hΔ).graph Y y) = fun b => (premises hΓ hΔ b).graph
        (pair (F:=fun b => (premises hΓ hΔ b).Graph) ⟨X,x⟩ ⟨Y,y⟩ b).1
        (pair (F:=fun b => (premises hΓ hΔ b).Graph) ⟨X,x⟩ ⟨Y,y⟩ b).2 := by
    funext b; cases b <;> rfl
  refine ⟨?_,Compound.forest_compatibility x y⟩
  rw [Graphs,e]
  exact (agrees hΓ hΔ hΩ f).graph_iff _ Z z

include hΓ hΔ hΩ in
/-- Every outcome of proofs in the image is in the image of the same calculus. -/
theorem closed {X : Annals Γ} {Y : Annals Δ} {Z : Annals Ω} (x : JoinOK X) (y : JoinOK Y)
    (r : Reduce f X Y Z) : JoinOK Z := by
  obtain ⟨p,i⟩ := ((full Γ hΓ).image X).mpr x
  obtain ⟨q,j⟩ := ((full Δ hΔ).image Y).mpr y
  obtain ⟨s,_,k⟩ := Gentzen.lift_output f hΓ.target hΔ.target hΩ.inc (r.map i j (iso_refl _))
  exact (joinOK_iff_of_iso k).mp s.joins

theorem total (a : (full Γ hΓ).ProofClass) (b : (full Δ hΔ).ProofClass) :
    ∃ c, Proofs hΓ hΔ hΩ f a b c :=
  (agrees hΓ hΔ hΩ f).total (fun X => by
    obtain ⟨Z,r,_⟩ := Compound.elimination f hΓ.target hΔ.target hΩ.inc (X false).2 (X true).2
    exact ⟨Z,r⟩) _

end Cut

/-! ## Trees of cuts -/

namespace Tree

open CutTree (Diagram Attains start)
open Gentzen.Schedule (Supply Assembled Program)

variable {V E : Type} [Fintype V] [Fintype E] (D : Diagram V E)

/-- One system for every place of the diagram, and one for its residual target. -/
def inputs (v : V) : System.{0} (Weak.target (D.Γ v)) (Weak.Site.label (Γ:=D.Γ v)) :=
  full (D.Γ v) (finitary (D.target v))
def output : System.{0} (Weak.target D.Ω) (Weak.Site.label (Γ:=D.Ω)) :=
  full D.Ω (finitary D.external_target)

def load (X : ∀ v, (inputs D v).Graph) : D.Input := ⟨fun v => (X v).1,fun v => (X v).2⟩

def given (p : ∀ v, Paper (D.Γ v)) : D.Input := ⟨fun v => (p v).cp,fun v => (p v).joins⟩
def supply (p : ∀ v, Paper (D.Γ v)) : Supply (given D p) := ⟨p,fun _ => iso_refl _⟩

/-- The graph procedure in the order es, up to isomorphism of its result. -/
def Graph (es : List E) (X : ∀ v, (inputs D v).Graph) (Z : Annals D.Ω) : Prop :=
  Attains (start (load D X)) es Z

/-- Some assembly of the given proofs runs through the phases es and ends at r. -/
def Proof (es : List E) (p : ∀ v, Paper (D.Γ v)) (r : Paper D.Ω) : Prop :=
  ∃ x, Assembled (supply D p) x ∧ Program x es (.leaf r)

theorem agrees (es : List E) :
    System.Agrees (inputs D) (output D) (Graph D es) (Proof D es) where
  congr {X Y Z W} a i r := by
    obtain ⟨U,o,k⟩ := (CutTree.fixed_order_classes (p:=load D X) (q:=load D Y) a es Z).mp r
    exact ⟨U,o,iso_trans k i⟩
  same p Z := (Gentzen.Schedule.graph_iff (a:=supply D p)).symm.trans
    ⟨fun ⟨x,r,a,b,i⟩ => ⟨r,⟨x,a,b⟩,i⟩,fun ⟨r,⟨x,a,b⟩,i⟩ => ⟨x,r,a,b,i⟩⟩

def Proofs (es : List E) := System.ProofOutcome (inputs D) (output D) (Proof D es)
def Graphs (es : List E) := System.GraphOutcome (inputs D) (output D) (Graph D es)

/-- **D for a tree of cuts and a prescribed order.** -/
theorem classes (es : List E) (a : ∀ v, (inputs D v).ProofClass) (c : (output D).ProofClass) :
    Proofs D es a c ↔ Graphs D es (fun v => (inputs D v).classes (a v)) ((output D).classes c) :=
  (agrees D es).classes a c

/-- There is an outcome exactly for the complete orders of the edges. -/
theorem total_iff (es : List E) (a : ∀ v, (inputs D v).ProofClass) :
    (∃ c, Proofs D es a c) ↔ es.Perm Finset.univ.toList := by
  choose p e using fun v => System.proof_surj (a v)
  obtain rfl : (fun v => (inputs D v).proof (p v)) = a := funext e
  constructor
  · rintro ⟨c,h⟩
    obtain ⟨r,k,_⟩ := ((agrees D es).proof_iff p c).mp h
    obtain ⟨Z,o,_⟩ := ((agrees D es).same p r.cp).mpr ⟨r,k,iso_refl _⟩
    exact CutTree.outcome_iff_order.mp ⟨Z,o⟩
  · intro h
    refine (agrees D es).total (fun X => ?_) _
    obtain ⟨Z,o⟩ := CutTree.outcome_iff_order (s:=start (load D X)).mpr h
    exact ⟨Z,Z,o,iso_refl _⟩

/-- All outcomes stay in the image over the residual target. -/
theorem closed (es : List E) (X : ∀ v, (inputs D v).Graph) {Z : Annals D.Ω}
    (h : Graph D es X Z) : JoinOK Z := CutTree.Attains.images h |>.graph

/-- The elementary reductions of G8d attain the same classes, at completed phases. -/
theorem elementary (es : List E) (p : ∀ v, Paper (D.Γ v)) (Z : Annals D.Ω) :
    Graph D es (fun v => ⟨(p v).cp,(p v).joins⟩) Z ↔
      Elementary.Attains (start (given D p)) es Z :=
  (Gentzen.Schedule.graph_iff (a:=supply D p)).symm.trans
    (Gentzen.Schedule.simulation_iff (a:=supply D p))

end Tree

/-! ## A fixed derivation with cuts -/

namespace Fixed

open Gentzen (Code Free Boundary LK Convert)
open Derivation (Value Legal places Program Same Follows Place)
open Derivation.Figure (read)

variable {Γ : ASeq} {zs : List Addr} {L : Seq} {p q : Code} {σ τ : List Place}

theorem boundary_finitary (u : Boundary Γ zs L) : Finitary Γ :=
  ⟨u.inc,(List.finite_toSet zs).subset fun z h => (u.enum.2 z).mpr h⟩

variable (u : Boundary Γ zs L)

/-- The system of the conclusion. -/
abbrev sys : System.{0} (Weak.target Γ) (Weak.Site.label (Γ:=Γ)) := full Γ (boundary_finitary u)

/-- The classes of the graph evaluation. -/
def graphs (p : Code) : Set (sys u).GraphClass := (sys u).graphSet fun Z => Value p L (read zs Z)

/-- The classes of the cut-free derivations reached along σ. -/
def proofs (p : Code) (σ : List Place) : Set (sys u).ProofClass :=
  (sys u).proofSet fun r => ∃ (q : Code) (f : Free q L), Program p σ q ∧ u.print f = r

/-- **D for a fixed derivation**, along any legal schedule. -/
theorem classes (t : LK p L) (l : Legal (places p) σ) :
    (sys u).classes '' proofs u p σ = graphs u p :=
  System.outcomes_image fun _ => (Derivation.correspondence t l u).trans
    ⟨fun ⟨q,f,a,i⟩ => ⟨_,⟨q,f,a,rfl⟩,i⟩,fun ⟨_,⟨q,f,a,e⟩,i⟩ => ⟨q,f,a,e ▸ i⟩⟩

/-- The graph evaluation along a list σ, with cuts evaluated in that order. No hypothesis on σ is
needed: both sides are empty for the lists that are not legal schedules. -/
theorem scheduled (σ : List Place) : (sys u).classes '' proofs u p σ =
    (sys u).graphSet fun Z => Follows p σ L (read zs Z) :=
  System.outcomes_image fun _ => (Derivation.scheduled_correspondence u).trans
    ⟨fun ⟨q,f,a,i⟩ => ⟨_,⟨q,f,a,rfl⟩,i⟩,fun ⟨_,⟨q,f,a,e⟩,i⟩ => ⟨q,f,a,e ▸ i⟩⟩

theorem schedule_free (t : LK p L) (l : Legal (places p) σ) (k : Legal (places p) τ) :
    proofs u p σ = proofs u p τ :=
  Set.image_injective.mpr (sys u).classes.injective ((classes u t l).trans (classes u t k).symm)

theorem nonempty (t : LK p L) : (graphs u p).Nonempty := by
  obtain ⟨F,v⟩ := Derivation.value_total t
  obtain ⟨Z,j,e⟩ := v.image u
  exact ⟨(sys u).graph Z j,Z,j,v.map e,rfl⟩

theorem mem {Z : Annals Γ} {j : JoinOK Z} :
    (sys u).graph Z j ∈ graphs u p ↔ Value p L (read zs Z) :=
  System.mem_graphSet fun i v => v.map ((Derivation.Figure.read_iso u).mpr i)

include u in
/-- Every value belongs to the image, so no value is lost by passing to classes. -/
theorem closed {Z : Annals Γ} (v : Value p L (read zs Z)) : JoinOK Z := by
  obtain ⟨W,j,e⟩ := v.image u
  exact (joinOK_iff_of_iso ((Derivation.Figure.read_iso u).mp e)).mpr j

/-- **The restriction to cut-free derivations is the kernel theorem**: one class, which is the
translation. -/
theorem cutfree (f : Free p L) : graphs u p = {(sys u).classes ((sys u).proof (u.print f))} := by
  ext z
  obtain ⟨Z,j,rfl⟩ := System.graph_surj z
  exact (mem u (j:=j)).trans ((Derivation.value_print u f).trans
    (((sys u).classes_eq_iff (p:=u.print f) (h:=j)).symm.trans eq_comm))

/-- Two derivations with cuts have the same classes exactly if they are `Same` in G8g. This is
not proposed as an equality of derivations with cuts. -/
theorem same_iff (t : LK p L) (s : LK q L) : graphs u p = graphs u q ↔ Same L p q := by
  constructor
  · intro h
    refine Derivation.same_read u t s fun X => ⟨fun v => ?_,fun v => ?_⟩
    · exact (mem u (j:=closed u v)).mp (h ▸ (mem u).mpr v)
    · exact (mem u (j:=closed u v)).mp (h ▸ (mem u).mpr v)
  · intro h
    ext z
    obtain ⟨Z,j,rfl⟩ := System.graph_surj z
    exact (mem u (j:=j)).trans ((h.all _).trans (mem u (j:=j)).symm)

/-- Equivalent cut-free parts may be exchanged in every context with cuts. -/
theorem replace {N : Seq} {C : Code → Code} (h : Convert N p q) (c : Stepwise.Nest N L C) :
    graphs u (C p) = graphs u (C q) := by
  have s := Derivation.replace h c
  exact (same_iff u s.src s.dst).mpr s

/-- A tree of cuts and one assembly of it. For the orders that the assembly supports the classes
of the tree are those of the assembled derivation. Another assembly may have other classes. -/
theorem assembled {V E : Type} [Fintype V] [Fintype E] {D : CutTree.Diagram V E}
    (g : ∀ v, Paper (D.Γ v)) {x : Gentzen.Term E D.Ω} {es : List E} (o : Boundary D.Ω zs L)
    (h : Gentzen.Schedule.Assembled (Tree.supply D g) x) (l : Derivation.Listed x zs L p)
    (s : Stepwise.Supports es x) (k : es.Perm Finset.univ.toList) {Z : Annals D.Ω} (j : JoinOK Z) :
    Tree.Graphs D es (fun v => (Tree.inputs D v).classes ((Tree.inputs D v).proof (g v)))
      ((Tree.output D).graph Z j) ↔ (sys o).graph Z j ∈ graphs o p := by
  refine ((Tree.agrees D es).graph_iff (fun v => ⟨(g v).cp,(g v).joins⟩) Z j).trans ?_
  exact (Derivation.fixed_assembly h l s k).trans (mem o (j:=j)).symm

end Fixed

/-! ## Outputs outside the smaller calculus -/

/-- The fragment without weakening is closed under one cut. Here the output calculus is the input
calculus. -/
theorem unweakened_closed {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula} (hΓ : Finitary Γ)
    (hΔ : Finitary Δ) (hΩ : Finitary Ω) (f : Frame Γ Δ Ω i j A)
    {X : Annals Γ} {Y : Annals Δ} {Z : Annals Ω}
    (x : (unweakened Γ hΓ.inc).test X) (y : (unweakened Δ hΔ.inc).test Y) (r : Reduce f X Y Z) :
    (unweakened Ω hΩ.inc).test Z :=
  ⟨Cut.closed hΓ hΔ hΩ f x.1 y.1 r,
    Unweakened.reduce f hΓ.inc hΔ.inc hΩ.inc x.1 y.1 x.2 y.2 r⟩

end PWS.LKStar.Unified
