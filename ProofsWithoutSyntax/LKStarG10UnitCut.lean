import ProofsWithoutSyntax.LKStarG10Units
import ProofsWithoutSyntax.LKStarG10Cut
import ProofsWithoutSyntax.LKStarUnitEGentzenReplay
import ProofsWithoutSyntax.LKStarUnitETreeWeak
import ProofsWithoutSyntax.LKStarDerivationUnitAnnals

/-!
# Cut elimination on classes, with units (G10, stages III and IV)

There are two calculi. In full LK a phase is that of G8e. In LK\*W a phase ends by merging equal
truth axioms, and on graphs by the collapse of twins. The inputs and the outputs are classes of
the same calculus in both cases.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Unified

set_option linter.concreteInstances false

open PWS.LKStar.Unified (System Hom)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open Units.Image (Annals Site target JoinOK UnitOK)
open Structural (Policy narrow wide)
open Structural.Perm (ASeq Addr)
open Structural.Compound (Frame Reduce WeakReduce Target)
open Structural.Gentzen (Paper Outcome Related Strict given)
open Structural.Elementary (rule rule_lawful)

theorem Finitary.target {Γ : ASeq} (h : Finitary Γ) : Target Γ := ⟨h.inc,h.fin⟩
theorem finitary {Γ : ASeq} (h : Target Γ) : Finitary Γ := ⟨h.inc,h.fin⟩

/-- The system of LK\*W, and a proof of it as an ordinary proof. -/
abbrev slim (Γ : ASeq) (h : Finitary Γ) : System.{0} (target Γ) (Site.label (Γ:=Γ)) :=
  @weak narrow Γ h

def ordinary {Γ : ASeq} {h : Finitary Γ} (p : (slim Γ h).Proof) : Paper Γ := given p.1 p.2

theorem ordinary_iso {Γ : ASeq} {h : Finitary Γ} (p : (slim Γ h).Proof) :
    ((slim Γ h).cp p).toData.Iso (ordinary p).cp.toData := Structural.Image.Narrow.annals_full p.2

theorem strict_ordinary {Γ : ASeq} {h : Finitary Γ} {r : Paper Γ} (s : Strict r) :
    ∃ p : (slim Γ h).Proof, ordinary p = r := by
  obtain ⟨t,a,e⟩ := s
  obtain ⟨_,_,_⟩ := r
  subst e
  exact ⟨⟨t,a⟩,rfl⟩

/-! ## One cut -/

namespace Cut

variable {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula}

def seqs (Γ Δ : ASeq) : Bool → ASeq := fun b => cond b Δ Γ

variable (hΓ : Finitary Γ) (hΔ : Finitary Δ) (hΩ : Finitary Ω) (f : Frame Γ Δ Ω i j A)

def fulls : ∀ b, System.{0} (target (seqs Γ Δ b)) (Site.label (Γ:=seqs Γ Δ b))
  | false => full Γ hΓ
  | true => full Δ hΔ

def slims : ∀ b, System.{0} (target (seqs Γ Δ b)) (Site.label (Γ:=seqs Γ Δ b))
  | false => slim Γ hΓ
  | true => slim Δ hΔ

/-- **D for one cut in full LK with units.** -/
theorem full_agrees : System.Agrees (fulls hΓ hΔ) (full Ω hΩ)
    (fun X Z => Reduce f (X false).1 (X true).1 Z)
    (fun p r => Outcome false f (p false) (p true) r) where
  congr a b r := ((rule_lawful false).congr (a false) (a true) b).mp r
  same _ _ := ⟨fun h => Structural.Gentzen.outcome_lifts f hΩ.inc h,
    fun ⟨_,k,i⟩ => ((rule_lawful false).congr (iso_refl _) (iso_refl _) i).mp k.project⟩

/-- **D for one cut in LK\*W with units.** Both premises and the result are proofs of LK\*W. -/
theorem weak_agrees : System.Agrees (slims hΓ hΔ) (slim Ω hΩ)
    (fun X Z => WeakReduce f (X false).1 (X true).1 Z)
    (fun p r => Outcome true f (ordinary (h:=hΓ) (p false)) (ordinary (h:=hΔ) (p true))
      (ordinary r)) where
  congr a b r := ((rule_lawful true).congr (a false) (a true) b).mp r
  same p Z := by
    have c := (rule_lawful true).congr (f:=f) (ordinary_iso (h:=hΓ) (p false))
      (ordinary_iso (h:=hΔ) (p true)) (iso_refl Z.toData)
    constructor
    · intro h
      obtain ⟨r,k,i⟩ := Structural.Gentzen.outcome_lifts f hΩ.inc (c.mp h)
      obtain ⟨s,rfl⟩ := strict_ordinary (h:=hΩ) k.strict
      exact ⟨s,k,iso_trans (ordinary_iso s) i⟩
    · rintro ⟨r,k,i⟩
      exact c.mpr (((rule_lawful true).congr (iso_refl _) (iso_refl _)
        (iso_trans (iso_symm (ordinary_iso r)) i)).mp k.project)

theorem full_total (a : ∀ b, (fulls hΓ hΔ b).ProofClass) : ∃ c, System.ProofOutcome (fulls hΓ hΔ)
    (full Ω hΩ) (fun p r => Outcome false f (p false) (p true) r) a c :=
  (full_agrees hΓ hΔ hΩ f).total (fun X => (rule_lawful false).total f hΓ.target hΔ.target hΩ.inc
    (X false).2 (X true).2) a

theorem weak_total (a : ∀ b, (slims hΓ hΔ b).ProofClass) : ∃ c, System.ProofOutcome (slims hΓ hΔ)
    (slim Ω hΩ) (fun p r => Outcome true f (ordinary (h:=hΓ) (p false))
      (ordinary (h:=hΔ) (p true)) (ordinary r)) a c :=
  (weak_agrees hΓ hΔ hΩ f).total (fun X => (rule_lawful true).total f hΓ.target hΔ.target hΩ.inc
    (X false).2.1 (X true).2.1) a

end Cut

/-! ## Trees of cuts -/

namespace Tree

open Structural.CutTree (Diagram Attains start)
open Structural.Gentzen.Schedule (Supply Assembled Program)

variable {V E : Type} [Fintype V] [Fintype E] (D : Diagram V E)

def inputs (v : V) : System.{0} (target (D.Γ v)) (Site.label (Γ:=D.Γ v)) :=
  full (D.Γ v) (finitary (D.target v))
def output : System.{0} (target D.Ω) (Site.label (Γ:=D.Ω)) := full D.Ω (finitary D.external_target)

def slimInputs (v : V) : System.{0} (target (D.Γ v)) (Site.label (Γ:=D.Γ v)) :=
  slim (D.Γ v) (finitary (D.target v))
def slimOutput : System.{0} (target D.Ω) (Site.label (Γ:=D.Ω)) :=
  slim D.Ω (finitary D.external_target)

def load (X : ∀ v, (inputs D v).Graph) : D.Input := ⟨fun v => (X v).1,fun v => (X v).2⟩
def slimLoad (X : ∀ v, (slimInputs D v).Graph) : D.Input :=
  ⟨fun v => (X v).1,fun v => (X v).2.1⟩
def input (p : ∀ v, Paper (D.Γ v)) : D.Input := ⟨fun v => (p v).cp,fun v => (p v).joins⟩
def supply (p : ∀ v, Paper (D.Γ v)) : Supply (input D p) := ⟨p,fun _ => iso_refl _⟩

/-- Some assembly of the given proofs runs through the phases es and ends at r. -/
def Proof (es : List E) (p : ∀ v, Paper (D.Γ v)) (r : Paper D.Ω) : Prop :=
  ∃ x, Assembled (supply D p) x ∧ Program false x es (.leaf r)

/-- **D for a tree of cuts in full LK with units**, for a prescribed order. -/
theorem full_agrees (es : List E) : System.Agrees (inputs D) (output D)
    (fun X Z => Attains (rule false) (start (load D X)) es Z) (Proof D es) where
  congr {X Y Z W} a i r := by
    obtain ⟨U,o,k⟩ := (Structural.CutTree.fixed_order_classes (rule_lawful false) (p:=load D X)
      (q:=load D Y) a es Z).mp r
    exact ⟨U,o,iso_trans k i⟩
  same p Z := (Structural.Gentzen.Schedule.graph_iff (w:=false) (a:=supply D p)).symm.trans
    ⟨fun ⟨x,r,a,b,i⟩ => ⟨r,⟨x,a,b⟩,i⟩,fun ⟨r,⟨x,a,b⟩,i⟩ => ⟨x,r,a,b,i⟩⟩

/-- The run of LK\*W, read up to the equations of cut-free proofs. -/
def SlimProof (es : List E) (p : ∀ v, (slimInputs D v).Proof) (r : (slimOutput D).Proof) : Prop :=
  ∃ x s, Assembled (supply D fun v => ordinary (h:=finitary (D.target v)) (p v)) x ∧ Program true x es (.leaf s) ∧
    Related s (ordinary (h:=finitary D.external_target) r)

/-- **D for a tree of cuts in LK\*W with units.** All premises and the result are in LK\*W. -/
theorem weak_agrees (es : List E) : System.Agrees (slimInputs D) (slimOutput D)
    (fun X Z => Attains (rule true) (start (slimLoad D X)) es Z) (SlimProof D es) where
  congr {X Y Z W} a i r := by
    obtain ⟨U,o,k⟩ := (Structural.CutTree.fixed_order_classes (rule_lawful true) (p:=slimLoad D X)
      (q:=slimLoad D Y) a es Z).mp r
    exact ⟨U,o,iso_trans k i⟩
  same p Z := by
    let I : D.Input := slimLoad D fun v => ⟨(slimInputs D v).cp (p v),(slimInputs D v).test_cp _⟩
    have c := Structural.CutTree.fixed_order_classes (rule_lawful true) (p:=I)
      (q:=input D fun v => ordinary (h:=finitary (D.target v)) (p v)) (fun v => ordinary_iso (h:=finitary (D.target v)) (p v)) es Z
    have g := Structural.Gentzen.Schedule.graph_iff (w:=true) (es:=es) (Z:=Z)
      (a:=supply D fun v => ordinary (h:=finitary (D.target v)) (p v))
    constructor
    · intro h
      obtain ⟨x,s,a,b,i⟩ := g.mpr (c.mp h)
      have k : I.Weak := fun v => ((slimInputs D v).test_cp (p v)).2 rfl
      have t : (slimOutput D).test Z := ⟨(Structural.CutTree.Attains.images h).graph,
        fun _ => ((Structural.CutTree.Attains.images h).weak).mp
          (Structural.CutTree.weak_outcome h (.inr (Structural.CutTree.start_weak k)))⟩
      obtain ⟨r,e⟩ := ((slimOutput D).image Z).mpr t
      exact ⟨r,⟨x,s,a,b,Structural.Gentzen.related_iff.mpr
        (iso_trans i (iso_trans e (ordinary_iso (h:=finitary D.external_target) r)))⟩,iso_symm e⟩
    · rintro ⟨r,⟨x,s,a,b,e⟩,i⟩
      exact c.mpr (g.mp ⟨x,s,a,b,iso_trans (Structural.Gentzen.related_iff.mp e)
        (iso_trans (iso_symm (ordinary_iso (h:=finitary D.external_target) r)) i)⟩)

end Tree

/-! ## A fixed derivation with cuts -/

namespace Fixed

open Structural.Gentzen (Code Free Boundary LK)
open Structural.Derivation (Value Legal places Program Same Place Slim)
open Structural.Derivation.Figure (read)

variable {Γ : ASeq} {zs : List Addr} {L : Seq} {p q : Code} {σ τ : List Place} {w : Bool}

theorem boundary_finitary (u : Boundary Γ zs L) : Finitary Γ :=
  ⟨u.inc,(List.finite_toSet zs).subset fun z h => (u.enum.2 z).mpr h⟩

variable (u : Boundary Γ zs L)

abbrev sys : System.{0} (target Γ) (Site.label (Γ:=Γ)) := full Γ (boundary_finitary u)

/-- The Boolean w selects the calculus, as in G8g. It is true in LK\*W. -/
def graphs (w : Bool) (p : Code) : Set (sys u).GraphClass :=
  (sys u).graphSet fun Z => Value w p L (read zs Z)

def proofs (w : Bool) (p : Code) (σ : List Place) : Set (sys u).ProofClass :=
  (sys u).proofSet fun r => ∃ (q : Code) (f : Free q L), Program w p σ q ∧ u.print f = r

/-- **D for a fixed derivation with units**, along any legal schedule. -/
theorem classes (t : LK p L) (l : Legal (places p) σ) :
    (sys u).classes '' proofs u w p σ = graphs u w p :=
  System.outcomes_image fun _ => (Structural.Derivation.correspondence t l u).trans
    ⟨fun ⟨q,f,a,i⟩ => ⟨_,⟨q,f,a,rfl⟩,i⟩,fun ⟨_,⟨q,f,a,e⟩,i⟩ => ⟨q,f,a,e ▸ i⟩⟩

theorem schedule_free (t : LK p L) (l : Legal (places p) σ) (k : Legal (places p) τ) :
    proofs u w p σ = proofs u w p τ :=
  Set.image_injective.mpr (sys u).classes.injective ((classes u t l).trans (classes u t k).symm)

theorem nonempty (t : LK p L) : (graphs u w p).Nonempty := by
  obtain ⟨F,v⟩ := Structural.Derivation.value_total (w:=w) t
  obtain ⟨Z,j,e⟩ := v.image u
  exact ⟨(sys u).graph Z j,Z,j,v.map e,rfl⟩

theorem mem {Z : Annals Γ} {j : JoinOK Z} :
    (sys u).graph Z j ∈ graphs u w p ↔ Value w p L (read zs Z) :=
  System.mem_graphSet fun i v => v.map ((Structural.Derivation.Figure.read_iso u).mpr i)

theorem cutfree (f : Free p L) :
    graphs u w p = {(sys u).classes ((sys u).proof (u.print f))} := by
  ext z
  obtain ⟨Z,j,rfl⟩ := System.graph_surj z
  exact (mem u (j:=j)).trans ((Structural.Derivation.value_print u f).trans
    (((sys u).classes_eq_iff (p:=u.print f) (h:=j)).symm.trans eq_comm))

/-- Uniqueness of the result, for one class of outcomes. -/
theorem subsingleton_iff : (graphs u w p).Subsingleton ↔ Structural.Derivation.Sole w L p := by
  constructor
  · intro h F G a b
    obtain ⟨X,i,x⟩ := a.image u
    obtain ⟨Y,j,y⟩ := b.image u
    have e := h ((mem u (j:=i)).mpr (a.map x)) ((mem u (j:=j)).mpr (b.map y))
    exact x.trans (((Structural.Derivation.Figure.read_iso u).mpr (System.graph_eq.mp e)).trans
      y.symm)
  · rintro h _ ⟨X,i,a,rfl⟩ _ ⟨Y,j,b,rfl⟩
    exact System.graph_eq.mpr ((Structural.Derivation.Figure.read_iso u).mp (h _ _ a b))

/-- The outcomes of an LK\*W derivation belong to LK\*W. -/
theorem weak_closed (t : Slim True p L) (l : Legal (places p) σ) {c : (sys u).ProofClass}
    (h : c ∈ proofs u true p σ) :
    c ∈ Set.range (weakFull Γ (boundary_finitary u)).onProofs := by
  obtain ⟨r,⟨q,f,a,rfl⟩,rfl⟩ := h
  refine (full_from_weak _ _).mpr ?_
  exact (((Structural.Derivation.correspondence t.judges l u).mpr
    ⟨q,f,a,iso_refl _⟩).units t u).2

end Fixed

/-- **Termination with units**, for full LK and for LK\*W. Completed phases terminate, every
derivation has a cut-free derivation at the end of a run of phases, and a run that cannot be
continued is cut-free. Nothing is stated about single graph steps inside a fixed derivation. -/
theorem termination (w : Bool) :
    (WellFounded fun q p : Structural.Gentzen.Code => ∃ π, Structural.Derivation.Act w π p q) ∧
    (∀ p L, Structural.Gentzen.LK p L → ∃ σ q, Structural.Derivation.Program w p σ q ∧
      Structural.Gentzen.Free q L) ∧
    ∀ p L σ q, Structural.Gentzen.LK p L → Structural.Derivation.Program w p σ q →
      (∀ π r, ¬Structural.Derivation.Act w π q r) → Structural.Gentzen.Free q L :=
  ⟨Structural.Derivation.termination w,fun _ _ => Structural.Derivation.some_program,
    fun _ _ _ _ t h k => (Structural.Derivation.maximal_phases t h k).1⟩

end PWS.LKStar.Units.Unified
