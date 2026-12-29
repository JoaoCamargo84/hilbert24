import ProofsWithoutSyntax.LKStarG10Entry
import ProofsWithoutSyntax.LKStarG10Cut
import ProofsWithoutSyntax.LKStarG10UnitCut
import ProofsWithoutSyntax.LKStarUnweakenedTree
import ProofsWithoutSyntax.LKStarGentzenExample
import ProofsWithoutSyntax.LKStarCompoundCoverage
import ProofsWithoutSyntax.LKStarCompoundObstruction
import ProofsWithoutSyntax.LKStarDerivationSchedule
import ProofsWithoutSyntax.LKStarDerivationPaths

/-!
# Normalization on classes (G10, part D)

`Agrees` for one cut, for trees and for a fixed derivation is in `LKStarG10Cut.lean`, and with
units in `LKStarG10UnitCut.lean`. Here are

* the smaller input and output calculi: LK\*W, and the fragment without weakening;
* outputs that belong only to a larger calculus than the inputs;
* uniqueness: when a derivation with cuts has one class, and the 4 and 2 classes of the two orders
  of one tree;
* the four separate statements on termination.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Unified

open Perm (ASeq Addr)
open Image
open Atomic (StrongAt)
open Compound (Frame Reduce Target)
open Gentzen (Paper Elim)

variable {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula}

/-! ## The fragment without weakening -/

def Hom.comp {V : Type} {P : SimpleGraph V} {ℓ : V → Atom ℕ} {S T U : System.{0} P ℓ}
    (g : Hom T U) (f : Hom S T) : Hom S U :=
  ⟨fun p => g.map (f.map p),fun p => iso_trans (f.same p) (g.same _)⟩

def unweakenedStrong (Γ : ASeq) (h : Finitary Γ) : Hom (unweakened Γ h.inc) (strong Γ h.inc) :=
  ⟨fun p => p.1,fun _ => iso_refl _⟩

def unweakenedFull (Γ : ASeq) (h : Finitary Γ) : Hom (unweakened Γ h.inc) (full Γ h) :=
  (weakFull Γ h).comp ((strongWeak Γ h).comp (unweakenedStrong Γ h))

/-- The Mix-free part of the fragment. -/
def unweakenedFree (Γ : ASeq) (hi : Perm.Incomp Γ) :
    System.{0} (Weak.target Γ) (Weak.Site.label (Γ:=Γ)) :=
  (unweakened Γ hi).restrict (fun p => MixFree.mixes p.1.1 = 0)
    (fun X => (JoinOK X ∧ Unweakened X) ∧ Nat.card X.W = 2 * (1 + joins X))
    (fun X => by
      have b := unweakened_mixes_iff hi X 0
      constructor
      · rintro ⟨⟨⟨t,h⟩,n⟩,m,e⟩
        obtain ⟨s,u⟩ := b.mpr ⟨t,h,n,m,e⟩
        exact ⟨⟨s.data.2.1,u⟩,s.data.2.2⟩
      · rintro ⟨⟨a,u⟩,c⟩
        obtain ⟨t,h,n,m,e⟩ := b.mp ⟨(strong_image_mixes_iff hi X 0).mpr ⟨u.covers,a,c⟩,u⟩
        exact ⟨⟨⟨t,h⟩,n⟩,m,e⟩)

theorem unweakenedFree_test (hi : Perm.Incomp Γ) (X : Annals Γ) :
    (unweakenedFree Γ hi).test X ↔ StrongAt X 0 ∧ Unweakened X :=
  ⟨fun ⟨⟨a,u⟩,c⟩ => ⟨(strong_image_mixes_iff hi X 0).mpr ⟨u.covers,a,c⟩,u⟩,
    fun ⟨s,u⟩ => ⟨⟨s.data.2.1,u⟩,s.data.2.2⟩⟩

def unweakenedFreeFull (Γ : ASeq) (h : Finitary Γ) : Hom (unweakenedFree Γ h.inc) (full Γ h) :=
  (unweakenedFull Γ h).comp ⟨fun p => p.1,fun _ => iso_refl _⟩

theorem unweakenedFree_identity (h : Finitary Γ) : Identity (unweakenedFree Γ h.inc) (Valid Γ) :=
  (unweakenedFree Γ h.inc).identity (sound h _)

namespace Cut

variable (hΓ : Finitary Γ) (hΔ : Finitary Δ) (hΩ : Finitary Ω) (f : Frame Γ Δ Ω i j A)

/-- A family of calculi at the two premises. -/
abbrev two (S : ∀ Γ, Finitary Γ → System.{0} (Weak.target Γ) (Weak.Site.label (Γ:=Γ))) :
    ∀ b, System.{0} (Weak.target (seqs Γ Δ b)) (Weak.Site.label (Γ:=seqs Γ Δ b))
  | false => S Γ hΓ
  | true => S Δ hΔ

def twoHom (S : ∀ Γ, Finitary Γ → System.{0} (Weak.target Γ) (Weak.Site.label (Γ:=Γ)))
    (g : ∀ Γ h, Hom (S Γ h) (full Γ h)) : ∀ b, Hom (two hΓ hΔ S b) (premises hΓ hΔ b)
  | false => g Γ hΓ
  | true => g Δ hΔ

/-- **One cut in LK\*W.** Premises and results are proofs of LK\*W. -/
theorem weak_agrees :
    System.Agrees (two hΓ hΔ weak) (weak Ω hΩ)
      (fun X Z => Reduce f (X false).1 (X true).1 Z)
      (fun p r => ∃ s, Elim f ((weakFull Γ hΓ).map (p false)) ((weakFull Δ hΔ).map (p true)) s ∧
        (full Ω hΩ).eqv s ((weakFull Ω hΩ).map r)) :=
  (agrees hΓ hΔ hΩ f).restrict (T:=two hΓ hΔ weak) (W:=weak Ω hΩ)
  (twoHom hΓ hΔ weak weakFull) (weakFull Ω hΩ)
  fun X _ r => closed hΓ hΔ hΩ f (X false).2 (X true).2 r

/-- **One cut without weakening.** No larger output calculus is needed. -/
theorem unweakened_agrees :
    System.Agrees (two hΓ hΔ fun Γ h => unweakened Γ h.inc) (unweakened Ω hΩ.inc)
      (fun X Z => Reduce f (X false).1 (X true).1 Z)
      (fun p r => ∃ s, Elim f ((unweakenedFull Γ hΓ).map (p false)) ((unweakenedFull Δ hΔ).map (p true)) s ∧
        (full Ω hΩ).eqv s ((unweakenedFull Ω hΩ).map r)) :=
  (agrees hΓ hΔ hΩ f).restrict
  (T:=two hΓ hΔ fun Γ h => unweakened Γ h.inc) (W:=unweakened Ω hΩ.inc)
  (twoHom hΓ hΔ _ unweakenedFull) (unweakenedFull Ω hΩ)
  fun X _ r => unweakened_closed hΓ hΔ hΩ f (X false).2 (X true).2 r

/-- The same for its Mix-free part. -/
theorem unweakenedFree_agrees :
    System.Agrees (two hΓ hΔ fun Γ h => unweakenedFree Γ h.inc) (unweakenedFree Ω hΩ.inc)
      (fun X Z => Reduce f (X false).1 (X true).1 Z)
      (fun p r => ∃ s, Elim f ((unweakenedFreeFull Γ hΓ).map (p false)) ((unweakenedFreeFull Δ hΔ).map (p true)) s ∧
        (full Ω hΩ).eqv s ((unweakenedFreeFull Ω hΩ).map r)) :=
  (agrees hΓ hΔ hΩ f).restrict
  (T:=two hΓ hΔ fun Γ h => unweakenedFree Γ h.inc) (W:=unweakenedFree Ω hΩ.inc)
  (twoHom hΓ hΔ _ unweakenedFreeFull) (unweakenedFreeFull Ω hΩ)
  fun X Z r => by
    obtain ⟨a,b⟩ := (unweakenedFree_test hΓ.inc _).mp (X false).2
    obtain ⟨c,d⟩ := (unweakenedFree_test hΔ.inc _).mp (X true).2
    exact (unweakenedFree_test hΩ.inc Z).mpr (Unweakened.reduce_mixfree f hΩ.inc a c b d r)

end Cut

namespace Tree

variable {V E : Type} [Fintype V] [Fintype E] (D : CutTree.Diagram V E)

theorem weak_agrees (es : List E) :
    System.Agrees (fun v => weak (D.Γ v) (finitary (D.target v))) (weak D.Ω (finitary D.external_target))
      (fun X Z => CutTree.Attains (CutTree.start ⟨fun v => (X v).1,fun v => (weakFull _
        (finitary (D.target v))).test (X v).2⟩) es Z)
      (fun p r => ∃ s, Proof D es (fun v => (weakFull _ (finitary (D.target v))).map (p v)) s ∧
        (output D).eqv s ((weakFull _ (finitary D.external_target)).map r)) :=
  (agrees D es).restrict
  (T:=fun v => weak (D.Γ v) (finitary (D.target v))) (W:=weak D.Ω (finitary D.external_target))
  (fun _ => weakFull _ _) (weakFull _ _)
  fun X _ r => closed D es (fun v => ⟨(X v).1,(X v).2⟩) r

/-- **Trees of cuts without weakening**, in every order. -/
theorem unweakened_agrees (es : List E) :
    System.Agrees (fun v => unweakened (D.Γ v) (D.target v).inc) (unweakened D.Ω D.external_target.inc)
      (fun X Z => CutTree.Attains (CutTree.start ⟨fun v => (X v).1,fun v => (unweakenedFull _
        (finitary (D.target v))).test (X v).2⟩) es Z)
      (fun p r => ∃ s, Proof D es (fun v => (unweakenedFull _ (finitary (D.target v))).map (p v)) s ∧
        (output D).eqv s ((unweakenedFull _ (finitary D.external_target)).map r)) :=
  (agrees D es).restrict
  (T:=fun v => unweakened (D.Γ v) (D.target v).inc) (W:=unweakened D.Ω D.external_target.inc)
  (fun v => unweakenedFull _ (finitary (D.target v))) (unweakenedFull _ (finitary D.external_target))
  fun X Z r => by
    obtain ⟨U,o,e⟩ := r
    have u := Unweakened.outcome_light o (Unweakened.start_light fun v => (X v).2.2)
    exact ⟨(joinOK_iff_of_iso e).mp o.images.graph,unweakened_of_iso e u⟩

theorem unweakenedFree_agrees (es : List E) :
    System.Agrees (fun v => unweakenedFree (D.Γ v) (D.target v).inc) (unweakenedFree D.Ω D.external_target.inc)
      (fun X Z => CutTree.Attains (CutTree.start ⟨fun v => (X v).1,fun v => (unweakenedFreeFull _
        (finitary (D.target v))).test (X v).2⟩) es Z)
      (fun p r => ∃ s, Proof D es (fun v => (unweakenedFreeFull _ (finitary (D.target v))).map (p v)) s ∧
        (output D).eqv s ((unweakenedFreeFull _ (finitary D.external_target)).map r)) :=
  (agrees D es).restrict
  (T:=fun v => unweakenedFree (D.Γ v) (D.target v).inc)
  (W:=unweakenedFree D.Ω D.external_target.inc)
  (fun v => unweakenedFreeFull _ (finitary (D.target v)))
  (unweakenedFreeFull _ (finitary D.external_target))
  fun X Z r => by
    obtain ⟨U,o,e⟩ := r
    have t := fun v => (unweakenedFree_test (D.target v).inc _).mp (X v).2
    obtain ⟨u,s⟩ := Unweakened.outcome_pure o (Unweakened.start_light fun v => (t v).2)
      (Unweakened.start_pure fun v => (t v).1)
    exact ((unweakenedFree _ D.external_target.inc).test_congr e).mp
      ((unweakenedFree_test D.external_target.inc U).mpr ⟨s,u⟩)

end Tree

/-! ## Outputs that belong only to a larger calculus -/

/-- Two proofs of LK\* and a cut between them with a result that is not in LK\*, only in LK\*W. -/
theorem strong_not_closed : ∃ (Γ Δ Ω : ASeq) (i j : Addr) (A : Formula) (hΓ : Finitary Γ)
    (hΔ : Finitary Δ) (hΩ : Finitary Ω) (f : Frame Γ Δ Ω i j A)
    (X : Annals Γ) (Y : Annals Δ) (Z : Annals Ω), (strong Γ hΓ.inc).test X ∧
      (strong Δ hΔ.inc).test Y ∧ Reduce f X Y Z ∧ (weak Ω hΩ).test Z ∧
      ¬(strong Ω hΩ.inc).test Z := by
  obtain ⟨X,Y,Z,t,x,y,_,c⟩ := Compound.Examples.coverage_example
  obtain ⟨f,r⟩ := t.step
  exact ⟨_,_,_,_,_,_,finitary t.first.target,finitary t.second.target,finitary t.result.target,f,
    X,Y,Z,⟨x.data.1,x.data.2.1⟩,⟨y.data.1,y.data.2.1⟩,r,
    t.result.images.graph,fun k => c k.1⟩

/-- Two Mix-free proofs with a result that needs Mix, in LK\*W and in full LK. -/
theorem free_not_closed : ∃ (Γ Δ Ω : ASeq) (i j : Addr) (A : Formula) (hΓ : Finitary Γ)
    (hΔ : Finitary Δ) (hΩ : Finitary Ω) (f : Frame Γ Δ Ω i j A)
    (X : Annals Γ) (Y : Annals Δ) (Z : Annals Ω), (fullFree Γ hΓ).test X ∧
      (fullFree Δ hΔ).test Y ∧ Reduce f X Y Z ∧ (full Ω hΩ).test Z ∧
      ¬(fullFree Ω hΩ).test Z := by
  obtain ⟨X,Y,Z,t,_,x,_,y,_,_,_,_,z⟩ := Compound.Examples.mixfree_obstruction
  obtain ⟨f,r⟩ := t.step
  have a := t.first.target
  have b := t.second.target
  have c := t.result.target
  exact ⟨_,_,_,_,_,_,finitary a,finitary b,finitary c,f,X,Y,Z,
    (full_image_mixfree_iff a.inc a.fin X).mp x,(full_image_mixfree_iff b.inc b.fin Y).mp y,r,
    t.result.images.graph,fun k => z ((full_image_mixfree_iff c.inc c.fin Z).mpr k)⟩

/-! ## Uniqueness -/

namespace Fixed

open Gentzen (Code Free Boundary LK)
open Derivation (Value Legal places Program Same Sole Act)

variable {zs : List Addr} {L : Seq} {p q : Code} {σ : List Derivation.Place}
  (u : Boundary Γ zs L)

/-- A derivation with cuts has one class exactly if its result is unique. This can fail, so an
equality with one chosen normal form is not claimed for every derivation. -/
theorem subsingleton_iff : (graphs u p).Subsingleton ↔ Sole L p := by
  constructor
  · intro h F G a b
    obtain ⟨X,i,x⟩ := a.image u
    obtain ⟨Y,j,y⟩ := b.image u
    have e := h ((mem u (j:=i)).mpr (a.map x)) ((mem u (j:=j)).mpr (b.map y))
    exact x.trans (((Derivation.Figure.read_iso u).mpr (System.graph_eq.mp e)).trans y.symm)
  · rintro h _ ⟨X,i,a,rfl⟩ _ ⟨Y,j,b,rfl⟩
    exact System.graph_eq.mpr ((Derivation.Figure.read_iso u).mp (h _ _ a b))

/-- The classes are those of one cut-free q exactly if p and q have the same results. -/
theorem single_iff (t : LK p L) (f : Free q L) :
    graphs u p = {(sys u).classes ((sys u).proof (u.print f))} ↔ Same L p q := by
  rw [← cutfree u f]
  exact same_iff u t f.admitCuts

/-- **Existence of a normalizing strategy.** The run is a path of actual reductions, and the
class of its end is one of the classes of the derivation. -/
theorem strategy (t : LK p L) : ∃ (σ : List Derivation.Place) (q : Code) (f : Free q L),
    Legal (places p) σ ∧ Program p σ q ∧ Gentzen.Walk L p q ∧
      (sys u).classes ((sys u).proof (u.print f)) ∈ graphs u p := by
  obtain ⟨σ,q,h,f⟩ := Derivation.some_program t
  have l := (Derivation.schedules t).mp ⟨q,h,f⟩
  refine ⟨σ,q,f,l,h,h.walk t,?_⟩
  rw [← classes u t l]
  exact ⟨_,⟨_,⟨q,f,h,rfl⟩,rfl⟩,rfl⟩

end Fixed

/-- **Termination, four separate statements.**
1. Completed phases terminate for every strategy.
2. Every derivation has a cut-free derivation at the end of some run of phases.
3. A run of phases that cannot be continued is cut-free, and a finite path of single graph steps
   that cannot be continued is a legal schedule with a result.
4. Without the condition to finish a phase, single steps can go on forever. -/
theorem termination :
    (WellFounded fun q p : Gentzen.Code => ∃ π, Derivation.Act π p q) ∧
    (∀ p L, Gentzen.LK p L → ∃ σ q, Derivation.Program p σ q ∧ Gentzen.Free q L) ∧
    (∀ p L σ q, Gentzen.LK p L → Derivation.Program p σ q →
      (∀ π r, ¬Derivation.Act π q r) → Gentzen.Free q L) ∧
    (∀ p L u g, Gentzen.LK p L →
      Stepwise.Trek Derivation.Draw u (.rest (Derivation.Half.start p)) g →
      (∀ l g', ¬Derivation.Draw l g g') → ∃ h F, g = .rest h ∧ h.Reads L F ∧
        Derivation.Legal (Derivation.places p) (Stepwise.entered u) ∧ Derivation.Value p L F) ∧
    ∃ p L, Gentzen.LK p L ∧ Derivation.Endless Derivation.Goes (.rest (Derivation.Half.start p)) :=
  ⟨Derivation.termination,fun _ _ => Derivation.some_program,
    fun _ _ _ _ t h k => (Derivation.maximal_phases t h k).1,
    fun _ _ _ _ => Derivation.finite_maximal,Derivation.diverges⟩

/-! ## The two orders of one tree -/

namespace Tree

open CutTree.Example (e f input diagram initial)

/-- The graph classes of the seven-root example of G8c. -/
def example_graphs (v : CutTree.Example.Place) : (inputs diagram v).GraphClass :=
  (inputs diagram v).graph (input.X v) (input.ok v)

theorem example_card (es : List Bool) :
    {c | Graphs diagram es example_graphs c}.ncard = (CutTree.Example.classes es).ncard := by
  let φ : (output diagram).GraphClass → Set (Annals diagram.Ω) :=
    fun c => {Y | ∃ j, (output diagram).graph Y j = c}
  have at_ {Z : Annals diagram.Ω} (j : JoinOK Z) :
      φ ((output diagram).graph Z j) = {Y | Z.toData.Iso Y.toData} := by
    ext Y
    exact ⟨fun ⟨_,h⟩ => iso_symm (System.graph_eq.mp h),
      fun i => ⟨joinOK_of_iso i j,System.graph_eq.mpr (iso_symm i)⟩⟩
  have inj : Function.Injective φ := by
    intro a b h
    obtain ⟨Z,j,rfl⟩ := System.graph_surj a
    obtain ⟨_,k⟩ : Z ∈ φ b := h ▸ ⟨j,rfl⟩
    exact k
  have g {Z : Annals diagram.Ω} (j : JoinOK Z) :
      Graphs diagram es example_graphs ((output diagram).graph Z j) ↔
        CutTree.Attains initial es Z :=
    (agrees diagram es).graph_iff (fun v => ⟨input.X v,input.ok v⟩) Z j
  rw [← Set.ncard_image_of_injective _ inj]
  congr 1
  ext S
  constructor
  · rintro ⟨c,h,rfl⟩
    obtain ⟨Z,j,rfl⟩ := System.graph_surj c
    obtain ⟨U,o,i⟩ := (g j).mp h
    exact ⟨U,o,(at_ j).trans (Set.ext fun _ => ⟨iso_trans i,iso_trans (iso_symm i)⟩)⟩
  · rintro ⟨Z,o,rfl⟩
    have j : JoinOK Z := o.images.graph
    exact ⟨_,(g j).mpr ⟨Z,o,iso_refl _⟩,at_ j⟩

/-- **Four classes and two classes.** So the outcome is a relation that depends on the order, and
no theorem says that all normal forms are equal. -/
theorem order_counts :
    {c | Graphs diagram [e,f] example_graphs c}.ncard = 4 ∧
    {c | Graphs diagram [f,e] example_graphs c}.ncard = 2 := by
  rw [example_card,example_card]
  exact CutTree.Example.class_counts

/-- The same numbers for the classes of sequent proofs. -/
theorem order_counts_proofs :
    {c | Proofs diagram [e,f] (fun v => (inputs diagram v).classes.symm (example_graphs v)) c}.ncard
      = 4 ∧
    {c | Proofs diagram [f,e] (fun v => (inputs diagram v).classes.symm (example_graphs v)) c}.ncard
      = 2 := by
  have k (es : List Bool) : {c | Proofs diagram es
      (fun v => (inputs diagram v).classes.symm (example_graphs v)) c} =
      (output diagram).classes ⁻¹' {c | Graphs diagram es example_graphs c} := by
    ext c
    refine (classes diagram es _ c).trans ?_
    simp only [Equiv.apply_symm_apply]
    rfl
  rw [k,k,Set.ncard_preimage_of_injective_subset_range (output diagram).classes.injective
    (by simp),Set.ncard_preimage_of_injective_subset_range
    (output diagram).classes.injective (by simp)]
  exact order_counts

end Tree

end PWS.LKStar.Unified
