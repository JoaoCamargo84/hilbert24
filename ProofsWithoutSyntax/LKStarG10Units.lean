import ProofsWithoutSyntax.LKStarG10Free
import ProofsWithoutSyntax.LKStarUnitDEmbed
import ProofsWithoutSyntax.LKStarUnitDFreeF
import ProofsWithoutSyntax.LKStarUnitDExamples
import ProofsWithoutSyntax.LKStarUnitEMass
import ProofsWithoutSyntax.LKStarUnitEGentzenPaper
import ProofsWithoutSyntax.LKStarUnitMFFull

/-!
# The cut-free calculi with units (G10, stage III)

The rules are ⊤, and none for ⊥. The policy `narrow` has no contraction on ⊤, the policy `wide`
has it. Full LK is wide.

| System | Proofs | Moves | Test |
|---|---|---|---|
| `star Δ` | LK\* on lists | G7 permutations | coverage, join, unit |
| `starMixes Δ k` | with k Mix rules | with k Mix rules at every vertex | and the exact count |
| `strong Γ` | LK\* on addresses, both policies | permutations | coverage, join, unit if narrow |
| `strongMixes Γ k` | the wide policy, k Mix rules | with k Mix rules at every vertex | and the exact count |
| `weak Γ` | LK\*W, both policies | marked moves through proofs of Γ | join, unit if narrow |
| `weakFree Γ` | Mix-free LK\*W | Mix-free marked moves | and a conjunction or one colour |
| `full Γ` | full LK | marked moves through proofs of Γ | join |
| `fullFree Γ` | Mix-free full LK | Mix-free marked moves | and a conjunction or one colour |

In `weakFree` and `fullFree` every vertex of a path is a marked proof of Γ without Mix.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Unified

set_option linter.concreteInstances false

open PWS.LKStar.Unified (System Hom Relabel)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open PWS.LKStar.MixFree (PathIn)
open Units.Image (Annals Site target Listed listTarget address slotsEquiv ListCovers ListJoinOK
  ListUnitOK Covers JoinOK UnitOK pairs singles joins)
open Structural (Policy narrow wide)
open Structural.Perm (ASeq PT Proves PermEq Incomp)
open Structural.Weak (WPT WProves)
open Structural.Image (FiniteRoots Criterion HasConj)

structure Finitary (Γ : ASeq) : Prop where
  inc : Incomp Γ
  fin : FiniteRoots Γ

theorem Finitary.list (Δ : Seq) : Finitary (listTarget Δ) :=
  ⟨Units.Image.list_incomp Δ,Structural.Image.finite_list Δ⟩

/-! ## LK\* on lists -/

def star (Δ : Seq) : System.{0} (seqGraph Δ).G (seqGraph Δ).label where
  Proof := Deriv Δ
  cp := toCombinatorialProof
  eqv p q := Units.Perm.PermEq (Units.Perm.erase p) (Units.Perm.erase q)
  test X := ListCovers X ∧ ListJoinOK X ∧ ListUnitOK X
  kernel := Units.annalsIso_iff_permEq
  image := Units.Image.list_image_iff

def starMixes (Δ : Seq) (k : ℕ) : System.{0} (seqGraph Δ).G (seqGraph Δ).label :=
  ((star Δ).restrict (fun p => Units.Perm.derivMixes p = k)
    (fun X => ListCovers X ∧ ListJoinOK X ∧ ListUnitOK X ∧
      pairs (address X) + singles (address X) = 1 + joins (address X) + k)
    (fun X => Units.Image.list_image_mixes_iff X k)).withMoves
    (fun p q => Units.Perm.StarPath (listTarget Δ) k (Units.Perm.erase p.1) (Units.Perm.erase q.1))
    fun p _ => Units.Perm.permEq_iff_starPath (Units.Image.erase_proves p.1)
      ((Units.Perm.mixes_erase p.1).trans p.2)

/-! ## Addressed calculi -/

section Policy
variable [pol : Policy] {Γ : ASeq}

/-- The Hughes proof of an LK\* tree. -/
def strongProof {t : PT} (h : Proves t Γ) : Annals Γ :=
  Structural.Weak.toCombinatorialProof (Structural.Image.strong_proves h)

theorem strong_kernel {t u : PT} (h : Proves t Γ) (k : Proves u Γ) :
    (strongProof h).toData.Iso (strongProof k).toData ↔ PermEq t u := by
  have a := Structural.Image.strong_proves h
  have b := Structural.Image.strong_proves k
  rw [strongProof,strongProof,Structural.Weak.annalsIso_iff_hubIso]
  constructor
  · intro e
    have r := e.core_perm a.good b.good (b.2.1.trans a.2.1.symm)
    rwa [Structural.Image.core_strong h.1,Structural.Image.core_strong k.1] at r
  · exact fun e => (Structural.Weak.theoremB a b).mpr (Structural.Weak.strong_perm e)

def strong (Γ : ASeq) (hi : Incomp Γ) : System.{0} (target Γ) (Site.label (Γ:=Γ)) where
  Proof := {t : PT // Proves t Γ}
  cp p := strongProof p.2
  eqv p q := PermEq p.1 q.1
  test X := Covers X ∧ Criterion X
  kernel p q := strong_kernel p.2 q.2
  image X := by
    rw [← Structural.Image.strong_image_iff hi X]
    exact ⟨fun ⟨p,i⟩ => ⟨p.1,p.2,(Structural.Image.strong_iso_iff p.2 X).mp i⟩,
      fun ⟨p,h,i⟩ => ⟨⟨p,h⟩,(Structural.Image.strong_iso_iff h X).mpr i⟩⟩

/-- Marked moves, where every vertex is a marked proof of the whole sequent. -/
def MarkPath (Γ : ASeq) : Structural.Weak.Marked.MPT → Structural.Weak.Marked.MPT → Prop :=
  PathIn (fun a => Structural.Weak.Marked.MProves a Γ) (Structural.Weak.Marked.Step true)

theorem markedEq_iff_path {p q : Structural.Weak.Marked.MPT}
    (h : Structural.Weak.Marked.MProves p Γ) :
    Structural.Weak.Marked.MarkedEq p q ↔ MarkPath Γ p q :=
  ⟨fun e => PathIn.of_eqvGen e (fun s => by
    obtain ⟨w,c⟩ := s.structural
    simp only [Structural.Weak.Marked.MProves,w,c]) h,PathIn.forget⟩

def weak (Γ : ASeq) (h : Finitary Γ) : System.{0} (target Γ) (Site.label (Γ:=Γ)) where
  Proof := {p : WPT // WProves p Γ}
  cp p := Structural.Weak.toCombinatorialProof p.2
  eqv p q := MarkPath Γ (Structural.Weak.Marked.embed p.1) (Structural.Weak.Marked.embed q.1)
  test := Criterion
  kernel p q := (Structural.Weak.Marked.annalsIso_iff_markedEq p.2 q.2).trans
    (markedEq_iff_path (Structural.Weak.Marked.embed_proves.mpr p.2))
  image X := by
    rw [← Structural.Image.image_iff h.inc h.fin X]
    exact ⟨fun ⟨p,i⟩ => ⟨p.1,p.2,i⟩,fun ⟨p,h,i⟩ => ⟨⟨p,h⟩,i⟩⟩

/-- Mix-free proofs. No vertex of a path uses Mix. -/
def weakFree (Γ : ASeq) (h : Finitary Γ) : System.{0} (target Γ) (Site.label (Γ:=Γ)) :=
  { (weak Γ h).restrict (fun p => Structural.MixFree.wMixes p.1 = 0)
      (fun X => Criterion X ∧ (HasConj Γ ∨ pairs X + singles X = 1))
      (fun X => by
        rw [← Structural.Image.image_iff h.inc h.fin X,← Structural.Image.mixfree_iff X]
        exact ⟨fun ⟨p,m,i⟩ => ⟨p.1,p.2,m,i⟩,fun ⟨p,h,m,i⟩ => ⟨⟨p,h⟩,m,i⟩⟩) with
    eqv := fun p q => Structural.Weak.Marked.MFPath Γ
      (Structural.Weak.Marked.embed p.1.1) (Structural.Weak.Marked.embed q.1.1)
    kernel := fun p q => Structural.Weak.Marked.annalsIso_iff_mfPath p.1.2 q.1.2 p.2 q.2 }

/-- Global excision gives the same equation. -/
theorem weak_moves (h : Finitary Γ) (p q : (weak Γ h).Proof) :
    ((weak Γ h).eqv p q ↔ Structural.Weak.ExcEq p.1 q.1) ∧
    ((weak Γ h).eqv p q ↔ Structural.Weak.Marked.MarkedEq
      (Structural.Weak.Marked.embed p.1) (Structural.Weak.Marked.embed q.1)) := by
  have k := (weak Γ h).kernel p q
  exact ⟨k.symm.trans (Structural.Weak.annalsIso_iff_excEq p.2 q.2),
    k.symm.trans (Structural.Weak.Marked.annalsIso_iff_markedEq p.2 q.2)⟩

def strongWeak (Γ : ASeq) (h : Finitary Γ) : Hom (strong Γ h.inc) (weak Γ h) where
  map p := ⟨Structural.Weak.strong p.1,Structural.Image.strong_proves p.2⟩
  same _ := iso_refl _

end Policy

/-- The wide policy with k Mix rules, also at every vertex of a path. -/
def strongMixes (Γ : ASeq) (hi : Incomp Γ) (k : ℕ) :
    System.{0} (target Γ) (Site.label (Γ:=Γ)) :=
  let _ : Policy := wide
  ((strong Γ hi).restrict (fun p => Structural.Wide.mixes p.1 = k)
    (fun X => Covers X ∧ JoinOK X ∧ pairs X + singles X = 1 + joins X + k)
    (fun X => by
      rw [← Structural.Wide.strong_image_mixes_iff hi X k]
      exact ⟨fun ⟨p,m,i⟩ => ⟨p.1,p.2,m,(Structural.Image.strong_iso_iff p.2 X).mp i⟩,
        fun ⟨p,h,m,i⟩ => ⟨⟨p,h⟩,m,(Structural.Image.strong_iso_iff h X).mpr i⟩⟩)).withMoves
    (fun p q => PathIn (fun t => Proves t Γ ∧ Structural.Wide.mixes t = k) Structural.Perm.Step
      p.1.1 q.1.1)
    fun p q => by
      have same {a b : PT} (x : Proves a Γ) (y : Proves b Γ) (e : PermEq a b) :
          Structural.Wide.mixes a = Structural.Wide.mixes b := by
        have i := (strong_kernel x y).mpr e
        have u := Structural.Wide.strong_balance x
          ((Structural.Image.strong_iso_iff x _).mp (iso_refl _))
        have v := Structural.Wide.strong_balance y ((Structural.Image.strong_iso_iff y _).mp i)
        exact Nat.add_left_cancel (u.symm.trans v)
      refine ⟨fun h => PathIn.of_eqvGen h ?_ ⟨p.1.2,p.2⟩,PathIn.forget⟩
      intro a b e
      constructor
      · rintro ⟨x,y⟩
        have z := e.proves_iff.mp x
        exact ⟨z,(same x z (.rel _ _ e)).symm.trans y⟩
      · rintro ⟨x,y⟩
        have z := e.proves_iff.mpr x
        exact ⟨z,(same z x (.rel _ _ e)).trans y⟩

/-! ## Full LK -/

open Structural.Weak.Full (FPT FProves)
open Structural.Gentzen (Paper)

def full (Γ : ASeq) (h : Finitary Γ) : System.{0} (target Γ) (Site.label (Γ:=Γ)) where
  Proof := Paper Γ
  cp p := p.cp
  eqv p q := Structural.Weak.Full.FPath Γ p.tree q.tree
  test := JoinOK
  kernel p q := Structural.Weak.Full.annalsIso_iff_fPath p.proves q.proves p.ord q.ord
  image X := by
    rw [← Structural.Image.full_image_iff h.inc h.fin X]
    exact ⟨fun ⟨p,i⟩ => ⟨p.tree,p.proves,p.ord,i⟩,fun ⟨p,h,o,i⟩ => ⟨⟨p,h,o⟩,i⟩⟩

/-- Mix-free proofs. No vertex of a path uses Mix. -/
def fullFree (Γ : ASeq) (h : Finitary Γ) : System.{0} (target Γ) (Site.label (Γ:=Γ)) :=
  { (full Γ h).restrict (fun p => Structural.Weak.Full.fMixes p.tree = 0)
      (fun X => JoinOK X ∧ (HasConj Γ ∨ pairs X + singles X = 1))
      (fun X => by
        rw [← Structural.Image.full_image_mixfree_iff h.inc h.fin X]
        exact ⟨fun ⟨p,m,i⟩ => ⟨p.tree,p.proves,p.ord,m,i⟩,
          fun ⟨p,h,o,m,i⟩ => ⟨⟨p,h,o⟩,m,i⟩⟩) with
    eqv := fun p q => Structural.Weak.Full.MFPath Γ p.1.tree q.1.tree
    kernel := fun p q => Structural.Weak.Full.annalsIso_iff_mfPath p.1.proves q.1.proves
      p.1.ord q.1.ord p.2 q.2 }

theorem full_moves {Γ : ASeq} (h : Finitary Γ) (p q : Paper Γ) :
    ((full Γ h).eqv p q ↔ Structural.Weak.Full.MarkedEq p.tree q.tree) ∧
    ((full Γ h).eqv p q ↔ Structural.Weak.Full.ExcPath Γ p.tree q.tree) := by
  have k := (full Γ h).kernel p q
  exact ⟨k.symm.trans (Structural.Weak.Full.annalsIso_iff_markedEq p.proves q.proves p.ord q.ord),
    k.symm.trans Structural.Gentzen.related_iff.symm⟩

/-! ## The maps between them -/

def slotsRelabel (Δ : Seq) : Relabel (seqGraph Δ).G (seqGraph Δ).label
    (target (listTarget Δ)) (Site.label (Γ:=listTarget Δ)) :=
  ⟨slotsEquiv Δ,Units.Image.slots_adj,Units.Image.slots_label⟩

/-- G7 on lists is the narrow policy on addresses. -/
def starStrong (Δ : Seq) : Hom ((star Δ).along (slotsRelabel Δ))
    (@strong narrow (listTarget Δ) (Units.Image.list_incomp Δ)) :=
  let _ : Policy := narrow
  { map := fun p => ⟨Structural.Image.Narrow.includePT (Units.Perm.erase p),
      (Structural.Image.Narrow.include_proves _).mpr (Units.Image.erase_proves p)⟩
    same := fun p => Structural.Image.Narrow.annalsG7 p }

/-- LK\*W is included in full LK. The unit test tells which classes come from it. -/
def weakFull (Γ : ASeq) (h : Finitary Γ) : Hom (@weak narrow Γ h) (full Γ h) :=
  let _ : Policy := narrow
  { map := fun p => ⟨Structural.Weak.Full.ofW p.1,Structural.Image.Narrow.proves_full p.2,
      Structural.Weak.Full.ofW_ordinary _⟩
    same := fun p => Structural.Image.Narrow.annals_full p.2 }

theorem full_from_weak {Γ : ASeq} (h : Finitary Γ) (p : Paper Γ) :
    (full Γ h).proof p ∈ Set.range (weakFull Γ h).onProofs ↔ UnitOK p.cp := by
  refine ((weakFull Γ h).range_iff p).trans ?_
  exact ⟨fun k => k.2 rfl,fun k => ⟨(full Γ h).test_cp p,fun _ => k⟩⟩

/-- With contraction on ⊤, LK\*W has all classes of full LK. -/
def wideFull (Γ : ASeq) (h : Finitary Γ) : Hom (@weak wide Γ h) (full Γ h) :=
  let _ : Policy := wide
  { map := fun p => ⟨Structural.Weak.Full.ofW p.1,
      ⟨Structural.Weak.Full.ofW_wf p.2.1,(Structural.Weak.Full.ofW_concl p.2.1).trans p.2.2.1,
        p.2.2.2⟩,Structural.Weak.Full.ofW_ordinary _⟩
    same := fun p => iso_symm (Structural.Weak.Full.toCombinatorialProof_indep _ _ p.2
      (Structural.Weak.Full.LaxEq.refl _)) }

def wideFullEquiv (Γ : ASeq) (h : Finitary Γ) :
    (@weak wide Γ h).ProofClass ≃ (full Γ h).ProofClass :=
  (wideFull Γ h).equiv fun _ j => ⟨j,fun e => absurd e (by simp)⟩

/-! ## Unit-free sequents

The sites of a unit-free sequent do not change when it is read as a sequent with units. The two
calculi then have the same classes. -/

open Structural.FromFree (sites site_label sites_adj)

theorem finitary_free {Γ : LKStar.Perm.ASeq} (h : LKStar.Unified.Finitary Γ) :
    Finitary (Structural.FromFree.seq Γ) :=
  ⟨Structural.FromFree.incomp h.inc,h.fin.subset fun z m k => m (by
    simp [Structural.FromFree.seq,k])⟩

def freeRelabel (Γ : LKStar.Perm.ASeq) :
    Relabel (LKStar.Weak.target Γ) (LKStar.Weak.Site.label (Γ:=Γ))
      (target (Structural.FromFree.seq Γ)) (Site.label (Γ:=Structural.FromFree.seq Γ)) :=
  ⟨sites Γ,fun x y => (sites_adj x y).symm,site_label⟩

def fromFree (Γ : LKStar.Perm.ASeq) (h : LKStar.Unified.Finitary Γ) :
    Hom ((LKStar.Unified.full Γ h).along (freeRelabel Γ)) (full _ (finitary_free h)) where
  map p := ⟨Structural.FromFree.full p.tree,Structural.FromFree.full_proves p.proves,
    (Structural.FromFree.ordinary _).mpr p.ord⟩
  same p := Structural.FromFree.annals_full p.proves p.ord

theorem free_join {Γ : LKStar.Perm.ASeq} {X : Annals (Structural.FromFree.seq Γ)}
    (j : JoinOK X) : LKStar.Image.JoinOK ((freeRelabel Γ).symm.push X) := by
  intro z B m
  have k := j z (UnitFree.formula B) (by simp [Structural.FromFree.seq,m])
  rw [Units.Image.shape_formula] at k
  have e : LKStar.Image.row ((freeRelabel Γ).symm.push X).h z = Units.Image.row X.h z := by
    funext v s
    have g : Structural.FromFree.site ((sites Γ).symm (X.h v)) = X.h v :=
      (sites Γ).apply_symm_apply (X.h v)
    have a : ((sites Γ).symm (X.h v)).z = (X.h v).z := congrArg Site.z g
    have b : ((sites Γ).symm (X.h v)).path = (X.h v).path :=
      (Structural.FromFree.site_path _).symm.trans (congrArg Site.path g)
    change (((sites Γ).symm (X.h v)).z = z ∧ ((sites Γ).symm (X.h v)).path = s) = _
    rw [a,b]
    rfl
  rw [e]
  exact k

/-- Allowing units changes nothing over a unit-free sequent. -/
def fromFreeEquiv (Γ : LKStar.Perm.ASeq) (h : LKStar.Unified.Finitary Γ) :
    (LKStar.Unified.full Γ h).ProofClass ≃ (full _ (finitary_free h)).ProofClass :=
  (fromFree Γ h).equiv fun _ j => free_join j

end PWS.LKStar.Units.Unified
