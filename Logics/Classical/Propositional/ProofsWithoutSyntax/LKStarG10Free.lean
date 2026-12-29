import ProofsWithoutSyntax.LKStarG10Quotient
import ProofsWithoutSyntax.LKStarG6Listed
import ProofsWithoutSyntax.LKStarG6MFEliminate
import ProofsWithoutSyntax.LKStarFBin
import ProofsWithoutSyntax.LKStarFLPrime
import ProofsWithoutSyntax.LKStarG9LinearCanon
import ProofsWithoutSyntax.LKStarG9RawCanon
import ProofsWithoutSyntax.LKStarUnweakenedImage
import ProofsWithoutSyntax.LKStarGentzenPaper

/-!
# The unit-free cut-free calculi (G10, stage I)

Every definition is an actual instance of `System`: the ordinary proofs of a calculus over a
fixed sequent, their Hughes proofs, the syntactic moves and the graph test. So `System.classes`
applies to each of them.

| System | Proofs | Moves | Test |
|---|---|---|---|
| `star Δ` | LK\* on lists | G4 permutations | coverage and join |
| `starMixes Δ k` | with k Mix rules | with k Mix rules at every vertex | and the exact count |
| `strong Γ` | LK\* on addresses | G4 permutations | coverage and join |
| `strongMixes Γ k` | with k Mix rules | with k Mix rules at every vertex | and the exact count |
| `unweakened Γ` | LK\* without `or₀`, `or₁` | the same at every vertex | join and unweakened |
| `weak Γ` | LK\*W | marked moves through proofs of Γ | join |
| `weakFree Γ` | Mix-free LK\*W | Mix-free marked moves | and a conjunction or two vertices |
| `weakCore Γ` | the collected core is also Mix-free | ordinary Mix-free proofs, no marks | and the exact count |
| `full Γ` | full LK | marked moves through proofs of Γ | join |
| `fullFree Γ` | Mix-free full LK | Mix-free marked moves | as for `weakFree` |
| `fullBinary Γ` | and only binary ∨ | the same at every vertex | as for `weakFree` |
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Unified

open Perm (ASeq PT)
open Image
open MixFree (PathIn)
open Weak (WPT WProves)
open Weak.Full (FPT FProves)

/-- Finite sequents of addressed occurrences. The addresses are independent of each other. -/
structure Finitary (Γ : ASeq) : Prop where
  inc : Perm.Incomp Γ
  fin : (rootsOf Γ).Finite

theorem Finitary.list (Δ : Seq) : Finitary (listTarget Δ) :=
  ⟨list_incomp Δ,(List.finite_toSet (Perm.roots Δ.length)).subset fun z h =>
    ((slots_enum (Perm.roots_length _) (Perm.nice_roots _).nodup).2 z).mpr h⟩

/-! ## LK\* -/

def star (Δ : Seq) : System.{0} (seqGraph Δ).G (seqGraph Δ).label where
  Proof := Deriv Δ
  cp := toCombinatorialProof
  eqv p q := Perm.PermEq (Perm.erase p) (Perm.erase q)
  test X := ListCovers X ∧ ListJoinOK X
  kernel := Perm.annalsIso_iff_permEq
  image := list_image_iff

theorem erase_concl {Δ : Seq} (p : Deriv Δ) : (Perm.erase p).concl = listTarget Δ :=
  (erase_proves p).2.1

/-- Every vertex of a path has the conclusion Δ and exactly k Mix rules. -/
def starMixes (Δ : Seq) (k : ℕ) : System.{0} (seqGraph Δ).G (seqGraph Δ).label :=
  ((star Δ).restrict (fun p => MixFree.derivMixes p = k)
    (fun X => ListCovers X ∧ ListJoinOK X ∧ Nat.card X.W = 2 * (1 + joins (address X) + k))
    (fun X => list_image_mixes_iff X k)).withMoves
    (fun p q => MixFree.StarPath (listTarget Δ) k (Perm.erase p.1) (Perm.erase q.1))
    fun p _ => MixFree.permEq_iff_starPath (erase_proves p.1) ((MixFree.mixes_erase p.1).trans p.2)

theorem strong_kernel {Γ : ASeq} {t u : PT} (h : Perm.Proves t Γ) (k : Perm.Proves u Γ) :
    (strongProof h).toData.Iso (strongProof k).toData ↔ Perm.PermEq t u := by
  rw [strongProof,strongProof,Weak.annalsIso_iff_hubIso,MixFree.hubIso_iff_core_perm
    (strong_proves h) (strong_proves k),core_strong h.1,core_strong k.1]

def strong (Γ : ASeq) (hi : Perm.Incomp Γ) :
    System.{0} (Weak.target Γ) (Weak.Site.label (Γ:=Γ)) where
  Proof := {t : PT // Perm.Proves t Γ}
  cp p := strongProof p.2
  eqv p q := Perm.PermEq p.1 q.1
  test X := Covers X ∧ JoinOK X
  kernel p q := strong_kernel p.2 q.2
  image X := by rw [← strong_image_iff hi X]; exact ⟨fun ⟨p,i⟩ => ⟨p.1,p.2,i⟩,fun ⟨p,h,i⟩ => ⟨⟨p,h⟩,i⟩⟩

def strongMixes (Γ : ASeq) (hi : Perm.Incomp Γ) (k : ℕ) :
    System.{0} (Weak.target Γ) (Weak.Site.label (Γ:=Γ)) :=
  ((strong Γ hi).restrict (fun p => MixFree.mixes p.1 = k)
    (fun X => Covers X ∧ JoinOK X ∧ Nat.card X.W = 2 * (1 + joins X + k))
    (fun X => by
      rw [← strong_image_mixes_iff hi X]
      exact ⟨fun ⟨p,m,i⟩ => ⟨p.1,p.2,m,i⟩,fun ⟨p,h,m,i⟩ => ⟨⟨p,h⟩,m,i⟩⟩)).withMoves
    (fun p q => MixFree.StarPath Γ k p.1.1 q.1.1)
    fun p _ => MixFree.permEq_iff_starPath p.1.2 p.2

/-- LK\* without its default rules, that is without any weakening. Permutations never introduce
one, so this holds at every vertex of a path. -/
def unweakened (Γ : ASeq) (hi : Perm.Incomp Γ) :
    System.{0} (Weak.target Γ) (Weak.Site.label (Γ:=Γ)) :=
  ((strong Γ hi).restrict (fun p => NoDefault p.1) (fun X => JoinOK X ∧ Unweakened X)
    (fun X => by
      rw [unweakened_iff hi X]
      exact ⟨fun ⟨p,m,i⟩ => ⟨p.1,p.2,m,i⟩,fun ⟨p,h,m,i⟩ => ⟨⟨p,h⟩,m,i⟩⟩)).withMoves
    (fun p q => PathIn (fun t => Perm.Proves t Γ ∧ NoDefault t) Perm.Step p.1.1 q.1.1)
    fun p q => by
      refine ⟨fun h => PathIn.of_eqvGen h ?_ ⟨p.1.2,p.2⟩,PathIn.forget⟩
      intro a b e
      constructor
      · rintro ⟨x,y⟩
        have z := e.proves_iff.mp x
        exact ⟨z,unweakened_every ((unweakened_strong x).mpr y) z
          ((strong_kernel x z).mpr (.rel _ _ e))⟩
      · rintro ⟨x,y⟩
        have z := e.proves_iff.mpr x
        exact ⟨z,unweakened_every ((unweakened_strong x).mpr y) z
          ((strong_kernel x z).mpr (Relation.EqvGen.symm _ _ (.rel _ _ e)))⟩

/-! ## LK\*W -/

/-- Marked moves, where every vertex is a marked proof of the whole sequent. -/
def MarkPath (Γ : ASeq) : Weak.Marked.MPT → Weak.Marked.MPT → Prop :=
  PathIn (fun a => Weak.Marked.MProves a Γ) (Weak.Marked.Step true)

theorem markedEq_iff_path {Γ : ASeq} {p q : Weak.Marked.MPT} (h : Weak.Marked.MProves p Γ) :
    Weak.Marked.MarkedEq p q ↔ MarkPath Γ p q :=
  ⟨fun e => PathIn.of_eqvGen e (fun s => by
    obtain ⟨w,c⟩ := s.structural
    simp only [Weak.Marked.MProves,w,c]) h,PathIn.forget⟩

def weak (Γ : ASeq) (h : Finitary Γ) :
    System.{0} (Weak.target Γ) (Weak.Site.label (Γ:=Γ)) where
  Proof := {p : WPT // WProves p Γ}
  cp p := Weak.toCombinatorialProof p.2
  eqv p q := MarkPath Γ (Weak.Marked.embed p.1) (Weak.Marked.embed q.1)
  test := JoinOK
  kernel p q := (Weak.Marked.annalsIso_iff_markedEq p.2 q.2).trans
    (markedEq_iff_path (Weak.Marked.embed_proves.mpr p.2))
  image X := by
    rw [← weak_image_iff h.inc h.fin X]
    exact ⟨fun ⟨p,i⟩ => ⟨p.1,p.2,i⟩,fun ⟨p,h,i⟩ => ⟨⟨p,h⟩,i⟩⟩

def weakFree (Γ : ASeq) (h : Finitary Γ) :
    System.{0} (Weak.target Γ) (Weak.Site.label (Γ:=Γ)) :=
  { (weak Γ h).restrict (fun p => MixFree.wMixes p.1 = 0)
      (fun X => JoinOK X ∧ (HasConj Γ ∨ Nat.card X.W = 2))
      (fun X => by
        rw [← weak_image_mixfree_iff h.inc h.fin X]
        exact ⟨fun ⟨p,m,i⟩ => ⟨p.1,p.2,m,i⟩,fun ⟨p,h,m,i⟩ => ⟨⟨p,h⟩,m,i⟩⟩) with
    eqv := fun p q => Weak.Marked.MFPath Γ (Weak.Marked.embed p.1.1) (Weak.Marked.embed q.1.1)
    kernel := fun p q => Weak.Marked.annalsIso_iff_mfPath p.1.2 q.1.2 p.2 q.2 }

/-- Mix-free proofs whose collected core is Mix-free as well. Here ordinary proofs suffice at
all vertices, but the edges include the collection of a whole proof. -/
def weakCore (Γ : ASeq) (h : Finitary Γ) :
    System.{0} (Weak.target Γ) (Weak.Site.label (Γ:=Γ)) :=
  { (weak Γ h).restrict (fun p => MixFree.wMixes p.1 = 0 ∧ MixFree.coreMixes p.1 = 0)
      (fun X => JoinOK X ∧ Nat.card X.W = 2 * (1 + joins X))
      (fun X => by
        constructor
        · rintro ⟨p,⟨_,m⟩,i⟩
          have b := weak_balance p.2 i
          exact ⟨((weak Γ h).image X).mp ⟨p,i⟩,by rw [b,m,Nat.add_zero]⟩
        · rintro ⟨j,c⟩
          obtain ⟨p,i⟩ := ((weak Γ h).image X).mpr j
          have b := weak_balance p.2 i
          have m : MixFree.coreMixes p.1 = 0 := by omega
          have e : Weak.HubIso p.1 (Weak.gc p.1) :=
            (Weak.theoremB p.2 p.2.gc).mpr (.rel _ _ (.gc p.2.good))
          exact ⟨⟨_,p.2.gc⟩,⟨(MixFree.wMixes_gc _).trans m,
            (MixFree.coreMixes_eq p.2 p.2.gc e).symm.trans m⟩,
            iso_trans i ((Weak.annalsIso_iff_hubIso p.2 p.2.gc).mpr e)⟩) with
    eqv := fun p q => MixFree.WeakPath Γ 0 p.1.1 q.1.1
    kernel := fun p q => MixFree.annalsIso_iff_weakPath p.1.2 q.1.2 p.2.1 q.2.1 p.2.2 }

/-! ## Full LK -/

def full (Γ : ASeq) (h : Finitary Γ) :
    System.{0} (Weak.target Γ) (Weak.Site.label (Γ:=Γ)) where
  Proof := Gentzen.Paper Γ
  cp p := p.cp
  eqv p q := Weak.Full.FPath Γ p.tree q.tree
  test := JoinOK
  kernel p q := Weak.Full.annalsIso_iff_fPath p.proves q.proves p.ord q.ord
  image X := by
    rw [← full_image_iff h.inc h.fin X]
    exact ⟨fun ⟨p,i⟩ => ⟨p.tree,p.proves,p.ord,i⟩,fun ⟨p,h,o,i⟩ => ⟨⟨p,h,o⟩,i⟩⟩

def fullFree (Γ : ASeq) (h : Finitary Γ) :
    System.{0} (Weak.target Γ) (Weak.Site.label (Γ:=Γ)) :=
  { (full Γ h).restrict (fun p => Weak.Full.fMixes p.tree = 0)
      (fun X => JoinOK X ∧ (HasConj Γ ∨ Nat.card X.W = 2))
      (fun X => by
        rw [← full_image_mixfree_iff h.inc h.fin X]
        exact ⟨fun ⟨p,m,i⟩ => ⟨p.tree,p.proves,p.ord,m,i⟩,
          fun ⟨p,h,o,m,i⟩ => ⟨⟨p,h,o⟩,m,i⟩⟩) with
    eqv := fun p q => Weak.Full.MFPath Γ p.1.tree q.1.tree
    kernel := fun p q => Weak.Full.annalsIso_iff_mfPath p.1.proves q.1.proves p.1.ord q.1.ord
      p.2 q.2 }

/-- Mix-free proofs in which every disjunction is introduced from both parts. Every Mix-free class
has such a representative. -/
def fullBinary (Γ : ASeq) (h : Finitary Γ) :
    System.{0} (Weak.target Γ) (Weak.Site.label (Γ:=Γ)) :=
  { (full Γ h).restrict (fun p => Weak.Full.fMixes p.tree = 0 ∧ p.tree.Binary)
      (fun X => JoinOK X ∧ (HasConj Γ ∨ Nat.card X.W = 2))
      (fun X => by
        constructor
        · rintro ⟨p,⟨m,_⟩,i⟩
          exact ((fullFree Γ h).image X).mp ⟨⟨p,m⟩,i⟩
        · intro t
          obtain ⟨⟨p,m⟩,i⟩ := ((fullFree Γ h).image X).mpr t
          obtain ⟨w,c⟩ := Weak.Full.bin_good p.proves.good
          let q : Gentzen.Paper Γ := ⟨Weak.Full.bin p.tree,
            ⟨w.1,c.trans p.proves.2.1,p.proves.2.2⟩,Weak.Full.bin_ordinary p.ord⟩
          have e : Gentzen.Related p q := .of_iso (Weak.Full.bin_iso p.proves.good)
          exact ⟨q,⟨(Weak.Full.fMixes_bin _).trans m,Weak.Full.bin_binary _⟩,
            iso_trans i (Gentzen.related_iff.mp e)⟩) with
    eqv := fun p q => Weak.Full.BPath Γ p.1.tree q.1.tree
    kernel := fun p q => Weak.Full.annalsIso_iff_bPath p.1.proves q.1.proves p.1.ord q.1.ord
      p.2.1 q.2.1 p.2.2 q.2.2 }

/-- The same classes with another complete set of moves for full LK. -/
theorem full_moves {Γ : ASeq} (h : Finitary Γ) (p q : Gentzen.Paper Γ) :
    ((full Γ h).eqv p q ↔ Weak.Full.MarkedEq p.tree q.tree) ∧
    ((full Γ h).eqv p q ↔ Weak.Full.MarkedEq' p.tree q.tree) ∧
    ((full Γ h).eqv p q ↔ Weak.Full.ExcPath Γ p.tree q.tree) ∧
    ((full Γ h).eqv p q ↔ PathIn (Weak.Full.Raw.RawVertex Γ) Weak.Full.Raw.RawMove p.tree q.tree) := by
  have k := (full Γ h).kernel p q
  exact ⟨k.symm.trans (Weak.Full.annalsIso_iff_markedEq p.proves q.proves p.ord q.ord),
    k.symm.trans (Weak.Full.annalsIso_iff_markedEq' p.proves q.proves p.ord q.ord),
    k.symm.trans Gentzen.related_iff.symm,
    k.symm.trans (Weak.Full.Raw.annalsIso_iff_raw p.proves q.proves p.ord q.ord)⟩

/-- The same for LK\*W: global excision, marked moves, and marked moves without the empty proof. -/
theorem weak_moves {Γ : ASeq} (h : Finitary Γ) (p q : (weak Γ h).Proof) :
    ((weak Γ h).eqv p q ↔ Weak.ExcEq p.1 q.1) ∧
    ((weak Γ h).eqv p q ↔ Weak.Marked.MarkedEq (Weak.Marked.embed p.1) (Weak.Marked.embed q.1)) ∧
    ((weak Γ h).eqv p q ↔ PathIn (Weak.Marked.Free.FreeVertex Γ) Weak.Marked.FStep
      (Weak.Marked.embed p.1) (Weak.Marked.embed q.1)) := by
  have k := (weak Γ h).kernel p q
  exact ⟨k.symm.trans (Weak.annalsIso_iff_excEq p.2 q.2),
    k.symm.trans (Weak.Marked.annalsIso_iff_markedEq p.2 q.2),
    k.symm.trans (Weak.Marked.Free.annalsIso_iff_star_free p.2 q.2)⟩

/-! ## The maps between them

LK\* on lists, LK\* on addresses, LK\*W and full LK. All squares with the quotient equivalences
commute by `Hom.square`. -/

/-- The occurrences of a list are the sites of its canonical addresses. -/
def slotsRelabel (Δ : Seq) : Relabel (seqGraph Δ).G (seqGraph Δ).label
    (Weak.target (listTarget Δ)) (Weak.Site.label (Γ:=listTarget Δ)) :=
  ⟨slotsEquiv Δ,slots_adj,slots_label⟩

def starStrong (Δ : Seq) :
    Hom ((star Δ).along (slotsRelabel Δ)) (strong (listTarget Δ) (list_incomp Δ)) where
  map p := ⟨Perm.erase p,erase_proves p⟩
  same p := erase_data p

def strongWeak (Γ : ASeq) (h : Finitary Γ) : Hom (strong Γ h.inc) (weak Γ h) where
  map p := ⟨Weak.strong p.1,strong_proves p.2⟩
  same _ := iso_refl _

theorem ofW_proves {Γ : ASeq} {p : WPT} (h : WProves p Γ) : FProves (Weak.Full.ofW p) Γ :=
  ⟨Weak.Full.ofW_wf h.1,(Weak.Full.ofW_concl h.1).trans h.2.1,h.2.2⟩

def weakFull (Γ : ASeq) (h : Finitary Γ) : Hom (weak Γ h) (full Γ h) where
  map p := ⟨Weak.Full.ofW p.1,ofW_proves p.2,Weak.Full.ofW_ordinary _⟩
  same p := iso_symm (Weak.Full.toCombinatorialProof_indep (ofW_proves p.2) _ p.2
    (Weak.Full.LaxEq.refl _))

/-- LK\* on a list and on its addresses have the same classes. -/
def starStrongEquiv (Δ : Seq) : (star Δ).ProofClass ≃ (strong (listTarget Δ) (list_incomp Δ)).ProofClass :=
  (starStrong Δ).equiv fun X h => by
    have k := (starStrong Δ).test (X:=X)
    obtain ⟨c,j⟩ := h
    have e : ((slotsRelabel Δ).push ((slotsRelabel Δ).symm.push X)).toData.Iso X.toData :=
      (slotsRelabel Δ).push_symm X
    exact ⟨(covers_iff_of_iso e).mpr c,(joinOK_iff_of_iso e).mpr j⟩

/-- LK\*W and full LK have the same classes: contraction and identity on compound formulas give
no new proofs. -/
def weakFullEquiv (Γ : ASeq) (h : Finitary Γ) : (weak Γ h).ProofClass ≃ (full Γ h).ProofClass :=
  (weakFull Γ h).equiv fun _ => id

/-- A class of LK\*W comes from LK\* exactly if every root is hit. -/
theorem weak_from_strong {Γ : ASeq} (h : Finitary Γ) (p : (weak Γ h).Proof) :
    (weak Γ h).proof p ∈ Set.range (strongWeak Γ h).onProofs ↔ Covers ((weak Γ h).cp p) :=
  ((strongWeak Γ h).range_iff p).trans (and_iff_left ((weak Γ h).test_cp p))

end PWS.LKStar.Unified
