import ProofsWithoutSyntax.LKStarUnitEGentzenSigned
import ProofsWithoutSyntax.LKStarUnitEAddress
import ProofsWithoutSyntax.LKStarUnitETreeTag

/-! Readdress the supplied full proof itself. Root tagging acts on
the drawing before and after taking the greatest admissible wire set. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Gentzen

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val)
open PWS.LKStar.Units.Structural.Compound Cell
open PWS.LKStar.Units.Structural.Weak.Full (FPT FProves FGood)
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK Signing)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open PWS.LKStar.Gentzen (Shuffle)

namespace Fresh

open PWS.LKStar.Units.Structural.Weak.Full (transport transport_concl transport_concl_image transport_good transport_lax
  transport_ilax transport_lax_none stem lax Ilax DIso renameD)
open PWS.LKStar.Units.Structural.Weak (Drawing Hub)
open PWS.LKStar.Units.Structural.CutTree (tagged tagProof tagged_at tagged_live)
variable {Γ : ASeq} {p q : Paper Γ} {V ι κ α : Type} [Fintype V]
  {v : V} {z : Addr} {zs : List Addr} {l : Rows}

def shift (v : V) (n : Addr → Option α) : Addr → Option α := fun z =>
  if h : ∃ x, CutTree.tag v x = z then n h.choose else none

@[simp] lemma shift_tag (v : V) (n : Addr → Option α) (x : Addr) :
    shift v n (CutTree.tag v x) = n x := by
  have h : ∃ y, CutTree.tag v y = CutTree.tag v x := ⟨x,rfl⟩
  rw [shift,dite_eq_left h,(CutTree.tag_eq.mp h.choose_spec).2]

lemma shift_off (n : Addr → Option α) (h : ¬ ∃ x, CutTree.tag v x = z) :
    shift v n z = none := by simp [shift,h]

lemma tmap (Γ : ASeq) (v : V) : Weak.Full.TMap Γ (CutTree.tag v) :=
  fun _ _ _ _ k => (CutTree.tag_eq.mp (k.eq_of_length rfl)).2

lemma shifted_concl (v : V) (p : Paper Γ) :
    (transport (CutTree.tag v) p.tree).concl = tagged v Γ := by
  funext z
  by_cases h : (transport (CutTree.tag v) p.tree).concl z = none
  · rw [h]
    by_contra e
    obtain ⟨x,rfl,u⟩ := tagged_live (Ne.symm e)
    have i : p.tree.concl x ≠ none := p.proves.2.1.symm ▸ u
    exact i ((transport_concl p.proves.good (tmap _ v) i).symm.trans h)
  obtain ⟨x,u,rfl⟩ := transport_concl_image p.proves.good (tmap _ v) h
  rw [transport_concl p.proves.good (tmap _ v) u,tagged_at,p.proves.2.1]

def tagPaper (v : V) (p : Paper Γ) : Paper (tagged v Γ) :=
  let h := transport_good p.proves.good p.ord.markFree (tmap _ v)
  ⟨transport (CutTree.tag v) p.tree,
    ⟨h.1,shifted_concl v p,by rw [← shifted_concl v p]; exact h.2⟩,
    (Weak.Full.ordinary_readdress _ _).mpr p.ord⟩

def wire (v : V) (p : Paper Γ) : (tagPaper v p).tree.Wire ≃ p.tree.Wire :=
  FPT.readdressWire (stem p.tree.concl (CutTree.tag v)) p.tree

lemma tag_lax (v : V) (p : Paper Γ) (g : p.tree.Wire → ι) :
    lax (tagPaper v p).tree (g ∘ wire v p) = shift v (lax p.tree g) := by
  funext z
  by_cases h : ∃ x, CutTree.tag v x = z
  · obtain ⟨x,rfl⟩ := h
    rw [shift_tag]
    by_cases b : p.tree.concl x = none
    · rw [(Weak.Full.lax_none p.proves.1).mpr b,Weak.Full.lax_none (tagPaper v p).proves.1,
        (tagPaper v p).proves.2.1,tagged_at,← p.proves.2.1,b]
    exact transport_lax p.proves.good (tmap _ v) g b
  rw [shift_off _ h]
  exact transport_lax_none p.proves.good p.ord.markFree (tmap _ v) _
    (fun x _ e => h ⟨x,e⟩)

lemma tag_ilax (v : V) (p : Paper Γ) :
    renameD (wire v p) (Ilax (tagPaper v p).tree) = shift v (Ilax p.tree) := by
  rw [Ilax,Ilax,← tag_lax v p id]
  funext z
  exact (Weak.Full.lax_comp (tagPaper v p).tree id (wire v p) z).symm

lemma tag_allowed {M : Drawing ι} {S : Set ι} (v : V) :
    Weak.Allowed (tagged v Γ) (shift v M) ∅ S ↔ Weak.Allowed Γ M ∅ S := by
  constructor
  · intro h z A g a
    exact ⟨(h (z:=CutTree.tag v z) (A:=A) (g:=g)
      ⟨by rw [tagged_at,a.1],by rw [shift_tag,a.2]⟩).1,fun _ => Set.notMem_empty _⟩
  intro h z A g a
  obtain ⟨x,rfl,_⟩ := tagged_live (v:=v) (Γ:=Γ) (z:=z) (by rw [a.1]; simp)
  have e := a.1
  have d := a.2
  rw [tagged_at] at e
  rw [shift_tag] at d
  exact ⟨(h ⟨e,d⟩).1,fun _ => Set.notMem_empty _⟩

lemma tag_hub (v : V) (Γ : ASeq) (M : Drawing ι) :
    Hub (tagged v Γ) (shift v M) ∅ = Hub Γ M ∅ := by
  ext i
  simp only [Hub,Set.mem_ofPred_eq,tag_allowed]

lemma shift_iso {M : Drawing ι} {N : Drawing κ} (v : V) (h : DIso Γ M N) :
    DIso (tagged v Γ) (shift v M) (shift v N) := by
  obtain ⟨j,b,k⟩ := h
  unfold DIso
  rw [tag_hub,tag_hub]
  refine ⟨j,b,?_⟩
  intro z
  by_cases a : ∃ x, CutTree.tag v x = z
  · obtain ⟨x,rfl⟩ := a
    simpa only [Weak.cut,shift_tag] using k x
  simp only [Weak.cut,shift_off _ a,Option.map_none]

theorem tag_related (v : V) (h : Related p q) :
    Related (tagPaper v p) (tagPaper v q) := by
  apply related_hub.mpr
  apply (Weak.Full.hubIso_iff_dIso ((tagPaper v q).proves.2.1.trans (tagPaper v p).proves.2.1.symm)).mpr
  rw [(tagPaper v p).proves.2.1,← DIso.renameL (wire v p),← DIso.renameR (wire v q),
    tag_ilax,tag_ilax]
  have g := (Weak.Full.hubIso_iff_dIso (q.proves.2.1.trans p.proves.2.1.symm)).mp (related_hub.mp h)
  rw [p.proves.2.1] at g
  exact shift_iso v g

end Fresh

end PWS.LKStar.Units.Structural.Gentzen
