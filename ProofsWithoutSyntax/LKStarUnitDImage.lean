import ProofsWithoutSyntax.LKStarUnitDMatch
import ProofsWithoutSyntax.LKStarUnitDFExcEq

/-! Recognition on the entire addressed target, with no coverage hypothesis. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Image

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Perm (PT ASeq Addr)
open PWS.LKStar.Units.Structural.Weak (WPT WProves WGood)
open PWS.LKStar.Units.Image (Annals Site target target_here Signing Matches row
  JoinOK UnitOK Covers pairs singles shape UnitsOK)
open PWS.LKStar.Image (hit Test)
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

variable {ι κ : Type} {Γ Δ : ASeq} {X Y : Annals Γ} {t : PT} {p : WPT}
  {z : Addr} {A : Formula} {u v : Token ι} {s : Path}

open PWS.LKStar.Weak (Edge Record)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)

variable [pol : Policy]

lemma pad_rel {N : Weak.Drawing ι} (h : ∀ z, Γ z = none → N z = none)
    (z : Addr) (P : Graph ι → Prop) (n : ¬ P empty) :
    (∃ g, Weak.pad Γ N z = some g ∧ P g) ↔ ∃ g, N z = some g ∧ P g := by
  by_cases b : Γ z = none
  · simp [Weak.pad,b,h z b]
  cases e : N z <;> simp [Weak.pad,b,e,n]

lemma matches_pad (d : Signing X ι) {N : Weak.Drawing ι}
    (h : ∀ z, Γ z = none → N z = none) :
    Matches d (Weak.pad Γ N) ↔ Matches d N := by
  have r (u z s) : Record (Weak.pad Γ N) u z s ↔ Record N u z s :=
    pad_rel h z (fun g => (u,s) ∈ g.vertices) (by simp [empty])
  have e (u v) : Edge (Weak.pad Γ N) u v ↔ Edge N u v :=
    exists_congr fun z => pad_rel h z (fun g => g.Linked u v) (by simp [empty,Linked])
  exact ⟨fun m => ⟨fun u z s => (r u z s).symm.trans (m.records u z s),
    fun u v => (e u v).symm.trans (m.edges u v)⟩,
    fun m => ⟨fun u z s => (r u z s).trans (m.records u z s),
    fun u v => (e u v).trans (m.edges u v)⟩⟩

lemma core_absent (h : WProves p Γ) (f : (Weak.core p).Wire → ι) :
    ∀ z, Γ z = none → Perm.direct (Weak.core p) f z = none := by
  intro z e
  apply (Weak.direct_none (Weak.core_proves h.good).1 _).mpr
  exact (Weak.core_sub h.good z).elim id (fun b => b.trans ((congrFun h.2.1 _).trans e))

theorem core_matching (h : WProves p Γ) (f : (Weak.core p).Wire ≃ ι) :
    ∃ d : Signing (Weak.toCombinatorialProof h) ι,
      Matches d (Perm.direct (Weak.core p) f) := by
  obtain ⟨d,m⟩ := matched_trace h.gc (Weak.closed_gc h.good) ((Weak.gcWire p).trans f)
  have eq := (Weak.gc_spec h.good f).2
  rw [h.2.1] at eq
  change Matches d (Weak.lax (Weak.gc p) (f ∘ Weak.gcWire p)) at m
  rw [eq] at m
  exact ⟨d,(matches_pad d (core_absent h f)).mp m⟩

/-- Exact interface between an arbitrary Annals input and a named core. -/
theorem core_iso_iff (h : WProves p Γ) (X : Annals Γ) :
    X.toData.Iso (Weak.toCombinatorialProof h).toData ↔ Wide.Realizes (Weak.core p) X := by
  constructor
  · intro i
    obtain ⟨d,m⟩ := core_matching h (Equiv.refl _)
    obtain ⟨k,r⟩ := along_iso i m
    exact ⟨_,k,Equiv.refl _,r⟩
  rintro ⟨ι,d,f,m⟩
  obtain ⟨k,r⟩ := core_matching h f
  exact same_drawing m r

theorem strong_iso_iff (h : Perm.Proves t Γ) (X : Annals Γ) :
    X.toData.Iso (Weak.toCombinatorialProof (strong_proves h)).toData ↔ Wide.Realizes t X := by
  rw [core_iso_iff,core_strong h.1]

lemma hit_iff (w : t.WF) (r : Wide.Realizes t X) (z : Addr) :
    (∃ x, (X.h x).z = z) ↔ t.concl z ≠ none := by
  obtain ⟨ι,d,f,m⟩ := r
  constructor
  · rintro ⟨x,e⟩ b
    obtain ⟨_,g,_⟩ := (m.records (d.e x) z (X.h x).path).mpr ⟨x,rfl,e,rfl⟩
    rw [(Weak.direct_none w f).mpr b] at g
    contradiction
  intro c
  have k : Perm.annotate t f z ≠ none := mt Perm.annotate_eq_none.mp c
  obtain ⟨⟨A,a⟩,q⟩ := Option.ne_none_iff_exists'.mp k
  obtain ⟨u,b⟩ := extract_nonempty A a
  obtain ⟨s,a'⟩ := mem_support.mp b
  have j : Perm.direct t f z = some (extract A a) := by
    rw [Perm.direct_eq_E w,Perm.E,q]; rfl
  obtain ⟨x,_,e,_⟩ := (m.records u z s).mp ⟨_,j,a'⟩
  exact ⟨x,e⟩

theorem core_trimmed (h : WProves p Γ) (r : Wide.Realizes (Weak.core p) X) :
    (Weak.core p).concl = trimmed X := by
  funext z
  simp only [trimmed,hit_iff (Weak.core_proves h.good).1 r z]
  rcases Weak.core_sub h.good z with d|d
  · simp [d]
  rw [d,h.2.1]
  split
  · rfl
  next n => exact not_not.mp n

def Realizable (X : Annals Γ) : Prop :=
  ∃ p : WPT, ∃ h : WProves p Γ, X.toData.Iso (Weak.toCombinatorialProof h).toData

theorem necessary (a : Realizable X) : Criterion X := by
  obtain ⟨p,h,i⟩ := a
  have r := (core_iso_iff h X).mp i
  have k := core_trimmed h r
  have b := Weak.core_proves h.good
  exact (trim_criterion X).mp (((strong_image_iff (trim_incomp X h.2.2) (trim X)).mp
    ⟨_,⟨b.1,k,trim_incomp X h.2.2⟩,(realizes_trim _ _).mpr r⟩).2)

theorem sufficient (hi : Perm.Incomp Γ) (hf : FiniteRoots Γ) (c : Criterion X) :
    Realizable X := by
  obtain ⟨t,h,r⟩ := (strong_image_iff (trim_incomp X hi) (trim X)).mpr
    ⟨trim_covers X,(trim_criterion X).mpr c⟩
  have sub (z) : t.concl z = none ∨ t.concl z = Γ z := by
    rw [h.2.1]; exact trimmed_sub X z
  obtain ⟨p,hp,e⟩ := restore_core hi hf h.1 sub
  refine ⟨p,hp,(core_iso_iff hp X).mpr ?_⟩
  rw [e]
  exact (realizes_trim _ _).mp r

theorem image_iff (hi : Perm.Incomp Γ) (hf : FiniteRoots Γ) (X : Annals Γ) :
    Realizable X ↔ Criterion X :=
  ⟨necessary,sufficient hi hf⟩

end PWS.LKStar.Units.Structural.Image

namespace PWS.LKStar.Units.Structural.Image

open PWS.LKStar.Units.Structural.Perm (ASeq)
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
variable {Γ : ASeq}

/-- Recognition in the G7 calculus extended by arbitrary weakening. -/
theorem weak_image_iff (hi : Perm.Incomp Γ) (hf : FiniteRoots Γ) (X : Annals Γ) :
    @Realizable Γ narrow X ↔ JoinOK X ∧ UnitOK X := by
  let _ : Policy := narrow
  rw [image_iff hi hf,Criterion]
  exact and_congr_right fun _ => ⟨fun c => c rfl,fun c _ => c⟩

def FullRealizable (X : Annals Γ) : Prop :=
  ∃ p, ∃ h : Weak.Full.FProves p Γ, ∃ o : p.Ordinary,
    X.toData.Iso (Weak.Full.toCombinatorialProof h o).toData

open PWS.LKStar.Units.Structural.Weak.Full

theorem full_iff_wide (X : Annals Γ) : FullRealizable X ↔ Realizable X := by
  constructor
  · rintro ⟨p,h,o,i⟩
    exact ⟨_,(normalForm_spec h o).1,i⟩
  rintro ⟨w,h,i⟩
  have a : FProves (ofW w) Γ := ⟨ofW_wf h.1,(ofW_concl h.1).trans h.2.1,h.2.2⟩
  exact ⟨_,a,ofW_ordinary _,iso_trans i
    (iso_symm (toCombinatorialProof_indep a _ h (LaxEq.refl _)))⟩

/-- Full LK permits arbitrary top multiplicity within each tensor copy. -/
theorem full_image_iff (hi : Perm.Incomp Γ) (hf : FiniteRoots Γ) (X : Annals Γ) :
    FullRealizable X ↔ JoinOK X := by
  rw [full_iff_wide,image_iff hi hf]
  simp [Criterion]

end PWS.LKStar.Units.Structural.Image
