import ProofsWithoutSyntax.LKStarUnitECompoundLarge

/-! G7e. Cuts whose port is blank, and cuts on the constants.

No axiom names falsehood, so a falsehood port is blank in every Annals
proof. A blank port keeps its own proof and discards the opposite one.
Nothing here uses an image test or a forest. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Compound

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val NetAt)
open PWS.LKStar.Units.Image (Site Annals JoinOK UnitOK UnitsOK Covers row shape target joins pairs
  singles)
open PWS.LKStar.Units.Structural.Image (FiniteRoots)
open PWS.LKStar.Image (Test localJoins localJoins_map localJoins_empty)

variable {Γ Δ Ω : ASeq} {i j z : Addr} {A : Formula}
  {X X' : Annals Γ} {Y Y' : Annals Δ} {Z Z' : Annals Ω}

/-! ## The same proof over another target -/

/-- The same source and colours, with the same root, formula and path at
every vertex. The two targets may differ at roots that are not hit. -/
def Keeps (X : Annals Γ) (Z : Annals Ω) : Prop :=
  ∃ e : X.W ≃ Z.W, (∀ u v, X.C.Adj u v ↔ Z.C.Adj (e u) (e v)) ∧
    (∀ u v, X.colouring.r u v ↔ Z.colouring.r (e u) (e v)) ∧
    ∀ u, (Z.h (e u)).z = (X.h u).z ∧ (Z.h (e u)).A = (X.h u).A ∧
      (Z.h (e u)).path = (X.h u).path

lemma site_label {u : Site Γ} {v : Site Ω} (a : v.A = u.A) (p : v.path = u.path) :
    v.label = u.label := by
  obtain ⟨x,A,m,s⟩ := u
  obtain ⟨y,B,n,t⟩ := v
  change B = A at a
  subst a
  obtain rfl : t = s := fmPath_injective _ p
  rfl

theorem Keeps.iso (h : Keeps X Z) (k : Keeps X Z') : Z.toData.Iso Z'.toData := by
  obtain ⟨e,a,c,r⟩ := h
  obtain ⟨f,b,d,s⟩ := k
  refine PWS.LKStar.Image.iso_index e f (fun u v => (a u v).symm.trans (b u v))
    (fun u v => (c u v).symm.trans (d u v)) ?_
  intro u
  exact Site.unique ((s u).1.trans (r u).1.symm) ((s u).2.2.trans (r u).2.2.symm)

theorem Keeps.map (h : Keeps X Z) (a : X.toData.Iso X'.toData) (b : Z.toData.Iso Z'.toData) :
    Keeps X' Z' := by
  obtain ⟨e,adj,col,over⟩ := h
  obtain ⟨f,a₁,a₂,a₃⟩ := a
  obtain ⟨g,b₁,b₂,b₃⟩ := b
  change X.W ≃ X'.W at f
  change Z.W ≃ Z'.W at g
  refine ⟨(f.symm.trans e).trans g,?_,?_,?_⟩
  · intro u v
    obtain ⟨u,rfl⟩ := f.surjective u
    obtain ⟨v,rfl⟩ := f.surjective v
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
    exact (a₁ u v).symm.trans ((adj u v).trans (b₁ _ _))
  · intro u v
    obtain ⟨u,rfl⟩ := f.surjective u
    obtain ⟨v,rfl⟩ := f.surjective v
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
    exact (a₂ u v).symm.trans ((col u v).trans (b₂ _ _))
  · intro u
    obtain ⟨u,rfl⟩ := f.surjective u
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
    rw [show X'.h (f u) = X.h u from a₃ u,show Z'.h (g (e u)) = Z.h (e u) from b₃ _]
    exact over u

/-- The proof X seen over any target containing its hit roots. -/
def retarget (X : Annals Γ) (fit : ∀ x, Ω (X.h x).z = some (X.h x).A) : Annals Ω where
  W := X.W
  C := X.C
  colouring := X.colouring
  h := fun x => Atomic.put (X.h x) (fit x)
  isCograph := X.isCograph
  isColouring := X.isColouring
  isNice := X.isNice
  axiomatic := X.axiomatic
  isSkewFibration := by
    refine ⟨fun _ _ e => (Atomic.put_adj _ _).mpr (X.isSkewFibration.1 e),?_⟩
    intro v w a
    obtain ⟨u,m,rfl⟩ := Atomic.put_neighbour a
    obtain ⟨q,b,c⟩ := X.isSkewFibration.2 v u ((Atomic.put_adj _ _).mp a)
    exact ⟨q,b,fun d => c ((Atomic.put_adj _ _).mp d)⟩

lemma retarget_keeps (fit : ∀ x, Ω (X.h x).z = some (X.h x).A) : Keeps X (retarget X fit) :=
  ⟨Equiv.refl _,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,fun _ => ⟨rfl,rfl,rfl⟩⟩

/-! ## The image tests only look at hit roots -/

lemma unhit_row (h : ¬ ∃ x, (X.h x).z = z) (u : X.W) :
    u ∉ PWS.LKStar.Image.hit (row X.h z) := fun ⟨_,m,_⟩ => h ⟨u,m⟩

lemma join_local (X : Annals Γ) :
    JoinOK X ↔ ∀ x, Test X.C (shape (X.h x).A) (row X.h (X.h x).z) := by
  refine ⟨fun h x => h _ _ (X.h x).live,fun h z A m => ?_⟩
  by_cases e : ∃ x, (X.h x).z = z
  · obtain ⟨x,rfl⟩ := e
    obtain rfl := Option.some.inj ((X.h x).live.symm.trans m)
    exact h x
  · exact Test.empty (unhit_row e)

lemma unit_local (X : Annals Γ) :
    UnitOK X ↔ ∀ x, UnitsOK X.C (X.h x).A (row X.h (X.h x).z) := by
  refine ⟨fun h x => h _ _ (X.h x).live,fun h z A m => ?_⟩
  by_cases e : ∃ x, (X.h x).z = z
  · obtain ⟨x,rfl⟩ := e
    obtain rfl := Option.some.inj ((X.h x).live.symm.trans m)
    exact h x
  · exact UnitsOK.empty (unhit_row e)

section
variable (k : Keeps X Z)
include k

lemma Keeps.symm : Keeps Z X := by
  obtain ⟨e,a,c,r⟩ := k
  refine ⟨e.symm,fun u v => ?_,fun u v => ?_,fun u => ?_⟩
  · simpa using (a (e.symm u) (e.symm v)).symm
  · simpa using (c (e.symm u) (e.symm v)).symm
  · have h := r (e.symm u)
    rw [Equiv.apply_symm_apply] at h
    exact ⟨h.1.symm,h.2.1.symm,h.2.2.symm⟩

private lemma Keeps.join_of (h : JoinOK Z) : JoinOK X := by
  obtain ⟨e,a,_,r⟩ := k
  rw [join_local] at h ⊢
  intro x
  have t := h (e x)
  rw [(r x).1,(r x).2.1] at t
  refine t.map e.symm (fun u v => by simpa using (a (e.symm u) (e.symm v)).symm) (fun u s => ?_)
  obtain ⟨u,rfl⟩ := e.surjective u
  simp only [row,Equiv.symm_apply_apply,(r u).1,(r u).2.2]

theorem Keeps.joinOK : JoinOK Z ↔ JoinOK X := ⟨k.join_of,k.symm.join_of⟩

private lemma Keeps.unit_of (h : UnitOK Z) : UnitOK X := by
  obtain ⟨e,a,_,r⟩ := k
  rw [unit_local] at h ⊢
  intro x
  have t := h (e x)
  rw [(r x).1,(r x).2.1] at t
  refine UnitsOK.map e.symm (fun u v => by simpa using (a (e.symm u) (e.symm v)).symm)
    (fun u s => ?_) t
  obtain ⟨u,rfl⟩ := e.surjective u
  simp only [row,Equiv.symm_apply_apply,(r u).1,(r u).2.2]

theorem Keeps.unitOK : UnitOK Z ↔ UnitOK X := ⟨k.unit_of,k.symm.unit_of⟩

theorem Keeps.singles : singles Z = singles X := by
  obtain ⟨e,_,_,r⟩ := k
  change {x | (Z.h x).label = .one}.ncard = {x | (X.h x).label = .one}.ncard
  rw [← Set.ncard_image_of_injective _ e.injective]
  congr 1
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  simp [site_label (r x).2.1 (r x).2.2]

theorem Keeps.pairs : pairs Z = pairs X := by
  obtain ⟨e,_,_,r⟩ := k
  change {x | ∃ a, (Z.h x).label = .pos a}.ncard = {x | ∃ a, (X.h x).label = .pos a}.ncard
  rw [← Set.ncard_image_of_injective _ e.injective]
  congr 1
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  simp [site_label (r x).2.1 (r x).2.2]

theorem Keeps.joins : joins Z = joins X := by
  obtain ⟨e,a,_,r⟩ := k
  apply finsum_congr
  intro z
  have rows (u : X.W) (s : Path) : row X.h z u s ↔ row Z.h z (e u) s := by
    simp only [row,(r u).1,(r u).2.2]
  by_cases h : ∃ x, (X.h x).z = z
  · obtain ⟨x,rfl⟩ := h
    have m : Ω (X.h x).z = some (X.h x).A := by
      rw [← (r x).1,← (r x).2.1]; exact (Z.h (e x)).live
    rw [m,(X.h x).live]
    exact (localJoins_map e a rows).symm
  · have h' : ¬ ∃ y, (Z.h y).z = z := by
      rintro ⟨y,m⟩
      obtain ⟨x,rfl⟩ := e.surjective y
      exact h ⟨x,(r x).1.symm.trans m⟩
    have zero {Θ : ASeq} (W : Annals Θ) (g : ¬ ∃ x, (W.h x).z = z) :
        ((Θ z).map (fun A => localJoins W.C (shape A) (row W.h z))).getD 0 = 0 := by
      cases Θ z with
      | none => rfl
      | some A => exact localJoins_empty (unhit_row g)
    exact (zero Z h').trans (zero X h).symm

end

/-! ## Blank ports -/

/-- The cut occurrence at i is hit by no vertex. -/
def Blank (X : Annals Γ) (i : Addr) : Prop := ∀ x, (X.h x).z ≠ i

/-- Keep X when its cut port is blank. The opposite proof is discarded,
whatever its shape. Its residual roots become unhit in Z. -/
def Erases (i : Addr) (X : Annals Γ) (Z : Annals Ω) : Prop := Blank X i ∧ Keeps X Z

lemma Blank.map (h : Blank X i) (e : X.toData.Iso X'.toData) : Blank X' i := by
  obtain ⟨f,_,_,r⟩ := e
  intro y m
  obtain ⟨x,rfl⟩ := f.surjective y
  exact h x ((congrArg Site.z (r x)).symm.trans m)

lemma Erases.map (h : Erases i X Z) (a : X.toData.Iso X'.toData) (b : Z.toData.Iso Z'.toData) :
    Erases i X' Z' := ⟨h.1.map a,h.2.map a b⟩

lemma Frame.fit (f : Frame Γ Δ Ω i j A) (b : Blank X i) (x : X.W) :
    Ω (X.h x).z = some (X.h x).A :=
  (f.left (b x) (by rw [(X.h x).live]; simp)).trans (X.h x).live

/-- Erasure at a blank port of any formula, for arbitrary Annals inputs.
The output exists and its class is determined by the retained input. -/
theorem erase_total (f : Frame Γ Δ Ω i j A) (b : Blank X i) : ∃ Z : Annals Ω, Erases i X Z :=
  ⟨retarget X (f.fit b),b,retarget_keeps _⟩

/-- No vertex of an Annals proof lies over falsehood. -/
theorem falsehood_blank (h : Γ i = some bot) (X : Annals Γ) : Blank X i := by
  intro x m
  obtain ⟨d⟩ := Units.Image.signing X
  have l := d.label x
  generalize X.h x = u at m l
  obtain ⟨z,B,n,v⟩ := u
  change z = i at m
  subst z
  cases Option.some.inj (h.symm.trans n)
  change Atom.zero = unitLabel d.name (d.e x) at l
  cases a : d.name (d.e x).1 <;> cases b : (d.e x).2 <;> simp [unitLabel,a,b] at l

/-! ## Agreement with the forest calculation -/

variable {zs ws : List Addr} {x y : Slot} {l m : Rows}

lemma View.blank (v : View X (i :: zs) (x :: l)) : x.val = none ↔ Blank X i := by
  obtain ⟨_,N,d,e,_,_,r⟩ := v
  have a : N i = x.val := (List.cons.inj d.slots).1
  rw [← a]
  constructor
  · intro n u m
    have k := (r (e.symm u) i (X.h u).path).mpr (by rw [Equiv.apply_symm_apply]; exact ⟨m,rfl⟩)
    obtain ⟨g,h,_⟩ := k
    rw [Perm.E,n] at h
    cases h
  · intro b
    by_contra n
    obtain ⟨v,h⟩ := Option.ne_none_iff_exists'.mp n
    obtain ⟨u,q⟩ := extract_nonempty v.1 v.2
    obtain ⟨s,q⟩ := mem_support.mp q
    let w : Vertices N := ⟨u,i,by rw [Perm.toksAt_of_some h]; exact mem_support.mpr ⟨s,q⟩⟩
    have t := (r w i s).mp ⟨_,by rw [Perm.E,h]; rfl,q⟩
    exact b _ t.1

/-- Both views draw the same net exactly when the outputs keep X. -/
lemma picture_keeps {ι : Type} {N : NetAt ι} (p : Picture X N) (fit : ∀ x, Ω (X.h x).z = some (X.h x).A) :
    Picture Z N ↔ Keeps X Z := by
  obtain ⟨e,a,c,r⟩ := p
  constructor
  · rintro ⟨g,b,d,s⟩
    refine ⟨e.symm.trans g,?_,?_,?_⟩
    · intro u v
      obtain ⟨u,rfl⟩ := e.surjective u
      obtain ⟨v,rfl⟩ := e.surjective v
      simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
      exact (a u v).symm.trans (b u v)
    · intro u v
      obtain ⟨u,rfl⟩ := e.surjective u
      obtain ⟨v,rfl⟩ := e.surjective v
      simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
      exact (c u v).symm.trans (d u v)
    · intro u
      obtain ⟨u,rfl⟩ := e.surjective u
      simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
      have q := (s u _ _).mp ((r u _ _).mpr ⟨rfl,rfl⟩)
      have l := (Z.h (g u)).live
      rw [q.1,fit] at l
      exact ⟨q.1,(Option.some.inj l).symm,q.2⟩
  · rintro ⟨g,b,d,s⟩
    refine ⟨e.trans g,fun u v => (a u v).trans (b _ _),fun u v => (c u v).trans (d _ _),?_⟩
    intro u z w
    rw [r]
    simp only [row,Equiv.trans_apply,(s (e u)).1,(s (e u)).2.2]

/-- The retained rows, padded by the blank residual rows of the other
premise, are a view of the same proof over the residual target. -/
theorem erase_view (f : Frame Γ Δ Ω i j A) (e : Enumerates Γ (i :: zs)) (d : Enumerates Δ (j :: ws))
    (v : View X (i :: zs) (x :: l)) (o : x.val = none) (t : FitsAt Δ (j :: ws) (y :: m)) :
    View Z (zs ++ ws) (l ++ blanks (ctx m)) ↔ Keeps X Z := by
  have empty := v.blank.mp o
  have fit : FitsAt Ω (zs ++ ws) (l ++ blanks (ctx m)) :=
    (f.tail e v.1).2.app (((f.swap.tail d t).2).replace (ctx_blanks _))
  obtain ⟨g,N,k,p⟩ := v
  have len : ws.length = m.length := by simpa using t.length
  have none_at : N i = none := (List.cons.inj k.slots).1.trans o
  have lay : Layout (zs ++ ws) (l ++ blanks (ctx m)) N := by
    constructor
    · rw [List.map_append,List.map_append,(List.cons.inj k.slots).2]
      congr 1
      have off : ∀ z ∈ ws, N z = none := by
        intro z q
        by_cases r : z = i
        · rw [r,none_at]
        apply k.off
        intro h
        obtain ⟨u,w⟩ := (tail_enum d z).mp q
        obtain ⟨_,w'⟩ := (tail_enum e z).mp ((List.mem_cons.mp h).resolve_left r)
        exact f.apart r w' u w
      clear * - len off
      induction ws generalizing m with
      | nil => cases m with
        | nil => rfl
        | cons => cases len
      | cons z ws ih => cases m with
        | nil => cases len
        | cons y m =>
          rw [List.map_cons,off z List.mem_cons_self,
            ih (Nat.succ.inj len) (fun z q => off z (List.mem_cons_of_mem _ q))]
          rfl
    · intro z n
      simp only [List.mem_append,not_or] at n
      by_cases r : z = i
      · rw [r,none_at]
      · exact k.off z (by simp [r,n.1])
  rw [← picture_keeps p (f.fit empty)]
  constructor
  · rintro ⟨_,M,b,q⟩
    obtain rfl := lay.unique b
    exact q
  · exact fun q => ⟨fit,N,lay,q⟩

end PWS.LKStar.Units.Structural.Compound
