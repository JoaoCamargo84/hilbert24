import ProofsWithoutSyntax.LKStarCompoundLiteral

noncomputable section
open scoped Classical

namespace PWS.LKStar.Compound

open PWS.LKStar.Formula Graph
open Image hiding hit blanks
open Perm (Addr ASeq Val NetAt)

/-! ## One graph reduction, including arbitrary literal ports -/

variable {Γ Δ Ω : ASeq} {i j : Addr} {A B : Formula} {a : ℕ} {s : Bool}
  {X X' : Annals Γ} {Y Y' : Annals Δ} {Z Z' : Annals Ω}

/-- Every output must be the calculated graph over Ω, up to an arbitrary
fixed-target vertex bijection. There is no test on the output's image. -/
def Reduce : {A : Formula} → Frame Γ Δ Ω i j A → Annals Γ → Annals Δ → Annals Ω → Prop
  | .lit .., f, X,Y,Z => G8a (f.atom X Y) Z
  | .conj .., _, X,Y,Z | .disj .., _, X,Y,Z => Large graphs i j X Y Z

/-- Raw expansion operations at the same ports, with the same choices.
The ordered raw rows and the final comparisons are stored in Large. -/
def ForestReduce : {A : Formula} → Frame Γ Δ Ω i j A → Annals Γ → Annals Δ → Annals Ω → Prop
  | .lit .., f, X,Y,Z => Substitution (f.atom X Y) Z ∨ Substitution (f.atom X Y).swap Z
  | .conj .., _, X,Y,Z | .disj .., _, X,Y,Z => Large forest i j X Y Z

theorem atomic_agreement (f : Frame Γ Δ Ω i j (lit a s)) :
    Reduce f X Y Z ↔
      (∃ k, (Atomic.compose (f.atom X Y) k).toData.Iso Z.toData) ∨
      (∃ k, (Atomic.compose (f.atom X Y).swap k).toData.Iso Z.toData) := Iff.rfl

theorem ofPorts {L R : Atomic.Port} (g : Atomic.Frame L R Ω) :
    Frame L.Γ R.Γ Ω L.x R.x (lit L.a L.s) :=
  ⟨L.lit,by rw [R.lit,dual,g.atom,g.sign],g.left,g.right,g.apart,g.cover⟩

theorem arbitrary_ports {L R : Atomic.Port} (g : Atomic.Frame L R Ω) :
    Reduce (ofPorts g) L.X R.X Z ↔ G8a g Z :=
  G8a.congr ((ofPorts g).atom L.X R.X) g
    ⟨rfl,rfl,iso_refl _⟩ ⟨rfl,rfl,iso_refl _⟩

theorem literal_total (f : Frame Γ Δ Ω i j (lit a s)) (X : Annals Γ) (Y : Annals Δ) :
    ∃ Z, Reduce f X Y Z := G8a.total (f.atom X Y)

variable {f : Frame Γ Δ Ω i j A}

theorem reduce_total (f : Frame Γ Δ Ω i j A) (a : Target Γ) (b : Target Δ)
    (c : Perm.Incomp Ω) (hx : JoinOK X) (hy : JoinOK Y) : ∃ Z, Reduce f X Y Z := by
  cases A with
  | lit => exact literal_total f X Y
  | conj | disj => exact Large.total f a b c hx hy

theorem Reduce.sound (h : Reduce f X Y Z) (c : Perm.Incomp Ω) (hx : JoinOK X) (hy : JoinOK Y) :
    JoinOK Z := by
  cases A with
  | lit => exact G8a.sound (f:=f.atom X Y) h hx hy
  | conj | disj => exact Large.sound f c h

theorem Reduce.map (h : Reduce f X Y Z)
    (a : X.toData.Iso X'.toData) (b : Y.toData.Iso Y'.toData) (c : Z.toData.Iso Z'.toData) :
    Reduce f X' Y' Z' := by
  cases A with
  | lit u v =>
    exact G8a.map (f:=f.atom X Y) h (Atomic.same_of_iso f.first a)
      (Atomic.same_of_iso (a:=u) (s:=!v) f.second b) (f.atom X' Y') c
  | conj | disj => exact Large.map (o:=graphs) (i:=i) (j:=j) h a b c

theorem reduce_congr (a : X.toData.Iso X'.toData) (b : Y.toData.Iso Y'.toData)
    (c : Z.toData.Iso Z'.toData) : Reduce f X Y Z ↔ Reduce f X' Y' Z' :=
  ⟨fun r => r.map a b c,fun r => r.map (iso_symm a) (iso_symm b) (iso_symm c)⟩

theorem output_classes (f : Frame Γ Δ Ω i j A) (a : X.toData.Iso X'.toData)
    (b : Y.toData.Iso Y'.toData) (Z : Annals Ω) :
    (∃ U, Reduce f X Y U ∧ U.toData.Iso Z.toData) ↔
    (∃ V, Reduce f X' Y' V ∧ V.toData.Iso Z.toData) :=
  exists_congr fun _ => and_congr_left fun _ => reduce_congr a b (iso_refl _)

theorem forest_compatibility (hx : JoinOK X) (hy : JoinOK Y) :
    Reduce f X Y Z ↔ ForestReduce f X Y Z := by
  cases A with
  | lit =>
    exact or_congr (Go.substitute (f:=f.atom X Y) hx hy)
      (Go.substitute (f:=(f.atom X Y).swap) hy hx)
  | conj | disj => simp only [Reduce,ForestReduce,operations_agree]

theorem fresh_total (u : Γ i = some A) (v : Δ j = some A.dual)
    (a : Target Γ) (b : Target Δ) (hx : JoinOK X) (hy : JoinOK Y) :
    ∃ Z, Reduce (fresh_frame u v) (Atomic.mapProof false X) (Atomic.mapProof true Y) Z :=
  reduce_total (fresh_frame u v)
    ⟨Atomic.tagged_incomp _ _,Atomic.tagged_finite _ a.fin⟩
    ⟨Atomic.tagged_incomp _ _,Atomic.tagged_finite _ b.fin⟩
    (fresh_incomp Γ Δ i j) (mapProof_join X _ hx) (mapProof_join Y _ hy)

end PWS.LKStar.Compound
