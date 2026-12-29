import ProofsWithoutSyntax.LKStarUnitECompoundLiteral

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Compound

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val NetAt)

/-! ## One graph reduction, including arbitrary literal and constant ports -/

open PWS.LKStar.Units.Image (Site Annals JoinOK joinOK_of_iso)
open PWS.LKStar.Units.Structural.Image (FiniteRoots)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
variable {Γ Δ Ω : ASeq} {i j : Addr} {A B : Formula} {a : ℕ} {s : Bool}
  {X X' : Annals Γ} {Y Y' : Annals Δ} {Z Z' : Annals Ω}

/-- Every output must be the calculated graph over Ω, up to an arbitrary
fixed-target vertex bijection. There is no test on the output's image.
A cut on a constant keeps a premise whose port is blank. -/
def Reduce : {A : Formula} → Frame Γ Δ Ω i j A → Annals Γ → Annals Δ → Annals Ω → Prop
  | .lit .., f, X,Y,Z => G8a (f.atom X Y) Z
  | .top, _, X,Y,Z | .bot, _, X,Y,Z => Erases i X Z ∨ Erases j Y Z
  | .conj .., _, X,Y,Z | .disj .., _, X,Y,Z => Large graphs i j X Y Z

/-- Raw expansion operations at the same ports, with the same choices.
The ordered raw rows and the final comparisons are stored in Large. -/
def ForestReduce : {A : Formula} → Frame Γ Δ Ω i j A → Annals Γ → Annals Δ → Annals Ω → Prop
  | .lit .., f, X,Y,Z => Substitution (f.atom X Y) Z ∨ Substitution (f.atom X Y).swap Z
  | .top, _, X,Y,Z | .bot, _, X,Y,Z => Discards i X Z ∨ Discards j Y Z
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

/-! ### Constants, on arbitrary Annals inputs -/

theorem truth_total (f : Frame Γ Δ Ω i j top) (X : Annals Γ) (Y : Annals Δ) :
    ∃ Z, Reduce f X Y Z :=
  let ⟨Z,h⟩ := erase_total f.swap (falsehood_blank f.second Y)
  ⟨Z,.inr h⟩

theorem falsehood_total (f : Frame Γ Δ Ω i j bot) (X : Annals Γ) (Y : Annals Δ) :
    ∃ Z, Reduce f X Y Z :=
  let ⟨Z,h⟩ := erase_total f (falsehood_blank f.first X)
  ⟨Z,.inl h⟩

/-- Live truth, at any multiplicity, against falsehood. Only the falsehood
premise can be kept, and every output is that proof over Ω. -/
theorem truth_live (f : Frame Γ Δ Ω i j top) (live : ∃ x, (X.h x).z = i) :
    Reduce f X Y Z ↔ Keeps Y Z := by
  constructor
  · rintro (⟨b,_⟩|h)
    · exact (live.elim b).elim
    · exact h.2
  · exact fun k => .inr ⟨falsehood_blank f.second Y,k⟩

theorem falsehood_live (f : Frame Γ Δ Ω i j bot) (live : ∃ y, (Y.h y).z = j) :
    Reduce f X Y Z ↔ Keeps X Z := by
  constructor
  · rintro (h|⟨b,_⟩)
    · exact h.2
    · exact (live.elim b).elim
  · exact fun k => .inl ⟨falsehood_blank f.first X,k⟩

/-- When both ports are blank either premise may be kept. -/
theorem truth_blank (f : Frame Γ Δ Ω i j top) (blank : Blank X i) :
    Reduce f X Y Z ↔ Keeps X Z ∨ Keeps Y Z :=
  ⟨Or.imp And.right And.right,Or.imp (⟨blank,·⟩) (⟨falsehood_blank f.second Y,·⟩)⟩

theorem falsehood_both (f : Frame Γ Δ Ω i j bot) (blank : Blank Y j) :
    Reduce f X Y Z ↔ Keeps X Z ∨ Keeps Y Z :=
  ⟨Or.imp And.right And.right,Or.imp (⟨falsehood_blank f.first X,·⟩) (⟨blank,·⟩)⟩

variable {f : Frame Γ Δ Ω i j A}

theorem reduce_total (f : Frame Γ Δ Ω i j A) (a : Target Γ) (b : Target Δ)
    (c : Perm.Incomp Ω) (hx : JoinOK X) (hy : JoinOK Y) : ∃ Z, Reduce f X Y Z := by
  cases A with
  | lit => exact literal_total f X Y
  | top => exact truth_total f X Y
  | bot => exact falsehood_total f X Y
  | conj | disj => exact Large.total f a b c hx hy

lemma keep_sound (hx : JoinOK X) (hy : JoinOK Y) (h : Erases i X Z ∨ Erases j Y Z) :
    JoinOK Z := by
  rcases h with h|h
  · exact h.2.joinOK.mpr hx
  · exact h.2.joinOK.mpr hy

theorem Reduce.sound (h : Reduce f X Y Z) (c : Perm.Incomp Ω) (hx : JoinOK X) (hy : JoinOK Y) :
    JoinOK Z := by
  cases A with
  | lit => exact G8a.sound (f:=f.atom X Y) h hx hy
  | top | bot => exact keep_sound hx hy h
  | conj | disj => exact Large.sound f c h

theorem Reduce.map (h : Reduce f X Y Z)
    (a : X.toData.Iso X'.toData) (b : Y.toData.Iso Y'.toData) (c : Z.toData.Iso Z'.toData) :
    Reduce f X' Y' Z' := by
  cases A with
  | lit u v =>
    exact G8a.map (f:=f.atom X Y) h (Atomic.same_of_iso f.first a)
      (Atomic.same_of_iso (a:=u) (s:=!v) f.second b) (f.atom X' Y') c
  | top | bot => exact Or.imp (fun h => h.map a c) (fun h => h.map b c) h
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
  | top | bot => exact or_congr (Erases.discard f hx) (Erases.discard f.swap hy)
  | conj | disj => simp only [Reduce,ForestReduce,operations_agree]

/-- Exchange the two blocks of a presentation. -/
lemma View.swap {zs ws : List Addr} {p q : Rows} (v : View Z (zs ++ ws) (p ++ q))
    (n : zs.length = p.length) : View Z (ws ++ zs) (q ++ p) := by
  obtain ⟨t,N,d,k⟩ := v
  unfold FitsAt at t
  rw [List.map_append,ctx_app,List.map_append] at t
  obtain ⟨a,b⟩ := List.append_inj t (by simp [ctx,n])
  have s := d.slots
  rw [List.map_append,List.map_append] at s
  obtain ⟨c,e⟩ := List.append_inj s (by simp [n])
  refine ⟨by simp [FitsAt,a,b],N,⟨by simp [c,e],fun z m => d.off z ?_⟩,k⟩
  simpa [and_comm] using m

/-- The calculation used below a connective performs the same erasures.
No other rule of the calculation applies to a constant. -/
theorem constant_calculation (f : Frame Γ Δ Ω i j A) (h : A = top ∨ A = bot)
    (a : Target Γ) (b : Target Δ) (hx : JoinOK X) (hy : JoinOK Y) :
    Large graphs i j X Y Z ↔ Erases i X Z ∨ Erases j Y Z := by
  constructor
  · rintro ⟨zs,ws,x,l,y,m,p,q,e,d,u,s,v,t,k,w⟩
    have ex := (f.tail e u.1).1
    have ey := (f.swap.tail d v.1).1
    rw [graph_forest] at k
    have dead : x.val = none ∨ y.val = none := by
      rcases h with rfl|rfl
      · exact .inr (by rw [bot_gap ey]; rfl)
      · exact .inl (by rw [bot_gap ex]; rfl)
    unfold Calculate at k
    cases n : rank x.ty with
    | zero => rw [n] at k; exact k.elim
    | succ n' =>
      rw [n] at k
      cases k with
      | erase g =>
        cases g with
        | left => exact .inl ⟨u.blank.mp rfl,(erase_view f e d u rfl v.1).mp w⟩
        | right =>
          have len : zs.length = (blanks (ι:=ℕ) (ctx l)).length := by
            simpa [blanks,ctx] using u.1.length
          exact .inr ⟨v.blank.mp rfl,(erase_view f.swap d e v rfl u.1).mp (w.swap len)⟩
      | left a b => exact (dead.elim a b).elim
      | right a b => exact (dead.elim a b).elim
  · intro r
    obtain ⟨zs,e⟩ := enumerate_first a f.first
    obtain ⟨ws,d⟩ := enumerate_first b f.second
    obtain ⟨x,l,u,s⟩ := present_head a.inc e hx
    obtain ⟨y,m,v,t⟩ := present_head b.inc d hy
    have start {p q : Rows} (g : Erase x l y m p q) : Calculate graphs x l y m p q := by
      rw [graph_forest]
      unfold Calculate
      cases n : rank x.ty with
      | zero => have := rank_pos x.ty; omega
      | succ n' => exact .erase g
    rcases r with ⟨o,k⟩|⟨o,k⟩
    · have g := u.blank.mpr o
      cases x with
      | hit => cases g
      | gap B => exact ⟨zs,ws,_,l,y,m,_,_,e,d,u,s,v,t,start (.left ..),
          (erase_view f e d u rfl v.1).mpr k⟩
    · have g := v.blank.mpr o
      cases y with
      | hit => cases g
      | gap B =>
        have len : ws.length = m.length := by simpa using v.1.length
        exact ⟨zs,ws,x,l,_,m,_,_,e,d,u,s,v,t,start (.right ..),
          ((erase_view f.swap d e v rfl u.1).mpr k).swap len⟩

theorem fresh_total (u : Γ i = some A) (v : Δ j = some A.dual)
    (a : Target Γ) (b : Target Δ) (hx : JoinOK X) (hy : JoinOK Y) :
    ∃ Z, Reduce (fresh_frame u v) (Atomic.mapProof false X) (Atomic.mapProof true Y) Z :=
  reduce_total (fresh_frame u v)
    ⟨Atomic.tagged_incomp _ _,Atomic.tagged_finite _ a.fin⟩
    ⟨Atomic.tagged_incomp _ _,Atomic.tagged_finite _ b.fin⟩
    (fresh_incomp Γ Δ i j) (mapProof_join X _ hx) (mapProof_join Y _ hy)

end PWS.LKStar.Units.Structural.Compound
