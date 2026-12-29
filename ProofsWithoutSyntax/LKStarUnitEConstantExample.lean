import ProofsWithoutSyntax.LKStarUnitECutExample
import ProofsWithoutSyntax.LKStarUnitDExamples

/-! The constant families of G7e on explicit rows. A lone truth axiom meets a
weakened ⊥ in both orientations. Two blank ports keep two distinguishable
contexts. The contracted ⊤ of G7d is cut at its own root and beside it. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Compound

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val)
open PWS.LKStar.Units.Structural.CutTree (hits view_hits keeps_hits iso_hits)
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK pairs singles Collapse collapse_self
  unitOK_plain)
open PWS.LKStar.Units.Structural.Atomic (WeakImage FullImage)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open Cell

variable {Γ Δ Ω : ASeq} {zs ws : List Addr} {l m : Rows} {x y : Slot} {A : Formula}
  {X : Annals Γ} {Y : Annals Δ} {Z Z' : Annals Ω} {i j : Addr}

/-- The isomorphism classes over Ω left by one cut. -/
def cutClasses (C : Calculation) (f : Frame Γ Δ Ω i j A) (X : Annals Γ) (Y : Annals Δ) :
    Set (Set (Annals Ω)) := {S | ∃ Z, C f X Y Z ∧ S = {W | Z.toData.Iso W.toData}}

lemma keeps_class (h : Keeps X Z) : {W : Annals Ω | Z.toData.Iso W.toData} = {W | Keeps X W} :=
  Set.ext fun _ => ⟨fun e => h.map (iso_refl _) e,fun k => h.iso k⟩

/-- If a cut keeps X or Y, and no graph keeps both, there are two classes. -/
theorem two_classes {C : Calculation} {f : Frame Γ Δ Ω i j A}
    (h : ∀ Z, C f X Y Z ↔ Keeps X Z ∨ Keeps Y Z) (a : ∃ Z : Annals Ω, Keeps X Z)
    (b : ∃ Z : Annals Ω, Keeps Y Z) (d : ∀ Z : Annals Ω, Keeps X Z → ¬ Keeps Y Z) :
    (cutClasses C f X Y).ncard = 2 := by
  have e : cutClasses C f X Y = {{W | Keeps X W},{W | Keeps Y W}} := by
    ext S
    constructor
    · rintro ⟨Z,k,rfl⟩
      exact ((h Z).mp k).imp keeps_class keeps_class
    · rintro (rfl|rfl)
      · obtain ⟨Z,k⟩ := a; exact ⟨Z,(h Z).mpr (.inl k),(keeps_class k).symm⟩
      · obtain ⟨Z,k⟩ := b; exact ⟨Z,(h Z).mpr (.inr k),(keeps_class k).symm⟩
  rw [e]
  refine Set.ncard_pair fun s => ?_
  obtain ⟨Z,k⟩ := a
  exact d Z k ((Set.ext_iff.mp s Z).mp k)

theorem one_class {C : Calculation} {f : Frame Γ Δ Ω i j A}
    (h : ∀ Z, C f X Y Z ↔ Keeps Y Z) (b : ∃ Z : Annals Ω, Keeps Y Z) :
    (cutClasses C f X Y).ncard = 1 := by
  have e : cutClasses C f X Y = {{W | Keeps Y W}} := by
    ext S
    constructor
    · rintro ⟨Z,k,rfl⟩; exact keeps_class ((h Z).mp k)
    · rintro rfl
      obtain ⟨Z,k⟩ := b
      exact ⟨Z,(h Z).mpr k,(keeps_class k).symm⟩
  rw [e,Set.ncard_singleton]

/-- Keeping a proof without twins needs no weak step. -/
lemma weak_keeps (u : UnitOK X) (j : JoinOK X) : (∃ U : Annals Ω, Keeps X U ∧ Collapse U Z) ↔
    Keeps X Z := by
  have plain {U : Annals Ω} (k : Keeps X U) : PWS.LKStar.Units.Image.Plain U :=
    (unitOK_plain (k.joinOK.mpr j)).mp (k.unitOK.mpr u)
  constructor
  · rintro ⟨U,k,c⟩
    exact k.map (iso_refl _) ((collapse_self (plain k)).mp c)
  · exact fun k => ⟨Z,k,(collapse_self (plain k)).mpr (iso_refl _)⟩

/-! ## Counting by representatives -/

lemma class_congr {U V : Annals Ω} (e : U.toData.Iso V.toData) :
    {W : Annals Ω | V.toData.Iso W.toData} = {W | U.toData.Iso W.toData} :=
  Set.ext fun _ => ⟨fun k => iso_trans e k,fun k => iso_trans (iso_symm e) k⟩

theorem one_result {C : Calculation} {f : Frame Γ Δ Ω i j A} {U : Annals Ω}
    (h : ∀ Z, C f X Y Z ↔ U.toData.Iso Z.toData) : (cutClasses C f X Y).ncard = 1 := by
  have e : cutClasses C f X Y = {{W | U.toData.Iso W.toData}} := by
    ext S
    constructor
    · rintro ⟨Z,k,rfl⟩; exact class_congr ((h Z).mp k)
    · rintro rfl; exact ⟨U,(h U).mpr (iso_refl _),rfl⟩
  rw [e,Set.ncard_singleton]

theorem two_results {C : Calculation} {f : Frame Γ Δ Ω i j A} {U V : Annals Ω}
    (h : ∀ Z, C f X Y Z ↔ U.toData.Iso Z.toData ∨ V.toData.Iso Z.toData)
    (d : ¬ U.toData.Iso V.toData) : (cutClasses C f X Y).ncard = 2 := by
  have e : cutClasses C f X Y = {{W | U.toData.Iso W.toData},{W | V.toData.Iso W.toData}} := by
    ext S
    constructor
    · rintro ⟨Z,k,rfl⟩
      exact ((h Z).mp k).imp class_congr class_congr
    · rintro (rfl|rfl)
      · exact ⟨U,(h U).mpr (.inl (iso_refl _)),rfl⟩
      · exact ⟨V,(h V).mpr (.inr (iso_refl _)),rfl⟩
  rw [e]
  exact Set.ncard_pair fun s => d ((Set.ext_iff.mp s V).mpr (iso_refl _))

/-- The weak results are the collapses of the full ones. -/
lemma weak_results {f : Frame Γ Δ Ω i j A} {U V U' V' : Annals Ω}
    (h : ∀ Z, Reduce f X Y Z ↔ U.toData.Iso Z.toData ∨ V.toData.Iso Z.toData)
    (a : Collapse U U') (b : Collapse V V') (Z : Annals Ω) :
    WeakReduce f X Y Z ↔ U'.toData.Iso Z.toData ∨ V'.toData.Iso Z.toData := by
  constructor
  · rintro ⟨W,k,c⟩
    exact ((h W).mp k).imp (fun e => a.unique (c.map (iso_symm e) (iso_refl _)))
      (fun e => b.unique (c.map (iso_symm e) (iso_refl _)))
  · rintro (e|e)
    · exact ⟨U,(h U).mpr (.inl (iso_refl _)),a.map (iso_refl _) e⟩
    · exact ⟨V,(h V).mpr (.inr (iso_refl _)),b.map (iso_refl _) e⟩

namespace Examples

/-- Rows with legal sites are a proof of the listed sequent. -/
theorem checked (i : Positions zs l) (s : Sound l) :
    ∃ X : Annals (board zs (ctx l)), Check X zs l := by
  obtain ⟨a,e,u⟩ := i.target
  obtain ⟨X,v,h⟩ := realize a.inc e u s
  exact ⟨X,a,e,v,s,images a h⟩

lemma unhit {z : Addr} (h : Γ z = none) : hits X z = 0 := by
  have : IsEmpty {x // (X.h x).z = z} :=
    ⟨fun x => by have := (X.h x.val).live; rw [x.property,h] at this; cases this⟩
  exact Nat.card_of_isEmpty

lemma keep_exists (f : Frame Γ Δ Ω i j A) (b : Blank X i) : ∃ Z : Annals Ω, Keeps X Z :=
  let ⟨Z,h⟩ := erase_total f b
  ⟨Z,h.2⟩

/-! ## A lone truth axiom -/

/-- The proof of ⊤ alone against ⊤, ⊥ by weakening. Both orientations keep
the weakened proof, and nothing else, in full LK and in LK*W. -/
theorem lone_truth_cut : ∃ (Γ Δ Ω : ASeq) (f : Frame Γ Δ Ω port port top)
    (X : Annals Γ) (Y : Annals Δ), Check X [port] [tt 0] ∧ Check Y [port,[0]] [gap bot,tt 0] ∧
      (∀ Z, Reduce f X Y Z ↔ Keeps Y Z) ∧ (∀ Z, Reduce f.swap Y X Z ↔ Keeps Y Z) ∧
      (cutClasses @Reduce f X Y).ncard = 1 ∧ (cutClasses @WeakReduce f X Y).ncard = 1 ∧
      (cutClasses @WeakReduce f.swap Y X).ncard = 1 := by
  obtain ⟨X,p⟩ := checked (zs:=[port]) (l:=[tt 0]) ⟨by decide,by simp,rfl⟩ (Sound.one 0)
  obtain ⟨Y,q⟩ := checked (zs:=[port,[0]]) (l:=[gap bot,tt 0]) ⟨by decide,by simp,rfl⟩
    ((Sound.one 0).gap bot)
  have k : Positions ([] ++ [[0]]) (([] : Rows) ++ [tt 0]) := ⟨by decide,by simp,rfl⟩
  obtain ⟨_,h,g⟩ := k.target
  have f := list_frame (A:=top) p.enum q.enum h p.view.1 q.view.1 g rfl rfl
  have live : ¬ Blank X port := fun b => by have := (View.blank p.view).mpr b; cases this
  have dead := falsehood_blank f.second Y
  have s : JoinOK X := p.images.graph
  have t : JoinOK Y := q.images.graph
  have u : UnitOK Y := (unitOK_plain t).mpr (plain_of_one (by
    have a := q.size
    have b := q.colours
    have e₁ : (ends [gap bot,tt 0]).card = 1 := by decide
    have e₂ : (wires [gap bot,tt 0]).card = 1 := by decide
    omega))
  have one (Z) : Reduce f X Y Z ↔ Keeps Y Z := by
    rw [erase_only f p.target q.target s t (.inr dead)]
    exact ⟨fun h => h.elim (fun h => (live h.1).elim) And.right,fun h => .inr ⟨dead,h⟩⟩
  have two (Z) : Reduce f.swap Y X Z ↔ Keeps Y Z :=
    erase_live f.swap q.target p.target t s dead live
  refine ⟨_,_,_,f,X,Y,p,q,one,two,one_class one (keep_exists f.swap dead),
    one_class (fun Z => ?_) (keep_exists f.swap dead),?_⟩
  · unfold WeakReduce
    simp only [one]
    exact weak_keeps u t
  · have w (Z) : WeakReduce f.swap Y X Z ↔ Keeps Y Z := by
      unfold WeakReduce
      simp only [two]
      exact weak_keeps u t
    have e : cutClasses @WeakReduce f.swap Y X = cutClasses @WeakReduce f X Y := by
      ext S
      refine exists_congr fun Z => and_congr_left fun _ => (w Z).trans ?_
      unfold WeakReduce
      simp only [one]
      exact (weak_keeps u t).symm
    rw [e]
    refine one_class (fun Z => ?_) (keep_exists f.swap dead)
    unfold WeakReduce
    simp only [one]
    exact weak_keeps u t

/-! ## Two blank ports -/

abbrev leftBlank : Rows := [gap top,pp 0,pn 0]
abbrev rightBlank : Rows := [gap bot,qp 0,qn 0]

/-- Two blank ports beside different literal pairs. Either premise may be
kept, and the two results are not isomorphic. -/
theorem two_blank_ports : ∃ (Γ Δ Ω : ASeq) (f : Frame Γ Δ Ω port port top)
    (X : Annals Γ) (Y : Annals Δ), WeakImage X ∧ WeakImage Y ∧
      (∀ Z, Reduce f X Y Z ↔ Keeps X Z ∨ Keeps Y Z) ∧
      (∀ Z, WeakReduce f X Y Z ↔ Keeps X Z ∨ Keeps Y Z) ∧
      (cutClasses @Reduce f X Y).ncard = 2 ∧ (cutClasses @WeakReduce f X Y).ncard = 2 := by
  obtain ⟨X,p⟩ := checked (zs:=[port,[0],[1]]) (l:=leftBlank) ⟨by decide,by simp,rfl⟩
    ((Sound.ax 0 0).gap top)
  obtain ⟨Y,q⟩ := checked (zs:=[port,[2],[3]]) (l:=rightBlank) ⟨by decide,by simp,rfl⟩
    ((Sound.ax 1 0).gap bot)
  have k : Positions ([[0],[1]] ++ [[2],[3]]) ([pp 0,pn 0] ++ [qp 0,qn 0]) :=
    ⟨by decide,by simp,rfl⟩
  obtain ⟨_,h,g⟩ := k.target
  have f := list_frame (A:=top) p.enum q.enum h p.view.1 q.view.1 g rfl rfl
  have a : Blank X port := (View.blank p.view).mp rfl
  have b : Blank Y port := (View.blank q.view).mp rfl
  have u := (p.unit (by decide)).2
  have v := (q.unit (by decide)).2
  have full (Z) := erase_both (Z:=Z) f p.target q.target p.images.graph q.images.graph a b
  have weak (Z) : WeakReduce f X Y Z ↔ Keeps X Z ∨ Keeps Y Z := by
    unfold WeakReduce
    simp only [full,or_and_right,exists_or]
    exact or_congr (weak_keeps u p.images.graph) (weak_keeps v q.images.graph)
  have apart (Z : Annals (board ([[0],[1]] ++ [[2],[3]]) (ctx ([pp 0,pn 0] ++ [qp 0,qn 0]))))
      (r : Keeps X Z) : ¬ Keeps Y Z := by
    intro s
    have c := keeps_hits r [0]
    rw [keeps_hits s [0],unhit rfl,view_hits p.view 1 rfl rfl] at c
    revert c; decide
  exact ⟨_,_,_,f,X,Y,p.images.weak.mpr u,q.images.weak.mpr v,full,weak,
    two_classes full (keep_exists f a) (keep_exists f.swap b) apart,
    two_classes weak (keep_exists f a) (keep_exists f.swap b) apart⟩

/-! ## The contracted ⊤ of G7d -/

/-- A live ⊤ port loses its proof, whatever its multiplicity. -/
theorem live_port (f : Frame Γ Δ Ω i j top) (a : Target Γ) (b : Target Δ) (hx : JoinOK X)
    (hy : JoinOK Y) (h : ¬ Blank X i) (Z : Annals Ω) : Reduce f X Y Z ↔ Keeps Y Z := by
  rw [erase_only f a b hx hy (.inr (falsehood_blank f.second Y))]
  exact ⟨fun k => k.elim (fun k => (h k.1).elim) And.right,
    fun k => .inr ⟨falsehood_blank f.second Y,k⟩⟩

/-- The very proof separating the two images in G7d, cut against any proof
with a ⊥ root. It lies outside LK*W, and the cut returns to the image of the
other premise. -/
theorem doubled_cut
    (f : Frame (PWS.LKStar.Units.Image.listTarget [top]) Δ Ω [0] j top) (b : Target Δ)
    (hy : JoinOK Y) (Z : Annals Ω) :
    Reduce f (PWS.LKStar.Units.Image.address PWS.LKStar.Units.Image.Examples.doubled) Y Z ↔
      Keeps Y Z :=
  live_port f ⟨PWS.LKStar.Units.Image.list_incomp _,
      PWS.LKStar.Units.Structural.Image.finite_list _⟩ b
    PWS.LKStar.Units.Image.Examples.doubled_tests.2.1 hy
    (fun h => h false rfl) Z

lemma doubled_sound : Sound [tt₂ 0 1] := by
  have h := (Sound.one 0).mix (Sound.one 1)
    (by simp [Multiset.disjoint_left,ends,live,Cell.val,bag])
  exact Sound.add h (.plus top _ _)

/-- A ⊤ port with two hits. The weakened proof is the only result, whatever
the legal multiplicity at the port. -/
theorem doubled_port : ∃ (Γ Δ Ω : ASeq) (f : Frame Γ Δ Ω port port top)
    (X : Annals Γ) (Y : Annals Δ), hits X port = 2 ∧ FullImage X ∧ ¬ WeakImage X ∧
      (∀ Z, Reduce f X Y Z ↔ Keeps Y Z) ∧ (cutClasses @Reduce f X Y).ncard = 1 ∧
      (cutClasses @WeakReduce f X Y).ncard = 1 := by
  obtain ⟨X,p⟩ := checked (zs:=[port]) (l:=[tt₂ 0 1]) ⟨by decide,by simp,rfl⟩ doubled_sound
  obtain ⟨Y,q⟩ := checked (zs:=[port,[2],[3]]) (l:=rightBlank) ⟨by decide,by simp,rfl⟩
    ((Sound.ax 1 0).gap bot)
  have k : Positions ([] ++ [[2],[3]]) (([] : Rows) ++ [qp 0,qn 0]) := ⟨by decide,by simp,rfl⟩
  obtain ⟨_,h,g⟩ := k.target
  have f := list_frame (A:=top) p.enum q.enum h p.view.1 q.view.1 g rfl rfl
  have live : ¬ Blank X port := fun b => by have := (View.blank p.view).mpr b; cases this
  have dead := falsehood_blank f.second Y
  have two : hits X port = 2 := (view_hits p.view 0 rfl rfl).trans (by decide)
  have one (Z) : Reduce f X Y Z ↔ Keeps Y Z := by
    rw [erase_only f p.target q.target p.images.graph q.images.graph (.inr dead)]
    exact ⟨fun h => h.elim (fun h => (live h.1).elim) And.right,fun h => .inr ⟨dead,h⟩⟩
  exact ⟨_,_,_,f,X,Y,two,p.images.full,
    fun w => absurd (truth_hits (p.images.weak.mp w) f.first) (by omega),one,
    one_class one (keep_exists f.swap dead),one_class (fun Z => by
      unfold WeakReduce
      simp only [one]
      exact weak_keeps (q.unit (by decide)).2 q.images.graph) (keep_exists f.swap dead)⟩

/-- The contracted ⊤ beside a blank port. Full LK can keep it with both
vertices. LK*W keeps the other premise or a single vertex. -/
theorem doubled_context : ∃ (Γ Δ Ω : ASeq) (f : Frame Γ Δ Ω port port top)
    (X : Annals Γ) (Y : Annals Δ) (Z Z' : Annals Ω), ¬ WeakImage X ∧ WeakImage Y ∧
      (∀ U, Reduce f X Y U ↔ Keeps X U ∨ Keeps Y U) ∧
      (cutClasses @Reduce f X Y).ncard = 2 ∧
      Reduce f X Y Z ∧ hits Z [0] = 2 ∧ ¬ WeakImage Z ∧
      WeakReduce f X Y Z' ∧ hits Z' [0] = 1 ∧ WeakImage Z' ∧
      (cutClasses @WeakReduce f X Y).ncard = 2 := by
  obtain ⟨X,p⟩ := checked (zs:=[port,[0]]) (l:=[gap top,tt₂ 0 1]) ⟨by decide,by simp,rfl⟩
    (doubled_sound.gap top)
  obtain ⟨Y,q⟩ := checked (zs:=[port,[2],[3]]) (l:=rightBlank) ⟨by decide,by simp,rfl⟩
    ((Sound.ax 1 0).gap bot)
  have k : Positions ([[0]] ++ [[2],[3]]) ([tt₂ 0 1] ++ [qp 0,qn 0]) :=
    ⟨by decide,by simp,rfl⟩
  obtain ⟨r,h,g⟩ := k.target
  have f := list_frame (A:=top) p.enum q.enum h p.view.1 q.view.1 g rfl rfl
  have a : Blank X port := (View.blank p.view).mp rfl
  have b : Blank Y port := (View.blank q.view).mp rfl
  have full (Z) := erase_both (Z:=Z) f p.target q.target p.images.graph q.images.graph a b
  have hx : hits X [0] = 2 := (view_hits p.view 1 rfl rfl).trans (by decide)
  have apart (Z : Annals (board ([[0]] ++ [[2],[3]]) (ctx ([tt₂ 0 1] ++ [qp 0,qn 0]))))
      (r : Keeps X Z) : ¬ Keeps Y Z := by
    intro s
    have c := keeps_hits r [0]
    rw [keeps_hits s [0],unhit rfl,hx] at c
    cases c
  obtain ⟨Z,keep⟩ := keep_exists f a
  have step : Reduce f X Y Z := (full Z).mpr (.inl keep)
  have hz : hits Z [0] = 2 := (keeps_hits keep [0]).trans hx
  obtain ⟨Z',c⟩ := PWS.LKStar.Units.Image.collapse_exists Z
  have jz : JoinOK Z := keep.joinOK.mpr p.images.graph
  have j : JoinOK Z' := c.joinOK.mpr jz
  have u : UnitOK Z' := (unitOK_plain j).mpr c.2
  have bad {Θ : ASeq} {W : Annals Θ} (t : Θ [0] = some top) (n : hits W [0] = 2) :
      ¬ UnitOK W := fun v => absurd (truth_hits v t) (by omega)
  have o : hits Z' [0] = 1 := le_antisymm (truth_hits u rfl) (collapse_live c (by omega))
  have v := (q.unit (by decide)).2
  obtain ⟨V,other⟩ := keep_exists f.swap b
  have reps (W) : Reduce f X Y W ↔ Z.toData.Iso W.toData ∨ V.toData.Iso W.toData :=
    (full W).trans (or_congr ⟨keep.iso,keep.map (iso_refl _)⟩ ⟨other.iso,other.map (iso_refl _)⟩)
  have pv := (unitOK_plain (other.joinOK.mpr q.images.graph)).mp (other.unitOK.mpr v)
  have differ : ¬ Z'.toData.Iso V.toData := by
    intro e
    have n := iso_hits e [0]
    rw [o,keeps_hits other [0],unhit rfl] at n
    cases n
  exact ⟨_,_,_,f,X,Y,Z,Z',fun w => bad rfl hx (p.images.weak.mp w),
    q.images.weak.mpr v,full,
    two_classes full ⟨Z,keep⟩ (keep_exists f.swap b) apart,step,hz,
    fun w => bad rfl hz ((images r jz).weak.mp w),⟨Z,step,c⟩,o,(images r j).weak.mpr u,
    two_results (weak_results reps c ((collapse_self pv).mpr (iso_refl _))) differ⟩

end Examples

end PWS.LKStar.Units.Structural.Compound
