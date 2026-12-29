import ProofsWithoutSyntax.LKStarUnitECompoundCopies
import ProofsWithoutSyntax.LKStarUnitECompoundWeak
import ProofsWithoutSyntax.LKStarUnitECutFree
import ProofsWithoutSyntax.LKStarUnitETreeDisplay
import ProofsWithoutSyntax.LKStarUnitEGentzenAgreement
import ProofsWithoutSyntax.LKStarCutGrid

/-! A literal cut with two hits copies a truth axiom beside the dual pair.
The copy leaves LK*W, so its own calculation drops one of the two vertices.
The two orientations of G8a remain distinct in the unit calculi. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Compound

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val)
open PWS.LKStar.Units.Structural.CutTree (hits view_hits)
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK pairs singles)
open PWS.LKStar.Units.Structural.Atomic (WeakImage FullImage)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open Cell

variable {Γ Δ Ω : ASeq} {zs ws : List Addr} {l m p q : Rows} {x y : Slot} {A : Formula}

namespace Examples

/-! ## A trial at an arbitrary cut formula -/

lemma list_frame (i : Enumerates Γ (port :: zs)) (j : Enumerates Δ (port :: ws))
    (e : Enumerates Ω (zs ++ ws)) (u : FitsAt Γ (port :: zs) (x :: l))
    (v : FitsAt Δ (port :: ws) (y :: m)) (g : FitsAt Ω (zs ++ ws) (l ++ m))
    (a : x.ty = A) (b : y.ty = A.dual) : Frame Γ Δ Ω port port A := by
  have c : Γ port = some A ∧ zs.map Γ = (ctx l).map some := by
    simpa only [FitsAt,List.map_cons,ctx_cons,a,List.cons.injEq] using u
  have d : Δ port = some A.dual ∧ ws.map Δ = (ctx m).map some := by
    simpa only [FitsAt,List.map_cons,ctx_cons,b,List.cons.injEq] using v
  rw [FitsAt,List.map_append,ctx_app,List.map_append,← c.2,← d.2] at g
  have h := List.append_inj g (by simp)
  have n := (List.nodup_append.mp e.1).2.2
  refine ⟨c.1,d.1,fun f k => List.map_inj_left.mp h.1 _ ((tail_enum i _).mpr ⟨f,k⟩),
    fun f k => List.map_inj_left.mp h.2 _ ((tail_enum j _).mpr ⟨f,k⟩),?_,?_⟩
  · intro z r t w k
    exact n z ((tail_enum i _).mpr ⟨r,t⟩) z ((tail_enum j _).mpr ⟨w,k⟩) rfl
  · intro z m
    exact (List.mem_append.mp ((e.2 _).mpr m)).imp (tail_enum i _).mp (tail_enum j _).mp

/-- Two checked inputs, one checked calculation and its frame. -/
structure Run (A : Formula) (zs ws : List Addr) (x y : Slot) (l m p q : Rows)
    (X : Annals Γ) (Y : Annals Δ) (Z : Annals Ω) : Prop where
  first : Check X (port :: zs) (x :: l)
  second : Check Y (port :: ws) (y :: m)
  result : Check Z (zs ++ ws) (p ++ q)
  step : ∃ f : Frame Γ Δ Ω port port A, Reduce f X Y Z

/-- Any calculation on rows is a cut of proofs over the listed roots. -/
theorem calculated (i : Positions (port :: zs) (x :: l)) (j : Positions (port :: ws) (y :: m))
    (k : Positions (zs ++ ws) (l ++ m)) (a : x.ty = A) (b : y.ty = A.dual)
    (s : Sound (x::l)) (t : Sound (y::m)) (r : Calculate forest x l y m p q) :
    ∃ (X : Annals (board (port :: zs) (ctx (x :: l))))
      (Y : Annals (board (port :: ws) (ctx (y :: m))))
      (Z : Annals (board (zs ++ ws) (ctx (l ++ m)))), Run A zs ws x y l m p q X Y Z := by
  obtain ⟨ai,e,u⟩ := i.target
  obtain ⟨bj,d,v⟩ := j.target
  obtain ⟨ck,h,g⟩ := k.target
  have f := list_frame e d h u v g a b
  obtain ⟨X,U,hx⟩ := realize ai.inc e u s
  obtain ⟨Y,V,hy⟩ := realize bj.inc d v t
  obtain ⟨hp,hq,w⟩ := calculate_safe r (by rw [a,b]) s t
  have eq : ctx (p ++ q) = ctx (l ++ m) := by rw [ctx_app,ctx_app,hp,hq]
  obtain ⟨Z,W,hz⟩ := realize ck.inc h (g.replace eq) w
  exact ⟨X,Y,Z,⟨ai,e,U,s,images ai hx⟩,⟨bj,d,V,t,images bj hy⟩,⟨ck,h,W,w,images ck hz⟩,f,
    (Gentzen.large_reduce f ai bj ck.inc hx hy).mp ⟨_,_,_,_,_,_,_,_,e,d,U,s,V,t,r,W⟩⟩

/-! ## Copying a singleton -/

abbrev tt (i : ℕ) : Slot := hit (truth i)
abbrev tt₂ (i j : ℕ) : Slot := hit ⟨top,Expansion.plus (.one i) (.one j)⟩

lemma copier_sound : Sound (two 0 0 1 :: [nn 0 1]) := by
  have l : Sound [pn 0,pp 0] := (Sound.ax 0 0).perm (.swap ..)
  have r : Sound [pn 1,pp 1] := (Sound.ax 0 1).perm (.swap ..)
  have t := l.tensor (l:=[pp 0]) (m:=[pp 1]) r
    (by simp [Multiset.disjoint_left,ends,live,Cell.val,bag,pp,pos])
  have u : Sound [pp 0,pp 1,nn 0 1] :=
    t.perm ((List.Perm.swap _ _ _).trans (.cons _ (.swap _ _ _)))
  exact u.add (.plus P _ _)

lemma singleton_sound : Sound (pn 2 :: [pp 2,tt 3]) := by
  have l : Sound [pn 2,pp 2] := (Sound.ax 0 2).perm (.swap ..)
  exact l.mix (Sound.one 3)
    (by simp [Multiset.disjoint_left,ends,live,Cell.val,bag,pp,pn,pos,neg])

lemma plug_copy (i : ℕ) :
    Sweep forest (run forest 0) P (pn 2) [pp 2,tt 3] [(pn i,false),(pp i,true)]
      [pn 2] [pp 2,tt 3] := by
  refine Sweep.perm ?_ (Sweep.plugL i rfl)
  exact ⟨[marked (pp i),rest (pn i) (pn 2)],_,.swap _ _ _,
    by simp [Fits,rest,marked,pp,pn,pos,neg,Cell.ty,atom],rfl,rfl,rfl,rfl⟩

/-- Both copies of the truth axiom are drawn at one root. -/
theorem copying_literal :
    Calculate forest (two 0 0 1) [nn 0 1] (pn 2) [pp 2,tt 3]
      [nn 4 5] [two 0 4 5,tt₂ 6 7] := by
  refine Round.left (by simp [Cell.val]) (by simp [Cell.val]) ⟨True.intro,?_⟩
  refine Sweep.split (.plus P _ _) (Sweep.perm ?_ (Sweep.tensor (a:=atom 0 true 0)
    (b:=atom 0 true 1) (w:=[(pp 0,true)]) (t:=[(pp 1,true)]) (l:=[]) (m:=[])
    (plug_copy 0) (plug_copy 1)
    ⟨[],[pp 4,tt 6],[],[pp 5,tt 7],Spin.join (atom 0 true 4) (atom 0 true 5) _ _,
      rfl,rfl,rfl,rfl,rfl,.cons (.plus P _ _) (.cons (.plus top _ _) .nil)⟩))
  exact ⟨[rest (nn 0 1) (nn 4 5),marked (pp 0),marked (pp 1)],_,
    (List.Perm.swap _ _ _).trans (.cons _ (.swap _ _ _)),
    by simp [Fits,rest,marked,pp,nn,pos,Cell.ty,Perm.andVal,atom],rfl,rfl,rfl,rfl⟩

abbrev cPlaces : List Addr := [[0]]
abbrev dPlaces : List Addr := [[1],[2]]

/-- One singleton has no twin. -/
lemma plain_of_one {X : Annals Γ} (h : singles X ≤ 1) : PWS.LKStar.Units.Image.Plain X := by
  intro x y t
  exact (Set.ncard_le_one (Set.toFinite _)).mp h x t.1 y t.symm.1

/-- A root ⊤ of a proof in the weak image carries at most one vertex. -/
lemma truth_hits {X : Annals Γ} {z : Addr} (u : UnitOK X) (h : Γ z = some top) :
    hits X z ≤ 1 := by
  have s : (PWS.LKStar.Image.hit (PWS.LKStar.Units.Image.row X.h z)).Subsingleton := u z top h
  have : Subsingleton {x // (X.h x).z = z} :=
    ⟨fun x y => Subtype.ext (s ⟨_,x.property,rfl⟩ ⟨_,y.property,rfl⟩)⟩
  unfold hits
  rcases isEmpty_or_nonempty {x // (X.h x).z = z} with e|⟨⟨x⟩⟩
  · rw [Nat.card_of_isEmpty]; exact Nat.zero_le _
  · rw [Nat.card_of_subsingleton x]

lemma collapse_live {X Z : Annals Γ} {z : Addr} (h : PWS.LKStar.Units.Image.Collapse X Z)
    (k : 0 < hits X z) : 0 < hits Z z := by
  obtain ⟨⟨e,t⟩,_⟩ := h
  have : Nonempty {x // (X.h x).z = z} := (Nat.card_pos_iff.mp k).1
  obtain ⟨x,m⟩ := this
  obtain ⟨u,a⟩ := t.reps x
  have s : (Z.h u).z = z := by
    rw [t.site u]
    rcases a with a|a
    · rw [← a]; exact m
    · rw [← a.2.1]; exact m
  exact Nat.card_pos_iff.mpr ⟨⟨u,s⟩,inferInstance⟩

/-- A literal cut of two LK*W proofs can leave LK*W. The right premise has a
truth axiom beside the dual pair, and the two hits on the left copy it. The
weak calculation of the same cut keeps one of the two vertices. -/
theorem copied_singleton : ∃ (Γ Δ Ω : ASeq) (f : Frame Γ Δ Ω port port P)
    (X : Annals Γ) (Y : Annals Δ) (Z Z' : Annals Ω) (z : Addr),
    WeakImage X ∧ WeakImage Y ∧ singles X = 0 ∧ singles Y = 1 ∧ Ω z = some top ∧
      Reduce f X Y Z ∧ FullImage Z ∧ hits Z z = 2 ∧ ¬ WeakImage Z ∧
      WeakReduce f X Y Z' ∧ WeakImage Z' ∧ hits Z' z = 1 := by
  obtain ⟨X,Y,Z,r⟩ := calculated (A:=P) (zs:=cPlaces) (ws:=dPlaces)
    ⟨by decide,by simp,rfl⟩ ⟨by decide,by simp,rfl⟩ ⟨by decide,by simp,rfl⟩ rfl rfl
    copier_sound singleton_sound copying_literal
  obtain ⟨f,step⟩ := r.step
  have x := r.first.unit (by simp [bag,ends,live,wires,Cell.val]; decide)
  have ye := r.second.size
  have yw := r.second.colours
  rw [PWS.LKStar.Units.Image.vertex_count] at ye
  have e₁ : (ends (pn 2 :: [pp 2,tt 3])).card = 3 := by decide
  have e₂ : (wires (pn 2 :: [pp 2,tt 3])).card = 2 := by decide
  rw [e₁] at ye
  rw [e₂] at yw
  have ys : singles Y = 1 := by omega
  have yu : UnitOK Y :=
    (PWS.LKStar.Units.Image.unitOK_plain r.second.images.graph).mpr (plain_of_one ys.le)
  have top' : board (cPlaces ++ dPlaces) (ctx ([nn 0 1] ++ [pp 2,tt 3])) [2] = some top := rfl
  have two' : hits Z [2] = 2 := (view_hits r.result.view 2 rfl rfl).trans (by decide)
  have nu : ¬ UnitOK Z := fun u => absurd (truth_hits u top') (by omega)
  obtain ⟨Z',c⟩ := PWS.LKStar.Units.Image.collapse_exists Z
  have w : WeakReduce f X Y Z' := ⟨Z,step,c⟩
  have j : JoinOK Z' := c.joinOK.mpr r.result.images.graph
  have u : UnitOK Z' := (PWS.LKStar.Units.Image.unitOK_plain j).mpr c.2
  have o : hits Z' [2] = 1 :=
    le_antisymm (truth_hits u top') (collapse_live c (by omega))
  exact ⟨_,_,_,f,X,Y,Z,Z',[2],r.first.images.weak.mpr x.2,r.second.images.weak.mpr yu,x.1,ys,
    top',step,r.result.images.full,two',fun h => nu (r.result.images.weak.mp h),w,
    (images r.result.target j).weak.mpr u,o⟩

end Examples

end PWS.LKStar.Units.Structural.Compound

namespace PWS.LKStar.Units.Structural.Atomic.Free

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Atomic.Grid (side goal frame ok out)

/-- The two orientations of the G8a square, read in the unit language. -/
abbrev outcome (s : Bool) :=
  compose (frame_iff.mpr (frame s)) (allowed_iff.mpr (ok s))

/-- Orientation matters in the unit calculi as well. -/
theorem orientations_distinct : ¬ (outcome false).toData.Iso (outcome true).toData := by
  intro h
  have a := (compose_free_iff (frame true) (ok true) (frame_iff.mpr (frame true))
    (allowed_iff.mpr (ok true)) (out true)).mpr (PWS.LKStar.Image.iso_refl _)
  exact PWS.LKStar.Atomic.Grid.orientations_distinct
    ((compose_free_iff (frame false) (ok false) (frame_iff.mpr (frame false))
      (allowed_iff.mpr (ok false)) (out true)).mp (PWS.LKStar.Image.iso_trans h a))

end PWS.LKStar.Units.Structural.Atomic.Free
