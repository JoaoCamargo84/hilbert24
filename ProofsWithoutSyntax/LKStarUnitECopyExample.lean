import ProofsWithoutSyntax.LKStarUnitENestedExample

/-! G7e. The exact number of results of a literal cut.

A literal cut has at most one result for each direction of replacement. If
one port has two hits and the other premise a residual truth axiom, then
full LK has two results. One of them has a second vertex over ⊤. LK*W
removes it, and the two results become the same. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Compound

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val)
open PWS.LKStar.Units.Structural.CutTree (hits view_hits iso_hits)
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK Collapse collapse_self unitOK_plain)
open PWS.LKStar.Units.Structural.Atomic (WeakImage FullImage)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open Cell

variable {Γ Δ Ω : ASeq} {zs ws : List Addr} {l m : Rows} {x y : Slot} {A : Formula}
  {X : Annals Γ} {Y : Annals Δ} {Z U V : Annals Ω} {i j : Addr} {a : ℕ} {s : Bool}

/-! ## One result for each direction -/

private lemma subsingleton_card {T : Type*} {S : Set T} (h : S.Subsingleton) :
    S.Finite ∧ S.ncard ≤ 1 := by
  rcases h.eq_empty_or_singleton with rfl|⟨x,rfl⟩ <;> simp

/-- At most two classes, in both calculi, on arbitrary Annals premises. -/
theorem literal_classes (f : Frame Γ Δ Ω i j (lit a s)) (X : Annals Γ) (Y : Annals Δ) :
    (cutClasses @Reduce f X Y).ncard ≤ 2 ∧ (cutClasses @WeakReduce f X Y).ncard ≤ 2 := by
  -- the direction determines the output, and then its collapse
  have two {P Q : Annals Ω → Prop} (p : ∀ Z W, P Z → P W → Z.toData.Iso W.toData)
      (q : ∀ Z W, Q Z → Q W → Z.toData.Iso W.toData) (T : Set (Set (Annals Ω)))
      (t : ∀ S ∈ T, ∃ Z, (P Z ∨ Q Z) ∧ S = {W | Z.toData.Iso W.toData}) : T.ncard ≤ 2 := by
    have one {R : Annals Ω → Prop} (r : ∀ Z W, R Z → R W → Z.toData.Iso W.toData) :
        {S : Set (Annals Ω) | ∃ Z, R Z ∧ S = {W | Z.toData.Iso W.toData}}.Subsingleton := by
      rintro _ ⟨Z,k,rfl⟩ _ ⟨W,n,rfl⟩
      exact class_congr (r W Z n k)
    obtain ⟨fp,cp⟩ := subsingleton_card (one p)
    obtain ⟨fq,cq⟩ := subsingleton_card (one q)
    refine (Set.ncard_le_ncard (fun S m => ?_) (fp.union fq)).trans
      ((Set.ncard_union_le _ _).trans (by omega))
    obtain ⟨Z,k|k,e⟩ := t S m
    · exact .inl ⟨Z,k,e⟩
    · exact .inr ⟨Z,k,e⟩
  constructor
  · refine two (P:=fun Z => ∃ k, (Atomic.compose (f.atom X Y) k).toData.Iso Z.toData)
      (Q:=fun Z => ∃ k, (Atomic.compose (f.atom X Y).swap k).toData.Iso Z.toData)
      ?_ ?_ _ ?_
    · rintro Z W ⟨_,p⟩ ⟨_,q⟩; exact iso_trans (iso_symm p) q
    · rintro Z W ⟨_,p⟩ ⟨_,q⟩; exact iso_trans (iso_symm p) q
    · rintro S ⟨Z,k,e⟩; exact ⟨Z,(atomic_agreement f).mp k,e⟩
  · refine two (P:=fun Z => ∃ k, Collapse (Atomic.compose (f.atom X Y) k) Z)
      (Q:=fun Z => ∃ k, Collapse (Atomic.compose (f.atom X Y).swap k) Z) ?_ ?_ _ ?_
    · rintro Z W ⟨_,p⟩ ⟨_,q⟩; exact p.unique q
    · rintro Z W ⟨_,p⟩ ⟨_,q⟩; exact p.unique q
    · rintro S ⟨Z,⟨U,k,c⟩,e⟩
      exact ⟨Z,((atomic_agreement f).mp k).imp
        (fun ⟨n,d⟩ => ⟨n,c.map (iso_symm d) (iso_refl _)⟩)
        (fun ⟨n,d⟩ => ⟨n,c.map (iso_symm d) (iso_refl _)⟩),e⟩

/-- Two different results are all results. -/
theorem literal_results {f : Frame Γ Δ Ω i j (lit a s)} (u : Reduce f X Y U)
    (v : Reduce f X Y V) (d : ¬ U.toData.Iso V.toData) (Z : Annals Ω) :
    Reduce f X Y Z ↔ U.toData.Iso Z.toData ∨ V.toData.Iso Z.toData := by
  constructor
  · intro z
    rcases (atomic_agreement f).mp u with ⟨p,u⟩|⟨p,u⟩ <;>
    rcases (atomic_agreement f).mp v with ⟨q,v⟩|⟨q,v⟩ <;>
    rcases (atomic_agreement f).mp z with ⟨r,z⟩|⟨r,z⟩
    all_goals first
      | exact absurd (iso_trans (iso_symm u) v) d
      | exact .inl (iso_trans (iso_symm u) z)
      | exact .inr (iso_trans (iso_symm v) z)
  · rintro (e|e)
    · exact u.map (iso_refl _) (iso_refl _) e
    · exact v.map (iso_refl _) (iso_refl _) e

/-! ## Wire names are immaterial -/

theorem View.rename (v : View X zs l) {f : ℕ → ℕ} (h : Function.Injective f) :
    View X zs (tag f l) := by
  obtain ⟨t,N,d,p⟩ := v
  refine ⟨?_,Wide.move f N,⟨?_,?_⟩,p.rename h⟩
  · exact t.trans (congrArg (List.map some) (ctx_tag f).symm)
  · have e := congrArg (List.map (Option.map (Perm.Val.rename f))) d.slots
    rw [List.map_map,List.map_map] at e
    refine e.trans ?_
    rw [tag,List.map_map]
    apply List.map_congr_left
    intro x _
    cases x <;> rfl
  · intro z n
    simp only [Wide.move,d.off z n,Option.map_none]

namespace Examples

/-! ## The copied singleton, with every result -/

/-- The other direction replaces the single hit on the right. The first
premise is used once and nothing is duplicated. -/
theorem copying_opposite :
    Calculate forest (two 0 0 1) [nn 0 1] (pn 2) [pp 2,tt 3]
      [nn 0 2] [two 0 0 2,tt 7] := by
  refine Round.right (by simp [Cell.val]) (by simp [Cell.val]) ⟨True.intro,?_⟩
  refine Sweep.mix (w:=[(pn 2,true),(pp 2,false)]) (t:=[(tt 3,false)]) (l:=[two 0 0 1])
    (m:=[tt 3]) (d:=[nn 0 1]) (e:=[gap (nn 0 1).ty]) ?_ (Sweep.one 3)
    ⟨rfl,.cons (.right _) .nil⟩
  refine Sweep.perm ?_ (Sweep.plugR 2 rfl)
  exact ⟨[rest (pp 2) (two 0 0 1),marked (pn 2)],_,.swap _ _ _,
    by simp [Fits,rest,marked,pp,pn,pos,neg,Cell.ty,atom],rfl,rfl,rfl,rfl⟩

private def names (n : ℕ) : ℕ :=
  if n = 0 then 4 else if n = 2 then 5 else if n = 7 then 6 else n + 10

private lemma names_inj : Function.Injective names := by
  intro a b h
  unfold names at h
  split_ifs at h <;> omega

abbrev kept₃ : Set ℕ := {4,5,6}

private lemma choice : Chooses kept₃ [nn 4 5,two 0 4 5,tt₂ 6 7] := by
  intro v m
  simp only [live,List.filterMap_cons,Cell.val,List.filterMap_nil,List.mem_cons,
    List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · refine ⟨?_,fun p h => by simp [panels,Perm.andVal,atom] at h⟩
    rintro i ⟨t,m,h⟩
    obtain rfl := Multiset.mem_singleton.mp
      (show t ∈ ({(Expansion.one 4,Expansion.one 5)} : Multiset _) from m)
    rcases h with h|h
    · obtain rfl := Multiset.mem_singleton.mp (show i ∈ ({4} : Multiset ℕ) from h)
      simp
    · obtain rfl := Multiset.mem_singleton.mp (show i ∈ ({5} : Multiset ℕ) from h)
      simp
  · refine ⟨fun i h => ?_,fun p h => by simp [panels] at h⟩
    have h : i ∈ ({4} + {5} : Multiset ℕ) := h
    simp only [Multiset.mem_add,Multiset.mem_singleton] at h
    rcases h with rfl|rfl <;> simp
  · refine ⟨fun i h => by simp [literals] at h,?_⟩
    intro p h
    obtain rfl : p = ({6} + {7} : Multiset ℕ) := h
    refine ⟨6,by simp,?_⟩
    rintro i ⟨m,k⟩
    simp only [Multiset.mem_add,Multiset.mem_singleton,Set.mem_insert_iff,
      Set.mem_singleton_iff] at m k
    omega

private lemma slice_lit (a : ℕ) (b : Bool) {i : ℕ} (h : i ∈ kept₃) :
    Slice kept₃ (hit (atom a b i)) (hit (atom a b i)) := by
  have k := Slice.lit (K:=kept₃) a b i
  rwa [ite_eq_left h] at k

private lemma sliced : Slices kept₃ [nn 4 5,two 0 4 5,tt₂ 6 7] [nn 4 5,two 0 4 5,tt 6] := by
  have four : (4:ℕ) ∈ kept₃ := by simp
  have five : (5:ℕ) ∈ kept₃ := by simp
  have six : Slice kept₃ (tt 6) (tt 6) := by
    have k := Slice.one (K:=kept₃) 6
    rwa [ite_eq_left (by simp)] at k
  have seven : Slice kept₃ (tt 7) (gap top) := by
    have k := Slice.one (K:=kept₃) 7
    rwa [ite_eq_right (by simp)] at k
  exact .cons (.tensor (slice_lit 0 true four) (slice_lit 0 true five))
    (.cons (.plus (.plus P _ _) (.plus P _ _) (slice_lit 0 false four) (slice_lit 0 false five))
    (.cons (.plus (.plus top _ _) (.right _) six seven) .nil))

/-- All results of the literal family. Full LK has two, with 6 and 5
vertices. The first has two vertices over the residual ⊤. LK*W merges them,
and this gives the second. So LK*W has one result. -/
theorem copied_counts : ∃ (Γ Δ Ω : ASeq) (f : Frame Γ Δ Ω port port P)
    (X : Annals Γ) (Y : Annals Δ) (U V : Annals Ω), WeakImage X ∧ WeakImage Y ∧
      hits X port = 2 ∧ Nat.card U.W = 6 ∧ Nat.card V.W = 5 ∧ Collapse U V ∧
      (∀ Z, Reduce f X Y Z ↔ U.toData.Iso Z.toData ∨ V.toData.Iso Z.toData) ∧
      (∀ Z, WeakReduce f X Y Z ↔ V.toData.Iso Z.toData) ∧
      (cutClasses @Reduce f X Y).ncard = 2 ∧ (cutClasses @WeakReduce f X Y).ncard = 1 := by
  obtain ⟨X,p⟩ := checked (zs:=port :: cPlaces) (l:=two 0 0 1 :: [nn 0 1])
    ⟨by decide,by simp,rfl⟩ copier_sound
  obtain ⟨Y,q⟩ := checked (zs:=port :: dPlaces) (l:=pn 2 :: [pp 2,tt 3])
    ⟨by decide,by simp,rfl⟩ singleton_sound
  have k : Positions (cPlaces ++ dPlaces) ([nn 0 1] ++ [pp 2,tt 3]) := ⟨by decide,by simp,rfl⟩
  obtain ⟨t,e,g⟩ := k.target
  have f := list_frame (A:=P) p.enum q.enum e p.view.1 q.view.1 g rfl rfl
  obtain ⟨U,u,ru⟩ := cut_rows p q f t e copying_literal
  obtain ⟨V,v,rv⟩ := cut_rows p q f t e copying_opposite
  have cu : Nat.card U.W = 6 := u.size.trans (by decide)
  have cv : Nat.card V.W = 5 := v.size.trans (by decide)
  have c : Collapse U V := (collapse_forest t.inc e u.view u.sound).mpr
    ⟨kept₃,_,choice,sliced,v.view.rename names_inj⟩
  have d : ¬ U.toData.Iso V.toData := by
    rintro ⟨m,_⟩
    have := Nat.card_congr m
    change Nat.card U.W = Nat.card V.W at this
    omega
  have full (Z) := literal_results ru rv d Z
  have pv := (collapse_self c.2).mpr (iso_refl V.toData)
  have weak (Z) : WeakReduce f X Y Z ↔ V.toData.Iso Z.toData :=
    (weak_results full c pv Z).trans (or_self_iff ..)
  have ux : UnitOK X := p.plain (by
    intro v m r h
    simp only [live,List.filterMap_cons,List.filterMap_nil,Cell.val,List.mem_cons,
      List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl <;> simp [panels,Perm.andVal,atom] at h)
  exact ⟨_,_,_,f,X,Y,U,V,p.images.weak.mpr ux,
    q.images.weak.mpr (q.plain (by simp [live,panels,Cell.val,atom,truth,pp,pn,Expansion.one])),
    (view_hits p.view 0 rfl rfl).trans (by decide),cu,cv,c,full,weak,
    two_results full d,one_result weak⟩

end Examples

end PWS.LKStar.Units.Structural.Compound
