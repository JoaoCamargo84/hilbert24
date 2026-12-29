import ProofsWithoutSyntax.LKStarG13ProcWeak
import ProofsWithoutSyntax.LKStarG13WholeExamples

/-!
# G13 I3: where early collection and G7e differ

* `twins_arise`: an isolated ⊤ in the context of a literal cut is copied by Hughes's rule. Hence
  without merging the images of LK* and LK*W are not kept (`Copied.not_kept`).
* `Copied.differs`: with Mix the results of early collection are not those of G7e, although both
  inputs use every formula.
* `Weakened.differs`: if both ⊤ and ⊥ are introduced by weakening, early collection keeps both inputs
  and G7e one of them. This needs no Mix, so the condition in `early_fair` and `early_weak` is needed.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.G13.Proc

set_option linter.concreteInstances false

open PWS.LKStar.Units PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Image (Site Annals target JoinOK UnitOK Plain unitOK_plain colour_single)
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)
open PWS.LKStar.Units.Structural.Compound (Frame Blank Reduce WeakReduce Rows realize live
  Sound FitsAt Target plain_rows)
open PWS.LKStar.Units.Structural.Compound.Cell
open PWS.LKStar.Units.Structural.Wide (Enumerates truth atom)
open PWS.LKStar.Units.Structural.G13.Dress
open PWS.LKStar.Units.Structural.G13.Whole (Fair Never Unused seqOf seqOf_live seqOf_target seqOf_enum
  view_unused fair_rows unused_covers worth_atom)
open PWS.LKStar.Hughes (Linking frame_facing raw raw_at Within)
open PWS.LKStar.Hughes.Linking
open PWS.LKStar.G13.Proc hiding Ends joins
open PWS.LKStar.Graph (litLabel)

variable {Γ Δ Ω : ASeq} {i j c z : Addr} {A : Formula} {X : Annals Γ} {Y : Annals Δ} {Z : Annals Ω}
  {r : Rule} {n : ℕ} {t : Bool}

/-! ## An isolated ⊤ is copied -/

lemma top_leaf {E : Set ℕ} (e : Γ z = some .top) :
    Hughes.Leaf (dressSeq E Γ) (home z,[]) (.pos 0) := by
  have e' : dressSeq E Γ (home z) = some (.lit 0 false) := by rw [dress_home,e]; rfl
  exact ⟨_,e',rfl⟩

/-- Two links at a root ⊤ are twins. -/
lemma twins_at {E : Set ℕ} {N : Linking (dressSeq E Ω)} (e : Ω z = some .top) {k l : N.ι}
    (a : N.loc (k,false) = (home z,[])) (b : N.loc (l,false) = (home z,[])) : Twin N k l := by
  have e' : dressSeq E Ω (home z) = some (.lit 0 false) := by rw [dress_home,e]; rfl
  have none {k : N.ι} (a : N.loc (k,false) = (home z,[])) (u : Token N.ι) :
      ¬ N.C.Adj (k,false) u := by
    intro h
    have := N.hom h
    rw [a] at this
    exact ((raw_at (l:=(home z,[])) e').mp this).2.elim
  refine ⟨?_,a.trans b.symm,fun u => iff_of_false (none a u) (none b u)⟩
  have l := N.leaf (k,false)
  rw [a] at l
  simpa [litLabel] using Hughes.leaf_unique l (top_leaf (E:=E) e)

/-- A link at a root ⊤ needs no answer. -/
lemma top_lifts {E : Set ℕ} {N : Linking (dressSeq E Γ)} (h : Bare N) (e : Γ z = some .top) {k : N.ι}
    (a : N.loc (k,false) = (home z,[])) : N.Lifts {k} := by
  have e' : dressSeq E Γ (home z) = some (.lit 0 false) := by rw [dress_home,e]; rfl
  have n : N.name k = 0 := by
    have l := N.leaf (k,false)
    rw [a] at l
    simpa [litLabel] using Hughes.leaf_unique l (top_leaf (E:=E) e)
  rintro ⟨_,b⟩ rfl y r
  cases b with
  | false =>
    rw [a] at r
    exact ((raw_at (l:=(home z,[])) e').mp r).2.elim
  | true =>
    obtain ⟨w,o,_⟩ := adj_homes r
    exact ((kept_true h _).mp ⟨w,o⟩ n).elim

/-- **An isolated ⊤ beside a used cut formula is copied**, so the result has twins. -/
theorem twins_arise (f : Frame Γ Δ Ω i j (.lit n t)) (ux : Uses X i) (uy : Uses Y j)
    (e : Γ z = some .top) (off : z ≠ i) (v : X.W) (m : (X.h v).z = z)
    (h : Eliminate true r false f X Y Z) : ¬ Plain Z := by
  obtain ⟨P,p⟩ := flat (E:={0}) X rfl
  obtain ⟨Q,q⟩ := flat (E:={1}) Y rfl
  have g : LKStar.Compound.Frame (dressSeq {0} Γ) (dressSeq {1} Δ) (dressSeq {0,1} Ω) (home i)
    (home j) (.lit (n+1) t) := frame f
  obtain ⟨W,w,k⟩ := (eliminate_flat p q f rfl g).mp h
  obtain ⟨c,clear,_⟩ := id k
  have uses {E : Set ℕ} {Θ : ASeq} {T : Annals Θ} {S : LKStar.Image.Annals (dressSeq E Θ)}
      (w : Worn (Hughes.ofAnnals S) T) (i : Addr) (u : Uses T i) : Hughes.Meets S (home i) :=
    (meets_iff w).mpr fun b => let ⟨v,m⟩ := u; b v m
  have hP := uses p i ux
  have hQ := uses q j uy
  have eΩ : Ω z = some .top := (f.left off (by rw [e]; simp)).trans e
  -- the link of ⊤
  obtain ⟨s,ls⟩ : ∃ s, (Hughes.ofAnnals P).loc (s,false) = (home z,[]) := by
    obtain ⟨w⟩ := p
    have l := w.loc (w.e.symm v)
    rw [w.e.apply_symm_apply] at l
    have site : spot (X.h v) = (home z,[]) := by
      generalize X.h v = q at m ⊢
      obtain ⟨z',A,live,x⟩ := q
      obtain rfl : z' = z := m
      cases Option.some.inj (live.symm.trans e)
      rfl
    rw [site] at l
    cases b : (w.e.symm v).1.2 with
    | false => exact ⟨(w.e.symm v).1.1,by rw [← l,← b]⟩
    | true =>
      refine (w.bare (w.e.symm v).1 z (by rw [l]) ?_).elim
      have a := (Hughes.ofAnnals P).leaf (w.e.symm v).1
      rw [l] at a
      have := Hughes.leaf_unique a (top_leaf (E:={0}) e)
      simp [litLabel,b] at this
  have away (b : Bool) : ((Hughes.ofAnnals P).loc (s,b)).1 ≠ home i := by
    intro o
    have k := (Hughes.ofAnnals P).over_literal g.first o
    have a := (Hughes.ofAnnals P).leaf (s,false)
    rw [ls] at a
    have z0 : (Hughes.ofAnnals P).name s = 0 := by
      simpa [litLabel] using Hughes.leaf_unique a (top_leaf (E:={0}) e)
    have := k.1
    change (Hughes.ofAnnals P).name s = _ at this
    omega
  have hub (w : Within (dressSeq {0} Γ) (dressSeq {0,1} Ω) (home i)) :
      (⟨s,away⟩ : ((Hughes.ofAnnals P).rest (home i) w).ι) ∈
        ((Hughes.ofAnnals P).rest (home i) w).hub := by
    refine ⟨{⟨s,away⟩},rest_lifts.mpr ?_,rfl⟩
    exact (iff_of_eq (congrArg (Hughes.ofAnnals P).Lifts Set.image_singleton)).mpr
      (top_lifts p.bare e ls)
  -- two links of the result over it
  have two : ∃ a b, a ≠ b ∧ (Hughes.ofAnnals W).loc (a,false) = (home z,[]) ∧
      (Hughes.ofAnnals W).loc (b,false) = (home z,[]) := by
    rcases (Hughes.both_hit hP hQ clear).mp k.any with ⟨φ,_,l⟩|⟨φ,_,l⟩
    · obtain ⟨a,_,oa⟩ := (Hughes.ofAnnals_reaches P (home i)).mpr hP
      have hit : a.1 ∈ (Hughes.ofAnnals P).hits (home i) t := by
        have := ((Hughes.ofAnnals P).over_literal g.first oa).2
        change ((Hughes.ofAnnals P).loc (a.1,t)).1 = _
        rw [← this]; exact oa
      let k₁ : (Hughes.Linking.first (Hughes.ofAnnals P) (Hughes.ofAnnals Q) (frame_facing g)).ι :=
        .inl (.inl ⟨s,away t⟩)
      let k₂ : (Hughes.Linking.first (Hughes.ofAnnals P) (Hughes.ofAnnals Q) (frame_facing g)).ι :=
        .inr (.inl (⟨a.1,hit⟩,⟨⟨s,away⟩,hub _⟩))
      have ne : k₁ ≠ k₂ := Sum.inl_ne_inr
      exact ⟨φ k₁,φ k₂,fun q => ne (φ.injective q),(l (k₁,false)).trans ls,
        (l (k₂,false)).trans ls⟩
    · obtain ⟨a,_,oa⟩ := (Hughes.ofAnnals_reaches Q (home j)).mpr hQ
      have hit : a.1 ∈ (Hughes.ofAnnals Q).hits (home j) (!t) := by
        have := ((Hughes.ofAnnals Q).over_literal g.second oa).2
        change ((Hughes.ofAnnals Q).loc (a.1,!t)).1 = _
        rw [← this]; exact oa
      let k₁ : (Hughes.Linking.first (Hughes.ofAnnals Q) (Hughes.ofAnnals P) (frame_facing g).swap).ι :=
        .inl (.inr (⟨a.1,hit⟩,s))
      let k₂ : (Hughes.Linking.first (Hughes.ofAnnals Q) (Hughes.ofAnnals P) (frame_facing g).swap).ι :=
        .inr (.inr ⟨⟨s,away⟩,hub _⟩)
      have ne : k₁ ≠ k₂ := Sum.inl_ne_inr
      refine ⟨φ k₁,φ k₂,fun q => ne (φ.injective q),(l (k₁,false)).trans ?_,
        (l (k₂,false)).trans ls⟩
      exact (congrArg (Sum.elim (Hughes.ofAnnals Q).loc fun q : _ × Token _ =>
        (Hughes.ofAnnals P).loc q.2) (Hughes.Linking.origin_kept (X:=Hughes.ofAnnals Q)
          (Y:=Hughes.ofAnnals P) (S:=(Hughes.ofAnnals Q).hits (home j) (!t)) ⟨a.1,hit⟩
          (v:=(s,false)) (away false))).trans ls
  obtain ⟨a,b,ne,la,lb⟩ := two
  exact fun plain => ne (plain_links w plain (twins_at eΩ la lb))

abbrev P : Formula := .lit 0 false
abbrev P' : Formula := .lit 0 true
abbrev Q : Formula := .lit 1 false
abbrev Q' : Formula := .lit 1 true

/-! ## Both images need merging -/

/-- An isolated ⊤ outside the cut formula is a proof on its own. -/
lemma spare_top {X : Annals Γ} (e : Γ z = some .top) (ne : z ≠ i) (u : ∃ v, (X.h v).z = z) : Spare X i := by
  obtain ⟨v,m⟩ := u
  have at_top (a : Site Γ) (h : a.z = z) : a.label = .one ∧ ∀ b, ¬ (target Γ).Adj a b := by
    obtain ⟨y,B,k,w⟩ := a
    obtain rfl : y = z := h
    obtain rfl := Option.some.inj (k.symm.trans e)
    refine ⟨rfl,fun b n => ?_⟩
    cases n with | here _ q => exact q
  refine ⟨{v | (X.h v).z = z},⟨v,m⟩,?_,?_,?_⟩
  · intro v m w r
    have := colour_single X (at_top _ m).1 r
    subst this
    exact m
  · intro v m h
    exact ne (Eq.trans (Eq.symm m) h)
  · intro v m a h
    exact ((at_top _ m).2 a h).elim

namespace Copied

abbrev first : ASeq := seqOf [([0],P),([1],.top),([2],P')]
abbrev second : ASeq := seqOf [([0],P'),([3],P)]
abbrev after : ASeq := seqOf [([1],.top),([2],P'),([3],P)]

lemma frame : Frame first second after [0] [0] P where
  first := by decide +kernel
  second := by decide +kernel
  left {z} n k := by
    have m := seqOf_live.mp k
    simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl <;> first | exact (n rfl).elim | decide +kernel
  right {z} n k := by
    have m := seqOf_live.mp k
    simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl <;> first | exact (n rfl).elim | decide +kernel
  apart {z} n k n' k' := by
    have m := seqOf_live.mp k
    have m' := seqOf_live.mp k'
    simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at m m'
    rcases m with rfl|rfl|rfl <;> simp at m' n
  cover {z} k := by
    have m := seqOf_live.mp k
    simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
    · exact .inl ⟨by decide,by decide +kernel⟩
    · exact .inl ⟨by decide,by decide +kernel⟩
    · exact .inr ⟨by decide,by decide +kernel⟩

lemma first_target : Target first := seqOf_target (by decide)
lemma second_target : Target second := seqOf_target (by decide)

/-- **Without merging Hughes's procedure leaves the images of LK* and LK*W.** The inputs are proofs of
LK* that use every formula, with one Mix. All results of early collection have twins. -/
theorem not_kept : ∃ (X : Annals first) (Y : Annals second),
    (JoinOK X ∧ UnitOK X ∧ Unused Never X) ∧ (JoinOK Y ∧ UnitOK Y ∧ Unused Never Y ∧ Fair Y) ∧
    ∀ r, (∃ Z, Eliminate true r false frame X Y Z) ∧
      ∀ Z, Eliminate true r false frame X Y Z → JoinOK Z ∧ ¬ UnitOK Z := by
  let l : Rows := [hit (atom 0 false 1),hit (truth 0),hit (atom 0 true 1)]
  let m : Rows := [hit (atom 0 true 0),hit (atom 0 false 0)]
  have sl : Sound l := (((Sound.one 0).mix (Sound.ax 0 1) (by
    simp [Multiset.disjoint_left,Compound.ends,Wide.bag,live,Compound.Cell.val])).perm (.swap _ _ _))
  have sm : Sound m := (Sound.ax 0 0).perm (.swap _ _ _)
  have ex : Enumerates first [[0],[1],[2]] := seqOf_enum (by decide)
  have ey : Enumerates second [[0],[3]] := seqOf_enum (by decide)
  obtain ⟨X,vx,jx⟩ := realize first_target.inc ex (l:=l) (by unfold FitsAt; rfl) sl
  obtain ⟨Y,vy,jy⟩ := realize second_target.inc ey (l:=m) (by unfold FitsAt; rfl) sm
  have px : Image.Plain X := plain_rows first_target.inc ex vx sl (by
    intro a ha p hp
    change a ∈ [atom 0 false 1,truth 0,atom 0 true 1] at ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl
    · exact hp.elim
    · obtain rfl : p = {0} := hp
      simp
    · exact hp.elim)
  have py : Image.Plain Y := plain_rows second_target.inc ey vy sm (by
    intro a ha p hp
    change a ∈ [atom 0 true 0,atom 0 false 0] at ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl
    · exact hp.elim
    · exact hp.elim)
  have ux : Unused Never X := (view_unused vx first_target.inc ex sl).mpr (by
    simp only [l,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨trivial,trivial,trivial⟩)
  have uy : Unused Never Y := (view_unused vy second_target.inc ey sm).mpr (by
    simp only [m,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨trivial,trivial⟩)
  have fy : Fair Y := (fair_rows vy second_target.inc ey sm).mpr (by
    simp [m,worth_atom])
  refine ⟨X,Y,⟨jx,(unitOK_plain jx).mpr px,ux⟩,⟨jy,(unitOK_plain jy).mpr py,uy,fy⟩,fun r => ⟨?_,?_⟩⟩
  · refine total true r false frame ?_ X Y
    exact (List.finite_toSet _).subset fun _ => seqOf_live.mp
  · intro Z h
    have jz := keeps_full jx jy h
    obtain ⟨v,m⟩ := unused_covers ux [1] (by decide +kernel)
    exact ⟨jz,fun u => twins_arise frame (unused_covers ux [0] (by decide +kernel))
      (unused_covers uy [0] (by decide +kernel)) (z:=[1]) (by decide +kernel) (by decide) v m h
      ((unitOK_plain jz).mp u)⟩

/-- **With Mix the two procedures differ at a literal cut**, although both inputs are proofs of LK* that
use every formula. The isolated ⊤ is a proof on its own beside the cut formula. -/
theorem differs : ∃ (X : Annals first) (Y : Annals second),
    (JoinOK X ∧ UnitOK X ∧ Unused Never X) ∧ (JoinOK Y ∧ UnitOK Y ∧ Unused Never Y ∧ Fair Y) ∧
    ∀ r, ¬ ∀ Z, Eliminate true r false frame X Y Z ↔ Reduce frame X Y Z := by
  obtain ⟨X,Y,hx,hy,-⟩ := not_kept
  have atomic : ∃ x s, dress P = .lit x s := ⟨1,false,rfl⟩
  have fin : Structural.Image.FiniteRoots after := (seqOf_target (by decide)).fin
  have ux : Uses X [0] := unused_covers hx.2.2 [0] (by decide +kernel)
  refine ⟨X,Y,hx,hy,fun r same => ?_⟩
  exact ((early_agreement frame atomic fin X Y (r:=r)).mp same).2.1 ux
    (spare_top (z:=[1]) (by decide +kernel) (by decide) (unused_covers hx.2.2 [1] (by decide +kernel)))

end Copied

/-! ## An input must use its cut formula -/

namespace Weakened

/-- The frame of `Whole.Mixed`: ⊢ ⊤, p, ¬p against ⊢ ⊥, q, ¬q. -/
abbrev first : ASeq := Whole.Mixed.first
abbrev second : ASeq := Whole.Mixed.second
abbrev after : ASeq := Whole.Mixed.after

/-- **If ⊤ and ⊥ are both introduced by weakening, early collection does not give the results of
G7e**, with or without merging. The inputs have no Mix. -/
theorem differs : ∃ (X : Annals first) (Y : Annals second),
    (JoinOK X ∧ UnitOK X ∧ Fair X) ∧ (JoinOK Y ∧ UnitOK Y ∧ Fair Y) ∧
    ∀ r, (¬ ∀ Z, Eliminate true r false Whole.Mixed.frame X Y Z ↔ Reduce Whole.Mixed.frame X Y Z) ∧
      ¬ ∀ Z, Eliminate true r true Whole.Mixed.frame X Y Z ↔
        WeakReduce Whole.Mixed.frame X Y Z := by
  let l : Rows := [gap .top,hit (atom 0 false 0),hit (atom 0 true 0)]
  let m : Rows := [gap .bot,hit (atom 1 false 0),hit (atom 1 true 0)]
  have sl : Sound l := (Sound.ax 0 0).gap .top
  have sm : Sound m := (Sound.ax 1 0).gap .bot
  have ex : Enumerates first [[0],[1],[2]] := seqOf_enum (by decide)
  have ey : Enumerates second [[0],[3],[4]] := seqOf_enum (by decide)
  have tx := Whole.Mixed.first_target
  have ty := Whole.Mixed.second_target
  have tz := Whole.Mixed.after_target
  obtain ⟨X,vx,jx⟩ := realize tx.inc ex (l:=l) (by unfold FitsAt; rfl) sl
  obtain ⟨Y,vy,jy⟩ := realize ty.inc ey (l:=m) (by unfold FitsAt; rfl) sm
  have px : Image.Plain X := plain_rows tx.inc ex vx sl (by
    intro a ha p hp
    change a ∈ [atom 0 false 0,atom 0 true 0] at ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl
    · exact hp.elim
    · exact hp.elim)
  have py : Image.Plain Y := plain_rows ty.inc ey vy sm (by
    intro a ha p hp
    change a ∈ [atom 1 false 0,atom 1 true 0] at ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl
    · exact hp.elim
    · exact hp.elim)
  have fx : Fair X := (fair_rows vx tx.inc ex sl).mpr (by simp [l,worth_atom])
  have fy : Fair Y := (fair_rows vy ty.inc ey sm).mpr (by simp [m,worth_atom])
  have nx : ¬ Uses X [0] := fun ⟨v,m⟩ => (Compound.View.blank vx).mp rfl v m
  have ny : ¬ Uses Y [0] := fun ⟨v,m⟩ => (Compound.View.blank vy).mp rfl v m
  have ux := (unitOK_plain jx).mpr px
  have uy := (unitOK_plain jy).mpr py
  have atomic : ∃ x s, dress .top = .lit x s := ⟨0,false,rfl⟩
  refine ⟨X,Y,⟨jx,ux,fx⟩,⟨jy,uy,fy⟩,fun r => ⟨fun same => ?_,fun same => ?_⟩⟩
  · exact ((early_fair Whole.Mixed.frame atomic tz.fin tx.inc ty.inc jx jy fx fy).mp same).elim nx ny
  · exact ((early_weak Whole.Mixed.frame atomic tz.fin tx.inc ty.inc jx jy fx fy ux uy).mp
      same).elim nx ny

end Weakened

end PWS.LKStar.Units.Structural.G13.Proc
