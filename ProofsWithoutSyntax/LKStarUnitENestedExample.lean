import ProofsWithoutSyntax.LKStarUnitECompoundHollow
import ProofsWithoutSyntax.LKStarUnitEConstantExample
import ProofsWithoutSyntax.LKStarUnitETreeChain

/-! G7e. Cuts on ⊤ ∧ p against ⊥ ∨ ¬p.

Only the default at ⊥ is derivable, so a live port on the right hits ¬p.
With nothing else in the premises there is one outcome. An axiom mixed
into the left premise can be erased with ⊤ or kept. A contracted ⊤ ∧ p
copies the whole right premise, a truth axiom included. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Compound

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val)
open PWS.LKStar.Units.Structural.CutTree (hits view_hits iso_hits At lit_label' linear_hits
  linear_tensor linear_default blank_hits)
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK Plain pairs singles Collapse collapse_self
  collapse_exists unitOK_plain)
open PWS.LKStar.Units.Structural.Atomic (WeakImage FullImage)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open Cell

variable {Γ Δ Ω : ASeq} {zs ws : List Addr} {l m p q : Rows} {x y : Slot} {A : Formula}
  {X : Annals Γ} {Y : Annals Δ} {Z : Annals Ω} {z w : Addr}

/-- The two roots of a dual pair, from bounds on their vertices. -/
theorem _root_.PWS.LKStar.Units.Structural.CutTree.At.of_bounds {a : ℕ}
    (e : Ω z = some (lit a true)) (g : Ω w = some (lit a false))
    (only : ∀ u, (Z.h u).z = z ∨ (Z.h u).z = w) (s : hits Z z ≤ 1) (t : hits Z w ≤ 1) :
    At Z z w := by
  have pos (x : Addr) : (∃ u, (Z.h u).z = x) → 0 < hits Z x := fun ⟨u,m⟩ =>
    Nat.card_pos_iff.mpr ⟨⟨u,m⟩,inferInstance⟩
  have pair (u) : ∃ v, PWS.DualLits (Z.h u).label (Z.h v).label := by
    rcases Z.axiomatic u with ⟨v,c,o⟩|⟨v,w,_,c,d⟩
    · have : u ∈ PWS.colourClass Z.colouring u := Z.colouring.refl u
      rw [c] at this
      obtain rfl : u = v := this
      rcases only u with m|m
      · rw [lit_label' e m] at o; cases o
      · rw [lit_label' g m] at o; cases o
    · have : u ∈ PWS.colourClass Z.colouring u := Z.colouring.refl u
      rw [c] at this
      rcases this with rfl|m
      · exact ⟨w,d⟩
      · obtain rfl : u = w := m
        exact ⟨v,d.symm⟩
  have both : (∃ u, (Z.h u).z = z) ∧ ∃ u, (Z.h u).z = w := by
    obtain ⟨u⟩ := Z.isCograph.1
    obtain ⟨v,d⟩ := pair u
    rcases only u with m|m <;> rcases only v with o|o
    · rw [lit_label' e m,lit_label' e o] at d
      obtain ⟨_,⟨x,y⟩|⟨x,y⟩⟩ := d <;> simp at x y
    · exact ⟨⟨u,m⟩,v,o⟩
    · exact ⟨⟨v,o⟩,u,m⟩
    · rw [lit_label' g m,lit_label' g o] at d
      obtain ⟨_,⟨x,y⟩|⟨x,y⟩⟩ := d <;> simp at x y
  exact ⟨by have := pos _ both.1; omega,by have := pos _ both.2; omega,only⟩

/-- A cut formula ⊤ ∧ A is live exactly when A is, and so is ⊥ ∨ B. -/
theorem guard_hollow (A B : Formula) :
    (Hollow (conj top A) ↔ Hollow A) ∧ (Hollow (disj bot B) ↔ Hollow B) := by
  simp [Hollow]

namespace Examples

/-- Any calculation on the rows of two checked proofs is one of their cuts. -/
theorem cut_rows (a : Check X (port :: zs) (x :: l)) (b : Check Y (port :: ws) (y :: m))
    (f : Frame Γ Δ Ω port port A) (t : Target Ω) (e : Enumerates Ω (zs ++ ws))
    (r : Calculate forest x l y m p q) :
    ∃ Z : Annals Ω, Check Z (zs ++ ws) (p ++ q) ∧ Reduce f X Y Z := by
  obtain ⟨ha,hl⟩ := f.tail a.enum a.view.1
  obtain ⟨hb,hm⟩ := f.swap.tail b.enum b.view.1
  obtain ⟨hp,hq,w⟩ := calculate_safe r (by rw [ha,hb]) a.sound b.sound
  have u : FitsAt Ω (zs ++ ws) (p ++ q) := by
    rw [FitsAt,List.map_append,ctx_app,List.map_append,hp,hq]
    exact congrArg₂ (· ++ ·) hl hm
  obtain ⟨Z,v,hz⟩ := realize t.inc e u w
  exact ⟨Z,⟨t,e,v,w,images t hz⟩,(Gentzen.large_reduce f a.target b.target t.inc a.images.graph
    b.images.graph).mp ⟨_,_,_,_,_,_,_,_,a.enum,b.enum,a.view,a.sound,b.view,b.sound,r,v⟩⟩

lemma Check.plain (a : Check X zs l)
    (h : ∀ a ∈ live l, ∀ p ∈ panels a.1 a.2, Multiset.card p ≤ 1) : UnitOK X :=
  (unitOK_plain a.images.graph).mpr (plain_rows a.target.inc a.enum a.view a.sound h)

lemma weak_step (f : Frame Γ Δ Ω port port A) (r : Reduce f X Y Z) (u : UnitOK Z)
    (j : JoinOK Z) : WeakReduce f X Y Z :=
  ⟨Z,r,(collapse_self ((unitOK_plain j).mp u)).mpr (iso_refl _)⟩

/-! ## One outcome -/

abbrev guard (i j : ℕ) : Slot := hit (Perm.andVal (truth i) (atom 0 false j))
abbrev default (i : ℕ) : Slot := par (gap bot) (pn i)

lemma pn_sound (i : ℕ) : Sound [pn i,pp i] := (Sound.ax 0 i).perm (.swap ..)

lemma guard_panels {i j : ℕ} {p : Multiset ℕ}
    (h : p ∈ panels _ (Perm.andVal (truth i) (atom 0 false j)).2) : Multiset.card p ≤ 1 := by
  obtain ⟨w,m,h⟩ := h
  obtain rfl := Multiset.mem_singleton.mp m
  rcases h with h|h
  · obtain rfl : p = {i} := h
    exact le_rfl
  · exact h.elim

lemma guard_sound (i j : ℕ) (h : i ≠ j) : Sound [guard i j,pn j] :=
  (Sound.one i).tensor (l:=[]) (m:=[pn j]) (Sound.ax 0 j)
    (by simp [Multiset.disjoint_left,ends,live,Cell.val,bag,pn,neg,h])

lemma default_sound : Sound [default 0,pp 0] := Sound.closePar ((pn_sound 0).gap bot)

/-- The cut of ⊤ ∧ p, ¬p against ⊥ ∨ ¬p, p has one class in each calculus,
the dual pair on ¬p, p. Both ports are live. -/
theorem guarded_cut : ∃ (Γ Δ Ω : ASeq) (f : Frame Γ Δ Ω port port (conj top P))
    (X : Annals Γ) (Y : Annals Δ), WeakImage X ∧ WeakImage Y ∧
      hits X port = 2 ∧ hits Y port = 1 ∧ (∀ y, (Y.h y).z = port → ∃ s, (Y.h y).path = true :: s) ∧
      (∀ Z, Reduce f X Y Z ↔ At Z [0] [1]) ∧ (∀ Z, WeakReduce f X Y Z ↔ At Z [0] [1]) ∧
      (cutClasses @Reduce f X Y).ncard = 1 ∧ (cutClasses @WeakReduce f X Y).ncard = 1 := by
  obtain ⟨X,a⟩ := checked (zs:=[port,[0]]) (l:=[guard 1 2,pn 2]) ⟨by decide,by simp,rfl⟩
    (guard_sound 1 2 (by decide))
  obtain ⟨Y,b⟩ := checked (zs:=[port,[1]]) (l:=[default 0,pp 0]) ⟨by decide,by simp,rfl⟩
    default_sound
  have k : Positions ([[0]] ++ [[1]]) ([pn 2] ++ [pp 0]) := ⟨by decide,by simp,rfl⟩
  obtain ⟨t,e,g⟩ := k.target
  have f := list_frame (A:=conj top P) a.enum b.enum e a.view.1 b.view.1 g rfl rfl
  have xp : hits X port = 2 := (view_hits a.view 0 rfl rfl).trans (by decide)
  have xn : hits X [0] = 1 := (view_hits a.view 1 rfl rfl).trans (by decide)
  have yp : hits Y port = 1 := (view_hits b.view 0 rfl rfl).trans (by decide)
  have yn : hits Y [1] = 1 := (view_hits b.view 1 rfl rfl).trans (by decide)
  have neg : board ([[0]] ++ [[1]]) (ctx ([pn 2] ++ [pp 0])) [0] = some (lit 0 true) := rfl
  have pos : board ([[0]] ++ [[1]]) (ctx ([pn 2] ++ [pp 0])) [1] = some (lit 0 false) := rfl
  have here (Z) (r : Reduce f X Y Z) : At Z [0] [1] := by
    obtain ⟨hl,hr⟩ := linear_hits f (by decide) (linear_tensor f.first xp.le)
      (linear_default f.second yp.le) r
    refine .of_bounds neg pos (fun u => ?_)
      ((hl [0] (by decide) ((a.enum.2 _).mp (by simp))).trans xn.le)
      ((hr [1] (by decide) ((b.enum.2 _).mp (by simp))).trans yn.le)
    have m := (e.2 (Z.h u).z).mpr (by rw [(Z.h u).live]; simp)
    simpa using m
  have full (Z) : Reduce f X Y Z ↔ At Z [0] [1] := by
    refine ⟨here Z,fun h => ?_⟩
    obtain ⟨U,r⟩ := reduce_total f a.target b.target t.inc a.images.graph b.images.graph
    exact full_lawful.map r (iso_refl _) (iso_refl _) ((here U r).iso neg pos h)
  have weak (Z) : WeakReduce f X Y Z ↔ At Z [0] [1] := by
    constructor
    · rintro ⟨U,r,c⟩
      have h := here U r
      have j := r.sound t.inc a.images.graph b.images.graph
      exact h.map ((collapse_self ((unitOK_plain j).mp (h.unit neg pos j))).mp c)
    · intro h
      have r := (full Z).mpr h
      have j := r.sound t.inc a.images.graph b.images.graph
      exact weak_step f r (h.unit neg pos j) j
  have count {C : Calculation} (h : ∀ Z, C f X Y Z ↔ At Z [0] [1]) :
      (cutClasses C f X Y).ncard = 1 := by
    obtain ⟨U,r⟩ := reduce_total f a.target b.target t.inc a.images.graph b.images.graph
    have u := here U r
    rw [Set.ncard_eq_one]
    refine ⟨{W | U.toData.Iso W.toData},Set.ext fun S => ⟨?_,?_⟩⟩
    · rintro ⟨Z,k,rfl⟩
      have i := ((h Z).mp k).iso neg pos u
      exact Set.ext fun W => ⟨iso_trans (iso_symm i),iso_trans i⟩
    · rintro rfl
      exact ⟨U,(h U).mpr u,rfl⟩
  have ux : UnitOK X := a.plain (by
    intro v m p h
    simp only [live,List.filterMap_cons,List.filterMap_nil,Cell.val,List.mem_cons,
      List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · exact guard_panels h
    · exact h.elim)
  exact ⟨_,_,_,f,X,Y,a.images.weak.mpr ux,b.images.weak.mpr (b.unit (by decide)).2,xp,yp,
    fun y h => guarded f.second y h,full,weak,count full,count weak⟩

/-- The other default uses ⊥, and then the port is blank. The cut keeps this
premise. There is one class in each calculus, for every A. -/
theorem guarded_left {i j : Addr} (f : Frame Γ Δ Ω i j (conj top A)) (a : Target Γ)
    (b : Target Δ) (hx : JoinOK X) (hy : JoinOK Y) (u : UnitOK Y) (e : ¬ Blank X i)
    (d : ∀ y, (Y.h y).z = j → ¬ ∃ s, (Y.h y).path = true :: s) :
    Blank Y j ∧ (∀ Z, Reduce f X Y Z ↔ Keeps Y Z) ∧ (∀ Z, WeakReduce f X Y Z ↔ Keeps Y Z) ∧
      (cutClasses @Reduce f X Y).ncard = 1 ∧ (cutClasses @WeakReduce f X Y).ncard = 1 := by
  have n : Blank Y j := fun y h => d y h (guarded f.second y h)
  have full (Z) : Reduce f X Y Z ↔ Keeps Y Z := by
    rw [erase_only f a b hx hy (.inr n)]
    exact ⟨fun h => h.elim (fun h => (e h.1).elim) And.right,fun h => .inr ⟨n,h⟩⟩
  have weak (Z) : WeakReduce f X Y Z ↔ Keeps Y Z := by
    unfold WeakReduce
    simp only [full]
    exact weak_keeps u hy
  have k := keep_exists f.swap n
  exact ⟨n,full,weak,one_class full k,one_class weak k⟩

/-! ## A mixed axiom, erased or kept -/

abbrev start : Rows := [qp 0,qn 0,pn 2]
abbrev lost : Rows := [gap Q,gap Q.dual,pn 0]
abbrev kept : Rows := [qp 0,qn 0,pn 1]

lemma mixed_sound : Sound (guard 1 2 :: start) := by
  have a : Sound [hit (truth 1),qp 0,qn 0] := (Sound.one 1).mix (Sound.ax 1 0)
    (by simp [Multiset.disjoint_left,ends,live,Cell.val,bag,qp,qn,pos,neg])
  exact a.tensor (l:=[qp 0,qn 0]) (m:=[pn 2]) (Sound.ax 0 2)
    (by simp [Multiset.disjoint_left,ends,live,Cell.val,bag,qp,qn,pn,pos,neg])

/-- The default at ⊥ erases every root of the premise holding ⊤. -/
lemma erase_axiom : Calculate forest (guard 1 2) start (default 0) [pp 0] lost [pp 0] := by
  refine Round.left (by simp [Cell.val]) (by simp [par,Cell.val]) ⟨True.intro,?_⟩
  have first : Sweep forest (run forest 2) (conj top P) (default 0) [pp 0]
      [(tt 1,false),(qp 0,false),(qn 0,false)] [tt 2,qp 1,qn 1] [gap P] :=
    Sweep.mix (w:=[(tt 1,false)]) (t:=[(qp 0,false),(qn 0,false)]) (.one 1) (zero_ax 1 0)
      ⟨rfl,fold_nil_both [P]⟩
  refine Sweep.fire (a:=truth 1) (b:=atom 0 false 2) (w:=[(qp 0,false),(qn 0,false)])
    (t:=[(pn 2,false)]) (l:=[qp 1,qn 1]) (m:=[pn 2]) rfl first (zero_ax 0 2) ?_
  let b : Rows := [gap P]
  let e : Rows := [gap Q,gap Q.dual]
  exact ⟨gap bot,pn 0,e,[pn 0],b,b,[pp 0],b,rfl,.inl
    ⟨e ++ b,pn 0,[pp 0],Round.erase (.right ..),plug 0 2 0 1 [P] ((e ++ b) ++ [pp 0]),rfl⟩,
    rfl,rfl,rfl,fold_nil_both [P],fold_nil_left [pp 0]⟩

/-- The same axiom mixed in below the cut survives. -/
lemma keep_axiom : Calculate forest (guard 1 2) start (default 0) [pp 0] kept [pp 1] := by
  refine Round.left (by simp [Cell.val]) (by simp [par,Cell.val]) ⟨True.intro,?_⟩
  let b : Rows := [gap P]
  have main : Sweep forest (run forest 2) (conj top P) (default 0) [pp 0]
      [(guard 1 2,true),(pn 2,false)] [pn 0] [pp 0] := by
    refine Sweep.fire (a:=truth 1) (b:=atom 0 false 2) (w:=[]) (t:=[(pn 2,false)])
      (l:=[]) (m:=[pn 2]) rfl (.one 1) (zero_ax 0 2) ?_
    exact ⟨gap bot,pn 0,[],[pn 0],b,b,[pp 0],b,rfl,.inl
      ⟨b,pn 0,[pp 0],Round.erase (.right ..),plug 0 2 0 1 [P] (b ++ [pp 0]),rfl⟩,
      rfl,rfl,rfl,fold_nil_both [P],fold_nil_left [pp 0]⟩
  have both : Sweep forest (run forest 2) (conj top P) (default 0) [pp 0]
      [(qp 0,false),(qn 0,false),(guard 1 2,true),(pn 2,false)] kept [pp 1] :=
    Sweep.mix (w:=[(qp 0,false),(qn 0,false)]) (t:=[(guard 1 2,true),(pn 2,false)])
      (zero_ax 1 0) main ⟨rfl,fold_nil_left [pp 1]⟩
  refine Sweep.perm ?_ both
  exact ⟨[rest (qp 0) (qp 0),rest (qn 0) (qn 0),marked (guard 1 2),rest (pn 2) (pn 1)],_,
    List.perm_middle (l₁:=[_,_]) (l₂:=[_]),
    by simp [Fits,rest,marked,qp,qn,pn,pos,neg,Cell.ty,atom],rfl,rfl,rfl,rfl⟩

/-- Both ports are live and the outcomes still differ in what they erase.
No port of the statement is blank, so this is not a port erasure. -/
theorem guarded_mix : ∃ (Γ Δ Ω : ASeq) (f : Frame Γ Δ Ω port port (conj top P))
    (X : Annals Γ) (Y : Annals Δ) (Z W : Annals Ω), WeakImage X ∧ WeakImage Y ∧
      ¬ Blank X port ∧ ¬ Blank Y port ∧ Reduce f X Y Z ∧ Reduce f X Y W ∧
      WeakReduce f X Y Z ∧ WeakReduce f X Y W ∧ Nat.card Z.W = 2 ∧ Nat.card W.W = 4 ∧
      Blank Z [0] ∧ ¬ Blank W [0] ∧ ¬ Z.toData.Iso W.toData := by
  obtain ⟨X,a⟩ := checked (zs:=[port,[0],[1],[2]]) (l:=guard 1 2 :: start)
    ⟨by decide,by simp,rfl⟩ mixed_sound
  obtain ⟨Y,b⟩ := checked (zs:=[port,[3]]) (l:=[default 0,pp 0]) ⟨by decide,by simp,rfl⟩
    default_sound
  have k : Positions ([[0],[1],[2]] ++ [[3]]) (start ++ [pp 0]) := ⟨by decide,by simp,rfl⟩
  obtain ⟨t,e,g⟩ := k.target
  have f := list_frame (A:=conj top P) a.enum b.enum e a.view.1 b.view.1 g rfl rfl
  obtain ⟨Z,c,r⟩ := cut_rows a b f t e erase_axiom
  obtain ⟨W,d,s⟩ := cut_rows a b f t e keep_axiom
  have zb : Blank Z [0] := blank_hits.mpr (view_hits c.view 0 rfl rfl)
  have wh : hits W [0] = 1 := (view_hits d.view 0 rfl rfl).trans (by decide)
  have wb : ¬ Blank W [0] := fun h => by have := blank_hits.mp h; omega
  have ux : UnitOK X := a.plain (by
    intro v m p h
    simp only [live,List.filterMap_cons,List.filterMap_nil,Cell.val,List.mem_cons,
      List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl
    · exact guard_panels h
    all_goals exact h.elim)
  have lx : ¬ Blank X port := fun h => by have := a.view.blank.mpr h; cases this
  have ly : ¬ Blank Y port := fun h => by have := b.view.blank.mpr h; cases this
  refine ⟨_,_,_,f,X,Y,Z,W,a.images.weak.mpr ux,b.images.weak.mpr (b.unit (by decide)).2,
    lx,ly,r,s,
    weak_step f r (c.unit (by decide)).2 c.images.graph,
    weak_step f s (d.unit (by decide)).2 d.images.graph,
    c.size.trans (by decide),d.size.trans (by decide),zb,wb,fun i => ?_⟩
  have := iso_hits i [0]
  rw [wh,blank_hits.mp zb] at this
  cases this

/-! ## Contraction above nested constants -/

abbrev twice : Slot := plus (conj top P) (Perm.andVal (truth 0) (atom 0 false 1)).2
  (Perm.andVal (truth 2) (atom 0 false 3)).2
abbrev right : Rows := [pp 0,tt 1]

lemma twice_add : AddCell (guard 0 1) (guard 2 3) twice := .plus (conj top P) _ _

lemma twice_sound : Sound [twice,nn 1 3] := by
  have l : Sound [pn 1,guard 0 1] := (guard_sound 0 1 (by decide)).perm (.swap ..)
  have r : Sound [pn 3,guard 2 3] := (guard_sound 2 3 (by decide)).perm (.swap ..)
  have t := l.tensor (l:=[guard 0 1]) (m:=[guard 2 3]) r
    (by simp [Multiset.disjoint_left,ends,live,Cell.val,bag])
  have u : Sound [guard 0 1,guard 2 3,nn 1 3] :=
    t.perm ((List.Perm.swap _ _ _).trans (.cons _ (.swap _ _ _)))
  exact u.add twice_add

lemma right_sound : Sound (default 0 :: right) := by
  have m : Sound [pn 0,pp 0,tt 1] := (pn_sound 0).mix (Sound.one 1)
    (by simp [Multiset.disjoint_left,ends,live,Cell.val,bag,pn,pp,pos,neg])
  exact Sound.closePar (m.gap bot)

lemma guard_branch (i j : ℕ) :
    Sweep forest (run forest 2) (conj top P) (default 0) right
      [(pn j,false),(guard i j,true)] [pn 0] right := by
  let b : Rows := blanks [P,top]
  have main : Sweep forest (run forest 2) (conj top P) (default 0) right
      [(guard i j,true),(pn j,false)] [pn 0] right := by
    refine Sweep.fire (a:=truth i) (b:=atom 0 false j) (w:=[]) (t:=[(pn j,false)])
      (l:=[]) (m:=[pn j]) rfl (.one i) (zero_ax 0 j) ?_
    exact ⟨gap bot,pn 0,[],[pn 0],b,b,right,b,rfl,.inl
      ⟨b,pn 0,right,Round.erase (.right ..),plug 0 j 0 1 [P,top] (b ++ right),rfl⟩,
      rfl,rfl,rfl,fold_nil_both [P,top],fold_nil_left right⟩
  refine Sweep.perm ?_ main
  exact ⟨[marked (guard i j),rest (pn j) (pn 0)],_,.swap _ _ _,
    by simp [Fits,rest,marked,pn,neg,Cell.ty,atom],rfl,rfl,rfl,rfl⟩

/-- Both copies of ⊤ ∧ p meet the right premise. Each brings its own p and
its own truth axiom. -/
theorem copying_guard : Calculate forest twice [nn 1 3] (default 0) right
    [nn 0 1] [two 0 0 1,tt₂ 2 3] := by
  refine Round.left (by simp [Cell.val]) (by simp [par,Cell.val]) ⟨True.intro,?_⟩
  refine Sweep.split twice_add (Sweep.perm ?_ (Sweep.tensor (a:=atom 0 true 1)
    (b:=atom 0 true 3) (w:=[(guard 0 1,true)]) (t:=[(guard 2 3,true)]) (l:=[]) (m:=[])
    (guard_branch 0 1) (guard_branch 2 3)
    ⟨[],[pp 0,tt 2],[],[pp 1,tt 3],Spin.join (atom 0 true 0) (atom 0 true 1) _ _,
      rfl,rfl,rfl,rfl,rfl,.cons (.plus P _ _) (.cons (.plus top _ _) .nil)⟩))
  exact ⟨[rest (nn 1 3) (nn 0 1),marked (guard 0 1),marked (guard 2 3)],_,
    (List.Perm.swap _ _ _).trans (.cons _ (.swap _ _ _)),
    by simp [Fits,rest,marked,nn,Cell.ty,Perm.andVal,atom],rfl,rfl,rfl,rfl⟩

/-- Both premises lie in LK*W, and the two truth vertices of ⊤ ∧ p are no
twins. The full outcome has twins at the residual ⊤ and leaves LK*W. The
weak outcome keeps one of them. -/
theorem nested_copies : ∃ (Γ Δ Ω : ASeq) (f : Frame Γ Δ Ω port port (conj top P))
    (X : Annals Γ) (Y : Annals Δ) (Z Z' : Annals Ω) (z : Addr),
    WeakImage X ∧ WeakImage Y ∧ singles X = 2 ∧ singles Y = 1 ∧ Ω z = some top ∧
      Reduce f X Y Z ∧ FullImage Z ∧ hits Z z = 2 ∧ ¬ WeakImage Z ∧
      WeakReduce f X Y Z' ∧ WeakImage Z' ∧ hits Z' z = 1 := by
  obtain ⟨X,a⟩ := checked (zs:=[port,[0]]) (l:=[twice,nn 1 3]) ⟨by decide,by simp,rfl⟩
    twice_sound
  obtain ⟨Y,b⟩ := checked (zs:=[port,[1],[2]]) (l:=default 0 :: right)
    ⟨by decide,by simp,rfl⟩ right_sound
  have k : Positions ([[0]] ++ [[1],[2]]) ([nn 1 3] ++ right) := ⟨by decide,by simp,rfl⟩
  obtain ⟨t,e,g⟩ := k.target
  have f := list_frame (A:=conj top P) a.enum b.enum e a.view.1 b.view.1 g rfl rfl
  obtain ⟨Z,c,r⟩ := cut_rows a b f t e copying_guard
  have ux : UnitOK X := a.plain (by
    intro v m p h
    simp only [live,List.filterMap_cons,List.filterMap_nil,Cell.val,List.mem_cons,
      List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · obtain ⟨w,m,h⟩ := h
      rcases Multiset.mem_add.mp m with m|m
      · exact guard_panels ⟨w,m,h⟩
      · exact guard_panels ⟨w,m,h⟩
    · obtain ⟨w,_,h|h⟩ := h
      all_goals exact h.elim)
  have ye := b.size
  have yw := b.colours
  have xe := a.size
  have xw := a.colours
  rw [PWS.LKStar.Units.Image.vertex_count] at ye xe
  have e₁ : (ends (default 0 :: right)).card = 3 := by decide
  have e₂ : (wires (default 0 :: right)).card = 2 := by decide
  have e₃ : (ends [twice,nn 1 3]).card = 6 := by decide
  have e₄ : (wires [twice,nn 1 3]).card = 4 := by decide
  rw [e₁] at ye
  rw [e₂] at yw
  rw [e₃] at xe
  rw [e₄] at xw
  have ys : singles Y = 1 := by omega
  have yu : UnitOK Y := (unitOK_plain b.images.graph).mpr (plain_of_one ys.le)
  have top' : board ([[0]] ++ [[1],[2]]) (ctx ([nn 1 3] ++ right)) [2] = some top := rfl
  have zh : hits Z [2] = 2 := (view_hits c.view 2 rfl rfl).trans (by decide)
  obtain ⟨Z',h⟩ := collapse_exists Z
  have j : JoinOK Z' := h.joinOK.mpr c.images.graph
  have u : UnitOK Z' := (unitOK_plain j).mpr h.2
  exact ⟨_,_,_,f,X,Y,Z,Z',[2],a.images.weak.mpr ux,b.images.weak.mpr yu,by omega,ys,top',r,
    c.images.full,zh,fun w => absurd (truth_hits (c.images.weak.mp w) top') (by omega),
    ⟨Z,r,h⟩,(images t j).weak.mpr u,
    le_antisymm (truth_hits u top') (collapse_live h (by omega))⟩

end Examples

end PWS.LKStar.Units.Structural.Compound
