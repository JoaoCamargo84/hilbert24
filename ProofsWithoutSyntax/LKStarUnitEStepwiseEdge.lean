import ProofsWithoutSyntax.LKStarUnitEStepwiseBench

/-! # The two operands at one edge

The two proofs at a cut are read at the sockets that the body lists.
From this both kinds of boxes can be opened on the graph side, and a
box opened by the graph can be answered in the syntax. The tree does
not occur here. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Stepwise

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Gentzen (Shuffle)
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK Signing Drop Plain)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Compound Cell
open PWS.LKStar.Units.Structural.Gentzen PWS.LKStar.Units.Structural.Gentzen.Graft
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)
open PWS.LKStar.Units.Structural.Atomic (Port)
open PWS.LKStar.Units.Structural.CutTree (Node)
open PWS.LKStar.Units.Structural.Elementary (Panel Batch Box Readout Open Nonliteral Represents Indexed)
open PWS.LKStar.Units.Structural.Gentzen.Schedule (package Models update_models)

variable {E : Type} {Γ Δ Ω Ξ : ASeq} {i j : Addr} {A B : Formula} {L M : Seq} {a b a' b' : Code}
  {xs ys zs : List Addr} {n l r : Node} {p : Paper Γ} {q : Paper Δ} {m k : Rows} {o : Bool}
  {x y : Slot} {β : Batch} {c c' : Ctl}

/-! ## Reading one node -/

lemma rep_of_side (h : Models n (package p)) (u : Boundary Γ zs L) (g : Free a L)
    (e : Related p (u.print g)) (v : View n.X zs m) (s : Sound m) : ctx m = L ∧ Rep a m := by
  obtain ⟨_,X,_,rfl,i⟩ := update_models h
  exact rep_of_view u g s (v.map (iso_trans (iso_symm i) (related_iff.mp e)))

lemma open_side (h : Models n (package p)) (u : Boundary Γ zs L) (g : Free a L)
    (e : Related p (u.print g)) : ∃ m : Rows, Enumerates n.Γ zs ∧ View n.X zs m ∧ Indexed m ∧
      ctx m = L ∧ Rep a m := by
  obtain ⟨t,X,s,rfl,i⟩ := update_models h
  obtain ⟨m,v,s⟩ := present t.inc u.enum s
  obtain ⟨c,d⟩ := rep_of_side h u g e v s
  exact ⟨m,u.enum,v,Elementary.indexed_of_sound s,c,d⟩

/-- The literal port at a cut and the code read there. -/
lemma sits_of {X : Annals Ξ} {s : Bool} {d : ℕ} {f : Ξ i = some (lit d s)}
    (h : Represents n X) (m : Models n (package p)) (u : Boundary Γ (i::xs) (B::L))
    (g : Free a (B::L)) (e : Related p (u.print g)) : Sits (Port.of X f) xs B L a := by
  obtain ⟨Y,⟨_,_,rfl⟩,k⟩ := h
  obtain ⟨_,Z,_,t,v⟩ := update_models m
  cases t
  exact ⟨u,g,iso_trans k (iso_trans (iso_symm v) (related_iff.mp e))⟩

lemma Sits.hit {P : Port} (s : Sits P xs B L a) (c : LitHead a (B::L)) : Nonempty P.Hit := by
  obtain ⟨_,_,x,l,_,h,rfl,rfl,k⟩ := s.flat
  exact k.mpr (lit_bit (h.paint c.clean) c)

lemma Sits.bare {P : Port} (s : Sits P xs B L (.wk B a)) (c : Clean a L) : ¬ Nonempty P.Hit := by
  obtain ⟨_,_,x,l,_,h,rfl,rfl,k⟩ := s.flat
  have t := h.paint (l:=x::l) ⟨_,.wk _ c.choose_spec⟩
  intro n
  generalize e : x::l = m at t
  generalize x.ty = C at t
  cases t with
  | wk =>
    obtain ⟨rfl,_⟩ := List.cons.inj e
    exact k.mp n rfl

/-! ## Both operands -/

/-- The two nodes are the drawings of the two proofs, and the codes of
the present cut print those proofs. -/
structure Edge (l r : Node) (Ω : ASeq) (k : Core E) (a b : Code) : Prop where
  frame : Frame l.Γ r.Γ Ω k.i k.j k.A
  first : Models l (package k.p)
  second : Models r (package k.q)
  ha : Free a (k.A::k.L)
  hb : Free b (k.A.dual::k.M)
  left : Related k.p (k.left.print ha)
  right : Related k.q (k.right.print hb)

variable {κ : Core E}

/-- An equation on an operand keeps the situation. -/
lemma Edge.changeL (h : Edge l r Ω κ a b) (e : Convert (κ.A::κ.L) a a') :
    Edge l r Ω κ a' b :=
  ⟨h.frame,h.first,h.second,e.dst,h.hb,h.left.trans (e.path κ.left),h.right⟩

lemma Edge.changeR (h : Edge l r Ω κ a b) (e : Convert (κ.A.dual::κ.M) b b') :
    Edge l r Ω κ a b' :=
  ⟨h.frame,h.first,h.second,h.ha,e.dst,h.left,h.right.trans (e.path κ.right)⟩

/-! ### A compound edge -/

/-- The rows of any opened chart represent the two operands. -/
theorem Edge.rows (h : Edge l r Ω κ a b)
    {P : Panel} (t : Open κ.i κ.j κ.A l r Ω (.chart κ.xs κ.ys P)) :
    ∃ x y m k, P = .cut (rank x.ty) x m y k ∧
      Match (.cut κ.A κ.L κ.M a b) P (look m) (look k) ∧ source (look m) = κ.L ∧
        source (look k) = κ.M := by
  cases t with
  | @compound _ _ x y m k n f u v g i w j =>
    have nl := l.target.inc
    obtain ⟨d,s⟩ := rep_of_side h.first κ.left h.ha h.left g (i.sound u.1 g)
    obtain ⟨d',s'⟩ := rep_of_side h.second κ.right h.hb h.right w (j.sound v.1 w)
    obtain ⟨dx,dm⟩ := List.cons.inj d
    obtain ⟨dy,dk⟩ := List.cons.inj d'
    refine ⟨x,y,m,k,rfl,?_,source_look.trans dm,source_look.trans dk⟩
    exact .cut s s' dx dy (by rw [dx]) (source_look.trans dm).symm (source_look.trans dk).symm
      (within_look _) (within_look _)

/-- The graph can open a chart with the rows in the order of the body. -/
theorem Edge.chart (h : Edge l r Ω κ a b) (n : Nonliteral κ.A) :
    ∃ P, Open κ.i κ.j κ.A l r Ω (.chart κ.xs κ.ys P) := by
  obtain ⟨m,u,v,i,d,_⟩ := open_side h.first κ.left h.ha h.left
  obtain ⟨k,u',v',i',d',_⟩ := open_side h.second κ.right h.hb h.right
  obtain ⟨x,m,rfl,_,_⟩ := ctx_head d
  obtain ⟨y,k,rfl,_,_⟩ := ctx_head d'
  exact ⟨_,.compound n h.frame u u' v i v' i'⟩

/-! ### A literal edge -/

section
variable (f : Frame l.Γ r.Γ Ω i j A) (ml : Models l (package p)) (mr : Models r (package q))
  (u : Boundary Γ (i::xs) (A::L)) (v : Boundary Δ (j::ys) (A.dual::M))

include ml mr in
lemma side_sits {ha : Free a (A::L)} {hb : Free b (A.dual::M)} (e : Related p (u.print ha))
    (g : Related q (v.print hb)) (t : Sided i j o A l r Ω β) :
    (o = true ∧ Sits β.L xs A L a ∧ Sits β.R ys A.dual M b) ∨
      (o = false ∧ Sits β.L ys A.dual M b ∧ Sits β.R xs A L a) := by
  cases t with
  | left f h k ok => exact .inl ⟨rfl,sits_of h ml u ha e,sits_of k mr v hb g⟩
  | right f h k ok => exact .inr ⟨rfl,sits_of k mr v hb g,sits_of h ml u ha e⟩

lemma self (n : Node) : Represents n n.X := ⟨n.X,n.own,iso_refl _⟩

lemma first_take (h : Nonempty β.L.Hit) (o : Bool) : firstMove β o = .take o := by
  rw [firstMove,ite_eq_right (mt univ_empty.mp (not_not.mpr h))]

lemma first_drop (h : ¬ Nonempty β.L.Hit) (o : Bool) : firstMove β o = .drop := by
  rw [firstMove,ite_eq_left (univ_empty.mpr h)]

include f ml mr in
/-- The four ways to start at a literal. The syntax has chosen, and the
graph opens the box with the same side. -/
theorem open_literal (n : ¬ Nonliteral A) {ha : Free a (A::L)} {hb : Free b (A.dual::M)}
    (e : Related p (u.print ha)) (g : Related q (v.print hb)) {t : Label}
    (d : Go t (.cut A L M a b) c') (w : t ≠ .silent) : ∃ o β, Sided i j o A l r Ω β ∧
      firstMove β o = t ∧ Cast β o xs ys c' Finset.univ := by
  obtain ⟨d',s,rfl⟩ : ∃ d s, A = lit d s := by
    by_contra o
    exact n fun d s e => o ⟨d,s,e⟩
  have sl := sits_of (f:=f.first) (self l) ml u ha e
  have sr : Sits (Port.of r.X (a:=d') (s:=!s) f.second) ys (lit d' s).dual M b :=
    sits_of (self r) mr v hb g
  cases d with
  | exposeL | exposeR => exact (w rfl).elim
  | dropL c =>
    exact ⟨_,_,.left f (self l) (self r) (fun h => absurd h (sl.bare c)),
      first_drop (sl.bare c) _,(cast_dropL (b:=⟨_,_,_,f.atom l.X r.X,_⟩) sl sr c).2⟩
  | dropR c =>
    exact ⟨_,_,.right f (self l) (self r) (fun h => absurd h (sr.bare c)),
      first_drop (sr.bare c) _,(cast_dropR (b:=⟨_,_,_,(f.atom l.X r.X).swap,_⟩) sr sl c).2⟩
  | left cp cq =>
    exact ⟨_,_,.left f (self l) (self r) (fun _ => sr.hit cq),first_take (sl.hit cp) _,
      cast_left (b:=⟨_,_,_,f.atom l.X r.X,_⟩) sl sr cp cq⟩
  | right cp cq =>
    exact ⟨_,_,.right f (self l) (self r) (fun _ => sl.hit cp),first_take (sr.hit cq) _,
      cast_right (b:=⟨_,_,_,(f.atom l.X r.X).swap,_⟩) sr sl cp cq⟩

include ml mr in
/-- The graph has opened a box. The syntax exposes the operands that it
needs and starts from the same side. -/
theorem answer_literal {ha : Free a (A::L)} {hb : Free b (A.dual::M)}
    (e : Related p (u.print ha)) (g : Related q (v.print hb)) (t : Sided i j o A l r Ω β) :
    ∃ w c c', Run Fair w (.cut A L M a b) c ∧ (∀ k ∈ w, k = .silent) ∧ w.length ≤ 2 ∧
      Fair (firstMove β o) c c' ∧ Cast β o xs ys c' Finset.univ := by
  rcases side_sits ml mr u v e g t with ⟨rfl,x,y⟩|⟨rfl,x,y⟩
  · exact cast_open_left x y
  · exact cast_open_right x y

end

end PWS.LKStar.Units.Structural.Stepwise
