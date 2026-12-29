import ProofsWithoutSyntax.LKStarG12Statements
import ProofsWithoutSyntax.LKStarDerivationUnitLaws

/-!
# b2 · Twins of a derivation with units

Thinning a figure removes some, but never all, members of a class of twins. It commutes with every
rule and, by `reduce_twinEq`, with a cut. So twins can stay until the end.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12

set_option linter.concreteInstances false
attribute [local instance] PWS.LKStar.Units.Structural.wide

open PWS.LKStar.Units.Structural.Derivation
open PWS.LKStar.Units.Structural.Gentzen
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK Twin Thin Thins Collapse Plain)
open PWS.LKStar.Units.Structural.Compound
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)
open PWS.LKStar.Units (Formula)

namespace Twins

variable {F G H K F' G' H' : Figure ℕ} {L M : PWS.LKStar.Units.Seq} {Γ : ASeq} {zs : List Addr}
  {X Y : Annals Γ} {p : Code} {w : Bool}

/-- Edges and colours are symmetric, and colours are reflexive. -/
def Sym (G : Figure ℕ) : Prop := (∀ u v, G.adj u v → G.adj v u) ∧
  (∀ u v, G.same u v → G.same v u) ∧ ∀ u, G.same u u

/-- H is G without some, but never all, members of a class of twins. -/
structure Via (G H : Figure ℕ) (e : H.V → G.V) : Prop where
  inj : Function.Injective e
  spot : ∀ u, H.spot u = G.spot (e u)
  adj : ∀ u v, H.adj u v ↔ G.adj (e u) (e v)
  same : ∀ u v, H.same u v ↔ G.same (e u) (e v)
  reps : ∀ x, ∃ u, x = e u ∨ TwinIn G x (e u)

def Less (G H : Figure ℕ) : Prop := ∃ e, Via G H e

lemma collapse_iff : FigureCollapse G H ↔ Less G H ∧ ∀ u v, TwinIn H u v → u = v :=
  and_congr_left fun _ => ⟨fun ⟨e,a,b,c,d,f⟩ => ⟨e,a,b,c,d,f⟩,fun ⟨e,h⟩ => ⟨e,h.1,h.2,h.3,h.4,h.5⟩⟩

lemma _root_.PWS.LKStar.G12.TwinIn.trans {x y z : G.V} (h : TwinIn G x y) (k : TwinIn G y z) : TwinIn G x z :=
  ⟨h.1,k.2.1,h.2.2.1.trans k.2.2.1,fun w => (h.2.2.2 w).trans (k.2.2.2 w)⟩

lemma Via.alone {e : H.V → G.V} (h : Via G H e) (s : Sym G) {u : H.V} : Alone H u ↔ Alone G (e u) := by
  constructor
  · intro a v k
    obtain ⟨x,rfl|t⟩ := h.reps v
    · exact congrArg e (a x ((h.same _ _).mpr k))
    · exact (t.1 _ (s.2.1 _ _ k)).symm
  · intro a v k
    exact h.inj (a _ ((h.same _ _).mp k))

lemma Via.twin {e : H.V → G.V} (h : Via G H e) (s : Sym G) {u v : H.V} :
    TwinIn H u v ↔ TwinIn G (e u) (e v) := by
  unfold TwinIn
  rw [h.alone s,h.alone s,h.spot,h.spot]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ⟨fun k x => ?_,
    fun k x => by rw [h.adj,h.adj]; exact k _⟩
  have back (y : G.V) : G.adj y x ↔ G.adj x y := ⟨s.1 _ _,s.1 _ _⟩
  obtain ⟨z,rfl|t⟩ := h.reps x
  · rw [← h.adj,← h.adj]; exact k z
  · rw [back,back,t.2.2.2,t.2.2.2]
    have flip (y : H.V) : G.adj (e z) (e y) ↔ G.adj (e y) (e z) := ⟨s.1 _ _,s.1 _ _⟩
    rw [flip,flip,← h.adj,← h.adj]; exact k z

lemma Less.trans (h : Less G H) (k : Less H K) (s : Sym G) : Less G K := by
  obtain ⟨e,h⟩ := h
  obtain ⟨f,k⟩ := k
  refine ⟨e ∘ f,h.inj.comp k.inj,fun u => (k.spot u).trans (h.spot _),
    fun u v => (k.adj u v).trans (h.adj _ _),fun u v => (k.same u v).trans (h.same _ _),fun x => ?_⟩
  obtain ⟨y,a⟩ := h.reps x
  obtain ⟨z,b⟩ := k.reps y
  refine ⟨z,?_⟩
  rcases b with rfl|b
  · exact a
  have b := (h.twin s).mp b
  rcases a with rfl|a
  · exact .inr b
  · exact .inr (a.trans b)

lemma Less.of_iso (h : G.Iso H) : Less G H := by
  obtain ⟨e,a,b,c⟩ := h
  refine ⟨e.symm,e.symm.injective,fun u => ?_,fun u v => ?_,fun u v => ?_,fun x => ⟨e x,.inl ?_⟩⟩
  · rw [← c]; simp
  · rw [a]; simp
  · rw [b]; simp
  · simp

lemma Sym.iso (s : Sym G) (h : G.Iso H) : Sym H := by
  obtain ⟨e,a,b,c⟩ := h
  refine ⟨?_,?_,fun u => by simpa using (b (e.symm u) (e.symm u)).mp (s.2.2 _)⟩
  · intro u v k
    have := (a (e.symm v) (e.symm u)).mp (s.1 _ _ ((a (e.symm u) (e.symm v)).mpr (by simpa using k)))
    simpa using this
  · intro u v k
    have := (b (e.symm v) (e.symm u)).mp (s.2.1 _ _ ((b (e.symm u) (e.symm v)).mpr (by simpa using k)))
    simpa using this

/-! ## The rules -/

lemma sym_move (s : Sym G) (k : _ → _) : Sym (G.move k) := s

lemma sym_glue (s : Sym G) (t : Sym H) (P : ℕ → Prop) : Sym (G.glue P H) := by
  refine ⟨?_,?_,by rintro (u|u); exacts [s.2.2 u,t.2.2 u]⟩
  · rintro (u|u) (v|v) h
    · exact s.1 _ _ h
    · exact h
    · exact h
    · exact t.1 _ _ h
  · rintro (u|u) (v|v) h
    · exact s.2.1 _ _ h
    · exact h
    · exact h
    · exact t.2.1 _ _ h

lemma sym_fuse (s : Sym G) (t : Sym H) (n : ℕ) : Sym (G.fuse n H) :=
  sym_glue (sym_move s _) (sym_move t _) _

lemma Less.move (h : Less G H) (k : ℕ × _ → ℕ × _) : Less (G.move k) (H.move k) := by
  obtain ⟨e,h⟩ := h
  refine ⟨e,h.inj,fun u => congrArg k (h.spot u),h.adj,h.same,fun x => ?_⟩
  obtain ⟨u,a⟩ := h.reps x
  exact ⟨u,a.imp_right fun t => ⟨t.1,t.2.1,congrArg k t.2.2.1,t.2.2.2⟩⟩

lemma Less.glue (h : Less G H) (g : Less G' H') (P : ℕ → Prop) :
    Less (G.glue P G') (H.glue P H') := by
  obtain ⟨e,h⟩ := h
  obtain ⟨f,g⟩ := g
  refine ⟨Sum.map e f,h.inj.sumMap g.inj,?_,?_,?_,?_⟩
  · rintro (u|u)
    · exact h.spot u
    · exact g.spot u
  · rintro (u|u) (v|v)
    · exact h.adj u v
    · change P _ ∧ P _ ↔ P _ ∧ P _; rw [h.spot,g.spot]
    · change P _ ∧ P _ ↔ P _ ∧ P _; rw [h.spot,g.spot]
    · exact g.adj u v
  · rintro (u|u) (v|v)
    · exact h.same u v
    · exact .rfl
    · exact .rfl
    · exact g.same u v
  · rintro (x|x)
    · obtain ⟨u,a⟩ := h.reps x
      refine ⟨.inl u,a.imp (congrArg _) fun t => ⟨?_,?_,t.2.2.1,?_⟩⟩
      · rintro (v|v) k
        · exact congrArg _ (t.1 v k)
        · exact k.elim
      · rintro (v|v) k
        · exact congrArg _ (t.2.1 v k)
        · exact k.elim
      · rintro (v|v)
        · exact t.2.2.2 v
        · change P _ ∧ P _ ↔ P _ ∧ P _; rw [t.2.2.1]
    · obtain ⟨u,a⟩ := g.reps x
      refine ⟨.inr u,a.imp (congrArg _) fun t => ⟨?_,?_,t.2.2.1,?_⟩⟩
      · rintro (v|v) k
        · exact k.elim
        · exact congrArg _ (t.1 v k)
      · rintro (v|v) k
        · exact k.elim
        · exact congrArg _ (t.2.1 v k)
      · rintro (v|v)
        · change P _ ∧ P _ ↔ P _ ∧ P _; rw [t.2.2.1]
        · exact t.2.2.2 v

/-- The deleted part does not separate twins. -/
lemma safe_twin {x y : G.V} (t : TwinIn G x y) (m : y ∈ G.safe L) : x ∈ G.safe L := by
  refine ⟨{z | z = x ∨ z ∈ G.safe L},⟨?_,?_⟩,.inl rfl⟩
  · rintro u (rfl|h) v k
    · exact .inl (t.1 _ k)
    · exact .inr ((G.safe_lifts L).1 _ h _ k)
  · rintro u (rfl|h) q n
    · rw [t.2.2.1] at n
      obtain ⟨v,a,b,c⟩ := (G.safe_lifts L).2 _ m _ n
      exact ⟨v,.inr a,(t.2.2.2 v).mpr b,c⟩
    · obtain ⟨v,a,b,c⟩ := (G.safe_lifts L).2 _ h _ n
      exact ⟨v,.inr a,b,c⟩

lemma _root_.PWS.LKStar.G12.TwinIn.symm {x y : G.V} (h : TwinIn G x y) : TwinIn G y x :=
  ⟨h.2.1,h.1,h.2.2.1.symm,fun w => (h.2.2.2 w).symm⟩

lemma safe_via {e : H.V → G.V} (h : Via G H e) (s : Sym G) (u : H.V) :
    u ∈ H.safe L ↔ e u ∈ G.safe L := by
  constructor
  · intro m
    refine ⟨{x | ∃ u ∈ H.safe L, x = e u ∨ TwinIn G x (e u)},⟨?_,?_⟩,u,m,.inl rfl⟩
    · rintro x ⟨u,m,rfl|t⟩ v k
      · obtain ⟨z,rfl|t⟩ := h.reps v
        · exact ⟨z,(H.safe_lifts L).1 _ m _ ((h.same _ _).mpr k),.inl rfl⟩
        · exact ⟨u,m,.inl (t.1 _ (s.2.1 _ _ k)).symm⟩
      · exact ⟨u,m,.inr (t.1 _ k ▸ t)⟩
    · rintro x ⟨u,m,a⟩ q n
      have b : G.spot x = H.spot u := by
        rw [h.spot]; rcases a with rfl|t
        · rfl
        · exact t.2.2.1
      rw [b] at n
      obtain ⟨v,c,d,f⟩ := (H.safe_lifts L).2 _ m _ n
      refine ⟨e v,⟨v,c,.inl rfl⟩,?_,by rwa [← h.spot]⟩
      have d := (h.adj _ _).mp d
      rcases a with rfl|t
      · exact d
      · exact (t.2.2.2 _).mpr d
  · intro m
    refine ⟨{u | e u ∈ G.safe L},⟨?_,?_⟩,m⟩
    · intro u m v k
      exact (G.safe_lifts L).1 _ m _ ((h.same _ _).mp k)
    · intro u m q n
      rw [h.spot] at n
      obtain ⟨v,a,b,c⟩ := (G.safe_lifts L).2 _ m _ n
      obtain ⟨z,rfl|t⟩ := h.reps v
      · exact ⟨z,a,(h.adj _ _).mpr b,by rwa [h.spot]⟩
      · refine ⟨z,safe_twin t.symm a,(h.adj _ _).mpr ?_,by rwa [h.spot,← t.2.2.1]⟩
        exact s.1 _ _ ((t.2.2.2 _).mp (s.1 _ _ b))

lemma Less.core (h : Less G H) (s : Sym G) (L : PWS.LKStar.Units.Seq) : Less (G.core L) (H.core L) := by
  obtain ⟨e,h⟩ := h
  refine ⟨fun u => ⟨e u.1,(safe_via h s u.1).mp u.2⟩,?_,fun u => h.spot _,fun u v => h.adj _ _,
    fun u v => h.same _ _,fun x => ?_⟩
  · intro u v k
    exact Subtype.ext (h.inj (congrArg Subtype.val k))
  · obtain ⟨u,a⟩ := h.reps x.1
    have m : e u ∈ G.safe L := by
      rcases a with a|t
      · exact a ▸ x.2
      · exact safe_twin t.symm x.2
    refine ⟨⟨u,(safe_via h s u).mpr m⟩,a.imp (fun a => Subtype.ext a) fun t => ⟨?_,?_,t.2.2.1,?_⟩⟩
    · exact fun v k => Subtype.ext (t.1 _ k)
    · exact fun v k => Subtype.ext (t.2.1 _ k)
    · exact fun v => t.2.2.2 v.1

/-! ## Combinatorial proofs -/

lemma sym_read (X : Annals Γ) : Sym (.read zs X) :=
  ⟨fun _ _ h => X.C.adj_symm h,fun _ _ h => X.colouring.symm h,X.colouring.refl⟩

lemma alone_read {x : X.W} : Alone (.read zs X) x ↔ (X.h x).label = .one := by
  constructor
  · intro a
    rcases X.axiomatic x with ⟨v,e,l⟩|⟨v,w,n,e,_⟩
    · have m : x ∈ PWS.colourClass X.colouring x := X.colouring.refl x
      rw [e] at m
      obtain rfl : x = v := m
      exact l
    · have mv : v ∈ PWS.colourClass X.colouring x := e ▸ .inl rfl
      have mw : w ∈ PWS.colourClass X.colouring x := e ▸ .inr rfl
      exact (n ((a v mv).trans (a w mw).symm)).elim
  · exact fun l v k => (PWS.LKStar.Units.Image.colour_single X l k).symm

lemma twin_read (u : Boundary Γ zs L) {x y : X.W} : TwinIn (.read zs X) x y ↔ Twin X x y := by
  constructor
  · rintro ⟨a,_,b,c⟩
    obtain ⟨p,q⟩ := Prod.mk.inj b
    exact ⟨alone_read.mp a,PWS.LKStar.Units.Image.Site.unique
      ((List.idxOf_inj (Figure.site_mem u _)).mp p) q,c⟩
  · rintro ⟨a,b,c⟩
    refine ⟨alone_read.mpr a,alone_read.mpr (b ▸ a),?_,c⟩
    change (zs.idxOf (X.h x).z,(X.h x).path) = (zs.idxOf (X.h y).z,(X.h y).path)
    rw [b]

theorem less_read (u : Boundary Γ zs L) : Less (.read zs X) (.read zs Y) ↔ Thin X Y := by
  constructor
  · rintro ⟨e,h⟩
    refine ⟨e,h.inj,fun v => ?_,h.adj,h.same,fun x => ?_⟩
    · obtain ⟨p,q⟩ := Prod.mk.inj (h.spot v)
      exact PWS.LKStar.Units.Image.Site.unique ((List.idxOf_inj (Figure.site_mem u _)).mp p) q
    · obtain ⟨v,a⟩ := h.reps x
      exact ⟨v,a.imp_right (twin_read u).mp⟩
  · rintro ⟨e,h⟩
    refine ⟨e,h.inj,fun v => ?_,h.adj,h.colour,fun x => ?_⟩
    · change (zs.idxOf (Y.h v).z,(Y.h v).path) = (zs.idxOf (X.h (e v)).z,(X.h (e v)).path)
      exact congrArg (fun a : PWS.LKStar.Units.Image.Site Γ => (zs.idxOf a.z,a.path)) (h.site v)
    · obtain ⟨v,a⟩ := h.reps x
      exact ⟨v,a.imp_right (twin_read u).mpr⟩

lemma twinEq_thin (h : Thin X Y) : TwinEq X Y := by
  obtain ⟨Z,k⟩ := PWS.LKStar.Units.Image.collapse_exists Y
  exact ⟨Z,⟨h.trans k.1,k.2⟩,k⟩

/-! ## The induction -/

lemma value_sym (h : Value w p L F) : Sym F := by
  obtain ⟨zs,Γ,u⟩ : ∃ (zs : List Addr) (Γ : ASeq), Boundary Γ zs L :=
    ⟨_,_,boundary (Perm.nice_roots L.length) (Perm.roots_length L.length)⟩
  obtain ⟨Z,_,e⟩ := h.image u
  exact (sym_read Z).iso e.symm

lemma target (u : Boundary Γ zs L) : Target Γ := ⟨u.inc,finite_of_enum u.enum⟩

/-- One of the two figures is the other one without some twins. -/
def Near (F G : Figure ℕ) : Prop := Less F G ∨ Less G F

lemma pick (u : Boundary Γ zs L) (h : F.Iso (.read zs X)) (hf : Value w p L F')
    (a : Near F F') : ∃ X', JoinOK X' ∧ F'.Iso (.read zs X') ∧ TwinEq X X' := by
  obtain ⟨X',j,e⟩ := hf.image u
  refine ⟨X',j,e,?_⟩
  rcases a with a|a
  · have k := (Less.of_iso h.symm).trans (a.trans (.of_iso e) ((sym_read X).iso h.symm)) (sym_read X)
    exact twinEq_thin ((less_read u).mp k)
  · have k := (Less.of_iso e.symm).trans (a.trans (.of_iso h) (value_sym hf)) (sym_read X')
    exact (twinEq_thin ((less_read u).mp k)).symm

variable {A : PWS.LKStar.Units.Formula} {q : Code} {v : Bool}

theorem cut_full (hp : Value w p (A::L) F) (hq : Value w q (A.dual::M) G)
    (hp' : Value v p (A::L) F') (hq' : Value v q (A.dual::M) G') (a : Near F F') (b : Near G G')
    (h : CutFigure true A L M F G H) : ∃ H', CutFigure false A L M F' G' H' ∧ Less H' H := by
  obtain ⟨i,j,xs,ys,Γ,Δ,Ω,f,X,Y,Z,u₁,u₂,o,ex,ey,⟨U,r,k⟩,ez⟩ := h
  obtain ⟨X',jx,ex',tx⟩ := pick u₁ ex hp' a
  obtain ⟨Y',jy,ey',ty⟩ := pick u₂ ey hq' b
  obtain ⟨U',r',t⟩ := reduce_twinEq f (target u₁) (target u₂) o.inc
    ((hp.map ex).joins u₁) jx ((hq.map ey).joins u₂) jy tx ty r
  refine ⟨_,⟨i,j,xs,ys,Γ,Δ,Ω,f,X',Y',U',u₁,u₂,o,ex',ey',r',.refl _⟩,?_⟩
  exact ((less_read o).mpr (t.collapse.mp k).1).trans (.of_iso ez.symm) (sym_read _)

theorem cut_weak (hp : Value w p (A::L) F) (hq : Value w q (A.dual::M) G)
    (hp' : Value v p (A::L) F') (hq' : Value v q (A.dual::M) G') (a : Near F F') (b : Near G G')
    (h : CutFigure false A L M F G H) : ∃ H', CutFigure true A L M F' G' H' ∧ Less H H' := by
  obtain ⟨i,j,xs,ys,Γ,Δ,Ω,f,X,Y,Z,u₁,u₂,o,ex,ey,r,ez⟩ := h
  obtain ⟨X',jx,ex',tx⟩ := pick u₁ ex hp' a
  obtain ⟨Y',jy,ey',ty⟩ := pick u₂ ey hq' b
  obtain ⟨U',r',t⟩ := reduce_twinEq f (target u₁) (target u₂) o.inc
    ((hp.map ex).joins u₁) jx ((hq.map ey).joins u₂) jy tx ty r
  obtain ⟨W,k⟩ := PWS.LKStar.Units.Image.collapse_exists U'
  refine ⟨_,⟨i,j,xs,ys,Γ,Δ,Ω,f,X',Y',W,u₁,u₂,o,ex',ey',⟨U',r',k⟩,.refl _⟩,?_⟩
  exact (Less.of_iso ez).trans ((less_read o).mpr (t.collapse.mpr k).1)
    ((sym_read _).iso ez.symm)

/-- Thinning goes through a rule with one premise. -/
lemma follow {k : ℕ × _ → ℕ × _} (h : Less G F) (s : Sym G) (e : (F.move k).Iso H) :
    Less (G.move k) H := (h.move k).trans (.of_iso e) (sym_move s k)

lemma follow' {k : ℕ × _ → ℕ × _} (h : Less F G) (s : Sym F) (e : (F.move k).Iso H) :
    Less H (G.move k) := (Less.of_iso e.symm).trans (h.move k) ((sym_move s k).iso e)

/-- Every value in LK*W is a full value without some twins. -/
theorem full_of_weak (h : Value true p L F) : ∃ G, Value false p L G ∧ Less G F := by
  induction h with
  | one k => exact ⟨_,.one (.refl _),.of_iso k⟩
  | ax a k => exact ⟨_,.ax a (.refl _),.of_iso k⟩
  | ex s _ k i => obtain ⟨G,g,l⟩ := i; exact ⟨_,.ex s g (.refl _),follow l (value_sym g) k⟩
  | wk A _ k i => obtain ⟨G,g,l⟩ := i; exact ⟨_,.wk A g (.refl _),follow l (value_sym g) k⟩
  | par _ k i => obtain ⟨G,g,l⟩ := i; exact ⟨_,.par g (.refl _),follow l (value_sym g) k⟩
  | ctr _ k i => obtain ⟨G,g,l⟩ := i; exact ⟨_,.ctr g (.refl _),follow l (value_sym g) k⟩
  | mix _ _ k i j =>
    obtain ⟨G,g,l⟩ := i
    obtain ⟨G',g',l'⟩ := j
    exact ⟨_,.mix g g' (.refl _),(l.glue (l'.move _) _).trans (.of_iso k)
      (sym_glue (value_sym g) (sym_move (value_sym g') _) _)⟩
  | tensor _ _ k i j =>
    obtain ⟨G,g,l⟩ := i
    obtain ⟨G',g',l'⟩ := j
    have s := sym_fuse (value_sym g) (value_sym g')
    exact ⟨_,.tensor g g' (.refl _),(((l.move _).glue (l'.move _) _).core (s _) _).trans (.of_iso k)
      (value_sym (.tensor g g' (.refl _)))⟩
  | cut A h₁ h₂ k i j =>
    obtain ⟨G,g,l⟩ := i
    obtain ⟨G',g',l'⟩ := j
    obtain ⟨H',c,l⟩ := cut_full h₁ h₂ g g' (.inr l) (.inr l') k
    exact ⟨_,.cut A g g' c,l⟩

/-- Every full value without some twins is a value in LK*W. -/
theorem weak_of_full (h : Value false p L F) : ∃ G, Value true p L G ∧ Less F G := by
  induction h with
  | one k => exact ⟨_,.one (.refl _),.of_iso k.symm⟩
  | ax a k => exact ⟨_,.ax a (.refl _),.of_iso k.symm⟩
  | ex s f k i => obtain ⟨G,g,l⟩ := i; exact ⟨_,.ex s g (.refl _),follow' l (value_sym f) k⟩
  | wk A f k i => obtain ⟨G,g,l⟩ := i; exact ⟨_,.wk A g (.refl _),follow' l (value_sym f) k⟩
  | par f k i => obtain ⟨G,g,l⟩ := i; exact ⟨_,.par g (.refl _),follow' l (value_sym f) k⟩
  | ctr f k i => obtain ⟨G,g,l⟩ := i; exact ⟨_,.ctr g (.refl _),follow' l (value_sym f) k⟩
  | mix f f' k i j =>
    obtain ⟨G,g,l⟩ := i
    obtain ⟨G',g',l'⟩ := j
    exact ⟨_,.mix g g' (.refl _),(Less.of_iso k.symm).trans (l.glue (l'.move _) _)
      (value_sym (.mix f f' k))⟩
  | tensor f f' k i j =>
    obtain ⟨G,g,l⟩ := i
    obtain ⟨G',g',l'⟩ := j
    have s := sym_fuse (value_sym f) (value_sym f')
    exact ⟨_,.tensor g g' (.refl _),(Less.of_iso k.symm).trans
      (((l.move _).glue (l'.move _) _).core (s _) _) (value_sym (.tensor f f' k))⟩
  | cut A h₁ h₂ k i j =>
    obtain ⟨G,g,l⟩ := i
    obtain ⟨G',g',l'⟩ := j
    obtain ⟨H',c,l⟩ := cut_weak h₁ h₂ g g' (.inl l) (.inl l') k
    exact ⟨_,.cut A g g' c,l⟩

lemma some_boundary (L : PWS.LKStar.Units.Seq) : ∃ (zs : List Addr) (Γ : ASeq), Boundary Γ zs L :=
  ⟨_,_,boundary (Perm.nice_roots L.length) (Perm.roots_length L.length)⟩

/-- A value of a derivation of LK*W has no twins. -/
lemma value_plain (h : Value true p L F) (t : Slim True p L) (x y : F.V) (k : TwinIn F x y) :
    x = y := by
  obtain ⟨zs,Γ,u⟩ := some_boundary L
  obtain ⟨Z,j,e⟩ := h.image u
  have o := (h.map e).units t u
  have r := (PWS.LKStar.Units.Image.unitOK_plain o.1).mp o.2
  obtain ⟨f,l⟩ := Less.of_iso e.symm
  exact l.inj (r _ _ ((twin_read u).mp ((l.twin (sym_read Z)).mp k)))

/-- The same vertex or a twin. -/
def Like (G : Figure ℕ) (x y : G.V) : Prop := x = y ∨ TwinIn G x y

lemma Like.symm {x y : G.V} (h : Like G x y) : Like G y x := h.imp Eq.symm TwinIn.symm
lemma Like.trans {x y z : G.V} (h : Like G x y) (k : Like G y z) : Like G x z := by
  rcases h with rfl|h
  · exact k
  rcases k with rfl|k
  · exact .inr h
  · exact .inr (h.trans k)

/-- Without twins only one figure is left. -/
theorem less_unique (s : Sym G) (h : Less G H) (k : Less G K) (a : ∀ x y, TwinIn H x y → x = y)
    (b : ∀ x y, TwinIn K x y → x = y) : H.Iso K := by
  obtain ⟨e,h⟩ := h
  obtain ⟨f,k⟩ := k
  choose g hg using fun u => k.reps (e u)
  choose g' hg' using fun u => h.reps (f u)
  have hg (u) : Like G (e u) (f (g u)) := hg u
  have hg' (u) : Like G (f u) (e (g' u)) := hg' u
  have ia {x y} (t : Like G (e x) (e y)) : x = y :=
    t.elim (fun q => h.inj q) fun q => a _ _ ((h.twin s).mpr q)
  have ib {x y} (t : Like G (f x) (f y)) : x = y :=
    t.elim (fun q => k.inj q) fun q => b _ _ ((k.twin s).mpr q)
  have back (x y) : G.adj x y ↔ G.adj y x := ⟨s.1 _ _,s.1 _ _⟩
  have near {x y z : G.V} (t : Like G x y) : G.adj x z ↔ G.adj y z := by
    rcases t with rfl|t
    · rfl
    · exact t.2.2.2 z
  have hue {u v : H.V} : G.same (e u) (e v) ↔ G.same (f (g u)) (f (g v)) := by
    by_cases c : u = v
    · subst c; exact iff_of_true (s.2.2 _) (s.2.2 _)
    have c' : g u ≠ g v := fun q => c (ia ((hg u).trans (q ▸ (hg v).symm)))
    have no {x y : G.V} (t : Alone G x ∨ Alone G y) (n : x ≠ y) : ¬ G.same x y := fun r =>
      t.elim (fun t => n (t _ r).symm) fun t => n (t _ (s.2.1 _ _ r))
    have n₁ : e u ≠ e v := fun q => c (h.inj q)
    have n₂ : f (g u) ≠ f (g v) := fun q => c' (k.inj q)
    rcases hg u with p|p
    · rcases hg v with q|q
      · rw [p,q]
      · exact iff_of_false (no (.inr q.1) n₁) (no (.inr q.2.1) n₂)
    · exact iff_of_false (no (.inl p.1) n₁) (no (.inl p.2.1) n₂)
  refine ⟨⟨g,g',fun u => ia ((hg u).trans (hg' _)).symm,fun u => ib ((hg' u).trans (hg _)).symm⟩,
    fun u v => ?_,fun u v => ?_,fun u => ?_⟩
  · rw [h.adj,k.adj]
    change _ ↔ G.adj (f (g u)) (f (g v))
    rw [near (hg u),back,near (hg v),back]
  · rw [h.same,k.same]; exact hue
  · rw [h.spot]
    change K.spot (g u) = _
    rw [k.spot]
    rcases hg u with p|p
    · rw [p]
    · exact p.2.2.1.symm

end Twins

open Twins

/-- **b2.** The values in LK*W are the collapsed values in full LK. -/
theorem b2 : Qb2 := by
  intro p L F t
  constructor
  · intro h
    obtain ⟨G,g,l⟩ := full_of_weak h
    exact ⟨G,g,collapse_iff.mpr ⟨l,fun u v k => value_plain h t u v k⟩⟩
  · rintro ⟨G,g,c⟩
    obtain ⟨l,n⟩ := collapse_iff.mp c
    obtain ⟨F',h,l'⟩ := weak_of_full g
    exact h.map (less_unique (value_sym g) l' l (fun x y k => value_plain h t x y k) n)

end PWS.LKStar.G12
