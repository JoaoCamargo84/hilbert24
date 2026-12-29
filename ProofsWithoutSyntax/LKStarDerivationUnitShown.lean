import ProofsWithoutSyntax.LKStarDerivationUnitCore

/-! # The figure of a cut-free derivation

A cut-free derivation has one figure up to renaming of vertices. It is the
combinatorial proof of the existing translation, read at the positions of
the sequent. Each rule without cut acts on figures by the operation that
is defined for it, and equations between cut-free derivations are exactly
equalities of figures. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Derivation

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open PWS.LKStar.Units.Structural.Compound Cell
open PWS.LKStar.Units.Structural.Gentzen
open PWS.LKStar.Gentzen (Shuffle)
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)

variable {A B F G H : Figure ℕ} {C D : Formula} {L M N : Seq} {l m : Rows} {x y : Slot}
  {p q r : Code} {Γ : ASeq} {zs : List Addr} {X Z : Annals Γ}

/-- The figure of a cut-free derivation. -/
def Shown (p : Code) (A : Figure ℕ) : Prop := ∃ l : Rows, Rep p l ∧ Drawn A (l.map Cell.draw)

lemma Shown.map (h : Shown p A) (e : A.Iso B) : Shown p B := by
  obtain ⟨l,r,d⟩ := h
  exact ⟨l,r,d.map e⟩

lemma positions (L : Seq) : Boundary (table (Perm.roots L.length) L) (Perm.roots L.length) L :=
  boundary (Perm.nice_roots L.length) (Perm.roots_length L.length)

/-- The printed combinatorial proof is the figure, at every boundary. -/
theorem shown_print (u : Boundary Γ zs L) (h : Free p L) :
    Shown p (Figure.read zs (u.print h).cp) := by
  obtain ⟨l,rfl,r⟩ := free_row h
  exact ⟨l,r,view_drawn u (r.view u)⟩

theorem shown_total (h : Free p L) : ∃ A, Shown p A := ⟨_,shown_print (positions L) h⟩

theorem Shown.unique (h : Shown p A) (k : Shown p B) : A.Iso B := by
  obtain ⟨l,r,d⟩ := h
  obtain ⟨m,s,e⟩ := k
  have c : ctx m = ctx l := typed_unique s.free r.free
  have u := positions (ctx l)
  have a := view_drawn u (r.view u)
  have b := view_drawn (l:=m) (by rw [c]; exact u) (write_paper u r.free c s)
  exact (d.iso a).trans (b.iso e)

/-- Agreement with the translation of cut-free proofs. -/
theorem shown_iff (u : Boundary Γ zs L) (h : Free p L) :
    Shown p (Figure.read zs Z) ↔ (u.print h).cp.toData.Iso Z.toData :=
  ⟨fun k => (Figure.read_iso u).mp ((shown_print u h).unique k),
    fun k => (shown_print u h).map ((Figure.read_iso u).mpr k)⟩

lemma Shown.change (h : Shown p A) (c : Convert L p q) : Shown q A := by
  obtain ⟨l,r,d⟩ := h
  obtain rfl := typed_unique r.free c.src
  exact ⟨l,r.change c,d⟩

/-- Two cut-free derivations of a sequent have the same figure exactly if
the ordinary equations relate them. -/
theorem shown_equations (h : Free p L) (g : Free q L) :
    Convert L p q ↔ ∀ A, Shown p A ↔ Shown q A := by
  constructor
  · exact fun c A => ⟨fun k => k.change c,fun k => k.change c.symm⟩
  · intro e
    have u := positions L
    have k := (e _).mp (shown_print u h)
    exact convert_of u h g (related_iff.mpr (iso_symm ((shown_iff u g).mp k)))

lemma shown_congr (h : Free p L) (g : Free q L) (a : Shown p A) (b : Shown q A) :
    Convert L p q :=
  (shown_equations h g).mpr fun _ => ⟨fun k => b.map (a.unique k),fun k => a.map (b.unique k)⟩

/-! ## The rules without cut -/

theorem shown_one : Shown .one Figure.dot :=
  ⟨_,(Paint.one 0).rep (Sound.one 0),drawn_dot 0⟩

theorem shown_ax (a : ℕ) : Shown (.ax a) Figure.link :=
  ⟨_,(Paint.ax a 0).rep (Sound.ax a 0),drawn_link 0⟩

theorem Shown.ex (h : Shown p A) (t : Free p L) (s : Shuffle) :
    Shown (.ex s p) (A.move (moved s L.length)) := by
  obtain ⟨l,r,d⟩ := h
  obtain rfl := typed_unique r.free t
  refine ⟨_,r.ex s,?_⟩
  have e := d.ex s
  rw [List.length_map,← Shuffle.map] at e
  rwa [ctx_len]

theorem Shown.wk (h : Shown p A) (C : Formula) : Shown (.wk C p) (A.move (shift 1)) := by
  obtain ⟨l,r,d⟩ := h
  exact ⟨_,r.wk C,d.wk⟩

theorem Shown.par (h : Shown p A) (t : Free p (C::D::L)) : Shown (.par p) (A.move pair) := by
  obtain ⟨l,r,d⟩ := h
  have e := typed_unique r.free t
  obtain _ | ⟨x,_ | ⟨y,l⟩⟩ := l
  · cases e
  · cases e
  · exact ⟨_,r.par,by rw [List.map_cons,par_draw]; exact Drawn.par d⟩

theorem Shown.ctr (h : Shown p A) (t : Free p (C::C::L)) : Shown (.ctr p) (A.move fold) := by
  obtain ⟨l,r,d⟩ := h
  have e := typed_unique r.free t
  obtain _ | ⟨x,_ | ⟨y,l⟩⟩ := l
  · cases e
  · cases e
  · obtain ⟨a,e⟩ := List.cons.inj e
    obtain ⟨b,_⟩ := List.cons.inj e
    obtain ⟨z,c⟩ := AddCell.exists (show x.ty = y.ty from a.trans b.symm)
    exact ⟨_,r.ctr c,by rw [List.map_cons,c.draw]; exact Drawn.ctr d⟩

theorem Shown.mix (h : Shown p A) (k : Shown q B) (t : Free p L) :
    Shown (.mix L.length p q) (A.mix L.length B) := by
  obtain ⟨l,r,d⟩ := h
  obtain ⟨m,s,e⟩ := k
  obtain rfl := typed_unique r.free t
  have w := (r.rename inj_even).mix (s.rename inj_odd) (apart l m)
  rw [show (tag even l).length = l.length from List.length_map _] at w
  rw [ctx_len]
  refine ⟨_,w,?_⟩
  have g := d.mix e
  rw [List.length_map] at g
  rwa [List.map_append,tagged_draw,tagged_draw]

/-- The figure of an ordinary tensor. Join the two graphs and keep the
greatest part with the lifting property over the conclusion. -/
theorem Shown.tensor (h : Shown p A) (k : Shown q B) (t : Free p (C::L)) (u : Free q (D::M)) :
    Shown (.tensor L.length p q) ((A.fuse L.length B).core (conj C D :: (L ++ M))) := by
  obtain ⟨l,r,d⟩ := h
  obtain ⟨m,s,e⟩ := k
  have a := typed_unique r.free t
  have b := typed_unique s.free u
  obtain _ | ⟨x,l⟩ := l
  · cases a
  obtain _ | ⟨y,m⟩ := m
  · cases b
  obtain ⟨rfl,a₁⟩ := List.cons.inj a
  obtain ⟨rfl,b₁⟩ := List.cons.inj b
  obtain rfl : ctx l = L := a₁
  obtain rfl : ctx m = M := b₁
  obtain ⟨z,k,v⟩ := Spin.exists (x.rename even) (y.rename odd) (tag even l) (tag odd m)
  have w := (r.rename inj_even).spin (s.rename inj_odd) (apart (x::l) (y::m)) v
  rw [List.length_map] at w
  rw [ctx_len]
  exact ⟨_,w,Drawn.tensor d e r.sound s.sound v⟩

/-- Nothing is deleted if the two sides of the conjunction are present. -/
theorem Shown.whole (h : Shown p A) (k : Shown q B) (t : Free p (C::L)) (u : Free q (D::M))
    (a : ∃ v, (A.spot v).1 = 0) (b : ∃ v, (B.spot v).1 = 0) :
    (A.fuse L.length B).Lifts (conj C D :: (L ++ M)) Set.univ := by
  obtain ⟨l,r,d⟩ := h
  obtain ⟨m,s,e⟩ := k
  have a' := typed_unique r.free t
  have b' := typed_unique s.free u
  obtain _ | ⟨x,l⟩ := l
  · cases a'
  obtain _ | ⟨y,m⟩ := m
  · cases b'
  obtain ⟨rfl,a₁⟩ := List.cons.inj a'
  obtain ⟨rfl,b₁⟩ := List.cons.inj b'
  obtain rfl : ctx l = L := a₁
  obtain rfl : ctx m = M := b₁
  have live {A : Figure ℕ} {x : Slot} {l : Rows} (d : Drawn A ((x::l).map Cell.draw))
      (a : ∃ v, (A.spot v).1 = 0) : x.val ≠ none := by
    obtain ⟨F,d⟩ := d
    obtain ⟨v,z⟩ := a
    have w := d.here v
    rw [show A.spot v = (0,(A.spot v).2) from Prod.ext z rfl,List.map_cons,recs_zero] at w
    intro n
    cases x with
    | gap => simp [Cell.draw,Graph.empty] at w
    | hit => cases n
  rw [ctx_len]
  exact Drawn.whole d e r.sound s.sound (live d a) (live e b)

end PWS.LKStar.Units.Structural.Derivation
