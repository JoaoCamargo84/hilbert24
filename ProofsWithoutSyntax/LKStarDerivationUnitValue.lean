import ProofsWithoutSyntax.LKStarDerivationUnitShown
import ProofsWithoutSyntax.LKStarDerivationUnitNorm

/-! # The graph evaluation of a derivation with cuts and units

Every rule of a derivation is read as an operation on the figures of its
immediate premises. The eight rules without cut have one result. A cut
has every result of the graph cut of G7e for the two chosen premise
figures, in full LK for w = false and in LK*W for w = true. No reduction
and no cut-free derivation occurs in the definition. Rows of expansion
trees are used only inside the graph cut, where they present the two
graphs of a compound cut.

The main theorem compares this evaluation with the strategic runs. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Derivation

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open PWS.LKStar.Units.Structural.Compound Cell
open PWS.LKStar.Units.Structural.Gentzen
open PWS.LKStar.Units.Structural.Elementary (rule rule_lawful)
open PWS.LKStar.Gentzen (Shuffle)
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)

variable {A B C D : Formula} {F F' G G' H H' : Figure ℕ} {L M N : Seq} {p p' q q' r s : Code}
  {Γ Δ Ω : ASeq} {i j : Addr} {xs ys zs : List Addr} {X : Annals Γ} {Y : Annals Δ} {Z : Annals Ω}
  {σ : List Place} {w : Bool}

/-! ## A cut -/

/-- The figures of a cut. Choose two addressed targets that share no
address, read the two premises there, and calculate as in G7e. -/
def CutFigure (w : Bool) (A : Formula) (L M : Seq) (F G H : Figure ℕ) : Prop :=
  ∃ (i j : Addr) (xs ys : List Addr) (Γ Δ Ω : ASeq) (f : Frame Γ Δ Ω i j A)
    (X : Annals Γ) (Y : Annals Δ) (Z : Annals Ω),
    Boundary Γ (i::xs) (A::L) ∧ Boundary Δ (j::ys) (A.dual::M) ∧ Boundary Ω (xs ++ ys) (L ++ M) ∧
    F.Iso (.read (i::xs) X) ∧ G.Iso (.read (j::ys) Y) ∧ rule w f X Y Z ∧
    H.Iso (.read (xs ++ ys) Z)

lemma CutFigure.map (h : CutFigure w A L M F G H) (a : F.Iso F') (b : G.Iso G') (c : H.Iso H') :
    CutFigure w A L M F' G' H' := by
  obtain ⟨i,j,xs,ys,Γ,Δ,Ω,f,X,Y,Z,u,v,o,x,y,r,z⟩ := h
  exact ⟨i,j,xs,ys,Γ,Δ,Ω,f,X,Y,Z,u,v,o,a.symm.trans x,b.symm.trans y,r,c.symm.trans z⟩

lemma list_frame (n : Perm.Nice ((i::xs) ++ (j::ys))) (e : xs.length = L.length) :
    Frame (table (i::xs) (A::L)) (table (j::ys) (A.dual::M)) (table (xs ++ ys) (L ++ M)) i j A := by
  have d := n.nodup
  obtain ⟨a,b,c⟩ := List.nodup_append.mp d
  have l {z : Addr} (h : z ≠ i) : table (i::xs) (A::L) z = table xs L z := by simp [table,h]
  have m {z : Addr} (h : z ≠ j) : table (j::ys) (A.dual::M) z = table ys M z := by simp [table,h]
  have t (z : Addr) : table (xs ++ ys) (L ++ M) z = (table xs L z).or (table ys M z) :=
    (congrFun (table_mix e M ys) z).symm
  have k {z : Addr} (h : table xs L z ≠ none) (g : table ys M z ≠ none) : False := by
    have a' : z ∈ xs := by by_contra q; exact h (table_none L q)
    have b' : z ∈ ys := by by_contra q; exact g (table_none M q)
    exact c z (List.mem_cons_of_mem _ a') z (List.mem_cons_of_mem _ b') rfl
  refine ⟨by simp [table],by simp [table],fun h g => ?_,fun h g => ?_,fun h g h' g' => ?_,
    fun g => ?_⟩
  · rw [l h] at g ⊢
    obtain ⟨_,q⟩ := Option.ne_none_iff_exists'.mp g
    rw [t,q]; rfl
  · rename_i z
    rw [m h] at g ⊢
    have q : table xs L z = none := by by_contra q; exact k q g
    rw [t,q]; rfl
  · rw [l h] at g; rw [m h'] at g'; exact k g g'
  · rename_i z
    rw [t] at g
    have ni : z ∈ xs → z ≠ i := by rintro h rfl; exact (List.nodup_cons.mp a).1 h
    have nj : z ∈ ys → z ≠ j := by rintro h rfl; exact (List.nodup_cons.mp b).1 h
    by_cases q : table xs L z = none
    · rw [q] at g
      have g : table ys M z ≠ none := g
      have w := nj (by by_contra o; exact g (table_none M o))
      exact .inr ⟨w,by rw [m w]; exact g⟩
    · have w := ni (by by_contra o; exact q (table_none L o))
      exact .inl ⟨w,by rw [l w]; exact q⟩

/-- Two sequents can always be addressed apart from each other. -/
lemma some_frame (A : Formula) (L M : Seq) : ∃ (i j : Addr) (xs ys : List Addr) (Γ Δ Ω : ASeq),
    Frame Γ Δ Ω i j A ∧ Boundary Γ (i::xs) (A::L) ∧ Boundary Δ (j::ys) (A.dual::M) ∧
      Boundary Ω (xs ++ ys) (L ++ M) := by
  let K : Seq := (A::L) ++ (A.dual::M)
  obtain ⟨as,bs,e,a,b⟩ := unpack (u:=Perm.roots K.length) (v:=A::L) (w:=A.dual::M)
    (Perm.roots_length _)
  have n : Perm.Nice (as ++ bs) := e ▸ Perm.nice_roots K.length
  obtain _ | ⟨i,xs⟩ := as
  · cases a
  obtain _ | ⟨j,ys⟩ := bs
  · cases b
  have a : xs.length = L.length := Nat.succ.inj a
  have b : ys.length = M.length := Nat.succ.inj b
  have s : (xs ++ ys).Sublist ((i::xs) ++ (j::ys)) :=
    (List.sublist_cons_self ..).append (List.sublist_cons_self ..)
  exact ⟨i,j,xs,ys,_,_,_,list_frame n a,boundary (n.sublist (List.sublist_append_left ..)) (by simp [a]),
    boundary (n.sublist (List.sublist_append_right ..)) (by simp [b]),
    boundary (n.sublist s) (by simp [a,b])⟩

/-- A phase at a cut has exactly the figures of the graph cut. -/
theorem cut_shown (hp : Free p (A::L)) (hq : Free q (A.dual::M)) (sp : Shown p F)
    (sq : Shown q G) : CutFigure w A L M F G H ↔ ∃ r, Cutoff w A L M p q r ∧ Shown r H := by
  constructor
  · rintro ⟨i,j,xs,ys,Γ,Δ,Ω,f,X,Y,Z,u,v,o,x,y,t,z⟩
    have a := (shown_iff u hp).mp (sp.map x)
    have b := (shown_iff v hq).mp (sq.map y)
    obtain ⟨r,h,c,e⟩ := (cutoff_reduce f u v o hp hq).mpr (((rule_lawful w).congr a b (iso_refl _)).mpr t)
    exact ⟨r,c,((shown_iff o h).mpr e).map z.symm⟩
  · rintro ⟨r,c,e⟩
    obtain ⟨i,j,xs,ys,Γ,Δ,Ω,f,u,v,o⟩ := some_frame A L M
    exact ⟨i,j,xs,ys,Γ,Δ,Ω,f,_,_,_,u,v,o,sp.unique (shown_print u hp),sq.unique (shown_print v hq),
      (cutoff_reduce f u v o hp hq).mp ⟨r,c.free,c,iso_refl _⟩,e.unique (shown_print o c.free)⟩

/-- Every graph in the image of the translation comes from a code. -/
theorem coded (u : Boundary Γ zs L) (h : JoinOK X) :
    ∃ (p : Code) (t : Free p L), (u.print t).cp.toData.Iso X.toData := by
  obtain ⟨l,v,s⟩ := present u.inc u.enum h
  obtain ⟨p,e⟩ := factor_code s.factor
  have c : ctx l = L := (boundary_of_fit u.inc u.enum v.1).unique u
  have t : Free p L := c ▸ e.free
  exact ⟨p,t,(write_paper u t c (e.rep s)).iso v⟩

/-- The choice of the addresses does not matter. At every frame the
figures of a cut are the results of the graph cut of G7e. -/
theorem cut_reduce (f : Frame Γ Δ Ω i j A) (u : Boundary Γ (i::xs) (A::L))
    (v : Boundary Δ (j::ys) (A.dual::M)) (o : Boundary Ω (xs ++ ys) (L ++ M))
    (hx : JoinOK X) (hy : JoinOK Y) :
    CutFigure w A L M (.read (i::xs) X) (.read (j::ys) Y) (.read (xs ++ ys) Z) ↔ rule w f X Y Z := by
  constructor
  · intro h
    obtain ⟨p,hp,a⟩ := coded u hx
    obtain ⟨q,hq,b⟩ := coded v hy
    obtain ⟨r,c,e⟩ := (cut_shown hp hq ((shown_iff u hp).mpr a) ((shown_iff v hq).mpr b)).mp h
    exact ((rule_lawful w).congr a b (iso_refl _)).mp
      ((cutoff_reduce f u v o hp hq).mp ⟨r,c.free,c,(shown_iff o c.free).mp e⟩)
  · exact fun h => ⟨i,j,xs,ys,Γ,Δ,Ω,f,X,Y,Z,u,v,o,.refl _,.refl _,h,.refl _⟩

/-! ## All rules -/

/-- The graph evaluation. The sequent is the conclusion of the derivation. -/
inductive Value (w : Bool) : Code → Seq → Figure ℕ → Prop
  | one {H : Figure ℕ} : Figure.dot.Iso H → Value w .one [top] H
  | ax (a : ℕ) {H : Figure ℕ} : Figure.link.Iso H → Value w (.ax a) [lit a false,lit a true] H
  | ex (s : Shuffle) {p : Code} {L : Seq} {F H : Figure ℕ} : Value w p L F →
      (F.move (moved s L.length)).Iso H → Value w (.ex s p) (s.act L) H
  | wk (A : Formula) {p : Code} {L : Seq} {F H : Figure ℕ} : Value w p L F →
      (F.move (shift 1)).Iso H → Value w (.wk A p) (A::L) H
  | par {A B : Formula} {p : Code} {L : Seq} {F H : Figure ℕ} : Value w p (A::B::L) F →
      (F.move pair).Iso H → Value w (.par p) (disj A B::L) H
  | ctr {A : Formula} {p : Code} {L : Seq} {F H : Figure ℕ} : Value w p (A::A::L) F →
      (F.move fold).Iso H → Value w (.ctr p) (A::L) H
  | mix {p q : Code} {L M : Seq} {F G H : Figure ℕ} : Value w p L F → Value w q M G →
      (F.mix L.length G).Iso H → Value w (.mix L.length p q) (L ++ M) H
  | tensor {A B : Formula} {p q : Code} {L M : Seq} {F G H : Figure ℕ} :
      Value w p (A::L) F → Value w q (B::M) G →
      ((F.fuse L.length G).core (conj A B::(L ++ M))).Iso H →
      Value w (.tensor L.length p q) (conj A B::(L ++ M)) H
  | cut (A : Formula) {p q : Code} {L M : Seq} {F G H : Figure ℕ} :
      Value w p (A::L) F → Value w q (A.dual::M) G → CutFigure w A L M F G H →
      Value w (.cut A p q) (L ++ M) H

theorem Value.typed (h : Value w p L F) : LK p L := by
  induction h with
  | one => exact .one
  | ax a => exact .ax a
  | ex s _ _ i => exact .ex s i
  | wk A _ _ i => exact .wk A i
  | par _ _ i => exact .par i
  | ctr _ _ i => exact .ctr i
  | mix _ _ _ i j => exact .mix i j
  | tensor _ _ _ i j => exact .tensor i j
  | cut A _ _ _ i j => exact .cut A trivial i j

/-- Only the class of the result matters. -/
theorem Value.map (h : Value w p L F) (e : F.Iso G) : Value w p L G := by
  cases h with
  | one k => exact .one (k.trans e)
  | ax a k => exact .ax a (k.trans e)
  | ex s h k => exact .ex s h (k.trans e)
  | wk A h k => exact .wk A h (k.trans e)
  | par h k => exact .par h (k.trans e)
  | ctr h k => exact .ctr h (k.trans e)
  | mix h g k => exact .mix h g (k.trans e)
  | tensor h g k => exact .tensor h g (k.trans e)
  | cut A h g k => exact .cut A h g (k.map (.refl _) (.refl _) e)

/-- Every graph result is the figure of a cut-free derivation that the
evaluation of the rules with completed phases reaches. -/
theorem Value.lift (h : Value w p L F) : ∃ q, Norm w p q ∧ Shown q F := by
  induction h with
  | one k => exact ⟨_,.one,shown_one.map k⟩
  | ax a k => exact ⟨_,.ax a,(shown_ax a).map k⟩
  | ex s h k i =>
    obtain ⟨q,n,e⟩ := i
    exact ⟨_,n.ex s,(e.ex (n.free h.typed) s).map k⟩
  | wk A h k i =>
    obtain ⟨q,n,e⟩ := i
    exact ⟨_,n.wk A,(e.wk A).map k⟩
  | par h k i =>
    obtain ⟨q,n,e⟩ := i
    exact ⟨_,n.par,(e.par (n.free h.typed)).map k⟩
  | ctr h k i =>
    obtain ⟨q,n,e⟩ := i
    exact ⟨_,n.ctr,(e.ctr (n.free h.typed)).map k⟩
  | mix h g k i j =>
    obtain ⟨_,n,e⟩ := i
    obtain ⟨_,o,t⟩ := j
    exact ⟨_,n.mix o,(e.mix t (n.free h.typed)).map k⟩
  | tensor h g k i j =>
    obtain ⟨_,n,e⟩ := i
    obtain ⟨_,o,t⟩ := j
    exact ⟨_,n.tensor o,(e.tensor t (n.free h.typed) (o.free g.typed)).map k⟩
  | cut A h g k i j =>
    obtain ⟨_,n,e⟩ := i
    obtain ⟨_,o,t⟩ := j
    obtain ⟨r,c,w⟩ := (cut_shown (n.free h.typed) (o.free g.typed) e t).mp k
    exact ⟨r,n.cut o c,w⟩

/-- Every result of the evaluation with completed phases has its figure
among the graph results. -/
theorem Norm.project (h : Norm w p q) (t : LK p L) (e : Shown q F) : Value w p L F := by
  induction h generalizing L F with
  | one => cases t; exact .one (shown_one.unique e)
  | ax a => cases t; exact .ax a ((shown_ax a).unique e)
  | ex s h i =>
    cases t with | ex _ t =>
    obtain ⟨F',e'⟩ := shown_total (h.free t)
    exact .ex s (i t e') ((e'.ex (h.free t) s).unique e)
  | wk A h i =>
    cases t with | wk _ t =>
    obtain ⟨F',e'⟩ := shown_total (h.free t)
    exact .wk A (i t e') ((e'.wk A).unique e)
  | par h i =>
    cases t with | par t =>
    obtain ⟨F',e'⟩ := shown_total (h.free t)
    exact .par (i t e') ((e'.par (h.free t)).unique e)
  | ctr h i =>
    cases t with | ctr t =>
    obtain ⟨F',e'⟩ := shown_total (h.free t)
    exact .ctr (i t e') ((e'.ctr (h.free t)).unique e)
  | mix h g i j =>
    cases t with | mix t u =>
    obtain ⟨F',e'⟩ := shown_total (h.free t)
    obtain ⟨G',f'⟩ := shown_total (g.free u)
    exact .mix (i t e') (j u f') ((e'.mix f' (h.free t)).unique e)
  | tensor h g i j =>
    cases t with | tensor t u =>
    obtain ⟨F',e'⟩ := shown_total (h.free t)
    obtain ⟨G',f'⟩ := shown_total (g.free u)
    exact .tensor (i t e') (j u f') ((e'.tensor f' (h.free t) (g.free u)).unique e)
  | @cut A _ _ _ _ _ _ _ h g c i j =>
    cases t with | cut _ _ t u =>
    obtain ⟨-,a⟩ := List.cons.inj (typed_unique c.left (h.free t))
    obtain ⟨-,b⟩ := List.cons.inj (typed_unique c.right (g.free u))
    subst a; subst b
    obtain ⟨F',e'⟩ := shown_total c.left
    obtain ⟨G',f'⟩ := shown_total c.right
    exact .cut A (i t e') (j u f') ((cut_shown c.left c.right e' f').mpr ⟨_,c,e⟩)

/-- **Graph evaluation and evaluation with completed phases agree.** -/
theorem value_iff (t : LK p L) : Value w p L F ↔ ∃ q, Norm w p q ∧ Shown q F :=
  ⟨Value.lift,fun ⟨_,n,e⟩ => n.project t e⟩

/-- Every derivation has a graph result. -/
theorem value_total (t : LK p L) : ∃ F, Value w p L F := by
  obtain ⟨q,n⟩ := norm_total t
  obtain ⟨F,e⟩ := shown_total (n.free t)
  exact ⟨F,n.project t e⟩

/-- For a cut-free derivation the evaluation has one class. It is the
combinatorial proof of the existing translation. -/
theorem value_free (h : Free p L) : Value w p L F ↔ Shown p F := by
  rw [value_iff h.admitCuts]
  constructor
  · rintro ⟨q,n,e⟩; rwa [← n.idle h.zero]
  · exact fun e => ⟨p,.same h.zero,e⟩

theorem value_print (u : Boundary Γ zs L) (h : Free p L) {Z : Annals Γ} :
    Value w p L (.read zs Z) ↔ (u.print h).cp.toData.Iso Z.toData :=
  (value_free h).trans (shown_iff u h)

/-! ## The correspondence for a given schedule -/

/-- **Correspondence.** Fix a derivation p, a schedule σ of its cuts and
an addressed target. The graph results of p are exactly the translations
of the cut-free derivations that the runs with schedule σ reach. -/
theorem correspondence (t : LK p L) (h : Legal (places p) σ) (u : Boundary Γ zs L)
    {Z : Annals Γ} : Value w p L (.read zs Z) ↔
      ∃ (q : Code) (f : Free q L), Program w p σ q ∧ (u.print f).cp.toData.Iso Z.toData := by
  rw [value_iff t]
  constructor
  · rintro ⟨q,n,e⟩
    exact ⟨q,n.free t,n.program h,(shown_iff u (n.free t)).mp e⟩
  · rintro ⟨q,f,r,e⟩
    exact ⟨q,r.norm f.zero,(shown_iff u f).mpr e⟩

/-- The results of the evaluation lie in the image of cut-free LK. -/
theorem Value.image (h : Value w p L F) (u : Boundary Γ zs L) :
    ∃ Z : Annals Γ, JoinOK Z ∧ F.Iso (.read zs Z) := by
  obtain ⟨q,n,e⟩ := h.lift
  have f := n.free h.typed
  exact ⟨_,(u.print f).joins,e.unique (shown_print u f)⟩

theorem Value.joins (h : Value w p L (.read zs X)) (u : Boundary Γ zs L) : JoinOK X := by
  obtain ⟨Z,j,e⟩ := h.image u
  exact PWS.LKStar.Units.Image.joinOK_of_iso (iso_symm ((Figure.read_iso u).mp e)) j

/-- From a derivation of LK*W all results of LK*W are graphs of LK*W. -/
theorem Value.units (h : Value true p L (.read zs X)) (t : Slim True p L)
    (u : Boundary Γ zs L) : JoinOK X ∧ UnitOK X := by
  obtain ⟨q,n,e⟩ := h.lift
  have f := n.free h.typed
  obtain ⟨σ,l⟩ := some_legal t.judges
  have s := ((n.program l).slim t).free f
  have k := (shown_iff u f).mp e
  exact ⟨h.joins u,PWS.LKStar.Units.Image.unitOK_of_iso k ((strict_iff u f).mpr s).unit⟩

end PWS.LKStar.Units.Structural.Derivation
