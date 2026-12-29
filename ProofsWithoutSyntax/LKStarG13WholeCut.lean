import ProofsWithoutSyntax.LKStarG13WholeImage
import ProofsWithoutSyntax.LKStarUnitECompoundBlank
import ProofsWithoutSyntax.LKStarUnitECompoundWeak
import ProofsWithoutSyntax.LKStarUnitECutImage

/-!
# G13 I2: closure of the test under cut

`reduce_within`: if both inputs of a cut pass the test for H then so does every result, for every
cut formula. This is proved for the two properties with `Fit`: no unused part at all, with or
without Mix, and hollow unused parts for proofs without Mix. `weakReduce_within` is the same for
the relation of LK*W.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.G13.Whole

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural PWS.LKStar.Units.Structural.Compound
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val NetAt)
open PWS.LKStar.Units.Structural.Wide (graph Used Enumerates truth atom graph_atom graph_and
  tensorCount mass bag left right both)
open PWS.LKStar.Units.Structural.Gentzen (graph_truth)
open PWS.LKStar.Units.Structural.Atomic (glue Port Allowed compose signOut graphOf)
open PWS.LKStar.Units.Structural.Compound.Cell
open PWS.LKStar.Units.Image (Annals Signing JoinOK Covers pairs singles joins Collapse)
open PWS.LKStar.Image (iso_symm iso_trans)

variable {H : Formula → Prop} {b : Bool} {x y z : Slot} {l m : Rows} {A : Formula}
  {Γ Δ Ω : ASeq} {i j : Addr} {X : Annals Γ} {Y : Annals Δ} {Z : Annals Ω} {zs : List Addr}

/-! ## The number of Mix rules on rows -/

/-- No Mix, by the exact count of G7e: one link more than conjunctions. -/
def Fair (X : Annals Γ) : Prop := pairs X + singles X = 1 + joins X

def topSum (l : Rows) : ℕ := (l.map fun x => topsOf x.val).sum

@[simp] lemma topSum_cons : topSum (x :: l) = topsOf x.val + topSum l := List.sum_cons
@[simp] lemma topSum_app : topSum (l ++ m) = topSum l + topSum m := by simp [topSum]

lemma topSum_perm (h : l.Perm m) : topSum l = topSum m := (h.map _).sum_eq

lemma gain_eq (l : Rows) : gain l = (ends l).card + topSum l - 2 * weight l := by
  induction l with
  | nil => simp [gain,ends,bag,live,topSum,weight]
  | cons x l ih =>
    have w : weight (x :: l) = mass x.val + weight l := by simp [weight]
    rw [gain_cons,ih,ends_cons,topSum_cons,w,Multiset.card_add,worth]
    push_cast; ring

/-- The first ends. Every link has one. -/
def firsts (l : Rows) : Multiset (Token ℕ) := (ends l).filter fun u => u.2 = false

/-- A link has two ends and no singleton, or one end and one singleton. -/
def Paired (l : Rows) : Prop :=
  (ends l).card + topSum l = 2 * (firsts l).card ∧ ∀ i, (i,true) ∈ ends l → (i,false) ∈ ends l

lemma paired_of (e : ends l = ends m) (t : topSum l = topSum m) (h : Paired m) : Paired l := by
  unfold Paired firsts at *
  rwa [e,t]

lemma tops_par : topsOf (par x y).val = topsOf x.val + topsOf y.val := by
  cases x <;> cases y <;> simp [par,Cell.val,topsOf,left,right,both,tops]

lemma tops_add (h : AddCell x y z) : topsOf z.val = topsOf x.val + topsOf y.val := by
  cases h with
  | left y => exact (Nat.zero_add _).symm
  | right x => rfl
  | plus A s t => exact tops_glue A s t

lemma tops_join (v w : Val ℕ) : topsOf (hit (Perm.andVal v w)).val =
    topsOf (hit v).val + topsOf (hit w).val := by
  change tops (conj v.1 w.1) (Expansion.one (v.2,w.2) : Expansion _) = _
  simp [tops,Expansion.one,Cell.val,topsOf]

lemma paired_app (h : Paired l) (k : Paired m) : Paired (l ++ m) := by
  obtain ⟨a,c⟩ := h
  obtain ⟨d,e⟩ := k
  refine ⟨?_,fun i n => ?_⟩
  · simp only [firsts,ends_app,topSum_app,Multiset.filter_add,Multiset.card_add] at a d ⊢
    omega
  · rw [ends_app,Multiset.mem_add] at n ⊢
    exact n.imp (c i) (e i)

lemma factor_paired (h : Factor l) : Paired l := by
  induction h with
  | one i =>
    have e : ends [hit (truth i)] = {(i,false)} := by
      rw [ends_cons]
      change (graph (truth i)).support + _ = _
      rw [graph_truth]; rfl
    refine ⟨?_,?_⟩
    · rw [firsts,e]; rfl
    · rw [e]; intro j h; simp at h
  | ax a i =>
    have e : ends [hit (atom a false i),hit (atom a true i)] = {(i,false),(i,true)} := by
      rw [ends_cons,ends_cons]
      change (graph (atom a false i)).support + ((graph (atom a true i)).support + _) = _
      rw [graph_atom,graph_atom]; rfl
    refine ⟨?_,?_⟩
    · rw [firsts,e]; rfl
    · rw [e]; intro j h
      simp only [Multiset.insert_eq_cons,Multiset.mem_cons,Multiset.mem_singleton,Prod.mk.injEq,
        Bool.true_eq_false,and_false,and_true,false_or] at h
      subst h; simp
  | @perm l m p _ ih =>
    have e : ends m = ends l := by
      unfold ends bag
      exact ((p.filterMap Cell.val).map _).sum_eq.symm
    exact paired_of e (topSum_perm p.symm) ih
  | gap A _ ih => exact paired_of (by simp [Cell.draw]) (by simp [Cell.val,topsOf]) ih
  | par _ ih =>
    refine paired_of ?_ ?_ ih
    · simp [par_draw,support_fork,add_assoc]
    · simp only [topSum_cons,tops_par,add_assoc]
  | sum a _ _ _ ih =>
    refine paired_of ?_ ?_ ih
    · simp [a.draw,support_merge,add_assoc]
    · simp only [topSum_cons,tops_add a,add_assoc]
  | @tensor a c l m _ _ i j =>
    refine paired_of (m:=(hit a :: l) ++ (hit c :: m)) ?_ ?_ (paired_app i j)
    · rw [ends_cons,ends_app,ends_app,ends_cons,ends_cons]
      change (graph (Perm.andVal a c)).support + _ = _
      rw [graph_and,support_fork]
      change _ = (graph a).support + _ + ((graph c).support + _)
      ac_rfl
    · rw [topSum_cons,topSum_app,topSum_app,topSum_cons,topSum_cons,tops_join]
      omega
  | mix _ _ i j => exact paired_app i j

lemma wires_firsts (s : Sound l) : (wires l).card = (firsts l).card := by
  obtain ⟨_,c⟩ := factor_paired s.factor
  have n : (firsts l).Nodup := s.nd.filter _
  have e : wires l = (firsts l).toFinset.image Prod.fst := by
    ext i
    simp only [wires,firsts,Finset.mem_image,Multiset.mem_toFinset,Multiset.mem_filter]
    constructor
    · rintro ⟨⟨k,_|_⟩,m,rfl⟩
      · exact ⟨_,⟨m,rfl⟩,rfl⟩
      · exact ⟨_,⟨c _ m,rfl⟩,rfl⟩
    · rintro ⟨u,⟨m,_⟩,rfl⟩
      exact ⟨u,m,rfl⟩
  rw [e,Finset.card_image_of_injOn,Multiset.toFinset_card_of_nodup n]
  rintro ⟨p,q⟩ hp ⟨r,t⟩ hr (h : p = r)
  have hp := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hp)).2
  have hr := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hr)).2
  exact Prod.ext h (hp.trans hr.symm)

theorem fair_rows (v : View X zs l) (hi : Perm.Incomp Γ) (e : Enumerates Γ zs) (s : Sound l) :
    Fair X ↔ gain l = 2 := by
  have p := (factor_paired s.factor).1
  have w := wires_firsts s
  rw [Fair,v.colours e.1,v.joins hi e s,gain_eq]
  omega

/-! ## Results of a calculation -/

/-- The image test, the test for H and, if b is true, no Mix. -/
structure Within (H : Formula → Prop) (b : Bool) (X : Annals Γ) : Prop where
  joins : JoinOK X
  unused : Unused H X
  fair : b = true → Fair X

theorem large_within (n : Fit H b) (f : Frame Γ Δ Ω i j A) (tx : Perm.Incomp Γ)
    (ty : Perm.Incomp Δ) (tz : Perm.Incomp Ω) (hx : Within H b X) (hy : Within H b Y)
    (r : Large graphs i j X Y Z) : Within H b Z := by
  obtain ⟨zs,ws,x,l,y,m,p,q,e,d,u,s,v,t,k,w⟩ := r
  have g : y.ty = x.ty.dual := by rw [(f.tail e u.1).1,(f.swap.tail d v.1).1]
  have so := (graph_safe k g s t).2.2
  rw [graph_forest] at k
  have fx := (view_unused u tx e s).mp hx.unused
  have fy := (view_unused v ty d t).mp hy.unused
  obtain ⟨L,M,G⟩ := calculate_likes n k g (fx _ (List.mem_cons_self ..))
    (fy _ (List.mem_cons_self ..)) s t (fun hb => (fair_rows u tx e s).mp (hx.fair hb))
    (fun hb => (fair_rows v ty d t).mp (hy.fair hb))
  have en := f.enumerates e d
  refine ⟨w.join tz en so,(view_unused w tz en so).mpr fun x n => ?_,
    fun hb => (fair_rows w tz en so).mpr (G hb)⟩
  exact (List.mem_append.mp n).elim
    (L.filled (fun x m => fx x (List.mem_cons_of_mem _ m)) x)
    (M.filled (fun x m => fy x (List.mem_cons_of_mem _ m)) x)

/-! ## A literal cut formula -/

lemma whole_grow {ι μ : Type} (f : ι → Expansion μ) {A : Formula} (t : Tree ι A) :
    WholeTree H A (Atomic.grow f A t) ↔ WholeTree H A t := by
  induction A with
  | lit | top => exact Iff.rfl
  | bot => exact Empty.elim t
  | conj A B i j =>
    change (∀ w ∈ Multiset.map _ t.terms,_) ↔ _
    rw [Multiset.forall_mem_map_iff]
    exact forall₂_congr fun w _ => and_congr (i w.1) (j w.2)
  | disj A B i j =>
    cases t with
    | left s => exact and_congr (i s) Iff.rfl
    | right s => exact and_congr Iff.rfl (j s)
    | both s u => exact and_congr (i s) (j u)

lemma whole_glue {μ : Type} {A : Formula} {s t : Tree μ A} (h : WholeTree H A s)
    (k : WholeTree H A t) : WholeTree H A (Atomic.glue A s t) := by
  induction A with
  | lit | top => trivial
  | bot => exact Empty.elim s
  | conj A B => exact fun w m => (Multiset.mem_add.mp m).elim (h w) (k w)
  | disj A B i j =>
    cases s <;> cases t
    · exact ⟨i h.1 k.1,h.2⟩
    · exact ⟨h.1,k.2⟩
    · exact ⟨i h.1 k.1,k.2⟩
    · exact ⟨k.1,h.2⟩
    · exact ⟨h.1,j h.2 k.2⟩
    · exact ⟨k.1,j h.2 k.2⟩
    · exact ⟨i h.1 k.1,h.2⟩
    · exact ⟨h.1,j h.2 k.2⟩
    · exact ⟨i h.1 k.1,j h.2 k.2⟩

lemma whole_combine {I μ : Type} {A : Formula} {f : I → Tree μ A} (h : ∀ i, WholeTree H A (f i)) :
    ∀ l : List I, l ≠ [] → ∃ t, Atomic.combineTrees A f l = some t ∧ WholeTree H A t
  | [],n => (n rfl).elim
  | i :: l,_ => by
    refine ⟨_,rfl,?_⟩
    cases e : Atomic.combineTrees A f l with
    | none => exact h i
    | some t =>
      have n : l ≠ [] := fun n => by subst n; cases e
      obtain ⟨u,b,w⟩ := whole_combine h l n
      obtain rfl := Option.some.inj (e.symm.trans b)
      exact whole_glue (h i) w

theorem compose_unused {L R : Port} (h : Atomic.Frame L R Ω) (ok : Allowed L R)
    (live : Nonempty L.Hit) (jx : JoinOK L.X) (jy : JoinOK R.X) (ux : Unused H L.X)
    (uy : Unused H R.X) : Unused H (compose h ok) := by
  obtain ⟨N,l⟩ := Atomic.decode L.d jx
  obtain ⟨M,r⟩ := Atomic.decode R.d jy
  have hN := (unused_decoded l).mp ux
  have hM := (unused_decoded r).mp uy
  have ne : (Finset.univ : Finset {i // L.used i}).toList ≠ [] := by
    obtain ⟨i⟩ := live
    intro e
    have := Finset.mem_toList.mpr (Finset.mem_univ i)
    rw [e] at this
    cases this
  refine (unused_decoded (Atomic.substitute_decodes' h ok l r)).mpr fun z A m => ?_
  rcases h.cover (z:=z) (by rw [m]; simp) with ⟨n,k⟩|⟨n,k⟩
  · have g : L.Γ z = some A := (h.left n k).symm.trans m
    have off : (if z = R.x then none else M z) = none :=
      Atomic.off_context r (h.apart n k)
    rcases hN z A g with ⟨e,w⟩|⟨v,e,w⟩
    · refine .inl ⟨?_,w⟩
      simp only [Atomic.substitute,ite_eq_right n,e,off,Option.map_none,Option.bind_none,
        Option.none_or]
    · refine .inr ⟨⟨v.1,Atomic.grow (Atomic.allocate ok l r).replace v.1 v.2⟩,?_,
        (whole_grow _ v.2).mpr w⟩
      simp only [Atomic.substitute,ite_eq_right n,e,Option.map_some,Option.some_or]
  · have g : R.Γ z = some A := (h.right n k).symm.trans m
    have off : (if z = L.x then none else N z) = none :=
      Atomic.off_context l (h.swap.apart n k)
    rcases hM z A g with ⟨e,w⟩|⟨v,e,w⟩
    · refine .inl ⟨?_,w⟩
      simp only [Atomic.substitute,ite_eq_right n,e,off,Option.map_none,Option.bind_none,
        Option.none_or]
    · obtain ⟨t,b,c⟩ := whole_combine
        (fun i => (whole_grow (H:=H) (Atomic.fresh (D:=L.used) i) v.2).mpr w) _ ne
      refine .inr ⟨⟨v.1,t⟩,?_,c⟩
      simp only [Atomic.substitute,ite_eq_right n,off,Option.map_none,Option.none_or,e,
        Option.bind_some,Atomic.copied,b,Option.map_some]

lemma compose_fair {L R : Port} (h : Atomic.Frame L R Ω) (ok : Allowed L R) (jx : JoinOK L.X)
    (jy : JoinOK R.X) (px : Fair L.X) (py : Fair R.X) : Fair (compose h ok) := by
  unfold Fair at *
  have e := Atomic.compose_colours h ok
  rw [px,py,Nat.mul_add,Nat.mul_one] at e
  rw [Atomic.compose_joins h ok jx jy]
  omega

lemma literal_hit (n : Fit H b) {a : ℕ} {s : Bool} (e : Γ i = some (lit a s)) (u : Unused H X) :
    ¬ Blank X i := by
  intro k
  refine n.lit a s ((plain_none ?_).mp (u i _ e))
  exact Set.eq_empty_iff_forall_notMem.mpr fun x m => k x (Units.Image.hit_row.mp m)

theorem compose_within (n : Fit H b) {L R : Port} (h : Atomic.Frame L R Ω) (ok : Allowed L R)
    (hx : Within H b L.X) (hy : Within H b R.X) : Within H b (compose h ok) := by
  have live : Nonempty L.Hit := by
    by_contra k
    exact literal_hit n L.lit hx.unused (hit_blank.mp k)
  exact ⟨Atomic.compose_joinOK h ok hx.joins hy.joins,
    compose_unused h ok live hx.joins hy.joins hx.unused hy.unused,
    fun hb => compose_fair h ok hx.joins hy.joins (hx.fair hb) (hy.fair hb)⟩

/-! ## Every cut formula -/

lemma fair_iso {X' : Annals Γ} (e : X.toData.Iso X'.toData) : Fair X ↔ Fair X' := by
  unfold Fair
  rw [Units.Image.pairs,Units.Image.singles,Units.Image.countLabel_iso e,
    Units.Image.countLabel_iso e,Units.Image.joins_iso e]
  rfl

lemma Within.iso {X' : Annals Γ} (h : Within H b X) (e : X.toData.Iso X'.toData) :
    Within H b X' :=
  ⟨Units.Image.joinOK_of_iso e h.joins,(unused_iso e).mp h.unused,
    fun hb => (fair_iso e).mp (h.fair hb)⟩

/-- **The test is closed under cut**, for every cut formula and every result in full LK. -/
theorem reduce_within (n : Fit H b) (f : Frame Γ Δ Ω i j A) (tx : Target Γ) (ty : Target Δ)
    (tz : Perm.Incomp Ω) (hx : Within H b X) (hy : Within H b Y) (r : Reduce f X Y Z) :
    Within H b Z := by
  cases A with
  | lit a s =>
    rcases r with ⟨k,e⟩|⟨k,e⟩
    · exact (compose_within n (f.atom X Y) k hx hy).iso e
    · exact (compose_within n (f.atom X Y).swap k hy hx).iso e
  | top =>
    exact large_within n f tx.inc ty.inc tz hx hy
      ((large_iff f tx ty hx.joins hy.joins (.inr (falsehood_blank f.second Y))).mpr r)
  | bot =>
    exact large_within n f tx.inc ty.inc tz hx hy
      ((large_iff f tx ty hx.joins hy.joins (.inl (falsehood_blank f.first X))).mpr r)
  | conj | disj => exact large_within n f tx.inc ty.inc tz hx hy r

/-! ## The weak calculus -/

/-- There are at least as many links as in a proof without Mix. -/
theorem fair_low (a : Target Γ) (h : JoinOK X) : 1 + joins X ≤ pairs X + singles X := by
  obtain ⟨zs,e⟩ := Wide.enumerate a.fin
  obtain ⟨l,v,s⟩ := present a.inc e h
  have g := factor_low s.factor
  have p := (factor_paired s.factor).1
  have w := wires_firsts s
  rw [v.colours e.1,v.joins a.inc e s]
  rw [gain_eq] at g
  omega

/-- A proof without Mix has no twins to remove, so its collapse is without Mix as well. -/
theorem fair_collapse {U : Annals Ω} (a : Target Ω) (h : Collapse U Z) (j : JoinOK U)
    (g : Fair U) : Fair Z := by
  have k := h.joinOK.mpr j
  have low := fair_low a k
  have e := h.joins k
  have p := h.1.pairs
  have q := h.1.singles
  unfold Fair at *
  omega

theorem weakReduce_within (n : Fit H b) (f : Frame Γ Δ Ω i j A) (tx : Target Γ) (ty : Target Δ)
    (tz : Target Ω) (hx : Within H b X) (hy : Within H b Y) (r : WeakReduce f X Y Z) :
    Within H b Z := by
  obtain ⟨U,r,c⟩ := r
  have u := reduce_within n f tx ty tz.inc hx hy r
  exact ⟨c.joinOK.mpr u.joins,(unused_collapse c).mp u.unused,
    fun hb => fair_collapse tz c u.joins (u.fair hb)⟩

/-! ## The three readings, first the closed ones -/

/-- **Strict reading.** Without any weakening the results are without weakening. Mix is allowed. -/
theorem strict_cut (f : Frame Γ Δ Ω i j A) (tx : Target Γ) (ty : Target Δ) (tz : Perm.Incomp Ω)
    (jx : JoinOK X) (jy : JoinOK Y) (ux : Unused Never X) (uy : Unused Never Y)
    (r : Reduce f X Y Z) : JoinOK Z ∧ Unused Never Z :=
  let h := reduce_within (fit_never false) f tx ty tz ⟨jx,ux,nofun⟩ ⟨jy,uy,nofun⟩ r
  ⟨h.joins,h.unused⟩

/-- Without Mix in the inputs there is none in a result. -/
theorem strict_fair (f : Frame Γ Δ Ω i j A) (tx : Target Γ) (ty : Target Δ) (tz : Perm.Incomp Ω)
    (jx : JoinOK X) (jy : JoinOK Y) (ux : Unused Never X) (uy : Unused Never Y)
    (px : Fair X) (py : Fair Y) (r : Reduce f X Y Z) : Fair Z :=
  (reduce_within (fit_never true) f tx ty tz ⟨jx,ux,fun _ => px⟩ ⟨jy,uy,fun _ => py⟩ r).fair rfl

/-- The same two statements for LK*W, whose results have no twins. -/
theorem strict_weak (f : Frame Γ Δ Ω i j A) (tx : Target Γ) (ty : Target Δ) (tz : Target Ω)
    (jx : JoinOK X) (jy : JoinOK Y) (ux : Unused Never X) (uy : Unused Never Y)
    (r : WeakReduce f X Y Z) : JoinOK Z ∧ Unused Never Z ∧ (Fair X → Fair Y → Fair Z) :=
  let h := weakReduce_within (fit_never false) f tx ty tz ⟨jx,ux,nofun⟩ ⟨jy,uy,nofun⟩ r
  ⟨h.joins,h.unused,fun px py => (weakReduce_within (fit_never true) f tx ty tz
    ⟨jx,ux,fun _ => px⟩ ⟨jy,uy,fun _ => py⟩ r).fair rfl⟩

/-- In the strict reading no root is ⊥, so there is no cut on a constant. -/
theorem strict_root (u : Unused Never X) (e : Γ i = some A) : A ≠ bot := by
  rintro rfl
  obtain ⟨x,m⟩ := unused_covers u i (by rw [e]; simp)
  exact falsehood_blank e X x m

/-- **Hollow reading, without Mix.** Let only formulas be unused that no proof can use. Then the
same holds for every result, and there is no Mix in it. -/
theorem hollow_cut_fair (f : Frame Γ Δ Ω i j A) (tx : Target Γ) (ty : Target Δ) (tz : Perm.Incomp Ω)
    (jx : JoinOK X) (jy : JoinOK Y) (ux : Unused Hollow X) (uy : Unused Hollow Y)
    (px : Fair X) (py : Fair Y) (r : Reduce f X Y Z) : JoinOK Z ∧ Unused Hollow Z ∧ Fair Z :=
  let h := reduce_within fit_hollow f tx ty tz ⟨jx,ux,fun _ => px⟩ ⟨jy,uy,fun _ => py⟩ r
  ⟨h.joins,h.unused,h.fair rfl⟩

theorem hollow_weak_fair (f : Frame Γ Δ Ω i j A) (tx : Target Γ) (ty : Target Δ) (tz : Target Ω)
    (jx : JoinOK X) (jy : JoinOK Y) (ux : Unused Hollow X) (uy : Unused Hollow Y)
    (px : Fair X) (py : Fair Y) (r : WeakReduce f X Y Z) :
    JoinOK Z ∧ Unused Hollow Z ∧ Fair Z :=
  let h := weakReduce_within fit_hollow f tx ty tz ⟨jx,ux,fun _ => px⟩ ⟨jy,uy,fun _ => py⟩ r
  ⟨h.joins,h.unused,h.fair rfl⟩

end PWS.LKStar.Units.Structural.G13.Whole
