import ProofsWithoutSyntax.LKStarUnitECompoundFreeCell

/-! G7e. The unit-free calculation embeds in the one with units, and every
calculation between embedded slots comes from the unit-free one. The only
clause without a unit-free counterpart is the axiom for truth, whose slot
has the wrong type. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Compound

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val NetAt)
open Cell

/-! ## The formulas of both outputs

This holds for raw slots, without any condition on the graphs. -/

def Typed (R : Cut) : Prop :=
  ∀ {x l y m p q}, R x l y m p q → y.ty = x.ty.dual → ctx p = ctx l ∧ ctx q = ctx m

variable {R : Cut} {A : Formula} {x y z u v : Slot} {l m d e f p q k r : Rows} {w : Marks}

lemma Chain.typed (s : Typed R) (h : Chain R x l y m u v d p q e)
    (a : u.ty = x.ty.dual) (b : v.ty = y.ty.dual) :
    ctx p = ctx l ∧ ctx q = ctx m ∧ ctx e = ctx d := by
  obtain ⟨g,w,t,i,j,o⟩ := h
  obtain ⟨c,n⟩ := s i a
  simp only [ctx_cons,List.cons.injEq] at n
  obtain ⟨h,g⟩ := s j (n.1.trans b)
  simp only [ctx_app] at g
  refine ⟨o,h,?_⟩
  rw [o,c] at g
  exact (List.append_cancel_left g).trans n.2

lemma Orders.typed (s : Typed R) (h : Orders R x l y m u v d p q e)
    (a : u.ty = x.ty.dual) (b : v.ty = y.ty.dual) :
    ctx p = ctx l ∧ ctx q = ctx m ∧ ctx e = ctx d := by
  rcases h with h|h
  · exact h.typed s a b
  · obtain ⟨i,j,k⟩ := h.typed s b a
    exact ⟨j,i,k⟩

lemma Principal.duals (e : z = par u v) (a : z.ty = (conj x.ty y.ty).dual) :
    u.ty = x.ty.dual ∧ v.ty = y.ty.dual := by
  subst z
  rw [par_ty] at a
  exact Formula.disj.inj a

lemma Principal.typed (s : Typed R) (h : Principal R x l d y m e z f p k)
    (a : z.ty = (conj x.ty y.ty).dual) :
    ctx p = ctx l ++ ctx m ∧ ctx k = ctx f := by
  obtain ⟨u,v,g,q,b,c,t,n,j,o,i,r,rfl,F,G⟩ := h
  obtain ⟨hu,hv⟩ := Principal.duals j a
  refine ⟨by rw [ctx_app,i,r],?_⟩
  rw [G.types.1,G.types.2,(o.typed s hu hv).2.2]

lemma Rejoin.typed (h : Rejoin x l d y m e z p k) :
    z.ty = conj x.ty y.ty ∧ ctx p = ctx l ++ ctx m ∧ ctx k = ctx d := by
  obtain ⟨a,b,c,g,s,i,j,n,_,rfl,F⟩ := h
  refine ⟨by simpa only [ty_rename] using s.types.1,by rw [ctx_app,i,n],?_⟩
  rw [F.types.1,j]

lemma Parallel.typed (h : Parallel l d m e p k) : ctx p = ctx l ++ ctx m ∧ ctx k = ctx d := by
  obtain ⟨rfl,F⟩ := h
  exact ⟨by rw [ctx_app,ctx_tag,ctx_tag],by rw [F.types.1,ctx_tag]⟩

theorem Sweep.typed (h : Sweep forest R A z f w p k) (s : Typed R) (a : z.ty = A.dual) :
    ctx p = ctx (stay w) ∧ ctx k = ctx f := by
  induction h with
  | one | ax => exact ⟨rfl,ctx_blanks _⟩
  | plugL _ e | plugR _ e => subst A; exact ⟨congrArg (fun v => [v]) a,rfl⟩
  | perm e _ ih => exact ⟨e.spec.2,ih.2⟩
  | gap B _ ih => exact ⟨congrArg (List.cons B) ih.1,ih.2⟩
  | @par x y u v w l d _ ih =>
    obtain ⟨h,e⟩ := ih
    simp only [stay_false,ctx_cons,List.cons.injEq] at h
    refine ⟨?_,e⟩
    simp only [forest,stay_false,ctx_cons,par_ty,h.1,h.2.1,h.2.2]
  | @sum x y u b c v w l d e g _ ih =>
    change AddCell x y u at e
    change AddCell b c v at g
    obtain ⟨h,r⟩ := ih
    simp only [stay_false,ctx_cons,List.cons.injEq] at h
    exact ⟨congrArg₂ List.cons (g.types.2.trans (h.1.trans e.types.2.symm)) h.2.2,r⟩
  | split _ _ ih => exact ih
  | mix _ _ g i r =>
    obtain ⟨u,v⟩ := Parallel.typed g
    exact ⟨by rw [u,stay_app,ctx_app,i.1,r.1],v.trans i.2⟩
  | @tensor b c x y u w t l m d e p k _ _ g i r =>
    obtain ⟨hx,hd⟩ := i
    obtain ⟨hy,_⟩ := r
    simp only [stay_false,ctx_cons,List.cons.injEq] at hx hy
    obtain ⟨hu,hp,hk⟩ := Rejoin.typed g
    refine ⟨?_,hk.trans hd⟩
    rw [stay_false,stay_app,ctx_cons,ctx_cons,hu,hx.1,hy.1,hp,ctx_app,hx.2,hy.2]
    rfl
  | @fire b c x y w t l m d e p k eq _ _ g i r =>
    obtain ⟨hx,_⟩ := i
    obtain ⟨hy,_⟩ := r
    simp only [stay_false,ctx_cons,List.cons.injEq] at hx hy
    have hz : z.ty = (conj x.ty y.ty).dual := by
      rw [hx.1,hy.1]; exact a.trans (congrArg dual eq.symm)
    obtain ⟨hp,hk⟩ := Principal.typed s g hz
    exact ⟨by rw [stay_true,stay_app,hp,ctx_app,hx.2,hy.2],hk⟩

lemma quiet_stay (l : Rows) : stay (quiet l) = l := by
  induction l with
  | nil => rfl
  | cons x l ih => exact congrArg (List.cons x) ih

lemma Receive.typed (s : Typed R) : Typed (Receive forest R) := by
  intro x l y m p q h a
  obtain ⟨i,j⟩ := h.2.typed s a
  exact ⟨by rw [i,stay_true,quiet_stay],j⟩

theorem run_typed (n : ℕ) : Typed (run forest n) := by
  induction n with
  | zero => exact fun h _ => h.elim
  | succ n ih =>
    intro x l y m p q h a
    cases h with
    | erase e => cases e <;> exact ⟨by simp,by simp⟩
    | left _ _ e => exact Receive.typed ih e a
    | right _ _ e => exact (Receive.typed ih e (turn a)).symm

namespace Free

open PWS.LKStar.Units.UnitFree (formula)
open PWS.LKStar.Units.Image (shape)

abbrev FSlot := PWS.LKStar.Compound.Slot
abbrev FRows := PWS.LKStar.Compound.Rows
abbrev FMarks := PWS.LKStar.Compound.Marks
abbrev FCut := PWS.LKStar.Compound.Cut

/-! ## Literals only -/

def Pure : Formula → Prop
  | .lit .. => True
  | .top | .bot => False
  | .conj A B | .disj A B => Pure A ∧ Pure B

lemma pure_formula (A : LKStar.Formula) : Pure (formula A) := by
  induction A with
  | lit => trivial
  | conj _ _ i j | disj _ _ i j => exact ⟨i,j⟩

lemma formula_shape {A : Formula} (h : Pure A) : formula (shape A) = A := by
  induction A with
  | lit => rfl
  | top | bot => exact h.elim
  | conj _ _ i j | disj _ _ i j => exact congrArg₂ _ (i h.1) (j h.2)

lemma pure_dual {A : Formula} (h : Pure A) : Pure A.dual := by
  induction A with
  | lit => trivial
  | top | bot => exact h.elim
  | conj _ _ i j | disj _ _ i j => exact ⟨i h.1,j h.2⟩

def Clean (l : Rows) : Prop := ∀ A ∈ ctx l, Pure A

lemma Clean.of (h : Clean l) (e : ctx m = ctx l) : Clean m := by unfold Clean; rwa [e]
lemma clean_cons : Clean (x :: l) ↔ Pure x.ty ∧ Clean l := List.forall_mem_cons
lemma clean_app : Clean (l ++ m) ↔ Clean l ∧ Clean m := by
  unfold Clean
  rw [ctx_app]
  exact List.forall_mem_append

/-! ## Marks -/

abbrev marks (w : FMarks) : Marks := w.map (Prod.map cell id)
abbrev unmarks (w : Marks) : FMarks := w.map (Prod.map plain id)

lemma cells_route {w t : FMarks} {l m : FRows} (h : PWS.LKStar.Compound.Route w t l m) :
    Route (marks w) (marks t) (cells l) (cells m) := by
  obtain ⟨a,b,p,s,rfl,rfl,rfl,rfl⟩ := h
  refine ⟨a.map (Prod.map (Prod.map cell id) (Option.map cell)),
    b.map (Prod.map (Prod.map cell id) (Option.map cell)),p.map _,?_,?_,?_,?_,?_⟩
  · rw [List.forall_mem_map]
    rintro ⟨⟨x,r⟩,o⟩ i
    have t := s _ i
    cases o with
    | none => exact t
    | some y => exact ⟨t.1,by simpa only [Prod.map_apply,cell_ty] using congrArg formula t.2⟩
  · simp only [marks,List.map_map]; rfl
  · simp only [marks,List.map_map]; rfl
  · simp only [cells,List.filterMap_map,List.map_filterMap]; rfl
  · simp only [cells,List.filterMap_map,List.map_filterMap]; rfl

lemma plains_route {w t : Marks} {l m : Rows} (h : Route w t l m) :
    PWS.LKStar.Compound.Route (unmarks w) (unmarks t) (plains l) (plains m) := by
  obtain ⟨a,b,p,s,rfl,rfl,rfl,rfl⟩ := h
  refine ⟨a.map (Prod.map (Prod.map plain id) (Option.map plain)),
    b.map (Prod.map (Prod.map plain id) (Option.map plain)),p.map _,?_,?_,?_,?_,?_⟩
  · rw [List.forall_mem_map]
    rintro ⟨⟨x,r⟩,o⟩ i
    have t := s _ i
    cases o with
    | none => exact t
    | some y => exact ⟨t.1,by simpa only [Prod.map_apply,plain_ty] using congrArg shape t.2⟩
  · simp only [unmarks,List.map_map]; rfl
  · simp only [unmarks,List.map_map]; rfl
  · simp only [plains,List.filterMap_map,List.map_filterMap]; rfl
  · simp only [plains,List.filterMap_map,List.map_filterMap]; rfl

lemma route_mem {w t : Marks} (h : Route w t l m) (i) : i ∈ w ↔ i ∈ t := by
  obtain ⟨a,b,p,_,rfl,rfl,_,_⟩ := h
  exact (p.map _).mem_iff

/-! ## Joining the residual rows -/

lemma cells_app (l m : FRows) : cells (l ++ m) = cells l ++ cells m := List.map_append
lemma plains_app (l m : Rows) : plains (l ++ m) = plains l ++ plains m := List.map_append

lemma cells_spin {x y z : FSlot} {l m p : FRows} (h : PWS.LKStar.Compound.Spin x l y m z p) :
    Spin (cell x) (cells l) (cell y) (cells m) (cell z) (cells p) := by
  cases h with
  | join a b => rw [cells_app]; exact .join (val a) (val b) _ _
  | left A q =>
    rw [cells_app]
    change Spin (gap _) _ _ _ (gap (conj (formula A) (formula y.ty))) _
    rw [← cell_ty]
    exact .left _ (cells_prune q)
  | right B q =>
    rw [cells_app]
    change Spin _ _ (gap _) _ (gap (conj (formula x.ty) (formula B))) _
    rw [← cell_ty]
    exact .right _ (cells_prune q)

lemma plains_spin (h : Spin x l y m z p) :
    PWS.LKStar.Compound.Spin (plain x) (plains l) (plain y) (plains m) (plain z) (plains p) := by
  cases h with
  | join a b => rw [plains_app]; exact .join (unval a) (unval b) _ _
  | left A q =>
    rw [plains_app]
    change PWS.LKStar.Compound.Spin (.gap _) _ _ _ (.gap (.conj (shape A) (shape y.ty))) _
    rw [← plain_ty]
    exact .left _ (plains_prune q)
  | right B q =>
    rw [plains_app]
    change PWS.LKStar.Compound.Spin _ _ (.gap _) _ (.gap (.conj (shape x.ty) (shape B))) _
    rw [← plain_ty]
    exact .right _ (plains_prune q)

lemma cells_eq {l m : FRows} (h : PWS.LKStar.Compound.ctx l = PWS.LKStar.Compound.ctx m) :
    ctx (cells l) = ctx (cells m) := by rw [cells_ctx,cells_ctx,h]

lemma plains_eq (h : ctx l = ctx m) :
    PWS.LKStar.Compound.ctx (plains l) = PWS.LKStar.Compound.ctx (plains m) := by
  rw [plains_ctx,plains_ctx,h]

lemma cells_rejoin {x y z : FSlot} {l d m e p k : FRows}
    (h : PWS.LKStar.Compound.Rejoin x l d y m e z p k) :
    Rejoin (cell x) (cells l) (cells d) (cell y) (cells m) (cells e) (cell z) (cells p) (cells k) := by
  obtain ⟨a,b,c,g,s,i,j,n,o,rfl,F⟩ := h
  refine ⟨cells a,cells b,cells c,cells g,?_,cells_eq i,cells_eq j,cells_eq n,cells_eq o,
    List.map_append,cells_fold F⟩
  have k := cells_spin s
  simp only [cells,List.map_append] at k ⊢
  simpa only [← cells_tag,← cell_rename] using! k

lemma plains_rejoin (h : Rejoin x l d y m e z p k) :
    PWS.LKStar.Compound.Rejoin (plain x) (plains l) (plains d) (plain y) (plains m) (plains e)
      (plain z) (plains p) (plains k) := by
  obtain ⟨a,b,c,g,s,i,j,n,o,rfl,F⟩ := h
  refine ⟨plains a,plains b,plains c,plains g,?_,plains_eq i,plains_eq j,plains_eq n,plains_eq o,
    List.map_append,plains_fold F⟩
  have k := plains_spin s
  simp only [plains,List.map_append] at k ⊢
  simpa only [← plains_tag,← plain_rename] using! k

lemma cells_parallel {l d m e p k : FRows} (h : PWS.LKStar.Compound.Parallel l d m e p k) :
    Parallel (cells l) (cells d) (cells m) (cells e) (cells p) (cells k) := by
  obtain ⟨rfl,F⟩ := h
  refine ⟨?_,?_⟩
  · rw [cells_app]; exact congrArg₂ _ (cells_tag _ _) (cells_tag _ _)
  · have k := cells_fold F
    rwa [cells_tag,cells_tag] at k

lemma plains_parallel (h : Parallel l d m e p k) :
    PWS.LKStar.Compound.Parallel (plains l) (plains d) (plains m) (plains e) (plains p) (plains k) := by
  obtain ⟨rfl,F⟩ := h
  refine ⟨?_,?_⟩
  · rw [plains_app]; exact congrArg₂ _ (plains_tag _ _) (plains_tag _ _)
  · have k := plains_fold F
    rwa [plains_tag,plains_tag] at k

/-! ## The two subcuts -/

def Lifts (R : FCut) (S : Cut) : Prop := ∀ {x l y m p q}, R x l y m p q →
  S (cell x) (cells l) (cell y) (cells m) (cells p) (cells q)

/-- The converse is claimed only between dual ports and for slots without
constants. -/
def Reads (S : Cut) (R : FCut) : Prop := ∀ {x l y m p q}, S x l y m p q →
  y.ty = x.ty.dual → Clean (x :: l) → Clean (y :: m) →
    R (plain x) (plains l) (plain y) (plains m) (plains p) (plains q)

variable {S : FCut}

lemma cells_chain {x y u v : FSlot} {l m d p q e : FRows} (s : Lifts S R)
    (h : PWS.LKStar.Compound.Chain S x l y m u v d p q e) :
    Chain R (cell x) (cells l) (cell y) (cells m) (cell u) (cell v) (cells d)
      (cells p) (cells q) (cells e) := by
  obtain ⟨a,w,b,i,j,c⟩ := h
  refine ⟨cells a,cell w,cells b,s i,?_,cells_eq c⟩
  have k := s j
  simpa only [cells,List.map_append] using k

lemma plains_chain (s : Reads R S) (t : Typed R) (h : Chain R x l y m u v d p q e)
    (a : u.ty = x.ty.dual) (b : v.ty = y.ty.dual) (cx : Clean (x :: l)) (cy : Clean (y :: m))
    (cd : Clean d) :
    PWS.LKStar.Compound.Chain S (plain x) (plains l) (plain y) (plains m) (plain u) (plain v)
      (plains d) (plains p) (plains q) (plains e) := by
  obtain ⟨g,w,r,i,j,c⟩ := h
  obtain ⟨hg,n⟩ := t i a
  have pu : Pure u.ty := a ▸ pure_dual (clean_cons.mp cx).1
  have pv : Pure v.ty := b ▸ pure_dual (clean_cons.mp cy).1
  have cu : Clean (u :: v :: d) := clean_cons.mpr ⟨pu,clean_cons.mpr ⟨pv,cd⟩⟩
  have cw : Clean (w :: r) := (clean_cons.mpr ⟨pv,cd⟩).of n
  simp only [ctx_cons,List.cons.injEq] at n
  refine ⟨plains g,plain w,plains r,s i a cx cu,?_,plains_eq c⟩
  have k := s j (n.1.trans b) cy (clean_cons.mpr ⟨(clean_cons.mp cw).1,clean_app.mpr
    ⟨(clean_cons.mp cx).2.of hg,(clean_cons.mp cw).2⟩⟩)
  simpa only [plains,List.map_append] using k

lemma cells_orders {x y u v : FSlot} {l m d p q e : FRows} (s : Lifts S R)
    (h : PWS.LKStar.Compound.Orders S x l y m u v d p q e) :
    Orders R (cell x) (cells l) (cell y) (cells m) (cell u) (cell v) (cells d)
      (cells p) (cells q) (cells e) :=
  h.imp (cells_chain s) (cells_chain s)

lemma plains_orders (s : Reads R S) (t : Typed R) (h : Orders R x l y m u v d p q e)
    (a : u.ty = x.ty.dual) (b : v.ty = y.ty.dual) (cx : Clean (x :: l)) (cy : Clean (y :: m))
    (cd : Clean d) :
    PWS.LKStar.Compound.Orders S (plain x) (plains l) (plain y) (plains m) (plain u) (plain v)
      (plains d) (plains p) (plains q) (plains e) :=
  h.imp (fun h => plains_chain s t h a b cx cy cd) (fun h => plains_chain s t h b a cy cx cd)

lemma cells_principal {x y z : FSlot} {l d m e f p k : FRows} (s : Lifts S R)
    (h : PWS.LKStar.Compound.Principal S x l d y m e z f p k) :
    Principal R (cell x) (cells l) (cells d) (cell y) (cells m) (cells e) (cell z) (cells f)
      (cells p) (cells k) := by
  obtain ⟨u,v,p,q,a,b,c,g,rfl,o,i,j,rfl,F,G⟩ := h
  refine ⟨cell u,cell v,cells p,cells q,cells a,cells b,cells c,cells g,cell_par u v,?_,
    cells_eq i,cells_eq j,List.map_append,cells_fold F,cells_fold G⟩
  have k := cells_orders s o
  simpa only [cells,List.map_append] using k

lemma plains_principal (s : Reads R S) (t : Typed R) (h : Principal R x l d y m e z f p k)
    (a : z.ty = (conj x.ty y.ty).dual) (cx : Clean (x :: (l ++ d))) (cy : Clean (y :: (m ++ e)))
    (cf : Clean f) :
    PWS.LKStar.Compound.Principal S (plain x) (plains l) (plains d) (plain y) (plains m)
      (plains e) (plain z) (plains f) (plains p) (plains k) := by
  obtain ⟨u,v,p,q,b,c,r,g,n,o,i,j,rfl,F,G⟩ := h
  obtain ⟨hu,hv⟩ := Principal.duals n a
  refine ⟨plain u,plain v,plains p,plains q,plains b,plains c,plains r,plains g,
    by rw [n,plain_par],?_,plains_eq i,plains_eq j,List.map_append,plains_fold F,plains_fold G⟩
  have k := plains_orders s t o hu hv cx cy cf
  simpa only [plains,List.map_append] using k

/-! ## The sweep -/

lemma marks_app (w t : FMarks) : marks (w ++ t) = marks w ++ marks t := List.map_append
lemma unmarks_app (w t : Marks) : unmarks (w ++ t) = unmarks w ++ unmarks t := List.map_append

theorem cells_sweep {A : LKStar.Formula} {z : FSlot} {f l d : FRows} {w : FMarks} (s : Lifts S R)
    (h : PWS.LKStar.Compound.Sweep PWS.LKStar.Compound.forest S A z f w l d) :
    Sweep forest R (formula A) (cell z) (cells f) (marks w) (cells l) (cells d) := by
  have none : cells (PWS.LKStar.Compound.blanks (ι:=ℕ) (PWS.LKStar.Compound.ctx f)) =
      blanks (ctx (cells f)) := by rw [cells_blanks,cells_ctx]
  induction h with
  | ax a i => rw [none]; exact .ax a i
  | plugL i e => exact .plugL i (congrArg formula e)
  | plugR i e => exact .plugR i (congrArg formula e)
  | perm e _ ih => exact .perm (cells_route e) ih
  | gap B _ ih => exact .gap (formula B) ih
  | @par x y a b w l d _ ih =>
    have k := Sweep.par (o:=forest) ih
    change Sweep forest R _ _ _ ((cell (PWS.LKStar.Compound.par x y),false) :: marks w)
      (cell (PWS.LKStar.Compound.par a b) :: cells l) _
    rw [cell_par,cell_par]
    exact k
  | sum e g _ ih => exact .sum (cell_add e) (cell_add g) ih
  | split e _ ih => exact .split (cell_add e) ih
  | mix _ _ g i j => rw [marks_app]; exact .mix i j (cells_parallel g)
  | tensor _ _ g i j =>
    have k := Sweep.tensor (o:=forest) i j (cells_rejoin g)
    rw [← marks_app] at k
    exact k
  | @fire b c x y w v l m d e p k n _ _ g i j =>
    have k := Sweep.fire (o:=forest) (a:=val b) (b:=val c) (congrArg formula n) i j
      (cells_principal s g)
    rw [← marks_app] at k
    exact k

theorem plains_sweep (s : Reads R S) (t : Typed R) (h : Sweep forest R A z f w l d)
    (a : z.ty = A.dual) (cf : Clean f) (cw : ∀ i ∈ w, Pure i.1.ty) :
    PWS.LKStar.Compound.Sweep PWS.LKStar.Compound.forest S (shape A) (plain z) (plains f)
      (unmarks w) (plains l) (plains d) := by
  have none : plains (blanks (ι:=ℕ) (ctx f)) =
      PWS.LKStar.Compound.blanks (PWS.LKStar.Compound.ctx (plains f)) := by
    rw [plains_blanks,plains_ctx]
  have ctxs {b : Val ℕ} {x : Slot} {w : Marks} {l d : Rows}
      (h : Sweep forest R A z f ((hit b,false) :: w) (x :: l) d)
      (p : Pure b.1) (cw : ∀ i ∈ w, Pure i.1.ty) :
      x.ty = b.1 ∧ Clean (x :: (l ++ d)) := by
    obtain ⟨i,j⟩ := h.typed t a
    rw [stay_false] at i
    have e : ctx (x :: l) = b.1 :: ctx (stay w) := i
    have g : Clean (x :: l) := by
      unfold Clean
      rw [e]
      refine List.forall_mem_cons.mpr ⟨p,fun B m => ?_⟩
      obtain ⟨c,k,rfl⟩ := List.mem_map.mp m
      obtain ⟨⟨c',r⟩,n,q⟩ := List.mem_filterMap.mp (show c ∈ w.filterMap _ from k)
      cases r with
      | true => cases q
      | false => cases q; exact cw _ n
    simp only [ctx_cons,List.cons.injEq] at e
    exact ⟨e.1,by rw [← List.cons_append]; exact clean_app.mpr ⟨g,cf.of j⟩⟩
  induction h with
  | one i => exact (cw _ (List.mem_singleton_self _)).elim
  | ax b i => rw [none]; exact .ax b i
  | plugL i e => exact .plugL i (congrArg shape e)
  | plugR i e => exact .plugR i (congrArg shape e)
  | perm e _ ih => exact .perm (plains_route e) (ih fun i m => cw i ((route_mem e i).mp m))
  | gap B _ ih => exact .gap (shape B) (ih fun i m => cw i (List.mem_cons_of_mem _ m))
  | @par x y b c w l d _ ih =>
    obtain ⟨p,q⟩ := List.forall_mem_cons.mp cw
    have p : Pure (par x y).ty := p
    rw [par_ty] at p
    have k := PWS.LKStar.Compound.Sweep.par (o:=PWS.LKStar.Compound.forest)
      (ih (List.forall_mem_cons.mpr ⟨p.1,List.forall_mem_cons.mpr ⟨p.2,q⟩⟩))
    change PWS.LKStar.Compound.Sweep PWS.LKStar.Compound.forest S _ _ _
      ((plain (par x y),false) :: unmarks w) (plain (par b c) :: plains l) _
    rw [plain_par,plain_par]
    exact k
  | @sum x y u b c v w l d e g _ ih =>
    obtain ⟨p,q⟩ := List.forall_mem_cons.mp cw
    have e : AddCell x y u := e
    have p : Pure u.ty := p
    exact .sum (plain_add e) (plain_add g) (ih (List.forall_mem_cons.mpr
      ⟨e.types.2 ▸ p,List.forall_mem_cons.mpr ⟨e.types.1 ▸ e.types.2 ▸ p,q⟩⟩))
  | @split x y u w l d e _ ih =>
    obtain ⟨p,q⟩ := List.forall_mem_cons.mp cw
    have e : AddCell x y u := e
    have p : Pure u.ty := p
    exact .split (plain_add e) (ih (List.forall_mem_cons.mpr
      ⟨e.types.2 ▸ p,List.forall_mem_cons.mpr ⟨e.types.1 ▸ e.types.2 ▸ p,q⟩⟩))
  | mix _ _ g i j =>
    obtain ⟨p,q⟩ := List.forall_mem_append.mp cw
    rw [unmarks_app]
    exact .mix (i p) (j q) (plains_parallel g)
  | tensor _ _ g i j =>
    obtain ⟨p,q⟩ := List.forall_mem_cons.mp cw
    obtain ⟨q,r⟩ := List.forall_mem_append.mp q
    have k := PWS.LKStar.Compound.Sweep.tensor (o:=PWS.LKStar.Compound.forest)
      (i (List.forall_mem_cons.mpr ⟨p.1,q⟩)) (j (List.forall_mem_cons.mpr ⟨p.2,r⟩))
      (plains_rejoin g)
    rw [← unmarks_app] at k
    exact k
  | @fire b c x y w v l m d e p k n hl hr g i j =>
    obtain ⟨p,q⟩ := List.forall_mem_cons.mp cw
    obtain ⟨q,r⟩ := List.forall_mem_append.mp q
    obtain ⟨tx,cx⟩ := ctxs hl p.1 q
    obtain ⟨ty,cy⟩ := ctxs hr p.2 r
    have k := PWS.LKStar.Compound.Sweep.fire (o:=PWS.LKStar.Compound.forest)
      (a:=unval b) (b:=unval c) (congrArg shape n) (i (List.forall_mem_cons.mpr ⟨p.1,q⟩)) (j (List.forall_mem_cons.mpr ⟨p.2,r⟩))
      (plains_principal s t g (by rw [tx,ty]; exact a.trans (congrArg dual n.symm)) cx cy cf)
    rw [← unmarks_app] at k
    exact k

/-! ## Induction on the rank -/

lemma rank_formula (A : LKStar.Formula) : rank (formula A) = PWS.LKStar.Image.rank A := by
  induction A with
  | lit => rfl
  | conj _ _ i j | disj _ _ i j => exact congrArg₂ (· + · + 1) i j

lemma rank_shape (A : Formula) : PWS.LKStar.Image.rank (shape A) = rank A := by
  induction A with
  | lit | top | bot => rfl
  | conj _ _ i j | disj _ _ i j => exact congrArg₂ (· + · + 1) i j

lemma quiet_cells (l : FRows) : marks (PWS.LKStar.Compound.quiet l) = quiet (cells l) := by
  simp only [marks,PWS.LKStar.Compound.quiet,quiet,cells,List.map_map]; rfl

lemma quiet_plains (l : Rows) : unmarks (quiet l) = PWS.LKStar.Compound.quiet (plains l) := by
  simp only [unmarks,PWS.LKStar.Compound.quiet,quiet,plains,List.map_map]; rfl

lemma live_cell (x : FSlot) : x.val ≠ none ↔ (cell x).val ≠ none := by cases x <;> simp [cell,Cell.val,PWS.LKStar.Compound.Cell.val]
lemma live_plain (x : Slot) : x.val ≠ none ↔ (plain x).val ≠ none := by cases x <;> simp [plain,Cell.val,PWS.LKStar.Compound.Cell.val]

lemma cells_receive (s : Lifts S R) :
    Lifts (PWS.LKStar.Compound.Receive PWS.LKStar.Compound.forest S) (Receive forest R) := by
  rintro x l y m p q ⟨a,h⟩
  refine ⟨?_,?_⟩
  · rw [cell_ty]
    generalize x.ty = A at a
    cases A with
    | disj => exact a.elim
    | lit | conj => trivial
  · have k := cells_sweep s h
    rw [cell_ty]
    rwa [show marks ((x,true) :: PWS.LKStar.Compound.quiet l) =
      (cell x,true) :: quiet (cells l) from congrArg (List.cons _) (quiet_cells l)] at k

lemma plains_receive (s : Reads R S) (t : Typed R) :
    Reads (Receive forest R) (PWS.LKStar.Compound.Receive PWS.LKStar.Compound.forest S) := by
  rintro x l y m p q ⟨a,h⟩ d cx cy
  refine ⟨?_,?_⟩
  · rw [plain_ty]
    generalize x.ty = A at a
    cases A with
    | disj => exact a.elim
    | lit | top | bot | conj => trivial
  · have k := plains_sweep s t h d (clean_cons.mp cy).2 (by
      refine List.forall_mem_cons.mpr ⟨(clean_cons.mp cx).1,?_⟩
      rintro ⟨u,b⟩ m
      obtain ⟨v,n,e⟩ := List.mem_map.mp m
      cases e
      exact (clean_cons.mp cx).2 _ (List.mem_map_of_mem n))
    rw [plain_ty]
    rwa [show unmarks ((x,true) :: quiet l) =
      (plain x,true) :: PWS.LKStar.Compound.quiet (plains l) from
        congrArg (List.cons _) (quiet_plains l)] at k

theorem cells_run (n : ℕ) :
    Lifts (PWS.LKStar.Compound.run PWS.LKStar.Compound.forest n) (run forest n) := by
  induction n with
  | zero => exact fun h => h.elim
  | succ n ih =>
    intro x l y m p q h
    cases h with
    | erase e =>
      refine .erase ?_
      cases e with
      | left A =>
        rw [cells_blanks,← cells_ctx]; exact .left _ _ _ _
      | right _ _ B =>
        rw [cells_blanks,← cells_ctx]; exact .right _ _ _ _
    | left i j k => exact .left ((live_cell _).mp i) ((live_cell _).mp j) (cells_receive ih k)
    | right i j k => exact .right ((live_cell _).mp i) ((live_cell _).mp j) (cells_receive ih k)

theorem plains_run (n : ℕ) :
    Reads (run forest n) (PWS.LKStar.Compound.run PWS.LKStar.Compound.forest n) := by
  induction n with
  | zero => exact fun h => h.elim
  | succ n ih =>
    intro x l y m p q h d cx cy
    cases h with
    | erase e =>
      refine .erase ?_
      cases e with
      | left A =>
        rw [plains_blanks,← plains_ctx]; exact .left _ _ _ _
      | right _ _ B =>
        rw [plains_blanks,← plains_ctx]; exact .right _ _ _ _
    | left i j k =>
      exact .left ((live_plain _).mp i) ((live_plain _).mp j)
        (plains_receive ih (run_typed n) k d cx cy)
    | right i j k =>
      exact .right ((live_plain _).mp i) ((live_plain _).mp j)
        (plains_receive ih (run_typed n) k (turn d) cy cx)

/-- Every unit-free calculation is one with units. -/
theorem calculate_cells {x y : FSlot} {l m p q : FRows}
    (h : PWS.LKStar.Compound.Calculate PWS.LKStar.Compound.forest x l y m p q) :
    Calculate forest (cell x) (cells l) (cell y) (cells m) (cells p) (cells q) := by
  unfold Calculate
  rw [cell_ty,rank_formula]
  exact cells_run _ h

/-- Between dual slots without constants there are no other calculations. -/
theorem calculate_plains (h : Calculate forest x l y m p q) (d : y.ty = x.ty.dual)
    (cx : Clean (x :: l)) (cy : Clean (y :: m)) :
    PWS.LKStar.Compound.Calculate PWS.LKStar.Compound.forest
      (plain x) (plains l) (plain y) (plains m) (plains p) (plains q) := by
  unfold PWS.LKStar.Compound.Calculate
  rw [plain_ty,rank_shape]
  exact plains_run _ h d cx cy

end Free

end PWS.LKStar.Units.Structural.Compound
