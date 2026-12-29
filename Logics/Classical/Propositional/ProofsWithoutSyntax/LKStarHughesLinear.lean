import ProofsWithoutSyntax.LKStarCompoundMeasure

/-!
# Cuts in G8b that copy nothing

A port is used linearly if its expansion tree has every leaf of the cut formula
exactly once, without a contraction and without a default rule. If both ports of
a compound cut are linear, the calculation of G8b only joins links. Every other
root keeps the shape of its expansion tree, so all results have the same number
of links.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula Graph Compound
open Image hiding hit blanks
open Perm (Addr ASeq Val)
open Compound.Cell

/-! ## Shapes -/

variable {ι κ : Type} {x y z u v a b c : Slot} {l m p q d e f k : Rows} {w t : Marks}
  {A B : Formula} {R : Compound.Cut}

/-- A slot without the names of its links. -/
def bare (x : Cell ι) : Cell Unit := x.rename fun _ => ()

def shape (l : Row ι) : Row Unit := l.map bare

lemma terms_ext {α : Type} {s t : Expansion α} (h : s.terms = t.terms) : s = t := by
  cases s; cases t; cases h; rfl

lemma tree_bare (f : ι → κ) (A : Formula) (t : Tree ι A) :
    Tree.rename (fun _ => ()) A (Tree.rename f A t) = Tree.rename (fun _ => ()) A t := by
  have lift {α β γ : Type} {f : α → β} {g : β → γ} {h : α → γ} (s : Expansion α)
      (e : ∀ x, g (f x) = h x) : (s.map f).map g = s.map h := by
    refine terms_ext ?_
    change Multiset.map g (Multiset.map f s.terms) = Multiset.map h s.terms
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun x _ => e x
  induction A with
  | lit x s => exact lift t fun _ => rfl
  | conj A B i j => exact lift t fun p => Prod.ext (i p.1) (j p.2)
  | disj A B i j => cases t <;> simp [Tree.rename,i,j] <;> rfl

@[simp] lemma bare_rename (f : ι → κ) (x : Cell ι) : bare (x.rename f) = bare x := by
  cases x with
  | gap A => rfl
  | hit v => exact congrArg (fun t => hit ⟨v.1,t⟩) (tree_bare f v.1 v.2)

@[simp] lemma shape_tag (f : ι → κ) (l : Row ι) : shape (tag f l) = shape l := by
  unfold shape tag
  rw [List.map_map]
  exact List.map_congr_left fun x _ => bare_rename f x

@[simp] lemma shape_cons (x : Cell ι) (l : Row ι) : shape (x :: l) = bare x :: shape l := rfl

@[simp] lemma shape_app (l m : Row ι) : shape (l ++ m) = shape l ++ shape m := List.map_append

lemma bare_ty (x : Cell ι) : (bare x).ty = x.ty := ty_rename _ x

lemma shape_ctx (h : shape l = shape m) : ctx l = ctx m := by
  have key (l : Rows) : ctx (shape l) = ctx l := ctx_tag _
  rw [← key l,h,key m]

lemma shape_blanks (Δ : Seq) : shape (blanks (ι:=ι) Δ) = blanks Δ := by
  unfold shape blanks
  rw [List.map_map]; rfl

lemma bare_gap (h : bare x = gap A) : x = gap A := by
  cases x with
  | gap B => cases h; rfl
  | hit v => cases h

lemma of_blanks {Δ : Seq} (h : shape l = blanks Δ) : l = blanks Δ := by
  induction Δ generalizing l with
  | nil => exact List.map_eq_nil_iff.mp h
  | cons A Δ ih =>
    cases l with
    | nil => cases h
    | cons x l =>
      obtain ⟨a,b⟩ := List.cons.inj h
      exact congrArg₂ List.cons (bare_gap a) (ih b)

/-! ## Operations and shapes -/

lemma bare_par (x y : Cell ι) : bare (par x y) = par (bare x) (bare y) := by
  cases x <;> cases y <;> rfl

lemma glue_bare (A : Formula) (s t : Tree ι A) : Tree.rename (fun _ => ()) A (Atomic.glue A s t) =
    Atomic.glue A (Tree.rename (fun _ => ()) A s) (Tree.rename (fun _ => ()) A t) := by
  induction A with
  | lit => exact Perm.Expansion.map_plus _ _ _
  | conj => exact Perm.Expansion.map_plus _ _ _
  | disj A B i j => cases s <;> cases t <;> simp [Tree.rename,Atomic.glue,i,j] <;> rfl

lemma bare_add (h : AddCell x y z) : AddCell (bare x) (bare y) (bare z) := by
  cases h with
  | left y =>
    have := AddCell.left (bare y)
    rwa [bare_ty] at this
  | right x =>
    have := AddCell.right (bare x)
    rwa [bare_ty] at this
  | plus A s t =>
    change AddCell (hit ⟨A,_⟩) (hit ⟨A,_⟩) (hit ⟨A,Tree.rename (fun _ => ()) A (Atomic.glue A s t)⟩)
    rw [glue_bare]
    exact .plus _ _ _

lemma add_unique {x y z z' : Cell ι} (h : AddCell x y z) (k : AddCell x y z') : z = z' := by
  have key {x y z : Cell ι} (h : AddCell x y z) : (∀ A, x = gap A → z = y) ∧
      (∀ A, y = gap A → z = x) ∧ ∀ A s t, x = hit ⟨A,s⟩ → y = hit ⟨A,t⟩ →
        z = hit ⟨A,Atomic.glue A s t⟩ := by
    cases h with
    | left y => exact ⟨fun _ _ => rfl,fun _ e => by subst e; rfl,fun _ _ _ e => by cases e⟩
    | right x => exact ⟨fun _ e => by subst e; rfl,fun _ _ => rfl,fun _ _ _ _ e => by cases e⟩
    | plus A s t =>
      exact ⟨fun _ e => (by cases e),fun _ e => (by cases e),fun _ _ _ e g => by
        cases e; cases g; rfl⟩
  have a := key h
  have b := key k
  cases x with
  | gap A => rw [a.1 A rfl,b.1 A rfl]
  | hit v =>
    cases y with
    | gap B => rw [a.2.1 B rfl,b.2.1 B rfl]
    | hit w =>
      obtain ⟨A,s⟩ := v
      obtain ⟨B,t⟩ := w
      obtain rfl : A = B := h.types.1
      rw [a.2.2 A s t rfl rfl,b.2.2 A s t rfl rfl]

lemma add_bare (h : AddCell x y z) (h' : AddCell a b c) (e : bare a = bare x)
    (g : bare b = bare y) : bare c = bare z := by
  have k := bare_add h'
  rw [e,g] at k
  exact add_unique k (bare_add h)

lemma add_gap (h : AddCell x y (gap A)) : x = gap A ∧ y = gap A := by
  cases h <;> exact ⟨rfl,rfl⟩

lemma fold_right (h : Fold l (blanks (ctx l)) k) : k = l := by
  induction l generalizing k with
  | nil => cases h; rfl
  | cons x l ih =>
    cases h with
    | cons a h => exact congrArg₂ List.cons (add_unique a (.right x)) (ih h)

lemma fold_left (h : Fold (blanks (ctx l)) l k) : k = l := by
  induction l generalizing k with
  | nil => cases h; rfl
  | cons x l ih =>
    cases h with
    | cons a h => exact congrArg₂ List.cons (add_unique a (.left x)) (ih h)

/-! ## Linear ports -/

/-- Every leaf once, without contraction and default rule. -/
def whole : (A : Formula) → Tree Unit A
  | .lit _ _ => Expansion.one ()
  | .conj A B => Expansion.one (whole A,whole B)
  | .disj A B => OrTree.both (whole A) (whole B)

def Whole (x : Slot) : Prop := bare x = hit ⟨x.ty,whole x.ty⟩

lemma Whole.of (h : Whole x) (e : bare y = bare x) : Whole y := by
  have t : y.ty = x.ty := by rw [← bare_ty y,e,bare_ty]
  unfold Whole at h ⊢
  rw [e,h,t]

lemma Whole.live (h : Whole x) : ∃ v, x = hit v := by
  cases x with
  | gap A => cases h
  | hit v => exact ⟨v,rfl⟩

lemma whole_par (h : Whole (par x y)) : Whole x ∧ Whole y := by
  unfold Whole at h ⊢
  rw [bare_par,par_ty] at h
  cases x with
  | gap A => cases y <;> cases h
  | hit v =>
    cases y with
    | gap B => cases h
    | hit w =>
      have h := eq_of_heq (Sigma.mk.inj (Cell.hit.inj h)).2
      have h := OrTree.both.inj h
      exact ⟨congrArg (fun t => hit ⟨v.1,t⟩) h.1,congrArg (fun t => hit ⟨w.1,t⟩) h.2⟩

lemma whole_and {v w : Val ℕ} (h : Whole (hit (Perm.andVal v w))) :
    Whole (hit v) ∧ Whole (hit w) := by
  obtain ⟨A,s⟩ := v
  obtain ⟨B,t⟩ := w
  have h := Cell.hit.inj h
  have h := eq_of_heq (Sigma.mk.inj h).2
  have h : (Expansion.one (s,t)).map (Prod.map (Tree.rename (fun _ => ()) A)
    (Tree.rename (fun _ => ()) B)) = Expansion.one (whole A,whole B) := h
  have h := Multiset.singleton_inj.mp (congrArg Expansion.terms h)
  exact ⟨congrArg (fun t => hit ⟨A,t⟩) (congrArg Prod.fst h),
    congrArg (fun t => hit ⟨B,t⟩) (congrArg Prod.snd h)⟩

/-- A contraction of atoms or conjunctions is not linear. -/
lemma not_whole_plus (o : Positive A) (s t : Tree ℕ A) : ¬ Whole (hit ⟨A,Atomic.glue A s t⟩) := by
  intro h
  have h := eq_of_heq (Sigma.mk.inj (Cell.hit.inj h)).2
  change Tree.rename (fun _ => ()) A (Atomic.glue A s t) = whole A at h
  rw [glue_bare] at h
  have two {α : Type} (a b : Expansion α) (c : α) : a.plus b ≠ Expansion.one c := by
    intro e
    have e := congrArg (fun s => Multiset.card s.terms) e
    change Multiset.card (a.terms + b.terms) = 1 at e
    have := Multiset.card_pos.mpr a.nonempty
    have := Multiset.card_pos.mpr b.nonempty
    rw [Multiset.card_add] at e
    omega
  cases A with
  | lit x s => exact two _ _ _ h
  | conj A B => exact two _ _ _ h
  | disj A B => exact o

/-! ## Marks and shapes -/

/-- The marked slots. -/
def asked (w : Marks) : Rows := w.filterMap fun t => if t.2 then some t.1 else none

@[simp] lemma asked_false : asked ((x,false) :: w) = asked w := rfl
@[simp] lemma asked_true : asked ((x,true) :: w) = x :: asked w := rfl
@[simp] lemma asked_app : asked (w ++ t) = asked w ++ asked t := List.filterMap_append
@[simp] lemma asked_quiet : asked (quiet l) = [] := by
  induction l with
  | nil => rfl
  | cons x l ih => exact ih

lemma tickets_shape {a : List Ticket} (d : ∀ p ∈ a, Fits p) :
    shape (a.filterMap Prod.snd) = shape (stay (a.map Prod.fst)) ↔
      ∀ p ∈ a, ∀ y, p.2 = some y → bare y = bare p.1.1 := by
  induction a with
  | nil => exact iff_of_true rfl (fun _ m => by cases m)
  | cons p a ih =>
    obtain ⟨e,f⟩ := List.forall_mem_cons.mp d
    rw [List.forall_mem_cons,← ih f]
    rcases p with ⟨⟨x,b⟩,_|y⟩
    · obtain rfl : b = true := e
      exact ⟨fun h => ⟨fun _ k => (by cases k),h⟩,fun h => h.2⟩
    · obtain ⟨rfl,_⟩ : b = false ∧ y.ty = x.ty := e
      change bare y :: _ = bare x :: _ ↔ _
      rw [List.cons.injEq]
      exact and_congr_left' ⟨fun h z k => Option.some.inj k ▸ h,fun h => h y rfl⟩

lemma route_shape (r : Route w t l m) (h : shape l = shape (stay w)) :
    shape m = shape (stay t) := by
  obtain ⟨a,b,p,f,rfl,rfl,rfl,rfl⟩ := r
  exact (tickets_shape fun x m => f x (p.mem_iff.mpr m)).mpr
    fun x m => (tickets_shape f).mp h x (p.mem_iff.mpr m)

lemma route_asked (r : Route w t l m) : (live (asked w)).Perm (live (asked t)) := by
  obtain ⟨a,b,p,f,rfl,rfl,rfl,rfl⟩ := r
  exact ((p.map _).filterMap _).filterMap _

lemma tag_blanks (g : ι → κ) (Δ : Seq) : tag g (blanks Δ) = blanks Δ := by
  unfold tag blanks
  rw [List.map_map]; rfl

lemma fold_blank_right {g h : ℕ → ℕ} {Δ : Seq} (e : ctx d = Δ)
    (r : Fold (tag g d) (tag h (blanks Δ)) k) : k = tag g d := by
  rw [tag_blanks,← e,← ctx_tag g] at r
  exact fold_right r

lemma fold_blank_left {g h : ℕ → ℕ} {Δ : Seq} (e : ctx d = Δ)
    (r : Fold (tag h (blanks Δ)) (tag g d) k) : k = tag g d := by
  rw [tag_blanks,← e,← ctx_tag g] at r
  exact fold_left r

lemma rejoin_live {v v' : Val ℕ} (h : Rejoin (hit v) l d (hit v') m e z p k) :
    z = hit (Perm.andVal (v.rename even) (v'.rename odd)) ∧ p = tag even l ++ tag odd m ∧
      Fold (tag even d) (tag odd e) k := by
  obtain ⟨a,b,c,g,s,ha,hb,hc,hg,rfl,t⟩ := h
  generalize hr : a ++ b ++ (c ++ g) = r at s
  have len {l m : Rows} (h : ctx l = ctx m) (f : ℕ → ℕ) : l.length = (tag f m).length := by
    have := congrArg List.length h
    simpa [ctx,tag] using this
  change Spin (hit (v.rename even)) _ (hit (v'.rename odd)) _ z r at s
  cases s
  have one := List.append_inj hr (by
    rw [List.length_append,List.length_append,len ha even,len hb even])
  have two := List.append_inj one.1 (len ha even)
  have three := List.append_inj one.2 (len hc odd)
  rw [two.1,three.1]
  rw [two.2,three.2] at t
  exact ⟨rfl,rfl,t⟩

lemma bare_and (v v' : Val ℕ) (g h : ℕ → ℕ) :
    bare (hit (Perm.andVal (v.rename g) (v'.rename h))) = bare (hit (Perm.andVal v v')) := by
  have a := bare_rename g (hit v)
  have b := bare_rename h (hit v')
  have a := eq_of_heq (Sigma.mk.inj (Cell.hit.inj a)).2
  have b := eq_of_heq (Sigma.mk.inj (Cell.hit.inj b)).2
  refine congrArg hit (congrArg (Sigma.mk (conj v.1 v'.1)) (terms_ext ?_))
  exact congrArg (fun p => ({p} : Multiset _)) (Prod.ext a b)

lemma and_shape {v v' u u' : Val ℕ} (a : bare (hit v) = bare (hit u))
    (b : bare (hit v') = bare (hit u')) :
    bare (hit (Perm.andVal v v')) = bare (hit (Perm.andVal u u')) := by
  have key (v v' : Val ℕ) : bare (hit (Perm.andVal v v')) =
      hit (Perm.andVal (v.rename fun _ => ()) (v'.rename fun _ => ())) := rfl
  rw [key,key,show v.rename _ = u.rename _ from Cell.hit.inj a,
    show v'.rename _ = u'.rename _ from Cell.hit.inj b]

lemma hit_shape {v : Val ℕ} (h : bare x = bare (hit v)) : ∃ v', x = hit v' := by
  cases x with
  | gap A => cases h
  | hit v => exact ⟨v,rfl⟩

lemma rejoin_shape {v v' : Val ℕ} (h : Rejoin x l d y m e z p k) (a : bare x = bare (hit v))
    (b : bare y = bare (hit v')) : p = tag even l ++ tag odd m ∧
      bare z = bare (hit (Perm.andVal v v')) ∧ Fold (tag even d) (tag odd e) k := by
  obtain ⟨u,rfl⟩ := hit_shape a
  obtain ⟨u',rfl⟩ := hit_shape b
  obtain ⟨rfl,rfl,r⟩ := rejoin_live h
  exact ⟨rfl,(bare_and _ _ _ _).trans (and_shape a b),r⟩

/-- Without a marked link a sweep changes no shape and brings nothing in. -/
lemma sweep_quiet (h : Sweep forest R A z f w l d) (n : live (asked w) = []) :
    shape l = shape (stay w) ∧ d = blanks (ctx f) := by
  induction h with
  | ax a i => exact ⟨rfl,rfl⟩
  | plugL i e => cases n
  | plugR i e => cases n
  | perm r _ ih =>
    have a := ih (List.Perm.eq_nil (n ▸ route_asked r))
    exact ⟨route_shape r a.1,a.2⟩
  | gap B _ ih =>
    have a := ih n
    exact ⟨congrArg (List.cons _) a.1,a.2⟩
  | @par x y a b w l d _ ih =>
    have k := ih n
    obtain ⟨p,q⟩ := List.cons.inj k.1
    obtain ⟨q,r⟩ := List.cons.inj q
    refine ⟨congrArg₂ List.cons ?_ r,k.2⟩
    exact (bare_par a b).trans ((congrArg₂ par p q).trans (bare_par x y).symm)
  | @sum x y u a b c w l d g g' _ ih =>
    have k := ih n
    obtain ⟨p,q⟩ := List.cons.inj k.1
    obtain ⟨q,r⟩ := List.cons.inj q
    exact ⟨congrArg₂ List.cons (add_bare g g' p q) r,k.2⟩
  | @split x y u w l d g _ ih =>
    cases u with
    | hit v => cases n
    | gap B =>
      obtain ⟨rfl,rfl⟩ := add_gap g
      exact ih n
  | @mix w t l m d e p k _ _ g i r =>
    rw [asked_app,live_app,List.append_eq_nil_iff] at n
    obtain ⟨rfl,g⟩ := g
    obtain ⟨a,rfl⟩ := i n.1
    obtain ⟨b,rfl⟩ := r n.2
    refine ⟨by rw [shape_app,shape_tag,shape_tag,stay_app,shape_app,a,b],?_⟩
    rw [fold_blank_right (ctx_blanks _) g,tag_blanks]
  | @tensor b c x y u w t l m d e p k _ _ g i r =>
    change live (asked (w ++ t)) = [] at n
    rw [asked_app,live_app,List.append_eq_nil_iff] at n
    obtain ⟨a,rfl⟩ := i n.1
    obtain ⟨a',rfl⟩ := r n.2
    obtain ⟨q,s⟩ := List.cons.inj a
    obtain ⟨q',s'⟩ := List.cons.inj a'
    obtain ⟨rfl,j₁,j₂⟩ := rejoin_shape g q q'
    refine ⟨congrArg₂ List.cons j₁ ?_,?_⟩
    · change shape _ = shape (stay (w ++ t))
      rw [shape_app,shape_tag,shape_tag,stay_app,shape_app]
      exact congrArg₂ _ s s'
    · rw [fold_blank_right (ctx_blanks _) j₂,tag_blanks]
  | fire => cases n

/-! ## Linear cuts -/

/-- At linear ports the cut leaves the shapes of both contexts alone. -/
def Keeps (R : Compound.Cut) : Prop := ∀ {x l y m p q}, R x l y m p q → y.ty = x.ty.dual →
  Whole x → Whole y → shape p = shape l ∧ shape q = shape m

lemma shape_parts (h : shape (p ++ q) = shape (l ++ m)) (e : ctx p = ctx l) :
    shape p = shape l ∧ shape q = shape m := by
  rw [shape_app,shape_app] at h
  exact List.append_inj h (by
    have := congrArg List.length e
    simpa [ctx,shape] using this)

lemma Keeps.chain (s : Keeps R) (h : Chain R x l y m u v d p q e) (a : u.ty = x.ty.dual)
    (b : v.ty = y.ty.dual) (hx : Whole x) (hy : Whole y) (hu : Whole u) (hv : Whole v) :
    shape p = shape l ∧ shape q = shape m ∧ shape e = shape d := by
  obtain ⟨f,w,t,g,r,hp⟩ := h
  obtain ⟨i,j⟩ := s g a hx hu
  obtain ⟨j,k⟩ := List.cons.inj j
  have tw : w.ty = v.ty := by rw [← bare_ty w,j,bare_ty]
  obtain ⟨i',j'⟩ := s r (tw.trans b) hy (hv.of j)
  have c : shape (p ++ e) = shape (l ++ d) := by
    rw [j',shape_app,shape_app,i]; exact congrArg _ k
  exact ⟨(shape_parts c hp).1,i',(shape_parts c hp).2⟩

lemma Keeps.orders (s : Keeps R) (h : Orders R x l y m u v d p q e) (a : u.ty = x.ty.dual)
    (b : v.ty = y.ty.dual) (hx : Whole x) (hy : Whole y) (hu : Whole u) (hv : Whole v) :
    shape p = shape l ∧ shape q = shape m ∧ shape e = shape d := by
  rcases h with h|h
  · exact s.chain h a b hx hy hu hv
  · obtain ⟨i,j,k⟩ := s.chain h b a hy hx hv hu
    exact ⟨j,i,k⟩

lemma Keeps.principal (s : Keeps R) (h : Principal R x l d y m e z f p k)
    (a : z.ty = (conj x.ty y.ty).dual) (hx : Whole x) (hy : Whole y) (hz : Whole z)
    (hd : d = blanks (ctx f)) (he : e = blanks (ctx f)) :
    shape p = shape (l ++ m) ∧ shape k = shape f := by
  obtain ⟨u,v,p,q,b,c,r,g,rfl,h,hp,hq,rfl,F,G⟩ := h
  obtain ⟨hu,hv⟩ := whole_par hz
  rw [par_ty,dual] at a
  obtain ⟨a₁,a₂⟩ := disj.inj a
  obtain ⟨i,j,t⟩ := s.orders h a₁ a₂ hx hy hu hv
  obtain ⟨i₁,i₂⟩ := shape_parts i hp
  obtain ⟨j₁,j₂⟩ := shape_parts j hq
  rw [hd,shape_blanks] at i₂
  rw [he,shape_blanks] at j₂
  obtain rfl := of_blanks i₂
  obtain rfl := of_blanks j₂
  have F' : Fold (blanks (ctx f)) (blanks (ctx (blanks (ι:=ℕ) (ctx f)))) g := by
    rwa [ctx_blanks]
  obtain rfl := fold_right F'
  have G' : Fold (blanks (ctx r)) r k := by rwa [shape_ctx t]
  obtain rfl := fold_left G'
  exact ⟨by rw [shape_app,shape_app,i₁,j₁],t⟩

/-- One linear mark: the opposite context comes in once, in its own shape. -/
lemma sweep_whole (h : Sweep forest R A z f w l d) (o : Positive A) (s : Keeps R)
    (zt : z.ty = A.dual) (zw : Whole z)
    (n : ∃ v : Val ℕ, live (asked w) = [v] ∧ v.1 = A ∧ Whole (hit v)) :
    shape l = shape (stay w) ∧ shape d = shape f := by
  induction h with
  | ax a i => obtain ⟨v,n,_⟩ := n; cases n
  | plugL i e =>
    subst e
    refine ⟨congrArg (· :: []) ?_,rfl⟩
    rw [zw,zt]; rfl
  | plugR i e =>
    subst e
    refine ⟨congrArg (· :: []) ?_,rfl⟩
    rw [zw,zt]; rfl
  | perm r _ ih =>
    obtain ⟨v,n,k⟩ := n
    have a := ih ⟨v,List.perm_singleton.mp (n ▸ route_asked r),k⟩
    exact ⟨route_shape r a.1,a.2⟩
  | gap B _ ih =>
    have a := ih n
    exact ⟨congrArg (List.cons _) a.1,a.2⟩
  | @par x y a b w l d _ ih =>
    have k := ih n
    obtain ⟨p,q⟩ := List.cons.inj k.1
    obtain ⟨q,r⟩ := List.cons.inj q
    refine ⟨congrArg₂ List.cons ?_ r,k.2⟩
    exact (bare_par a b).trans ((congrArg₂ par p q).trans (bare_par x y).symm)
  | @sum x y u a b c w l d g g' _ ih =>
    have k := ih n
    obtain ⟨p,q⟩ := List.cons.inj k.1
    obtain ⟨q,r⟩ := List.cons.inj q
    exact ⟨congrArg₂ List.cons (add_bare g g' p q) r,k.2⟩
  | @split x y u w l d g _ ih =>
    obtain ⟨v,n,ty,wh⟩ := n
    refine ih ⟨v,?_,ty,wh⟩
    change live (u :: asked w) = [v] at n
    change live (x :: y :: asked w) = [v]
    cases g with
    | left y => exact n
    | right x => cases x <;> exact n
    | plus B s t =>
      obtain ⟨rfl,_⟩ := List.cons.inj n
      obtain rfl : B = A := ty
      exact (not_whole_plus o s t wh).elim
  | @mix w t l m d e p k h h' g i r =>
    obtain ⟨v,n,ty,wh⟩ := n
    rw [asked_app,live_app] at n
    obtain ⟨rfl,g⟩ := g
    rcases List.append_eq_singleton_iff.mp n with ⟨n,n'⟩|⟨n,n'⟩
    · obtain ⟨a,rfl⟩ := sweep_quiet h n
      obtain ⟨b,c⟩ := r ⟨v,n',ty,wh⟩
      refine ⟨by rw [shape_app,shape_tag,shape_tag,stay_app,shape_app,a,b],?_⟩
      rw [fold_blank_left (shape_ctx c) g,shape_tag,c]
    · obtain ⟨a,c⟩ := i ⟨v,n,ty,wh⟩
      obtain ⟨b,rfl⟩ := sweep_quiet h' n'
      refine ⟨by rw [shape_app,shape_tag,shape_tag,stay_app,shape_app,a,b],?_⟩
      rw [fold_blank_right (shape_ctx c) g,shape_tag,c]
  | @tensor b c x y u w t l m d e p k h h' g i r =>
    obtain ⟨v,n,ty,wh⟩ := n
    change live (asked (w ++ t)) = [v] at n
    rw [asked_app,live_app] at n
    rcases List.append_eq_singleton_iff.mp n with ⟨n,n'⟩|⟨n,n'⟩
    · obtain ⟨a,rfl⟩ := sweep_quiet h n
      obtain ⟨a',j⟩ := r ⟨v,n',ty,wh⟩
      obtain ⟨q,s⟩ := List.cons.inj a
      obtain ⟨q',s'⟩ := List.cons.inj a'
      obtain ⟨rfl,j₁,j₂⟩ := rejoin_shape g q q'
      refine ⟨congrArg₂ List.cons j₁ ?_,?_⟩
      · change shape _ = shape (stay (w ++ t))
        rw [shape_app,shape_tag,shape_tag,stay_app,shape_app]
        exact congrArg₂ _ s s'
      · rw [fold_blank_left (shape_ctx j) j₂,shape_tag,j]
    · obtain ⟨a,j⟩ := i ⟨v,n,ty,wh⟩
      obtain ⟨a',rfl⟩ := sweep_quiet h' n'
      obtain ⟨q,s⟩ := List.cons.inj a
      obtain ⟨q',s'⟩ := List.cons.inj a'
      obtain ⟨rfl,j₁,j₂⟩ := rejoin_shape g q q'
      refine ⟨congrArg₂ List.cons j₁ ?_,?_⟩
      · change shape _ = shape (stay (w ++ t))
        rw [shape_app,shape_tag,shape_tag,stay_app,shape_app]
        exact congrArg₂ _ s s'
      · rw [fold_blank_right (shape_ctx j) j₂,shape_tag,j]
  | @fire b c x y w t l m d e p k eq h h' g _ _ =>
    obtain ⟨v,n,_,wh⟩ := n
    change Perm.andVal b c :: live (asked (w ++ t)) = [v] at n
    obtain ⟨rfl,n'⟩ := List.cons.inj n
    rw [asked_app,live_app,List.append_eq_nil_iff] at n'
    obtain ⟨a,hd⟩ := sweep_quiet h n'.1
    obtain ⟨a',he⟩ := sweep_quiet h' n'.2
    obtain ⟨q,i⟩ := List.cons.inj a
    obtain ⟨q',i'⟩ := List.cons.inj a'
    obtain ⟨wb,wc⟩ := whole_and wh
    have tx : x.ty = b.1 := by rw [← bare_ty x]; exact (congrArg Cell.ty q).trans (bare_ty _)
    have ty : y.ty = c.1 := by rw [← bare_ty y]; exact (congrArg Cell.ty q').trans (bare_ty _)
    have k := s.principal g (by rw [zt,tx,ty,eq]) (wb.of q) (wc.of q') zw hd he
    refine ⟨k.1.trans ?_,k.2⟩
    change _ = shape (stay (w ++ t))
    rw [shape_app,stay_app,shape_app]
    exact congrArg₂ _ i i'

lemma Keeps.receive (s : Keeps R) : Keeps (Receive forest R) := by
  rintro x l y m p q ⟨o,h⟩ e hx hy
  obtain ⟨v,rfl⟩ := hx.live
  have k := sweep_whole h o s e hy ⟨v,by rw [asked_true,asked_quiet]; rfl,rfl,hx⟩
  rwa [stay_true,stay_quiet] at k

lemma Keeps.round (s : Keeps R) : Keeps (Round forest R) := by
  intro x l y m p q h e hx hy
  cases h with
  | erase g => cases g <;> [cases hx; cases hy]
  | left _ _ g => exact s.receive g e hx hy
  | right _ _ g => exact (s.receive g (turn e) hy hx).symm

/-- A cut of two linear ports keeps the shape of every other root, in every order. -/
theorem linear_shapes (h : Calculate forest x l y m p q) (e : y.ty = x.ty.dual)
    (hx : Whole x) (hy : Whole y) : shape p = shape l ∧ shape q = shape m := by
  have all (n : ℕ) : Keeps (run forest n) := by
    induction n with
    | zero => intro _ _ _ _ _ _ h; exact False.elim h
    | succ n ih => exact ih.round
  exact all _ h e hx hy

/-! ## Counting links -/

/-- The number of leaves. -/
def leaves : Formula → ℕ
  | .lit _ _ => 1
  | .conj A B => leaves A + leaves B
  | .disj A B => leaves A + leaves B

lemma leaves_dual (A : Formula) : leaves A.dual = leaves A := by
  induction A with
  | lit => rfl
  | conj A B i j => exact congrArg₂ (· + ·) i j
  | disj A B i j => exact congrArg₂ (· + ·) i j

lemma card_fork (b : Bool) (g h : Graph ι) :
    (Graph.fork b g h).support.card = g.support.card + h.support.card := by
  simp [Graph.support,Graph.fork]

lemma card_whole (A : Formula) : (extract A (whole A)).support.card = leaves A := by
  induction A with
  | lit x s => rfl
  | conj A B i j =>
    change (Graph.collect {(whole A,whole B)} _).support.card = _
    rw [Graph.collect_one,card_fork,i,j]; rfl
  | disj A B i j =>
    change (Graph.fork false _ _).support.card = _
    rw [card_fork,i,j]; rfl

lemma Whole.card (h : Whole x) : x.draw.support.card = leaves x.ty := by
  have : (bare x).draw.support.card = x.draw.support.card := by
    unfold bare
    rw [rename_draw]
    simp [Graph.support,Graph.rename]
  rw [← this,h]
  exact card_whole _

lemma shape_card (h : shape l = shape m) : (ends l).card = (ends m).card := by
  have key (l : Rows) : (ends (shape l)).card = (ends l).card := by
    rw [show shape l = tag (fun _ => ()) l from rfl,ends_tag,Multiset.card_map]
  rw [← key l,h,key m]

variable {Γ Δ Ω : ASeq} {i j : Addr} {X : Annals Γ} {Y : Annals Δ} {Z : Annals Ω}

/-- The expansion tree of the root i is a single copy of its formula. -/
def Single (X : Annals Γ) (i : Addr) : Prop := ∀ ⦃zs x l⦄,
  View X (i :: zs) (x :: l) → (i :: zs).Nodup → Compound.Sound (x :: l) → Whole x

/-- If both inputs use the cut formula as a single copy, every result of G8b has
the tokens of both inputs without those at the cut. -/
theorem single_tokens (f : Compound.Frame Γ Δ Ω i j A) (hX : Single X i) (hY : Single Y j)
    (h : Large graphs i j X Y Z) :
    Nat.card Z.W + 2 * leaves A = Nat.card X.W + Nat.card Y.W := by
  obtain ⟨zs,ws,x,l,y,m,p,q,e,d,u,s,v,t,k,w⟩ := h
  have tx := (f.tail e u.1).1
  have ty := (f.swap.tail d v.1).1
  have g : y.ty = x.ty.dual := by rw [tx,ty]
  have r := (graph_safe k g s t).2.2
  rw [graph_forest] at k
  have hx := hX u e.1 s
  have hy := hY v d.1 t
  obtain ⟨a,b⟩ := linear_shapes k g hx hy
  rw [w.card (f.enumerates e d).1 r,u.card e.1 s,v.card d.1 t,ends_app,ends_cons,ends_cons,
    Multiset.card_add,Multiset.card_add,Multiset.card_add,hx.card,hy.card,tx,ty,leaves_dual,
    shape_card a,shape_card b]
  omega

/-! ## Two literals -/

lemma port_card {zs : List Addr} (v : View X (i :: zs) (x :: l)) (s : Compound.Sound (x :: l)) :
    x.draw.support.card = Nat.card {w : X.W // (X.h w).z = i} ∧
      ∀ w r, row X.h i w r → ∃ u, (u,r) ∈ x.draw.vertices := by
  obtain ⟨_,N,d,e,_,_,k⟩ := v
  have at_ : N i = x.val := (List.cons.inj d.slots).1
  have draw {u : Token ℕ} {r : Path} : Weak.Record (Perm.E N) u i r ↔ (u,r) ∈ x.draw.vertices := by
    unfold Weak.Record Perm.E
    rw [at_]
    cases x with
    | gap A => simp [Cell.val,Cell.draw,Graph.empty]
    | hit v => simp [Cell.val,Cell.draw]; rfl
  have port (u : Vertices N) : u.val ∈ x.draw.support ↔ (X.h (e u)).z = i := by
    rw [mem_support]
    constructor
    · rintro ⟨r,m⟩
      exact ((k u i r).mp (draw.mpr m)).1
    · intro h
      exact ⟨_,draw.mp ((k u i _).mpr ⟨h,rfl⟩)⟩
  have nd : x.draw.support.Nodup := by
    have := s.nd
    rw [ends_cons] at this
    exact (Multiset.nodup_add.mp this).1
  have used {u : Token ℕ} (m : u ∈ x.draw.support) : Used N u := by
    refine ⟨i,?_⟩
    unfold Perm.toksAt
    rw [at_]
    cases x with
    | gap A => simp [Cell.draw,Graph.empty,Graph.support] at m
    | hit v => exact m
  constructor
  · have one : ↥x.draw.support.toFinset ≃ {u : Vertices N // u.val ∈ x.draw.support} :=
      ⟨fun u => ⟨⟨u.val,used (Multiset.mem_toFinset.mp u.property)⟩,
        Multiset.mem_toFinset.mp u.property⟩,
        fun u => ⟨u.val.val,Multiset.mem_toFinset.mpr u.property⟩,fun _ => rfl,fun _ => rfl⟩
    rw [← Nat.card_congr (one.trans (Equiv.subtypeEquiv e port)),Nat.card_eq_fintype_card,
      Fintype.card_coe,Multiset.toFinset_card_of_nodup nd]
  · intro w r h
    refine ⟨(e.symm w).val,draw.mp ((k _ i r).mpr ?_)⟩
    rwa [Equiv.apply_symm_apply]

lemma one_of_card {e : Expansion ℕ} (h : e.terms.card = 1) :
    e.map (fun _ => ()) = Expansion.one () := by
  obtain ⟨a,h⟩ := Multiset.card_eq_one.mp h
  refine terms_ext ?_
  change e.terms.map _ = {()}
  rw [h]; rfl

variable {n k : ℕ} {s r : Bool}

lemma card_lit (e : Tree ℕ (lit n s)) : (extract (lit n s) e).support.card = e.terms.card := by
  simp [extract,Graph.collect,Graph.support,Graph.point]

/-- Two tokens at the root of n ∨ k, one at each leaf, are a single copy. -/
theorem single_or (h : Γ i = some (disj (lit n s) (lit k r)))
    (two : Nat.card {w : X.W // (X.h w).z = i} = 2) (one : ∃ w, row X.h i w [false])
    (other : ∃ w, row X.h i w [true]) : Single X i := by
  intro zs x l v _ u
  have ty : x.ty = disj (lit n s) (lit k r) :=
    Option.some.inj ((List.cons.inj v.1).1.symm.trans h)
  obtain ⟨c,reach⟩ := port_card v u
  rw [two] at c
  obtain ⟨_,one⟩ := one
  obtain ⟨_,other⟩ := other
  obtain ⟨a,ha⟩ := reach _ _ one
  obtain ⟨b,hb⟩ := reach _ _ other
  cases x with
  | gap A => cases c
  | hit w =>
    obtain ⟨B,t⟩ := w
    obtain rfl : B = _ := ty
    change (extract _ t).support.card = 2 at c
    change (_,[false]) ∈ (extract _ t).vertices at ha
    change (_,[true]) ∈ (extract _ t).vertices at hb
    cases t with
    | left e => simp [extract,Graph.fork,Graph.empty] at hb
    | right e => simp [extract,Graph.fork,Graph.empty] at ha
    | both e e' =>
      have c : e.terms.card + e'.terms.card = 2 := by
        rw [← card_lit (s:=s) (n:=n) e,← card_lit (s:=r) (n:=k) e',← card_fork false]; exact c
      have := Multiset.card_pos.mpr e.nonempty
      have := Multiset.card_pos.mpr e'.nonempty
      have p := one_of_card (e:=e) (by omega)
      have q := one_of_card (e:=e') (by omega)
      exact congrArg (fun t => Cell.hit (Sigma.mk (disj (lit n s) (lit k r)) t))
        (congrArg₂ OrTree.both p q)

/-- Two tokens at the root of n ∧ k are a single copy. -/
theorem single_and (h : Γ i = some (conj (lit n s) (lit k r)))
    (two : Nat.card {w : X.W // (X.h w).z = i} = 2) : Single X i := by
  intro zs x l v _ u
  have ty : x.ty = conj (lit n s) (lit k r) :=
    Option.some.inj ((List.cons.inj v.1).1.symm.trans h)
  obtain ⟨c,-⟩ := port_card v u
  rw [two] at c
  cases x with
  | gap A => cases c
  | hit w =>
    obtain ⟨B,t⟩ := w
    obtain rfl : B = _ := ty
    change (extract _ t).support.card = 2 at c
    obtain ⟨m,ne⟩ := t
    have c : (m.map fun w => w.1.terms.card + w.2.terms.card).sum = 2 := by
      rw [← c]
      change _ = (Multiset.map Prod.fst (Multiset.bind m _)).card
      rw [Multiset.map_bind,Multiset.card_bind]
      refine congrArg Multiset.sum (Multiset.map_congr rfl fun w _ => ?_)
      change _ = (Graph.fork true _ _).support.card
      rw [card_fork,card_lit,card_lit]
    have low (w : Expansion ℕ × Expansion ℕ) : 0 < w.1.terms.card ∧ 0 < w.2.terms.card :=
      ⟨Multiset.card_pos.mpr w.1.nonempty,Multiset.card_pos.mpr w.2.nonempty⟩
    obtain ⟨w,m',rfl⟩ : ∃ w m', m = w ::ₘ m' := by
      obtain ⟨w,h⟩ := Multiset.exists_mem_of_ne_zero ne
      exact ⟨w,Multiset.exists_cons_of_mem h⟩
    rw [Multiset.map_cons,Multiset.sum_cons] at c
    have lw := low w
    obtain rfl : m' = 0 := by
      by_contra k
      obtain ⟨w',h⟩ := Multiset.exists_mem_of_ne_zero k
      obtain ⟨m'',rfl⟩ := Multiset.exists_cons_of_mem h
      rw [Multiset.map_cons,Multiset.sum_cons] at c
      have := low w'
      omega
    rw [Multiset.map_zero,Multiset.sum_zero] at c
    have p := one_of_card (e:=w.1) (by omega)
    have q := one_of_card (e:=w.2) (by omega)
    refine congrArg (fun t => Cell.hit (Sigma.mk (conj (lit n s) (lit k r)) t)) (terms_ext ?_)
    exact congrArg (fun p => ({p} : Multiset _)) (Prod.ext p q)

end PWS.LKStar.Hughes
