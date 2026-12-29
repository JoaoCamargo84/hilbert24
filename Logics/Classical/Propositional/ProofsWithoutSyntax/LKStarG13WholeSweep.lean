import ProofsWithoutSyntax.LKStarG13Whole
import ProofsWithoutSyntax.LKStarUnitEGentzenInk
import ProofsWithoutSyntax.LKStarUnitECompoundHollow

/-!
# G13 I2: the calculation on ports without unwanted weakening

`calculate_likes`: let no part of the two ports be unused, except for parts with the property H.
Then every context root keeps the shape of its tree in every result, and Mix does not arise.
Two cases satisfy the hypothesis `Fit` on H.

* H is false. Then Mix is allowed (`fit_never`).
* H holds for the hollow formulas and both inputs are without Mix (`fit_hollow`). The new point is
  `alone`: a proof without Mix that uses a root which is always true has no other vertex.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.G13.Whole

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural PWS.LKStar.Units.Structural.Compound
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val)
open PWS.LKStar.Units.Structural.Wide (truth atom graph_atom)
open PWS.LKStar.Units.Structural.Gentzen (graph_truth)
open PWS.LKStar.Units.Structural.Atomic (glue)
open PWS.LKStar.Units.Structural.Compound.Cell

variable {H : Formula → Prop} {x y z u v : Slot} {l m p q d e f k : Rows} {w t : Marks}
  {A B : Formula} {R : Compound.Cut} {b : Bool}

/-! ## The number of Mix rules is not negative -/

lemma worth_atom (n i : ℕ) (s : Bool) : worth (hit (atom n s i)) = 1 := by
  have : (hit (atom n s i)).draw.support.card = 1 := by
    change (Wide.graph (atom n s i)).support.card = 1
    rw [graph_atom]; rfl
  unfold worth
  rw [this]; rfl

lemma worth_truth (i : ℕ) : worth (hit (truth i)) = 2 := by
  have : (hit (truth i)).draw.support.card = 1 := by
    change (Wide.graph (truth i)).support.card = 1
    rw [graph_truth]; rfl
  unfold worth
  rw [this]; rfl

lemma factor_low (h : Factor l) : 2 ≤ gain l := by
  induction h with
  | one i => rw [gain_cons,worth_truth,gain_nil]; norm_num
  | ax a i => rw [gain_cons,gain_cons,worth_atom,worth_atom,gain_nil]; norm_num
  | perm r _ ih => rwa [← gain_perm r]
  | gap A _ ih => rw [gain_cons,worth_gap]; omega
  | par _ ih => simp only [gain_cons,worth_par] at ih ⊢; omega
  | sum a _ _ _ ih => simp only [gain_cons,worth_add a] at ih ⊢; omega
  | tensor a b _ _ i j => simp only [gain_cons,gain_app,worth_join] at i j ⊢; omega
  | mix _ _ i j => rw [gain_app]; omega

lemma sweep_low (h : Sweep forest R A z f w l d) : 2 ≤ gain (input w) := by
  have pair (n i : ℕ) (r s : Bool) : 2 ≤ gain (input [(forest.point n false i,r),
      (forest.point n true i,s)]) := by
    change 2 ≤ gain [hit (atom n false i),hit (atom n true i)]
    rw [gain_cons,gain_cons,worth_atom,worth_atom,gain_nil]; norm_num
  induction h with
  | one i => change 2 ≤ gain [hit (truth i)]; rw [gain_cons,worth_truth,gain_nil]; norm_num
  | ax n i => exact pair n i _ _
  | plugL i e => exact pair _ i _ _
  | plugR i e => exact pair _ i _ _
  | perm r _ ih => rwa [← gain_perm (route_input r)]
  | gap B _ ih => rw [input_cons,gain_cons,worth_gap]; simpa using ih
  | par _ ih =>
    simp only [input_cons,gain_cons] at ih ⊢
    change 2 ≤ worth (par _ _) + _
    rw [worth_par]; omega
  | sum i _ _ ih | split i _ ih =>
    simp only [input_cons,gain_cons] at ih ⊢
    rw [worth_add i]; omega
  | mix _ _ _ i j => rw [input_app,gain_app]; omega
  | tensor _ _ _ i j | fire _ _ _ _ i j =>
    simp only [input_cons,gain_cons,input_app,gain_app] at i j ⊢
    change 2 ≤ worth (hit (Perm.andVal _ _)) + _
    rw [worth_join]; omega

/-! ## A root that is always true -/

/-- The tree uses a disjunct that is always true, at every conjunction on both sides. -/
def Sure : (A : Formula) → Tree ℕ A → Prop
  | .lit _ _, _ => False
  | .top, _ => True
  | .bot, _ => False
  | .conj A B, s => ∀ w ∈ s.terms, Sure A w.1 ∧ Sure B w.2
  | .disj A _, .left s => Sure A s
  | .disj _ B, .right t => Sure B t
  | .disj A B, .both s t => Sure A s ∨ Sure B t

def SureCell : Slot → Prop
  | gap _ => False
  | hit v => Sure v.1 v.2

/-- If the dual is hollow and only hollow parts are unused then the tree is sure. -/
lemma sure_of (h : Hollow A.dual) (t : Tree ℕ A) (k : WholeTree Hollow A t) : Sure A t := by
  induction A with
  | lit | bot => exact h.elim
  | top => trivial
  | conj A B i j => exact fun w m => ⟨i h.1 w.1 (k w m).1,j h.2 w.2 (k w m).2⟩
  | disj A B i j =>
    cases t with
    | left s => exact h.elim (fun h => i h s k.1) fun h => (hollow_dual B k.2 h).elim
    | right t => exact h.elim (fun h => (hollow_dual A k.1 h).elim) fun h => j h t k.2
    | both s t => exact h.imp (fun h => i h s k.1) fun h => j h t k.2

lemma sure_glue {s t : Tree ℕ A} (h : Sure A (glue A s t)) : Sure A s ∨ Sure A t := by
  induction A with
  | lit | bot => exact h.elim
  | top => exact .inl trivial
  | conj A B => exact .inl fun w m => h w (Multiset.mem_add.mpr (.inl m))
  | disj A B i j =>
    cases s <;> cases t
    · exact i h
    · exact h
    · exact h.elim (fun h => (i h).imp id .inl) fun h => .inr (.inr h)
    · exact h.symm
    · exact j h
    · exact h.elim (fun h => .inr (.inl h)) fun h => (j h).imp id .inr
    · exact h.elim (fun h => (i h).imp .inl id) fun h => .inl (.inr h)
    · exact h.elim (fun h => .inl (.inl h)) fun h => (j h).imp .inr id
    · exact h.elim (fun h => (i h).imp .inl .inl) fun h => (j h).imp .inr .inr

lemma sure_add (h : AddCell x y z) (k : SureCell z) : SureCell x ∨ SureCell y := by
  cases h with
  | left y => exact .inr k
  | right x => exact .inl k
  | plus A s t => exact sure_glue k

lemma sure_par (k : SureCell (par x y)) : SureCell x ∨ SureCell y := by
  cases x <;> cases y
  · exact k.elim
  · exact .inr k
  · exact .inl k
  · exact k

lemma sure_live (k : SureCell x) : x.val ≠ none := by
  cases x with
  | gap => exact k.elim
  | hit => simp [Cell.val]

lemma pick {α : Type} {a c : α} {l m : List α} (h : (a :: l).Perm (c :: m)) :
    (a = c ∧ l.Perm m) ∨ ∃ r, l.Perm (c :: r) ∧ m.Perm (a :: r) := by
  by_cases e : a = c
  · subst e; exact .inl ⟨rfl,h.cons_inv⟩
  · have k : c ∈ l := (List.mem_cons.mp (h.mem_iff.mpr (List.mem_cons_self ..))).resolve_left
      (Ne.symm e)
    have p := List.perm_cons_erase k
    refine .inr ⟨_,p,?_⟩
    exact (((p.cons a).trans (.swap ..)).symm.trans h).cons_inv.symm

lemma live_nil (h : l.Perm m) : live l = [] ↔ live m = [] := by
  have p : (live l).Perm (live m) := h.filterMap Cell.val
  exact ⟨fun e => List.Perm.nil_eq (e ▸ p) |>.symm,fun e => List.Perm.eq_nil (e ▸ p)⟩

lemma live_none (h : live (x :: l) = []) : x = gap x.ty ∧ live l = [] := by
  cases x with
  | gap A => exact ⟨rfl,h⟩
  | hit v => cases h

/-- **Without Mix, a root that is sure leaves no vertex elsewhere.** -/
theorem alone_factor (h : Factor l) (g : gain l = 2) :
    ∀ {x m}, l.Perm (x :: m) → SureCell x → live m = [] := by
  induction h with
  | one i =>
    intro x m r _
    have := r.length_eq
    cases m with
    | nil => rfl
    | cons => simp at this
  | ax a i =>
    intro x m r k
    have := r.mem_iff.mpr (List.mem_cons_self ..)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at this
    rcases this with rfl|rfl <;> exact k.elim
  | perm r _ ih => exact fun s k => ih (by rwa [gain_perm r]) (r.trans s) k
  | @gap A l _ ih =>
    intro x m r k
    rcases pick r with ⟨rfl,_⟩|⟨s,a,c⟩
    · exact k.elim
    · rw [live_nil c]
      have := ih (m:=s) (by rw [gain_cons,worth_gap] at g; omega) a k
      exact this
  | @par y z l _ ih =>
    have ih {x m} := @ih (by simp only [gain_cons,worth_par] at g ⊢; omega) x m
    intro x m r k
    rcases pick r with ⟨rfl,r'⟩|⟨s,a,c⟩
    · rw [← live_nil r']
      rcases sure_par k with k|k
      · exact (live_none (ih (.refl _) k)).2
      · exact (live_none (ih (.swap ..) k)).2
    · rw [live_nil c]
      have := ih (m:=y :: z :: s) (((a.cons z).cons y).trans
        (((List.Perm.swap x z s).cons y).trans (.swap ..))) k
      obtain ⟨e,this⟩ := live_none this
      obtain ⟨e',this⟩ := live_none this
      rw [e,e']
      exact this
  | @sum y z u l a hy hz _ ih =>
    have ih {x m} := @ih (by simp only [gain_cons,worth_add a] at g ⊢; omega) x m
    have no {l : Rows} {x : Slot} (n : x.val ≠ none) (h : live (x :: l) = []) : False := by
      rw [(live_none h).1] at n
      exact n rfl
    intro x m r k
    rcases pick r with ⟨rfl,r⟩|⟨s,a',c⟩
    · rcases sure_add a k with k|k
      · exact (no hz (ih (.refl _) k)).elim
      · exact (no hy (ih (.swap ..) k)).elim
    · exact (no hy (ih (m:=y :: z :: s) (((a'.cons z).cons y).trans
        (((List.Perm.swap x z s).cons y).trans (.swap ..))) k)).elim
  | @tensor a c l m h h' i j =>
    have lo := factor_low h
    have lo' := factor_low h'
    simp only [gain_cons,gain_app,worth_join] at g lo lo'
    have i {x m} := @i (by rw [gain_cons]; omega) x m
    have j {x m} := @j (by rw [gain_cons]; omega) x m
    intro x r s k
    rcases pick s with ⟨rfl,s'⟩|⟨r',s,_⟩
    · obtain ⟨k₁,k₂⟩ := k (a.2,c.2) (Multiset.mem_singleton_self _)
      rw [← live_nil s',live_app,i (.refl _) k₁,j (.refl _) k₂]
      rfl
    · have mem := s.mem_iff.mpr (List.mem_cons_self ..)
      rcases List.mem_append.mp mem with n|n
      · have := i (((List.perm_cons_erase n).cons _).trans (.swap ..)) k
        cases this
      · have := j (((List.perm_cons_erase n).cons _).trans (.swap ..)) k
        cases this
  | mix h h' _ _ =>
    have lo := factor_low h
    have lo' := factor_low h'
    rw [gain_app] at g
    omega

lemma blank_rows (h : live l = []) : l = blanks (ctx l) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨a,c⟩ := live_none h
    rw [ctx_cons]
    exact congrArg₂ List.cons a (ih c)

/-! ## The two admissible properties -/

/-- Without Mix, if b is true. -/
def Bal (b : Bool) (l : Rows) : Prop := b = true → gain l = 2

structure Fit (H : Formula → Prop) (b : Bool) : Prop where
  lit : ∀ a s, ¬ H (lit a s)
  disj : ∀ {A B}, H (disj A B) → H A ∧ H B
  alone : ∀ {y m}, H y.ty.dual → Filled H y → Sound (y :: m) → Bal b (y :: m) →
    m = blanks (ctx m)

/-- No part may be unused. -/
abbrev Never : Formula → Prop := fun _ => False

theorem fit_never (b : Bool) : Fit Never b := ⟨fun _ _ => id,False.elim,False.elim⟩

theorem fit_hollow : Fit Hollow true where
  lit _ _ := id
  disj := id
  alone {y m} h k s g := by
    cases y with
    | gap A => exact (hollow_dual A k h).elim
    | hit v => exact blank_rows (alone_factor s.factor (g rfl) (.refl _) (sure_of h v.2 k))

lemma filled_par (n : Fit H b) (h : Filled H (par x y)) : Filled H x ∧ Filled H y := by
  cases x <;> cases y
  · exact n.disj h
  · exact h
  · exact h
  · exact h

/-! ## Cuts -/

/-- Every root keeps a tree like the old one. Without Mix in the inputs there is none in the
result. -/
def Loyal (H : Formula → Prop) (b : Bool) (R : Compound.Cut) : Prop :=
  ∀ {x l y m p q}, R x l y m p q → y.ty = x.ty.dual → Filled H x → Filled H y →
    Sound (x :: l) → Sound (y :: m) → Bal b (x :: l) → Bal b (y :: m) →
      Likes l p ∧ Likes m q ∧ Bal b (p ++ q)

lemma Loyal.chain (s : Loyal H b R) (safe : Safe R) (h : Chain R x l y m u v d p q e)
    (a : u.ty = x.ty.dual) (a' : v.ty = y.ty.dual) (hx : Filled H x) (hy : Filled H y)
    (hu : Filled H u) (hv : Filled H v) (i : Sound (x :: l)) (j : Sound (y :: m))
    (k : Sound (u :: v :: d)) (gx : Bal b (x :: l)) (gy : Bal b (y :: m))
    (gu : Bal b (u :: v :: d)) :
    Likes l p ∧ Likes m q ∧ Likes d e ∧ Bal b (p ++ q ++ e) := by
  obtain ⟨f,w,t,g,r,hp⟩ := h
  obtain ⟨L,M,G⟩ := s g a hx hu i k gx gu
  cases M with | cons n M =>
  have so := (safe g a i k).2.2
  obtain ⟨N,O,K⟩ := s r (n.ty.trans a') hy (n.filled hv) j (so.perm List.perm_middle) gy
    (fun hb => (gain_perm List.perm_middle).symm.trans (G hb))
  have len : p.length = f.length := by
    rw [← L.length_eq]
    simpa [ctx] using congrArg List.length hp
  obtain ⟨O,P⟩ := O.parts len
  refine ⟨Likes.trans L O,N,Likes.trans M P,fun hb => ?_⟩
  have K := K hb
  simp only [gain_app] at K ⊢
  omega

lemma Loyal.orders (s : Loyal H b R) (safe : Safe R) (h : Orders R x l y m u v d p q e)
    (a : u.ty = x.ty.dual) (a' : v.ty = y.ty.dual) (hx : Filled H x) (hy : Filled H y)
    (hu : Filled H u) (hv : Filled H v) (i : Sound (x :: l)) (j : Sound (y :: m))
    (k : Sound (u :: v :: d)) (gx : Bal b (x :: l)) (gy : Bal b (y :: m))
    (gu : Bal b (u :: v :: d)) :
    Likes l p ∧ Likes m q ∧ Likes d e ∧ Bal b (p ++ q ++ e) := by
  rcases h with h|h
  · exact s.chain safe h a a' hx hy hu hv i j k gx gy gu
  · obtain ⟨L,M,N,G⟩ := s.chain safe h a' a hy hx hv hu j i (k.perm (.swap ..)) gy gx
      (fun hb => (gain_perm (.swap ..)).trans (gu hb))
    refine ⟨M,L,N,fun hb => ?_⟩
    have G := G hb
    simp only [gain_app] at G ⊢
    omega

lemma Loyal.principal (n : Fit H b) (s : Loyal H b R) (safe : Safe R)
    (h : Principal R x l d y m e z f p k) (a : z.ty = (conj x.ty y.ty).dual)
    (hx : Filled H x) (hy : Filled H y) (hz : Filled H z) (hd : Copies f d) (he : Copies f e)
    (i : Sound (x :: (l ++ d))) (j : Sound (y :: (m ++ e))) (t : Sound (z :: f))
    (gx : Bal b (x :: (l ++ d))) (gy : Bal b (y :: (m ++ e))) (gz : Bal b (z :: f)) :
    Likes (l ++ m) p ∧ Likes f k ∧ Bal b (p ++ k) := by
  obtain ⟨u,v,p,q,c,c',r,g,rfl,h,hp,hq,rfl,F,G⟩ := h
  obtain ⟨hu,hv⟩ := filled_par n hz
  rw [par_ty,dual] at a
  obtain ⟨a₁,a₂⟩ := disj.inj a
  obtain ⟨L,M,N,K⟩ := s.orders safe h a₁ a₂ hx hy hu hv i j t.openPar gx gy (fun hb => by
    have gz := gz hb
    rw [gain_cons,worth_par] at gz
    rw [gain_cons,gain_cons]; omega)
  have len {l p : Rows} (h : ctx p = ctx l) : p.length = l.length := by
    simpa [ctx] using congrArg List.length h
  obtain ⟨L₁,L₂⟩ := L.parts (len hp)
  obtain ⟨M₁,M₂⟩ := M.parts (len hq)
  refine ⟨L₁.app M₁,((hd.like L₂).fold (he.like M₂) F).right N G,fun hb => ?_⟩
  have K := K hb
  simp only [gain_app,gain_fold G,gain_fold F] at K ⊢
  omega

lemma sweep_loyal (n : Fit H b) (h : Sweep forest R A z f w l d) (o : Positive A)
    (s : Loyal H b R) (safe : Safe R) (zt : z.ty = A.dual) (zw : Filled H z)
    (zs : Sound (z :: f)) (gz : Bal b (z :: f))
    (a : ∀ v ∈ live (asked w), v.1 = A ∧ Filled H (hit v)) (gw : Bal b (input w)) :
    Likes (stay w) l ∧ (live (asked w) ≠ [] → Likes f d) ∧
      (live (asked w) = [] → d = blanks (ctx f)) ∧ Bal b (l ++ d) := by
  have point {c i : ℕ} {r : Bool} (e : lit c (!r) = A) : Like (hit (atom c r i)) z := by
    subst e
    have ty : z.ty = lit c r := by rw [zt,dual,Bool.not_not]
    cases z with
    | gap B =>
      change B = _ at ty
      subst ty
      exact (n.lit _ _ zw).elim
    | hit v =>
      obtain ⟨B,t⟩ := v
      change B = _ at ty
      subst ty
      exact .on trivial
  have copies {w l d} (k : live (asked w) ≠ [] → Likes f d)
      (k' : live (asked w) = [] → d = blanks (ctx f)) (_ : Sweep forest R A z f w l d) :
      Copies f d := by
    by_cases e : live (asked w) = []
    · exact .inl (k' e)
    · exact .inr (k e)
  have fuse {w t : Marks} {d e k : Rows} (cd : Copies f d) (ce : Copies f e)
      (M : live (asked w) ≠ [] → Likes f d) (M' : live (asked t) ≠ [] → Likes f e)
      (F : Fold (tag even d) (tag odd e) k) (q : live (asked (w ++ t)) ≠ []) : Likes f k := by
    rw [asked_app,live_app] at q
    by_cases r : live (asked w) = []
    · rw [r,List.nil_append] at q
      exact (cd.tagged even).right ((M' q).tagged odd) F
    · exact Copies.left ((M r).tagged even) (ce.tagged odd) F
  have empty {w t : Marks} {d e k : Rows} (M : live (asked w) = [] → d = blanks (ctx f))
      (M' : live (asked t) = [] → e = blanks (ctx f)) (F : Fold (tag even d) (tag odd e) k)
      (q : live (asked (w ++ t)) = []) : k = blanks (ctx f) := by
    rw [asked_app,live_app,List.append_eq_nil_iff] at q
    rw [M q.1,M' q.2,tag_blanks,tag_blanks] at F
    exact F.unique (fold_blanks _)
  induction h with
  | one i =>
    refine ⟨likes_refl _,fun h => (h rfl).elim,fun _ => rfl,fun hb => ?_⟩
    rw [gain_app,gain_blanks,add_zero]; exact gw hb
  | ax c i =>
    refine ⟨likes_refl _,fun h => (h rfl).elim,fun _ => rfl,fun hb => ?_⟩
    rw [gain_app,gain_blanks,add_zero]; exact gw hb
  | plugL i e => exact ⟨.cons (point e) .nil,fun _ => likes_refl _,(nomatch ·),gz⟩
  | plugR i e => exact ⟨.cons (point e) .nil,fun _ => likes_refl _,(nomatch ·),gz⟩
  | perm r _ ih =>
    have p := route_asked r
    obtain ⟨L,M,N,G⟩ := ih (fun v m => a v (p.mem_iff.mp m))
      (fun hb => by rw [gain_perm (route_input r)]; exact gw hb)
    refine ⟨route_like r L,fun h => M fun e => h (List.Perm.eq_nil (e ▸ p.symm)),
      fun h => N (List.Perm.eq_nil (h ▸ p)),fun hb => ?_⟩
    have G := G hb
    rw [gain_app] at G ⊢
    rwa [← gain_perm r.spec.1]
  | gap B _ ih =>
    obtain ⟨L,M,N,G⟩ := ih a (fun hb => by
      have gw := gw hb
      rw [input_cons,gain_cons,worth_gap] at gw; omega)
    refine ⟨.cons (.off B) L,M,N,fun hb => ?_⟩
    have G := G hb
    rw [List.cons_append,gain_cons,worth_gap]; omega
  | @par x y c c' w l d _ ih =>
    obtain ⟨L,M,N,G⟩ := ih a (fun hb => by
      have gw := gw hb
      rw [input_cons,gain_cons] at gw
      change worth (par x y) + _ = 2 at gw
      rw [worth_par] at gw
      rw [input_cons,input_cons,gain_cons,gain_cons]; omega)
    cases L with | cons i L =>
    cases L with | cons j L =>
    refine ⟨.cons (i.par j) L,M,N,fun hb => ?_⟩
    have G := G hb
    change gain (par c c' :: (l ++ d)) = 2
    simp only [List.cons_append,gain_cons,worth_par] at G ⊢
    omega
  | @sum x y u c c' c'' w l d g g' _ ih =>
    obtain ⟨L,M,N,G⟩ := ih a (fun hb => by
      have gw := gw hb
      rw [input_cons,gain_cons,worth_add g] at gw
      rw [input_cons,input_cons,gain_cons,gain_cons]; omega)
    cases L with | cons i L =>
    cases L with | cons j L =>
    refine ⟨.cons (i.add j g g') L,M,N,fun hb => ?_⟩
    have G := G hb
    simp only [List.cons_append,gain_cons,worth_add g'] at G ⊢
    omega
  | @split x y u w l d g _ ih =>
    have key : (∀ v ∈ live (x :: y :: asked w), v.1 = A ∧ Filled H (hit v)) ∧
        (live (u :: asked w) ≠ [] → live (x :: y :: asked w) ≠ []) ∧
        (live (u :: asked w) = [] → live (x :: y :: asked w) = []) := by
      change ∀ v ∈ live (u :: asked w), _ at a
      cases g with
      | left y => exact ⟨a,id,id⟩
      | right x => cases x <;> exact ⟨a,id,id⟩
      | plus B s t =>
        have k := a ⟨B,_⟩ (List.mem_cons_self ..)
        obtain rfl : B = A := k.1
        obtain ⟨c,c'⟩ := filled_plus o k.2
        refine ⟨fun v m => ?_,fun _ h => (nomatch h),fun h => (nomatch h)⟩
        rcases List.mem_cons.mp m with rfl|m
        · exact ⟨rfl,c⟩
        rcases List.mem_cons.mp m with rfl|m
        · exact ⟨rfl,c'⟩
        · exact a v (List.mem_cons_of_mem _ m)
    obtain ⟨L,M,N,G⟩ := ih key.1 (fun hb => by
      have gw := gw hb
      rw [input_cons,gain_cons,worth_add g] at gw
      rw [input_cons,input_cons,gain_cons,gain_cons]; omega)
    exact ⟨L,fun h => M (key.2.1 h),fun h => N (key.2.2 h),G⟩
  | mix h h' g i j =>
    have lo := sweep_low h
    have lo' := sweep_low h'
    have hb : b ≠ true := fun hb => by
      have gw := gw hb
      rw [input_app,gain_app] at gw
      omega
    rw [asked_app,live_app] at a
    obtain ⟨L,M,N,_⟩ := i (fun v m => a v (List.mem_append_left _ m)) (fun h => (hb h).elim)
    obtain ⟨L',M',N',_⟩ := j (fun v m => a v (List.mem_append_right _ m)) (fun h => (hb h).elim)
    obtain ⟨rfl,F⟩ := g
    refine ⟨?_,fuse (copies M N h) (copies M' N' h') M M' F,empty N N' F,fun h => (hb h).elim⟩
    rw [stay_app]
    exact Likes.app (Likes.tagged even L) (Likes.tagged odd L')
  | @tensor c c' x y u w t l m d e p k h h' g i j =>
    change ∀ v ∈ live (asked (w ++ t)), _ at a
    rw [asked_app,live_app] at a
    have lo := sweep_low h
    have lo' := sweep_low h'
    rw [input_cons,gain_cons] at lo lo'
    have gw (hb : b = true) : worth (hit c) + worth (hit c') - 2 + (gain (input w) +
        gain (input t)) = 2 := by
      have gw := gw hb
      rw [input_cons,input_app,gain_cons,gain_app] at gw
      change worth (hit (Perm.andVal c c')) + _ = 2 at gw
      rwa [worth_join] at gw
    obtain ⟨L,M,N,G⟩ := i (fun v m => a v (List.mem_append_left _ m))
      (fun hb => by have := gw hb; rw [input_cons,gain_cons]; omega)
    obtain ⟨L',M',N',G'⟩ := j (fun v m => a v (List.mem_append_right _ m))
      (fun hb => by have := gw hb; rw [input_cons,gain_cons]; omega)
    have cd := copies (w:=(hit c,false) :: w) M N h
    have ce := copies (w:=(hit c',false) :: t) M' N' h'
    cases L with | cons r L =>
    cases L' with | cons r' L' =>
    obtain ⟨v,rfl⟩ : ∃ v, x = hit v := by cases r; exact ⟨_,rfl⟩
    obtain ⟨v',rfl⟩ : ∃ v, y = hit v := by cases r'; exact ⟨_,rfl⟩
    obtain ⟨rfl,rfl,F⟩ := rejoin_live g
    refine ⟨.cons ((r.rename even).join (r'.rename odd)) ?_,
      fuse (w:=w) (t:=t) cd ce M M' F,empty (w:=w) (t:=t) N N' F,fun hb => ?_⟩
    · change Likes (stay (w ++ t)) _
      rw [stay_app]
      exact Likes.app (Likes.tagged even L) (Likes.tagged odd L')
    · have G := G hb
      have G' := G' hb
      have e₁ := worth_rename even (hit v)
      have e₂ := worth_rename odd (hit v')
      change worth (hit (v.rename even)) = _ at e₁
      change worth (hit (v'.rename odd)) = _ at e₂
      simp only [List.cons_append,gain_cons,gain_app,gain_fold F,gain_tag] at G G' ⊢
      rw [worth_join,e₁,e₂]
      omega
  | @fire c c' x y w t l m d e p k eq h h' g i j =>
    change ∀ v ∈ Perm.andVal c c' :: live (asked (w ++ t)), _ at a
    obtain ⟨n₀,a⟩ := List.forall_mem_cons.mp a
    rw [asked_app,live_app] at a
    have lo := sweep_low h
    have lo' := sweep_low h'
    rw [input_cons,gain_cons] at lo lo'
    have gw (hb : b = true) : worth (hit c) + worth (hit c') - 2 + (gain (input w) +
        gain (input t)) = 2 := by
      have gw := gw hb
      rw [input_cons,input_app,gain_cons,gain_app] at gw
      change worth (hit (Perm.andVal c c')) + _ = 2 at gw
      rwa [worth_join] at gw
    obtain ⟨L,M,N,G⟩ := i (fun v m => a v (List.mem_append_left _ m))
      (fun hb => by have := gw hb; rw [input_cons,gain_cons]; omega)
    obtain ⟨L',M',N',G'⟩ := j (fun v m => a v (List.mem_append_right _ m))
      (fun hb => by have := gw hb; rw [input_cons,gain_cons]; omega)
    have cd := copies (w:=(hit c,false) :: w) M N h
    have ce := copies (w:=(hit c',false) :: t) M' N' h'
    have so := (h.safe safe zt zs).2.2
    have so' := (h'.safe safe zt zs).2.2
    cases L with | cons r L =>
    cases L' with | cons r' L' =>
    obtain ⟨fb,fc⟩ := filled_and n₀.2
    obtain ⟨P,Q,K⟩ := s.principal n safe g (by rw [zt,r.ty,r'.ty,← eq]; rfl) (r.filled fb)
      (r'.filled fc) zw cd ce so so' zs G G' gz
    refine ⟨?_,fun _ => Q,(nomatch ·),K⟩
    change Likes (stay (w ++ t)) _
    rw [stay_app]
    exact Likes.trans (Likes.app L L') P

lemma Loyal.receive (n : Fit H b) (s : Loyal H b R) (safe : Safe R) {v : Val ℕ}
    (h : Receive forest R (hit v) l y m p q) (e : y.ty = v.1.dual) (hx : Filled H (hit v))
    (hy : Filled H y) (j : Sound (y :: m)) (gx : Bal b (hit v :: l)) (gy : Bal b (y :: m)) :
    Likes l p ∧ Likes m q ∧ Bal b (p ++ q) := by
  obtain ⟨o,h⟩ := h
  have k := sweep_loyal n h o s safe e hy j gy
    (by
      rw [asked_true,asked_quiet]
      intro w m
      obtain rfl := List.mem_singleton.mp m
      exact ⟨rfl,hx⟩)
    (by rw [input_cons,input_quiet]; exact gx)
  rw [stay_true,stay_quiet,asked_true,asked_quiet] at k
  exact ⟨k.1,k.2.1 (by intro h; cases h),k.2.2.2⟩

lemma likes_blank (h : m = blanks (ctx m)) : Likes m (blanks (ctx m)) := by
  rw [← h]; exact likes_refl _

lemma Loyal.round (n : Fit H b) (s : Loyal H b R) (safe : Safe R) :
    Loyal H b (Round forest R) := by
  intro x l y m p q h e hx hy i j gx gy
  have hit_of {x : Slot} (h : x.val ≠ none) : ∃ v, x = Cell.hit v := by
    cases x with
    | gap => exact (h rfl).elim
    | hit v => exact ⟨v,rfl⟩
  cases h with
  | erase g =>
    cases g with
    | left A =>
      refine ⟨likes_refl _,likes_blank (n.alone (by rw [e,dual_dual]; exact hx) hy j gy),
        fun hb => ?_⟩
      have := gx hb
      rw [gain_cons,worth_gap] at this
      rw [gain_app,gain_blanks]; omega
    | right _ _ B =>
      have e : B = x.ty.dual := e
      refine ⟨likes_blank (n.alone (by rw [← e]; exact hy) hx i gx),likes_refl _,fun hb => ?_⟩
      have := gy hb
      rw [gain_cons,worth_gap] at this
      rw [gain_app,gain_blanks]; omega
  | left a _ g =>
    obtain ⟨v,rfl⟩ := hit_of a
    exact s.receive n safe g e hx hy j gx gy
  | right _ a g =>
    obtain ⟨v,rfl⟩ := hit_of a
    obtain ⟨L,M,G⟩ := s.receive n safe g (turn e) hy hx i gy gx
    exact ⟨M,L,fun hb => (gain_perm List.perm_append_comm).trans (G hb)⟩

/-- **Every context root keeps the shape of its tree**, whichever choices the calculation makes. The
contexts are arbitrary. -/
theorem calculate_likes (n : Fit H b) (h : Calculate forest x l y m p q) (e : y.ty = x.ty.dual)
    (hx : Filled H x) (hy : Filled H y) (i : Sound (x :: l)) (j : Sound (y :: m))
    (gx : Bal b (x :: l)) (gy : Bal b (y :: m)) : Likes l p ∧ Likes m q ∧ Bal b (p ++ q) := by
  have all (k : ℕ) : Loyal H b (run forest k) := by
    induction k with
    | zero => intro _ _ _ _ _ _ h; exact False.elim h
    | succ k ih => exact ih.round n (run_correct k).1
  exact all _ h e hx hy i j gx gy

end PWS.LKStar.Units.Structural.G13.Whole
