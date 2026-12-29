import ProofsWithoutSyntax.LKStarMcKinleyBound

/-!
# The bound along one sweep of G8b

The roots that stay are bounded at the slots of σ and the copied context at the slots of φ.
Either the context is copied at most once, or two copies stay within the bound.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.McKinley

open PWS.LKStar.Formula PWS.LKStar.Graph
open PWS.LKStar.Image hiding ends Rows hit blanks
open PWS.LKStar.Compound
open PWS.LKStar.Hughes (asked asked_app asked_true asked_quiet add_unique fold_left fold_right
  route_asked tag_blanks add_gap sweep_quiet bare shape fold_blank_left fold_blank_right)
open Perm (Val Addr)
open Compound.Cell

variable {A B : Formula} {x y z u v a b c : Slot} {l m p q d e f k : Rows} {w t : Marks}
  {R : Compound.Cut} {n : ℕ} {σ φ : Slot → Prop}

/-! ## Restriction -/

lemma slice_fit {K : Set ℕ} (h : Slice K x y) : Fit x y := by
  induction h with
  | gap A => exact .refl _
  | lit a b i => split <;> [exact .refl _; exact .off _]
  | par _ _ i j => exact i.par j
  | tensor _ _ i j => exact fit_join i j
  | drop => exact .off _
  | plus a b _ _ i j => exact i.add j a b

lemma prune_fit (h : Prune x l m) : Fitted l m := by
  exact List.Forall₂.imp (fun _ _ => slice_fit) h

lemma rejoin_fit {z : Slot} (h : Rejoin x l d y m e z p k) :
    ∃ a b c g, p = a ++ c ∧ Fold b g k ∧ Fitted l a ∧ Fitted d b ∧ Fitted m c ∧ Fitted e g ∧
      z.ty = conj x.ty y.ty ∧
      ∀ v w, Fit (hit v) x → Fit (hit w) y → Fit (hit (Perm.andVal v w)) z := by
  obtain ⟨a,b,c,g,s,ha,hb,hc,hg,rfl,F⟩ := h
  have ty (f : ℕ → ℕ) (x : Slot) : (x.rename f).ty = x.ty := by cases x <;> rfl
  have cut {f : ℕ → ℕ} {l d a b : Rows} (h : Fitted (tag f l ++ tag f d) (a ++ b))
      (e : ctx a = ctx l) : Fitted l a ∧ Fitted d b := by
    obtain ⟨i,j⟩ := parts h (len_eq (e.trans (ctx_tag f).symm))
    exact ⟨((fits_refl l).tagged f).trans i,((fits_refl d).tagged f).trans j⟩
  have both : Fitted (tag even l ++ tag even d) (a ++ b) →
      Fitted (tag odd m ++ tag odd e) (c ++ g) →
      Fitted l a ∧ Fitted d b ∧ Fitted m c ∧ Fitted e g := fun i j =>
    ⟨(cut i ha).1,(cut i ha).2,(cut j hc).1,(cut j hc).2⟩
  have len : (a ++ b).length = (tag even l ++ tag even d).length := by
    have i := len_eq (ha.trans (ctx_tag even).symm)
    have j := len_eq (hb.trans (ctx_tag even).symm)
    rw [List.length_append,List.length_append,i,j]
  generalize hx : x.rename even = x' at s
  generalize hy : y.rename odd = y' at s
  generalize hr : a ++ b ++ (c ++ g) = r at s
  have tx := ty even x
  have ty' := ty odd y
  rw [hx] at tx
  rw [hy] at ty'
  cases s with
  | join v w =>
    obtain ⟨i,j⟩ := List.append_inj hr len
    obtain ⟨h₁,h₂,h₃,h₄⟩ := both (i ▸ fits_refl _) (j ▸ fits_refl _)
    refine ⟨a,b,c,g,rfl,F,h₁,h₂,h₃,h₄,congrArg₂ conj tx ty',fun v' w' i j => ?_⟩
    exact fit_join (hx ▸ i.rename even) (hy ▸ j.rename odd)
  | left A h =>
    obtain ⟨i,j⟩ := List.append_inj hr len
    obtain ⟨h₁,h₂,h₃,h₄⟩ := both (i ▸ fits_refl _) (j ▸ prune_fit h)
    refine ⟨a,b,c,g,rfl,F,h₁,h₂,h₃,h₄,congrArg₂ conj tx ty',fun v' w' i j => .empty ?_⟩
    exact congrArg gap (congrArg₂ conj (tx.trans i.ty) (ty'.trans j.ty))
  | right B h =>
    obtain ⟨i,j⟩ := List.append_inj hr (by rw [(prune_fit h).length_eq.symm]; exact len)
    obtain ⟨h₁,h₂,h₃,h₄⟩ := both (i ▸ prune_fit h) (j ▸ fits_refl _)
    refine ⟨a,b,c,g,rfl,F,h₁,h₂,h₃,h₄,congrArg₂ conj tx ty',fun v' w' i j => .empty ?_⟩
    exact congrArg gap (congrArg₂ conj (tx.trans i.ty) (ty'.trans j.ty))

/-! ## Marks -/

lemma tickets_rel {P : Slot → Slot → Prop} {a : List Ticket} (d : ∀ p ∈ a, Fits p) :
    List.Forall₂ P (stay (a.map Prod.fst)) (a.filterMap Prod.snd) ↔
      ∀ p ∈ a, ∀ y, p.2 = some y → P p.1.1 y := by
  induction a with
  | nil => exact iff_of_true .nil (fun _ m => by cases m)
  | cons p a ih =>
    obtain ⟨e,f⟩ := List.forall_mem_cons.mp d
    rw [List.forall_mem_cons,← ih f]
    rcases p with ⟨⟨x,b⟩,_|y⟩
    · obtain rfl : b = true := e
      exact ⟨fun h => ⟨fun _ k => (by cases k),h⟩,fun h => h.2⟩
    · obtain ⟨rfl,_⟩ : b = false ∧ y.ty = x.ty := e
      change List.Forall₂ P (x :: _) (y :: _) ↔ _
      rw [List.forall₂_cons]
      exact and_congr_left' ⟨fun h z k => Option.some.inj k ▸ h,fun h => h y rfl⟩

lemma route_rel {P : Slot → Slot → Prop} (r : Route w t l m) (h : List.Forall₂ P (stay w) l) :
    List.Forall₂ P (stay t) m := by
  obtain ⟨a,b,p,f,rfl,rfl,rfl,rfl⟩ := r
  exact (tickets_rel fun x m => f x (p.mem_iff.mpr m)).mpr
    fun x m => (tickets_rel f).mp h x (p.mem_iff.mpr m)

lemma route_marks (r : Route w t l m) : (asked w).Perm (asked t) := by
  obtain ⟨a,b,p,f,rfl,rfl,rfl,rfl⟩ := r
  exact (p.map _).filterMap _

/-- The number of wires or of witnesses. -/
def girthTree : (A : Formula) → Tree ℕ A → ℕ
  | .lit _ _, t => (Expansion.terms t).card
  | .conj _ _, t => (Expansion.terms t).card
  | .disj _ _, _ => 1

def girth : Slot → ℕ
  | gap _ => 0
  | hit v => girthTree v.1 v.2

lemma girth_pos (v : Val ℕ) : 0 < girth (hit v) := by
  obtain ⟨A,t⟩ := v
  cases A with
  | lit | conj => exact Multiset.card_pos.mpr t.nonempty
  | disj => exact Nat.one_pos

lemma girth_add (o : Positive z.ty) (h : AddCell x y z) : girth z = girth x + girth y := by
  cases h with
  | left => exact (Nat.zero_add _).symm
  | right => rfl
  | plus A s t =>
    cases A with
    | lit | conj => exact Multiset.card_add _ _
    | disj => exact o.elim

/-- How often the context is copied. -/
def load (w : Marks) : ℕ := ((asked w).map girth).sum

lemma load_app : load (w ++ t) = load w + load t := by simp [load]

lemma load_zero (h : load w = 0) : live (asked w) = [] := by
  unfold load at h
  generalize asked w = l at h
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons,List.sum_cons] at h
    cases x with
    | gap => exact ih (by omega)
    | hit v => have := girth_pos v; omega

lemma fit_of_bare (h : bare x = bare y) : Fit y x := by
  have k := congrArg (Cell.rename fun _ => 0) h
  unfold bare at k
  rw [rename_twice,rename_twice] at k
  have a : Fit y (y.rename ((fun _ => 0) ∘ fun _ => ())) := (Fit.refl y).rename _
  rw [← k] at a
  refine a.trans ?_
  cases x with
  | gap => exact .refl _
  | hit v => exact .on (fitTree_named _ _)

lemma fit_of_shape (h : shape l = shape m) : Fitted m l := by
  induction m generalizing l with
  | nil => cases l <;> [exact .nil; cases h]
  | cons x m ih =>
    cases l with
    | nil => cases h
    | cons y l =>
      obtain ⟨a,b⟩ := List.cons.inj h
      exact .cons (fit_of_bare a) (ih b)

/-- Nothing happens without a mark. -/
lemma sweep_none (h : Sweep forest R A z f w l d) (n : load w = 0) :
    Fitted (stay w) l ∧ d = blanks (ctx f) :=
  (sweep_quiet h (load_zero n)).imp fit_of_shape id

/-! ## The sweep -/

/-- What the bound σ on the staying roots must satisfy. -/
structure Mild (σ : Slot → Prop) : Prop where
  closed : Closed σ
  gap : ∀ A, σ (gap A)
  par : ∀ {x y}, σ (par x y) → σ x ∧ σ y
  add : ∀ {x y z}, AddCell x y z → σ z → σ x ∧ σ y
  join : ∀ {v w}, σ (hit (Perm.andVal v w)) → σ (hit v) ∧ σ (hit w)

lemma mild_void : Mild Void :=
  ⟨void_closed,void_gap,void_par,void_add,fun h => (not_void h).elim⟩

lemma mild_all : Mild fun _ => True :=
  ⟨fun _ _ _ _ => trivial,fun _ => trivial,fun _ => ⟨trivial,trivial⟩,
    fun _ _ => ⟨trivial,trivial⟩,fun _ => ⟨trivial,trivial⟩⟩

/-- The bound for any property τ of the witnesses that passes to smaller trees. -/
theorem sweep_within (h : Sweep forest R A z f w l d) (o : Positive A) (C T : Prop)
    {τ : Slot → Prop} (hf : ∀ {x y}, τ x → Fit x y → τ y)
    (hj : ∀ {v w}, τ (hit (Perm.andVal v w)) → τ (hit v) ∧ τ (hit w))
    (hσ : Mild σ) (mode : C ∨ (Doubles φ ∧ (∀ x, φ x → σ x) ∧ Closed φ))
    (tight : T → C ∨ ∀ x, σ x) (zt : z.ty = A.dual)
    (plug : ∀ a s i, lit a (!s) = A → σ (hit (atom a s i)) → Fit (hit (atom a s i)) z)
    (main : ∀ {x y u v l m p q c}, conj x.ty y.ty = A → z = par u v → (T → τ x ∧ τ y) →
      Orders R x l y m u v f p q c → Rel σ l p ∧ Rel σ m q ∧ Rel φ f c)
    (n : ∀ x ∈ asked w, x.ty = A ∧ (T → τ x)) (cnt : C → load w ≤ 1) :
    Rel σ (stay w) l ∧ Rel φ f d := by
  have point (a : ℕ) (s : Bool) (i : ℕ) (e : lit a (!s) = A) :
      z.ty = (hit (atom a s i) : Slot).ty ∧ (σ (hit (atom a s i)) → Fit (hit (atom a s i)) z) :=
    ⟨by rw [zt,← e]; simp [dual]; rfl,plug a s i e⟩
  -- Two copies of the context.
  have fold {w t : Marks} {l m d e d' e' k : Rows} (h : Sweep forest R A z f w l d)
      (h' : Sweep forest R A z f t m e) (g : C → load w + load t ≤ 1) (i : Rel φ f d)
      (j : Rel φ f e) (i' : Fitted d d') (j' : Fitted e e') (F : Fold d' e' k) : Rel φ f k := by
    have tr {d d' : Rows} (i : Rel φ f d) (j : Fitted d d') : Rel φ f d' := by
      clear * - i j
      induction i generalizing d' with
      | nil => cases j; exact .nil
      | cons a _ ih =>
        cases j with
        | cons b j => exact .cons ⟨b.ty.trans a.1,fun s => (a.2 s).trans b⟩ (ih j)
    rcases mode with c|⟨D,-,-⟩
    · rcases Nat.eq_zero_or_pos (load w) with n|n
      · obtain ⟨-,rfl⟩ := sweep_none h n
        have r := tr j j'
        rw [fits_of_blanks i',← r.ctx] at F
        rw [fold_left F]; exact r
      · obtain ⟨-,rfl⟩ := sweep_none h' (by have := g c; omega)
        have r := tr i i'
        rw [fits_of_blanks j',← r.ctx] at F
        rw [fold_right F]; exact r
    · exact (tr i i').double D (tr j j') F
  induction h with
  | ax a i => exact ⟨.refl _,rel_blanks _⟩
  | plugL i e => exact ⟨.cons (point _ true i e) .nil,.refl _⟩
  | plugR i e => exact ⟨.cons (point _ false i e) .nil,.refl _⟩
  | perm r _ ih =>
    have p := route_marks r
    obtain ⟨L,M⟩ := ih (fun x m => n x (p.mem_iff.mp m)) (fun c => by
      have := cnt c
      unfold load at this ⊢
      rwa [(p.map girth).sum_eq])
    exact ⟨route_rel r L,M⟩
  | gap B _ ih =>
    obtain ⟨L,M⟩ := ih n cnt
    exact ⟨.cons ⟨rfl,fun _ => .refl _⟩ L,M⟩
  | @par x y a b w l d _ ih =>
    obtain ⟨L,M⟩ := ih n cnt
    cases L with | cons i L =>
    cases L with | cons j L =>
    refine ⟨.cons ⟨?_,fun s => ?_⟩ L,M⟩
    · change (par a b).ty = (par x y).ty
      rw [par_ty,par_ty,i.1,j.1]
    · exact (i.2 (hσ.par s).1).par (j.2 (hσ.par s).2)
  | @sum x y u a b c w l d g g' _ ih =>
    obtain ⟨L,M⟩ := ih n cnt
    cases L with | cons i L =>
    cases L with | cons j L =>
    refine ⟨.cons ⟨g'.types.2.trans (i.1.trans g.types.2.symm),fun s => ?_⟩ L,M⟩
    exact (i.2 (hσ.add g s).1).add (j.2 (hσ.add g s).2) g g'
  | @split x y u w l d g _ ih =>
    obtain ⟨n₀,n⟩ := List.forall_mem_cons.mp n
    refine ih ?_ fun c => ?_
    · refine List.forall_mem_cons.mpr ⟨⟨g.types.2.symm.trans n₀.1,fun s => hf (n₀.2 s) (add_fits g).1⟩,
        List.forall_mem_cons.mpr ⟨⟨(g.types.1.symm.trans g.types.2.symm).trans n₀.1,
          fun s => hf (n₀.2 s) (add_fits g).2⟩,n⟩⟩
    · have := cnt c
      have W := girth_add (n₀.1 ▸ o) g
      simp only [load,asked_true,List.map_cons,List.sum_cons] at this ⊢
      omega
  | @mix w t l m d e p k h h' g i j =>
    rw [asked_app] at n
    rw [load_app] at cnt
    obtain ⟨L,M⟩ := i (fun v m => n v (List.mem_append_left _ m)) fun c => by have := cnt c; omega
    obtain ⟨L',M'⟩ := j (fun v m => n v (List.mem_append_right _ m)) fun c => by have := cnt c; omega
    obtain ⟨rfl,F⟩ := g
    refine ⟨?_,fold h h' cnt M M' ((fits_refl d).tagged even) ((fits_refl e).tagged odd) F⟩
    rw [stay_app]
    exact List.rel_append (Rel.tagged even L) (Rel.tagged odd L')
  | @tensor b c x y u w t l m d e p k h h' g i j =>
    change ∀ v ∈ asked (w ++ t), _ at n
    change C → load (w ++ t) ≤ 1 at cnt
    rw [asked_app] at n
    rw [load_app] at cnt
    obtain ⟨L,M⟩ := i (fun v m => n v (List.mem_append_left _ m))
      fun c => by have := cnt c; change load w ≤ 1; omega
    obtain ⟨L',M'⟩ := j (fun v m => n v (List.mem_append_right _ m))
      fun c => by have := cnt c; change load t ≤ 1; omega
    cases L with | cons a L =>
    cases L' with | cons a' L' =>
    obtain ⟨_,_,_,_,rfl,F,r₁,r₂,r₃,r₄,ty,J⟩ := rejoin_fit g
    refine ⟨.cons ⟨ty.trans (congrArg₂ conj a.1 a'.1),fun s => ?_⟩ ?_,fold h h' cnt M M' r₂ r₄ F⟩
    · exact J _ _ (a.2 (hσ.join s).1) (a'.2 (hσ.join s).2)
    · change Rel σ (stay (w ++ t)) _
      rw [stay_app]
      exact List.rel_append (Rel.trans hσ.closed L r₁.rel) (Rel.trans hσ.closed L' r₃.rel)
  | @fire b c x y w t l m d e p k eq h h' g i j =>
    change ∀ v ∈ hit (Perm.andVal b c) :: asked (w ++ t), _ at n
    obtain ⟨n₀,n⟩ := List.forall_mem_cons.mp n
    change C → load ((hit (Perm.andVal b c),true) :: (w ++ t)) ≤ 1 at cnt
    have cnt' : C → load w = 0 ∧ load t = 0 := fun c' => by
      have := cnt c'
      have W := girth_pos (Perm.andVal b c)
      simp only [load,asked_true,asked_app,List.map_cons,List.sum_cons,List.map_append,
        List.sum_append] at this ⊢
      omega
    rw [asked_app] at n
    obtain ⟨L,M⟩ := i (fun v m => n v (List.mem_append_left _ m))
      fun c => by have := cnt' c; change load w ≤ 1; omega
    obtain ⟨L',M'⟩ := j (fun v m => n v (List.mem_append_right _ m))
      fun c => by have := cnt' c; change load t ≤ 1; omega
    have tx : T → τ x ∧ τ y := fun s => by
      obtain ⟨tb,tc⟩ := hj (n₀.2 s)
      rcases tight s with c'|al
      · have r := (sweep_none h (cnt' c').1).1
        have r' := (sweep_none h' (cnt' c').2).1
        cases r with | cons r _ =>
        cases r' with | cons r' _ =>
        exact ⟨hf tb r,hf tc r'⟩
      · cases L with | cons a L =>
        cases L' with | cons a' L' =>
        exact ⟨hf tb (a.2 (al _)),hf tc (a'.2 (al _))⟩
    cases L with | cons a L =>
    cases L' with | cons a' L' =>
    obtain ⟨u,v,p,q,r,s,r',g',rfl,O,hp,hq,rfl,F,G⟩ := g
    obtain ⟨N,N',K⟩ := main ((congrArg₂ conj a.1 a'.1).trans eq) rfl tx O
    obtain ⟨N₁,N₂⟩ := parts N (len_eq hp)
    obtain ⟨N₃,N₄⟩ := parts N' (len_eq hq)
    refine ⟨?_,?_⟩
    · change Rel σ (stay (w ++ t)) _
      rw [stay_app]
      exact List.rel_append (Rel.trans hσ.closed L N₁) (Rel.trans hσ.closed L' N₃)
    · rcases mode with c'|⟨D,le,cl⟩
      · obtain ⟨-,rfl⟩ := sweep_none h (cnt' c').1
        obtain ⟨-,rfl⟩ := sweep_none h' (cnt' c').2
        rw [rel_of_blanks hσ.gap N₂,rel_of_blanks hσ.gap N₄] at F
        have e : g' = blanks (ctx f) := by
          have := fold_left (l:=blanks (ctx f)) (by rwa [ctx_blanks])
          exact this
        rw [e,← K.ctx] at G
        rw [fold_left G]; exact K
      · exact ((M.trans cl (Rel.mono N₂ le)).double D (M'.trans cl (Rel.mono N₄ le)) F).double D K G

theorem sweep_bound (h : Sweep forest R A z f w l d) (o : Positive A) (C T : Prop)
    (hσ : Mild σ) (mode : C ∨ (Doubles φ ∧ (∀ x, φ x → σ x) ∧ Closed φ))
    (tight : T → C ∨ ∀ x, σ x) (zt : z.ty = A.dual)
    (plug : ∀ a s i, lit a (!s) = A → σ (hit (atom a s i)) → Fit (hit (atom a s i)) z)
    (main : ∀ {x y u v l m p q c}, conj x.ty y.ty = A → z = par u v → (T → Tight x ∧ Tight y) →
      Orders R x l y m u v f p q c → Rel σ l p ∧ Rel σ m q ∧ Rel φ f c)
    (n : ∀ x ∈ asked w, x.ty = A ∧ (T → Tight x)) (cnt : C → load w ≤ 1) :
    Rel σ (stay w) l ∧ Rel φ f d :=
  sweep_within h o C T (τ:=Tight) Tight.fit Tight.join hσ mode tight zt plug main n cnt

end PWS.LKStar.McKinley
