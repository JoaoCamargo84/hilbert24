import ProofsWithoutSyntax.LKStarMcKinleyFine

/-!
# Cuts on a formula whose dual has only disjunctions

Let every wire of one premise occur once at the cut, and let the dual side of the cut have
no conjunction. Then the calculation of G8b does not enlarge the roots of the premise with
the conjunction, no matter how often it uses the cut formula.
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

/-- In every witness of a conjunction both sides are tight. -/
def Broad : Slot → Prop
  | gap _ => True
  | hit ⟨conj A B,t⟩ => ∀ w ∈ Expansion.terms t, TightTree A w.1 ∧ TightTree B w.2
  | _ => False

lemma Broad.fit (k : Broad x) (h : Fit x y) : Broad y := by
  cases h with
  | off => trivial
  | @on A s t h =>
    cases A with
    | lit | disj => exact k.elim
    | conj A B =>
      intro w m
      obtain ⟨v,n,a,b⟩ := h.1 w m
      exact ⟨tightTree_fit a (k v n).1,tightTree_fit b (k v n).2⟩

lemma Broad.join {v w : Val ℕ} (h : Broad (hit (Perm.andVal v w))) :
    Tight (hit v) ∧ Tight (hit w) := h (v.2,w.2) (Multiset.mem_singleton_self _)

/-- The bound along a sweep, for any condition on the asked slots that gives tight sides. -/
theorem sweep_broad (h : Sweep forest R A z f w l d) (o : Positive A) (C T : Prop) {τ : Slot → Prop}
    (low : ∀ {x y}, τ x → Fit x y → τ y)
    (inner : ∀ {v w}, τ (hit (Perm.andVal v w)) → Tight (hit v) ∧ Tight (hit w))
    (hσ : Mild σ) (mode : C ∨ (Doubles φ ∧ (∀ x, φ x → σ x) ∧ Closed φ))
    (tight : T → C ∨ ∀ x, σ x) (zt : z.ty = A.dual)
    (plug : ∀ a s i, lit a (!s) = A → σ (hit (atom a s i)) → Fit (hit (atom a s i)) z)
    (main : ∀ {x y u v l m p q c}, conj x.ty y.ty = A → z = par u v → (T → Tight x ∧ Tight y) →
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
    · refine List.forall_mem_cons.mpr ⟨⟨g.types.2.symm.trans n₀.1,fun s => low (n₀.2 s) (add_fits g).1⟩,
        List.forall_mem_cons.mpr ⟨⟨(g.types.1.symm.trans g.types.2.symm).trans n₀.1,
          fun s => low (n₀.2 s) (add_fits g).2⟩,n⟩⟩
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
    have tx : T → Tight x ∧ Tight y := fun s => by
      obtain ⟨tb,tc⟩ := inner (n₀.2 s)
      rcases tight s with c'|al
      · have r := (sweep_none h (cnt' c').1).1
        have r' := (sweep_none h' (cnt' c').2).1
        cases r with | cons r _ =>
        cases r' with | cons r' _ =>
        exact ⟨tb.fit r,tc.fit r'⟩
      · cases L with | cons a L =>
        cases L' with | cons a' L' =>
        exact ⟨tb.fit (a.2 (al _)),tc.fit (a'.2 (al _))⟩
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

/-- The roots of the premise with the conjunction do not grow. -/
theorem flat_bound {B C : Formula} (h : Calculate forest x l y m p q) (ex : x.ty = conj B C)
    (e : y.ty = x.ty.dual) (hB : Flat B.dual) (hC : Flat C.dual) (tx : Broad x) (ty : Tight y) :
    Fitted l p := by
  have hr : run forest (rank x.ty) x l y m p q := h
  cases hk : rank x.ty with
  | zero => rw [hk] at hr; exact hr.elim
  | succ r =>
  rw [hk] at hr
  have s := fine_run r
  cases hr with
  | erase g => cases g <;> [exact fits_refl _; exact fits_blanks _]
  | right _ _ g => have := g.1; rw [e,ex] at this; exact this.elim
  | left _ _ g =>
    have k := (sweep_broad (σ:=fun _ => True) (φ:=Void) g.2 g.1 False True Broad.fit Broad.join
      mild_all (.inr ⟨void_doubles,fun _ _ => trivial,void_closed⟩) (fun _ => .inr fun _ => trivial)
      e (fun a b i g => by rw [ex] at g; cases g) ?_
      (marks_start (P:=fun v => v.ty = x.ty ∧ (True → Broad v)) ⟨rfl,fun _ => tx⟩) False.elim).1
    · rw [stay_true,stay_quiet] at k
      exact k.fitted fun _ => trivial
    intro x' y' u v l m p q c g zz tt O
    obtain ⟨i,j⟩ := split_types g (zz ▸ e)
    obtain ⟨g₁,g₂⟩ := conj.inj (g.trans ex)
    obtain ⟨tu,tv⟩ := (zz ▸ ty : Tight (par u v)).par
    obtain ⟨X,Y,-⟩ := s.orders_flat O i j (.inr (by rw [i,g₁]; exact hB))
      (.inr (by rw [j,g₂]; exact hC)) (tt trivial).1 (tt trivial).2 tu tv
    exact ⟨X.rel,Y.rel,(s.orders_keep O i j).2.2⟩

end PWS.LKStar.McKinley
