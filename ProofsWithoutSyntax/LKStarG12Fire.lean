import ProofsWithoutSyntax.LKStarG12Tensor

/-!
# b4 · The two smaller cuts at a marked tensor

The program cuts one operand against the opened root of the receiving proof, and the other operand against
the result. Then the rows return to their places and the three copies of the context are contracted.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Program.Check

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar (Path Token Graph)
open PWS.LKStar.Gentzen (Shuffle)
open PWS.LKStar.Units (Formula Seq)
open PWS.LKStar.Units.Structural.Compound (Cell Rows Slot Cut Safe ctx blanks ends live Sound ctx_app ctx_cons
  tag AddCell Sweep forest Marks stay stay_false Fold Chain Orders Principal Calculate calculate_safe
  split_ctx cons_ctx split_par par par_draw par_ty run_correct)
open PWS.LKStar.Units.Structural.Wide (rank rank_pos)
open PWS.LKStar.Units.Structural.Derivation (Figure Drawn Named calculate_moves)
open PWS.LKStar.Units.Structural.Perm (Val andVal)

variable {p q r g g' G : Sheet} {l l' f D D' : Rows} {z₀ x' y' : Slot} {x y : Val ℕ} {R : Cut} {w I J : List ℕ}
  {Q Q' : ℕ → Slot} {j : ℕ} {go : Job → Option Sheet}

/-- The calls of the program for a cut give results of the calculation. -/
def CutSpec (go : Job → Option Sheet) : Prop := ∀ (l r g : Sheet) (a₁ a₂ b₁ b₂ : Rows) (x y : Slot),
  Draws l (a₁ ++ x :: a₂) → Draws r (b₁ ++ y :: b₂) → Sound (a₁ ++ x :: a₂) → Sound (b₁ ++ y :: b₂) →
  y.ty = x.ty.dual → go (.cut l a₁.length r b₁.length) = some g →
  ∃ p q, Calculate forest x (a₁ ++ a₂) y (b₁ ++ b₂) p q ∧ Draws g (p ++ q)

/-- Two cuts in a row. -/
theorem chain_spec (cs : CutSpec go) {n : ℕ} {l₁ l₂ s g m : Sheet} {a b b₁ b₂ f₁ f₂ : Rows} {x y u v : Slot}
    (dl : Draws l₁ (x :: a)) (dt : Draws l₂ (y :: b)) (ds : Draws s (b₁ ++ u :: b₂))
    (sl : Sound (x :: a)) (st : Sound (y :: b)) (ss : Sound (b₁ ++ u :: b₂)) (e : b₁ ++ b₂ = f₁ ++ v :: f₂)
    (tu : u.ty = x.ty.dual) (tv : v.ty = y.ty.dual) (rx : rank x.ty ≤ n) (ry : rank y.ty ≤ n)
    (h : go (.cut l₁ 0 s b₁.length) = some m)
    (h' : go (.cut l₂ 0 m (l₁.seq.length - 1 + f₁.length)) = some g) :
    ∃ p q c, Chain (Compound.run forest n) x a y b u v (f₁ ++ f₂) p q c ∧ Draws g (q ++ (p ++ c)) := by
  obtain ⟨p₁,q₁,C₁,D₁⟩ := cs l₁ s m [] a b₁ b₂ x u dl ds sl ss tu h
  change Calculate forest x a u (b₁ ++ b₂) p₁ q₁ at C₁
  have ss' : Sound (u :: (b₁ ++ b₂)) := ss.perm List.perm_middle
  obtain ⟨t₁,t₂,so⟩ := calculate_safe C₁ tu sl ss'
  rw [e] at C₁ t₂ ss'
  rw [ctx_app] at t₂
  obtain ⟨c₁,c',rfl,k₁,k₂⟩ := split_ctx t₂
  obtain ⟨w,c₂,rfl,k₃,k₄⟩ := cons_ctx k₂
  have M : Calculate forest x a u (v :: (f₁ ++ f₂)) p₁ (w :: (c₁ ++ c₂)) := by
    have lf : f₁.length = c₁.length := by simpa [ctx] using (congrArg List.length k₁).symm
    have := calculate_moves C₁ tu sl ss' .nil (.roll f₁.length 1)
    have e₁ : (Shuffle.roll f₁.length 1).act (f₁ ++ v :: f₂) = v :: (f₁ ++ f₂) := by
      simpa using Shuffle.roll_append f₁ [v] f₂
    have e₂ : (Shuffle.roll f₁.length 1).act (c₁ ++ w :: c₂) = w :: (c₁ ++ c₂) := by
      rw [lf]; simpa using Shuffle.roll_append c₁ [w] c₂
    rwa [e₁,e₂] at this
  have so' : Sound ((p₁ ++ c₁) ++ w :: c₂) := by simpa using so
  have D₁' : Draws m ((p₁ ++ c₁) ++ w :: c₂) := by simpa using D₁
  have idx : l₁.seq.length - 1 + f₁.length = (p₁ ++ c₁).length := by
    have i₁ := congrArg List.length t₁
    have i₂ := congrArg List.length k₁
    rw [← dl.seq]
    simp only [ctx,List.length_map,List.length_append,List.length_cons] at i₁ i₂ ⊢; omega
  rw [idx] at h'
  obtain ⟨q,r,C₂,D₂⟩ := cs l₂ m g [] b (p₁ ++ c₁) c₂ y w dt D₁' st so' (k₃.trans tv) h'
  obtain ⟨t₃,t₄,_⟩ := calculate_safe C₂ (k₃.trans tv) st (so'.perm List.perm_middle)
  rw [List.append_assoc,ctx_app] at t₄
  obtain ⟨p,c,rfl,k₅,k₆⟩ := split_ctx t₄
  refine ⟨p,q,c,⟨p₁,w,c₁ ++ c₂,run_up rx M,?_,k₅.trans t₁⟩,D₂⟩
  rw [List.append_assoc] at C₂
  exact run_up ry C₂

/-! ## The routes -/

/-- Three copies of the context are contracted, the first two in either order. -/
def Thrice (a b c C : Rows) : Prop := (a.length = C.length ∧ b.length = C.length ∧ c.length = C.length) ∧
  ∀ (i : ℕ) (y : Slot), C[i]? = some y → ∃ x₁ x₂ x₃ z : Slot, a[i]? = some x₁ ∧ b[i]? = some x₂ ∧ c[i]? = some x₃ ∧
    (AddCell x₁ x₂ z ∨ AddCell x₂ x₁ z) ∧ AddCell z x₃ y

variable {a b c C p₁ q₁ : Rows} {K U V : List ℕ} {P : ℕ → Slot}

lemma Thrice.symm (h : Thrice a b c C) : Thrice b a c C :=
  ⟨⟨h.1.2.1,h.1.1,h.1.2.2⟩,fun i y e => let ⟨x₁,x₂,x₃,z,h₁,h₂,h₃,h₄,h₅⟩ := h.2 i y e
    ⟨x₂,x₁,x₃,z,h₂,h₁,h₃,h₄.symm,h₅⟩⟩

lemma thrice_fold {k : Rows} (F : Fold a b k) (G : Fold k c C) : Thrice a b c C := by
  obtain ⟨h₁,h₂⟩ := fold_length F
  obtain ⟨h₃,h₄⟩ := fold_length G
  refine ⟨⟨h₁.trans h₃,h₂.trans h₃,h₄⟩,fun i y e => ?_⟩
  obtain ⟨z,x₃,a₁,a₂,a₃⟩ := fold_get G e
  obtain ⟨x₁,x₂,b₁,b₂,b₃⟩ := fold_get F a₁
  exact ⟨x₁,x₂,x₃,z,b₁,b₂,a₂,.inl b₃,a₃⟩

theorem fire_gather (d : Drawn (fig g) (((q₁ ++ b) ++ ((p₁ ++ a) ++ c)).map Cell.draw)) (nK : K.Nodup)
    (cov : ∀ t, t ∈ K ↔ t ∈ V ∨ t ∈ U) (PV : V.map P = q₁) (PU : U.map P = p₁) (T : Thrice a b c C)
    (s : List Formula) {N M : ℕ} (hN : N = (q₁ ++ b).length) (hM : M = (p₁ ++ a).length) :
    Drawn (fig (g.route s fun k => if k < N then place K V k else if k < N + M then place K U (k - N)
      else (K.length + (k - N - M),[]))) ((K.map P ++ C).map Cell.draw) := by
  let X := block V id (fun _ => []) P b
  let Y := block U id (fun _ => []) P a
  let W := block [] id (fun _ => []) P c
  have dr : ((X ++ (Y ++ W)).map fun e => e.2.2) = ((q₁ ++ b) ++ ((p₁ ++ a) ++ c)).map Cell.draw := by
    rw [List.map_append,List.map_append,block_draw,block_draw,block_draw,PV,PU,List.map_nil,List.nil_append,
      ← List.map_append,← List.map_append]
  rw [← dr] at d
  have lX : X.length = N := by
    rw [block_length,hN,← PV,List.length_append,List.length_map]
  have lY : Y.length = M := by
    rw [block_length,hM,← PU,List.length_append,List.length_map]
  obtain ⟨⟨la,lb,lc⟩,T⟩ := T
  have into {i : ℕ} (h : i < C.length) : ∃ x₁ x₂ x₃ y, a[i]? = some x₁ ∧ b[i]? = some x₂ ∧ c[i]? = some x₃ ∧
      C[i]? = some y ∧ Under x₁.draw y.draw ∧ Under x₂.draw y.draw ∧ Under x₃.draw y.draw := by
    obtain ⟨x₁,x₂,x₃,z,h₁,h₂,h₃,h₄,h₅⟩ := T i _ (List.getElem?_eq_getElem h)
    refine ⟨x₁,x₂,x₃,_,h₁,h₂,h₃,List.getElem?_eq_getElem h,?_,?_,(Under.add h₅).2⟩
    · rcases h₄ with h₄|h₄
      · exact (Under.add h₄).1.trans (Under.add h₅).1
      · exact (Under.add h₄).2.trans (Under.add h₅).1
    · rcases h₄ with h₄|h₄
      · exact (Under.add h₄).2.trans (Under.add h₅).1
      · exact (Under.add h₄).1.trans (Under.add h₅).1
  rw [fig_route]
  refine drawn_gather d nK ?_ ?_ ?_ ?_ ?_
  · intro n a' ρ G' σ e
    rcases Nat.lt_or_ge n N with q|q
    · rw [List.getElem?_append_left (by omega)] at e
      obtain ⟨a₁,rfl⟩ := place_block (K:=K) e
      simp only [Sheet.move,if_pos q,a₁]
    rw [List.getElem?_append_right (by omega),lX] at e
    rcases Nat.lt_or_ge n (N+M) with q'|q'
    · rw [List.getElem?_append_left (by omega)] at e
      obtain ⟨a₁,rfl⟩ := place_block (K:=K) e
      simp only [Sheet.move,if_neg (Nat.not_lt.mpr q),if_pos q',a₁]
    · rw [List.getElem?_append_right (by omega),lY] at e
      obtain ⟨a₁,rfl⟩ := place_block (K:=K) e
      have a₂ : K.length + (n - N - M) = spotOf K a' := congrArg Prod.fst a₁
      simp only [Sheet.move,if_neg (Nat.not_lt.mpr q),if_neg (Nat.not_lt.mpr q'),a₂]
  · intro t ρ G' m
    rcases List.mem_append.mp m with m|m
    · obtain ⟨i,o,rfl,rfl,rfl⟩ := block_left.mp m
      exact ⟨(cov i).mpr (.inl o),.refl _⟩
    rcases List.mem_append.mp m with m|m
    · obtain ⟨i,o,rfl,rfl,rfl⟩ := block_left.mp m
      exact ⟨(cov i).mpr (.inr o),.refl _⟩
    · obtain ⟨i,o,_⟩ := block_left.mp m
      cases o
  · intro t m
    refine .one ?_
    rcases (cov t).mp m with m|m
    · exact List.mem_append_left _ (block_left.mpr ⟨t,m,rfl,rfl,rfl⟩)
    · exact List.mem_append_right _ (List.mem_append_left _ (block_left.mpr ⟨t,m,rfl,rfl,rfl⟩))
  · intro i ρ G' m
    rcases List.mem_append.mp m with m|m
    · obtain ⟨_,x,e,rfl⟩ := block_right.mp m
      have o := (List.getElem?_eq_some_iff.mp e).1
      obtain ⟨x₁,x₂,x₃,y,h₁,h₂,h₃,h,u₁,u₂,u₃⟩ := into (i:=i) (by omega)
      obtain rfl := Option.some.inj (e.symm.trans h₂)
      exact ⟨y,h,u₂⟩
    rcases List.mem_append.mp m with m|m
    · obtain ⟨_,x,e,rfl⟩ := block_right.mp m
      have o := (List.getElem?_eq_some_iff.mp e).1
      obtain ⟨x₁,x₂,x₃,y,h₁,h₂,h₃,h,u₁,u₂,u₃⟩ := into (i:=i) (by omega)
      obtain rfl := Option.some.inj (e.symm.trans h₁)
      exact ⟨y,h,u₁⟩
    · obtain ⟨_,x,e,rfl⟩ := block_right.mp m
      have o := (List.getElem?_eq_some_iff.mp e).1
      obtain ⟨x₁,x₂,x₃,y,h₁,h₂,h₃,h,u₁,u₂,u₃⟩ := into (i:=i) (by omega)
      obtain rfl := Option.some.inj (e.symm.trans h₃)
      exact ⟨y,h,u₃⟩
  · intro i y e
    obtain ⟨x₁,x₂,x₃,z,h₁,h₂,h₃,h₄,h₅⟩ := T i y e
    have m₁ : Made (X ++ (Y ++ W)) (.inr i) x₁.draw := .one (List.mem_append_right _
      (List.mem_append_left _ (block_right.mpr ⟨rfl,_,h₁,rfl⟩)))
    have m₂ : Made (X ++ (Y ++ W)) (.inr i) x₂.draw := .one (List.mem_append_left _ (block_right.mpr ⟨rfl,_,h₂,rfl⟩))
    have m₃ : Made (X ++ (Y ++ W)) (.inr i) x₃.draw := .one (List.mem_append_right _
      (List.mem_append_right _ (block_right.mpr ⟨rfl,_,h₃,rfl⟩)))
    refine .add h₅ ?_ m₃
    exact h₄.elim (fun h => .add h m₁ m₂) fun h => .add h m₂ m₁

/-! ## The marked tensor -/

/-- The rows of the result. -/
theorem fire_rows (c₀ : Around R z₀ f) {z : ℕ} {A B : List ℕ}
    (hz : l[z]? = some (.hit (andVal x y))) (tz : (andVal x y).1 = z₀.ty.dual)
    (pm : (z :: (A ++ B)).Perm (List.range l.length)) (mz : z ∈ w)
    (h : SweptHead R z₀ f l w A (.hit x) x' Q D g) (h' : SweptHead R z₀ f l w B (.hit y) y' Q' D' g')
    {u v : Slot} (hv : z₀ = par u v)
    (O : Orders R x' ((free w A).map Q ++ D) y' ((free w B).map Q' ++ D') u v f p₁ q₁ c) :
    ∃ (P : ℕ → Slot) (a b C : Rows), p₁ = (free w A).map P ++ a ∧ q₁ = (free w B).map P ++ b ∧
      Thrice a b c C ∧
      Sweep forest R z₀.ty.dual z₀ f (marks l w (z :: (A ++ B))) ((free w (z :: (A ++ B))).map P) C := by
  obtain ⟨s,d⟩ := h
  obtain ⟨s',d'⟩ := h'
  have nd : (z :: (A ++ B)).Nodup := pm.nodup_iff.mpr List.nodup_range
  obtain ⟨zn,nd'⟩ := List.nodup_cons.mp nd
  obtain ⟨nA,nB,ap⟩ := List.nodup_append.mp nd'
  obtain ⟨t₁,tD,so₁⟩ := s.safe c₀.safe Around.back c₀.sound
  obtain ⟨t₂,tD',so₂⟩ := s'.safe c₀.safe Around.back c₀.sound
  rw [stay_false,ctx_cons,ctx_cons,List.cons.injEq] at t₁ t₂
  have ty : Formula.disj u.ty v.ty = .disj x'.ty.dual y'.ty.dual := by
    have := congrArg Formula.dual tz
    rw [← Around.back,hv,par_ty] at this
    rw [t₁.1,t₂.1]; exact this.symm
  obtain ⟨tu,tv⟩ := Formula.disj.inj ty
  have os := O.safe c₀.safe tu tv so₁ so₂ (Compound.Sound.openPar (hv ▸ c₀.sound))
  obtain ⟨o₁,o₂,o₃,_⟩ := os
  rw [ctx_app] at o₁ o₂
  obtain ⟨p₂,a,rfl,hp,ha⟩ := split_ctx o₁
  obtain ⟨q₂,b,rfl,hq,hb⟩ := split_ctx o₂
  obtain ⟨k,F⟩ := Fold.exists (l:=a) (m:=b) (ha.trans (tD.trans (tD'.symm.trans hb.symm)))
  obtain ⟨C,F'⟩ := Fold.exists (l:=k) (m:=c) (F.types.1.trans (ha.trans (tD.trans o₃.symm)))
  have lp : (free w A).length = p₂.length := by
    have := congrArg List.length hp; simpa [ctx] using this.symm
  have lq : (free w B).length = q₂.length := by
    have := congrArg List.length hq; simpa [ctx] using this.symm
  let P : ℕ → Slot := fun t => if t ∈ A then look (free w A) p₂ t else look (free w B) q₂ t
  have mA : (free w A).map P = p₂ := (List.map_congr_left fun t m => if_pos (mem_free.mp m).1).trans
    (look_map (free_nodup nA) lp)
  have mB : (free w B).map P = q₂ := (List.map_congr_left fun t m =>
    if_neg fun h => ap t h t (mem_free.mp m).1 rfl).trans (look_map (free_nodup nB) lq)
  refine ⟨P,a,b,C,by rw [mA],by rw [mB],thrice_fold F F',?_⟩
  rw [marks_marked mz,marks_app,free_marked mz,free_app,List.map_append,mA,mB,row_of hz]
  exact .fire tz s s' ⟨u,v,p₂,q₂,a,b,c,k,hv,O,hp,hq,rfl,F,F'⟩

/-- Both orders of the program. -/
theorem fire_spec (cs : CutSpec go) {n : ℕ} (c₀ : Around (Compound.run forest n) z₀ f) (rk : rank z₀.ty ≤ n + 1)
    {f₁ f₂ : Rows} (dr : Draws r (f₁ ++ z₀ :: f₂)) (sr : Sound (f₁ ++ z₀ :: f₂)) (ef : f = f₁ ++ f₂)
    (hj : f₁.length = j) (hf : ctx f = r.seq.eraseIdx j) (hl : ctx l = p.seq) {z : ℕ} {A B : List ℕ}
    (hz : l[z]? = some (.hit (andVal x y))) (tz : (andVal x y).1 = z₀.ty.dual)
    (pm : (z :: (A ++ B)).Perm (List.range l.length)) (mz : z ∈ w)
    (h : SweptHead (Compound.run forest n) z₀ f l w A (.hit x) x' Q D g)
    (h' : SweptHead (Compound.run forest n) z₀ f l w B (.hit y) y' Q' D' g') (o : Bool)
    (st : (if o then fire go (goal p.seq w r j) (unmarked p.seq.length w) r j (j+1) g' (free w B) g (free w A)
      else fire go (goal p.seq w r j) (unmarked p.seq.length w) r j j g (free w A) g' (free w B)) = some G) :
    Swept (Compound.run forest n) z₀ f l w G := by
  have lp : p.seq.length = l.length := by rw [← hl]; simp [ctx]
  obtain ⟨u,v,tu,tv,hv⟩ := split_par (z:=z₀) (A:=x.1.dual) (B:=y.1.dual) (by
    have := congrArg Formula.dual tz
    rw [← Around.back] at this; exact this.symm)
  subst hj ef
  have ty : z₀.ty = .disj x.1.dual y.1.dual := by rw [hv,par_ty,tu,tv]
  have dr' : Draws (r.openRoot f₁.length) (f₁ ++ u :: v :: f₂) :=
    draws_open (b:=false) dr (by rw [hv,par_draw]) (.inr (by rw [ty,tu,tv]))
  have sr' : Sound (f₁ ++ u :: v :: f₂) := by
    have a : Sound (z₀ :: (f₁ ++ f₂)) := sr.perm List.perm_middle
    have b := Compound.Sound.openPar (hv ▸ a)
    exact b.perm (List.perm_middle.trans (List.Perm.cons u List.perm_middle)).symm
  have cov (t : ℕ) : t ∈ unmarked l.length w ↔ t ∈ free w A ∨ t ∈ free w B := by
    have := pm.mem_iff (a:=t)
    rw [unmarked_eq,mem_free,mem_free,mem_free,← this,List.mem_cons,List.mem_append]
    constructor
    · rintro ⟨rfl|a|a,b⟩
      · exact (b mz).elim
      · exact .inl ⟨a,b⟩
      · exact .inr ⟨a,b⟩
    · rintro (⟨a,b⟩|⟨a,b⟩)
      · exact ⟨.inr (.inl a),b⟩
      · exact ⟨.inr (.inr a),b⟩
  obtain ⟨t₁,-,so₁⟩ := h.1.safe c₀.safe Around.back c₀.sound
  obtain ⟨t₂,-,so₂⟩ := h'.1.safe c₀.safe Around.back c₀.sound
  rw [stay_false,ctx_cons,ctx_cons,List.cons.injEq] at t₁ t₂
  have tx : x'.ty = x.1 := t₁.1
  have ty' : y'.ty = y.1 := t₂.1
  have tu' : u.ty = x'.ty.dual := by rw [tu,tx]
  have tv' : v.ty = y'.ty.dual := by rw [tv,ty']
  have rk' : rank x.1.dual + rank y.1.dual + 1 ≤ n + 1 := by rw [ty] at rk; exact rk
  rw [Compound.rank_dual,Compound.rank_dual] at rk'
  have rx : rank x'.ty ≤ n := by rw [tx]; omega
  have ry : rank y'.ty ≤ n := by rw [ty']; omega
  have lens {p₁ q₁ c : Rows} (O : Orders (Compound.run forest n) x' ((free w A).map Q ++ D) y'
      ((free w B).map Q' ++ D') u v (f₁ ++ f₂) p₁ q₁ c) :
      g.seq.length - 1 = p₁.length ∧ g'.seq.length - 1 = q₁.length := by
    obtain ⟨o₁,o₂,-⟩ := O.safe c₀.safe tu' tv' so₁ so₂ (Compound.Sound.openPar (hv ▸ c₀.sound))
    have o₁ := congrArg List.length o₁
    have o₂ := congrArg List.length o₂
    rw [← h.2.seq,← h'.2.seq]
    simp only [ctx,List.length_map,List.length_append,List.length_cons] at o₁ o₂ ⊢; omega
  have nK : (unmarked l.length w).Nodup := free_nodup List.nodup_range
  cases o with
  | false =>
    obtain ⟨m,h₁,h₂⟩ := Option.bind_eq_some_iff.mp st
    obtain ⟨t,h₃,rfl⟩ := Option.map_eq_some_iff.mp h₂
    obtain ⟨p,q,c,ch,dt⟩ := chain_spec cs h.2 h'.2 dr' so₁ so₂ sr' rfl tu' tv' rx ry h₁ h₃
    obtain ⟨l₁,l₂⟩ := lens (.inl ch)
    obtain ⟨P,a,b,C,rfl,rfl,T,S⟩ := fire_rows c₀ hz tz pm mz h h' hv (.inl ch)
    refine swept_intro c₀ hf hl pm S rfl dt.closed ?_
    rw [lp]
    exact fire_gather dt.drawn nK (fun t => (cov t).trans or_comm) rfl rfl T _ l₂ l₁
  | true =>
    obtain ⟨m,h₁,h₂⟩ := Option.bind_eq_some_iff.mp st
    obtain ⟨t,h₃,rfl⟩ := Option.map_eq_some_iff.mp h₂
    have ap : f₁ ++ u :: v :: f₂ = (f₁ ++ [u]) ++ v :: f₂ := by simp
    have lj : f₁.length + 1 = (f₁ ++ [u]).length := by simp
    rw [ap] at dr' sr'
    rw [lj] at h₁
    obtain ⟨p,q,c,ch,dt⟩ := chain_spec cs h'.2 h.2 dr' so₂ so₁ sr' (List.append_assoc ..) tv' tu' ry rx h₁ h₃
    obtain ⟨l₁,l₂⟩ := lens (.inr ch)
    obtain ⟨P,a,b,C,rfl,rfl,T,S⟩ := fire_rows c₀ hz tz pm mz h h' hv (.inr ch)
    refine swept_intro c₀ hf hl pm S rfl dt.closed ?_
    rw [lp]
    exact fire_gather dt.drawn nK cov rfl rfl T.symm _ l₁ l₂

end PWS.LKStar.Units.Structural.Program.Check
