import ProofsWithoutSyntax.LKStarG12Reach

/-!
# b4 · Totality of the standard strategies

Every step of a sweep makes the rows smaller, and a marked tensor leads to cuts of smaller rank. So each of
the four strategies has a result after some number of steps.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Program.Check

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units (Formula)
open PWS.LKStar.Units.Structural.Perm (Val andVal)
open PWS.LKStar.Units.Structural.Wide (rank rank_pos weight toks_pos toks_and)
open PWS.LKStar.Units.Structural.Compound (Cell Rows Slot Cut Sound AddCell ctx ctx_app ctx_cons forest
  Calculate calculate_safe run_correct split_par par par_ty par_draw rank_dual split_ctx cons_ctx stay_false)

variable {σ : Strategy} {p q r g g' : Sheet} {l f D D' : Rows} {z₀ x' y' x y s : Slot} {w I J : List ℕ}
  {T : Formula} {n z : ℕ} {Q Q' : ℕ → Slot}

/-! ## The size of rows -/

def slotSize : Slot → ℕ | .gap A => rank A | .hit v => weight v
def size (l : Rows) : ℕ := (l.map slotSize).sum

lemma size_app (l m : Rows) : size (l ++ m) = size l + size m := by simp [size]
lemma size_cons (x : Slot) (l : Rows) : size (x :: l) = slotSize x + size l := by simp [size]
lemma size_perm {l m : Rows} (h : l.Perm m) : size l = size m := (h.map _).sum_eq

lemma size_par (x y : Slot) : slotSize x + slotSize y < slotSize (par x y) := by
  cases x with
  | gap A =>
    cases y with
    | gap B => exact Nat.lt_succ_self _
    | hit b =>
      have := toks_pos b
      have k := Nat.le_mul_of_pos_left (rank A) this
      change rank A + weight b < weight (Wide.right A b)
      simp only [weight,Wide.toks_right,show (Wide.right A b).1 = .disj A b.1 from rfl,rank,Nat.mul_add,mul_one]
      omega
  | hit a =>
    cases y with
    | gap B =>
      have := toks_pos a
      have k := Nat.le_mul_of_pos_left (rank B) this
      change weight a + rank B < weight (Wide.left a B)
      simp only [weight,Wide.toks_left,show (Wide.left a B).1 = .disj a.1 B from rfl,rank,Nat.mul_add,mul_one]
      omega
    | hit b => exact Wide.weight_both a b

lemma size_add (h : AddCell x y s) (hx : x.val ≠ none) (hy : y.val ≠ none) : slotSize x + slotSize y < slotSize s := by
  cases h with
  | left => exact absurd rfl hx
  | right => exact absurd rfl hy
  | plus A a b =>
    have e := (AddCell.plus A a b).ink
    have hs := toks_pos (ι:=ℕ) ⟨A,a⟩
    have ht := toks_pos (ι:=ℕ) ⟨A,b⟩
    change weight _ + weight _ < weight _
    have c : Perm.Val.toks (ι:=ℕ) ⟨A,Atomic.glue A a b⟩ = Perm.Val.toks (ι:=ℕ) ⟨A,a⟩ + Perm.Val.toks (ι:=ℕ) ⟨A,b⟩ := e
    simp only [weight,c,Multiset.card_add,Nat.add_mul]
    omega

lemma size_opens {or : Bool} (o : Opens or x y s) : slotSize x + slotSize y < slotSize s := by
  rcases o with ⟨_,rfl⟩|⟨_,a,hx,hy⟩
  · exact size_par x y
  · exact size_add a hx hy

lemma size_and (a b : Val ℕ) : weight a + weight b < weight (andVal a b) := by
  have := Wide.cost_and a b [] []
  simpa [Wide.cost] using this

lemma size_parts (pm : (z :: (I ++ J)).Perm (List.range l.length)) :
    size l = slotSize (row l z) + size (I.map (row l)) + size (J.map (row l)) := by
  conv_lhs => rw [← row_all l]
  rw [← size_perm (pm.map (row l)),List.map_cons,size_cons,List.map_append,size_app,Nat.add_assoc]

/-! ## Marks -/

/-- Every marked root carries a tree of the formula T. -/
def Marked (l : Rows) (T : Formula) (w : List ℕ) : Prop := ∀ k ∈ w, ∃ v : Val ℕ, l[k]? = some (.hit v) ∧ v.1 = T

lemma Marked.types (h : Marked l T w) : ∀ k ∈ w, k < l.length → (row l k).ty = T := fun k m _ => by
  obtain ⟨v,e,t⟩ := h k m
  rw [row_of e]; exact t

lemma Marked.part (h : Marked l T w) (low : ∀ i ∈ I, i < l.length) :
    Marked (x :: I.map (row l)) T ((marksIn w I).map (·+1)) := by
  intro k m
  obtain ⟨t,mt,rfl⟩ := List.mem_map.mp m
  have lt : t < I.length := List.mem_range.mp (List.mem_filter.mp mt).1
  obtain ⟨v,e,o⟩ := h _ ((mem_marksIn lt).mp mt)
  refine ⟨v,?_,o⟩
  rw [List.getElem?_cons_succ,List.getElem?_map,List.getElem?_eq_getElem lt]
  exact congrArg some (row_of e)

lemma Marked.opens {l₁ l₂ : Rows} {or : Bool} (h : Marked (l₁ ++ s :: l₂) T w) (o : Opens or x y s)
    (pos : ∃ A B, T = .conj A B) {N : ℕ} :
    Marked (l₁ ++ x :: y :: l₂) T ((List.range N).filter fun k => w.contains (before l₁.length k)) := by
  intro k m
  obtain ⟨-,m₂⟩ := List.mem_filter.mp m
  obtain ⟨v,e,t⟩ := h _ (List.contains_iff_mem.mp m₂)
  obtain ⟨rx,ry,rs,rk⟩ := row_two (x:=x) (y:=y) (s:=s) (l₁:=l₁) (l₂:=l₂)
  have two (c : before l₁.length k = l₁.length) : (∃ a, x = .hit a ∧ a.1 = T) ∧ ∃ b, y = .hit b ∧ b.1 = T := by
    rw [c] at e
    have hs : s = .hit v := by simpa using e
    subst hs
    rcases o with ⟨_,o⟩|⟨_,a,hx,hy⟩
    · obtain ⟨A,B,rfl⟩ := pos
      have := congrArg Cell.ty o
      rw [par_ty] at this
      change v.1 = _ at this
      rw [t] at this; cases this
    · obtain ⟨a₁,a₂⟩ := a.types
      change v.1 = _ at a₂
      cases x with
      | gap => exact absurd rfl hx
      | hit a' =>
        cases y with
        | gap => exact absurd rfl hy
        | hit b' => exact ⟨⟨a',rfl,a₂.symm.trans t⟩,b',rfl,a₁.symm.trans (a₂.symm.trans t)⟩
  by_cases k₁ : k = l₁.length
  · obtain ⟨⟨a,rfl,ha⟩,-⟩ := two (by rw [k₁]; simp [before])
    exact ⟨a,by rw [k₁]; simp,ha⟩
  by_cases k₂ : k = l₁.length + 1
  · obtain ⟨-,b,rfl,hb⟩ := two (by rw [k₂]; simp [before])
    exact ⟨b,by rw [k₂,get_two]; simp,hb⟩
  have ne : before l₁.length k ≠ l₁.length := fun e => (before_cases e).elim k₁ k₂
  have lt := (List.getElem?_eq_some_iff.mp e).1
  refine ⟨v,?_,t⟩
  rw [get_mid] at e
  rw [get_two]
  unfold before at e ne lt
  split_ifs at e ⊢ <;> first | omega | exact e | (rw [← e]; congr 1; omega)

/-! ## Cuts of smaller rank -/

/-- Every cut of rank at most n has a result. -/
def CutTotal (σ : Strategy) (n : ℕ) : Prop := ∀ (l r : Sheet) (a₁ a₂ b₁ b₂ : Rows) (x y : Slot),
  Draws l (a₁ ++ x :: a₂) → Draws r (b₁ ++ y :: b₂) → Sound (a₁ ++ x :: a₂) → Sound (b₁ ++ y :: b₂) →
  y.ty = x.ty.dual → rank x.ty ≤ n → ∃ k g, run σ k (.cut l a₁.length r b₁.length) = some g

theorem chain_total (ct : CutTotal σ n) {l₁ l₂ s : Sheet} {a b b₁ b₂ f₁ f₂ : Rows} {x y u v : Slot}
    (dl : Draws l₁ (x :: a)) (dt : Draws l₂ (y :: b)) (ds : Draws s (b₁ ++ u :: b₂))
    (sl : Sound (x :: a)) (st : Sound (y :: b)) (ss : Sound (b₁ ++ u :: b₂)) (e : b₁ ++ b₂ = f₁ ++ v :: f₂)
    (tu : u.ty = x.ty.dual) (tv : v.ty = y.ty.dual) (rx : rank x.ty ≤ n) (ry : rank y.ty ≤ n) :
    ∃ k m g, run σ k (.cut l₁ 0 s b₁.length) = some m ∧
      run σ k (.cut l₂ 0 m (l₁.seq.length - 1 + f₁.length)) = some g := by
  obtain ⟨k,m,h⟩ := ct l₁ s [] a b₁ b₂ x u dl ds sl ss tu rx
  obtain ⟨p₁,q₁,C₁,D₁⟩ := (run_spec σ k).1 l₁ s m [] a b₁ b₂ x u dl ds sl ss tu h
  change Calculate forest x a u (b₁ ++ b₂) p₁ q₁ at C₁
  have ss' : Sound (u :: (b₁ ++ b₂)) := ss.perm List.perm_middle
  obtain ⟨t₁,t₂,so⟩ := calculate_safe C₁ tu sl ss'
  rw [e,ctx_app] at t₂
  obtain ⟨c₁,c',rfl,k₁,k₂⟩ := split_ctx t₂
  obtain ⟨w,c₂,rfl,k₃,k₄⟩ := cons_ctx k₂
  have so' : Sound ((p₁ ++ c₁) ++ w :: c₂) := by simpa using so
  have D₁' : Draws m ((p₁ ++ c₁) ++ w :: c₂) := by simpa using D₁
  have idx : l₁.seq.length - 1 + f₁.length = (p₁ ++ c₁).length := by
    have i₁ := congrArg List.length t₁
    have i₂ := congrArg List.length k₁
    rw [← dl.seq]
    simp only [ctx,List.length_map,List.length_append,List.length_cons] at i₁ i₂ ⊢; omega
  obtain ⟨k',g,h'⟩ := ct l₂ m [] b (p₁ ++ c₁) c₂ y w dt D₁' st so' (k₃.trans tv) ry
  rw [← idx] at h'
  exact ⟨max k k',m,g,run_more σ (le_max_left ..) _ _ h,run_more σ (le_max_right ..) _ _ h'⟩

lemma fire_some {go : Job → Option Sheet} {s : List Formula} {K U V : List ℕ} {i j : ℕ} {l t m : Sheet}
    (h₁ : go (.cut l 0 (r.openRoot j) i) = some m) (h₂ : go (.cut t 0 m (l.seq.length - 1 + j)) = some g) :
    ∃ G, fire go s K r j i l U t V = some G := by
  unfold fire
  rw [h₁,Option.bind_some,h₂,Option.map_some]
  exact ⟨_,rfl⟩

theorem fire_total (ct : CutTotal σ n) {f₁ f₂ : Rows} {x y : Val ℕ} {A B : List ℕ}
    (c₀ : Around (Compound.run forest n) z₀ (f₁ ++ f₂)) (rk : rank z₀.ty ≤ n + 1)
    (dr : Draws r (f₁ ++ z₀ :: f₂)) (sr : Sound (f₁ ++ z₀ :: f₂)) (tz : (andVal x y).1 = z₀.ty.dual)
    (h : SweptHead (Compound.run forest n) z₀ (f₁ ++ f₂) l w A (.hit x) x' Q D g)
    (h' : SweptHead (Compound.run forest n) z₀ (f₁ ++ f₂) l w B (.hit y) y' Q' D' g') (o : Bool)
    (s : List Formula) (K U V : List ℕ) :
    ∃ k G, (if o then fire (run σ k) s K r f₁.length (f₁.length+1) g' V g U
      else fire (run σ k) s K r f₁.length f₁.length g U g' V) = some G := by
  obtain ⟨u,v,tu,tv,hv⟩ := split_par (z:=z₀) (A:=x.1.dual) (B:=y.1.dual) (by
    have := congrArg Formula.dual tz
    rw [← Around.back] at this; exact this.symm)
  have ty : z₀.ty = .disj x.1.dual y.1.dual := by rw [hv,par_ty,tu,tv]
  have dr' : Draws (r.openRoot f₁.length) (f₁ ++ u :: v :: f₂) :=
    draws_open (b:=false) dr (by rw [hv,par_draw]) (.inr (by rw [ty,tu,tv]))
  have sr' : Sound (f₁ ++ u :: v :: f₂) := by
    have a : Sound (z₀ :: (f₁ ++ f₂)) := sr.perm List.perm_middle
    have b := Compound.Sound.openPar (hv ▸ a)
    exact b.perm (List.perm_middle.trans (List.Perm.cons u List.perm_middle)).symm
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
  cases o with
  | false =>
    obtain ⟨k,m,t,h₁,h₂⟩ := chain_total ct h.2 h'.2 dr' so₁ so₂ sr' rfl tu' tv' rx ry
    exact ⟨k,fire_some h₁ h₂⟩
  | true =>
    have ap : f₁ ++ u :: v :: f₂ = (f₁ ++ [u]) ++ v :: f₂ := by simp
    have lj : f₁.length + 1 = (f₁ ++ [u]).length := by simp
    rw [ap] at dr' sr'
    obtain ⟨k,m,t,h₁,h₂⟩ := chain_total ct h'.2 h.2 dr' so₂ so₁ sr' (List.append_assoc ..) tv' tu' ry rx
    rw [← lj] at h₁
    exact ⟨k,fire_some h₁ h₂⟩

/-! ## Sweeps -/

/-- A tensor that the program can split. -/
theorem split_total (ct : CutTotal σ n) {f₁ f₂ : Rows} {z : ℕ} {a A B : List ℕ}
    (d : Draws p l) (dr : Draws r (f₁ ++ z₀ :: f₂)) (so : Sound l) (sr : Sound (f₁ ++ z₀ :: f₂))
    (pos : ∃ A B, z₀.ty.dual = .conj A B) (rk : rank z₀.ty ≤ n + 1) (mk : Marked l z₀.ty.dual w)
    (op : p.opening = none) (sp : splits p z a = true)
    (eA : A = (List.range (p.openRoot z).seq.length).filter fun k => a.contains k && k != z)
    (eB : B = (List.range (p.openRoot z).seq.length).filter fun k => !a.contains k && k != z+1)
    (ih : ∀ (q : Sheet) (m : Rows) (v : List ℕ), size m < size l → Draws q m → Sound m → Marked m z₀.ty.dual v →
      ∃ k g, run σ k (.sweep q v r f₁.length) = some g) :
    ∃ k G, splitStep σ k (run σ k) p w r f₁.length z A B = some G := by
  obtain ⟨x,y,hz,⟨dA,sA⟩,⟨dB,sB⟩,pm⟩ := tensor_parts d so op sp eA eB
  have c₀ : Around (Compound.run forest n) z₀ (f₁ ++ f₂) := ⟨(run_correct n).1,sr.perm List.perm_middle⟩
  have nd : (z :: (A.map (before z) ++ B.map (before z))).Nodup := pm.nodup_iff.mpr List.nodup_range
  obtain ⟨-,nd'⟩ := List.nodup_cons.mp nd
  obtain ⟨nA,nB,-⟩ := List.nodup_append.mp nd'
  have lowA : ∀ i ∈ A.map (before z), i < l.length := fun i m =>
    List.mem_range.mp (pm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_append_left _ m)))
  have lowB : ∀ i ∈ B.map (before z), i < l.length := fun i m =>
    List.mem_range.mp (pm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_append_right _ m)))
  have sz := size_parts pm
  rw [row_of hz] at sz
  have sw := size_and x y
  change size l = weight _ + _ + _ at sz
  obtain ⟨k₁,g₁,h₁⟩ := ih _ _ _ (by
    rw [size_cons,sz]; change weight x + _ < _; omega) dA sA (mk.part lowA)
  obtain ⟨k₂,g₂,h₂⟩ := ih _ _ _ (by
    rw [size_cons,sz]; change weight y + _ < _; omega) dB sB (mk.part lowB)
  have S₁ := (run_spec σ k₁).2 _ _ _ _ _ _ _ _ n dA dr sA sr pos rk (mk.part lowA).types h₁
  have S₂ := (run_spec σ k₂).2 _ _ _ _ _ _ _ _ n dB dr sB sr pos rk (mk.part lowB).types h₂
  obtain ⟨x',Q,D,S₁⟩ := swept_head nA S₁
  obtain ⟨y',Q',D',S₂⟩ := swept_head nB S₂
  suffices key : ∃ k G, k₁ ≤ k ∧ k₂ ≤ k ∧ (let K := unmarked p.seq.length w
      let s := goal p.seq w r f₁.length
      let U := (A.map (before z)).filter fun k => !w.contains k
      let V := (B.map (before z)).filter fun k => !w.contains k
      if w.contains z then
        if σ.reverse p w r f₁.length z then fire (run σ k) s K r f₁.length (f₁.length+1) g₂ V g₁ U
        else fire (run σ k) s K r f₁.length f₁.length g₁ U g₂ V
      else Sheet.settle k ((Sheet.beside true g₁ g₂).route s fun k =>
        if k = 0 then (K.idxOf z,[false])
        else if k < g₁.seq.length then place K U (k-1)
        else if k = g₁.seq.length then (K.idxOf z,[true])
        else place K V (k - g₁.seq.length - 1))) = some G by
    obtain ⟨k,G,le₁,le₂,h⟩ := key
    refine ⟨k,G,?_⟩
    unfold splitStep
    rw [run_more σ le₁ _ _ h₁,run_more σ le₂ _ _ h₂]
    exact h
  by_cases mz : w.contains z = true
  · have tz : (andVal x y).1 = z₀.ty.dual := by
      obtain ⟨v,e,t⟩ := mk z (List.contains_iff_mem.mp mz)
      rw [hz] at e
      rw [Cell.hit.inj (Option.some.inj e)]; exact t
    obtain ⟨k₃,G,h₃⟩ := fire_total ct c₀ rk dr sr tz S₁ S₂ (σ.reverse p w r f₁.length z) (goal p.seq w r f₁.length)
      (unmarked p.seq.length w) ((A.map (before z)).filter fun k => !w.contains k)
      ((B.map (before z)).filter fun k => !w.contains k)
    refine ⟨max (max k₁ k₂) k₃,G,by omega,by omega,?_⟩
    simp only [mz,if_true]
    have up := run_more σ (le_max_right (max k₁ k₂) k₃)
    exact Grows.ite (fire_more up _ _) (fire_more up _ _) _ h₃
  · simp only [mz,if_false]
    obtain ⟨G,h⟩ := settle_total _ ((Sheet.beside true g₁ g₂).route (goal p.seq w r f₁.length) fun k =>
        if k = 0 then ((unmarked p.seq.length w).idxOf z,[false])
        else if k < g₁.seq.length then
          place (unmarked p.seq.length w) ((A.map (before z)).filter fun k => !w.contains k) (k-1)
        else if k = g₁.seq.length then ((unmarked p.seq.length w).idxOf z,[true])
        else place (unmarked p.seq.length w) ((B.map (before z)).filter fun k => !w.contains k)
          (k - g₁.seq.length - 1)) (Nat.lt_succ_self _)
    refine ⟨max (max k₁ k₂) _,G,by omega,by omega,settle_more (le_max_right _ _) _ _ h⟩

/-- Every sweep of a standard strategy has a result. -/
theorem sweep_total (hs : ∀ p w, σ.step p w = first p) (ct : CutTotal σ n) {f₁ f₂ : Rows}
    (dr : Draws r (f₁ ++ z₀ :: f₂)) (sr : Sound (f₁ ++ z₀ :: f₂)) (pos : ∃ A B, z₀.ty.dual = .conj A B)
    (rk : rank z₀.ty ≤ n + 1) : ∀ (N : ℕ) (l : Rows) (p : Sheet) (w : List ℕ), size l < N → Draws p l → Sound l →
      Marked l z₀.ty.dual w → ∃ k g, run σ k (.sweep p w r f₁.length) = some g := by
  intro N
  induction N with
  | zero => intro l p w h; omega
  | succ N ih =>
    intro l p w lt d so mk
    suffices h : ∃ k g, sweepStep σ k (run σ k) p w r f₁.length = some g by
      obtain ⟨k,g,h⟩ := h
      exact ⟨k+1,g,h⟩
    by_cases we : w.isEmpty = true
    · exact ⟨0,_,by unfold sweepStep; rw [if_pos we]⟩
    cases op : p.opening with
    | some t =>
      obtain ⟨z,or,q⟩ := t
      obtain ⟨l₁,s,l₂,x,y,rfl,rfl,dq,sq,o⟩ := opened d so op
      have small : size (l₁ ++ x :: y :: l₂) < N := by
        have := size_opens o
        simp only [size_app,size_cons] at lt ⊢; omega
      obtain ⟨k,g,h⟩ := ih _ q _ small dq sq (mk.opens o pos (N:=q.seq.length))
      refine ⟨k,?_⟩
      unfold sweepStep
      rw [if_neg we,op]
      simp only []
      rw [h]
      exact ⟨_,rfl⟩
    | none =>
      obtain ⟨k₀,m₀⟩ := List.exists_mem_of_ne_nil w (by simpa using we)
      obtain ⟨v,e,t⟩ := mk k₀ m₀
      obtain ⟨A,B,c⟩ := id pos
      obtain ⟨z,a,hf,sp⟩ := first_split d so op ⟨k₀,A,B,by
        rw [← d.seq,ctx,List.getElem?_map,e]; change some v.1 = _; rw [t,c],
        (hit_row d e).mpr (by simp [Cell.val])⟩
      obtain ⟨k,G,h⟩ := split_total ct d dr so sr pos rk mk op sp rfl rfl
        (fun q m v lt' dq sq mq => ih m q v (by omega) dq sq mq)
      refine ⟨k,G,?_⟩
      unfold sweepStep
      rw [if_neg we,op]
      change (match σ.step p w with | none => none | some (.tensor z a) => _ | some (.mix a) => _) = _
      rw [hs,hf]
      change (if _ then _ else _) = _
      rw [if_pos sp]
      exact h

/-! ## Cuts -/

/-- A cut at a tensor of the left proof. -/
theorem cut_and (hs : ∀ p w, σ.step p w = first p) (ct : CutTotal σ n) {l r : Sheet} {a₁ a₂ b₁ b₂ : Rows}
    {x y : Slot} (dl : Draws l (a₁ ++ x :: a₂)) (dr : Draws r (b₁ ++ y :: b₂)) (sl : Sound (a₁ ++ x :: a₂))
    (sr : Sound (b₁ ++ y :: b₂)) (e : y.ty = x.ty.dual) (rk : rank x.ty ≤ n + 1) (c : ∃ A B, x.ty = .conj A B) :
    ∃ k g, run σ k (.cut l a₁.length r b₁.length) = some g := by
  obtain ⟨A,B,t⟩ := c
  have hi : l.seq[a₁.length]? = some (.conj A B) := by rw [← dl.seq,← t]; simp [ctx]
  suffices h : ∃ k g, cutStep σ (run σ k) l a₁.length r b₁.length = some g by
    obtain ⟨k,g,h⟩ := h
    exact ⟨k+1,g,h⟩
  by_cases bl : (!l.hit a₁.length || !r.hit b₁.length) = true
  · exact ⟨0,_,by unfold cutStep; rw [hi]; change (if _ then _ else _) = _; rw [if_pos bl]⟩
  have hx : x.val ≠ none := by
    simp only [Bool.or_eq_true,Bool.not_eq_true',not_or,Bool.not_eq_false] at bl
    exact (hit_row dl (i:=a₁.length) (by simp)).mp bl.1
  have td : y.ty.dual = x.ty := by rw [e]; simp
  obtain ⟨k,g,h⟩ := sweep_total hs ct dr sr ⟨A,B,td.trans t⟩ (by rw [e,rank_dual]; exact rk) _ _ l [a₁.length]
    (Nat.lt_succ_self _) dl sl (fun k m => by
      rw [List.mem_singleton.mp m]
      cases x with
      | gap => exact absurd rfl hx
      | hit v => exact ⟨v,by simp,td.symm⟩)
  refine ⟨k,g,?_⟩
  unfold cutStep
  rw [hi]
  change (if _ then _ else _) = _
  rw [if_neg bl]
  exact h

/-- Every cut has a result, for every rank. -/
theorem cut_total (hs : ∀ p w, σ.step p w = first p) (n : ℕ) : CutTotal σ n := by
  induction n with
  | zero => intro l r a₁ a₂ b₁ b₂ x y _ _ _ _ _ h; exact absurd (rank_pos x.ty) (by omega)
  | succ n ct =>
    intro l r a₁ a₂ b₁ b₂ x y dl dr sl sr e rk
    have hi : l.seq[a₁.length]? = some x.ty := by rw [← dl.seq]; simp [ctx]
    by_cases c : ∃ A B, x.ty = .conj A B
    · exact cut_and hs ct dl dr sl sr e rk c
    suffices h : ∃ k g, cutStep σ (run σ k) l a₁.length r b₁.length = some g by
      obtain ⟨k,g,h⟩ := h
      exact ⟨k+1,g,h⟩
    unfold cutStep
    rw [hi]
    -- one of the two ports of a unit cut is blank
    have bot {v : Val ℕ} (h : v.1 = .bot) : False := by
      obtain ⟨A,E⟩ := v; change A = _ at h; subst h; exact E.elim
    have blank (t : x.ty = .top ∨ x.ty = .bot) : (!l.hit a₁.length || !r.hit b₁.length) = true := by
      by_contra bl
      simp only [Bool.or_eq_true,Bool.not_eq_true',not_or,Bool.not_eq_false] at bl
      have hx := (hit_row dl (x:=x) (i:=a₁.length) (by simp)).mp bl.1
      have hy := (hit_row dr (x:=y) (i:=b₁.length) (by simp)).mp bl.2
      cases x with
      | gap => exact hx rfl
      | hit v =>
        cases y with
        | gap => exact hy rfl
        | hit w =>
          rcases t with t|t
          · refine bot (v:=w) ?_
            change w.1 = v.1.dual at e
            change v.1 = _ at t
            rw [e,t]; rfl
          · exact bot (v:=v) t
    cases t : x.ty with
    | lit m s => exact ⟨0,_,rfl⟩
    | top =>
      refine ⟨0,?_⟩
      simp only []
      rw [if_pos (blank (.inl t))]
      exact ⟨_,rfl⟩
    | bot =>
      refine ⟨0,?_⟩
      simp only []
      rw [if_pos (blank (.inr t))]
      exact ⟨_,rfl⟩
    | conj A B => exact absurd ⟨A,B,t⟩ c
    | disj A B =>
      by_cases bl : (!l.hit a₁.length || !r.hit b₁.length) = true
      · refine ⟨0,?_⟩
        simp only []
        rw [if_pos bl]
        exact ⟨_,rfl⟩
      obtain ⟨k,g,h⟩ := cut_and hs ct dr dl sr sl (by rw [e]; simp) (by rw [e,rank_dual]; exact rk)
        ⟨A.dual,B.dual,by rw [e,t]; rfl⟩
      refine ⟨k,?_⟩
      simp only []
      rw [if_neg bl,h]
      exact ⟨_,rfl⟩

end PWS.LKStar.Units.Structural.Program.Check

namespace PWS.LKStar.G12

open PWS.LKStar.Units.Structural.Program PWS.LKStar.Units.Structural.Program.Check

/-- b4, totality: each of the four standard strategies has a result after some number of steps. -/
theorem b4_total : Qb4Total := by
  intro Γ Δ Ω i j A f X Y zs ws x y k m copy reverse S
  have jx := (Units.Structural.Atomic.full_iff S.first.inc S.first.fin X).mp S.left
  have jy := (Units.Structural.Atomic.full_iff S.second.inc S.second.fin Y).mp S.right
  obtain ⟨z₁,z₂,E,a₁,a₂,x',D,rfl,hz,ha,la,lE,dx,sx,e,v⟩ :=
    stored_rows S.holds.1 S.first jx S.nodup.1 S.ports.1
  obtain ⟨w₁,w₂,F,b₁,b₂,y',D',rfl,hw,hb,lb,lF,dy,sy,d,w⟩ :=
    stored_rows S.holds.2 S.second jy S.nodup.2 S.ports.2
  have hd : y'.ty = x'.ty.dual := by rw [(f.tail e v.1).1,(f.swap.tail d w.1).1]
  subst hz
  obtain ⟨n,g,h⟩ := cut_total (σ:=standard copy reverse) (fun _ _ => rfl) _ _ _ _ _ _ _ _ _ dx dy sx sy hd le_rfl
  rw [ha,hb] at h
  exact ⟨n,g,h⟩

end PWS.LKStar.G12
