import ProofsWithoutSyntax.LKStarG12Literal

/-!
# b4 · One step of a cut

A cut of the program gives a result of the calculation, whatever the strategy chooses, if its calls do.
Together with the step for a sweep this gives the same for every number of steps.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Program.Check

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar (Path Token Graph)
open PWS.LKStar.Units (Formula Seq)
open PWS.LKStar.Units.Structural.Compound (Cell Rows Slot Cut Erase ctx blanks Sound ctx_app ctx_cons ctx_blanks
  forest Calculate Sweep Receive Round calculate_safe quiet rank_dual run_correct)
open PWS.LKStar.Units.Structural.Wide (rank rank_pos)
open PWS.LKStar.Units.Structural.Derivation (Figure Drawn calculate_symm)

variable {g l r : Sheet} {a₁ a₂ b₁ b₂ p q rows : Rows} {x y : Slot} {go : Job → Option Sheet} {σ : Strategy}

lemma hit_row {i : ℕ} (d : Draws l rows) (e : rows[i]? = some x) : l.hit i = true ↔ x.val ≠ none := by
  obtain ⟨F,f⟩ := d.drawn
  unfold Sheet.hit
  rw [List.any_eq_true]
  constructor
  · rintro ⟨u,m,o⟩
    have o : l.root u = i := by simpa using o
    subst o
    exact live_draw (over_root f ⟨u,m⟩ e)
  · intro h
    cases x with
    | gap => exact absurd rfl h
    | hit v =>
      obtain ⟨t,m⟩ := supp_live v.2
      obtain ⟨a,rfl⟩ := vertex_of f e m
      exact ⟨a.1,a.2,by simpa using root_of f e m⟩

lemma calc_erase {l m : Rows} (h : Erase x l y m p q) : Calculate forest x l y m p q := by
  unfold Calculate
  obtain ⟨n,e⟩ := Nat.exists_eq_succ_of_ne_zero (rank_pos x.ty).ne'
  rw [e]; exact .erase h

lemma cut_seq (dl : Draws l (a₁ ++ x :: a₂)) (dr : Draws r (b₁ ++ y :: b₂)) :
    l.seq.eraseIdx a₁.length ++ r.seq.eraseIdx b₁.length = ctx (a₁ ++ a₂) ++ ctx (b₁ ++ b₂) := by
  rw [← dl.seq,← dr.seq]
  simp only [ctx,List.map_append,List.map_cons]
  rw [List.eraseIdx_append_of_length_le (by simp),List.eraseIdx_append_of_length_le (by simp)]
  simp

lemma cut_len (dl : Draws l (a₁ ++ x :: a₂)) : l.seq.length - 1 = (a₁ ++ a₂).length := by
  rw [← dl.seq]
  simp only [ctx,List.length_map,List.length_append,List.length_cons]; omega

/-- The rows without the row of the cut. -/
lemma drawn_drop {A : Figure ℕ} (d : Drawn A ((a₁ ++ x :: a₂).map Cell.draw)) (h : x.val = none) (B : List Formula) :
    Drawn (A.move (Sheet.move fun k => (B.length + Sheet.slide a₁.length k,[])))
      ((blanks B ++ (a₁ ++ a₂)).map Cell.draw) := by
  refine drawn_shift d (fun n z e v => ?_) fun m z e v => ?_
  · have m := List.perm_middle.mem_iff.mp (List.mem_of_getElem? e)
    refine List.mem_iff_getElem?.mp (List.mem_append_right _ ((List.mem_cons.mp m).resolve_left ?_))
    rintro rfl; exact v h
  · have lb : (blanks B : Rows).length = B.length := by
      have := congrArg List.length (ctx_blanks (ι:=ℕ) B); simpa [ctx] using this
    rcases Nat.lt_or_ge m B.length with c|c
    · rw [List.getElem?_append_left (by omega)] at e
      have := List.mem_of_getElem? e
      obtain ⟨A,_,rfl⟩ := List.mem_map.mp this
      exact absurd rfl v
    · rw [List.getElem?_append_right (by omega),lb,get_rest (x:=x)] at e
      refine ⟨_,e,fun σ => ?_⟩
      refine Prod.ext ?_ rfl
      change B.length + Sheet.slide _ _ = m
      unfold Sheet.slide
      split_ifs <;> omega

theorem erase_left (dl : Draws l (a₁ ++ x :: a₂)) (dr : Draws r (b₁ ++ y :: b₂)) (h : x.val = none) :
    ∃ p q, Calculate forest x (a₁ ++ a₂) y (b₁ ++ b₂) p q ∧
      Draws (Sheet.erase true l a₁.length r b₁.length) (p ++ q) := by
  have e := drawn_drop dl.drawn h []
  refine ⟨a₁ ++ a₂,blanks (ctx (b₁ ++ b₂)),calc_erase ?_,?_,dl.closed,?_⟩
  · cases x with
    | gap A => exact .left ..
    | hit => cases h
  · rw [ctx_app,ctx_blanks]; exact (cut_seq dl dr).symm
  · rw [drawn_pad]
    have : (fun k => (([] : List Formula).length + Sheet.slide a₁.length k,([] : Path))) =
        fun k => (Sheet.slide a₁.length k,[]) := by funext k; simp
    rw [this] at e; exact e

theorem erase_right (dl : Draws l (a₁ ++ x :: a₂)) (dr : Draws r (b₁ ++ y :: b₂)) (h : y.val = none) :
    ∃ p q, Calculate forest x (a₁ ++ a₂) y (b₁ ++ b₂) p q ∧
      Draws (Sheet.erase false l a₁.length r b₁.length) (p ++ q) := by
  have e := drawn_drop dr.drawn h (ctx (a₁ ++ a₂))
  refine ⟨blanks (ctx (a₁ ++ a₂)),b₁ ++ b₂,calc_erase ?_,?_,dr.closed,?_⟩
  · cases y with
    | gap A => exact .right ..
    | hit => cases h
  · rw [ctx_app,ctx_blanks]; exact (cut_seq dl dr).symm
  · have q : (ctx (a₁ ++ a₂)).length = l.seq.length - 1 := by rw [cut_len dl]; simp [ctx]
    rw [q] at e
    exact e

/-- Both sides of a cut are exchanged. -/
lemma turned (d : Draws g (p ++ q)) {s : List Formula} {n : ℕ} (hs : s = ctx (q ++ p)) (hn : n = q.length) :
    Draws (g.route s fun k => ((n + k) % s.length,[])) (q ++ p) := by
  have ls : s.length = q.length + p.length := by rw [hs]; simp [ctx]
  refine ⟨hs.symm,d.closed,?_⟩
  rw [fig_route]
  refine drawn_shift d.drawn (fun n z e v => ?_) fun m z e v => ?_
  · exact List.mem_iff_getElem?.mp (List.perm_append_comm.mem_iff.mp (List.mem_of_getElem? e))
  · have lo := (List.getElem?_eq_some_iff.mp e).1
    rw [List.length_append] at lo
    rcases Nat.lt_or_ge m q.length with c|c
    · rw [List.getElem?_append_left c] at e
      refine ⟨p.length + m,?_,fun σ => Prod.ext ?_ rfl⟩
      · rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]; exact e
      · change (n + (p.length + m)) % s.length = m
        rw [ls,hn,← Nat.add_assoc,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
    · rw [List.getElem?_append_right c] at e
      refine ⟨m - q.length,?_,fun σ => Prod.ext ?_ rfl⟩
      · rw [List.getElem?_append_left (by omega)]; exact e
      · change (n + (m - q.length)) % s.length = m
        rw [ls,hn,Nat.add_sub_cancel' c,Nat.mod_eq_of_lt lo]

lemma rest_rows : (rest (a₁ ++ x :: a₂).length a₁.length).map (row (a₁ ++ x :: a₂)) = a₁ ++ a₂ := by
  have e : (a₁ ++ x :: a₂).length = a₁.length + (a₂.length + 1) := by simp
  have f₁ : (List.range a₁.length).filter (· ≠ a₁.length) = List.range a₁.length :=
    List.filter_eq_self.mpr fun k m => by
      have := List.mem_range.mp m
      simp only [decide_eq_true_eq]; omega
  have f₂ : ((List.range (a₂.length+1)).map (a₁.length + ·)).filter (· ≠ a₁.length) =
      (List.range a₂.length).map fun k => a₁.length + (k+1) := by
    rw [List.range_succ_eq_map,List.map_cons,List.filter_cons_of_neg (by simp),List.map_map]
    refine List.filter_eq_self.mpr fun k m => ?_
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp m
    simp
  rw [rest,e,List.range_add,List.filter_append,f₁,f₂,List.map_append,List.map_map]
  congr 1
  · refine List.ext_getElem (by simp) fun n c d => ?_
    rw [List.getElem_map,List.getElem_range]
    exact row_of (by rw [List.getElem?_append_left d]; exact List.getElem?_eq_getElem d)
  · refine List.ext_getElem (by simp) fun n c d => ?_
    rw [List.getElem_map,List.getElem_range]
    change row _ (a₁.length + (n+1)) = _
    refine row_of ?_
    rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.getElem?_cons_succ]
    exact List.getElem?_eq_getElem d

/-- A sweep with one mark is a cut. -/
theorem receive_row {n : ℕ} (sl : Sound (a₁ ++ x :: a₂)) (sr : Sound (b₁ ++ y :: b₂)) (e : y.ty = x.ty.dual)
    (pos : Compound.Positive x.ty) (hx : x.val ≠ none) (hy : y.val ≠ none) (rk : rank x.ty = n + 1)
    (h : Swept (Compound.run forest n) y (b₁ ++ b₂) (a₁ ++ x :: a₂) [a₁.length] g) :
    ∃ p q, Calculate forest x (a₁ ++ a₂) y (b₁ ++ b₂) p q ∧ Draws g (p ++ q) := by
  obtain ⟨Q,D,s,d⟩ := h
  refine ⟨_,D,?_,d⟩
  have lo : a₁.length < (a₁ ++ x :: a₂).length := by simp
  have c : Around (Compound.run forest n) y (b₁ ++ b₂) := ⟨(run_correct n).1,sr.perm List.perm_middle⟩
  have s := sweep_perm c s (rest_perm lo).symm
  have ne : ∀ k ∈ rest (a₁ ++ x :: a₂).length a₁.length, k ∉ [a₁.length] := fun k m => by
    have := (List.mem_filter.mp m).2
    simpa using this
  have f₁ : free [a₁.length] (a₁.length :: rest (a₁ ++ x :: a₂).length a₁.length) =
      unmarked (a₁ ++ x :: a₂).length [a₁.length] := by
    rw [free_marked (by simp),unmarked_eq,free,free,rest,List.filter_filter]
    refine List.filter_congr fun k _ => ?_
    simp
  have m₁ : marks (a₁ ++ x :: a₂) [a₁.length] (a₁.length :: rest (a₁ ++ x :: a₂).length a₁.length) =
      (x,true) :: quiet (a₁ ++ a₂) := by
    rw [marks_marked (by simp),row_of (x:=x) (by simp)]
    congr 1
    conv_rhs => rw [← rest_rows (x:=x)]
    rw [marks,quiet,List.map_map]
    refine List.map_congr_left fun k m => Prod.ext rfl ?_
    have := ne k m
    change [a₁.length].contains k = false
    simpa using this
  rw [f₁,m₁] at s
  unfold Calculate
  rw [rk]
  exact .left hx hy ⟨pos,by simpa [e] using s⟩

theorem cut_step (cs : CutSpec go) (ss : SweepSpec go) (dl : Draws l (a₁ ++ x :: a₂))
    (dr : Draws r (b₁ ++ y :: b₂)) (sl : Sound (a₁ ++ x :: a₂)) (sr : Sound (b₁ ++ y :: b₂))
    (e : y.ty = x.ty.dual) (h : cutStep σ go l a₁.length r b₁.length = some g) :
    ∃ p q, Calculate forest x (a₁ ++ a₂) y (b₁ ++ b₂) p q ∧ Draws g (p ++ q) := by
  have hi : l.seq[a₁.length]? = some x.ty := by rw [← dl.seq]; simp [ctx]
  have tl := hit_row dl (x:=x) (i:=a₁.length) (by simp)
  have tr := hit_row dr (x:=y) (i:=b₁.length) (by simp)
  have blank (o : Bool) (c : (!l.hit a₁.length || !r.hit b₁.length) = true)
      (t : Sheet.erase (!l.hit a₁.length && (o || r.hit b₁.length)) l a₁.length r b₁.length = g) :
      ∃ p q, Calculate forest x (a₁ ++ a₂) y (b₁ ++ b₂) p q ∧ Draws g (p ++ q) := by
    subst t
    cases u : l.hit a₁.length with
    | true =>
      have v : r.hit b₁.length = false := by simpa [u] using c
      rw [v]
      exact erase_right dl dr (by_contra fun k => by rw [tr.mpr k] at v; cases v)
    | false =>
      have hx : x.val = none := by_contra fun k => by rw [tl.mpr k] at u; cases u
      cases w : (o || r.hit b₁.length) with
      | true => exact erase_left dl dr hx
      | false =>
        have v : r.hit b₁.length = false := (Bool.or_eq_false_iff.mp w).2
        exact erase_right dl dr (by_contra fun k => by rw [tr.mpr k] at v; cases v)
  have both (c : ¬ (!l.hit a₁.length || !r.hit b₁.length) = true) : x.val ≠ none ∧ y.val ≠ none := by
    simp only [Bool.or_eq_true,Bool.not_eq_true',not_or,Bool.not_eq_false] at c
    exact ⟨tl.mp c.1,tr.mp c.2⟩
  unfold cutStep at h
  rw [hi] at h
  cases t : x.ty with
  | lit n s =>
    rw [t] at h
    obtain rfl := Option.some.inj h
    exact literal_spec _ dl dr sl sr e t
  | top | bot =>
    rw [t] at h
    change (if _ then _ else none) = some g at h
    split_ifs at h with c
    exact blank _ c (Option.some.inj h)
  | disj A B =>
    rw [t] at h
    change (if _ then _ else _) = some g at h
    split_ifs at h with c
    · exact blank _ c (Option.some.inj h)
    · obtain ⟨g',h',rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨p,q,C,d⟩ := cs r l g' b₁ b₂ a₁ a₂ y x dr dl sr sl (by simp [e]) h'
      obtain ⟨t₁,t₂,-⟩ := calculate_safe C (by simp [e]) (sr.perm List.perm_middle) (sl.perm List.perm_middle)
      refine ⟨q,p,calculate_symm (by simp [e]) C,turned d ?_ ?_⟩
      · rw [cut_seq dl dr,← t₁,← t₂,ctx_app]
      · rw [cut_len dl]
        have := congrArg List.length t₂
        simpa [ctx] using this.symm
  | conj A B =>
    rw [t] at h
    change (if _ then _ else _) = some g at h
    split_ifs at h with c
    · exact blank _ c (Option.some.inj h)
    · obtain ⟨hx,hy⟩ := both c
      obtain ⟨n,rk⟩ := Nat.exists_eq_succ_of_ne_zero (rank_pos x.ty).ne'
      have ry : rank y.ty = n + 1 := by rw [e,rank_dual]; exact rk
      refine receive_row sl sr e (by rw [t]; trivial) hx hy rk ?_
      refine ss l r g (a₁ ++ x :: a₂) b₁ b₂ y [a₁.length] n dl dr sl sr ⟨A,B,by simp [e,t]⟩ ry.le (fun k m _ => ?_) h
      obtain rfl := List.mem_singleton.mp m
      rw [row_of (x:=x) (by simp)]; simp [e]

/-- Every result of the program is drawn by a result of the calculation. -/
theorem run_spec (σ : Strategy) (n : ℕ) : CutSpec (run σ n) ∧ SweepSpec (run σ n) := by
  induction n with
  | zero =>
    refine ⟨?_,?_⟩
    · intro l r g a₁ a₂ b₁ b₂ x y _ _ _ _ _ h; cases h
    · intro p r g l f₁ f₂ z₀ w k _ _ _ _ _ _ _ h; cases h
  | succ n ih =>
    obtain ⟨cs,ss⟩ := ih
    exact ⟨fun l r g a₁ a₂ b₁ b₂ x y dl dr sl sr e h => cut_step cs ss dl dr sl sr e h,
      fun p r g l f₁ f₂ z₀ w k d dr so sr pos rk hw h => sweep_step cs ss d dr so sr pos rk hw h⟩

end PWS.LKStar.Units.Structural.Program.Check
