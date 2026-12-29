import ProofsWithoutSyntax.LKStarG12Opening

/-!
# b4 · The result of a sweep

`Swept` says that a sheet is drawn by a result of the calculation for a sweep. This file treats the
sweep without marks and the opening of a root.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Program.Check

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar (Path Token Graph)
open PWS.LKStar.Units (Formula)
open PWS.LKStar.Units.Structural.Compound (Cell Rows Slot Cut Safe ctx blanks ends live Sound ctx_app ctx_cons
  ctx_blanks ctx_tag tag AddCell Sweep forest Marks Route stay quiet)
open PWS.LKStar.Units.Structural.Derivation (Figure Drawn Named)

variable {p q r g : Sheet} {l l' f D : Rows} {x y z s : Slot} {R : Cut} {w w' I J : List ℕ} {Q Q' : ℕ → Slot}
  {j : ℕ}

/-! ## Marks by position -/

/-- The rows of I with their marks. -/
def marks (l : Rows) (w : List ℕ) (I : List ℕ) : Marks := I.map fun k => (row l k,w.contains k)

/-- The roots of I without a mark. -/
def free (w : List ℕ) (I : List ℕ) : List ℕ := I.filter fun k => !w.contains k

lemma unmarked_eq (n : ℕ) (w : List ℕ) : unmarked n w = free w (List.range n) := rfl

lemma mem_free {k : ℕ} : k ∈ free w I ↔ k ∈ I ∧ k ∉ w := by
  simp [free]

lemma free_nodup (h : I.Nodup) : (free w I).Nodup := h.filter _

lemma marks_free {k : ℕ} (h : k ∉ w) : marks l w (k::I) = (row l k,false) :: marks l w I := by
  simp [marks,h]

lemma marks_marked {k : ℕ} (h : k ∈ w) : marks l w (k::I) = (row l k,true) :: marks l w I := by
  simp [marks,h]

lemma free_free {k : ℕ} (h : k ∉ w) : free w (k::I) = k :: free w I := by simp [free,h]

lemma free_marked {k : ℕ} (h : k ∈ w) : free w (k::I) = free w I := by simp [free,h]

lemma marks_app : marks l w (I ++ J) = marks l w I ++ marks l w J := List.map_append

lemma free_app : free w (I ++ J) = free w I ++ free w J := List.filter_append ..

lemma stay_marks (l : Rows) (w I : List ℕ) : stay (marks l w I) = (free w I).map (row l) := by
  induction I with
  | nil => rfl
  | cons k I i =>
    by_cases h : k ∈ w
    · rw [marks_marked h,free_marked h,Compound.stay_true,i]
    · rw [marks_free h,free_free h,Compound.stay_false,i]; rfl

/-- What a sweep knows about the other premise. -/
structure Around (R : Cut) (z : Slot) (f : Rows) : Prop where
  safe : Safe R
  sound : Sound (z :: f)

lemma Around.back : z.ty = z.ty.dual.dual := by simp

section
variable (c : Around R z f)
include c

lemma sweep_types (h : Sweep forest R z.ty.dual z f (marks l w I) ((free w I).map Q) D) :
    (∀ k ∈ I, k ∉ w → (Q k).ty = (row l k).ty) ∧ ctx D = ctx f := by
  obtain ⟨a,b,_⟩ := h.safe c.safe Around.back c.sound
  refine ⟨fun k i j => ?_,b⟩
  rw [stay_marks,ctx,ctx,List.map_map,List.map_map] at a
  exact List.map_inj_left.mp a k (mem_free.mpr ⟨i,j⟩)

/-- The order of the rows does not matter. -/
lemma sweep_perm (h : Sweep forest R z.ty.dual z f (marks l w I) ((free w I).map Q) D) (e : I.Perm J) :
    Sweep forest R z.ty.dual z f (marks l w J) ((free w J).map Q) D :=
  .perm (route_index e (row l) w.contains Q fun k i b =>
    (sweep_types c h).1 k i (by simpa using b)) h

end

/-- The sheet g is drawn by a result of the sweep of l with the marks w. -/
def Swept (R : Cut) (z : Slot) (f l : Rows) (w : List ℕ) (g : Sheet) : Prop :=
  ∃ (Q : ℕ → Slot) (D : Rows), Sweep forest R z.ty.dual z f (marks l w (List.range l.length))
    ((unmarked l.length w).map Q) D ∧ Draws g ((unmarked l.length w).map Q ++ D)

lemma goal_seq (c : Around R z f) (hf : ctx f = r.seq.eraseIdx j) (hl : ctx l = p.seq)
    (h : Sweep forest R z.ty.dual z f (marks l w (List.range l.length)) ((unmarked l.length w).map Q) D) :
    ctx ((unmarked l.length w).map Q ++ D) = goal p.seq w r j := by
  obtain ⟨a,b⟩ := sweep_types c h
  have len : l.length = p.seq.length := by rw [← hl]; simp [ctx]
  rw [ctx_app,b,hf,goal,← len]
  congr 1
  have all : ∀ k ∈ unmarked l.length w, k < l.length ∧ k ∉ w := fun k m => by
    simpa using mem_free.mp m
  generalize unmarked l.length w = K at all
  induction K with
  | nil => rfl
  | cons k K i =>
    obtain ⟨m,n⟩ := all k (by simp)
    have e : p.seq[k]? = some (Q k).ty := by
      rw [← hl,ctx,List.getElem?_map,row_get m,a k (by simpa using m) n]; rfl
    rw [List.filterMap_cons_some e,List.map_cons,ctx_cons,i fun k m => all k (List.mem_cons_of_mem _ m)]

/-- A sweep in any order of the rows. -/
theorem swept_intro (c : Around R z f) (hf : ctx f = r.seq.eraseIdx j) (hl : ctx l = p.seq)
    (e : J.Perm (List.range l.length))
    (h : Sweep forest R z.ty.dual z f (marks l w J) ((free w J).map Q) D)
    (hg : g.seq = goal p.seq w r j) (cl : Closed g)
    (d : Drawn (fig g) (((unmarked l.length w).map Q ++ D).map Cell.draw)) : Swept R z f l w g := by
  have h := sweep_perm c h e
  exact ⟨Q,D,h,(goal_seq c hf hl h).trans hg.symm,cl,d⟩

/-! ## No marks -/

lemma route_id (g : Sheet) (s : List Formula) : fig (g.route s fun k => (k,[])) = fig g := rfl

theorem swept_quiet (d : Draws p l) (so : Sound l) (hf : ctx f = r.seq.eraseIdx j) :
    Swept R z f l [] (p.route (p.seq ++ r.seq.eraseIdx j) fun k => (k,[])) := by
  obtain ⟨h,i,s⟩ := quiet_sweep (R:=R) (A:=z.ty.dual) (z:=z) (f:=f) so
  have len : (tag h l).length = l.length := List.length_map _
  have a : marks l [] (List.range l.length) = quiet l := by
    conv_rhs => rw [← row_all l]
    simp [marks,quiet]
  have b : (unmarked l.length []).map (row (tag h l)) = tag h l := by
    have : unmarked l.length [] = List.range l.length := by simp [unmarked]
    rw [this,← len,row_all]
  refine ⟨row (tag h l),blanks (ctx f),?_,?_⟩
  · rw [a,b]; exact s
  · rw [b]
    refine ⟨?_,d.closed,?_⟩
    · rw [ctx_app,ctx_tag,ctx_blanks,d.seq,hf]; rfl
    · rw [route_id]
      exact (drawn_pad _).mpr (drawn_tag i d.drawn)

/-! ## The opening of a root -/

/-- The new number of root k after root z was doubled. -/
def lift (z k : ℕ) : ℕ := if k < z then k else k+1

lemma before_lift {z k : ℕ} (h : k ≠ z) : before z (lift z k) = k := by
  unfold before lift; split_ifs <;> omega

lemma lift_before {z k : ℕ} (h : k ≠ z) (h' : k ≠ z+1) : lift z (before z k) = k := by
  unfold before lift; split_ifs <;> omega

lemma lift_ne {z k : ℕ} (h : k ≠ z) : lift z k ≠ z ∧ lift z k ≠ z+1 := by
  unfold lift; split_ifs <;> omega

lemma before_two (z : ℕ) : before z z = z ∧ before z (z+1) = z := by
  unfold before; split_ifs <;> omega

lemma before_cases {z k : ℕ} (h : before z k = z) : k = z ∨ k = z+1 := by
  unfold before at h; split_ifs at h <;> omega

/-- The other roots. -/
def rest (n z : ℕ) : List ℕ := (List.range n).filter (· ≠ z)

lemma rest_perm {n z : ℕ} (h : z < n) : (z :: rest n z).Perm (List.range n) := by
  have nd : (z :: rest n z).Nodup := List.nodup_cons.mpr ⟨by simp [rest],List.nodup_range.filter _⟩
  refine (List.perm_ext_iff_of_nodup nd List.nodup_range).mpr fun k => ?_
  simp only [rest,List.mem_cons,List.mem_filter,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro (rfl|⟨h,_⟩) <;> assumption
  · intro k'; by_cases e : k = z
    · exact .inl e
    · exact .inr ⟨k',e⟩

lemma lift_inj {z a b : ℕ} (h : lift z a = lift z b) : a = b := by
  unfold lift at h; split_ifs at h <;> omega

lemma rest_lift {n z : ℕ} (h : z < n) :
    (z :: (z+1) :: (rest n z).map (lift z)).Perm (List.range (n+1)) := by
  have nd : (z :: (z+1) :: (rest n z).map (lift z)).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨?_,?_⟩⟩
    · rw [List.mem_cons,not_or]
      refine ⟨by omega,fun m => ?_⟩
      obtain ⟨k,m,e⟩ := List.mem_map.mp m
      exact (lift_ne (by simpa [rest] using (List.mem_filter.mp m).2)).1 e
    · intro m
      obtain ⟨k,m,e⟩ := List.mem_map.mp m
      exact (lift_ne (by simpa [rest] using (List.mem_filter.mp m).2)).2 e
    · exact (List.nodup_range.filter _).map fun _ _ => lift_inj
  refine (List.perm_ext_iff_of_nodup nd List.nodup_range).mpr fun k => ?_
  simp only [rest,List.mem_cons,List.mem_map,List.mem_filter,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro (rfl|rfl|⟨k,⟨h₁,h₂⟩,rfl⟩)
    · omega
    · omega
    · unfold lift; split_ifs <;> omega
  · intro m
    by_cases a : k = z
    · exact .inl a
    by_cases b : k = z+1
    · exact .inr (.inl b)
    refine .inr (.inr ⟨before z k,⟨?_,fun e => ?_⟩,lift_before a b⟩)
    · unfold before; split_ifs <;> omega
    · rcases before_cases e with e|e
      · exact a e
      · exact b e

/-- The rows after the opening. -/
lemma row_two {l₁ l₂ : Rows} : row (l₁ ++ x :: y :: l₂) l₁.length = x ∧
    row (l₁ ++ x :: y :: l₂) (l₁.length + 1) = y ∧ row (l₁ ++ s :: l₂) l₁.length = s ∧
    ∀ k, k ≠ l₁.length → k < (l₁ ++ s :: l₂).length →
      row (l₁ ++ x :: y :: l₂) (lift l₁.length k) = row (l₁ ++ s :: l₂) k := by
  refine ⟨row_of (by rw [get_two]; simp),row_of (by rw [get_two]; simp),row_of (by simp),?_⟩
  intro k h low
  refine row_of ?_
  rw [← row_get low,get_two,get_mid]
  unfold lift
  split_ifs <;> first | rfl | omega | (congr 1; omega)

/-- The place to which the opening sends row t. -/
def openTo (or : Bool) (z t : ℕ) : Path := if or && before z t == z then [t != z] else []

lemma gather_opening {A : Figure ℕ} {or : Bool} {n z₀ : ℕ} {c₀ : Slot}
    (d : Drawn A (((unmarked (n+1) w').map Q' ++ D).map Cell.draw))
    (mw : ∀ k, k < n+1 → (k ∈ w' ↔ before z₀ k ∈ w)) (lt : z₀ < n)
    (h : z₀ ∉ w → (or = true ∧ c₀ = Compound.par (Q' z₀) (Q' (z₀+1))) ∨
      (or = false ∧ AddCell (Q' z₀) (Q' (z₀+1)) c₀)) :
    Drawn (A.move (Sheet.move fun k => match (unmarked (n+1) w')[k]? with
        | some t => ((unmarked n w).idxOf (before z₀ t),openTo or z₀ t)
        | none => ((unmarked n w).length + (k - (unmarked (n+1) w').length),[])))
      (((unmarked n w).map (fun k => if k = z₀ then c₀ else Q' (lift z₀ k)) ++ D).map Cell.draw) := by
  have mem {k : ℕ} {n : ℕ} {w : List ℕ} : k ∈ unmarked n w ↔ k < n ∧ k ∉ w := by simp [unmarked]
  have up {t : ℕ} (h : t ∈ unmarked n w) (ne : t ≠ z₀) : lift z₀ t ∈ unmarked (n+1) w' := by
    obtain ⟨a,b⟩ := mem.mp h
    have l : lift z₀ t < n+1 := by unfold lift; split_ifs <;> omega
    exact mem.mpr ⟨l,fun m => b (by rw [← before_lift ne]; exact (mw _ l).mp m)⟩
  have two (h : z₀ ∈ unmarked n w) : z₀ ∈ unmarked (n+1) w' ∧ z₀+1 ∈ unmarked (n+1) w' := by
    obtain ⟨a,b⟩ := mem.mp h
    refine ⟨mem.mpr ⟨by omega,fun m => b ?_⟩,mem.mpr ⟨by omega,fun m => b ?_⟩⟩
    · exact (before_two z₀).1 ▸ (mw _ (by omega)).mp m
    · exact (before_two z₀).2 ▸ (mw _ (by omega)).mp m
  rw [← block_draw _ (before z₀) (openTo or z₀)] at d
  refine drawn_gather d (free_nodup List.nodup_range) ?_ ?_ ?_ ?_ ?_
  · intro m a ρ G s i
    rcases block_at i with ⟨t,q,rfl,rfl⟩|⟨q,_,rfl,rfl⟩ <;> simp only [Sheet.move,q] <;> rfl
  · intro t ρ G b
    obtain ⟨i,m,rfl,rfl,rfl⟩ := block_left.mp b
    clear b
    obtain ⟨a,b⟩ := mem.mp m
    have k : before z₀ i ∈ unmarked n w := by
      refine mem.mpr ⟨?_,fun o => b ((mw i a).mpr o)⟩
      unfold before; split_ifs <;> omega
    refine ⟨k,?_⟩
    by_cases e : before z₀ i = z₀
    · rw [if_pos e]
      rw [e] at k
      rcases h (mem.mp k).2 with ⟨_,rfl⟩|⟨_,g⟩
      · rcases before_cases e with rfl|rfl
        · exact (Under.par _ _).1
        · exact (Under.par _ _).2
      · rcases before_cases e with rfl|rfl
        · exact (Under.add g).1
        · exact (Under.add g).2
    · rw [if_neg e,lift_before]
      · exact .refl _
      · rintro rfl; exact e (before_two _).1
      · rintro rfl; exact e (before_two _).2
  · intro t m
    by_cases e : t = z₀
    · subst e
      rw [if_pos rfl]
      obtain ⟨m₁,m₂⟩ := two m
      obtain ⟨b₁,b₂⟩ := before_two t
      rcases h (mem.mp m).2 with ⟨rfl,rfl⟩|⟨rfl,g⟩
      · exact .par (block_left.mpr ⟨t,m₁,b₁,by simp [openTo,b₁],rfl⟩)
          (block_left.mpr ⟨t+1,m₂,b₂,by simp [openTo,b₂],rfl⟩)
      · exact .add g (.one (block_left.mpr ⟨t,m₁,b₁,by simp [openTo],rfl⟩))
          (.one (block_left.mpr ⟨t+1,m₂,b₂,by simp [openTo],rfl⟩))
    · rw [if_neg e]
      refine .one (block_left.mpr ⟨_,up m e,before_lift e,?_,rfl⟩)
      simp [openTo,before_lift e,e]
  · intro i ρ G m
    obtain ⟨rfl,x,e,rfl⟩ := block_right.mp m
    exact ⟨x,e,.refl _⟩
  · intro i x e
    exact .one (block_right.mpr ⟨rfl,x,e,rfl⟩)

theorem swept_opening {or : Bool} {l₁ l₂ : Rows} (c : Around R z f) (pos : ∃ A B, z.ty.dual = .conj A B)
    (hf : ctx f = r.seq.eraseIdx j) (hl : ctx (l₁ ++ s :: l₂) = p.seq)
    (hw : ∀ k ∈ w, k < (l₁ ++ s :: l₂).length → (row (l₁ ++ s :: l₂) k).ty = z.ty.dual)
    (o : Opens or x y s) (hq : q.seq = ctx (l₁ ++ x :: y :: l₂))
    (h : Swept R z f (l₁ ++ x :: y :: l₂)
      ((List.range q.seq.length).filter fun k => w.contains (before l₁.length k)) g) :
    Swept R z f (l₁ ++ s :: l₂) w (g.route (goal p.seq w r j) fun k =>
        match ((List.range q.seq.length).filter fun k => !w.contains (before l₁.length k))[k]? with
        | some t => ((unmarked p.seq.length w).idxOf (before l₁.length t),
            if or && before l₁.length t == l₁.length then [t != l₁.length] else [])
        | none => ((unmarked p.seq.length w).length +
            (k - ((List.range q.seq.length).filter fun k => !w.contains (before l₁.length k)).length),[])) := by
  have lq : q.seq.length = (l₁ ++ x :: y :: l₂).length := by rw [hq]; simp [ctx]
  have lp : p.seq.length = (l₁ ++ s :: l₂).length := by rw [← hl]; simp [ctx]
  have lt : l₁.length < (l₁ ++ s :: l₂).length := by simp
  have up : (l₁ ++ x :: y :: l₂).length = (l₁ ++ s :: l₂).length + 1 := by simp; omega
  obtain ⟨rx,ry,rs,rk⟩ := row_two (x:=x) (y:=y) (s:=s) (l₁:=l₁) (l₂:=l₂)
  rw [lq] at h ⊢
  rw [lp]
  generalize l₁ ++ s :: l₂ = l₀ at *
  generalize l₁ ++ x :: y :: l₂ = l' at *
  generalize l₁.length = z₀ at *
  set w' := (List.range l'.length).filter fun k => w.contains (before z₀ k) with hw'
  have mw (k : ℕ) (h : k < l'.length) : k ∈ w' ↔ before z₀ k ∈ w := by simp [hw',h]
  have U : (List.range l'.length).filter (fun k => !w.contains (before z₀ k)) = unmarked l'.length w' := by
    refine List.filter_congr fun k m => ?_
    have := mw k (List.mem_range.mp m)
    by_cases h : before z₀ k ∈ w <;> simp [h,this]
  rw [U]
  obtain ⟨Q',D,S,dr⟩ := h
  have m₀ : ∀ k ∈ rest l₀.length z₀, k ≠ z₀ ∧ k < l₀.length := fun k m => by
    have := List.mem_filter.mp m
    exact ⟨by simpa using this.2,List.mem_range.mp this.1⟩
  have low (k : ℕ) (h : k < l₀.length) : lift z₀ k < l'.length := by
    rw [up]; unfold lift; split_ifs <;> omega
  have S := sweep_perm c S (J:=z₀ :: (z₀+1) :: (rest l₀.length z₀).map (lift z₀)) (by
    rw [up]; exact (rest_lift lt).symm)
  have e₁ : marks l' w' ((rest l₀.length z₀).map (lift z₀)) = marks l₀ w (rest l₀.length z₀) := by
    rw [marks,marks,List.map_map]
    refine List.map_congr_left fun k m => ?_
    obtain ⟨a,b⟩ := m₀ k m
    have := mw _ (low k b)
    rw [before_lift a] at this
    refine Prod.ext (rk k a b) ?_
    by_cases h : k ∈ w <;> simp [h,this]
  have e₂ : free w' ((rest l₀.length z₀).map (lift z₀)) = (free w (rest l₀.length z₀)).map (lift z₀) := by
    rw [free,free,List.filter_map]
    congr 1
    refine List.filter_congr fun k m => ?_
    obtain ⟨a,b⟩ := m₀ k m
    have := mw _ (low k b)
    rw [before_lift a] at this
    by_cases h : k ∈ w <;> simp [h,this]
  have w₁ := mw z₀ (by omega)
  have w₂ := mw (z₀+1) (by omega)
  rw [(before_two z₀).1] at w₁
  rw [(before_two z₀).2] at w₂
  have q₀ (c₀ : Slot) : (free w (rest l₀.length z₀)).map (fun k => if k = z₀ then c₀ else Q' (lift z₀ k)) =
      ((free w (rest l₀.length z₀)).map (lift z₀)).map Q' := by
    rw [List.map_map]
    refine List.map_congr_left fun k m => ?_
    exact if_neg (m₀ k (mem_free.mp m).1).1
  have finish (c₀ : Slot) (h : Sweep forest R z.ty.dual z f (marks l₀ w (z₀ :: rest l₀.length z₀))
      ((free w (z₀ :: rest l₀.length z₀)).map (fun k => if k = z₀ then c₀ else Q' (lift z₀ k))) D)
      (o : z₀ ∉ w → (or = true ∧ c₀ = Compound.par (Q' z₀) (Q' (z₀+1))) ∨
        (or = false ∧ AddCell (Q' z₀) (Q' (z₀+1)) c₀)) := by
    have d := dr.drawn
    rw [up] at d mw
    have d := gather_opening (w:=w) d mw lt o
    rw [← up] at d
    exact swept_intro (g:=g.route (goal p.seq w r j) fun k =>
        match (unmarked l'.length w')[k]? with
        | some t => ((unmarked l₀.length w).idxOf (before z₀ t),openTo or z₀ t)
        | none => ((unmarked l₀.length w).length + (k - (unmarked l'.length w').length),[]))
      c hf hl (rest_perm lt) h rfl dr.closed d
  by_cases mz : z₀ ∈ w
  · rw [marks_marked (w₁.mpr mz),marks_marked (w₂.mpr mz),free_marked (w₁.mpr mz),free_marked (w₂.mpr mz),
      e₁,e₂,rx,ry] at S
    have a : or = false ∧ AddCell x y s := by
      rcases o with ⟨_,rfl⟩|⟨h,g,_⟩
      · have t := hw z₀ mz lt
        obtain ⟨A,B,e⟩ := pos
        rw [rs,Compound.par_ty,e] at t
        cases t
      · exact ⟨h,g⟩
    refine finish (.gap .bot) ?_ fun h => (h mz).elim
    rw [marks_marked mz,free_marked mz,rs,q₀]
    exact .split a.2 S
  · rw [marks_free (w₁.not.mpr mz),marks_free (w₂.not.mpr mz),free_free (w₁.not.mpr mz),
      free_free (w₂.not.mpr mz),e₁,e₂,rx,ry] at S
    have ty := (sweep_types c (I:=z₀ :: (z₀+1) :: (rest l₀.length z₀).map (lift z₀)) (Q:=Q') (D:=D) (by
      rw [marks_free (w₁.not.mpr mz),marks_free (w₂.not.mpr mz),free_free (w₁.not.mpr mz),
        free_free (w₂.not.mpr mz),e₁,e₂,rx,ry]; exact S)).1
    have t₁ := ty z₀ (by simp) (w₁.not.mpr mz)
    have t₂ := ty (z₀+1) (by simp) (w₂.not.mpr mz)
    rw [rx] at t₁
    rw [ry] at t₂
    rcases o with ⟨h,rfl⟩|⟨h,g',_⟩
    · refine finish (Compound.par (Q' z₀) (Q' (z₀+1))) ?_ fun _ => .inl ⟨h,rfl⟩
      rw [marks_free mz,free_free mz,rs,List.map_cons,q₀,if_pos rfl]
      exact .par S
    · obtain ⟨c₀,g₀⟩ := AddCell.exists (x:=Q' z₀) (y:=Q' (z₀+1)) (by rw [t₁,t₂,g'.types.1])
      refine finish c₀ ?_ fun _ => .inr ⟨h,g₀⟩
      rw [marks_free mz,free_free mz,rs,List.map_cons,q₀,if_pos rfl]
      exact .sum g' g₀ S

end PWS.LKStar.Units.Structural.Program.Check
