import ProofsWithoutSyntax.LKStarG12Split

/-!
# b4 · A Mix after the sweeps of its premises

The results for the two premises are put side by side. Their unmarked rows return to their places, and
the two copies of the context are contracted.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Program.Check

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar (Path Token Graph)
open PWS.LKStar.Units (Formula)
open PWS.LKStar.Units.Structural.Compound (Cell Rows Slot Cut Safe ctx blanks ends live Sound ctx_app ctx_cons
  ctx_blanks ctx_tag tag AddCell Sweep forest Marks Route stay quiet Fold even odd Parallel)
open PWS.LKStar.Units.Structural.Derivation (Figure Drawn Named tagged tagged_draw)

variable {p q r g g' : Sheet} {l l' f D D' : Rows} {x y z s : Slot} {R : Cut} {w w' I J : List ℕ}
  {Q Q' : ℕ → Slot} {j : ℕ}

/-! ## The numbering of a premise -/

/-- The roots of a premise that belong to no marked root. -/
lemma mem_marksIn {k : ℕ} (h : k < I.length) : k ∈ marksIn w I ↔ I[k] ∈ w := by
  simp [marksIn,h]

lemma range_get (I : List ℕ) : (List.range I.length).map (fun k => I.getD k 0) = I := by
  apply List.ext_getElem (by simp)
  intro i a b
  simp [b]

lemma part_marks (l : Rows) (w I : List ℕ) :
    marks (I.map (row l)) (marksIn w I) (List.range I.length) = marks l w I := by
  conv_rhs => rw [← range_get I]
  rw [marks,marks,List.map_map]
  refine List.map_congr_left fun k m => ?_
  have h := List.mem_range.mp m
  have e : I.getD k 0 = I[k] := by simp [h]
  refine Prod.ext ?_ ?_
  · change row _ k = row l (I.getD k 0)
    rw [e]; exact row_of (by simp [h])
  · change (marksIn w I).contains k = w.contains (I.getD k 0)
    rw [e]
    have := mem_marksIn (w:=w) h
    by_cases o : I[k] ∈ w <;> simp [o,this]

lemma part_free (n : I.Nodup) (Q : ℕ → Slot) : (unmarked I.length (marksIn w I)).map Q =
    (free w I).map fun t => Q (I.idxOf t) := by
  have e : free w I = (unmarked I.length (marksIn w I)).map fun k => I.getD k 0 := by
    conv_lhs => rw [← range_get I]
    rw [free,List.filter_map]
    congr 1
    refine List.filter_congr fun k m => ?_
    have h := List.mem_range.mp m
    have e : I.getD k 0 = I[k] := by simp [h]
    change (!w.contains (I.getD k 0)) = !(marksIn w I).contains k
    rw [e]
    have := mem_marksIn (w:=w) h
    by_cases o : I[k] ∈ w <;> simp [o,this]
  rw [e,List.map_map]
  refine List.map_congr_left fun k m => ?_
  have h : k < I.length := by simpa using (mem_free.mp m).1
  change Q k = Q (I.idxOf (I.getD k 0))
  rw [show I.getD k 0 = I[k] by simp [h],n.idxOf_getElem]

/-- The result of a premise, with the numbers of the conclusion. -/
def SweptOn (R : Cut) (z : Slot) (f l : Rows) (w I : List ℕ) (Q : ℕ → Slot) (D : Rows) (g : Sheet) : Prop :=
  Sweep forest R z.ty.dual z f (marks l w I) ((free w I).map Q) D ∧ Draws g ((free w I).map Q ++ D)

lemma swept_on (n : I.Nodup) (h : Swept R z f (I.map (row l)) (marksIn w I) g) :
    ∃ Q D, SweptOn R z f l w I Q D g := by
  obtain ⟨Q,D,s,d⟩ := h
  rw [List.length_map,part_marks,part_free n] at s
  rw [List.length_map,part_free n] at d
  exact ⟨_,D,s,d⟩

/-- The same for a premise with one more row in front. -/
def SweptHead (R : Cut) (z : Slot) (f l : Rows) (w I : List ℕ) (x x' : Slot) (Q : ℕ → Slot) (D : Rows)
    (g : Sheet) : Prop :=
  Sweep forest R z.ty.dual z f ((x,false) :: marks l w I) (x' :: (free w I).map Q) D ∧
    Draws g (x' :: ((free w I).map Q ++ D))

lemma swept_head (n : I.Nodup) (h : Swept R z f (x :: I.map (row l)) ((marksIn w I).map (·+1)) g) :
    ∃ x' Q D, SweptHead R z f l w I x x' Q D g := by
  obtain ⟨Q,D,s,d⟩ := h
  have m₀ : 0 ∉ (marksIn w I).map (·+1) := by simp
  have ms (k : ℕ) : k+1 ∈ (marksIn w I).map (·+1) ↔ k ∈ marksIn w I := by simp
  have e : (x :: I.map (row l)).length = I.length + 1 := by simp
  have a : marks (x :: I.map (row l)) ((marksIn w I).map (·+1)) (List.range (I.length+1)) =
      (x,false) :: marks l w I := by
    rw [List.range_succ_eq_map,marks_free m₀]
    refine congrArg₂ List.cons rfl ?_
    rw [← part_marks l w I,marks,marks,List.map_map]
    refine List.map_congr_left fun k _ => Prod.ext rfl ?_
    change ((marksIn w I).map (·+1)).contains (k+1) = (marksIn w I).contains k
    have := ms k
    by_cases o : k ∈ marksIn w I <;> simp [o]
  have b (Q : ℕ → Slot) : (unmarked (I.length+1) ((marksIn w I).map (·+1))).map Q =
      Q 0 :: (free w I).map fun t => Q (I.idxOf t + 1) := by
    rw [unmarked_eq,List.range_succ_eq_map,free_free m₀,List.map_cons,
      ← part_free (w:=w) n (fun k => Q (k+1)),unmarked_eq,free,free,List.filter_map,List.map_map]
    refine congrArg (List.cons _) ?_
    congr 1
    refine List.filter_congr fun k _ => ?_
    have := ms k
    change (!((marksIn w I).map (·+1)).contains (k+1)) = _
    by_cases o : k ∈ marksIn w I <;> simp [o]
  rw [e,a,b] at s
  rw [e,b] at d
  exact ⟨_,_,D,s,d⟩

/-! ## Two sheets side by side -/

/-- The vertices of two sheets side by side. -/
def sides (b : Bool) (l t : Sheet) : {u // u ∈ l.vs} ⊕ {u // u ∈ t.vs} ≃ {u // u ∈ (Sheet.beside b l t).vs} :=
  Equiv.ofBijective (Sum.elim
    (fun u => ⟨.side false u.1,List.mem_append_left _ (List.mem_map_of_mem u.2)⟩)
    (fun u => ⟨.side true u.1,List.mem_append_right _ (List.mem_map_of_mem u.2)⟩)) (by
    constructor
    · rintro (u|u) (v|v) h
      · have := congrArg Subtype.val h
        simp only [Sum.elim_inl,Name.side.injEq,true_and] at this
        exact congrArg _ (Subtype.ext this)
      · have := congrArg Subtype.val h
        simp at this
      · have := congrArg Subtype.val h
        simp at this
      · have := congrArg Subtype.val h
        simp only [Sum.elim_inr,Name.side.injEq,true_and] at this
        exact congrArg _ (Subtype.ext this)
    · rintro ⟨u,m⟩
      rcases List.mem_append.mp m with m|m
      · obtain ⟨u,w,rfl⟩ := List.mem_map.mp m
        exact ⟨.inl ⟨u,w⟩,rfl⟩
      · obtain ⟨u,w,rfl⟩ := List.mem_map.mp m
        exact ⟨.inr ⟨u,w⟩,rfl⟩)

lemma sides_same (b : Bool) (l t : Sheet) (P : ℕ → Prop) (A B : ℕ × Path → ℕ × Path)
    (u v : ((fig l).move A |>.glue P ((fig t).move B)).V) :
    ((fig l).move A |>.glue P ((fig t).move B)).same u v ↔
      (fig (Sheet.beside b l t)).same (sides b l t u) (sides b l t v) := by
  rcases u with u|u <;> rcases v with v|v
  · change (u.1 = v.1 ∨ l.mate u.1 = some v.1) ↔
      (Name.side false u.1 = .side false v.1 ∨ (l.mate u.1).map (Name.side false) = some (.side false v.1))
    simp [Option.map_eq_some_iff]
  · change False ↔ (Name.side false u.1 = .side true v.1 ∨
      (l.mate u.1).map (Name.side false) = some (.side true v.1))
    simp [Option.map_eq_some_iff]
  · change False ↔ (Name.side true u.1 = .side false v.1 ∨
      (t.mate u.1).map (Name.side true) = some (.side false v.1))
    simp [Option.map_eq_some_iff]
  · change (u.1 = v.1 ∨ t.mate u.1 = some v.1) ↔
      (Name.side true u.1 = .side true v.1 ∨ (t.mate u.1).map (Name.side true) = some (.side true v.1))
    simp [Option.map_eq_some_iff]

lemma beside_mix (l t : Sheet) :
    ((fig l).mix l.seq.length (fig t)).Iso (fig (Sheet.beside false l t)) := by
  refine ⟨sides false l t,?_,sides_same false l t (fun _ => False) id _,?_⟩
  · rintro (u|u) (v|v)
    · exact Iff.rfl
    · change (False ∧ False) ↔ (false && l.root u.1 == 0 && t.root v.1 == 0) = true
      simp
    · change (False ∧ False) ↔ (false && t.root u.1 == 0 && l.root v.1 == 0) = true
      simp
    · exact Iff.rfl
  · rintro (u|u) <;> rfl

lemma closed_beside {l t : Sheet} {b : Bool} (h : Closed l) (k : Closed t) : Closed (Sheet.beside b l t) := by
  intro u m v e
  rcases List.mem_append.mp m with m|m
  · obtain ⟨u,w,rfl⟩ := List.mem_map.mp m
    obtain ⟨v,o,rfl⟩ := Option.map_eq_some_iff.mp e
    obtain ⟨a,b⟩ := h u w v o
    exact ⟨List.mem_append_left _ (List.mem_map_of_mem a),fun o => b (Name.side.inj o).2⟩
  · obtain ⟨u,w,rfl⟩ := List.mem_map.mp m
    obtain ⟨v,o,rfl⟩ := Option.map_eq_some_iff.mp e
    obtain ⟨a,b⟩ := k u w v o
    exact ⟨List.mem_append_right _ (List.mem_map_of_mem a),fun o => b (Name.side.inj o).2⟩

/-! ## Mix -/

lemma tag_map (h : ℕ → ℕ) (U : List ℕ) (Q : ℕ → Slot) (D : Rows) :
    tag h (U.map Q ++ D) = U.map (fun t => (Q t).rename h) ++ tag h D := by
  rw [Compound.tag_app]
  congr 1
  rw [tag,List.map_map]; rfl

lemma free_perm (e : I.Perm J) : (free w I).Perm (free w J) := e.filter _

lemma fig_route (g : Sheet) (s : List Formula) (d : ℕ → Place) :
    fig (g.route s d) = (fig g).move (Sheet.move d) := rfl

theorem mix_join (c : Around R z f) (hf : ctx f = r.seq.eraseIdx j) (hl : ctx l = p.seq) {A B : List ℕ}
    (pm : (A ++ B).Perm (List.range l.length)) (h : SweptOn R z f l w A Q D g)
    (k : SweptOn R z f l w B Q' D' g') :
    Swept R z f l w ((Sheet.beside false g g').route (goal p.seq w r j) fun k =>
      if k < g.seq.length then place (unmarked p.seq.length w) (free w A) k
      else place (unmarked p.seq.length w) (free w B) (k - g.seq.length)) := by
  obtain ⟨s,d⟩ := h
  obtain ⟨s',d'⟩ := k
  have lp : p.seq.length = l.length := by rw [← hl]; simp [ctx]
  have nd : (A ++ B).Nodup := pm.nodup_iff.mpr List.nodup_range
  obtain ⟨nA,nB,ap⟩ := List.nodup_append.mp nd
  have tD := (sweep_types c s).2
  have tD' := (sweep_types c s').2
  obtain ⟨K,F⟩ := Fold.exists (l:=tag even D) (m:=tag odd D') (by rw [ctx_tag,ctx_tag,tD,tD'])
  let P : ℕ → Slot := fun t => if t ∈ A then (Q t).rename even else (Q' t).rename odd
  have e₁ : tag even ((free w A).map Q) = (free w A).map P := by
    rw [tag,List.map_map]
    exact List.map_congr_left fun t m => (if_pos (mem_free.mp m).1).symm
  have e₂ : tag odd ((free w B).map Q') = (free w B).map P := by
    rw [tag,List.map_map]
    exact List.map_congr_left fun t m => (if_neg fun h => ap t h t (mem_free.mp m).1 rfl).symm
  have S : Sweep forest R z.ty.dual z f (marks l w (A ++ B)) ((free w (A ++ B)).map P) K := by
    rw [marks_app,free_app,List.map_append,← e₁,← e₂]
    exact .mix s s' ⟨rfl,F⟩
  refine swept_intro c hf hl pm S rfl (closed_beside (b:=false) d.closed d'.closed) ?_
  have iso : ((fig g).mix (((free w A).map Q ++ D).map Cell.draw).length (fig g')).Iso
      (fig (Sheet.beside false g g')) := by
    have : g.seq.length = (((free w A).map Q ++ D).map Cell.draw).length := by rw [← d.seq]; simp [ctx]
    rw [← this]
    exact beside_mix g g'
  have M : Drawn (fig (Sheet.beside false g g')) _ := (Drawn.mix d.drawn d'.drawn).map iso
  have lg : g.seq.length = (free w A).length + D.length := by rw [← d.seq]; simp [ctx]
  let Z₁ := block (free w A) id (fun _ => []) (fun t => (Q t).rename even) (tag even D)
  let Z₂ := block (free w B) id (fun _ => []) (fun t => (Q' t).rename odd) (tag odd D')
  have dr : ((Z₁ ++ Z₂).map fun e => e.2.2) =
      tagged even (((free w A).map Q ++ D).map Cell.draw) ++ tagged odd (((free w B).map Q' ++ D').map Cell.draw) := by
    rw [List.map_append,block_draw,block_draw,← tagged_draw,← tagged_draw,tag_map,tag_map]
  rw [← dr] at M
  have l₁ : Z₁.length = g.seq.length := by rw [block_length,Compound.tag,List.length_map,lg]
  obtain ⟨f₁,f₂⟩ := fold_length F
  rw [lp,fig_route]
  refine drawn_gather M (free_nodup List.nodup_range) ?_ ?_ ?_ ?_ ?_
  · intro n a ρ G σ e
    rcases Nat.lt_or_ge n Z₁.length with q|q
    · rw [List.getElem?_append_left q] at e
      obtain ⟨a₁,rfl⟩ := place_block (K:=unmarked l.length w) e
      rw [l₁] at q
      simp only [Sheet.move,if_pos q,a₁]
    · rw [List.getElem?_append_right q,l₁] at e
      obtain ⟨a₁,rfl⟩ := place_block (K:=unmarked l.length w) e
      rw [l₁] at q
      simp only [Sheet.move,if_neg (Nat.not_lt.mpr q),a₁]
  · intro t ρ G m
    rcases List.mem_append.mp m with m|m
    · obtain ⟨i,o,rfl,rfl,rfl⟩ := block_left.mp m
      obtain ⟨a,b⟩ := mem_free.mp o
      refine ⟨mem_free.mpr ⟨pm.mem_iff.mp (List.mem_append_left _ a),b⟩,?_⟩
      change Under _ (if i ∈ A then _ else _ : Slot).draw
      rw [if_pos a]; exact .refl _
    · obtain ⟨i,o,rfl,rfl,rfl⟩ := block_left.mp m
      obtain ⟨a,b⟩ := mem_free.mp o
      refine ⟨mem_free.mpr ⟨pm.mem_iff.mp (List.mem_append_right _ a),b⟩,?_⟩
      change Under _ (if i ∈ A then _ else _ : Slot).draw
      rw [if_neg fun h => ap i h i a rfl]; exact .refl _
  · intro t m
    obtain ⟨a,b⟩ := mem_free.mp m
    refine .one ?_
    change (_,_,(if t ∈ A then _ else _ : Slot).draw) ∈ _
    rcases List.mem_append.mp (pm.mem_iff.mpr a) with a|a
    · rw [if_pos a]
      exact List.mem_append_left _ (block_left.mpr ⟨t,mem_free.mpr ⟨a,b⟩,rfl,rfl,rfl⟩)
    · rw [if_neg fun h => ap t h t a rfl]
      exact List.mem_append_right _ (block_left.mpr ⟨t,mem_free.mpr ⟨a,b⟩,rfl,rfl,rfl⟩)
  · intro i ρ G m
    rcases List.mem_append.mp m with m|m
    · obtain ⟨_,x,e,rfl⟩ := block_right.mp m
      have q : i < (tag odd D').length := by
        rw [f₂,← f₁]; exact (List.getElem?_eq_some_iff.mp e).1
      obtain ⟨z,a,b⟩ := fold_get' F e (List.getElem?_eq_getElem q)
      exact ⟨z,a,(Under.add b).1⟩
    · obtain ⟨_,x,e,rfl⟩ := block_right.mp m
      have q : i < (tag even D).length := by
        rw [f₁,← f₂]; exact (List.getElem?_eq_some_iff.mp e).1
      obtain ⟨z,a,b⟩ := fold_get' F (List.getElem?_eq_getElem q) e
      exact ⟨z,a,(Under.add b).2⟩
  · intro i x e
    obtain ⟨a,b,h₁,h₂,o⟩ := fold_get F e
    exact .add o (.one (List.mem_append_left _ (block_right.mpr ⟨rfl,a,h₁,rfl⟩)))
      (.one (List.mem_append_right _ (block_right.mpr ⟨rfl,b,h₂,rfl⟩)))

end PWS.LKStar.Units.Structural.Program.Check
