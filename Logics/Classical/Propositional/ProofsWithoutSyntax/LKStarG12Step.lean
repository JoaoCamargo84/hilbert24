import ProofsWithoutSyntax.LKStarG12Fire

/-!
# b4 · One step of a sweep

Whatever the strategy chooses, the result of a sweep of the program is drawn by a result of the sweep of
the rows. The calls on the premises are assumed to have this property.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Program.Check

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar (Path Token Graph)
open PWS.LKStar.Units (Formula Seq)
open PWS.LKStar.Units.Structural.Compound (Cell Rows Slot Cut Safe ctx live Sound ctx_app ctx_cons
  AddCell Sweep forest Calculate run_correct par_ty)
open PWS.LKStar.Units.Structural.Wide (rank rank_pos)
open PWS.LKStar.Units.Structural.Derivation (Figure Drawn Named)
open PWS.LKStar.Units.Structural.Perm (Val andVal)

variable {p q r g g' G : Sheet} {l l' f D D' : Rows} {z₀ x y s : Slot} {R : Cut} {w I J : List ℕ}
  {j : ℕ} {go : Job → Option Sheet} {σ : Strategy}

/-- The calls of the program for a sweep give results of the sweep of the rows. -/
def SweepSpec (go : Job → Option Sheet) : Prop := ∀ (p r g : Sheet) (l f₁ f₂ : Rows) (z₀ : Slot) (w : List ℕ)
  (n : ℕ), Draws p l → Draws r (f₁ ++ z₀ :: f₂) → Sound l → Sound (f₁ ++ z₀ :: f₂) →
  (∃ A B, z₀.ty.dual = .conj A B) → rank z₀.ty ≤ n + 1 →
  (∀ k ∈ w, k < l.length → (row l k).ty = z₀.ty.dual) →
  go (.sweep p w r f₁.length) = some g → Swept (Compound.run forest n) z₀ (f₁ ++ f₂) l w g

lemma marksIn_type {A : Formula} (h : ∀ k ∈ w, k < l.length → (row l k).ty = A) (low : ∀ i ∈ I, i < l.length) :
    ∀ k ∈ marksIn w I, k < (I.map (row l)).length → (row (I.map (row l)) k).ty = A := by
  intro k m q
  have q : k < I.length := by simpa using q
  have a : row (I.map (row l)) k = row l I[k] := row_of (by simp [q])
  rw [a]
  exact h _ ((mem_marksIn q).mp m) (low _ (List.getElem_mem q))

lemma marksIn_head {A : Formula} (h : ∀ k ∈ w, k < l.length → (row l k).ty = A) (low : ∀ i ∈ I, i < l.length) :
    ∀ k ∈ (marksIn w I).map (·+1), k < (x :: I.map (row l)).length → (row (x :: I.map (row l)) k).ty = A := by
  intro k m q
  obtain ⟨k,o,rfl⟩ := List.mem_map.mp m
  exact marksIn_type h low k o (by simpa using q)

theorem split_step (cs : CutSpec go) (ss : SweepSpec go) {n N : ℕ} {f₁ f₂ : Rows} {z : ℕ} {a A B : List ℕ}
    (d : Draws p l) (dr : Draws r (f₁ ++ z₀ :: f₂)) (so : Sound l) (sr : Sound (f₁ ++ z₀ :: f₂))
    (pos : ∃ A B, z₀.ty.dual = .conj A B) (rk : rank z₀.ty ≤ n + 1)
    (hw : ∀ k ∈ w, k < l.length → (row l k).ty = z₀.ty.dual)
    (op : p.opening = none) (sp : splits p z a = true)
    (eA : A = (List.range (p.openRoot z).seq.length).filter fun k => a.contains k && k != z)
    (eB : B = (List.range (p.openRoot z).seq.length).filter fun k => !a.contains k && k != z+1)
    (h : splitStep σ N go p w r f₁.length z A B = some G) :
    Swept (Compound.run forest n) z₀ (f₁ ++ f₂) l w G := by
  obtain ⟨x,y,hz,⟨dA,sA⟩,⟨dB,sB⟩,pm⟩ := tensor_parts d so op sp eA eB
  have hf : ctx (f₁ ++ f₂) = r.seq.eraseIdx f₁.length := by
    rw [← dr.seq,ctx_app,ctx_app,ctx_cons,List.eraseIdx_append_of_length_le (by simp [ctx])]
    simp [ctx]
  have c₀ : Around (Compound.run forest n) z₀ (f₁ ++ f₂) := ⟨(run_correct n).1,sr.perm List.perm_middle⟩
  have nd : (z :: (A.map (before z) ++ B.map (before z))).Nodup := pm.nodup_iff.mpr List.nodup_range
  obtain ⟨-,nd'⟩ := List.nodup_cons.mp nd
  obtain ⟨nA,nB,-⟩ := List.nodup_append.mp nd'
  have lowA : ∀ i ∈ A.map (before z), i < l.length := fun i m =>
    List.mem_range.mp (pm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_append_left _ m)))
  have lowB : ∀ i ∈ B.map (before z), i < l.length := fun i m =>
    List.mem_range.mp (pm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_append_right _ m)))
  unfold splitStep at h
  obtain ⟨g₁,h₁,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨g₂,h₂,h⟩ := Option.bind_eq_some_iff.mp h
  have S₁ := ss _ _ _ _ _ _ _ _ n dA dr sA sr pos rk (marksIn_head hw lowA) h₁
  have S₂ := ss _ _ _ _ _ _ _ _ n dB dr sB sr pos rk (marksIn_head hw lowB) h₂
  obtain ⟨x',Q,D,S₁⟩ := swept_head nA S₁
  obtain ⟨y',Q',D',S₂⟩ := swept_head nB S₂
  split_ifs at h with mz o
  · have mz := List.contains_iff_mem.mp mz
    have tz : (andVal x y).1 = z₀.ty.dual := by
      have := hw z mz (List.getElem?_eq_some_iff.mp hz).1
      rwa [row_of hz] at this
    exact fire_spec cs c₀ rk dr sr rfl rfl hf d.seq hz tz pm mz S₁ S₂ true h
  · have mz := List.contains_iff_mem.mp mz
    have tz : (andVal x y).1 = z₀.ty.dual := by
      have := hw z mz (List.getElem?_eq_some_iff.mp hz).1
      rwa [row_of hz] at this
    exact fire_spec cs c₀ rk dr sr rfl rfl hf d.seq hz tz pm mz S₁ S₂ false h
  · have nz : z ∉ w := fun m => mz (List.contains_iff_mem.mpr m)
    exact tensor_join c₀ hf d.seq hz pm nz S₁ S₂ h

theorem sweep_step (cs : CutSpec go) (ss : SweepSpec go) {n N : ℕ} {f₁ f₂ : Rows}
    (d : Draws p l) (dr : Draws r (f₁ ++ z₀ :: f₂)) (so : Sound l) (sr : Sound (f₁ ++ z₀ :: f₂))
    (pos : ∃ A B, z₀.ty.dual = .conj A B) (rk : rank z₀.ty ≤ n + 1)
    (hw : ∀ k ∈ w, k < l.length → (row l k).ty = z₀.ty.dual)
    (h : sweepStep σ N go p w r f₁.length = some G) :
    Swept (Compound.run forest n) z₀ (f₁ ++ f₂) l w G := by
  have hf : ctx (f₁ ++ f₂) = r.seq.eraseIdx f₁.length := by
    rw [← dr.seq,ctx_app,ctx_app,ctx_cons,List.eraseIdx_append_of_length_le (by simp [ctx])]
    simp [ctx]
  have c₀ : Around (Compound.run forest n) z₀ (f₁ ++ f₂) := ⟨(run_correct n).1,sr.perm List.perm_middle⟩
  have lp : p.seq.length = l.length := by rw [← d.seq]; simp [ctx]
  unfold sweepStep at h
  split_ifs at h with e
  · obtain rfl : w = [] := List.isEmpty_iff.mp e
    obtain rfl := Option.some.inj h
    exact swept_quiet d so hf
  cases op : p.opening with
  | some t =>
    obtain ⟨z,or,q⟩ := t
    rw [op] at h
    obtain ⟨g,h₁,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨l₁,s,l₂,x,y,rfl,rfl,dq,sq,o⟩ := opened d so op
    refine swept_opening c₀ pos hf d.seq hw o dq.seq.symm ?_
    refine ss _ _ _ _ _ _ _ _ n dq dr sq sr pos rk (fun k m q => ?_) h₁
    obtain ⟨m₁,m₂⟩ := List.mem_filter.mp m
    have m₂ := List.contains_iff_mem.mp m₂
    obtain ⟨rx,ry,rs,rk'⟩ := row_two (x:=x) (y:=y) (s:=s) (l₁:=l₁) (l₂:=l₂)
    have up : (l₁ ++ x :: y :: l₂).length = (l₁ ++ s :: l₂).length + 1 := by simp; omega
    have lo : l₁.length < (l₁ ++ s :: l₂).length := by simp
    have two : before l₁.length k = l₁.length → x.ty = z₀.ty.dual ∧ y.ty = z₀.ty.dual := by
      intro e
      rw [e] at m₂
      have t := hw _ m₂ lo
      rw [rs] at t
      rcases o with ⟨_,rfl⟩|⟨_,a,_,_⟩
      · obtain ⟨A,B,e⟩ := pos
        rw [e,par_ty] at t; cases t
      · obtain ⟨a₁,a₂⟩ := a.types
        exact ⟨by rw [← t,a₂],by rw [← t,a₂,a₁]⟩
    by_cases k₁ : k = l₁.length
    · rw [k₁,rx]; exact (two (by rw [k₁]; simp [before])).1
    by_cases k₂ : k = l₁.length + 1
    · rw [k₂,ry]; exact (two (by rw [k₂]; simp [before])).2
    have ne : before l₁.length k ≠ l₁.length := fun e => (before_cases e).elim k₁ k₂
    have lt : before l₁.length k < (l₁ ++ s :: l₂).length := by unfold before; split_ifs <;> omega
    have := rk' _ ne lt
    rw [lift_before k₁ k₂] at this
    rw [this]; exact hw _ m₂ lt
  | none =>
    rw [op] at h
    cases e₁ : σ.step p w with
    | none => rw [e₁] at h; cases h
    | some ch =>
      rw [e₁] at h
      cases ch with
      | tensor z a =>
        change (if splits p z a then _ else _) = _ at h
        split_ifs at h with sp
        exact split_step cs ss d dr so sr pos rk hw op sp rfl rfl h
      | mix a =>
        change (if p.closed a && _ && _ then _ else _) = _ at h
        split_ifs at h with sp
        simp only [Bool.and_eq_true,List.any_eq_true] at sp
        obtain ⟨⟨cl,u,hu,ua⟩,v,hv,va⟩ := sp
        have ua := List.contains_iff_mem.mp ua
        have va : p.root v ∉ a := fun m => by
          have := List.contains_iff_mem.mpr m
          rw [this] at va; cases va
        obtain ⟨⟨dA,sA⟩,⟨dB,sB⟩,pm⟩ := mix_parts d so cl ⟨u,hu,ua⟩ ⟨v,hv,va⟩ rfl rfl
        obtain ⟨g₁,h₁,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨g₂,h₂,rfl⟩ := Option.map_eq_some_iff.mp h
        rw [lp] at h₁ h₂
        have nd := pm.nodup_iff.mpr List.nodup_range
        obtain ⟨nA,nB,-⟩ := List.nodup_append.mp nd
        have S₁ := ss _ _ _ _ _ _ _ _ n dA dr sA sr pos rk (marksIn_type hw fun i m =>
          List.mem_range.mp (List.mem_filter.mp m).1) h₁
        have S₂ := ss _ _ _ _ _ _ _ _ n dB dr sB sr pos rk (marksIn_type hw fun i m =>
          List.mem_range.mp (List.mem_filter.mp m).1) h₂
        obtain ⟨Q,D,S₁⟩ := swept_on nA S₁
        obtain ⟨Q',D',S₂⟩ := swept_on nB S₂
        have := mix_join c₀ hf d.seq pm S₁ S₂
        rw [← lp] at this
        exact this

end PWS.LKStar.Units.Structural.Program.Check
