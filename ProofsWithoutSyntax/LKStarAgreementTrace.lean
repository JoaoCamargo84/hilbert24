import ProofsWithoutSyntax.LKStarHughesInherit

/-!
# Tracing the links of a run

Every end outside the cuts of a later state stands for an end of the first state at the same
leaf. Edges and links outside the cuts go back to edges and links.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Perm (Addr ASeq)
open Linking

variable {S T U : State} {c d : Addr}

/-- The other end of the link. -/
def mate {κ : Type} (u : Token κ) : Token κ := (u.1,!u.2)

namespace State

/-- The end u lies outside the pending cuts. -/
def Out (S : State) (u : Token S.X.ι) : Prop := (S.X.loc u).1 ∉ S.cuts

lemma out_rest {u : Token S.X.ι} : S.Out u ↔ S.rest (S.X.loc u).1 ≠ none := by
  have := (S.X.leaf u).live
  unfold Out rest
  split_ifs with h <;> simp [h,this]

end State

open State

/-- g takes ends of T to the ends of S for which they stand. -/
structure Trace (S T : State) (g : Token T.X.ι → Token S.X.ι) : Prop where
  loc : ∀ {u}, T.Out u → S.X.loc (g u) = T.X.loc u
  out : ∀ {u}, T.Out u → S.Out (g u)
  adj : ∀ {u v}, T.Out u → T.X.C.Adj u v → S.X.C.Adj (g u) (g v)
  mate : ∀ {u}, T.Out u → S.Out (mate (g u)) → T.Out (mate u) ∧ g (mate u) = mate (g u)

lemma Trace.trans {f g} (h : Trace S T f) (k : Trace T U g) : Trace S U (f ∘ g) where
  loc := fun o => (h.loc (k.out o)).trans (k.loc o)
  out := fun o => h.out (k.out o)
  adj := fun o e => h.adj (k.out o) (k.adj o e)
  mate := fun {u} o e => by
    obtain ⟨a,b⟩ := h.mate (k.out o) e
    obtain ⟨x,y⟩ := k.mate o a
    exact ⟨x,(congrArg f y).trans b⟩

/-- One step, with cut root c if it is a reduction. The other end of a link stays where it is
unless it lies at c. -/
structure Move (S T : State) (c : Addr) (g : Token T.X.ι → Token S.X.ι) : Prop where
  loc : ∀ {u}, T.Out u → S.X.loc (g u) = T.X.loc u
  out : ∀ {u}, T.Out u → S.Out (g u)
  adj : ∀ {u v}, T.Out u → T.X.C.Adj u v → S.X.C.Adj (g u) (g v)
  mate : ∀ {u}, (S.X.loc (mate (g u))).1 ≠ c → g (mate u) = mate (g u) ∧
    T.X.loc (mate u) = S.X.loc (mate (g u))
  cuts : ∀ {z}, z ≠ c → S.Γ z ≠ none → (z ∈ T.cuts ↔ z ∈ S.cuts) ∧ T.Γ z = S.Γ z

lemma Move.trace {g} (h : Move S T c g) (m : c ∈ S.cuts) : Trace S T g where
  loc := h.loc
  out := h.out
  adj := h.adj
  mate := fun {u} _ e => by
    have n : (S.X.loc (Hughes.mate (g u))).1 ≠ c := fun x => e (x ▸ m)
    obtain ⟨a,b⟩ := h.mate n
    refine ⟨fun x => e ?_,a⟩
    rw [b] at x
    exact (h.cuts n (S.X.leaf _).live).1.mp x

/-- The links of a compound step, with the projection to which each belongs. -/
lemma compound_move (ok : S.Ok) (m : c ∈ S.cuts) {A₀ A₁ : Formula} {μ : Type}
    {ψ : μ → S.X.ι × Option Bool} (out : T.Γ = split S.Γ c A₀ A₁)
    (cuts : T.cuts = insert (0 :: c) (insert (1 :: c) (S.cuts.erase c)))
    (sh : T.X.Shows ((S.X.table.compound c).pick ψ)) :
    ∃ e : T.X.ι → μ, Move S T c (fun u => ((ψ (e u.1)).1,u.2)) ∧
      (∀ u, T.X.loc u = move c (S.X.loc ((ψ (e u.1)).1,u.2))) ∧
        ∀ {u v}, T.Out u → T.X.C.Adj u v → (ψ (e u.1)).2 = (ψ (e v.1)).2 := by
  obtain ⟨e,adj,loc⟩ := sh
  have place (u : Token T.X.ι) : T.X.loc u = move c (S.X.loc ((ψ (e.symm u.1)).1,u.2)) := by
    have := loc (e.symm u.1,u.2)
    simp only [Equiv.apply_symm_apply] at this
    exact this
  have fr := ok.fresh m
  have low {z} (h : S.Γ z ≠ none) : z ≠ 0 :: c := fun e => h (e ▸ fr.low)
  have high {z} (h : S.Γ z ≠ none) : z ≠ 1 :: c := fun e => h (e ▸ fr.high)
  -- ends outside the cuts do not move
  have stay {u : Token T.X.ι} (o : T.Out u) : (S.X.loc ((ψ (e.symm u.1)).1,u.2)).1 ≠ c := by
    intro h
    refine o ?_
    have gone : T.Γ c = none := (congrFun out c).trans split_self
    have lv := (T.X.leaf u).live
    have k : (move c (S.X.loc ((ψ (e.symm u.1)).1,u.2))).1 = c ∨
        (move c (S.X.loc ((ψ (e.symm u.1)).1,u.2))).1 = 0 :: c ∨
          (move c (S.X.loc ((ψ (e.symm u.1)).1,u.2))).1 = 1 :: c := by
      unfold move
      rw [ite_eq_left h]
      split
      · next b _ _ => cases b <;> simp
      · exact .inl h
    rw [← place] at k
    rcases k with k|k|k
    · exact (lv ((congrArg T.Γ k).trans gone)).elim
    · rw [cuts,k]; simp
    · rw [cuts,k]; simp
  have loc' {u : Token T.X.ι} (o : T.Out u) :
      S.X.loc ((ψ (e.symm u.1)).1,u.2) = T.X.loc u := by rw [place,move_off (stay o)]
  have both {z} (n : z ≠ c) (l : S.Γ z ≠ none) : z ∈ T.cuts ↔ z ∈ S.cuts := by
    rw [cuts]
    simp [low l,high l,n]
  have out' {u : Token T.X.ι} (o : T.Out u) : S.Out ((ψ (e.symm u.1)).1,u.2) := fun h =>
    o (by rw [← loc' o]; exact (both (stay o) (S.X.leaf _).live).mpr h)
  have edge {u v : Token T.X.ι} (o : T.Out u) (r : T.X.C.Adj u v) :
      (ψ (e.symm u.1)).2 = (ψ (e.symm v.1)).2 ∧
        S.X.C.Adj ((ψ (e.symm u.1)).1,u.2) ((ψ (e.symm v.1)).1,v.2) := by
    have k := (adj (e.symm u.1,u.2) (e.symm v.1,v.2)).mp (by
      simp only [Equiv.apply_symm_apply]; exact r)
    change (if (ψ (e.symm u.1)).2 = (ψ (e.symm v.1)).2 then _ else decide _) = true at k
    split at k
    · next same => exact ⟨same,of_decide_eq_true k⟩
    · obtain ⟨-,k⟩ := of_decide_eq_true k
      refine (o ?_).elim
      change (move c (S.X.loc ((ψ (e.symm u.1)).1,u.2))).1 = 0 :: c ∨
        (move c (S.X.loc ((ψ (e.symm u.1)).1,u.2))).1 = 1 :: c at k
      rw [← place] at k
      rw [cuts]
      rcases k with k|k <;> simp [k]
  refine ⟨e.symm,⟨loc',out',fun o r => (edge o r).2,fun {u} n => ⟨rfl,?_⟩,fun {z} n l =>
    ⟨both n l,?_⟩⟩,place,fun o r => (edge o r).1⟩
  · exact (place (mate u)).trans (move_off n)
  · rw [out,split_off n ⟨low l,high l⟩]

lemma literal_move {μ : Type} {ψ : μ → S.X.ι ⊕ S.X.ι × S.X.ι} {t : Bool}
    (part : ∀ m, S.X.table.Slot c t (ψ m)) (out : T.Γ = Function.update S.Γ c none)
    (cuts : T.cuts = S.cuts.erase c) (sh : T.X.Shows ((S.X.table.literal c).pick ψ)) :
    ∃ g, Move S T c g := by
  obtain ⟨e,adj,loc⟩ := sh
  have place (w : Token S.X.ι ⊕ S.X.ι × Token S.X.ι) :
      Sum.elim S.X.table.loc (fun q => S.X.table.loc q.2) w = S.X.loc (old w) := by
    rcases w with w|w <;> rfl
  let g (u : Token T.X.ι) := old (S.X.table.source c (ψ (e.symm u.1),u.2))
  have loc' (u : Token T.X.ι) : S.X.loc (g u) = T.X.loc u := by
    have := loc (e.symm u.1,u.2)
    simp only [Equiv.apply_symm_apply] at this
    exact ((this.trans (place _))).symm
  have away (u : Token T.X.ι) : (T.X.loc u).1 ≠ c := fun h => (T.X.leaf u).live
    ((congrArg T.Γ h).trans (by rw [out,Function.update_self]))
  have both {z} (n : z ≠ c) : z ∈ T.cuts ↔ z ∈ S.cuts := by rw [cuts]; simp [n]
  refine ⟨g,fun _ => loc' _,fun {u} o h => o ?_,fun {u v} _ r => ?_,fun {u} n => ?_,
    fun n _ => ⟨both n,by rw [out,Function.update_of_ne n]⟩⟩
  · rw [← loc']
    exact (both (by rw [loc']; exact away u)).mpr h
  · have k := (adj (e.symm u.1,u.2) (e.symm v.1,v.2)).mp (by
      simp only [Equiv.apply_symm_apply]; exact r)
    exact of_decide_eq_true (sheet_old k)
  · have key : g (mate u) = mate (g u) := by
      have p := part (e.symm u.1)
      change old (S.X.table.source c (ψ (e.symm u.1),!u.2)) =
        mate (old (S.X.table.source c (ψ (e.symm u.1),u.2)))
      change (S.X.loc (mate (old (S.X.table.source c (ψ (e.symm u.1),u.2))))).1 ≠ c at n
      revert p n
      generalize ψ (e.symm u.1) = q
      generalize u.2 = b
      intro p n
      rcases q with k|⟨k,l⟩
      · rfl
      · obtain ⟨x,y,z⟩ := p
        have src (b) : old (S.X.table.source c (.inr (k,l),b)) =
            if (S.X.loc (l,b)).1 = c then (k,b) else (l,b) := by
          change old (if (S.X.loc (l,b)).1 = c then _ else _) = _
          split_ifs <;> rfl
        rw [src] at n ⊢
        rw [src]
        by_cases h : (S.X.loc (l,b)).1 = c
        · rw [ite_eq_left h] at n
          refine (n ?_).elim
          obtain rfl : t = !b := by
            by_contra d
            obtain rfl : t = b := by cases t <;> cases b <;> simp_all
            exact z h
          exact x
        · rw [ite_eq_right h] at n ⊢
          exact ite_eq_right n
    exact ⟨key,(loc' _).symm.trans (congrArg _ key)⟩

lemma collect_move (r : Collects S T) : ∃ g, Move S T c g ∧
    (∀ u, g (mate u) = mate (g u) ∧ T.X.loc (mate u) = S.X.loc (mate (g u))) ∧
      T.Γ = S.Γ ∧ T.cuts = S.cuts := by
  obtain ⟨Θ,K,Y⟩ := T
  obtain ⟨out,cuts,_,_,iso⟩ := r
  cases out
  obtain rfl : K = S.cuts := cuts
  obtain ⟨f,a,b⟩ := iso.symm
  have all (u : Token Y.ι) : S.X.loc ((f u.1).val,u.2) = Y.loc u := b u
  exact ⟨fun u => ((f u.1).val,u.2),⟨fun _ => all _,fun {u} o => by
    change (S.X.loc _).1 ∉ _; rw [all]; exact o,fun {u v} _ r => (a u v).mp r,
      fun {u} _ => ⟨rfl,(all _).symm⟩,fun _ _ => ⟨Iff.rfl,rfl⟩⟩,fun u => ⟨rfl,(all _).symm⟩,rfl,rfl⟩

end PWS.LKStar.Hughes
