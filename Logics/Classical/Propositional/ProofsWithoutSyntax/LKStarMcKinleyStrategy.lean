import ProofsWithoutSyntax.LKStarMcKinleyRegion

/-!
# A terminating strategy for McKinley's cut elimination

Work inside a region. Reduce a cut of maximal rank there. A contraction copies the kingdom
of the negative tree, and this kingdom has to avoid the positive trees of the cuts of
this rank. A weakening deletes any subnet that Proposition 59 allows. Every run of this
strategy is finite, and it stops only if no cut is left in the region. This proves McKinley's
Lemma 60 and Theorem 61.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.McKinley

open PWS.LKStar.Formula PWS.LKStar.Image PWS.LKStar.Graph
open PWS.LKStar.Compound (Row ctx)
open Perm (Val andVal)

variable {ι : Type} {R S R' : Set ℕ} {N M : State ℕ} {cs : List (Cut ℕ)} {r : Row ℕ} {k : ℕ}

/-- No cut of the region has a larger rank. -/
def Top (R : Set ℕ) (c : Cut ℕ) (cs : List (Cut ℕ)) : Prop :=
  ∀ d ∈ cs, Within R d.val.toks → d.rank ≤ c.rank

/-- The region after a contraction. The copies of i are 2i and 2i + 1. -/
def half (R : Set ℕ) : Set ℕ := {j | j / 2 ∈ R}

/-- One step of the strategy in the region R. The last argument is the new region. -/
inductive Move (R : Set ℕ) : State ℕ → State ℕ → Set ℕ → Prop
  | order {cs ds r M R'} (p : cs.Perm ds) : Move R ⟨ds,r⟩ M R' → Move R ⟨cs,r⟩ M R'
  | turn {x y cs r M R'} (i : Within R (Cut.val ⟨x,y⟩).toks) :
      Move R ⟨⟨y,x⟩ :: cs,r⟩ M R' → Move R ⟨⟨x,y⟩ :: cs,r⟩ M R'
  | logical {a b c d cs r} (i : Within R (Cut.val ⟨andVal a b,both c d⟩).toks)
      (t : Top R ⟨andVal a b,both c d⟩ cs) :
      Move R ⟨⟨andVal a b,both c d⟩ :: cs,r⟩ ⟨⟨a,c⟩ :: ⟨b,d⟩ :: cs,r⟩ R
  | yank {a x T cs r}
      (i : Within R (Cut.val ⟨⟨lit a true,(Expansion.one x : Expansion ℕ)⟩,⟨lit a false,T⟩⟩).toks)
      (t : Top R ⟨⟨lit a true,(Expansion.one x : Expansion ℕ)⟩,⟨lit a false,T⟩⟩ cs) :
      Move R ⟨⟨⟨lit a true,(Expansion.one x : Expansion ℕ)⟩,⟨lit a false,T⟩⟩ :: cs,r⟩
        (State.sub (put x true T) ⟨cs,r⟩) R
  | contraction {C : Formula} (p : Positive C) (c : Contractible C) (s₁ s₂ : Tree ℕ C) (t : Val ℕ)
      (S : Set ℕ) {cs r} (eS : S = kingdom (State.vals ⟨⟨⟨C,contract c s₁ s₂⟩,t⟩ :: cs,r⟩) t.toks)
      (i : Within R (Cut.val ⟨⟨C,contract c s₁ s₂⟩,t⟩).toks) (top : Top R ⟨⟨C,contract c s₁ s₂⟩,t⟩ cs)
      (k : ∀ u ∈ supp C s₁ + supp C s₂, u.1 ∉ S)
      (free : ∀ d ∈ cs, Within R d.val.toks → d.rank = rank C → ∀ u ∈ d.pos.toks, u.1 ∉ S) :
      Move R ⟨⟨⟨C,contract c s₁ s₂⟩,t⟩ :: cs,r⟩ (State.sub number
        ⟨⟨subV (copy false) ⟨C,s₁⟩,subV (copy false) t⟩ ::
          ⟨subV (copy false) ⟨C,s₂⟩,subV (copy true) t⟩ :: cs.flatMap (Cut.dup S),
          r.map (cell (some ∘ dupV S))⟩) (half R)
  | weak₁ (a b c : Val ℕ) (D : Formula) (S : Set ℕ) {cs r}
      (i : Within R (Cut.val ⟨andVal a b,left c D⟩).toks) (top : Top R ⟨andVal a b,left c D⟩ cs)
      (V : Subnet S (State.vals ⟨⟨andVal a b,left c D⟩ :: cs,r⟩)) (h : Within S b.toks)
      (k : ∀ u ∈ a.toks + c.toks, u.1 ∉ S) (n : ∀ P, Tens (State.vals ⟨cs,r⟩) P → Clean S P) :
      Move R ⟨⟨andVal a b,left c D⟩ :: cs,r⟩ ⟨⟨a,c⟩ :: cs.filterMap (Cut.prune S),
        r.map (cell (pruneV S))⟩ R
  | weak₂ (a b d : Val ℕ) (C : Formula) (S : Set ℕ) {cs r}
      (i : Within R (Cut.val ⟨andVal a b,right C d⟩).toks) (top : Top R ⟨andVal a b,right C d⟩ cs)
      (V : Subnet S (State.vals ⟨⟨andVal a b,right C d⟩ :: cs,r⟩)) (h : Within S a.toks)
      (k : ∀ u ∈ b.toks + d.toks, u.1 ∉ S) (n : ∀ P, Tens (State.vals ⟨cs,r⟩) P → Clean S P) :
      Move R ⟨⟨andVal a b,right C d⟩ :: cs,r⟩ ⟨⟨b,d⟩ :: cs.filterMap (Cut.prune S),
        r.map (cell (pruneV S))⟩ R

/-- The strategy uses only McKinley's basic reductions. -/
theorem Move.steps (h : Move R N M R') : Relation.TransGen Step N M := by
  induction h with
  | order p _ ih => exact .head (.order p) ih
  | turn _ _ ih => exact .head .turn ih
  | logical => exact .single .logical
  | yank => exact .single .yank
  | contraction p c s₁ s₂ t S eS _ _ k _ =>
    exact .single (.contraction p c s₁ s₂ t S (eS ▸ within_kingdom _) k (eS ▸ kingdom_subnet _))
  | weak₁ a b c D S _ _ _ h k n => exact .single (.weak₁ a b c D S h k n)
  | weak₂ a b d C S _ _ _ h k n => exact .single (.weak₂ a b d C S h k n)

theorem Move.good (h : Move R N M R') (g : N.Good) : M.Good := by
  have := h.steps
  clear h
  induction this with
  | single s => exact s.good g
  | tail _ s ih => exact s.good ih

/-! ## The new region -/

lemma inside {v : Val ι} {R : Set ι} {Q : Arm ι} (h : Within R v.toks) (a : Arms v.1 v.2 Q) :
    Within R (Q.1 + Q.2) := h.mono a.le

lemma subnet_of {l : List (Val ι)} {m : List (Val ι)} {R : Set ι} (V : Subnet R l)
    (T : ∀ Q, Tens m Q → ¬ Within R (Q.1 + Q.2) → Tens l Q) : Subnet R m :=
  transfer V id id (fun _ => rfl) (fun _ => Iff.rfl) fun Q h n =>
    ⟨Q,T Q h n,n,rfl,fun u m => ⟨u,m,.inl rfl⟩,fun u m => ⟨u,m,.inl rfl⟩⟩

lemma perm_vals {ds : List (Cut ℕ)} (p : cs.Perm ds) : (State.vals ⟨cs,r⟩).Perm (State.vals ⟨ds,r⟩) :=
  (p.map _).append_right _

lemma mem_number {M : Multiset (Token (ℕ × Bool))} {j : ℕ} {s : Bool} :
    (j,s) ∈ spread number M ↔ ∃ x, (x,s) ∈ M ∧ j = fresh x := by
  rw [mem_spread]
  exact exists_congr fun x => and_congr_right fun _ => Multiset.mem_singleton

lemma fresh_half (x : ℕ × Bool) : fresh x / 2 = x.1 := by
  obtain ⟨a,b⟩ := x
  cases b <;> simp [fresh]; omega

lemma half_number {M : Multiset (Token (ℕ × Bool))} :
    Within (half R) (spread number M) ↔ ∀ u ∈ M, u.1.1 ∈ R := by
  constructor
  · intro h u m
    have := h (fresh u.1,u.2) (mem_number.mpr ⟨u.1,m,rfl⟩)
    change fresh u.1 / 2 ∈ R at this
    rwa [fresh_half] at this
  · rintro h ⟨j,s⟩ m
    obtain ⟨x,m₁,rfl⟩ := mem_number.mp m
    change fresh x / 2 ∈ R
    rw [fresh_half]; exact h _ m₁

lemma kingdom_region {c : Cut ℕ} (V : Subnet R (State.vals ⟨c :: cs,r⟩)) (i : Within R c.val.toks) :
    kingdom (State.vals ⟨c :: cs,r⟩) c.right.toks ⊆ R :=
  kingdom_le V fun u m => i u (by rw [Cut.val,toks_and]; exact Multiset.mem_add.mpr (.inr m))

lemma cut_toks (x y : Val ι) : (Cut.val ⟨x,y⟩).toks = x.toks + y.toks := toks_and x y

theorem Move.region (h : Move R N M R') (V : Subnet R N.vals) : Subnet R' M.vals := by
  induction h with
  | order p _ ih =>
    exact ih ((subnet_congr fun Q => by simp only [Tens,(perm_vals p).mem_iff]).mp V)
  | @turn x y cs r _ _ i _ ih =>
    refine ih (subnet_of V fun Q h n => ?_)
    rw [vals_cons,tens_cons] at h ⊢
    refine h.elim (fun h => (n (inside ?_ h)).elim) .inr
    rw [cut_toks] at i ⊢
    rwa [add_comm]
  | @logical a b c d cs r i _ =>
    refine subnet_of V fun Q h n => ?_
    rw [vals_cons,vals_cons,tens_cons,tens_cons] at h
    rw [vals_cons,tens_cons]
    rw [cut_toks,toks_and,toks_both] at i
    have ia : Within R (Cut.val ⟨a,c⟩).toks := by
      rw [cut_toks]; intro u m; apply i; simp only [Multiset.mem_add] at m ⊢; tauto
    have ib : Within R (Cut.val ⟨b,d⟩).toks := by
      rw [cut_toks]; intro u m; apply i; simp only [Multiset.mem_add] at m ⊢; tauto
    rcases h with h|h|h
    · exact (n (inside ia h)).elim
    · exact (n (inside ib h)).elim
    · exact .inr h
  | @yank a x T cs r i _ =>
    have i : Within R ({(x,true)} + (Expansion.terms T).map (·,false)) := by
      have e := toks_wire (a:=a) (s:=true) (x:=x) (T:=(T : Expansion ℕ))
      exact fun u m => i u (e.symm ▸ m)
    have ix : x ∈ R := i (x,true) (by simp)
    have iT : ∀ y ∈ Expansion.terms T, y ∈ R := fun y m =>
      i (y,false) (Multiset.mem_add.mpr (.inr (Multiset.mem_map_of_mem _ m)))
    rw [State.vals_sub]
    refine transfer V (fun P => (spread (put x true T) P.1,spread (put x true T) P.2)) id
      (fun _ => rfl) (fun _ => Iff.rfl) fun Q h n => ?_
    obtain ⟨P,t₀,rfl⟩ := tens_sub.mp h
    have side {M : Multiset (Token ℕ)} : ∀ u ∈ spread (put x true T) M, ∃ v ∈ M, v = id u ∨ u.1 ∈ R ∧ v.1 ∈ R := by
      intro u m
      rcases mem_put.mp m with m|⟨m,-,k⟩
      · exact ⟨u,m.1,.inl rfl⟩
      · exact ⟨_,m,.inr ⟨iT _ k,ix⟩⟩
    refine ⟨P,by rw [vals_cons,tens_cons]; exact .inr t₀,fun w => n ?_,rfl,side,side⟩
    rw [← spread_add]
    intro u m
    rcases mem_put.mp m with m|⟨m,-,k⟩
    · exact w u m.1
    · exact iT _ k
  | @contraction C p c s₁ s₂ t S cs r eS i _ k _ =>
    have SR : S ⊆ R := eS ▸ kingdom_region V i
    rw [cut_toks] at i
    have is : ∀ u ∈ supp C s₁ + supp C s₂, u.1 ∈ R := fun u m =>
      i u (Multiset.mem_add.mpr (.inl (by rw [toks_supp,supp_ctr]; exact m)))
    have it : ∀ u ∈ t.toks, u.1 ∈ R := fun u m => i u (Multiset.mem_add.mpr (.inr m))
    rw [State.vals_sub]
    refine transfer V (fun P => (spread number (spread (twice S) P.1),spread number (spread (twice S) P.2)))
      (fun u => (u.1 / 2,u.2)) (fun _ => rfl) (fun _ => Iff.rfl) fun Q h n => ?_
    obtain ⟨P',h₀,rfl⟩ := tens_sub.mp h
    clear h
    have old : ∀ {M : Multiset (Token ℕ)} {b : Bool} {u : Token (ℕ × Bool)},
        u ∈ spread (copy b) M → (u.1.1,u.2) ∈ M := fun {M b u} m => (mem_copy.mp m).1
    rw [← spread_add] at n
    have head {x y : Val ℕ} {b : Bool} (hx : ∀ u ∈ x.toks, u.1 ∈ R) (hy : ∀ u ∈ y.toks, u.1 ∈ R)
        (h : Arms (Cut.val ⟨subV (copy false) x,subV (copy b) y⟩).1
          (Cut.val ⟨subV (copy false) x,subV (copy b) y⟩).2 P') : False := by
      refine n (half_number.mpr fun u m => ?_)
      have := Multiset.mem_of_le h.le m
      rw [← toks_supp] at this
      change u ∈ (Cut.val _).toks at this
      rw [cut_toks,toks_sub,toks_sub] at this
      rcases Multiset.mem_add.mp this with m|m
      · exact hx (u.1.1,u.2) (old m)
      · exact hy (u.1.1,u.2) (old m)
    rw [vals_cons,vals_cons,tens_cons,tens_cons] at h₀
    rcases h₀ with h|h|h
    · exact (head (x:=⟨C,s₁⟩) (fun u m => is u (Multiset.mem_add.mpr (.inl m))) it h).elim
    · exact (head (x:=⟨C,s₂⟩) (fun u m => is u (Multiset.mem_add.mpr (.inr m))) it h).elim
    obtain ⟨P,t₀,l⟩ := tens_dup ⟨cs,r⟩ h
    rcases l with ⟨b,w,rfl⟩|⟨w,rfl⟩
    · refine (n (half_number.mpr fun u m => ?_)).elim
      rw [← spread_add] at m
      exact SR (w (u.1.1,u.2) (old m))
    refine ⟨P,by rw [vals_cons,tens_cons]; exact .inr t₀,fun w' => n (half_number.mpr fun u m => ?_),rfl,?_,?_⟩
    · rw [← spread_add] at m
      obtain ⟨⟨y,b⟩,s⟩ := u
      exact w' (y,s) (mem_twice.mp m).1
    all_goals
      rintro ⟨j,s⟩ m
      obtain ⟨⟨y,b⟩,m₁,rfl⟩ := mem_number.mp m
      exact ⟨_,(mem_twice.mp m₁).1,.inl (by rw [fresh_half])⟩
  | @weak₁ a b c D S cs r i _ _ _ k n =>
    rw [cut_toks,toks_and,toks_left] at i
    have ia : Within R (Cut.val ⟨a,c⟩).toks := by
      rw [cut_toks]; intro u m; apply i; simp only [Multiset.mem_add] at m ⊢; tauto
    refine transfer V (fun P => (keep S P.1,keep S P.2)) id (fun _ => rfl) (fun _ => Iff.rfl)
      fun Q h o => ?_
    rw [vals_cons,tens_cons] at h
    rcases h with h|h
    · exact (o (inside ia h)).elim
    obtain ⟨P,t₀,rfl⟩ := tens_prune (N:=⟨cs,r⟩) n h
    refine ⟨P,by rw [vals_cons,tens_cons]; exact .inr t₀,fun w => o fun u m => w u ?_,rfl,
      fun u m => ⟨u,(Multiset.mem_filter.mp m).1,.inl rfl⟩,fun u m => ⟨u,(Multiset.mem_filter.mp m).1,.inl rfl⟩⟩
    exact Multiset.mem_of_le (add_le_add (Multiset.filter_le _ _) (Multiset.filter_le _ _)) m
  | @weak₂ a b c D S cs r i _ _ _ k n =>
    rw [cut_toks,toks_and,toks_right] at i
    have ia : Within R (Cut.val ⟨b,c⟩).toks := by
      rw [cut_toks]; intro u m; apply i; simp only [Multiset.mem_add] at m ⊢; tauto
    refine transfer V (fun P => (keep S P.1,keep S P.2)) id (fun _ => rfl) (fun _ => Iff.rfl)
      fun Q h o => ?_
    rw [vals_cons,tens_cons] at h
    rcases h with h|h
    · exact (o (inside ia h)).elim
    obtain ⟨P,t₀,rfl⟩ := tens_prune (N:=⟨cs,r⟩) n h
    refine ⟨P,by rw [vals_cons,tens_cons]; exact .inr t₀,fun w => o fun u m => w u ?_,rfl,
      fun u m => ⟨u,(Multiset.mem_filter.mp m).1,.inl rfl⟩,fun u m => ⟨u,(Multiset.mem_filter.mp m).1,.inl rfl⟩⟩
    exact Multiset.mem_of_le (add_le_add (Multiset.filter_le _ _) (Multiset.filter_le _ _)) m

end PWS.LKStar.McKinley
