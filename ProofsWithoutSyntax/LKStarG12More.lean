import ProofsWithoutSyntax.LKStarG12Sound

/-!
# b4 · More steps

A result of the program stays the same if more steps are allowed. The removal of vertices without skew
lifts ends after as many rounds as there are vertices.
-/

namespace PWS.LKStar.Units.Structural.Program.Check

open PWS.LKStar.Units (Formula)

variable {σ : Strategy} {go go' : Job → Option Sheet} {g G p l r : Sheet} {n n' N N' i j z : ℕ}
  {w A B K U V : List ℕ} {J : Job}

/-- Every result of `a` is a result of `b`. -/
def Grows (a b : Option Sheet) : Prop := ∀ g, a = some g → b = some g

lemma Grows.refl (a : Option Sheet) : Grows a a := fun _ h => h

lemma Grows.bind {a b : Option Sheet} {f f' : Sheet → Option Sheet} (h : Grows a b) (k : ∀ g, Grows (f g) (f' g)) :
    Grows (a.bind f) (b.bind f') := fun g e => by
  obtain ⟨x,hx,e⟩ := Option.bind_eq_some_iff.mp e
  exact Option.bind_eq_some_iff.mpr ⟨x,h _ hx,k _ _ e⟩

lemma Grows.map {a b : Option Sheet} (f : Sheet → Sheet) (h : Grows a b) : Grows (a.map f) (b.map f) := fun g e => by
  obtain ⟨x,hx,e⟩ := Option.map_eq_some_iff.mp e
  exact Option.map_eq_some_iff.mpr ⟨x,h _ hx,e⟩

lemma Grows.ite {c : Prop} [Decidable c] {a a' b b' : Option Sheet} (h : Grows a b) (k : Grows a' b') :
    Grows (if c then a else a') (if c then b else b') := by split_ifs <;> assumption

lemma settle_next (n : ℕ) (g : Sheet) : Grows (Sheet.settle n g) (Sheet.settle (n+1) g) := by
  induction n generalizing g with
  | zero => intro _ h; cases h
  | succ n ih =>
    change Grows (if _ then _ else _) (if _ then _ else _)
    exact .ite (ih _) (.refl _)

lemma settle_more (e : n ≤ n') (g : Sheet) : Grows (Sheet.settle n g) (Sheet.settle n' g) := by
  induction e with
  | refl => exact .refl _
  | step _ ih => exact fun x h => settle_next _ _ _ (ih x h)

lemma settle_total (n : ℕ) (g : Sheet) (h : g.vs.length < n) : ∃ g', Sheet.settle n g = some g' := by
  induction n generalizing g with
  | zero => omega
  | succ n ih =>
    unfold Sheet.settle
    split_ifs with c
    · refine ih _ (Nat.lt_of_lt_of_le ?_ (Nat.lt_succ_iff.mp h))
      obtain ⟨u,m,q⟩ := List.any_eq_true.mp c
      exact List.length_filter_lt_length_iff_exists.mpr ⟨u,m,by simp [q]⟩
    · exact ⟨_,rfl⟩

theorem cutStep_more (h : ∀ J, Grows (go J) (go' J)) : Grows (cutStep σ go l i r j) (cutStep σ go' l i r j) := by
  unfold cutStep
  cases l.seq[i]? with
  | none => exact .refl _
  | some A =>
    cases A with
    | lit | top | bot => exact .refl _
    | conj => exact .ite (.refl _) (h _)
    | disj => exact .ite (.refl _) (.map _ (h _))

lemma fire_more (h : ∀ J, Grows (go J) (go' J)) (s : List Formula) (t : Sheet) :
    Grows (fire go s K r j i l U t V) (fire go' s K r j i l U t V) :=
  .bind (h _) fun _ => .map _ (h _)

lemma splitStep_more (h : ∀ J, Grows (go J) (go' J)) (e : N ≤ N') :
    Grows (splitStep σ N go p w r j z A B) (splitStep σ N' go' p w r j z A B) := by
  unfold splitStep
  exact .bind (h _) fun _ => .bind (h _) fun _ =>
    .ite (.ite (fire_more h _ _) (fire_more h _ _)) (settle_more e _)

theorem sweepStep_more (h : ∀ J, Grows (go J) (go' J)) (e : N ≤ N') :
    Grows (sweepStep σ N go p w r j) (sweepStep σ N' go' p w r j) := by
  unfold sweepStep
  refine .ite (.refl _) ?_
  cases p.opening with
  | some t => exact .map _ (h _)
  | none =>
    cases σ.step p w with
    | none => exact .refl _
    | some c =>
      cases c with
      | tensor z a => exact .ite (splitStep_more h e) (.refl _)
      | mix a => exact .ite (.bind (h _) fun _ => .map _ (h _)) (.refl _)

lemma run_step (σ : Strategy) (n : ℕ) (J : Job) : Grows (run σ n J) (run σ (n+1) J) := by
  induction n generalizing J with
  | zero => intro _ h; cases h
  | succ n ih =>
    cases J with
    | cut => exact cutStep_more ih
    | sweep => exact sweepStep_more ih (Nat.le_succ n)

/-- More steps do not change a result. -/
theorem run_more (σ : Strategy) (e : n ≤ n') (J : Job) : Grows (run σ n J) (run σ n' J) := by
  induction e with
  | refl => exact .refl _
  | step _ ih => exact fun x h => run_step _ _ _ _ (ih x h)

end PWS.LKStar.Units.Structural.Program.Check
