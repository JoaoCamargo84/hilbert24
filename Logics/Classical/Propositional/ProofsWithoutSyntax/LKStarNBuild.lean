import ProofsWithoutSyntax.LKStarNTrace
noncomputable section
open scoped Classical
namespace PWS.LKStar.Weak.Full
open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Graph

variable {ι κ : Type} {t p q : FPT} {Γ : ASeq} {x y z : Addr} {A B F : Formula} {r : URule}


/-! ## Attaching the canonical rule trace to each root of a drawing -/

variable {τ : FPT} {f : τ.Wire → ι} {j : t.Wire → ι} {g h : Graph ι}
    {d dl dr : Trail ι}

lemma Traced.pushFork {b : Bool} {e : Intro ι}
    (l : Traced τ f d A g) (r : Traced τ f d B h)
    (cl : g.Closed) (cr : h.Closed) (s : ∀ u, u ∈ g.support → u ∉ h.support)
    (k : Introduces τ f e b (parentFm b A B) (Graph.fork b g h)) :
    Traced τ f (e.push d) (parentFm b A B) (Graph.fork b g h) := by
  have eq (u) (m : u ∈ g.support ∨ u ∈ h.support) : e.push d u = e :: d u := by
    have n : u ∈ endsAt (lax e.tree e.lab) e.root := by
      rw [endsAt_of_some k.drawing, support_fork]
      exact Multiset.mem_add.mpr m
    simp only [Intro.push, n, ↓reduceIte]
  exact .fork l r cl cr s k (fun _ m => eq _ (.inl m)) (fun _ m => eq _ (.inr m))

lemma Traced.pushSide (m : Traced τ f d A g) (h : FGood t) (i : Function.Injective j)
    (a : lax t j z = some g) (n : z ≠ x) :
    Traced τ f ((Intro.mk t j x).push d) A g := by
  apply m.congr
  intro u b
  have dis := (distinct_lax h.1 i).disj z x n
  rw [endsAt_of_some a] at dis
  exact ite_eq_right (Multiset.disjoint_left.mp dis b)

lemma Traced.branchL {β : Type} {k : p.Wire ⊕ β → ι} (l : Traced τ f dl A g)
    (i : Function.Injective k) (hp : FGood p) (a : lax p (k ∘ Sum.inl) z = some g) :
    Traced τ f (branches k dl dr) A g :=
  l.congr fun _ b => ite_eq_left (rangeAt hp (i.comp Sum.inl_injective) a b)

lemma Traced.branchR {α : Type} {k : α ⊕ q.Wire → ι} (r : Traced τ f dr A g)
    (i : Function.Injective k) (hq : FGood q) (a : lax q (k ∘ Sum.inr) z = some g) :
    Traced τ f (branches k dl dr) A g := by
  apply r.congr
  intro u b
  obtain ⟨w,hw⟩ := rangeAt hq (i.comp Sum.inr_injective) a b
  have nn : u.1 ∉ Set.range (k ∘ Sum.inl) := by
    rintro ⟨w',hw'⟩
    cases i (hw'.trans hw.symm)
  exact ite_eq_right nn

private lemma traceSum {k : p.Wire ⊕ q.Wire → ι}
    (i : Function.Injective k) (hp : FGood p) (hq : FGood q)
    (l : ∀ {A g}, p.concl z = some A → lax p (k ∘ Sum.inl) z = some g → Traced τ f dl A g)
    (r : ∀ {A g}, q.concl z = some A → lax q (k ∘ Sum.inr) z = some g → Traced τ f dr A g)
    (hz : (p.concl z).or (q.concl z) = some A)
    (hg : (lax p (k ∘ Sum.inl) z).or (lax q (k ∘ Sum.inr) z) = some g) :
    Traced τ f (branches k dl dr) A g := by
  cases ep : p.concl z with
  | some B =>
    rw [ep,Option.some_or] at hz
    obtain ⟨g₀, e₀⟩ := Option.ne_none_iff_exists'.mp
      (mt (lax_none (f := k ∘ Sum.inl) hp.1).mp (by rw [ep]; simp))
    rw [e₀,Option.some_or] at hg
    cases hz
    cases hg
    exact (l ep e₀).branchL i hp e₀
  | none =>
    rw [ep,Option.none_or] at hz
    rw [(lax_none (f := k ∘ Sum.inl) hp.1).mpr ep,Option.none_or] at hg
    exact (r hz hg).branchR i hq hg


private theorem traceAux (t : FPT) : ∀ {j : t.Wire → ι}, FGood t → t.Atomic →
    Function.Injective j → Nested τ f t j → ∀ {z A g}, t.concl z = some A →
    lax t j z = some g → Traced τ f (trail t j) A g := by
  induction t with
  | ax p q n =>
    intro j h _ _ _ z A g hz hg
    simp only [FPT.concl, lax, axOp] at hz hg
    split_ifs at hz hg <;> (cases hz; cases hg; exact .point rfl)
  | ident => intro j _ a; exact a.elim
  | star => intro j _ _ _ _ z A g hz hg; cases hg
  | mark x t ih =>
    intro j h ha i n z A g hz hg
    exact ih h.mark ha i (n.trans ⟨.mark x .hole,rfl,rfl⟩) hz hg
  | wk x B t ih =>
    intro j h ha i n z A g hz hg
    by_cases e : z = x
    · subst z
      simp only [lax, addRoot, ite_true] at hg
      cases hg
      exact .empty
    have hg' : lax t j z = some g := by simpa [lax, addRoot, e] using hg
    have hz' : t.concl z = some A := by simpa [FPT.concl, addRoot, e] using hz
    exact ih h.wk ha i (n.trans ⟨.wk x B .hole,rfl,rfl⟩) hz' hg'
  | mix p q ip iq =>
    intro j h ha i n z A g hz hg
    have np : Nested τ f p (j ∘ Sum.inl) := n.trans ⟨.mixL .hole q,rfl,rfl⟩
    have nq : Nested τ f q (j ∘ Sum.inr) := n.trans ⟨.mixR p .hole,rfl,rfl⟩
    exact traceSum (k := j) i h.mix.1 h.mix.2
      (ip h.mix.1 ha.1 (i.comp Sum.inl_injective) np)
      (iq h.mix.2 ha.2 (i.comp Sum.inr_injective) nq) hz hg
  | un r x t ih =>
    intro j h ha i n z A g hz hg
    have ht := h.un
    have nt : Nested τ f t j := n.trans ⟨.un r x .hole,rfl,rfl⟩
    by_cases e : z = x
    · subst x
      have hg₀ := hg
      have hz₀ := hz
      simp only [lax, unOp, ite_true] at hg
      simp only [FPT.concl, unOp, ite_true] at hz
      cases r with
      | or₀ B =>
        obtain ⟨g₀, e₀, rfl⟩ := Option.map_eq_some_iff.mp hg
        obtain ⟨A₀, a₀, rfl⟩ := Option.map_eq_some_iff.mp hz
        exact Traced.pushFork (e := ⟨.un (.or₀ B) z t, j, z⟩) (b := false) (B := B)
          (ih ht ha i nt a₀ e₀) .empty (closedAt ht i e₀) (by simp [Graph.Closed, Graph.empty])
          (by simp [Graph.empty, Graph.support]) ⟨n, ⟨.or₀ B,t,by simp,rfl⟩, hz₀, hg₀⟩
      | or₁ B =>
        obtain ⟨g₀, e₀, rfl⟩ := Option.map_eq_some_iff.mp hg
        obtain ⟨A₀, a₀, rfl⟩ := Option.map_eq_some_iff.mp hz
        exact Traced.pushFork (e := ⟨.un (.or₁ B) z t, j, z⟩) (b := false) (A := B)
          .empty (ih ht ha i nt a₀ e₀) (by simp [Graph.Closed, Graph.empty]) (closedAt ht i e₀)
          (by simp [Graph.empty, Graph.support]) ⟨n, ⟨.or₁ B,t,by simp,rfl⟩, hz₀, hg₀⟩
      | or₂ =>
        simp only [URule.graph] at hg
        simp only [URule.fseq] at hz
        split at hg
        next g₀ g₁ e₀ e₁ =>
          cases hg
          split at hz
          next A₀ B₀ a₀ b₀ =>
            cases hz
            exact Traced.pushFork (e := ⟨.un .or₂ z t,j,z⟩) (b := false)
              (ih ht ha i nt a₀ e₀) (ih ht ha i nt b₀ e₁)
              (closedAt ht i e₀) (closedAt ht i e₁)
              (fun _ m => sepAt ht i (by simp) e₀ e₁ m)
              ⟨n,⟨.or₂,t,by simp,rfl⟩,hz₀,hg₀⟩
          next => cases hz
        next => cases hg
      | ctr =>
        simp only [URule.graph] at hg
        obtain ⟨A₀, a₂, a₃⟩ := fctr_seq_ne_none h.1.2.1
        have hA : A = A₀ := by
          simp only [URule.fseq, a₂, a₃, ite_true] at hz
          exact (Option.some.inj hz).symm
        subst A
        split at hg
        next g₀ g₁ e₀ e₁ =>
          cases hg
          exact .merge (ih ht ha i nt a₂ e₀) (ih ht ha i nt a₃ e₁)
            (closedAt ht i e₀) (closedAt ht i e₁) (fun _ m => sepAt ht i (by simp) e₀ e₁ m)
        next => cases hg
    by_cases m : z ∈ r.digits.map (· :: x)
    · simp [lax,unOp,e,m] at hg
    have hg' : lax t j z = some g := by simpa [lax,unOp,e,m] using hg
    have hz' : t.concl z = some A := by simpa [FPT.concl,unOp,e,m] using hz
    have a := ih ht ha i nt hz' hg'
    simp only [trail]
    split
    · exact a
    · exact a.pushSide h i hg e
  | and x p q ip iq =>
    intro j h ha i n z A g hz hg
    have hp := h.and.1
    have hq := h.and.2
    have fl := i.comp (Sum.inl_injective (α := p.Wire) (β := q.Wire))
    have fr := i.comp (Sum.inr_injective (α := p.Wire) (β := q.Wire))
    have np : Nested τ f p (j ∘ Sum.inl) := n.trans ⟨.andL x .hole q,rfl,rfl⟩
    have nq : Nested τ f q (j ∘ Sum.inr) := n.trans ⟨.andR x p .hole,rfl,rfl⟩
    have hg₀ := hg
    by_cases e : z = x
    · subst x
      have hz₀ := hz
      simp only [lax, andOp, ite_true, andV] at hg
      simp only [FPT.concl, andOp, ite_true, andSeq, andV] at hz
      split at hg
      next g₀ g₁ e₀ e₁ =>
        cases hg
        split at hz
        next A₀ B₀ a₀ b₀ =>
          cases hz
          have sep : ∀ u, u ∈ g₀.support → u ∉ g₁.support := by
            intro u m₀ m₁
            obtain ⟨w₀, h₀⟩ := rangeAt hp fl e₀ m₀
            obtain ⟨w₁, h₁⟩ := rangeAt hq fr e₁ m₁
            cases i (h₀.trans h₁.symm)
          exact Traced.pushFork (e := ⟨.and z p q,j,z⟩) (b := true)
            ((ip hp ha.1 fl np a₀ e₀).branchL (k := j) i hp e₀)
            ((iq hq ha.2 fr nq b₀ e₁).branchR (k := j) i hq e₁)
            (closedAt hp fl e₀) (closedAt hq fr e₁) sep ⟨n,⟨p,q,rfl⟩,hz₀,hg₀⟩
        next => cases hz
      next => cases hg
    by_cases e0 : z = 0 :: x
    · simp [lax, andOp, e0] at hg
    by_cases e1 : z = 1 :: x
    · simp [lax, andOp, e1] at hg
    simp only [lax, andOp, e, e0, e1, ite_false] at hg
    simp only [FPT.concl, andOp, e, e0, e1, ite_false] at hz
    exact (traceSum (k := j) i hp hq (ip hp ha.1 fl np) (iq hq ha.2 fr nq) hz hg).pushSide
      h i hg₀ e

/-- The recorded trace is the one computed by recursion on this proof. -/
theorem traced (h : FGood t) (ha : t.Atomic) (i : Function.Injective j)
    (hz : t.concl z = some A) (hg : lax t j z = some g) : Traced t j (trail t j) A g :=
  traceAux t h ha i .refl hz hg

end PWS.LKStar.Weak.Full
