import ProofsWithoutSyntax.LKStarNStep

/-! # Theorem N_DE foundations, part 3: contexts act by positions (fact B5)

`G5_OBSTRUCTION.md` §9, fact B5 (compositionality). The drawing of `C[p]` is a
fixed operation `C.act` applied to the drawing of `p` (`lax_plug`). The
operation depends only on the context and on the labels of its side premises.

It acts by positions alone. Suppose a token map `φ` keeps the sign, root and
path of every token of one drawing, and keeps their edges. Then `φ` does the
same between the two drawings that the context builds around them
(`act_mor`). In Lemma N2 this transfers a clique of `C[l(θ)]` to `C[r(θ)]`.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Full

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Graph

variable {ι κ : Type} {p q : FPT} {x : Addr} {r : URule} {W : Set ι} {φ : ι → κ}

/-! ## The operation of a context -/

/-- The wires of the side premises of a context. -/
def Context.Side : Context → Type
  | .hole => Empty
  | .wk _ _ C | .un _ _ C | .mark _ C => C.Side
  | .andL _ C q | .mixL C q => C.Side ⊕ q.Wire
  | .andR _ q C | .mixR q C => q.Wire ⊕ C.Side

/-- The drawing a context builds around the drawing of its hole. -/
def Context.act : (C : Context) → (C.Side → ι) → Drawing ι → Drawing ι
  | .hole, _, N => N
  | .wk x _ C, g, N => addRoot x .empty (C.act g N)
  | .un r x C, g, N => unOp r x (r.graph x (C.act g N)) (C.act g N)
  | .mark _ C, g, N => C.act g N
  | .andL x C q, g, N =>
    andOp x (andV (fork true) x (C.act (g ∘ Sum.inl) N) (lax q (g ∘ Sum.inr)))
      (C.act (g ∘ Sum.inl) N) (lax q (g ∘ Sum.inr))
  | .andR x q C, g, N =>
    andOp x (andV (fork true) x (lax q (g ∘ Sum.inl)) (C.act (g ∘ Sum.inr) N))
      (lax q (g ∘ Sum.inl)) (C.act (g ∘ Sum.inr) N)
  | .mixL C q, g, N => mixOp (C.act (g ∘ Sum.inl) N) (lax q (g ∘ Sum.inr))
  | .mixR q C, g, N => mixOp (lax q (g ∘ Sum.inl)) (C.act (g ∘ Sum.inr) N)

/-- The labels of the hole inside a labelling of `C[p]`. -/
def Context.holeLab {p : FPT} : (C : Context) → ((C.plug p).Wire → ι) → p.Wire → ι
  | .hole, f => f
  | .wk _ _ C, f | .un _ _ C, f | .mark _ C, f => C.holeLab f
  | .andL _ C _, f | .mixL C _, f => C.holeLab (f ∘ Sum.inl)
  | .andR _ _ C, f | .mixR _ C, f => C.holeLab (f ∘ Sum.inr)

/-- The labels of the side premises inside a labelling of `C[p]`. -/
def Context.sideLab {p : FPT} : (C : Context) → ((C.plug p).Wire → ι) → C.Side → ι
  | .hole, _ => Empty.elim
  | .wk _ _ C, f | .un _ _ C, f | .mark _ C, f => C.sideLab f
  | .andL _ C _, f | .mixL C _, f => Sum.elim (C.sideLab (f ∘ Sum.inl)) (f ∘ Sum.inr)
  | .andR _ _ C, f | .mixR _ C, f => Sum.elim (f ∘ Sum.inl) (C.sideLab (f ∘ Sum.inr))

/-- **B5, compositionality.** The drawing of `C[p]` is the context's operation on
the drawing of `p`. -/
theorem lax_plug (C : Context) (p : FPT) (f : (C.plug p).Wire → ι) :
    lax (C.plug p) f = C.act (C.sideLab f) (lax p (C.holeLab f)) := by
  induction C with
  | hole => rfl
  | wk x A C ih => exact congrArg (addRoot x .empty) (ih f)
  | un r x C ih => exact congrArg (fun M => unOp r x (r.graph x M) M) (ih f)
  | mark x C ih => exact ih f
  | andL x C q ih =>
    exact congrArg (fun M => andOp x (andV (fork true) x M (lax q (f ∘ Sum.inr))) M
      (lax q (f ∘ Sum.inr))) (ih (f ∘ Sum.inl))
  | andR x q C ih =>
    exact congrArg (fun M => andOp x (andV (fork true) x (lax q (f ∘ Sum.inl)) M)
      (lax q (f ∘ Sum.inl)) M) (ih (f ∘ Sum.inr))
  | mixL C q ih => exact congrArg (fun M => mixOp M (lax q (f ∘ Sum.inr))) (ih (f ∘ Sum.inl))
  | mixR q C ih => exact congrArg (fun M => mixOp (lax q (f ∘ Sum.inl)) M) (ih (f ∘ Sum.inr))

/-! ## Position-preserving token maps -/

/-- `φ` keeps the sign and path of every token of `g` whose wire lies in `W`, and
keeps the edges between such tokens. -/
def GMor (W : Set ι) (φ : ι → κ) (g : Graph ι) (h : Graph κ) : Prop :=
  (∀ (u : Token ι) (s : Path), (u, s) ∈ g.vertices → u.1 ∈ W →
    ((φ u.1, u.2), s) ∈ h.vertices) ∧
  (∀ (u v : Token ι), (u, v) ∈ g.edges → u.1 ∈ W → v.1 ∈ W →
    ((φ u.1, u.2), (φ v.1, v.2)) ∈ h.edges)

/-- The same at every root, and both drawings have the same roots. -/
def DMor (W : Set ι) (φ : ι → κ) (N : Drawing ι) (M : Drawing κ) : Prop :=
  ∀ z, (N z = none ∧ M z = none) ∨ ∃ g h, N z = some g ∧ M z = some h ∧ GMor W φ g h

lemma GMor.empty : GMor W φ (Graph.empty : Graph ι) Graph.empty :=
  ⟨fun _ _ m => by simp [Graph.empty] at m, fun _ _ m => by simp [Graph.empty] at m⟩

lemma GMor.rename (g : Graph ι) : GMor W φ g (g.rename φ) := by
  refine ⟨fun u s m _ => ?_, fun u v m _ _ => ?_⟩
  · exact Multiset.mem_map_of_mem _ m
  · exact Multiset.mem_map_of_mem _ m

lemma GMor.fork (b : Bool) {g g' : Graph ι} {h h' : Graph κ} (h₁ : GMor W φ g h)
    (h₂ : GMor W φ g' h') : GMor W φ (Graph.fork b g g') (Graph.fork b h h') := by
  refine ⟨fun u s m hu => ?_, fun u v m hu hv => ?_⟩
  · simp only [Graph.fork, Multiset.mem_add, Multiset.mem_map] at m
    rcases m with ⟨⟨a, c⟩, m, e⟩ | ⟨⟨a, c⟩, m, e⟩
    · simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact left_record.mpr (h₁.1 _ _ m hu)
    · simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact right_record.mpr (h₂.1 _ _ m hu)
  · simp only [Graph.fork, Multiset.mem_add] at m ⊢
    rcases m with (m | m) | m
    · exact .inl (.inl (h₁.2 _ _ m hu hv))
    · exact .inl (.inr (h₂.2 _ _ m hu hv))
    · right
      cases b
      · simp at m
      · simp only [ite_true] at m ⊢
        obtain ⟨k1, k2⟩ := Multiset.mem_product.mp m
        obtain ⟨⟨a, c⟩, v1, e1⟩ := Multiset.mem_map.mp k1
        obtain ⟨⟨a', c'⟩, v2, e2⟩ := Multiset.mem_map.mp k2
        simp only at e1 e2
        subst e1 e2
        exact Multiset.mem_product.mpr ⟨Multiset.mem_map.mpr ⟨_, h₁.1 _ _ v1 hu, rfl⟩,
          Multiset.mem_map.mpr ⟨_, h₂.1 _ _ v2 hv, rfl⟩⟩

lemma GMor.merge {g g' : Graph ι} {h h' : Graph κ} (h₁ : GMor W φ g h)
    (h₂ : GMor W φ g' h') : GMor W φ (Graph.merge g g') (Graph.merge h h') := by
  refine ⟨fun u s m hu => ?_, fun u v m hu hv => ?_⟩
  · simp only [Graph.merge, Multiset.mem_add] at m ⊢
    exact m.imp (fun m => h₁.1 _ _ m hu) (fun m => h₂.1 _ _ m hu)
  · simp only [Graph.merge, Multiset.mem_add] at m ⊢
    exact m.imp (fun m => h₁.2 _ _ m hu hv) (fun m => h₂.2 _ _ m hu hv)

/-- A side premise is relabelled by `φ` itself. -/
lemma dmor_lax (q : FPT) (g : q.Wire → ι) : DMor W φ (lax q g) (lax q (φ ∘ g)) := by
  intro z
  rw [lax_comp]
  cases e : lax q g z with
  | none => exact .inl ⟨rfl, rfl⟩
  | some G => exact .inr ⟨G, G.rename φ, rfl, rfl, GMor.rename G⟩

namespace DMor

variable {N L R : Drawing ι} {M L' R' : Drawing κ}

lemma addRoot (d : DMor W φ N M) (x : Addr) :
    DMor W φ (addRoot x .empty N) (addRoot x .empty M) := by
  intro z
  by_cases e : z = x
  · exact .inr ⟨_, _, by simp [Weak.addRoot, e], by simp [Weak.addRoot, e], GMor.empty⟩
  · simpa [Weak.addRoot, e] using d z

lemma un (d : DMor W φ N M) (r : URule) (x : Addr) :
    DMor W φ (unOp r x (r.graph x N) N) (unOp r x (r.graph x M) M) := by
  intro z
  by_cases e : z = x
  · subst z
    simp only [unOp, ite_true]
    cases r with
    | or₀ B =>
      rcases d (0::x) with ⟨a, b⟩ | ⟨g, h, a, b, m⟩
      · simp [URule.graph, a, b]
      · exact .inr ⟨_, _, by simp [URule.graph, a], by simp [URule.graph, b],
          m.fork false GMor.empty⟩
    | or₁ A =>
      rcases d (1::x) with ⟨a, b⟩ | ⟨g, h, a, b, m⟩
      · simp [URule.graph, a, b]
      · exact .inr ⟨_, _, by simp [URule.graph, a], by simp [URule.graph, b],
          GMor.empty.fork false m⟩
    | or₂ =>
      rcases d (0::x) with ⟨a, b⟩ | ⟨g, h, a, b, m⟩
      · simp [URule.graph, a, b]
      rcases d (1::x) with ⟨a', b'⟩ | ⟨g', h', a', b', m'⟩
      · simp [URule.graph, a, b, a', b']
      · exact .inr ⟨_, _, by simp [URule.graph, a, a'], by simp [URule.graph, b, b'],
          m.fork false m'⟩
    | ctr =>
      rcases d (2::x) with ⟨a, b⟩ | ⟨g, h, a, b, m⟩
      · simp [URule.graph, a, b]
      rcases d (3::x) with ⟨a', b'⟩ | ⟨g', h', a', b', m'⟩
      · simp [URule.graph, a, b, a', b']
      · exact .inr ⟨_, _, by simp [URule.graph, a, a'], by simp [URule.graph, b, b'],
          m.merge m'⟩
  · by_cases i : z ∈ r.digits.map (· :: x)
    · exact .inl ⟨by simp [unOp, e, i], by simp [unOp, e, i]⟩
    · simpa [unOp, e, i] using d z

lemma mix (dl : DMor W φ L L') (dr : DMor W φ R R') :
    DMor W φ (mixOp L R) (mixOp L' R') := by
  intro z
  simp only [mixOp]
  rcases dl z with ⟨a, b⟩ | ⟨g, h, a, b, m⟩
  · rw [a, b]; simpa using dr z
  · exact .inr ⟨g, h, by simp [a], by simp [b], m⟩

lemma and (dl : DMor W φ L L') (dr : DMor W φ R R') (x : Addr) :
    DMor W φ (andOp x (andV (fork true) x L R) L R)
      (andOp x (andV (fork true) x L' R') L' R') := by
  intro z
  by_cases e : z = x
  · subst z
    simp only [andOp, ite_true]
    rcases dl (0::x) with ⟨a, b⟩ | ⟨g, h, a, b, m⟩
    · simp [andV, a, b]
    rcases dr (1::x) with ⟨a', b'⟩ | ⟨g', h', a', b', m'⟩
    · simp [andV, a, b, a', b']
    · exact .inr ⟨_, _, by simp [andV, a, a'], by simp [andV, b, b'], m.fork true m'⟩
  by_cases e0 : z = 0 :: x
  · exact .inl ⟨by simp [andOp, e0], by simp [andOp, e0]⟩
  by_cases e1 : z = 1 :: x
  · exact .inl ⟨by simp [andOp, e1], by simp [andOp, e1]⟩
  have k := mix dl dr z
  simpa [andOp, mixOp, e0, e1, e] using k

end DMor

/-- **B5, action by positions.** A token map that keeps signs, roots, paths and edges
on the hole keeps them on the whole context, and relabels the side premises by
itself. -/
theorem act_mor (C : Context) (g : C.Side → ι) {N : Drawing ι} {M : Drawing κ}
    (d : DMor W φ N M) : DMor W φ (C.act g N) (C.act (φ ∘ g) M) := by
  induction C with
  | hole => exact d
  | wk x A C ih => exact (ih g).addRoot x
  | un r x C ih => exact (ih g).un r x
  | mark x C ih => exact ih g
  | andL x C q ih => exact (ih (g ∘ Sum.inl)).and (dmor_lax q (g ∘ Sum.inr)) x
  | andR x q C ih => exact (dmor_lax q (g ∘ Sum.inl)).and (ih (g ∘ Sum.inr)) x
  | mixL C q ih => exact (ih (g ∘ Sum.inl)).mix (dmor_lax q (g ∘ Sum.inr))
  | mixR q C ih => exact (dmor_lax q (g ∘ Sum.inl)).mix (ih (g ∘ Sum.inr))

/-- B5 for two plugged derivations: a position-preserving map between the drawings
of the holes is one between the drawings of `C[p]` and `C[q]`, when the side
premises are relabelled by the same map. -/
theorem plug_mor (C : Context) {f : (C.plug p).Wire → ι} {f' : (C.plug q).Wire → κ}
    (side : ∀ s, C.sideLab f' s = φ (C.sideLab f s))
    (d : DMor W φ (lax p (C.holeLab f)) (lax q (C.holeLab f'))) :
    DMor W φ (lax (C.plug p) f) (lax (C.plug q) f') := by
  rw [lax_plug, lax_plug]
  have e : C.sideLab f' = φ ∘ C.sideLab f := funext side
  rw [e]
  exact act_mor C _ d

end PWS.LKStar.Weak.Full
