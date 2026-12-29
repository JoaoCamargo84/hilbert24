import ProofsWithoutSyntax.LKStarG11Models
import ProofsWithoutSyntax.LKStarG12Erase

/-! # c3: how a scheme is seen to be needed

The criterion of G11-b with Mix allowed. A function of marked proofs that is invariant under the
rotations and under all schemes but those in `out` separates two proofs with the same
combinatorial proof. Then no part of the 40 schemes without `out` presents equality. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Need

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Weak.Marked PWS.LKStar.Weak.Marked.Free
open PWS.LKStar.Weak (addRoot Sole)
open PWS.LKStar.Syn hiding Frame Schema.Step
open PWS.LKStar.Syn.Need (Nm R sch In Closed instance_of plug_starFree respects_symm)
open PWS.LKStar.G12.Erase (Real name_of)

variable {p q t u : MPT} {x y z : Addr} {A B : Formula} {r : URule} {Γ : ASeq} {G : Formula → Prop}

lemma In.mixL (k : In G (MPT.mix p q).concl) : In G p.concl :=
  fun z A e => k z A (by simp [MPT.concl,mixOp,e])

lemma In.mixR (h : MGood (.mix p q)) (k : In G (MPT.mix p q).concl) : In G q.concl := by
  intro z A e
  have := (h.1.2.2 z).resolve_right (by simp [e])
  exact k z A (by simp [MPT.concl,mixOp,e,this])

/-- What the fixed moves and the schemes outside `out` have to preserve. -/
structure Invariant {α : Type} (F : MPT → α) (G : Formula → Prop) (out : Nm → Prop) : Prop where
  ctx : ∀ {p q : MPT} (C : Context), p.concl = q.concl → F p = F q → MGood (C.plug p) →
    F (C.plug p) = F (C.plug q)
  rule : ∀ {n : Nm} {p q : MPT}, Real n → ¬ out n → R n p q → MGood p → MGood q → In G p.concl →
    p.StarFree → q.StarFree → F p = F q
  rot : ∀ {p q : MPT}, Rotation p q → MGood p → MGood q → In G p.concl → p.StarFree →
    F p = F q

lemma plug_in (c : Closed G) {C : Context} (h : MGood (C.plug p)) (k : In G (C.plug p).concl) :
    In G p.concl := by
  induction C with
  | hole => exact k
  | wk _ _ _ i => exact i h.wk (k.wk h)
  | un _ _ _ i => exact i h.un (k.un c h)
  | mark _ _ i => exact i h.mark k
  | andL _ _ _ i => exact i h.and.1 (k.andL c h)
  | andR _ _ _ i => exact i h.and.2 (k.andR c h)
  | mixL _ _ i => exact i h.mix.1 (In.mixL k)
  | mixR _ _ i => exact i h.mix.2 (In.mixR h k)

/-- **The criterion.** -/
theorem needed_of {α : Type} {F : MPT → α} {out : Nm → Prop} (I : Invariant F G out)
    (c : Closed G) {a b : Weak.WPT} (ha : Weak.WProves a Γ) (hb : Weak.WProves b Γ) (g : In G Γ)
    (e : Weak.HubIso a b) (ne : F (embed a) ≠ F (embed b)) (𝓝 : List Schema)
    (sub : 𝓝 ⊆ linear) (no : ∀ n, out n → sch n ∉ 𝓝) : ¬ Presents 𝓝 := by
  intro P
  obtain ⟨hp,hq,k⟩ := (P Γ a b ha hb).mp e
  suffices ∀ a b : Subtype (Free.FreeVertex Γ), Relation.EqvGen
      (fun a b : Subtype (Free.FreeVertex Γ) => Edge 𝓝 a.val b.val) a b → F a.val = F b.val from
    ne (this _ _ k)
  intro a b k
  induction k with
  | refl => rfl
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j
  | rel a b m =>
    have ga := a.2.1.good
    have ia : In G a.val.concl := by rw [a.2.1.2.1]; exact g
    have sa : a.val.StarFree := a.2.2
    have sb : b.val.StarFree := b.2.2
    generalize a.val = s at *
    generalize b.val = t at *
    cases m with
    | @scheme _ _ T k m =>
      obtain ⟨C,l,r,m,rfl,rfl⟩ := m
      obtain ⟨V,θ,w,rfl,rfl,gl,gr,cc⟩ := m
      obtain ⟨n,o,rfl⟩ := name_of (sub k)
      exact I.ctx C cc (I.rule o (fun o => no n o k) (instance_of n V θ w) gl gr
        (plug_in c ga ia) (plug_starFree sa) (plug_starFree sb)) ga
    | @perm l r C m =>
      exact I.ctx C m.sound.2.2.concl.symm
        (I.rot m m.sound.1 m.good (plug_in c ga ia) (plug_starFree sa)) ga

/-- The verdict for one scheme. -/
theorem c3_of {α : Type} {F : MPT → α} {n : Nm} (I : Invariant F G (· = n))
    (c : Closed G) {a b : Weak.WPT} (ha : Weak.WProves a Γ) (hb : Weak.WProves b Γ) (g : In G Γ)
    (e : Weak.HubIso a b) (ne : F (embed a) ≠ F (embed b)) : Qc3 (sch n) :=
  needed_of I c ha hb g e ne _ List.erase_subset (by
    rintro _ rfl k
    have nd : linear.Nodup := by
      rw [Erase.linear_names]
      refine List.Nodup.map (fun _ _ e => Erase.sch_injective e) ?_
      exact (List.Nodup.of_map _ Erase.tags).of_cons.of_cons.of_cons
    exact (List.Nodup.mem_erase_iff nd).mp k |>.1 rfl)

/-! ## Compositional semantics -/

/-- One relation between states for each rule. -/
structure Sem (σ : Type) where
  ax : Addr → Addr → ℕ → σ → Prop
  un : URule → Addr → σ → σ → Prop
  and : Addr → σ → σ → σ → Prop
  wk : Addr → Formula → σ → σ → Prop
  mark : Addr → σ → σ → Prop
  mix : σ → σ → σ → Prop

variable {σ : Type} (M : Sem σ)

def Sem.eval : MPT → σ → Prop
  | .ax x y n => M.ax x y n
  | .star => fun _ => False
  | .mix p q => fun s => ∃ u v, Sem.eval p u ∧ Sem.eval q v ∧ M.mix u v s
  | .un r x p => fun s => ∃ u, Sem.eval p u ∧ M.un r x u s
  | .wk x A p => fun s => ∃ u, Sem.eval p u ∧ M.wk x A u s
  | .mark x p => fun s => ∃ u, Sem.eval p u ∧ M.mark x u s
  | .and x p q => fun s => ∃ u v, Sem.eval p u ∧ Sem.eval q v ∧ M.and x u v s

lemma Sem.ctx (C : Context) (e : M.eval p = M.eval q) :
    M.eval (C.plug p) = M.eval (C.plug q) := by
  induction C with
  | hole => exact e
  | _ => rename_i i; simp only [Context.plug,Sem.eval,i]

/-- An action of the permutations of addresses that commutes with the rules. -/
structure Sem.Equivariant (M : Sem σ) where
  act : (Addr ≃ Addr) → σ → σ
  symm : ∀ τ s, act τ (act τ.symm s) = s
  ax : ∀ τ x y n s, M.ax x y n s → M.ax (τ x) (τ y) n (act τ s)
  un : ∀ τ r x u s, (∀ d, τ (d::x) = d::τ x) → M.un r x u s → M.un r (τ x) (act τ u) (act τ s)
  and : ∀ τ x u v s, (∀ d, τ (d::x) = d::τ x) → M.and x u v s →
    M.and (τ x) (act τ u) (act τ v) (act τ s)
  wk : ∀ τ x A u s, M.wk x A u s → M.wk (τ x) A (act τ u) (act τ s)
  mark : ∀ τ x u s, M.mark x u s → M.mark (τ x) (act τ u) (act τ s)
  mix : ∀ τ u v s, M.mix u v s → M.mix (act τ u) (act τ v) (act τ s)

variable {M}

lemma Sem.Equivariant.forward (E : M.Equivariant) {τ : Addr ≃ Addr} (d : Respects τ p) {s : σ}
    (h : M.eval p s) : M.eval (p.readdress τ) (E.act τ s) := by
  induction p generalizing s with
  | ax => exact E.ax _ _ _ _ _ h
  | star => exact h
  | mix p q i j =>
    obtain ⟨u,v,h,h',k⟩ := h
    exact ⟨_,_,i (fun y a => d y (.inl a)) h,j (fun y a => d y (.inr a)) h',E.mix _ _ _ _ k⟩
  | un r x p i =>
    obtain ⟨u,h,k⟩ := h
    exact ⟨_,i (fun y a => d y (.inr a)) h,E.un _ _ _ _ _ (d x (.inl rfl)) k⟩
  | wk x A p i =>
    obtain ⟨u,h,k⟩ := h
    exact ⟨_,i (fun y a => d y a) h,E.wk _ _ _ _ _ k⟩
  | mark x p i =>
    obtain ⟨u,h,k⟩ := h
    exact ⟨_,i (fun y a => d y a) h,E.mark _ _ _ _ k⟩
  | and x p q i j =>
    obtain ⟨u,v,h,h',k⟩ := h
    exact ⟨_,_,i (fun y a => d y (.inr (.inl a))) h,j (fun y a => d y (.inr (.inr a))) h',
      E.and _ _ _ _ _ (d x (.inl rfl)) k⟩

lemma Sem.Equivariant.eval (E : M.Equivariant) {τ : Addr ≃ Addr} (d : Respects τ p) {s : σ} :
    M.eval (p.readdress τ) (E.act τ s) ↔ M.eval p s := by
  refine ⟨fun h => ?_,E.forward d⟩
  have a := E.forward (respects_symm d) h
  rw [readdress_twice] at a
  have i : p.readdress (τ.symm ∘ τ) = p := by
    clear h a d
    induction p <;> simp only [MPT.readdress, Function.comp_apply, Equiv.symm_apply_apply, *]
  rw [i] at a
  have k := E.symm τ.symm s
  rw [Equiv.symm_symm] at k
  rwa [k] at a

end PWS.LKStar.G12.Need
