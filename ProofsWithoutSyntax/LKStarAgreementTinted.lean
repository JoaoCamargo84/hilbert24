import ProofsWithoutSyntax.LKStarAgreementUnique

/-!
# Colours under McKinley's reductions

After its contraction Example 15 has only cuts whose two trees have matching colours. All later
steps keep the colours of the roots.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.McKinley.Tinted

open PWS.LKStar.Formula PWS.LKStar.Graph
open PWS.LKStar.Image hiding ends Rows hit blanks left right
open PWS.LKStar.Compound hiding Cut
open PWS.LKStar.McKinley.Colour (Ty Has HasS Of)
open PWS.LKStar.McKinley.Example15 (one tyIn tyL tyT tyD PP QP)
open Perm (Val andVal Addr ASeq NetAt)
open Compound.Cell

variable {ι κ : Type} {χ : ι → ℕ} {χ' : κ → ℕ} {A B : Formula} {τ σ : Ty} {S : Set ι}

/-- The leaves over q have one wire. -/
def Thin (χ : ι → ℕ) : (A : Formula) → Tree ι A → Prop
  | .lit _ _, t => (∀ i ∈ Expansion.terms t, χ i ≠ 2 ∧ χ i ≠ 3) ∨ (Expansion.terms t).card = 1
  | .conj A B, t => ∀ w ∈ Expansion.terms t, Thin χ A w.1 ∧ Thin χ B w.2
  | .disj A _, .left s => Thin χ A s
  | .disj _ B, .right s => Thin χ B s
  | .disj A B, .both s t => Thin χ A s ∧ Thin χ B t

lemma has_sub {f : Token ι → Expansion κ} (hf : ∀ u, ∀ j ∈ (f u).terms, χ' j = χ u.1) {t : Tree ι A}
    (h : Has χ A τ t) : Has χ' A τ (sub f A t) := by
  induction A generalizing τ with
  | lit a s =>
    cases τ <;> try exact h.elim
    intro j m
    obtain ⟨i,n,k⟩ := Multiset.mem_bind.mp m
    rw [hf _ j k]; exact h i n
  | conj A B i j =>
    cases τ <;> try exact h.elim
    intro w m
    obtain ⟨v,n,rfl⟩ := Multiset.mem_map.mp m
    obtain ⟨b,p,q⟩ := h v n
    exact ⟨b,i p,j q⟩
  | disj A B i j =>
    cases τ <;> cases t <;> try exact h.elim
    · exact i h
    · exact j h
    · exact ⟨i h.1,j h.2⟩

lemma thin_sub {f : Token ι → Expansion κ} (hf : ∀ u, ∀ j ∈ (f u).terms, χ' j = χ u.1)
    (h₁ : ∀ u, (χ u.1 = 2 ∨ χ u.1 = 3) → (f u).terms.card = 1) {t : Tree ι A}
    (h : Thin χ A t) : Thin χ' A (sub f A t) := by
  induction A with
  | lit a s =>
    by_cases k : ∀ i ∈ Expansion.terms t, χ i ≠ 2 ∧ χ i ≠ 3
    · left
      intro j m
      obtain ⟨i,n,l⟩ := Multiset.mem_bind.mp m
      rw [hf _ j l]; exact k i n
    · right
      obtain ⟨i,e⟩ := Multiset.card_eq_one.mp (h.resolve_left k)
      change (Multiset.bind _ _).card = 1
      rw [e,Multiset.singleton_bind]
      refine h₁ (i,s) ?_
      by_contra c
      rw [not_or] at c
      exact k fun j m => by rw [e] at m; exact Multiset.mem_singleton.mp m ▸ c
  | conj A B i j =>
    intro w m
    obtain ⟨v,n,rfl⟩ := Multiset.mem_map.mp m
    exact ⟨i (h v n).1,j (h v n).2⟩
  | disj A B i j =>
    cases t with
    | left => exact i h
    | right => exact j h
    | both => exact ⟨i h.1,j h.2⟩

lemma has_prune {t t' : Tree ι A} (h : Has χ A τ t) (e : prune S A t = some t') : Has χ A τ t' := by
  induction A generalizing τ with
  | lit a s =>
    cases τ <;> try exact h.elim
    intro i m
    have m : i ∈ (t' : Expansion ι).terms := m
    rw [some_terms e] at m
    exact h i (Multiset.mem_filter.mp m).1
  | conj A B i j =>
    cases τ <;> try exact h.elim
    intro w m
    have m : w ∈ (t' : Expansion (Tree ι A × Tree ι B)).terms := m
    rw [some_terms (t:=(t' : Expansion (Tree ι A × Tree ι B))) e] at m
    obtain ⟨v,n,q⟩ := (Multiset.mem_filterMap _ _).mp m
    obtain ⟨x,p,q⟩ := Option.bind_eq_some_iff.mp q
    obtain ⟨y,r,rfl⟩ := Option.map_eq_some_iff.mp q
    obtain ⟨b,c,d⟩ := h v n
    exact ⟨b,i c p,j d r⟩
  | disj A B i j =>
    cases τ <;> cases t <;> try exact h.elim
    · obtain ⟨x,p,rfl⟩ := Option.map_eq_some_iff.mp e; exact i h p
    · obtain ⟨x,p,rfl⟩ := Option.map_eq_some_iff.mp e; exact j h p
    · simp only [prune] at e
      split at e <;> cases e
      · rename_i p q; exact ⟨i h.1 p,j h.2 q⟩
      · rename_i p q; exact i h.1 p
      · rename_i p q; exact j h.2 q

lemma thin_prune {t t' : Tree ι A} (h : Thin χ A t) (e : prune S A t = some t') : Thin χ A t' := by
  induction A with
  | lit a s =>
    have T := some_terms (t:=(t' : Expansion ι)) e
    rcases h with h|h
    · left
      intro i m
      have m : i ∈ (t' : Expansion ι).terms := m
      rw [T] at m
      exact h i (Multiset.mem_filter.mp m).1
    · right
      refine one_le (t:=(t' : Expansion ι)) ?_
      rw [T]
      exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans h.le
  | conj A B i j =>
    intro w m
    have m : w ∈ (t' : Expansion (Tree ι A × Tree ι B)).terms := m
    rw [some_terms (t:=(t' : Expansion (Tree ι A × Tree ι B))) e] at m
    obtain ⟨v,n,q⟩ := (Multiset.mem_filterMap _ _).mp m
    obtain ⟨x,p,q⟩ := Option.bind_eq_some_iff.mp q
    obtain ⟨y,r,rfl⟩ := Option.map_eq_some_iff.mp q
    exact ⟨i (h v n).1 p,j (h v n).2 r⟩
  | disj A B i j =>
    cases t
    · obtain ⟨x,p,rfl⟩ := Option.map_eq_some_iff.mp e; exact i h p
    · obtain ⟨x,p,rfl⟩ := Option.map_eq_some_iff.mp e; exact j h p
    · simp only [prune] at e
      split at e <;> cases e
      · rename_i p q; exact ⟨i h.1 p,j h.2 q⟩
      · rename_i p q; exact i h.1 p
      · rename_i p q; exact j h.2 q

/-! ## Cuts -/

/-- The types of the two sides of a cut with one alternative. -/
inductive Match : Ty → Ty → Prop
  | lit (c : ℕ) : Match (one c) (one c)
  | tens {s₁ s₂ t₁ t₂ : Ty} : Match s₁ t₁ → Match s₂ t₂ →
      Match (.tens (fun _ => s₁) (fun _ => s₂)) (.fork t₁ t₂)
  | fork {s₁ s₂ t₁ t₂ : Ty} : Match s₁ t₁ → Match s₂ t₂ →
      Match (.fork s₁ s₂) (.tens (fun _ => t₁) (fun _ => t₂))

lemma Match.symm {τ σ : Ty} (h : Match τ σ) : Match σ τ := by
  induction h with
  | lit c => exact .lit c
  | tens _ _ i j => exact .fork i j
  | fork _ _ i j => exact .tens i j

/-- A coloured tree of a cut. -/
structure Tint (χ : ι → ℕ) (τ : Ty) (v : Val ι) : Prop where
  has : Has χ v.1 τ v.2
  thin : Thin χ v.1 v.2

def CutOK (χ : ι → ℕ) (c : Cut ι) : Prop :=
  ∃ τ σ, Match τ σ ∧ Tint χ τ c.left ∧ Tint χ σ c.right

/-- A coloured root. -/
def RootOK (χ : ι → ℕ) (x : Cell ι) : Prop :=
  (x.ty = lit 0 false ∧ HasS χ tyL x) ∨
  (x.ty = conj (lit 1 false) (lit 1 false) ∧ HasS χ tyT x ∧
    ∀ v, x = .hit v → Thin χ v.1 v.2 ∧ Slim True v.1 v.2) ∨
  (x.ty = conj PP QP ∧ HasS χ tyD x)

/-- The state after the contraction. -/
def Coloured (N : State ℕ) : Prop :=
  Settled N ∧ ∃ χ : ℕ → ℕ, (∀ c ∈ N.cuts, CutOK χ c) ∧ ∀ x ∈ N.roots, RootOK χ x

lemma Tint.sub {f : Token ι → Expansion κ} (hf : ∀ u, ∀ j ∈ (f u).terms, χ' j = χ u.1)
    (h₁ : ∀ u, (χ u.1 = 2 ∨ χ u.1 = 3) → (f u).terms.card = 1) {v : Val ι} (h : Tint χ τ v) :
    Tint χ' τ (subV f v) := ⟨has_sub hf h.has,thin_sub hf h₁ h.thin⟩

lemma Tint.prune {v w : Val ι} (h : Tint χ τ v) (e : pruneV S v = some w) : Tint χ τ w := by
  obtain ⟨t,p,rfl⟩ := Option.map_eq_some_iff.mp e
  exact ⟨has_prune h.has p,thin_prune h.thin p⟩

lemma has_cell {f : Val ι → Option (Val κ)} (ty : ∀ v w, f v = some w → w.1 = v.1)
    {x : Cell ι} (h : HasS χ τ x) (k : ∀ v w, x = .hit v → f v = some w → Has χ' w.1 τ w.2) :
    HasS χ' τ (cell f x) := by
  have o : (cell f x).ty = x.ty := by
    have := ctx_cell ty [x]
    exact (List.cons.inj this).1
  refine ⟨by rw [o]; exact h.shape,fun w e => ?_⟩
  cases x with
  | gap => cases e
  | hit v =>
    simp only [cell] at e
    cases g : f v with
    | none => rw [g] at e; cases e
    | some w' => rw [g] at e; cases e; exact k v _ rfl g

lemma RootOK.sub {f : Token ι → Expansion κ} (hf : ∀ u, ∀ j ∈ (f u).terms, χ' j = χ u.1)
    (h₁ : ∀ u, (χ u.1 = 2 ∨ χ u.1 = 3) → (f u).terms.card = 1) (h₂ : ∀ i, (f (i,true)).terms.card = 1)
    {x : Cell ι} (h : RootOK χ x) : RootOK χ' (cell (some ∘ subV f) x) := by
  have ty : ∀ v w, (some ∘ subV f) v = some w → w.1 = v.1 := fun v w e => by cases e; rfl
  have o : (cell (some ∘ subV f) x).ty = x.ty := (List.cons.inj (ctx_cell ty [x])).1
  have go {τ} (h : HasS χ τ x) : HasS χ' τ (cell (some ∘ subV f) x) :=
    has_cell ty h fun v w e k => by cases k; exact has_sub hf (h.has v e)
  unfold RootOK
  rw [o]
  refine h.imp (.imp id go) (.imp (fun h => ⟨h.1,go h.2.1,fun v e => ?_⟩) (.imp id go))
  cases x with
  | gap => cases e
  | hit v =>
    cases e
    obtain ⟨a,b⟩ := h.2.2 v rfl
    exact ⟨thin_sub hf h₁ a,slim_sub h₂ b⟩

lemma RootOK.prune {x : Cell ι} (h : RootOK χ x) : RootOK χ (cell (pruneV S) x) := by
  have o : (cell (pruneV S) x).ty = x.ty := (List.cons.inj (ctx_cell pruneV_type [x])).1
  have go {τ} (h : HasS χ τ x) : HasS χ τ (cell (pruneV S) x) :=
    has_cell pruneV_type h fun v w e k => by
      obtain ⟨t,p,rfl⟩ := Option.map_eq_some_iff.mp k
      exact has_prune (h.has v e) p
  unfold RootOK
  rw [o]
  refine h.imp (.imp id go) (.imp (fun h => ⟨h.1,go h.2.1,fun w e => ?_⟩) (.imp id go))
  cases x with
  | gap => cases e
  | hit v =>
    simp only [cell] at e
    cases g : pruneV S v with
    | none => rw [g] at e; cases e
    | some w' =>
      rw [g] at e; cases e
      obtain ⟨t,p,rfl⟩ := Option.map_eq_some_iff.mp g
      obtain ⟨a,b⟩ := h.2.2 v rfl
      exact ⟨thin_prune a p,slim_prune b p⟩

lemma tint_and {v w : Val ι} {τ₁ τ₂ : Ty} :
    Tint χ (.tens (fun _ => τ₁) (fun _ => τ₂)) (andVal v w) ↔ Tint χ τ₁ v ∧ Tint χ τ₂ w := by
  constructor
  · rintro ⟨h,k⟩
    obtain ⟨_,a,b⟩ := h _ (Multiset.mem_singleton_self _)
    obtain ⟨c,d⟩ := k _ (Multiset.mem_singleton_self _)
    exact ⟨⟨a,c⟩,b,d⟩
  · rintro ⟨h,k⟩
    refine ⟨fun x m => ?_,fun x m => ?_⟩ <;> cases Multiset.mem_singleton.mp m
    · exact ⟨true,h.has,k.has⟩
    · exact ⟨h.thin,k.thin⟩

lemma CutOK.prune {c d : Cut ι} (h : CutOK χ c) (e : c.prune S = some d) : CutOK χ d := by
  obtain ⟨τ,σ,m,a,b⟩ := h
  obtain ⟨x,p,k⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨y,q,rfl⟩ := Option.map_eq_some_iff.mp k
  exact ⟨τ,σ,m,a.prune p,b.prune q⟩

lemma tensor_shape {v w : Val ι} (h : Tint χ τ (andVal v w)) (m : Match τ σ) : ∃ s₁ s₂ t₁ t₂,
    Match s₁ t₁ ∧ Match s₂ t₂ ∧ σ = .fork t₁ t₂ ∧ Tint χ s₁ v ∧ Tint χ s₂ w := by
  cases m with
  | lit | fork => exact h.has.elim
  | tens a b =>
    obtain ⟨i,j⟩ := tint_and.mp h
    exact ⟨_,_,_,_,a,b,rfl,i,j⟩

theorem coloured_step {N M : State ℕ} (h : Coloured N) (s : Step N M) : Coloured M := by
  obtain ⟨set,χ,hc,hr⟩ := h
  refine ⟨settled_step set s,?_⟩
  cases s with
  | order p => exact ⟨χ,fun c m => hc c (p.mem_iff.mpr m),hr⟩
  | turn =>
    obtain ⟨⟨τ,σ,m,a,b⟩,k⟩ := List.forall_mem_cons.mp hc
    exact ⟨χ,List.forall_mem_cons.mpr ⟨⟨σ,τ,m.symm,b,a⟩,k⟩,hr⟩
  | logical =>
    obtain ⟨⟨τ,σ,m,a,b⟩,k⟩ := List.forall_mem_cons.mp hc
    obtain ⟨s₁,s₂,t₁,t₂,m₁,m₂,rfl,i,j⟩ := tensor_shape a m
    exact ⟨χ,List.forall_mem_cons.mpr ⟨⟨s₁,t₁,m₁,i,⟨b.has.1,b.thin.1⟩⟩,
      List.forall_mem_cons.mpr ⟨⟨s₂,t₂,m₂,j,⟨b.has.2,b.thin.2⟩⟩,k⟩⟩,hr⟩
  | @yank a x T cs r =>
    obtain ⟨⟨τ,σ,m,i,j⟩,k⟩ := List.forall_mem_cons.mp hc
    cases m with
    | tens | fork => exact i.has.elim
    | lit c =>
      have hx : χ x = c := i.has x (Multiset.mem_singleton_self x)
      have hT : ∀ y ∈ T.terms, χ y = c := fun y m => j.has y m
      have f₁ : ∀ u, ∀ y ∈ (put x true T u).terms, χ y = χ u.1 := by
        intro u y m
        rcases put_cases m with ⟨rfl,m'⟩|rfl
        · rw [hT y m']; exact hx.symm
        · rfl
      have f₂ : ∀ u, (χ u.1 = 2 ∨ χ u.1 = 3) → (put x true T u).terms.card = 1 := by
        intro u h
        by_cases e : u = (x,!true)
        · rw [show put x true T u = T from e ▸ Smaller.put_hit x true T]
          rcases j.thin with t|t
          · obtain ⟨y,hy⟩ := Multiset.exists_mem_of_ne_zero (Expansion.nonempty (T : Expansion ℕ))
            have := t y hy
            rw [e] at h
            rw [hT y hy,← hx] at this
            exact (h.elim this.1 this.2).elim
          · exact t
        · rw [show put x true T u = .one u.1 from Smaller.put_out e]; rfl
      refine ⟨χ,?_,?_⟩
      · intro d md
        obtain ⟨e,me,rfl⟩ := List.mem_map.mp md
        obtain ⟨τ,σ,m,a,b⟩ := k e me
        exact ⟨τ,σ,m,a.sub f₁ f₂,b.sub f₁ f₂⟩
      · intro y my
        obtain ⟨z,mz,rfl⟩ := List.mem_map.mp my
        exact (hr z mz).sub f₁ f₂ fun i => put_one i
  | contraction p => exact (not_contracted p (List.forall_mem_cons.mp set.1).1.1).elim
  | weak₁ _ _ _ _ S =>
    obtain ⟨⟨τ,σ,m,a,b⟩,k⟩ := List.forall_mem_cons.mp hc
    obtain ⟨s₁,s₂,t₁,t₂,m₁,m₂,rfl,i,j⟩ := tensor_shape a m
    refine ⟨χ,List.forall_mem_cons.mpr ⟨⟨s₁,t₁,m₁,i,⟨b.has,b.thin⟩⟩,fun d md => ?_⟩,fun y my => ?_⟩
    · obtain ⟨e,me,q⟩ := List.mem_filterMap.mp md
      exact (k e me).prune q
    · obtain ⟨z,mz,rfl⟩ := List.mem_map.mp my
      exact (hr z mz).prune
  | weak₂ _ _ _ _ S =>
    obtain ⟨⟨τ,σ,m,a,b⟩,k⟩ := List.forall_mem_cons.mp hc
    obtain ⟨s₁,s₂,t₁,t₂,m₁,m₂,rfl,i,j⟩ := tensor_shape a m
    refine ⟨χ,List.forall_mem_cons.mpr ⟨⟨s₂,t₂,m₂,j,⟨b.has,b.thin⟩⟩,fun d md => ?_⟩,fun y my => ?_⟩
    · obtain ⟨e,me,q⟩ := List.mem_filterMap.mp md
      exact (k e me).prune q
    · obtain ⟨z,mz,rfl⟩ := List.mem_map.mp my
      exact (hr z mz).prune

theorem coloured_steps {N M : State ℕ} (h : Coloured N) (s : Steps N M) : Coloured M := by
  induction s with
  | refl => exact h
  | tail _ s ih => exact coloured_step ih s

end PWS.LKStar.McKinley.Tinted
