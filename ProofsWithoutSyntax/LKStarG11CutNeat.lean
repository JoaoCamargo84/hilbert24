import ProofsWithoutSyntax.LKStarG11CutFifteen

/-!
# Invariants of McKinley's reductions once nothing is contracted

After the only contraction of Example 15 the reductions keep three properties. Positive leaves
have one wire. Negative leaves over atoms other than 0 have one wire, and conjunctions of them have
one witness. The two trees of every cut have dual kinds for one colouring of the wires, which also
gives fixed kinds to the roots.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.McKinley

open PWS.LKStar.Formula PWS.LKStar.Graph
open PWS.LKStar.Image hiding ends Rows hit blanks
open PWS.LKStar.Compound
open Perm (Val Addr ASeq NetAt andVal)
open Compound.Cell

variable {A B : Formula} {χ ξ : ℕ → ℕ} {name : ℕ → ℕ} {S : Set ℕ} {τ σ : Kinds}

/-! ## Colours -/

/-- Every wire is replaced by wires of its colour. -/
lemma on_sub {f : Token ℕ → Expansion ℕ} (h : ∀ u, ∀ j ∈ (f u).terms, ξ j = χ u.1)
    (a : Kind A) {t : Tree ℕ A} (k : a.On χ t) : a.On ξ (sub f A t) := by
  induction a with
  | lit C =>
    intro j m
    obtain ⟨i,n,m⟩ := Multiset.mem_bind.mp m
    rw [h _ j m]; exact k i n
  | conj f' g i j =>
    intro w m
    obtain ⟨v,n,rfl⟩ := Multiset.mem_map.mp m
    obtain ⟨c,a,b⟩ := k v n
    exact ⟨c,i c a,j c b⟩
  | disj a b i j =>
    cases t with
    | left s => exact i k
    | right s => exact j k
    | both s u => exact ⟨i k.1,j k.2⟩

lemma on_prune (a : Kind A) {t t' : Tree ℕ A} (k : a.On χ t) (e : prune S A t = some t') : a.On χ t' := by
  induction a with
  | lit C =>
    intro j m
    have m : j ∈ Expansion.terms (t' : Expansion ℕ) := m
    rw [some_terms e] at m
    exact k j (Multiset.mem_of_mem_filter m)
  | @conj A B n f' g i j =>
    intro w m
    have T := some_terms (t:=(t' : Expansion (Tree ℕ A × Tree ℕ B))) e
    have m : w ∈ (t' : Expansion (Tree ℕ A × Tree ℕ B)).terms := m
    rw [T] at m
    obtain ⟨v,n,q⟩ := (Multiset.mem_filterMap _ _).mp m
    obtain ⟨x,p,q⟩ := Option.bind_eq_some_iff.mp q
    obtain ⟨y,r,rfl⟩ := Option.map_eq_some_iff.mp q
    obtain ⟨c,a,b⟩ := k v n
    exact ⟨c,i c a p,j c b r⟩
  | disj a b i j =>
    cases t with
    | left s => obtain ⟨x,p,rfl⟩ := Option.map_eq_some_iff.mp e; exact i k p
    | right s => obtain ⟨x,p,rfl⟩ := Option.map_eq_some_iff.mp e; exact j k p
    | both s u =>
      simp only [prune] at e
      split at e <;> cases e
      · rename_i p q; exact ⟨i k.1 p,j k.2 q⟩
      · rename_i p q; exact i k.1 p
      · rename_i p q; exact j k.2 q

lemma sees_sub {f : Token ℕ → Expansion ℕ} (h : ∀ u, ∀ j ∈ (f u).terms, ξ j = χ u.1) {v : Val ℕ}
    (k : Sees χ τ (hit v)) : Sees ξ τ (hit (subV f v)) := by
  cases k with | hit k => exact .hit (on_sub h _ k)

lemma sees_prune {v w : Val ℕ} (k : Sees χ τ (hit v)) (e : pruneV S v = some w) : Sees χ τ (hit w) := by
  cases k with
  | hit k =>
    obtain ⟨t,p,rfl⟩ := Option.map_eq_some_iff.mp e
    exact .hit (on_prune _ k p)

lemma sees_cell {g : Val ℕ → Option (Val ℕ)} (h : ∀ v w, Sees χ τ (hit v) → g v = some w → Sees ξ τ (hit w))
    {x : Slot} (k : Sees χ τ x) : Sees ξ τ (cell g x) := by
  cases x with
  | gap A => cases k; exact .gap _
  | hit v =>
    change Sees ξ τ ((g v).elim (gap v.1) hit)
    cases e : g v with
    | none => exact (show v.1 = τ.1 from k.ty) ▸ sees_gap
    | some w => exact h v w k e

/-- Dual kinds at every cut, and the kinds θ at the roots. -/
def Tint (χ : ℕ → ℕ) (θ : List Kinds) (N : State ℕ) : Prop :=
  (∀ c ∈ N.cuts, ∃ τ σ, Dual τ σ ∧ Sees χ τ (hit c.left) ∧ Sees χ σ (hit c.right)) ∧ Has χ θ N.roots

variable {θ : List Kinds} {N M : State ℕ}

lemma has_cell {g : Val ℕ → Option (Val ℕ)} (h : ∀ τ v w, Sees χ τ (hit v) → g v = some w → Sees ξ τ (hit w))
    {l : Rows} (k : Has χ θ l) : Has ξ θ (l.map (cell g)) := by
  induction k with
  | nil => exact .nil
  | cons a _ ih => exact .cons (sees_cell (h _) a) ih

lemma tint_prune {cs : List (Cut ℕ)} {r : Rows} (h : Tint χ θ ⟨cs,r⟩) :
    Tint χ θ ⟨cs.filterMap (Cut.prune S),r.map (cell (pruneV S))⟩ := by
  refine ⟨fun d m => ?_,has_cell (fun _ _ _ => sees_prune) h.2⟩
  obtain ⟨e,me,m⟩ := List.mem_filterMap.mp m
  obtain ⟨x,p,m⟩ := Option.bind_eq_some_iff.mp m
  obtain ⟨y,q,rfl⟩ := Option.map_eq_some_iff.mp m
  obtain ⟨τ,σ,d,a,b⟩ := h.1 e me
  exact ⟨τ,σ,d,sees_prune a p,sees_prune b q⟩

lemma tint_sub {f : Token ℕ → Expansion ℕ} (hf : ∀ u, ∀ j ∈ (f u).terms, ξ j = χ u.1) (h : Tint χ θ N) :
    Tint ξ θ (N.sub f) := by
  refine ⟨fun d m => ?_,has_cell (fun _ v w k e => ?_) h.2⟩
  · obtain ⟨c,m₁,rfl⟩ := List.mem_map.mp m
    obtain ⟨τ,σ,d,a,b⟩ := h.1 c m₁
    exact ⟨τ,σ,d,sees_sub hf a,sees_sub hf b⟩
  · cases e; exact sees_sub hf k

/-- A dual pair at a conjunction and a disjunction. -/
lemma dual_split {a b : Val ℕ} {x y : Slot} (d : Dual τ σ) (h : Sees χ τ (hit (andVal a b)))
    (k : Sees χ σ (par x y)) : ∃ τ₁ σ₁ τ₂ σ₂, Dual τ₁ σ₁ ∧ Dual τ₂ σ₂ ∧ Sees χ τ₁ (hit a) ∧ Sees χ σ₁ x ∧
      Sees χ τ₂ (hit b) ∧ Sees χ σ₂ y := by
  obtain ⟨α,β,al,ha,hb⟩ := h.alt
  cases d with
  | lit => cases al
  | dis => have := k.ty; rw [par_ty] at this; cases this
  | con d d' =>
    have e := k.ty
    rw [par_ty] at e
    obtain ⟨e₁,e₂⟩ := disj.inj e
    cases al
    obtain ⟨u,v,hu,hv,-⟩ := k.split
    subst e₁; subst e₂
    obtain ⟨hu,hv⟩ := sees_par.mp k
    exact ⟨_,_,_,_,d,d',ha,hu,hb,hv⟩

lemma tint_step (s : Settled N) (h : Tint χ θ N) (r : Step N M) : Tint χ θ M := by
  cases r with
  | order p => exact ⟨fun c m => h.1 c (p.mem_iff.mpr m),h.2⟩
  | turn =>
    obtain ⟨⟨τ,σ,d,a,b⟩,k⟩ := List.forall_mem_cons.mp h.1
    exact ⟨List.forall_mem_cons.mpr ⟨⟨σ,τ,d.symm,b,a⟩,k⟩,h.2⟩
  | @logical a b c d =>
    obtain ⟨⟨τ,σ,e,p,q⟩,k⟩ := List.forall_mem_cons.mp h.1
    obtain ⟨τ₁,σ₁,τ₂,σ₂,d₁,d₂,h₁,h₂,h₃,h₄⟩ := dual_split (x:=hit c) (y:=hit d) e p q
    exact ⟨List.forall_mem_cons.mpr ⟨⟨_,_,d₁,h₁,h₂⟩,List.forall_mem_cons.mpr ⟨⟨_,_,d₂,h₃,h₄⟩,k⟩⟩,h.2⟩
  | @yank a x T cs r =>
    obtain ⟨⟨τ,σ,e,p,q⟩,k⟩ := List.forall_mem_cons.mp h.1
    refine tint_sub (N:=⟨cs,r⟩) (fun u j m => ?_) ⟨k,h.2⟩
    rcases put_cases m with ⟨rfl,m₁⟩|rfl
    · cases e with
      | @lit _ s' C D g =>
        have sx : χ x ∈ C := by
          have t := p.ty; cases t
          cases p with | hit p => exact p x (Multiset.mem_singleton_self _)
        have sj : χ j ∈ D := by
          have t := q.ty
          have t' := p.ty; cases t'
          cases q with | hit q => exact q j m₁
        exact (g _ sx _ sj).symm
      | con => cases p.ty
      | dis => cases p.ty
    · rfl
  | contraction p => exact (not_contracted p (List.forall_mem_cons.mp s.1).1.1).elim
  | weak₁ a b c D S =>
    obtain ⟨⟨τ,σ,e,p,q⟩,k⟩ := List.forall_mem_cons.mp h.1
    obtain ⟨τ₁,σ₁,τ₂,σ₂,d₁,d₂,h₁,h₂,h₃,h₄⟩ := dual_split (x:=hit c) (y:=gap D) e p q
    have n := tint_prune (S:=S) ⟨k,h.2⟩
    exact ⟨List.forall_mem_cons.mpr ⟨⟨_,_,d₁,h₁,h₂⟩,n.1⟩,n.2⟩
  | weak₂ a b d C S =>
    obtain ⟨⟨τ,σ,e,p,q⟩,k⟩ := List.forall_mem_cons.mp h.1
    obtain ⟨τ₁,σ₁,τ₂,σ₂,d₁,d₂,h₁,h₂,h₃,h₄⟩ := dual_split (x:=gap C) (y:=hit d) e p q
    have n := tint_prune (S:=S) ⟨k,h.2⟩
    exact ⟨List.forall_mem_cons.mpr ⟨⟨_,_,d₂,h₃,h₄⟩,n.1⟩,n.2⟩

/-! ## Single wires over the other atoms -/

/-- Negative leaves over atoms other than 0 have one wire, and conjunctions of such leaves have
one witness. -/
def Neat : (A : Formula) → Tree ℕ A → Prop
  | .lit b s, t => Off 0 (lit b s) → (Expansion.terms t).card = 1
  | .conj A B, t => (∀ w ∈ Expansion.terms t, Neat A w.1 ∧ Neat B w.2) ∧
      (Off 0 (conj A B) → (Expansion.terms t).card = 1)
  | .disj A _, .left t => Neat A t
  | .disj _ B, .right t => Neat B t
  | .disj A B, .both s t => Neat A s ∧ Neat B t

lemma neat_sub {f : Token ℕ → Expansion ℕ} (hf : ∀ i, name i ≠ 0 → (f (i,false)).terms.card = 1)
    {t : Tree ℕ A} (n : Named name A t) (h : Neat A t) : Neat A (sub f A t) := by
  induction A with
  | lit a s =>
    rintro ⟨o,rfl⟩
    obtain ⟨i,e⟩ := Multiset.card_eq_one.mp (h ⟨o,rfl⟩)
    have ni : name i = a := n i (by rw [e]; exact Multiset.mem_singleton_self _)
    change (Multiset.bind _ _).card = 1
    rw [e,Multiset.singleton_bind]; exact hf i (ni ▸ o)
  | conj A B i j =>
    refine ⟨fun w m => ?_,fun k => (Multiset.card_map _ _).trans (h.2 k)⟩
    obtain ⟨v,m₁,rfl⟩ := Multiset.mem_map.mp m
    exact ⟨i (n v m₁).1 (h.1 v m₁).1,j (n v m₁).2 (h.1 v m₁).2⟩
  | disj A B i j =>
    cases t with
    | left s => exact i n h
    | right s => exact j n h
    | both s u => exact ⟨i n.1 h.1,j n.2 h.2⟩

lemma neat_prune {t t' : Tree ℕ A} (h : Neat A t) (e : prune S A t = some t') : Neat A t' := by
  induction A with
  | lit a s =>
    intro k
    refine one_le (t:=(t' : Expansion ℕ)) ?_
    rw [some_terms e]
    exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans (h k).le
  | conj A B i j =>
    have T := some_terms (t:=(t' : Expansion (Tree ℕ A × Tree ℕ B))) e
    refine ⟨fun w m => ?_,fun k => one_le (t:=(t' : Expansion (Tree ℕ A × Tree ℕ B))) ?_⟩
    · have m : w ∈ (t' : Expansion (Tree ℕ A × Tree ℕ B)).terms := m
      rw [T] at m
      obtain ⟨v,n,q⟩ := (Multiset.mem_filterMap _ _).mp m
      obtain ⟨x,p,q⟩ := Option.bind_eq_some_iff.mp q
      obtain ⟨y,r,rfl⟩ := Option.map_eq_some_iff.mp q
      exact ⟨i (h.1 v n).1 p,j (h.1 v n).2 r⟩
    · obtain ⟨x,hx⟩ := Multiset.card_eq_one.mp (h.2 k)
      rw [T,hx]
      rw [← Multiset.coe_singleton,Multiset.filterMap_coe,Multiset.coe_card]
      exact List.length_filterMap_le _ _
  | disj A B i j =>
    cases t with
    | left s => obtain ⟨x,p,rfl⟩ := Option.map_eq_some_iff.mp e; exact i h p
    | right s => obtain ⟨x,p,rfl⟩ := Option.map_eq_some_iff.mp e; exact j h p
    | both s u =>
      simp only [prune] at e
      split at e <;> cases e
      · rename_i p q; exact ⟨i h.1 p,j h.2 q⟩
      · rename_i p q; exact i h.1 p
      · rename_i p q; exact j h.2 q

abbrev NeatV (v : Val ℕ) : Prop := Neat v.1 v.2

lemma neat_and {v w : Val ℕ} : NeatV (andVal v w) ↔ NeatV v ∧ NeatV w := by
  refine ⟨fun h => h.1 _ (Multiset.mem_singleton_self _),fun h => ⟨fun x m => ?_,fun _ => rfl⟩⟩
  cases Multiset.mem_singleton.mp m
  exact h

lemma neat_atom (a : ℕ) (s : Bool) (i : ℕ) : NeatV (atom a s i) := fun _ => rfl

/-- All trees of the net are neat. -/
def Trim (N : State ℕ) : Prop := (∀ c ∈ N.cuts, NeatV c.left ∧ NeatV c.right) ∧ ∀ v ∈ live N.roots, NeatV v

lemma trim_prune {cs : List (Cut ℕ)} {r : Rows} (h : Trim ⟨cs,r⟩) :
    Trim ⟨cs.filterMap (Cut.prune S),r.map (cell (pruneV S))⟩ := by
  have go {v w : Val ℕ} (h : NeatV v) (e : pruneV S v = some w) : NeatV w := by
    obtain ⟨t,p,rfl⟩ := Option.map_eq_some_iff.mp e
    exact neat_prune h p
  constructor
  · intro d m
    obtain ⟨e,me,m⟩ := List.mem_filterMap.mp m
    obtain ⟨x,p,m⟩ := Option.bind_eq_some_iff.mp m
    obtain ⟨y,q,rfl⟩ := Option.map_eq_some_iff.mp m
    exact ⟨go (h.1 e me).1 p,go (h.1 e me).2 q⟩
  · intro v m
    have m : v ∈ live (r.map (cell (pruneV S))) := m
    rw [live_cell] at m
    obtain ⟨w,mw,m⟩ := List.mem_filterMap.mp m
    exact go (h.2 w mw) m

lemma named_vals {name : ℕ → ℕ} (r : Raw name N.vals) :
    (∀ c ∈ N.cuts, Named name c.left.1 c.left.2 ∧ Named name c.right.1 c.right.2) ∧
      ∀ v ∈ live N.roots, Named name v.1 v.2 := by
  constructor
  · intro c m
    have k := r.labels c.val (List.mem_append_left _ (List.mem_map_of_mem m))
    exact ⟨(labelled_iff _).mp (Labelled.and_left k),(labelled_iff _).mp (Labelled.and_right k)⟩
  · exact fun v m => (labelled_iff _).mp (r.labels v (List.mem_append_right _ m))

lemma put_card {x i : ℕ} {T : Expansion ℕ} (h : i = x → T.terms.card = 1) :
    (put x true T (i,false)).terms.card = 1 := by
  unfold put
  split
  · rename_i e; exact h (congrArg Prod.fst e)
  · rfl

lemma trim_step (g : N.Good) (s : Settled N) (h : Trim N) (r : Step N M) : Trim M := by
  cases r with
  | order p => exact ⟨fun c m => h.1 c (p.mem_iff.mpr m),h.2⟩
  | turn =>
    obtain ⟨a,k⟩ := List.forall_mem_cons.mp h.1
    exact ⟨List.forall_mem_cons.mpr ⟨a.symm,k⟩,h.2⟩
  | logical =>
    obtain ⟨⟨a,b⟩,k⟩ := List.forall_mem_cons.mp h.1
    obtain ⟨a₁,a₂⟩ := neat_and.mp a
    exact ⟨List.forall_mem_cons.mpr ⟨⟨a₁,b.1⟩,List.forall_mem_cons.mpr ⟨⟨a₂,b.2⟩,k⟩⟩,h.2⟩
  | @yank a x T cs r =>
    obtain ⟨name,raw⟩ := g.raw
    obtain ⟨n,m⟩ := named_vals raw
    obtain ⟨n₀,n⟩ := List.forall_mem_cons.mp n
    obtain ⟨h₀,h₁⟩ := List.forall_mem_cons.mp h.1
    have hx : name x = a := n₀.1 x (Multiset.mem_singleton_self _)
    have hf (i : ℕ) (ne : name i ≠ 0) : (put x true T (i,false)).terms.card = 1 :=
      put_card fun e => h₀.2 ⟨hx ▸ e ▸ ne,rfl⟩
    constructor
    · intro d k
      obtain ⟨c,k₁,rfl⟩ := List.mem_map.mp k
      exact ⟨neat_sub hf (n c k₁).1 (h₁ c k₁).1,neat_sub hf (n c k₁).2 (h₁ c k₁).2⟩
    · intro v k
      obtain ⟨w,k₁,rfl⟩ := live_sub k
      exact neat_sub hf (m w k₁) (h.2 w k₁)
  | contraction p => exact (not_contracted p (List.forall_mem_cons.mp s.1).1.1).elim
  | weak₁ _ _ _ _ S =>
    obtain ⟨⟨a,b⟩,k⟩ := List.forall_mem_cons.mp h.1
    have q := trim_prune (S:=S) ⟨k,h.2⟩
    exact ⟨List.forall_mem_cons.mpr ⟨⟨(neat_and.mp a).1,b⟩,q.1⟩,q.2⟩
  | weak₂ _ _ _ _ S =>
    obtain ⟨⟨a,b⟩,k⟩ := List.forall_mem_cons.mp h.1
    have q := trim_prune (S:=S) ⟨k,h.2⟩
    exact ⟨List.forall_mem_cons.mpr ⟨⟨(neat_and.mp a).2,b⟩,q.1⟩,q.2⟩

/-- The three properties hold together until no cut is left. -/
theorem done_steps (g : N.Good) (s : Settled N) (h : Tint χ θ N) (t : Trim N) (r : Steps N M) :
    M.Good ∧ Settled M ∧ Tint χ θ M ∧ Trim M := by
  induction r with
  | refl => exact ⟨g,s,h,t⟩
  | tail _ r ih =>
    obtain ⟨g,s,h,t⟩ := ih
    exact ⟨r.good g,settled_step s r,tint_step s h r,trim_step g s t r⟩

end PWS.LKStar.McKinley
