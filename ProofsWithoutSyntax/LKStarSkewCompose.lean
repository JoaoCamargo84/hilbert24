import ProofsWithoutSyntax.LKStarHughesClique

/-!
# Skew fibrations compose, and cographs are formulas

On finite cographs a homomorphism is a skew fibration iff it maps maximal cliques to maximal
cliques. So skew fibrations compose. A finite labelled cograph is the graph of a formula.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Opaque

open PWS.LKStar.Formula Hughes
open Weak (FG)

variable {U V W : Type} {F : SimpleGraph U} {G : SimpleGraph V} {H : SimpleGraph W}
  {f : U → V} {g : V → W} {Q : Set U}

/-- Maximal cliques go to maximal cliques. -/
theorem image_clique [Finite U] [Nonempty U] (hF : P4Free F) (hG : P4Free G)
    (hf : IsSkewFibration F G f) (q : IsClause Fᶜ Q) : IsClause Gᶜ (f '' Q) := by
  refine isClause_iff.mpr ⟨?_,fun x n => ?_⟩
  · rintro _ ⟨a,ma,rfl⟩ _ ⟨b,mb,rfl⟩ e
    obtain ⟨ne,no⟩ := (SimpleGraph.compl_adj _ _ _).mp e
    refine q.1 ma mb ((SimpleGraph.compl_adj _ _ _).mpr ⟨fun k => ne (k ▸ rfl),?_⟩)
    exact fun k => no (hf.1 k)
  · obtain ⟨a,m,e⟩ := clique_escapes hF hG hf q x
    exact ⟨f a,⟨a,m,rfl⟩,(SimpleGraph.compl_adj _ _ _).mpr
      ⟨fun k => n (k ▸ ⟨a,m,rfl⟩),fun k => e k.symm⟩⟩

theorem skew_comp [Finite U] [Finite V] (hF : P4Free F) (hG : P4Free G) (hH : P4Free H)
    (hf : IsSkewFibration F G f) (hg : IsSkewFibration G H g) :
    IsSkewFibration F H (g ∘ f) := by
  refine ⟨fun _ _ e => hg.1 (hf.1 e),fun v w e => ?_⟩
  have : Nonempty U := ⟨v⟩
  have : Nonempty V := ⟨f v⟩
  obtain ⟨Q,m,q⟩ := extend_clause (G:=Fᶜ) (S:={v}) (by
    rintro _ rfl _ rfl
    exact Fᶜ.irrefl)
  obtain ⟨_,⟨a,k,rfl⟩,n⟩ := clique_escapes hG hH hg (image_clique hF hG hf q) w
  refine ⟨a,?_,n⟩
  by_contra no
  exact q.1 (m rfl) k ((SimpleGraph.compl_adj _ _ _).mpr ⟨fun s => n (s ▸ e),no⟩)

/-- The formula of a set of vertices in a labelled cograph. -/
theorem cotree [Finite V] {l : V → Atom ℕ} (unit : ∀ v, ∃ (x : ℕ) (s : Bool), l v = if s then .neg x else .pos x) :
    ∀ (n : ℕ) (S : Set V), P4Free G → S.ncard = n → S.Nonempty →
      ∃ (A : Formula) (e : (FG A).V → V), Function.Injective e ∧ Set.range e = S ∧
        (∀ a b, (FG A).G.Adj a b ↔ G.Adj (e a) (e b)) ∧ ∀ a, (FG A).label a = l (e a) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hP card ne
  have pos : 0 < S.ncard := (Set.ncard_pos).mpr ne
  by_cases one : S.ncard = 1
  · obtain ⟨v,rfl⟩ := Set.ncard_eq_one.mp one
    obtain ⟨x,s,k⟩ := unit v
    refine ⟨.lit x s,fun _ => v,?_,?_,?_,?_⟩
    · intro a b _
      exact fmPath_injective (.lit x s) rfl
    · ext w
      exact ⟨fun ⟨_,h⟩ => h.symm,fun h => ⟨(Weak.leaf_nonempty (.lit x s)).some,h.symm⟩⟩
    · intro a b
      exact iff_of_false (fun h => h.ne (fmPath_injective (.lit x s) rfl)) G.irrefl
    · intro a
      rw [k]
      cases s <;> rfl
  have two : 2 ≤ S.ncard := by omega
  rcases split_or_split_compl hP _ S rfl two with ⟨P,Q,rfl,dj,np,nq,no⟩|⟨P,Q,rfl,dj,np,nq,no⟩ <;>
    have sum := Set.ncard_union_eq dj <;>
    have pp := (Set.ncard_pos (s:=P)).mpr np <;>
    have pq := (Set.ncard_pos (s:=Q)).mpr nq <;>
    obtain ⟨A,e,i,r,a,b⟩ := ih _ (by omega) P hP rfl np <;>
    obtain ⟨B,d,j,s,a',b'⟩ := ih _ (by omega) Q hP rfl nq <;>
    have mem (x) : e x ∈ P := r.subset ⟨x,rfl⟩ <;>
    have mem' (x) : d x ∈ Q := s.subset ⟨x,rfl⟩ <;>
    have inj : Function.Injective (Sum.elim e d) :=
      i.sumElim j fun x y h => Set.disjoint_left.mp dj (mem x) (h ▸ mem' y)
  · refine ⟨.disj A B,Sum.elim e d,inj,(Set.Sum.elim_range e d).trans (by rw [r,s]),?_,?_⟩
    · rintro (x|x) (y|y)
      · exact a x y
      · exact iff_of_false (fun h => h) (no _ (mem x) _ (mem' y))
      · exact iff_of_false (fun h => h) (fun h => no _ (mem y) _ (mem' x) h.symm)
      · exact a' x y
    · rintro (x|x)
      · exact b x
      · exact b' x
  · have all {x y} (hx : x ∈ P) (hy : y ∈ Q) : G.Adj x y := by
      by_contra k
      exact no x hx y hy ((SimpleGraph.compl_adj _ _ _).mpr
        ⟨fun h => Set.disjoint_left.mp dj hx (h ▸ hy),k⟩)
    refine ⟨.conj A B,Sum.elim e d,inj,(Set.Sum.elim_range e d).trans (by rw [r,s]),?_,?_⟩
    · rintro (x|x) (y|y)
      · exact a x y
      · exact iff_of_true trivial (all (mem x) (mem' y))
      · exact iff_of_true trivial (all (mem y) (mem' x)).symm
      · exact a' x y
    · rintro (x|x)
      · exact b x
      · exact b' x

end PWS.LKStar.Opaque
