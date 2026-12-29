import ProofsWithoutSyntax.LKStarG12ProbeLaws

/-!
# Every admissible assignment satisfies the closed tests
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Probes

open PWS.LKStar.Formula Compound Compound.Cell
open Perm (Addr ASeq Val)

variable {D : Matrix} {R : Compound.Cut} {A : Formula} {z : Slot} {f : Rows}
  {w : Marks} {p q : Rows} {U V : Window} {W : Board}

lemma exact_accept (h : ∀ U V, Within U p → Within V q → W w U V) :
    W w (exactWindow p) (exactWindow q) :=
  h _ _ ((within_exact _ _).mpr rfl) ((within_exact _ _).mpr rfl)

theorem accept (b : Closed D A z f W) (r : Reflects D R)
    (k : Sweep forest R A z f w p q) :
    ∀ U V, Within U p → Within V q → W w U V := by
  induction k with
  | ax a i => exact b.pair a i
  | plugL i e => exact fun U V => b.negative _ i U V e
  | plugR i e => exact fun U V => b.positive _ i U V e
  | perm h _ ih =>
    exact fun U V a t => b.exchange _ _ U V
      (force_of_exact (exact_accept ih) ⟨⟨_,h,a⟩,t⟩)
  | gap B _ ih =>
    exact fun U V a t => b.weaken B _ U V (force_of_exact (exact_accept ih) ⟨a,t⟩)
  | par _ ih =>
    exact fun U V a t => b.disjoin _ _ _ U V
      (force_of_exact (exact_accept ih) ⟨⟨_,_,_,rfl,a⟩,t⟩)
  | sum h g _ ih =>
    exact fun U V a t => b.add _ _ _ _ U V h
      (force_of_exact (exact_accept ih) ⟨⟨_,_,_,rfl,_,g,a⟩,t⟩)
  | split h _ ih =>
    exact fun U V a t => b.distribute _ _ _ _ U V h (ih U V a t)
  | mix _ _ h i j =>
    exact fun U V a t => b.independent _ _ U V
      (force_of_exact (exact_accept i) (force_of_exact (exact_accept j) ⟨_,_,h,a,t⟩))
  | @tensor a d x y u w t l m p q o k _ _ h i j =>
    intro U V left right
    refine b.together a d w t U V (force_of_exact (exact_accept i) ⟨x,l,rfl,?_⟩)
    refine force_of_exact (exact_accept j) ⟨y,m,rfl,?_⟩
    exact ⟨_,_,⟨u,o,rfl,h⟩,left,right⟩
  | @fire a d x y w t l m p q o k eq _ _ h i j =>
    intro U V left right
    refine b.cross a d w t U V eq (force_of_exact (exact_accept i) ⟨x,l,rfl,?_⟩)
    refine force_of_exact (exact_accept j) ⟨y,m,rfl,?_⟩
    exact (tiled_iff r).mpr ⟨_,_,h,left,right⟩

end PWS.LKStar.G12.Probes
