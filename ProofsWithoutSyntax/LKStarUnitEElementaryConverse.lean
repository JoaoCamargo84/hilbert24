import ProofsWithoutSyntax.LKStarUnitEElementaryMeaning

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Elementary

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val)
open PWS.LKStar.Units.Structural.Compound Cell


/-! # Reflection of every completed panel, including interleaved work -/

variable {n : ℕ} {x y z u v : Slot} {l m d e p q f k a b c g : Rows}
  {A B : Formula} {s t w : Marks} {i : ℕ} {K : Set ℕ} {r : Bool}
  {L D M E : Seq} {j h : Val ℕ}


theorem Redex.back {a b : Panel} (h : Redex a b) (g : Reads b p k) : Reads a p k := by
  cases h with
  | eraseL => obtain ⟨rfl,rfl⟩ := g; exact Round.erase (.left ..)
  | eraseR => obtain ⟨rfl,rfl⟩ := g; exact Round.erase (.right ..)
  | left a b f => exact Round.left a b ⟨f,g⟩
  | right a b f =>
    obtain ⟨_,_,i,rfl,rfl⟩ := g
    exact Round.right a b ⟨f,i⟩
  | swap => exact read_one.mpr g
  | one => obtain ⟨rfl,rfl⟩ := g; exact Sweep.one _
  | ax => obtain ⟨rfl,rfl⟩ := g; exact Sweep.ax ..
  | plugL h => obtain ⟨rfl,rfl⟩ := g; exact Sweep.plugL _ h
  | plugR h => obtain ⟨rfl,rfl⟩ := g; exact Sweep.plugR _ h
  | route _ => obtain ⟨_,_,s,r,rfl⟩ := g; exact Sweep.perm r s
  | returnRoute h => obtain ⟨rfl,rfl⟩ := g; exact read_one.mpr ⟨h,rfl⟩
  | pad => obtain ⟨_,_,s,rfl,rfl⟩ := g; exact Sweep.gap _ s
  | returnPad => exact read_one.mpr g
  | par => obtain ⟨_,_,s,_,_,_,rfl,rfl,rfl⟩ := g; exact Sweep.par s
  | returnPar =>
    obtain ⟨rfl,rfl⟩ := g
    exact read_one.mpr ⟨_,_,_,rfl,rfl,rfl⟩
  | add h => obtain ⟨_,_,s,_,_,_,_,rfl,j,rfl,rfl⟩ := g; exact Sweep.sum h j s
  | returnAdd h =>
    obtain ⟨rfl,rfl⟩ := g
    exact read_one.mpr ⟨_,_,_,_,rfl,h,rfl,rfl⟩
  | split h => exact Sweep.split h g
  | mix _ _ =>
    obtain ⟨_,_,_,_,a,b,t⟩ := g
    exact Sweep.mix a b t
  | tensor _ _ =>
    obtain ⟨_,_,_,_,a,b,_,_,_,_,_,_,rfl,rfl,rfl,w⟩ := g
    exact Sweep.tensor a b w
  | fire h _ _ =>
    obtain ⟨_,_,_,_,a,b,_,_,_,_,rfl,rfl,w⟩ := g
    exact Sweep.fire h a b w
  | combine => exact read_two.mpr g
  | rebuild =>
    obtain ⟨_,_,⟨z,rfl,t⟩,u,a,b,c,d,eq,rfl,i,j,h,s,rfl,F⟩ := g
    have := (List.cons.inj eq).1
    subst u
    exact read_two.mpr ⟨_,_,_,_,_,_,rfl,rfl,rfl,a,b,c,d,t,i,j,h,s,rfl,F⟩
  | join => obtain ⟨rfl,rfl⟩ := g; exact ⟨_,rfl,.join ..⟩
  | brokenL =>
    obtain ⟨_,_,⟨_,c⟩,_,rfl,rfl⟩ := g
    exact ⟨_,rfl,.left _ (c (Set.subset_univ _))⟩
  | brokenR =>
    obtain ⟨_,_,⟨_,c⟩,_,rfl,rfl⟩ := g
    exact ⟨_,rfl,.right _ (c (Set.subset_univ _))⟩
  | delete z => exact ⟨g.1,fun h => g.2 (z.safe h (survivor_greatest _ _).1)⟩
  | clear c d =>
    obtain ⟨rfl,rfl⟩ := g
    refine ⟨rfl,fun a => ?_⟩
    have eq := Set.Subset.antisymm ((survivor_greatest _ _).2 _ c) a
    rw [eq] at d
    exact d
  | dropL | dropR => obtain ⟨rfl,rfl⟩ := g; exact read_one.mpr ⟨rfl,rfl,rfl⟩
  | weave i j h s =>
    obtain ⟨rfl,F⟩ := g
    exact read_one.mpr ⟨_,_,_,_,_,rfl,rfl,i,j,h,s,rfl,F⟩
  | firstL =>
    obtain ⟨p,q,a,b,c,t,i,j,rfl,g,F,G⟩ := read_expose g
    exact read_two.mpr ⟨_,_,_,_,rfl,rfl,_,_,p,q,a,b,c,g,rfl,.inl t,i,j,rfl,F,G⟩
  | firstR =>
    obtain ⟨p,q,a,b,c,t,i,j,rfl,g,F,G⟩ := read_expose g
    exact read_two.mpr ⟨_,_,_,_,rfl,rfl,_,_,q,p,b,a,c,g,rfl,.inr t,j,i,rfl,F,G⟩
  | second => obtain ⟨_,_,h,k⟩ := g; exact read_one.mpr ⟨_,_,_,_,rfl,h,k⟩
  | «seal» i j h => exact read_one.mpr ⟨_,_,_,_,_,rfl,rfl,i,j,h,read_collect.mp g⟩
  | again => exact read_one.mpr g
  | nil => obtain ⟨rfl,rfl⟩ := g; exact ⟨rfl,.nil⟩
  | merge a =>
    obtain ⟨_,_,⟨rfl,f⟩,rfl,rfl⟩ := g
    exact ⟨rfl,.cons a f⟩
  | push => exact read_one.mpr g

theorem Tick.back {a b : Panel} (h : Tick a b) (g : Reads b p k) : Reads a p k := by
  induction h generalizing p k with
  | root i => exact i.back g
  | one _ ih =>
    obtain ⟨l,d,s,t⟩ := g
    exact ⟨l,d,ih s,t⟩
  | left _ ih =>
    obtain ⟨l,d,m,e,s,t,w⟩ := g
    exact ⟨l,d,m,e,ih s,t,w⟩
  | right _ ih =>
    obtain ⟨l,d,m,e,s,t,w⟩ := g
    exact ⟨l,d,m,e,s,ih t,w⟩

theorem steps_back {a b : Panel} (h : Steps a b) (g : Reads b p k) : Reads a p k := by
  induction h with
  | refl => exact g
  | tail _ e ih => exact ih (e.back g)

theorem steps_iff :
    Steps (.cut (rank x.ty) x l y m) (.val p q) ↔ Calculate graphs x l y m p q := by
  refine ⟨fun h => ?_,calculate_steps⟩
  rw [graph_forest]
  exact steps_back h (p:=p) (k:=q) ⟨rfl,rfl⟩

theorem loss_iff : Steps (.loss x l Set.univ) (.val m []) ↔ Prune x l m := by
  refine ⟨fun h => ?_,fun g => clear_steps g (Set.subset_univ _)⟩
  exact (steps_back h (p:=m) (k:=[]) ⟨rfl,rfl⟩).2 (Set.subset_univ _)

end PWS.LKStar.Units.Structural.Elementary
