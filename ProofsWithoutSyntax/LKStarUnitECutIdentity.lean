import ProofsWithoutSyntax.LKStarUnitECutRebase

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Atomic

open PWS.LKStar.Units.Image Graph
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)
open Ports (flip)

set_option linter.concreteInstances false
attribute [local instance] wide

variable {L R L' R' : Port} {Ω : ASeq}

/-! ## Literal identities on either side -/

variable {y : Addr}

def toLeft (L R : Port) : Wires L R → L.ι :=
  Sum.elim Subtype.val (fun p => p.1.val)

def Identity.toLeftEquiv (d : Identity R y) (L : Port) : Wires L R ≃ L.ι :=
  Equiv.ofBijective (toLeft L R) (by
    constructor
    · rintro (i|⟨i,u⟩) (j|⟨j,v⟩) e <;> change i.val = j.val at e
      · exact congrArg Sum.inl (Subtype.ext e)
      · exact (i.property (e.symm ▸ j.property)).elim
      · exact (j.property (e ▸ i.property)).elim
      · exact congrArg Sum.inr (Prod.ext (Subtype.ext e) (d.single.elim _ _))
    · intro i
      by_cases m : L.used i
      · exact ⟨.inr (⟨i,m⟩,d.live.some.val),rfl⟩
      · exact ⟨.inl ⟨i,m⟩,rfl⟩)

lemma right_unit_proj (h : Frame L R Ω) (d : Identity R y) (w : Ends L R) :
    proj L R w = .inl (toLeft L R w.1,w.2) ∨
    (L.atRoot (toLeft L R w.1,w.2) ∧ ∃ q, proj L R w = .inr q) := by
  rcases w with ⟨i|⟨i,j⟩,b⟩
  · exact .inl rfl
  by_cases m : R.atRoot (j,b)
  · exact .inl (proj_hit i m)
  have n : b ≠ R.s := by intro e; subst b; exact m (d.hit j)
  have e : b = L.s := by rw [h.sign] at n; cases b <;> cases k : L.s <;> simp_all
  subst b
  exact .inr ⟨i.property,_,proj_cp i m⟩

/-- Identity on the copied side, including the erasing orientation
when the opposite port is unhit. -/
theorem right_identity (h : Frame L R Ω) (d : Identity R y) (ok : Allowed L R) :
    Retained L (compose h ok) (move L.x y) := by
  apply retained_of_wires h ok L _ (d.toLeftEquiv L)
  · rintro (i|⟨i,j⟩)
    · rfl
    · change R.d.name j = L.d.name i.val
      rw [Port.hit_name i,Port.hit_name ⟨j,d.hit j⟩,h.atom]
  · intro u v
    change (graphOf L R).Adj u v ↔ L.g.Adj (toLeft L R u.1,u.2) (toLeft L R v.1,v.2)
    rw [adj_def]
    rcases right_unit_proj h d u with e|⟨a,⟨i,x⟩,e⟩ <;>
      rcases right_unit_proj h d v with f|⟨b,⟨j,z⟩,f⟩ <;> rw [e,f]
    · rfl
    · exact iff_of_false id (fun k => Port.isolated b k.symm)
    · exact iff_of_false id (Port.isolated a)
    · exact iff_of_false (fun t => d.noEdge x z t.2) (Port.isolated a)
  · intro w l
    rcases right_unit_proj h d w.val with e|⟨a,⟨i,x⟩,e⟩
    · rw [h.left_tip e l]
      exact located_out l (proj_left h e) _
    · rw [h.right_tip e ((live_right e).mp w.property)]
      exact located_hit h d l a _ (proj_right e).1 _

def Identity.toRightEquiv (d : Identity L y) (R : Port) : Wires L R ≃ R.ι where
  toFun := Sum.elim (fun i => False.elim (i.property (d.hit i.val))) Prod.snd
  invFun := fun j => .inr (d.live.some,j)
  left_inv := by
    rintro (i|⟨i,j⟩)
    · exact (i.property (d.hit i.val)).elim
    · exact congrArg Sum.inr (Prod.ext (d.eq _ _) rfl)
  right_inv := fun _ => rfl

lemma copy_induced (i : L.Hit) (x z : R.T) :
    (graphOf L R).Adj (cp i x) (cp i z) ↔ R.g.Adj x z := by
  rw [adj_def]
  by_cases a : R.atRoot x
  · rw [proj_hit i a]
    refine iff_of_false ?_ (Port.isolated a)
    by_cases b : R.atRoot z
    · rw [proj_hit i b,(Port.root_info a).2,(Port.root_info b).2]
      exact L.g.irrefl
    rw [proj_cp i b]
    exact id
  rw [proj_cp i a]
  by_cases b : R.atRoot z
  · rw [proj_hit i b]
    exact iff_of_false id (fun t => Port.isolated b t.symm)
  rw [proj_cp i b]
  exact and_iff_right rfl

theorem left_identity (h : Frame L R Ω) (d : Identity L y) (ok : Allowed L R) :
    Retained R (compose h ok) (move R.x y) := by
  apply retained_of_wires h ok R _ (d.toRightEquiv R)
  · rintro (i|⟨i,j⟩)
    · exact (i.property (d.hit i.val)).elim
    · rfl
  · rintro ⟨i|⟨i,x⟩,b⟩ ⟨j|⟨j,z⟩,c⟩
    · exact (i.property (d.hit i.val)).elim
    · exact (i.property (d.hit i.val)).elim
    · exact (j.property (d.hit j.val)).elim
    cases d.eq i j
    exact copy_induced (R:=R) i (x,b) (z,c)
  · rintro ⟨⟨i|⟨i,j⟩,b⟩,m⟩ l
    · exact (i.property (d.hit i.val)).elim
    change Located _ (R.tip ⟨(j,b),l⟩) (h.tip ⟨cp i (j,b),m⟩)
    by_cases k : R.atRoot (j,b)
    · rw [h.left_tip (w:=⟨cp i (j,b),m⟩) (proj_hit i k) (Port.hit_live i b)]
      exact located_hit h.swap d l k _ (proj_left h (proj_hit i k)) _
    rw [h.right_tip (w:=⟨cp i (j,b),m⟩) (proj_cp i k) l]
    exact located_out l k _

/-- The exact residual sequent for disjoint surviving contexts. -/
def residual (P : Port) : ASeq := fun z => if z = P.x then none else P.Γ z

def output (L R : Port) : ASeq := Perm.mixOp (residual L) (residual R)

lemma output_frame (a : L.a = R.a) (s : R.s = !L.s)
    (d : Perm.Disj (residual L) (residual R)) : Frame L R (output L R) where
  atom := a
  sign := s
  left := by
    intro z n m
    rw [output,Perm.mixOp,Perm.or_eq_left ((d z).resolve_left (by simp [residual,n,m]))]
    simp [residual,n]
  right := by
    intro z n m
    rw [output,Perm.mixOp,Perm.or_eq_right ((d z).resolve_right (by simp [residual,n,m]))]
    simp [residual,n]
  apart := by
    intro z n m p q
    have e := d z
    simp [residual,n,m,p,q] at e
  cover := by
    intro z k
    by_contra c
    push Not at c
    have l : residual L z = none := by
      by_cases n : z = L.x
      · simp [residual,n]
      simp [residual,n,c.1 n]
    have r : residual R z = none := by
      by_cases n : z = R.x
      · simp [residual,n]
      simp [residual,n,c.2 n]
    exact k (by simp [output,Perm.mixOp,l,r])

/-- At least one of the oriented cuts is always available. This holds
for arbitrary unit Annals inputs, inside or outside the images. -/
theorem atomic_total (h : Frame L R Ω) :
    ∃ Z : Annals Ω, (∃ ok, Z = compose h ok) ∨ (∃ ok, Z = compose h.swap ok) := by
  rcases choose_side L R with l|r
  · exact ⟨_,.inl ⟨l,rfl⟩⟩
  · exact ⟨_,.inr ⟨r,rfl⟩⟩

end PWS.LKStar.Units.Structural.Atomic
