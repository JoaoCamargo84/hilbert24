import ProofsWithoutSyntax.LKStarUnitECompoundBlank
import ProofsWithoutSyntax.LKStarUnitECompoundCollapse

/-! G7e. The cut formulas without a live occurrence.

A formula is hollow when each of its slices meets ⊥. Exactly the hollow
formulas are blank in every proof, so a cut at one of them only erases. In
⊥ ∨ B a proof can hit the right disjunct and never the left one. A last
test reads the absence of twins from the rows. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Compound

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val NetAt)
open PWS.LKStar.Units.Image (Site Annals JoinOK UnitOK Plain signing)
open Cell

variable {Γ Δ Ω : ASeq} {i j z : Addr} {A B : Formula} {X : Annals Γ} {Y : Annals Δ}
  {Z : Annals Ω} {zs : List Addr} {l : Rows}

def Hollow : Formula → Prop
  | .lit .. | .top => False
  | .bot => True
  | .conj A B => Hollow A ∨ Hollow B
  | .disj A B => Hollow A ∧ Hollow B

theorem hollow_tree (A : Formula) : Hollow A ↔ IsEmpty (Tree ℕ A) := by
  induction A with
  | lit | top => exact iff_of_false id fun h => h.elim (Expansion.one (0:ℕ))
  | bot => exact iff_of_true trivial inferInstanceAs (IsEmpty Empty)
  | conj A B i j =>
    rw [Hollow,i,j]
    constructor
    · intro h
      refine ⟨fun s => ?_⟩
      change Expansion (Tree ℕ A × Tree ℕ B) at s
      obtain ⟨w,_⟩ := Multiset.exists_mem_of_ne_zero s.nonempty
      exact h.elim (fun h => h.elim w.1) (fun h => h.elim w.2)
    · intro h
      by_contra n
      obtain ⟨a,b⟩ := not_or.mp n
      obtain ⟨a⟩ := not_isEmpty_iff.mp a
      obtain ⟨b⟩ := not_isEmpty_iff.mp b
      exact h.elim (Expansion.one (a,b))
  | disj A B i j =>
    rw [Hollow,i,j]
    constructor
    · rintro ⟨a,b⟩
      refine ⟨fun s => ?_⟩
      cases s with
      | left s | both s _ => exact a.elim s
      | right s => exact b.elim s
    · exact fun h => ⟨⟨fun a => h.elim (.left a)⟩,⟨fun b => h.elim (.right b)⟩⟩

/-- A formula and its dual are not both hollow. -/
theorem hollow_dual (A : Formula) (h : Hollow A) : ¬ Hollow A.dual := by
  induction A with
  | lit | top => exact h.elim
  | bot => exact id
  | conj A B i j => exact fun k => h.elim (fun h => i h k.1) (fun h => j h k.2)
  | disj A B i j => exact fun k => k.elim (i h.1) (j h.2)

/-- Every other formula is hit by some proof. -/
theorem hollow_live (A : Formula) (h : ¬ Hollow A) :
    ∃ (t : Tree ℕ A) (l : Rows), Sound (hit ⟨A,t⟩ :: l) := by
  induction A with
  | lit a b =>
    cases b
    · exact ⟨(atom a false 0).2,_,Sound.ax a 0⟩
    · exact ⟨(atom a true 0).2,_,(Sound.ax a 0).perm (.swap ..)⟩
  | top => exact ⟨(truth 0).2,_,Sound.one 0⟩
  | bot => exact (h trivial).elim
  | conj A B i j =>
    obtain ⟨a,b⟩ := not_or.mp h
    obtain ⟨s,l,k⟩ := i a
    obtain ⟨t,m,n⟩ := j b
    exact ⟨_,_,(k.tagged inj_even).tensor (n.tagged inj_odd)
      (apart (hit ⟨A,s⟩ :: l) (hit ⟨B,t⟩ :: m))⟩
  | disj A B i j =>
    by_cases a : Hollow A
    · obtain ⟨t,l,k⟩ := j fun b => h ⟨a,b⟩
      exact ⟨.right t,l,Sound.closePar (k.gap A)⟩
    · obtain ⟨s,l,k⟩ := i a
      exact ⟨.left s,l,Sound.closePar ((k.gap B).perm (.swap ..))⟩

/-- An occurrence of a hollow formula is blank in the image of full LK. -/
theorem hollow_blank (a : Target Γ) (h : JoinOK X) (e : Γ i = some A) (d : Hollow A) :
    Blank X i := by
  obtain ⟨zs,m⟩ := enumerate_first a e
  obtain ⟨x,l,v,_⟩ := present_head a.inc m h
  apply v.blank.mp
  cases x with
  | gap => rfl
  | hit u =>
    have k : some A = some u.1 := e.symm.trans (List.cons.inj v.1).1
    obtain rfl := Option.some.inj k
    exact ((hollow_tree u.1).mp d).elim u.2

/-- A cut at a hollow formula keeps the premise holding it. It can keep
the other premise as well when that port is blank. -/
theorem hollow_cut (f : Frame Γ Δ Ω i j A) (a : Target Γ) (b : Target Δ)
    (hx : JoinOK X) (hy : JoinOK Y) (d : Hollow A) :
    Reduce f X Y Z ↔ Keeps X Z ∨ Blank Y j ∧ Keeps Y Z := by
  have n := hollow_blank a hx f.first d
  rw [erase_only f a b hx hy (.inl n)]
  exact or_congr (and_iff_right n) Iff.rfl

/-! ## The disjunction ⊥ ∨ B -/

lemma no_zero (X : Annals Γ) (x : X.W) : (X.h x).label ≠ .zero := by
  obtain ⟨d⟩ := signing X
  rw [d.label x]
  cases a : d.name (d.e x).1 <;> cases b : (d.e x).2 <;> simp [unitLabel,a,b]

/-- Every vertex of an occurrence of ⊥ ∨ B lies in B. -/
theorem guarded (e : Γ i = some (disj bot B)) (x : X.W) (h : (X.h x).z = i) :
    ∃ s, (X.h x).path = true :: s := by
  have n := no_zero X x
  revert n
  generalize X.h x = u at h ⊢
  obtain ⟨z,A,m,v⟩ := u
  change z = i at h
  subst z
  obtain rfl := Option.some.inj (e.symm.trans m)
  intro n
  rcases v with v|v
  · exact (n rfl).elim
  · exact ⟨_,rfl⟩

/-! ## Twins on rows -/

/-- With one vertex at most in each family of a ⊤ leaf there are no twins. -/
theorem plain_rows (hi : Perm.Incomp Γ) (e : Enumerates Γ zs) (v : View X zs l) (s : Sound l)
    (h : ∀ a ∈ live l, ∀ p ∈ panels a.1 a.2, Multiset.card p ≤ 1) : Plain X := by
  obtain ⟨t,N,d,p⟩ := v
  obtain ⟨x,dx⟩ := p.drawn
  obtain ⟨name,r⟩ := d.ready e.1 (d.incomp t hi) s
  have sub (z a) (h : N z = some a) := d.sub t h
  intro u v w
  obtain ⟨z,a,o,_,⟨n,_⟩|⟨_,su,p,mp,mu⟩⟩ := family_or dx sub u
  · exact (n w.1).elim
  · obtain ⟨sv,mv⟩ := (dx.twin r.distinct sub o mp mu su v).mp w
    have live : a ∈ live l := by
      rw [← d.active_live]
      refine List.mem_filterMap.mpr ⟨z,?_,o⟩
      exact ((d.active_enum e.1).2 z).mpr (by rw [o]; simp)
    obtain ⟨c,hc⟩ := Multiset.card_eq_one.mp
      (le_antisymm (h a live p mp) (Multiset.card_pos_iff_exists_mem.mpr ⟨_,mu⟩))
    rw [hc,Multiset.mem_singleton] at mu mv
    exact dx.inj (Prod.ext (mu.trans mv.symm) (su.trans sv.symm))

end PWS.LKStar.Units.Structural.Compound
