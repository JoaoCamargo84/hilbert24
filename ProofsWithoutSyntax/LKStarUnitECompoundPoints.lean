import ProofsWithoutSyntax.LKStarUnitECompoundBoard

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Compound

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val NetAt)
open PWS.LKStar.Units.Image (Site Annals JoinOK UnitOK Covers joins pairs singles signing)
open PWS.LKStar.Units.Structural.Image (HasConj HasTensor)

namespace Examples

open Cell
open PWS.LKStar.Units.Structural.Atomic (StrongAt WeakFree FullFree)

/-! ## Explicit literal computations, with transported empty slots -/

abbrev pos (a i : ℕ) : Slot := hit (atom a false i)
abbrev neg (a i : ℕ) : Slot := hit (atom a true i)
abbrev pp := pos 0
abbrev pn := neg 0
abbrev qp := pos 1
abbrev qn := neg 1
abbrev P := lit 0 false
abbrev Q := lit 1 false
abbrev PQ (i j : ℕ) : Slot := hit (Perm.andVal (atom 0 false i) (atom 1 false j))
abbrev rest (x y : Slot) : Ticket := ((x,false),some y)
abbrev marked (x : Slot) : Ticket := ((x,true),none)

variable {R : Cut} {A : Formula} {x z : Slot} {f l d : Rows} {w : Marks}

lemma front (h : Sweep forest R A z f w l d) (Δ : Seq) :
    Sweep forest R A z f (quiet (blanks Δ) ++ w) (blanks Δ ++ l) d := by
  induction Δ with
  | nil => exact h
  | cons b _ ih => exact .gap b ih

lemma back (h : Sweep forest R A z f w l d) (e : ctx l = ctx (stay w)) (Δ : Seq) :
    Sweep forest R A z f (w ++ quiet (blanks Δ)) (l ++ blanks Δ) d := by
  obtain ⟨a,ga,ha,ea⟩ := get_tickets e
  obtain ⟨b,gb,hb,eb⟩ := get_tickets (l:=blanks Δ) (w:=quiet (blanks Δ)) (by rw [stay_quiet])
  refine .perm ?_ (front h Δ)
  exact ⟨b ++ a,a ++ b,List.perm_append_comm,
    fun v m => (List.mem_append.mp m).elim (gb v) (ga v),
    by simp [ha,hb],by simp [ha,hb],by simp [ea,eb],by simp [ea,eb]⟩

lemma plug (a i j n : ℕ) (Δ : Seq) (l : Rows) :
    run forest (n+1) (pos a i) (neg a i :: blanks Δ) (neg a j) l
      (neg a j :: blanks Δ) l := by
  refine Round.left (by simp [Cell.val]) (by simp [Cell.val]) ⟨True.intro,?_⟩
  exact back (Sweep.plugL (o:=forest) (R:=run forest n) (z:=neg a j) (f:=l)
    (a:=a) i rfl) rfl Δ

lemma plugNeg (a i j n : ℕ) (l : Rows) :
    run forest (n+1) (neg a i) [pos a i] (pos a j) l [pos a j] l := by
  refine Round.left (by simp [Cell.val]) (by simp [Cell.val]) ⟨True.intro,?_⟩
  exact .perm (w:=[(pos a i,false),(neg a i,true)])
    ⟨[rest (pos a i) (pos a j),marked (neg a i)],_,.swap _ _ [],
      by simp [rest,marked,Fits,pos,Cell.ty,atom],rfl,rfl,rfl,rfl⟩ (.plugR i rfl)

lemma fold_nil_left (l : Rows) : Fold (blanks (ctx l)) l l := by
  induction l with
  | nil => exact .nil
  | cons x l ih => exact .cons (.left x) ih

lemma fold_nil_both (Δ : Seq) :
    Fold (blanks (ι:=ℕ) Δ) (blanks Δ) (blanks Δ) := by
  simpa only [ctx_blanks] using fold_nil_left (blanks Δ)

lemma zero_ax (a i : ℕ) {A : Formula} {z : Slot} {R : Cut} {f : Rows} :
    Sweep forest R A z f [(pos a i,false),(neg a i,false)]
      [pos a i,neg a i] (blanks (ctx f)) := .ax a i

lemma zero_rev (a i : ℕ) {A : Formula} {z : Slot} {R : Cut} {f : Rows} :
    Sweep forest R A z f [(neg a i,false),(pos a i,false)]
      [neg a i,pos a i] (blanks (ctx f)) := by
  refine .perm ?_ (zero_ax a i)
  exact ⟨[rest (pos a i) (pos a i),rest (neg a i) (neg a i)],_,.swap _ _ [],
    by simp [rest,Fits],rfl,rfl,rfl,rfl⟩

lemma pq_sound (i j : ℕ) (e : i ≠ j) : Sound [PQ i j,pn i,qn j] := by
  apply Sound.tensor (l:=[pn i]) (m:=[qn j]) (Sound.ax 0 i) (Sound.ax 1 j)
  simp [Multiset.disjoint_left,ends,bag,live,Cell.val,pn,qn,neg,e]


end Examples

end PWS.LKStar.Units.Structural.Compound
