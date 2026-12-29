import ProofsWithoutSyntax.LKStarCutImage
import ProofsWithoutSyntax.LKStarFDE

noncomputable section
open scoped Classical

namespace PWS.LKStar.Atomic

open Image Graph
open Weak (Site target)
open Perm (Addr ASeq)
open Ports (flip)

variable {L R L' R' : Port} {Ω : ASeq}

/-! ## Syntax only

The operations in this section use raw typed forests. No graph
extraction, proof search or recovered forest occurs in their definitions.
The predicate D is a name for the support of the left literal multiset.
It lets the caller choose a definitionally convenient output type. -/

open Perm (Val NetAt)

variable {ι κ μ : Type}

def terms : Option (Val ι) → Multiset ι
  | some ⟨.lit _ _,s⟩ => s.terms
  | _ => 0

def expand (s : Expansion ι) (f : ι → Expansion μ) : Expansion μ :=
  ⟨s.terms.bind (fun i => (f i).terms),by
    obtain ⟨i,m⟩ := Multiset.exists_mem_of_ne_zero s.nonempty
    obtain ⟨j,n⟩ := Multiset.exists_mem_of_ne_zero (f i).nonempty
    have mx : j ∈ s.terms.bind (fun i => (f i).terms) := Multiset.mem_bind.mpr ⟨i,m,n⟩
    intro e
    simp [e] at mx⟩

/-- Simultaneous atom substitution. The same operation with singleton
sums gives the separate fresh copies on the right. -/
def grow (f : ι → Expansion μ) : (A : Formula) → Tree ι A → Tree μ A
  | .lit ..,s => expand s f
  | .conj A B,s => s.map (fun t => (grow f A t.1,grow f B t.2))
  | .disj A _,.left t => .left (grow f A t)
  | .disj _ B,.right t => .right (grow f B t)
  | .disj A B,.both t u => .both (grow f A t) (grow f B u)

/-- Contraction over all formulas by descending through disjunctions.
A missing branch stays missing precisely when absent in both inputs. -/
def glue : (A : Formula) → Tree μ A → Tree μ A → Tree μ A
  | .lit ..,s,t => s.plus t
  | .conj ..,s,t => s.plus t
  | .disj A _,.left s,.left t => .left (glue A s t)
  | .disj ..,.left s,.right v => .both s v
  | .disj A _,.left s,.both t v => .both (glue A s t) v
  | .disj ..,.right u,.left t => .both t u
  | .disj _ B,.right u,.right v => .right (glue B u v)
  | .disj _ B,.right u,.both t v => .both t (glue B u v)
  | .disj A _,.both s u,.left t => .both (glue A s t) u
  | .disj _ B,.both s u,.right v => .both s (glue B u v)
  | .disj A B,.both s u,.both t v => .both (glue A s t) (glue B u v)

def combineTrees {I : Type} (A : Formula) (family : I → Tree μ A) :
    List I → Option (Tree μ A)
  | [] => none
  | i :: l => some (match combineTrees A family l with
    | none => family i
    | some t => glue A (family i) t)

structure Allocation (D : ι → Prop) (N : NetAt ι) (x : Addr)
    (M : NetAt κ) (y : Addr) : Prop where
  exactHit : ∀ i, D i ↔ i ∈ terms (N x)
  allowed : ∀ i, i ∈ terms (N x) → terms (M y) ≠ 0

abbrev Out (D : ι → Prop) (κ : Type) := {i // ¬ D i} ⊕ {i // D i} × κ

variable {D : ι → Prop} {N : NetAt ι} {M : NetAt κ} {x y : Addr}

def Allocation.replace (a : Allocation D N x M y) (i : ι) : Expansion (Out D κ) :=
  if m : i ∈ terms (N x) then
    (Expansion.map (fun j => Sum.inr (⟨i,(a.exactHit i).mpr m⟩,j))
      ⟨terms (M y),a.allowed i m⟩)
  else .one (.inl ⟨i,mt (a.exactHit i).mp m⟩)

def fresh (i : {i // D i}) (j : κ) : Expansion (Out D κ) := .one (.inr (i,j))

def copied [Fintype {i // D i}] (v : Val κ) : Option (Val (Out D κ)) :=
  (combineTrees v.1 (fun i => grow (fresh (D:=D) i) v.1 v.2) Finset.univ.toList).map
    (fun t => ⟨v.1,t⟩)

/-- Remove the two specified occurrences independently. Either removed
address might also be a surviving root in the opposite premise. -/
def substitute [Fintype {i // D i}] (a : Allocation D N x M y) : NetAt (Out D κ) :=
  fun z =>
    let l := if z = x then none else N z
    let r := if z = y then none else M z
    (l.map (fun v => (⟨v.1,grow a.replace v.1 v.2⟩ : Val (Out D κ)))).or
      (r.bind (copied (D:=D)))

/-- Specialization with no external indexing predicate. -/
def substituteRaw (N : NetAt ι) (x : Addr) (M : NetAt κ) (y : Addr)
    [Fintype ι] (ok : ∀ i, i ∈ terms (N x) → terms (M y) ≠ 0) :
    NetAt (Out (fun i => i ∈ terms (N x)) κ) :=
  substitute (D:=fun i => i ∈ terms (N x)) (N:=N) (x:=x) (M:=M) (y:=y)
    ⟨fun _ => Iff.rfl,ok⟩

lemma merge_nil (g : Graph ι) : g.merge Graph.empty = g := by
  cases g; simp [merge,Graph.empty]

lemma nil_merge (g : Graph ι) : Graph.empty.merge g = g := by
  cases g; simp [merge,Graph.empty]

theorem extract_glue (A : Formula) (s t : Tree μ A) :
    extract A (glue A s t) = merge (extract A s) (extract A t) := by
  induction A with
  | lit | conj => simp [glue,Expansion.plus,extract,collect_add]
  | disj A B i j =>
    cases s <;> cases t <;>
      simp only [glue,extract,Weak.Full.merge_fork_or,merge_nil,nil_merge,i,j]

end PWS.LKStar.Atomic
