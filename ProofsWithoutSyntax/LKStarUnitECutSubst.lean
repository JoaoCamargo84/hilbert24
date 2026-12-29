import ProofsWithoutSyntax.LKStarUnitECutDecode
import ProofsWithoutSyntax.LKStarCutGrow

/-! G7e. Literal substitution on raw expansion forests with units.

Truth leaves store names of singletons. Those names never occur at the
cut literal, so a truth leaf is only renamed on the left and gets one
fresh name per copy on the right. The graph lemmas of G8a do not mention
labels and are used unchanged. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Atomic

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Image (Site Annals Signing row)
open PWS.LKStar.Units.Structural.Perm (Addr ASeq NetAt Val PT)
open PWS.LKStar.Image (hit Represents recs Piece)
open PWS.LKStar.Atomic (expand Grows Tracks grows_empty grows_merge grows_fork grows_collect
  grows_point merge_nil nil_merge)

variable {ι κ μ : Type}

/-! ## Syntax only

No graph, proof search or recovered forest occurs in these definitions. -/

def terms : Option (Val ι) → Multiset ι
  | some ⟨.lit _ _,s⟩ => Expansion.terms s
  | _ => 0

/-- Simultaneous replacement of the names at literal and truth leaves. -/
def grow (f : ι → Expansion μ) : (A : Formula) → Tree ι A → Tree μ A
  | .lit ..,s => expand s f
  | .top,s => expand s f
  | .bot,s => nomatch s
  | .conj A B,s => Expansion.map (fun t => (grow f A t.1,grow f B t.2)) s
  | .disj A _,.left t => .left (grow f A t)
  | .disj _ B,.right t => .right (grow f B t)
  | .disj A B,.both t u => .both (grow f A t) (grow f B u)

/-- Contraction over all formulas, descending through disjunctions. Truth
contributes the sum of both multiplicities. Falsehood has no tree. -/
def glue : (A : Formula) → Tree μ A → Tree μ A → Tree μ A
  | .lit ..,s,t => Expansion.plus s t
  | .top,s,t => Expansion.plus s t
  | .bot,s,_ => nomatch s
  | .conj ..,s,t => Expansion.plus s t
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

theorem extract_glue (A : Formula) (s t : Tree μ A) :
    extract A (glue A s t) = merge (extract A s) (extract A t) := by
  induction A with
  | bot => cases s
  | lit | top | conj => simp [glue,Expansion.plus,extract,collect_add]
  | disj A B i j =>
    cases s <;> cases t <;>
      simp only [glue,extract,PWS.LKStar.Weak.Full.merge_fork_or,merge_nil,nil_merge,i,j]

/-! ## Pulling back a piece -/

variable {G : SimpleGraph (Token ι)} {H : SimpleGraph (Token μ)}
  {P : Token ι → Path → Prop} {f : Token μ → Token ι → Prop}

theorem grows_extract (c : PWS.LKStar.Atomic.Copies G H P f) (δ : ι → Expansion μ)
    (A : Formula) (s : Tree ι A) :
    Grows G H δ f (extract A s) (extract A (grow δ A s)) := by
  have base (s : Expansion ι) (b : Bool) : Grows G H δ f
      (collect s.terms (fun i => point i b))
      (collect (expand s δ).terms (fun j => point j b)) := by
    have e (l : Multiset ι) :
        collect (l.bind (fun i => (δ i).terms)) (fun j => point j b) =
        collect l (fun i => collect (δ i).terms (fun j => point j b)) := by
      simp [collect,Multiset.bind_assoc]
    change Grows G H δ f _ (collect (s.terms.bind _) _)
    rw [e]
    exact grows_collect c _ (fun i => grows_point c δ i b)
  induction A with
  | bot => cases s
  | lit a b => exact base s b
  | top => exact base s false
  | conj A B l r =>
    simp only [grow,extract,Expansion.map]
    have e {α β : Type} (l : Multiset α) (a : α → β) (F : β → Graph μ) :
        collect (l.map a) F = collect l (fun i => F (a i)) := by
      simp [collect,Multiset.bind_map]
    rw [e]
    exact grows_collect c _ (fun w => grows_fork c (l w.1) (r w.2) true)
  | disj A B l r =>
    cases s with
    | left a => exact grows_fork c (l a) grows_empty false
    | right b => exact grows_fork c grows_empty (r b) false
    | both a b => exact grows_fork c (l a) (r b) false

end PWS.LKStar.Units.Structural.Atomic
