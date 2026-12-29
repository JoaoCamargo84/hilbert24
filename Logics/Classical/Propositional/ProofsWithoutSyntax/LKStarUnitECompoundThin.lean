import ProofsWithoutSyntax.LKStarUnitECompoundFold

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Compound

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val NetAt)

/-! ## Inducing a subgraph on whole wires

For each tensor witness the selected wires must meet either both inputs
or neither. This condition is closed under arbitrary unions. The tree
calculation below descends through sums, forks and defaults. A truth
leaf is one named vertex and makes no demand. -/

open Cell
variable {ι : Type} {A B : Formula} {x y z : Cell ι} {l m : Row ι} {K : Set ι}

def touches (K : Set ι) (g : Graph ι) := (keep K g).Active

def demands : (A : Formula) → Tree ι A → Set (Graph ι × Graph ι)
  | .lit ..,_ | .top,_ => ∅
  | .bot,s => nomatch s
  | .conj A B,s => {p | ∃ t ∈ s.terms, p = (extract A t.1,extract B t.2) ∨
      p ∈ demands A t.1 ∨ p ∈ demands B t.2}
  | .disj A _,.left a => demands A a
  | .disj _ B,.right b => demands B b
  | .disj A B,.both a b => demands A a ∪ demands B b

def Cell.need : Cell ι → Set (Graph ι × Graph ι)
  | gap _ => ∅
  | hit a => demands a.1 a.2

def Balanced (K : Set ι) (x : Cell ι) : Prop :=
  ∀ p ∈ x.need, touches K p.1 ↔ touches K p.2

def ClosedAway (x : Cell ι) (l : Row ι) (K : Set ι) :=
  ¬ touches K x.draw ∧ ∀ y ∈ l, Balanced K y

def survivor (x : Cell ι) (l : Row ι) : Set ι :=
  {i | ∃ K, ClosedAway x l K ∧ i ∈ K}

lemma survivor_touch (x : Cell ι) (l : Row ι) (g : Graph ι) :
    touches (survivor x l) g ↔ ∃ K, ClosedAway x l K ∧ touches K g := by
  constructor
  · rintro ⟨u,m⟩
    obtain ⟨a,K,d,b⟩ := keep_token.mp m
    exact ⟨K,d,u,keep_token.mpr ⟨a,b⟩⟩
  · rintro ⟨K,d,u,m⟩
    obtain ⟨a,b⟩ := keep_token.mp m
    exact ⟨u,keep_token.mpr ⟨a,K,d,b⟩⟩

theorem survivor_greatest (x : Cell ι) (l : Row ι) :
    ClosedAway x l (survivor x l) ∧ ∀ K, ClosedAway x l K → K ⊆ survivor x l := by
  refine ⟨⟨?_,?_⟩,fun K d i m => ⟨K,d,m⟩⟩
  · rw [survivor_touch]
    exact fun ⟨_,d,t⟩ => d.1 t
  · intro y m p h
    rw [survivor_touch,survivor_touch]
    exact ⟨fun ⟨J,d,t⟩ => ⟨J,d,(d.2 y m p h).mp t⟩,fun ⟨J,d,t⟩ => ⟨J,d,(d.2 y m p h).mpr t⟩⟩

/-- Simultaneous pruning on raw trees, and the graph equality it realizes. -/
inductive Slice (K : Set ι) : Cell ι → Cell ι → Prop
  | gap (A : Formula) : Slice K (.gap A) (.gap A)
  | lit (a : ℕ) (b : Bool) (i : ι) : Slice K (hit (atom a b i))
      (if i ∈ K then hit (atom a b i) else .gap (lit a b))
  | one (i : ι) : Slice K (hit (truth i))
      (if i ∈ K then hit (truth i) else .gap top)
  | par {a b c d} : Slice K a c → Slice K b d → Slice K (par a b) (par c d)
  | tensor {a b c d : Val ι} : Slice K (hit a) (hit c) → Slice K (hit b) (hit d) →
      Slice K (hit (Perm.andVal a b)) (hit (Perm.andVal c d))
  | drop {a b : Val ι} : Slice K (hit a) (.gap a.1) → Slice K (hit b) (.gap b.1) →
      Slice K (hit (Perm.andVal a b)) (.gap (conj a.1 b.1))
  | plus {a b c d e f} : AddCell a b c → AddCell d e f → Slice K a d → Slice K b e →
      Slice K c f

theorem Slice.spec (s : Slice K x y) : y.ty = x.ty ∧ y.draw = keep K x.draw := by
  induction s with
  | gap A => exact ⟨rfl,(keep_empty K).symm⟩
  | lit a b i =>
    by_cases m : i ∈ K <;> simp [m,Cell.draw,graph_atom]; rfl
  | one i =>
    have e : graph (truth i) = point i false := by
      simp only [graph,truth,extract,Expansion.one,collect_one]
    by_cases m : i ∈ K <;> simp [m,Cell.draw,e]; rfl
  | par _ _ l r => simp [par_draw,l.1,l.2,r.1,r.2]
  | tensor _ _ l r =>
    exact ⟨congrArg₂ conj l.1 r.1,by
      simp only [Cell.draw,graph_and,keep_fork] at l r ⊢
      rw [l.2,r.2]⟩
  | drop _ _ l r =>
    refine ⟨rfl,?_⟩
    simp only [Cell.draw,graph_and,keep_fork] at l r ⊢
    rw [← l.2,← r.2]; rfl
  | plus a b _ _ l r =>
    exact ⟨b.types.2.trans (l.1.trans a.types.2.symm),by rw [b.draw,l.2,r.2,a.draw,keep_merge]⟩

end PWS.LKStar.Units.Structural.Compound
