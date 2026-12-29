import ProofsWithoutSyntax.LKStarUnitEElementaryTransport

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Elementary

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val)
open PWS.LKStar.Units.Structural.Compound Cell
open PWS.LKStar.Units.Structural.CutTree (Node State Diagram Same)
open PWS.LKStar.CutTree (Touch)
open PWS.LKStar.Units.Image (Site Annals Drop Drops Plain JoinOK UnitOK Collapse)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)

/-! # Naming the internal vertices

The syntax gives private coordinates, including the tokens held in
suspended links. A physical vertex name is arbitrary. An address in
storage includes its slot and its position in the multiset of records.
This also distinguishes repeated records in an open fragment. -/

def Link.cells : Link → Rows
  | .route w t => input w ++ input t
  | .push x => [x]
  | .again f | .dropL _ f _ | .dropR _ _ f => f
  | .wait _ _ _ _ _ _ y m => y :: m
  | _ => []

def Branch.cells : Branch → Rows
  | .fire _ z f => z :: f
  | _ => []

/-- Include read-only storage. A mask disables ends in place until clear. -/
def Panel.cells : Panel → Rows
  | .val l d => l ++ d
  | .cut _ x l y m | .joint x l y m => (x::l) ++ (y::m)
  | .send _ _ z f w => z :: (f ++ input w)
  | .zip p l m => p ++ l ++ m
  | .loss x l _ => x::l
  | .one o a => o.cells ++ a.cells
  | .two o a b => o.cells ++ a.cells ++ b.cells

abbrev Index (p : Panel) :=
  Σ i : Fin p.cells.length, Fin (p.cells.get i).draw.vertices.card

def record (p : Panel) (v : Index p) : Token ℕ × PWS.LKStar.Path :=
  let r := (p.cells.get v.1).draw.vertices
  r.toList.get ⟨v.2.val,by simp [r]⟩

def Box.Store : Box → Type
  | .chart _ _ a => Index a
  | .copies b r => b.L.T ⊕ b.R.T ⊕ {v // b.installed r v}
  | .graph U => U.W

theorem Box.finite (b : Box) : Finite b.Store := by
  cases b <;> unfold Store <;> infer_instance

variable {V E : Type} [Fintype V] {D : Diagram V E}

abbrev Shell (s : State D) :=
  Σ q : PWS.LKStar.CutTree.Component D.d s.todo, (s.current q).X.W

def Store : Config D → Type
  | .stable s => Shell s
  | .active s _ b => Shell s ⊕ b.Store

lemma finite_shell (s : State D) : Finite (Shell s) := by
  let _ := PWS.LKStar.CutTree.blocks_finite D.d s.todo
  unfold Shell
  infer_instance

theorem finite_store (X : Config D) : Finite (Store X) := by
  cases X with
  | stable s => exact finite_shell s
  | active s e b =>
    let _ := @Fintype.ofFinite (Shell s) (finite_shell s)
    let _ := @Fintype.ofFinite b.Store b.finite
    change Finite (Shell s ⊕ b.Store)
    exact Finite.of_fintype _

structure Named (D : Diagram V E) [Fintype V] where
  graph : Config D
  carrier : Type
  coord : carrier ≃ Store graph

def present (X : Config D) : Named D := ⟨X,_,Equiv.refl _⟩

namespace Named

variable {a b c : Named D} {ι κ : Type} {w : Bool}

def rename (a : Named D) (e : a.carrier ≃ ι) : Named D :=
  ⟨a.graph,ι,e.symm.trans a.coord⟩

/-- The action fixes all decoration, including the address and leaf path
of each signed occurrence and the records held by pending frames. -/
theorem label (e : a.carrier ≃ ι) {T : Sort*} (f : Store a.graph → T) (v : a.carrier) :
    f ((a.rename e).coord (e v)) = f (a.coord v) := by
  change f (a.coord (e.symm (e v))) = _
  rw [e.symm_apply_apply]

theorem relation (e : a.carrier ≃ ι) (R : Store a.graph → Store a.graph → Prop)
    (u v : a.carrier) :
    R ((a.rename e).coord (e u)) ((a.rename e).coord (e v)) ↔ R (a.coord u) (a.coord v) := by
  change R (a.coord (e.symm (e u))) (a.coord (e.symm (e v))) ↔ _
  rw [e.symm_apply_apply, e.symm_apply_apply]

def Step (w : Bool) (a b : Named D) := Move w a.graph b.graph

theorem equivariant (e : a.carrier ≃ ι) (f : b.carrier ≃ κ) :
    Step w (a.rename e) (b.rename f) ↔ Step w a b := Iff.rfl

theorem transport (i : Iso a.graph c.graph) (h : Step w a b) :
    ∃ d : Named D, Step w c d ∧ Iso b.graph d.graph := by
  obtain ⟨z,p,q⟩ := step_transport i h
  exact ⟨present z,p,q⟩

theorem paths : Relation.ReflTransGen (Step w) a b → Path w a.graph b.graph := by
  intro p
  exact forward graph (fun k => k) p

theorem simulate_named {s t : State D} {e : E} (h : CutTree.Move (rule w) s e t) :
    Relation.TransGen (Step w) (present (embed s)) (present (embed t)) := by
  have p := simulate_plus h
  generalize embed s = X at *
  generalize embed t = Y at *
  induction p with
  | single k => exact .single k
  | tail _ k ih => exact .tail ih k

end Named

end PWS.LKStar.Units.Structural.Elementary
