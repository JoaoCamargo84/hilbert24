import ProofsWithoutSyntax.LKStarUnitEElementaryTransport
import ProofsWithoutSyntax.LKStarUnitEElementaryResume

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
open PWS.LKStar.Units.Image (joinOK_of_iso)
open Relation (ReflTransGen TransGen)

/-! # Readout is total on all completed boxes

A terminal internal drawing can always be installed, with a unique
fixed-target isomorphism class. No acceptance test at the end can discard
any of the drawings returned by internal evaluation. -/

def Done : Box → Prop
  | .copies _ r => r = ∅
  | .chart _ _ a => ∃ l d, a = .val l d
  | .graph _ => False

variable {i j : Addr} {A : Formula} {l r : Node} {Ω : ASeq} {b c : Box} {w : Bool}
  {U Z : Annals Ω}

lemma PortsAt.readout {u : Batch} (h : PortsAt i j A l r Ω u) :
    ∃ U : Annals Ω, Readout (.copies u ∅) U := by
  cases h with
  | left f x y ok => exact ⟨_,.literal (Batch.draws_iff.mpr (iso_refl _))⟩
  | right f x y ok => exact ⟨_,.literal (Batch.draws_iff.mpr (iso_refl _))⟩

theorem Open.completes (a : Open i j A l r Ω b) :
    ∃ c, ReflTransGen Inside b c ∧ Done c := by
  cases a with
  | @literal u _ => exact ⟨_,u.fill _,rfl⟩
  | compound _ f u v h x k y =>
    have e := (f.tail u h.1).1
    have d := (f.swap.tail v k.1).1
    obtain ⟨_,_,p⟩ := calculate_total (d.trans (congrArg dual e.symm)) (x.sound u.1 h)
      (y.sound v.1 k)
    rw [← graph_forest] at p
    exact ⟨_,chart_steps p,_,_,rfl⟩

/-- Every completed box can be read out. -/
theorem Open.readout (a : Open i j A l r Ω b) (inc : Perm.Incomp Ω)
    (path : ReflTransGen Inside b c) (done : Done c) : ∃ U : Annals Ω, Readout c U := by
  cases a with
  | literal h =>
    obtain ⟨s,rfl⟩ := from_copies path
    change s = ∅ at done
    subst s
    exact h.readout
  | compound _ f u v h x k y =>
    obtain ⟨_,rfl,t⟩ := from_chart path
    obtain ⟨_,_,rfl⟩ := done
    obtain ⟨e,g⟩ := f.tail u h.1
    obtain ⟨d,w⟩ := f.swap.tail v k.1
    obtain ⟨i,j,s⟩ := graph_safe (steps_iff.mp t) (d.trans (congrArg dual e.symm))
      (x.sound u.1 h) (y.sound v.1 k)
    obtain ⟨Z,m,_⟩ := realize inc (f.enumerates u v) ((g.replace i).app (w.replace j)) s
    exact ⟨Z,.compound m⟩

/-- The graph read out passes the join test. -/
theorem Raw.join (h : Raw i j A l r Ω U) (f : Frame l.Γ r.Γ Ω i j A) (inc : Perm.Incomp Ω) :
    JoinOK U := ((raw_iff f).mp h).sound inc l.ok r.ok

theorem Readout.determined {U Z : Annals Ω} (h : Readout c U) (k : Readout c Z) :
    U.toData.Iso Z.toData := by
  cases h with
  | literal a =>
    cases k with
    | literal d => exact iso_trans (iso_symm (Batch.draws_iff.mp a)) (Batch.draws_iff.mp d)
  | compound a => cases k with | compound d => exact a.iso d

/-- The two final parts of a phase always exist and determine the result
up to isomorphism. -/
theorem settle_exists (w : Bool) (U : Annals Ω) : ∃ Z, Settle w U Z := by
  cases w
  · exact ⟨U,settle_full.mpr rfl⟩
  · obtain ⟨Z,h⟩ := Units.Image.collapse_exists U
    obtain ⟨Y,d,n,_⟩ := Units.Image.collapse_drops.mp h
    exact ⟨Y,forward id (fun h => ⟨rfl,h⟩) d,fun _ => Units.Image.drop_normal.mp n⟩

theorem settle_unique {U V Y : Annals Ω} (e : U.toData.Iso V.toData) (h : Settle w U Z)
    (k : Settle w V Y) : Z.toData.Iso Y.toData := by
  cases w
  · obtain rfl := settle_full.mp h
    obtain rfl := settle_full.mp k
    exact e
  · exact (settle_weak.mp ⟨U,iso_refl _,h⟩).unique (settle_weak.mp ⟨V,e,k⟩)

theorem Settle.join (h : Settle w U Z) (j : JoinOK U) : JoinOK Z := by
  cases w
  · obtain rfl := settle_full.mp h
    exact j
  · exact (settle_weak.mp ⟨U,iso_refl _,h⟩).1.join j

variable {V E : Type} [Fintype V] {D : Diagram V E} {s t u : State D} {e : E}

/-- A completed box reached from a stable state can always be closed, in
either calculus. -/
theorem can_close (a : Move w (embed s) (.active s e b))
    (path : ReflTransGen Inside b c) (done : Done c) :
    ∃ t, Path w (.active s e c) (embed t) ∧ Phase w s e t := by
  have a' := a
  cases a with
  | start m k =>
    have inc := (s.merged_target m).inc
    obtain ⟨U,o⟩ := k.readout inc path done
    obtain ⟨Z,z⟩ := settle_exists w U
    have ju : JoinOK U := Raw.join ⟨_,_,k,path,o⟩ (s.frame m) inc
    let n : Node := ⟨_,Z,s.merged_target m,z.join ju⟩
    have fin : Move w (.active s e (.graph Z)) (embed (s.install e n rfl)) :=
      .finish z.2 ⟨rfl,fun _ h => ite_eq_right h⟩ (by rw [s.installed]; exact n.own)
    have q : ReflTransGen (Work w s e) c (.graph Z) := (prunes_work z.1).head (.read o)
    refine ⟨s.install e n rfl,?_,b,.graph Z,a',(inside_work path).trans q,fin⟩
    exact (forward (Config.active s e) (fun u => u) q).tail fin

lemma node_iso {n m : Node} {Y : Annals Ω} (h : n.Has Z) (k : m.Has Y)
    (e : Z.toData.Iso Y.toData) : n.Iso m := by
  obtain ⟨_,_,rfl⟩ := h
  obtain ⟨_,_,rfl⟩ := k
  exact .mk e

/-- The class of the state after a phase depends only on the completed box. -/
theorem finish_unique {b' : Box} (a : ReflTransGen (Work w s e) c b) (a' : Move w (.active s e b) (embed t))
    (d : ReflTransGen (Work w s e) c b') (d' : Move w (.active s e b') (embed u))
    (done : Done c) : Same t u := by
  have last {c b t} (a : ReflTransGen (Work w s e) c b)
      (a' : Move w (.active s e b) (embed t)) (done : Done c) :
      ∃ (U Z : Annals (D.merged s.todo e)), Replace s e t ∧ Readout c U ∧ Settle w U Z ∧
        (t.side e false).Has Z := by
    cases a' with
    | finish n g h =>
      cases work_leads a with
      | graph => exact done.elim
      | box i r p =>
        have stop : ∀ {c d}, Done c → ReflTransGen Inside c d → d = c := by
          intro c d dn i
          induction i with
          | refl => rfl
          | tail _ k ih =>
            subst ih
            cases k with
            | copy m => cases dn; simp at m
            | tick k =>
              obtain ⟨_,_,rfl⟩ := dn
              cases k with
              | root k => cases k
        rw [stop done i] at r
        exact ⟨_,_,g,r,⟨p,n⟩,h⟩
  obtain ⟨U,Z,g,r,z,h⟩ := last a a' done
  obtain ⟨U',Z',g',r',z',h'⟩ := last d d' done
  refine ⟨g.names.trans g'.names.symm,fun v => ?_⟩
  by_cases k : Touch D.d s.todo e v
  · rw [g.merged k,g'.merged k]
    exact node_iso h h' (settle_unique (r.determined r') z z')
  · rw [g.off v k,g'.off v k]
    exact .refl _

end PWS.LKStar.Units.Structural.Elementary
