import ProofsWithoutSyntax.LKStarUnitEStepwiseExit

/-! # Which socket receives a result

Two sockets can carry the same formula. A returned row that is put into
the wrong one of them is a different result. The relation accepts a
returned pair of rows only if every socket has the right drawing. In
particular it never exchanges a hit socket with a blank one. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Stepwise

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Gentzen (Shuffle)
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK Signing)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Compound Cell
open PWS.LKStar.Units.Structural.Gentzen
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)
open PWS.LKStar.Units.Structural.Elementary (Panel)

variable {c : Ctl} {r : Code} {l m k f : Rows} {x y : Slot} {U V S T : Mask}
  {Γ : ASeq} {zs : List Addr} {X : Annals Γ}

/-- A code decides which sockets are hit. -/
theorem rep_bits (h : Rep r l) (g : Rep r m) (e : ctx l = ctx m) : bits l = bits m := by
  obtain ⟨q,u,a⟩ := h.witness
  have b : Rep q m := g.change (e ▸ u)
  have b := b.clean (e ▸ a.clean)
  have t := b.light
  rw [← e] at t
  exact (a.light.unique t).2

/-- A code decides the drawing at every socket, up to the names of the
wires. The addresses of the sockets are the same on both sides. -/
theorem rep_same (h : Rep r l) (g : Rep r m) (e : ctx l = ctx m)
    (u : Boundary Γ zs (ctx l)) : View X zs l ↔ View X zs m := by
  have a := h.view u
  have b : View (u.print h.free).cp zs m := write_paper u h.free e.symm g
  exact ⟨fun t => b.map (a.iso t),fun t => a.map (b.iso t)⟩

/-- Two returned pairs that are related to one state are the same proof
over the ordered sockets. -/
theorem Match.same (h : Match c (.val l k) U V) (g : Match c (.val m f) S T)
    (e : ctx (l ++ k) = ctx (m ++ f)) (u : Boundary Γ zs (ctx (l ++ k))) :
    View X zs (l ++ k) ↔ View X zs (m ++ f) := by
  obtain ⟨r,rfl,a⟩ := exit_right h
  obtain ⟨_,eq,b⟩ := exit_right g
  cases eq
  exact rep_same a b e u

/-- They hit the same sockets. -/
theorem Match.sockets (h : Match c (.val l k) U V) (g : Match c (.val m f) S T)
    (e : ctx l = ctx m) (e' : ctx k = ctx f) : bits l = bits m ∧ bits k = bits f := by
  obtain ⟨r,rfl,a⟩ := exit_right h
  obtain ⟨_,eq,b⟩ := exit_right g
  cases eq
  have t := rep_bits a b (by rw [ctx_app,ctx_app,e,e'])
  simp only [bits,List.map_append] at t
  exact List.append_inj t (by simpa [bits,ctx] using congrArg List.length e)

/-- Take two neighbouring sockets of one formula, one hit and one blank.
Exchanging the two returned cells leaves the relation. -/
theorem Match.wrong_socket (h : Match c (.val (l ++ x::y::m) k) U V) (e : x.ty = y.ty)
    (a : x.val ≠ none) (b : y.val = none) : ¬ Match c (.val (l ++ y::x::m) k) S T := by
  intro g
  have t := (h.sockets g (by simp [e]) rfl).1
  simp only [bits,List.map_append,List.map_cons] at t
  have t := (List.cons.inj (List.append_cancel_left t)).1
  cases x with
  | gap => exact a rfl
  | hit => cases y with
    | gap => cases t
    | hit => cases b

end PWS.LKStar.Units.Structural.Stepwise
