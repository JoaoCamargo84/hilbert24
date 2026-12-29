import ProofsWithoutSyntax.LKStarStepwiseAdequate
import ProofsWithoutSyntax.LKStarStepwiseAround

/-! # One phase at a ready cut

A cut can be eliminated as soon as both of its current premises are
free. The phase is the strategy of G8e on these two premises. Its result
is taken up to an ordinary path of cut-free proofs, so it depends on the
premises and on the result only through such paths. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Derivation

open PWS.LKStar.Formula Graph
open Image hiding hit blanks ends
open Compound Cell
open Gentzen
open Perm (Addr ASeq)
open Stepwise (Run Fair Ctl free_row operands)

variable {A B : Formula} {L M K : Seq} {p q r s p' q' r' : Code} {l m : Rows} {x y : Slot}

/-! ## The sequent of an expression is determined -/

theorem typed_unique {u v : Prop} (h : Judges u p L) (g : Judges v p M) : L = M := by
  induction h generalizing M with
  | ax => cases g; rfl
  | ex s _ i => cases g with | ex _ a => rw [i a]
  | wk A _ i => cases g with | wk _ a => rw [i a]
  | par _ i =>
    cases g with
    | par a =>
      have e := i a
      simp only [List.cons.injEq] at e
      rw [e.1,e.2.1,e.2.2]
  | ctr _ i => cases g with | ctr a => exact (List.cons.inj (i a)).2
  | @tensor p q l m A B _ _ i j =>
    generalize l.length = n at g
    cases g with
    | tensor a b =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj (i a)
      obtain ⟨rfl,rfl⟩ := List.cons.inj (j b)
      rfl
  | @mix p q l m _ _ i j =>
    generalize l.length = n at g
    cases g with
    | mix a b => rw [i a,j b]
  | cut A _ _ _ i j =>
    cases g with
    | cut _ _ a b => rw [(List.cons.inj (i a)).2,(List.cons.inj (j b)).2]

/-! ## The phase -/

/-- Both premises are free. The result is that of one run of the
strategy, up to an ordinary path. -/
structure Cutoff (A : Formula) (L M : Seq) (p q r : Code) : Prop where
  left : Free p (A::L)
  right : Free q (A.dual::M)
  run : ∃ s, Solve A L M p q s ∧ Convert (L ++ M) s r

theorem Cutoff.free (h : Cutoff A L M p q r) : Free r (L ++ M) := h.run.choose_spec.2.dst

/-- The phase starts at the given cut and contains a directed step. -/
theorem Cutoff.progress (h : Cutoff A L M p q r) : Gentzen.Progress (L ++ M) (.cut A p q) r := by
  obtain ⟨s,a,c⟩ := h.run
  obtain ⟨u,v,x,y,z⟩ := (solve_path a h.left h.right).2
  exact ⟨u,v,x,y,z.trans (.eqn c)⟩

theorem cutoff_total (h : Free p (A::L)) (g : Free q (A.dual::M)) : ∃ r, Cutoff A L M p q r := by
  obtain ⟨x,l,y,m,hx,hy,rfl,rfl,e,rfl⟩ := operands h g
  obtain ⟨l',m',c⟩ := calculate_total e hx.sound hy.sound
  obtain ⟨r,s,t⟩ := lifts e hx hy c
  obtain ⟨a,b,_⟩ := calculate_safe c e hx.sound hy.sound
  refine ⟨r,h,g,r,s,.refl ?_⟩
  have k := t.free
  rwa [ctx_app,a,b] at k

/-- On the rows of the two premises a phase is the calculation of G8b.
Every result of the calculation is reached. -/
theorem cutoff_rows (h : Rep p (x::l)) (g : Rep q (y::m)) (e : y.ty = x.ty.dual) :
    Cutoff x.ty (ctx l) (ctx m) p q r ↔
      ∃ l' m', Calculate forest x l y m l' m' ∧ Rep r (l' ++ m') := by
  constructor
  · rintro ⟨_,_,s,k,c⟩
    obtain ⟨l',m',t,u⟩ := projects e h g k
    obtain ⟨a,b,_⟩ := calculate_safe t e h.sound g.sound
    exact ⟨l',m',t,u.change (by rwa [ctx_app,a,b])⟩
  · rintro ⟨l',m',t,u⟩
    obtain ⟨s,k,v⟩ := lifts e h g t
    obtain ⟨a,b,_⟩ := calculate_safe t e h.sound g.sound
    have c := v.equate u
    rw [ctx_app,a,b] at c
    exact ⟨h.free,by simpa only [ctx_cons,e] using g.free,s,k,c⟩

/-- Ordinary paths on both premises and on the result do not matter. -/
theorem Cutoff.change (h : Cutoff A L M p q r) (a : Convert (A::L) p p')
    (b : Convert (A.dual::M) q q') (c : Convert (L ++ M) r r') : Cutoff A L M p' q' r' := by
  obtain ⟨x,l,y,m,hx,hy,rfl,rfl,e,rfl⟩ := operands h.left h.right
  obtain ⟨l',m',t,u⟩ := (cutoff_rows hx hy e).mp h
  obtain ⟨d,f,_⟩ := calculate_safe t e hx.sound hy.sound
  refine (cutoff_rows (hx.change a) (hy.change ?_) e).mpr ⟨l',m',t,u.change ?_⟩
  · rwa [ctx_cons,e]
  · rwa [ctx_app,d,f]

theorem cutoff_congr (a : Convert (A::L) p p') (b : Convert (A.dual::M) q q')
    (c : Convert (L ++ M) r r') : Cutoff A L M p q r ↔ Cutoff A L M p' q' r' :=
  ⟨fun h => h.change a b c,fun h => h.change a.symm b.symm c.symm⟩

/-- The same phases in terms of the single moves of G8f. The run starts
at the literal cut of the two given premises. -/
theorem cutoff_iff_run (h : Free p (A::L)) (g : Free q (A.dual::M)) :
    Cutoff A L M p q r ↔
      ∃ u s, Run Fair u (.cut A L M p q) (.done s) ∧ Convert (L ++ M) s r := by
  constructor
  · rintro ⟨_,_,s,k,c⟩
    obtain ⟨u,s',t,d⟩ := Stepwise.run_of_solve h g k
    exact ⟨u,s',t,d.trans c⟩
  · rintro ⟨u,s,t,c⟩
    obtain ⟨p',q',s',_,_,a,b,k,d⟩ := Stepwise.solve_of_run h g t.unfair
    exact Cutoff.change ⟨a.dst,b.dst,s',k,d.trans c⟩ a.symm b.symm (.refl c.dst)

end PWS.LKStar.Derivation
