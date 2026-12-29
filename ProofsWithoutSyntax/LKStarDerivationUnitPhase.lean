import ProofsWithoutSyntax.LKStarDerivationUnitNeat

/-! # One phase at a ready cut, with units

A cut can be eliminated as soon as both of its current premises are
free. The phase is the strategy of G7e on these two premises. In full LK
its result is taken up to an ordinary path of cut-free proofs. In LK*W
equal truth axioms are merged at the end, and the result is a derivation
of LK*W. The parameter w is true in LK*W. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Derivation

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open PWS.LKStar.Units.Structural.Compound Cell
open PWS.LKStar.Units.Structural.Gentzen
open PWS.LKStar.Gentzen (Shuffle)
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)

variable {A B : Formula} {L M K : Seq} {p q r s p' q' r' : Code} {l m : Rows} {x y : Slot}

/-! ## The sequent of an expression is determined -/

theorem typed_unique {u v : Prop} (h : Judges u p L) (g : Judges v p M) : L = M := by
  induction h generalizing M with
  | one | ax => cases g; rfl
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
strategy, and the phase is ended as in the calculus w. -/
structure Cutoff (w : Bool) (A : Formula) (L M : Seq) (p q r : Code) : Prop where
  left : Free p (A::L)
  right : Free q (A.dual::M)
  run : ∃ s, Solve A L M p q s ∧ Neat w (L ++ M) s r

variable {w : Bool}

theorem Cutoff.free (h : Cutoff w A L M p q r) : Free r (L ++ M) := by
  obtain ⟨s,a,c⟩ := h.run
  exact c.free (solve_path a h.left h.right).1

/-- In LK*W every phase returns a derivation of LK*W. -/
theorem Cutoff.slim (h : Cutoff true A L M p q r) : Slim False r (L ++ M) :=
  h.run.choose_spec.2.slim rfl

/-- The phase starts at the given cut and contains a directed step. -/
theorem Cutoff.progress (h : Cutoff w A L M p q r) : Directed w (L ++ M) (.cut A p q) r := by
  obtain ⟨s,a,c⟩ := h.run
  obtain ⟨u,v,x,y,z⟩ := (solve_path a h.left h.right).2
  exact ⟨u,v,passage_walk x,y,(passage_walk z).trans (tame_passage c.path)⟩

/-- A phase of LK*W is a phase of full LK followed by the merges. -/
theorem cutoff_neat : Cutoff w A L M p q r ↔
    ∃ s, Cutoff false A L M p q s ∧ Neat w (L ++ M) s r := by
  constructor
  · rintro ⟨a,b,s,k,c⟩
    exact ⟨s,⟨a,b,s,k,.refl,fun e => by cases e⟩,c⟩
  · rintro ⟨s,⟨a,b,t,k,d⟩,c⟩
    have f := (solve_path k a b).1
    have g := d.free f
    exact ⟨a,b,t,k,c.change ((neat_full f).mp d).symm (.refl (c.free g)) c.slim⟩

theorem cutoff_total (h : Free p (A::L)) (g : Free q (A.dual::M)) :
    ∃ r, Cutoff w A L M p q r := by
  obtain ⟨x,l,y,m,hx,hy,rfl,rfl,e,rfl⟩ := operands h g
  obtain ⟨l',m',c⟩ := calculate_total e hx.sound hy.sound
  obtain ⟨r,s,t⟩ := lifts e hx hy c
  obtain ⟨a,b,_⟩ := calculate_safe c e hx.sound hy.sound
  have k := t.free
  rw [ctx_app,a,b] at k
  obtain ⟨r',n⟩ := neat_total (w:=w) k
  exact ⟨r',h,g,r,s,n⟩

/-- On the rows of the two premises a phase is the calculation of G8b.
Every result of the calculation is reached. -/
theorem cutoff_rows (h : Rep p (x::l)) (g : Rep q (y::m)) (e : y.ty = x.ty.dual) :
    Cutoff false x.ty (ctx l) (ctx m) p q r ↔
      ∃ l' m', Calculate forest x l y m l' m' ∧ Rep r (l' ++ m') := by
  constructor
  · rintro ⟨f,f',s,k,c⟩
    have c := (neat_full (solve_path k f f').1).mp c
    obtain ⟨l',m',t,u⟩ := projects e h g k
    obtain ⟨a,b,_⟩ := calculate_safe t e h.sound g.sound
    exact ⟨l',m',t,u.change (by rwa [ctx_app,a,b])⟩
  · rintro ⟨l',m',t,u⟩
    obtain ⟨s,k,v⟩ := lifts e h g t
    obtain ⟨a,b,_⟩ := calculate_safe t e h.sound g.sound
    have c := v.equate u
    rw [ctx_app,a,b] at c
    exact ⟨h.free,by simpa only [ctx_cons,e] using g.free,s,k,(neat_full c.src).mpr c⟩

/-- Ordinary paths on both premises do not matter. The result can be
changed by an ordinary path, in LK*W between derivations of LK*W. -/
theorem Cutoff.change (h : Cutoff w A L M p q r) (a : Convert (A::L) p p')
    (b : Convert (A.dual::M) q q') (c : Convert (L ++ M) r r')
    (s : w = true → Slim False r' (L ++ M)) : Cutoff w A L M p' q' r' := by
  obtain ⟨s',k,n⟩ := cutoff_neat.mp h
  refine cutoff_neat.mpr ⟨s',?_,n.change (.refl k.free) c s⟩
  obtain ⟨x,l,y,m,hx,hy,rfl,rfl,e,rfl⟩ := operands k.left k.right
  obtain ⟨l',m',t,u⟩ := (cutoff_rows hx hy e).mp k
  refine (cutoff_rows (hx.change a) (hy.change ?_) e).mpr ⟨l',m',t,u⟩
  rwa [ctx_cons,e]

theorem cutoff_congr (a : Convert (A::L) p p') (b : Convert (A.dual::M) q q') :
    Cutoff w A L M p q r ↔ Cutoff w A L M p' q' r :=
  ⟨fun h => h.change a b (.refl h.free) fun e => by subst e; exact h.slim,
    fun h => h.change a.symm b.symm (.refl h.free) fun e => by subst e; exact h.slim⟩

end PWS.LKStar.Units.Structural.Derivation
