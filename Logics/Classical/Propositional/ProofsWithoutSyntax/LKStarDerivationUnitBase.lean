import ProofsWithoutSyntax.LKStarUnitEGentzenConstant
import ProofsWithoutSyntax.LKStarUnitEGentzenCount

/-! # Derivations with cuts over formula units

The syntax of G7e has the axiom ⊤ and no rule for ⊥. This file has the
tools for derivations with cuts at arbitrary places. A cut-free
derivation can be read at one boundary, typed contexts have several
layers, and every cut has a name. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Derivation

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val)
open PWS.LKStar.Units.Structural.Compound Cell
open PWS.LKStar.Units.Structural.Weak.Full (FPT FProves FGood)
open PWS.LKStar.Units.Image (Annals JoinOK)
open PWS.LKStar.Gentzen (Shuffle)
open PWS.LKStar.Units.Structural.Gentzen

variable {A B X Y : Formula} {L M N D : Seq} {a b p q r : Code} {l m k : Rows} {x y z : Slot}
  {Γ Δ Ω : ASeq} {i j : Addr} {xs ys zs : List Addr} {P Q : Paper Γ}

/-! ## Evaluation of a cut-free code -/

lemma ctx_head (e : ctx l = A::L) : ∃ x m, l = x::m ∧ x.ty = A ∧ ctx m = L := by
  cases l with
  | nil => cases e
  | cons x m => exact ⟨x,m,rfl,(List.cons.inj e).1,(List.cons.inj e).2⟩

/-- Every cut-free code represents a row. No frame is excluded, so the
heads of a tensor may be blank. -/
theorem free_row (h : Free a L) : ∃ l : Rows, ctx l = L ∧ Rep a l := by
  induction h with
  | one => exact ⟨_,rfl,(Paint.one 0).rep (Sound.one 0)⟩
  | ax a => exact ⟨_,rfl,(Paint.ax a 0).rep (Sound.ax a 0)⟩
  | ex s _ i =>
    obtain ⟨l,rfl,r⟩ := i
    exact ⟨_,ctx_ex s l,r.ex s⟩
  | wk A _ i =>
    obtain ⟨l,rfl,r⟩ := i
    exact ⟨_,rfl,r.wk A⟩
  | par _ i =>
    obtain ⟨l,e,r⟩ := i
    obtain ⟨x,_,rfl,rfl,f⟩ := ctx_head e
    obtain ⟨y,l,rfl,rfl,rfl⟩ := ctx_head f
    exact ⟨_,by rw [ctx_cons,par_ty],r.par⟩
  | ctr _ i =>
    obtain ⟨l,e,r⟩ := i
    obtain ⟨x,_,rfl,rfl,f⟩ := ctx_head e
    obtain ⟨y,l,rfl,g,rfl⟩ := ctx_head f
    obtain ⟨z,t⟩ := AddCell.exists g.symm
    exact ⟨_,by rw [ctx_cons,t.types.2],r.ctr t⟩
  | tensor _ _ i j =>
    obtain ⟨l,e,r⟩ := i
    obtain ⟨m,f,t⟩ := j
    obtain ⟨x,l,rfl,rfl,rfl⟩ := ctx_head e
    obtain ⟨y,m,rfl,rfl,rfl⟩ := ctx_head f
    obtain ⟨z,k,s⟩ := Spin.exists (x.rename even) (y.rename odd) (tag even l) (tag odd m)
    have o := (r.rename inj_even).spin (t.rename inj_odd) (apart (x::l) (y::m)) s
    refine ⟨z::k,?_,by simpa using o⟩
    simp [s.types.1,s.types.2]
  | mix _ _ i j =>
    obtain ⟨l,rfl,r⟩ := i
    obtain ⟨m,rfl,t⟩ := j
    have o := (r.rename inj_even).mix (t.rename inj_odd) (apart l m)
    exact ⟨tag even l ++ tag odd m,by simp,by simpa using o⟩
  | cut _ h => exact h.elim

/-- One boundary is enough to read a code. -/
theorem rep_of_view (u : Boundary Γ xs L) (h : Free a L) (s : Sound l)
    (v : View (u.print h).cp xs l) : ctx l = L ∧ Rep a l := by
  obtain ⟨m,rfl,r⟩ := free_row h
  obtain ⟨b,c,w⟩ := r.witness
  obtain ⟨e,t⟩ := read_paper u w.clean (c.path u) s v
  exact ⟨e,t.change (by rw [e]; exact c.symm)⟩

/-- Two codes with related prints at one boundary are equated at all. -/
theorem convert_of (u : Boundary Γ xs L) (h : Free a L) (g : Free b L)
    (e : Related (u.print h) (u.print g)) : Convert L a b := by
  obtain ⟨m,rfl,r⟩ := free_row h
  obtain ⟨_,t⟩ := rep_of_view u g r.sound ((r.view u).map (related_iff.mp e))
  exact r.equate t

/-- Any paper can be displayed at a prescribed order of its sockets,
with a clean code. -/
theorem display (P : Paper Γ) (u : Boundary Γ xs L) :
    ∃ (a : Code) (h : Clean a L), Related P (u.print h.free) := by
  obtain ⟨l,v,s⟩ := present u.inc u.enum P.joins
  obtain ⟨a,k⟩ := factor_code s.factor
  have e := (boundary_of_fit u.inc u.enum v.1).unique u
  obtain ⟨g,r⟩ := display_paper v s u k e
  exact ⟨a,g,r⟩

/-- Every enumeration of a sequent is a boundary. -/
lemma boundary_of (i : Perm.Incomp Γ) (e : Enumerates Γ xs) : ∃ L, Boundary Γ xs L := by
  have k : ∀ zs : List Addr, (∀ z ∈ zs, Γ z ≠ none) → ∃ L : Seq, zs.map Γ = L.map some := by
    intro zs
    induction zs with
    | nil => exact fun _ => ⟨[],rfl⟩
    | cons z zs i =>
      intro h
      obtain ⟨A,a⟩ := Option.ne_none_iff_exists'.mp (h z (List.mem_cons_self ..))
      obtain ⟨L,l⟩ := i fun y m => h y (List.mem_cons_of_mem _ m)
      exact ⟨A::L,by rw [List.map_cons,List.map_cons,a,l]⟩
  obtain ⟨L,l⟩ := k xs fun z m => (e.2 z).mp m
  have n := congrArg List.length l
  rw [List.length_map,List.length_map] at n
  exact ⟨L,enum_nice i e,n,table_eq e l⟩

lemma boundary_head (e : Boundary Γ (i::xs) L) (h : Γ i = some A) :
    ∃ M, L = A::M := by
  cases L with
  | nil => cases e.len
  | cons B M =>
    have m := (List.cons.inj e.map).1
    rw [h] at m
    exact ⟨M,by rw [Option.some.inj m]⟩

/-- The rows of two operands. -/
lemma operands (ha : Free a (A::L)) (hb : Free b (A.dual::M)) :
    ∃ x l y m, Rep a (x::l) ∧ Rep b (y::m) ∧ x.ty = A ∧ ctx l = L ∧ y.ty = A.dual ∧
      ctx m = M := by
  obtain ⟨_,e,ra⟩ := free_row ha
  obtain ⟨_,f,rb⟩ := free_row hb
  obtain ⟨x,l,rfl,ex,el⟩ := ctx_head e
  obtain ⟨y,m,rfl,ey,em⟩ := ctx_head f
  exact ⟨x,l,y,m,ra,rb,ex,el,ey,em⟩

/-! ## Typed contexts with several layers -/

inductive Nest (N : Seq) : Seq → (Code → Code) → Prop
  | nil : Nest N N (fun p => p)
  | snoc {L M : Seq} {C C' : Code → Code} : Nest N L C → Gentzen.Shell L M C' →
      Nest N M (fun p => C' (C p))

variable {C : Code → Code} {k' : Bool}

lemma Nest.typed (c : Nest N L C) (h : LK p N) : LK (C p) L := by
  induction c with
  | nil => exact h
  | snoc _ s i => exact s.typed i

/-- Every directed step is closed under these contexts, with its flag. -/
theorem Nest.step (c : Nest N L C) (h : Step k' N p q) : Step k' L (C p) (C q) := by
  induction c with
  | nil => exact h
  | snoc _ s i => exact .under s i

theorem Nest.walk (c : Nest N L C) (h : Walk N p q) : Walk L (C p) (C q) := by
  induction c with
  | nil => exact h
  | snoc _ s i => exact i.wrap s

theorem Nest.comp {C' : Code → Code} (c : Nest N L C) (d : Nest L M C') :
    Nest N M (fun p => C' (C p)) := by
  induction d with
  | nil => exact c
  | snoc _ s i => exact i.snoc s

lemma Nest.one (s : Gentzen.Shell N L C) : Nest N L C := Nest.nil.snoc s

lemma Nest.cast (c : Nest N L C) (e : L = M) : Nest N M C := e ▸ c

/-- The directed step of a premise stays directed in the whole. -/
theorem Nest.progress (c : Nest N L C) (h : Progress N p q) : Progress L (C p) (C q) := by
  obtain ⟨r,s,a,b,d⟩ := h
  exact ⟨C r,C s,c.walk a,c.step b,c.walk d⟩

/-! ## The cuts of a derivation -/

/-- A cut node. Its path records the premise taken at every binary rule
above it. Unary rules are not recorded. -/
structure Site where
  path : List Bool
  formula : Formula
  right : Code

def Site.under (b : List Bool) (s : Site) : Site := ⟨b ++ s.path,s.formula,s.right⟩

def sites : Code → List Site
  | .one | .ax _ => []
  | .ex _ p | .wk _ p | .par p | .ctr p => sites p
  | .mix _ p q | .tensor _ p q => (sites p).map (.under [false]) ++ (sites q).map (.under [true])
  | .cut A p q => ⟨[],A,q⟩ :: ((sites p).map (.under [false]) ++ (sites q).map (.under [true]))

variable {s : Site}

/-- The list is as long as the number of cuts counted by G8e. -/
theorem sites_length (p : Code) : (sites p).length = p.cuts := by
  induction p with
  | one | ax => rfl
  | ex _ _ i | wk _ _ i | par _ i | ctr _ i => exact i
  | mix _ _ _ i j | tensor _ _ _ i j => simp [sites,Code.cuts,i,j]
  | cut _ _ _ i j => simp [sites,Code.cuts,i,j]

lemma sites_free (h : Free p L) : sites p = [] :=
  List.length_eq_zero_iff.mp ((sites_length p).trans h.zero)

/-- A path determines the cut. -/
theorem sites_nodup (p : Code) : ((sites p).map Site.path).Nodup := by
  have under (b : List Bool) (l : List Site) (h : (l.map Site.path).Nodup) :
      ((l.map (.under b)).map Site.path).Nodup := by
    rw [List.map_map,show Site.path ∘ Site.under b = (b ++ ·) ∘ Site.path from rfl,
      ← List.map_map]
    exact h.map fun _ _ => List.append_cancel_left
  have apart (l m : List Site) (h : (l.map Site.path).Nodup) (g : (m.map Site.path).Nodup) :
      ((l.map (Site.under [false]) ++ m.map (Site.under [true])).map Site.path).Nodup := by
    rw [List.map_append]
    refine List.nodup_append.mpr ⟨under _ _ h,under _ _ g,?_⟩
    simp only [List.mem_map,Site.under]
    rintro _ ⟨_,⟨_,_,rfl⟩,rfl⟩ _ ⟨_,⟨_,_,rfl⟩,rfl⟩ e
    cases (List.cons.inj e).1
  induction p with
  | one | ax => exact .nil
  | ex _ _ i | wk _ _ i | par _ i | ctr _ i => exact i
  | mix _ _ _ i j | tensor _ _ _ i j => exact apart _ _ i j
  | cut _ _ _ i j =>
    refine List.nodup_cons.mpr ⟨?_,apart _ _ i j⟩
    simp [Site.under]

end PWS.LKStar.Units.Structural.Derivation
