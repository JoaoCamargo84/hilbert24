import ProofsWithoutSyntax.LKStarUnitEStepwiseReach

/-! # Papers at the ends of a phase

A code that is printed at one boundary represents a row there. The row
is found by evaluating the code, and it does not depend on how the
sockets are addressed. The second half turns a run of the strategy
into a walk of G8e in the present context. -/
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
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val)

variable {A B X Y : Formula} {L M D : Seq} {a b p q r : Code} {l m k : Rows} {x y z : Slot}
  {Γ Δ Ω : ASeq} {i j : Addr} {xs ys zs : List Addr} {P Q : Paper Γ} {c c' : Ctl}
  {u : List Label}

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

/-! ## A run is a walk of G8e -/

theorem run_walk (h : Run Go u c c') (f : Fine c L D) :
    Fine c' L D ∧ Walk (L ++ D) c.code c'.code := by
  induction h with
  | nil => exact ⟨f,.refl f.typed⟩
  | cons g _ i =>
    obtain ⟨k,w⟩ := i (g.fine f)
    refine ⟨k,?_⟩
    rcases g.implements f with s|⟨_,e⟩
    · exact (Walk.one s).trans w
    · rwa [e] at w

/-- A directed name on the run gives one directed step of G8e. -/
theorem run_progress (h : Run Go u c c') (f : Fine c L D) (e : ∃ k ∈ u, k.flag = true) :
    Gentzen.Progress (L ++ D) c.code c'.code := by
  induction h with
  | nil => simp at e
  | @cons k w a b c g t i =>
    have n := g.fine f
    rcases g.implements f with s|⟨o,q⟩
    · by_cases o : k.flag = true
      · rw [o] at s
        exact ⟨_,_,.refl f.typed,s,(run_walk t n).2⟩
      · refine (i n ?_).before (.one s)
        obtain ⟨j,m,o'⟩ := e
        rcases List.mem_cons.mp m with rfl|m
        · exact absurd o' o
        · exact ⟨j,m,o'⟩
    · rw [← q]
      refine i n ?_
      obtain ⟨j,m,o'⟩ := e
      rcases List.mem_cons.mp m with rfl|m
      · rw [o] at o'; cases o'
      · exact ⟨j,m,o'⟩

end PWS.LKStar.Units.Structural.Stepwise
