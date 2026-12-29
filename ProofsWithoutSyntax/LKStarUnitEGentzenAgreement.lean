import ProofsWithoutSyntax.LKStarUnitEGentzenFlow
import ProofsWithoutSyntax.LKStarUnitEGentzenPlay

/-! Both inclusions for the actual top-level literal clause of G8b. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Gentzen

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val)
open PWS.LKStar.Units.Structural.Compound Cell
open PWS.LKStar.Units.Structural.Weak.Full (FPT FProves FGood)
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK Signing)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open PWS.LKStar.Gentzen (Shuffle)

namespace Graft

open PWS.LKStar.Units.Structural.Atomic (Port Allowed compose)
variable {L R : Port} {Ω Γ Δ : ASeq} {X : Annals Γ} {Y : Annals Δ} {Z Z' : Annals Ω}
  {i j : Addr} {xs ys : List Addr} {x y : Slot} {l m v w : Rows}
  {f : Atomic.Frame L R Ω} {ok : Allowed L R}

theorem Flow.play (h : Flow x l y m v w) (a : y.ty = x.ty.dual)
    (s : Sound (x::l)) (t : Sound (y::m)) :
    ∃ p q r, Paint p (x::l) ∧ Paint q (y::m) ∧ Play x.ty (ctx l) (ctx m) p q r ∧
      Rep r (v ++ w) := by
  obtain ⟨q,b⟩ := factor_code t.factor
  cases h with
  | erase A l y m =>
    obtain ⟨p,k⟩ := factor_code s.ungap.factor
    exact ⟨_,q,_,.wk A k,b,.drop,by rw [ctx_len]; exact (k.rep s.ungap).fill _⟩
  | copy _ hy h =>
    obtain ⟨p,r,k,g,u⟩ := lift_send (run_correct 0).1 (correspondence 0).2 (b.rep t) a h.2
    rw [input_cons,input_quiet] at k
    rw [pattern_port] at g
    have j := b.lit hy
    rw [ctx_cons,a] at j
    exact ⟨_,_,_,k,b,.enter j g,u⟩

open PWS.LKStar.Units.Structural.Perm (NetAt)
variable {N : NetAt L.ι} {M : NetAt R.ι}

lemma flat_head {p : Code} (i : Perm.Incomp L.Γ)
    (d : Atomic.Decodes L.Γ L.g L.rows N) (e : Enumerates L.Γ (L.x::xs))
    (u : View L.X (L.x::xs) (x::l)) (s : Sound (x::l)) (k : Paint p (x::l)) :
    ∃ a b, Flat L.Γ (L.x::xs) N (a::b) ∧ Paint p (a::b) ∧ ctx b = ctx l := by
  obtain ⟨r,h⟩ := flat_exists (a:=L.d) d e
  have o := boundary_of_fit i e u.1
  have t := flat_read (a:=L.d) d h o k.clean (u.iso (k.view s o))
  cases r with
  | nil => cases h.types
  | cons a b =>
    have j : ctx (a::b) = ctx (x::l) := map_some_inj (h.types.symm.trans o.map)
    exact ⟨a,b,h,t,(List.cons.inj j).2⟩

theorem Along.go (f : Atomic.Frame L R Ω) (a : Perm.Incomp L.Γ) (b : Perm.Incomp R.Γ)
    (o : Perm.Incomp Ω) (t : Along L R Z) : Go f Z := by
  obtain ⟨xs,ys,x,l,y,m,v,w,u,k,h,s,g,j,r,z⟩ := t
  have ok := r.allowed h g
  have hx := ((ofPorts f).tail u h.1).1
  have hy := ((ofPorts f).swap.tail k g.1).1
  obtain ⟨p,q,c,hp,hq,play,out⟩ := r.play (by rw [hx,hy]) s j
  obtain ⟨N,d⟩ := Atomic.decode L.d (h.join a u s)
  obtain ⟨M,e⟩ := Atomic.decode R.d (g.join b k j)
  obtain ⟨x',l',l₀,p',el⟩ := flat_head (L:=L) a d u h s hp
  obtain ⟨y',m',m₀,q',em⟩ := flat_head (L:=R) b e k g j hq
  rw [hx,← el,← em] at play
  have t := play_paint f ok d e l₀ m₀ a p' q' play
  have y₀ := boundary_of_fit o ((ofPorts f).enumerates u k) z.1
  have iso := flat_write (a:=Atomic.signOut f ok) (Atomic.substitute_decodes' f ok d e)
    (allocated f ok d e l₀ m₀) y₀ out.free t
  exact ⟨ok,iso_trans (iso_symm iso) ((out.view y₀).iso z)⟩

theorem along_iff (f : Atomic.Frame L R Ω) (a : Target L.Γ) (b : Target R.Γ)
    (o : Perm.Incomp Ω) (h : JoinOK L.X) (g : JoinOK R.X) :
    Along L R Z ↔ Go f Z := by
  refine ⟨Along.go f a.inc b.inc o,?_⟩
  rintro ⟨ok,k⟩
  obtain ⟨U,t⟩ := along_total f ok a b o h g
  obtain ⟨_,v⟩ := t.go f a.inc b.inc o
  exact t.map (iso_trans (iso_symm v) k)

theorem literal_iff (f : Atomic.Frame L R Ω) (a : Target L.Γ) (b : Target R.Γ)
    (o : Perm.Incomp Ω) (h : JoinOK L.X) (g : JoinOK R.X) :
    Large forest L.x R.x L.X R.X Z ↔ G8a f Z :=
  (large_iff f).trans (or_congr (along_iff f a b o h g) (along_iff f.swap b a o g h))

end Graft

variable {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula} {X : Annals Γ} {Y : Annals Δ} {Z : Annals Ω}

theorem large_reduce (f : Frame Γ Δ Ω i j A) (a : Target Γ) (b : Target Δ)
    (o : Perm.Incomp Ω) (h : JoinOK X) (g : JoinOK Y) :
    Large forest i j X Y Z ↔ Reduce f X Y Z := by
  cases A with
  | lit => exact Graft.literal_iff (f.atom X Y) a b o h g
  | top =>
    rw [← operations_agree]
    exact constant_calculation f (.inl rfl) a b h g
  | bot =>
    rw [← operations_agree]
    exact constant_calculation f (.inr rfl) a b h g
  | conj | disj => simp only [Reduce,operations_agree]

end PWS.LKStar.Units.Structural.Gentzen
