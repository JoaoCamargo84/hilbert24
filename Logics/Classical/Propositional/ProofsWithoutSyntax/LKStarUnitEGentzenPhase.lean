import ProofsWithoutSyntax.LKStarUnitEGentzenRound
import ProofsWithoutSyntax.LKStarUnitEGentzenExpand
import ProofsWithoutSyntax.LKStarUnitECompoundReduce

/-! Cut elimination at a specified pair of roots. The premise and
conclusion choices are fixed-conclusion ordinary paths. -/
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

variable {Γ Δ Ω : ASeq} {i j : Addr} {A B : Formula} {Z : Annals Ω}
  {f : Frame Γ Δ Ω i j A} {p p' : Paper Γ} {q q' : Paper Δ} {r r' : Paper Ω}
  {xs ys zs : List Addr} {a b c : Code} {L M : Seq} {l m : Rows}

/-- All interfaces, including the two paths from the given proofs, are
part of the run. The names in the output are literally the surviving names. -/
def Elim (_f : Frame Γ Δ Ω i j A) (p : Paper Γ) (q : Paper Δ) (r : Paper Ω) : Prop :=
  ∃ (xs ys : List Addr) (L M : Seq) (a b c : Code)
    (u : Boundary Γ (i::xs) (A::L)) (v : Boundary Δ (j::ys) (A.dual::M))
    (o : Boundary Ω (xs ++ ys) (L ++ M))
    (h : Clean a (A::L)) (g : Clean b (A.dual::M)) (k : Free c (L ++ M)),
    Related p (u.print h.free) ∧ Related q (v.print g.free) ∧
    Solve A L M a b c ∧ Related (o.print k) r

theorem Elim.change (t : Elim f p q r) (x : Related p p') (y : Related q q')
    (z : Related r r') : Elim f p' q' r' := by
  obtain ⟨xs,ys,L,M,a,b,c,u,v,o,h,g,k,d,e,s,w⟩ := t
  exact ⟨_,_,_,_,_,_,_,u,v,o,h,g,k,x.symm.trans d,y.symm.trans e,s,w.trans z⟩

theorem elim_congr (x : Related p p') (y : Related q q') (z : Related r r') :
    Elim f p q r ↔ Elim f p' q' r' :=
  ⟨fun t => t.change x y z,fun t => t.change x.symm y.symm z.symm⟩

theorem read_paper (u : Boundary Γ xs L) (h : Clean a L)
    (x : Related p (u.print h.free)) (s : Sound l) (v : View p.cp xs l) :
    ctx l = L ∧ Rep a l := by
  have e := (boundary_of_fit u.inc u.enum v.1).unique u
  subst L
  exact ⟨rfl,(h.read u s (v.map (related_iff.mp x))).rep s⟩

theorem write_paper (u : Boundary Γ xs L) (h : Free a L)
    (e : ctx l = L) (s : Rep a l) : View (u.print h).cp xs l := by
  subst L
  exact s.view u

theorem Elim.large (t : Elim f p q r) : Large forest i j p.cp q.cp r.cp := by
  obtain ⟨xs,ys,L,M,a,b,c,u,v,o,h,g,k,d,e,s,w⟩ := t
  obtain ⟨x,l,vx,sx⟩ := present_head u.inc u.enum p.joins
  obtain ⟨y,m,vy,sy⟩ := present_head v.inc v.enum q.joins
  obtain ⟨ex,rx⟩ := read_paper u h d sx vx
  obtain ⟨ey,ry⟩ := read_paper v g e sy vy
  obtain ⟨hx,hl⟩ := List.cons.inj ex
  obtain ⟨hy,hm⟩ := List.cons.inj ey
  change ctx l = L at hl
  change ctx m = M at hm
  have dy : y.ty = x.ty.dual := by rw [hx,hy]
  obtain ⟨l',m',t',r'⟩ := projects (r:=c) dy rx ry (by rw [hx,hl,hm]; exact s)
  obtain ⟨el,em,_⟩ := calculate_safe t' dy sx sy
  exact ⟨_,_,_,_,_,_,_,_,u.enum,v.enum,vx,sx,vy,sy,t',
    (write_paper o k (by rw [ctx_app,el,em,hl,hm]) r').map (related_iff.mp w)⟩

lemma display_paper (v : View p.cp xs l) (s : Sound l) (u : Boundary Γ xs L)
    (h : Paint a l) (e : ctx l = L) : ∃ g : Clean a L, Related p (u.print g.free) := by
  subst L
  exact ⟨h.clean,related_iff.mpr (v.iso (h.view s u))⟩

theorem large_lifts (f : Frame Γ Δ Ω i j A) (o : Perm.Incomp Ω)
    (t : Large forest i j p.cp q.cp Z) :
    ∃ r : Paper Ω, Elim f p q r ∧ r.cp.toData.Iso Z.toData := by
  obtain ⟨xs,ys,x,l,y,m,l',m',e,d,vx,sx,vy,sy,k,w⟩ := t
  obtain ⟨hx,tx⟩ := f.tail e vx.1
  obtain ⟨hy,ty⟩ := f.swap.tail d vy.1
  have dy : y.ty = x.ty.dual := by rw [hx,hy]
  obtain ⟨a,pa⟩ := factor_code sx.factor
  obtain ⟨b,pb⟩ := factor_code sy.factor
  obtain ⟨c,h,g⟩ := lifts dy (pa.rep sx) (pb.rep sy) k
  obtain ⟨el,em,_⟩ := calculate_safe k dy sx sy
  have u := boundary_of_fit p.proves.2.2 e vx.1
  have v := boundary_of_fit q.proves.2.2 d vy.1
  have z := boundary_of_fit o (f.enumerates e d) w.1
  have hc := g.free
  have e' : ctx (l' ++ m') = ctx l ++ ctx m := by rw [ctx_app,el,em]
  rw [e'] at z hc
  rw [ctx_cons,hx] at u
  rw [ctx_cons,hy] at v
  rw [hx] at h
  obtain ⟨da,ra⟩ := display_paper vx sx u pa (by rw [ctx_cons,hx])
  obtain ⟨db,rb⟩ := display_paper vy sy v pb (by rw [ctx_cons,hy])
  exact ⟨z.print hc,⟨_,_,_,_,_,_,_,u,v,z,da,db,hc,ra,rb,h,.refl _⟩,
    (write_paper z hc e' g).iso w⟩

theorem elim_total (f : Frame Γ Δ Ω i j A) (u : Target Γ) (v : Target Δ)
    (o : Perm.Incomp Ω) (p : Paper Γ) (q : Paper Δ) : ∃ r, Elim f p q r := by
  obtain ⟨Z,t⟩ := Large.total f u v o p.joins q.joins
  rw [operations_agree] at t
  obtain ⟨r,e,_⟩ := large_lifts f o t
  exact ⟨r,e⟩

end PWS.LKStar.Units.Structural.Gentzen
