import ProofsWithoutSyntax.LKStarUnitECompoundRejoin

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Compound

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val NetAt)

/-! ## One simultaneous traversal of the receiving graph

A marked point substitutes the entire opposite side at its colour mate.
A truth leaf has no mate and is only traversed unmarked. Its cut erases.
A marked sum sends the request to both inputs. A marked tensor invokes
the two smaller cuts. Each binary context tags wires afresh. -/

open Cell

inductive Sweep (o : Ops) (R : Cut) (A : Formula) (z : Slot) (f : Rows) :
    Marks → Rows → Rows → Prop
  | one (i : ℕ) : Sweep o R A z f [(o.one i,false)] [o.one i] (blanks (ctx f))
  | ax (a i : ℕ) :
      Sweep o R A z f [(o.point a false i,false),(o.point a true i,false)]
        [o.point a false i,o.point a true i] (blanks (ctx f))
  | plugL {a : ℕ} (i : ℕ) : lit a false = A →
      Sweep o R A z f [(o.point a false i,true),(o.point a true i,false)] [z] f
  | plugR {a : ℕ} (i : ℕ) : lit a true = A →
      Sweep o R A z f [(o.point a false i,false),(o.point a true i,true)] [z] f
  | perm {w t : Marks} {l m d : Rows} :
      Route w t l m → Sweep o R A z f w l d → Sweep o R A z f t m d
  | gap (B : Formula) {w : Marks} {l d : Rows} :
      Sweep o R A z f w l d → Sweep o R A z f ((.gap B,false) :: w) (.gap B :: l) d
  | par {x y a b : Slot} {w : Marks} {l d : Rows} :
      Sweep o R A z f ((x,false)::(y,false)::w) (a::b::l) d →
      Sweep o R A z f ((o.fork x y,false)::w) (o.fork a b::l) d
  | sum {x y u a b c : Slot} {w : Marks} {l d : Rows} :
      o.add x y u → o.add a b c →
      Sweep o R A z f ((x,false)::(y,false)::w) (a::b::l) d →
      Sweep o R A z f ((u,false)::w) (c::l) d
  | split {x y u : Slot} {w : Marks} {l d : Rows} :
      o.add x y u → Sweep o R A z f ((x,true)::(y,true)::w) l d →
      Sweep o R A z f ((u,true)::w) l d
  | mix {w t : Marks} {l m d e p k : Rows} :
      Sweep o R A z f w l d → Sweep o R A z f t m e → o.mix l d m e p k →
      Sweep o R A z f (w ++ t) p k
  | tensor {a b : Val ℕ} {x y u : Slot} {w t : Marks} {l m d e p k : Rows} :
      Sweep o R A z f ((hit a,false)::w) (x::l) d →
      Sweep o R A z f ((hit b,false)::t) (y::m) e → o.rebuild x l d y m e u p k →
      Sweep o R A z f ((o.join a b,false)::(w ++ t)) (u::p) k
  | fire {a b : Val ℕ} {x y : Slot} {w t : Marks} {l m d e p k : Rows} :
      conj a.1 b.1 = A → Sweep o R A z f ((hit a,false)::w) (x::l) d →
      Sweep o R A z f ((hit b,false)::t) (y::m) e → o.main R x l d y m e z f p k →
      Sweep o R A z f ((o.join a b,true)::(w ++ t)) p k

variable {R : Cut} {A : Formula} {z : Slot} {f p k : Rows} {w : Marks}

theorem Sweep.safe (h : Sweep forest R A z f w p k) (s : Safe R)
    (a : z.ty = A.dual) (j : Sound (z :: f)) :
    ctx p = ctx (stay w) ∧ ctx k = ctx f ∧ Sound (p ++ k) := by
  induction h with
  | one i => exact ⟨rfl,ctx_blanks _,(Sound.one i).pad _⟩
  | ax b i => exact ⟨rfl,ctx_blanks _,(Sound.ax b i).pad _⟩
  | plugL i e | plugR i e =>
    subst A
    exact ⟨congrArg (fun v => [v]) a,rfl,j⟩
  | perm e _ ih => exact ⟨e.spec.2,ih.2.1,ih.2.2.perm (e.spec.1.append_right _)⟩
  | gap B _ ih => exact ⟨congrArg (List.cons B) ih.1,ih.2.1,ih.2.2.gap B⟩
  | @par x y u v w l d _ ih =>
    obtain ⟨h,e,t⟩ := ih
    simp only [stay_false,ctx_cons,List.cons.injEq] at h
    refine ⟨?_,e,Sound.closePar (l:=l ++ d) t⟩
    simp only [forest,stay_false,ctx_cons,par_ty,h.1,h.2.1,h.2.2]
  | @sum x y u b c v w l d e g _ ih =>
    change AddCell x y u at e
    change AddCell b c v at g
    obtain ⟨h,r,t⟩ := ih
    simp only [stay_false,ctx_cons,List.cons.injEq] at h
    exact ⟨congrArg₂ List.cons (g.types.2.trans (h.1.trans e.types.2.symm)) h.2.2,r,
      Sound.add (l:=l ++ d) t g⟩
  | split _ _ ih => exact ih
  | @mix w t l m d e p k _ _ g i r =>
    obtain ⟨u,v,h⟩ := Parallel.safe g i.2.2 r.2.2
    exact ⟨by rw [u,stay_app,ctx_app,ctx_app,i.1,r.1],v.trans i.2.1,h⟩
  | @tensor b c x y u w t l m d e p k _ _ g i r =>
    obtain ⟨hx,hd,h⟩ := i
    obtain ⟨hy,_,h'⟩ := r
    simp only [stay_false,ctx_cons,List.cons.injEq] at hx hy
    obtain ⟨hu,hp,hk,j⟩ := Rejoin.safe g h h'
    refine ⟨?_,hk.trans hd,j⟩
    rw [stay_false,stay_app,ctx_cons,ctx_cons,hu,hx.1,hy.1,hp,ctx_app,ctx_app,hx.2,hy.2]
    rfl
  | @fire b c x y w t l m d e p k eq _ _ g i r =>
    obtain ⟨hx,_,h⟩ := i
    obtain ⟨hy,_,h'⟩ := r
    simp only [stay_false,ctx_cons,List.cons.injEq] at hx hy
    have hz : z.ty = (conj x.ty y.ty).dual := by rw [hx.1,hy.1]; exact a.trans (congrArg dual eq.symm)
    obtain ⟨hp,hk,j⟩ := Principal.safe s g hz h h' j
    exact ⟨by rw [stay_true,stay_app,hp,ctx_app,ctx_app,hx.2,hy.2],hk,j⟩

end PWS.LKStar.Units.Structural.Compound
