import ProofsWithoutSyntax.LKStarDerivationListing

/-! # A phase at a given listing is the graph cut of G8b

The graph cut of G8b may list the side formulas in any order. A phase has
to take the order in which the derivation presents them. Both have the
same results at every pair of addressed premises. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Derivation

open PWS.LKStar.Formula Graph
open Image hiding hit blanks ends
open Compound Cell
open Gentzen
open Perm (Addr ASeq)
open Stepwise (rep_of_view free_row)

variable {A B : Formula} {L M : Seq} {p q r : Code} {Γ Δ Ω : ASeq} {i j : Addr}
  {xs ys zs ws : List Addr} {X : Annals Γ} {Y : Annals Δ} {Z : Annals Ω} {l m : Rows}

lemma view_act (h : View X zs l) (s : Shuffle) : View X (s.act zs) (s.act l) := by
  obtain ⟨f,N,d,g⟩ := h
  refine ⟨?_,N,⟨?_,fun z n => d.off z fun m => n ((s.perm zs).mem_iff.mp m)⟩,g⟩
  · change (s.act zs).map Γ = (ctx (s.act l)).map some
    rw [Shuffle.map,ctx_ex,Shuffle.map,show zs.map Γ = _ from f]
  · rw [Shuffle.map,Shuffle.map,d.slots]

lemma tails_perm (h : Enumerates Γ (i::zs)) (g : Enumerates Γ (i::xs)) :
    ∃ s : Shuffle, s.act zs = xs := by
  apply Shuffle.exists_of_perm
  refine (List.perm_ext_iff_of_nodup (List.nodup_cons.mp h.1).2 (List.nodup_cons.mp g.1).2).mpr
    fun z => ?_
  rw [tail_enum h,tail_enum g]

theorem cutoff_reduce (f : Frame Γ Δ Ω i j A) (u : Boundary Γ (i::xs) (A::L))
    (v : Boundary Δ (j::ys) (A.dual::M)) (o : Boundary Ω (xs ++ ys) (L ++ M))
    (hp : Free p (A::L)) (hq : Free q (A.dual::M)) :
    (∃ (r : Code) (h : Free r (L ++ M)), Cutoff A L M p q r ∧
      (o.print h).cp.toData.Iso Z.toData) ↔ Reduce f (u.print hp).cp (v.print hq).cp Z := by
  rw [← large_reduce f ⟨u.inc,finite_of_enum u.enum⟩ ⟨v.inc,finite_of_enum v.enum⟩ o.inc
    (u.print hp).joins (v.print hq).joins]
  constructor
  · rintro ⟨r,h,k,e⟩
    obtain ⟨x,l,y,m,rx,ry,rfl,rfl,d,rfl⟩ := Stepwise.operands hp hq
    obtain ⟨l',m',t,w⟩ := (cutoff_rows rx ry d).mp k
    obtain ⟨a,b,_⟩ := calculate_safe t d rx.sound ry.sound
    have w' := write_paper o h (by rw [ctx_app,a,b]) w
    exact ⟨xs,ys,x,l,y,m,l',m',u.enum,v.enum,rx.view u,rx.sound,
      write_paper v hq (by rw [ctx_cons,d]) ry,ry.sound,t,w'.map e⟩
  · rintro ⟨zs,ws,x,l,y,m,l',m',ez,ew,vx,sx,vy,sy,t,w⟩
    obtain ⟨s,rfl⟩ := tails_perm ez u.enum
    obtain ⟨s',rfl⟩ := tails_perm ew v.enum
    obtain ⟨hx,tx⟩ := f.tail ez vx.1
    obtain ⟨hy,ty⟩ := f.swap.tail ew vy.1
    have d : y.ty = x.ty.dual := by rw [hx,hy]
    obtain ⟨a,b,so⟩ := calculate_safe t d sx sy
    have nz : l'.length = zs.length := (ctx_length a).trans (FitsAt.length tx).symm
    have t' := calculate_moves t d sx sy s s'
    have sx' : Sound (x::s.act l) := sx.perm ((s.perm l).cons x)
    have sy' : Sound (y::s'.act m) := sy.perm ((s'.perm m).cons y)
    obtain ⟨cx,rx⟩ := rep_of_view u hp sx' (view_act vx (.keep s))
    obtain ⟨cy,ry⟩ := rep_of_view v hq sy' (view_act vy (.keep s'))
    have cx : ctx (s.act l) = L := (List.cons.inj cx).2
    have cy : ctx (s'.act m) = M := (List.cons.inj cy).2
    have w' := view_act w (beside s zs.length s')
    rw [beside_act _ _ _ _ rfl,beside_act _ _ _ _ nz] at w'
    have so' : Sound (s.act l' ++ s'.act m') :=
      so.perm ((s.perm l').append (s'.perm m'))
    obtain ⟨r,e⟩ := factor_code so'.factor
    have cr : ctx (s.act l' ++ s'.act m') = L ++ M := by
      rw [ctx_app,ctx_ex,ctx_ex,a,b,← ctx_ex,← ctx_ex,cx,cy]
    have g : Free r (L ++ M) := cr ▸ e.free
    refine ⟨r,g,?_,(write_paper o g cr (e.rep so')).iso w'⟩
    have k := (cutoff_rows rx ry d).mpr ⟨_,_,t',e.rep so'⟩
    rwa [hx,cx,cy] at k

end PWS.LKStar.Derivation
