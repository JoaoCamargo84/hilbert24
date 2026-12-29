import ProofsWithoutSyntax.LKStarG12Pad
import ProofsWithoutSyntax.LKStarG12Statements

/-!
# b4 · Soundness

Whatever the strategy chooses and however many steps are allowed, a result of the unit program is stored
by a proof that is a reduction of the two stored proofs.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Program.Check

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Gentzen (Shuffle)
open PWS.LKStar.Units (Formula Seq)
open PWS.LKStar.Units.Formula (dual)
open PWS.LKStar.Units.Image (Annals JoinOK)
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)
open PWS.LKStar.Units.Structural.Wide (Enumerates)
open PWS.LKStar.Units.Structural.Compound (Cell Rows Slot Frame Target Sound View FitsAt ctx blanks Reduce
  Calculate forest calculate_safe realize ctx_app ctx_blanks)
open PWS.LKStar.Units.Structural.Derivation (Figure Drawn view_act view_drawn beside beside_act ctx_length)
open PWS.LKStar.Units.Structural.Gentzen (boundary_of_fit large_reduce)

variable {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula} {X : Annals Γ} {Y : Annals Δ} {g : Sheet} {zs ws : List Addr}

lemma split_at {α : Type} {l : List α} {k : ℕ} {x : α} (h : l[k]? = some x) :
    ∃ a b, l = a ++ x :: b ∧ a.length = k := by
  obtain ⟨lo,rfl⟩ := List.getElem?_eq_some_iff.mp h
  refine ⟨l.take k,l.drop (k+1),?_,by rw [List.length_take]; omega⟩
  rw [← List.drop_eq_getElem_cons lo,List.take_append_drop]

/-- The rows of a stored proof, with the root k in front. -/
theorem stored_rows (a : Stores g zs X) (t : Target Γ) (j : JoinOK X) (n : zs.Nodup) {k : ℕ}
    (h : zs[k]? = some i) :
    ∃ (z₁ z₂ E : List Addr) (a₁ a₂ : Rows) (x : Slot) (D : Seq), zs = z₁ ++ i :: z₂ ∧ z₁.length = k ∧
      a₁.length = k ∧ (a₁ ++ a₂).length = (z₁ ++ z₂).length ∧ E.length = D.length ∧
      Draws g (a₁ ++ x :: a₂) ∧ Sound (a₁ ++ x :: a₂) ∧ Enumerates Γ (i :: (z₁ ++ z₂ ++ E)) ∧
      View X (i :: (z₁ ++ z₂ ++ E)) (x :: (a₁ ++ a₂ ++ blanks D)) := by
  obtain ⟨E,l,D,e,d,s,v⟩ := rows_of a t j n
  have len : l.length = zs.length := by
    have p := congrArg List.length a.1
    have q := congrArg List.length d.seq
    simp only [ctx,List.length_map] at p q; omega
  obtain ⟨z₁,z₂,rfl,hz⟩ := split_at h
  have lo : k < l.length := by rw [len,← hz]; simp
  obtain ⟨x,hx⟩ : ∃ x, l[k]? = some x := ⟨_,List.getElem?_eq_getElem lo⟩
  obtain ⟨a₁,a₂,rfl,ha⟩ := split_at hx
  have le : E.length = D.length := by
    have := v.1.length
    simp only [List.length_append] at this len
    have : (blanks D : Rows).length = D.length := List.length_map ..
    omega
  refine ⟨z₁,z₂,E,a₁,a₂,x,D,rfl,hz,ha,?_,le,d,s,?_,?_⟩
  · simp only [List.length_append,List.length_cons] at len ⊢; omega
  · have p : (z₁ ++ i :: z₂ ++ E).Perm (i :: (z₁ ++ z₂ ++ E)) := by simp
    exact ⟨p.nodup_iff.mp e.1,fun z => p.mem_iff.symm.trans (e.2 z)⟩
  · have w := view_act v (.roll z₁.length 1)
    have key {α : Type} (l m r : List α) (x : α) (e : l.length = z₁.length) :
        (Shuffle.roll z₁.length 1).act (l ++ x :: m ++ r) = x :: (l ++ m ++ r) := by
      have := Shuffle.roll_append l [x] (m ++ r)
      rw [e] at this
      simpa using this
    rwa [key _ _ _ _ rfl,key _ _ _ _ (ha.trans hz.symm)] at w

/-- A result of a calculation on stored rows is stored by a reduction. -/
theorem stored_result (f : Frame Γ Δ Ω i j A) (t : Target Γ) (u : Target Δ) (o : Perm.Incomp Ω)
    (jx : JoinOK X) (jy : JoinOK Y) {xs ys E F : List Addr} {x y : Slot} {l m p q : Rows} {D D' : Seq}
    (e : Enumerates Γ (i :: (xs ++ E))) (d : Enumerates Δ (j :: (ys ++ F)))
    (v : View X (i :: (xs ++ E)) (x :: (l ++ blanks D))) (w : View Y (j :: (ys ++ F)) (y :: (m ++ blanks D')))
    (sx : Sound (x::l)) (sy : Sound (y::m)) (lx : l.length = xs.length) (ly : m.length = ys.length)
    (lE : E.length = D.length) (lF : F.length = D'.length)
    (h : Calculate forest x l y m p q) (dz : Draws g (p ++ q)) :
    ∃ Z : Annals Ω, Stores g (xs ++ ys) Z ∧ Reduce f X Y Z := by
  obtain ⟨tx,fx⟩ := f.tail e v.1
  obtain ⟨ty,fy⟩ := f.swap.tail d w.1
  have hd : y.ty = x.ty.dual := by rw [tx,ty]
  obtain ⟨cp,cq,s⟩ := calculate_safe h hd sx sy
  have h' := calculate_pad h hd sx sy D D'
  obtain ⟨cp',cq',s'⟩ := calculate_safe h' hd (Sound.pad sx D) (Sound.pad sy D')
  have en := f.enumerates e d
  have fit : FitsAt Ω (xs ++ E ++ (ys ++ F)) (p ++ blanks D ++ (q ++ blanks D')) :=
    (fx.replace cp').app (fy.replace cq')
  obtain ⟨Z,vz,_⟩ := realize o en fit s'
  have red : Reduce f X Y Z := (large_reduce f t u o jx jy).mp
    ⟨_,_,_,_,_,_,_,_,e,d,v,Sound.pad sx D,w,Sound.pad sy D',h',vz⟩
  refine ⟨Z,?_,red⟩
  have lp := (ctx_length cp).trans lx
  have lq := (ctx_length cq).trans ly
  have key {α : Type} (a b c r : List α) (h₁ : a.length = xs.length) (h₂ : b.length = E.length)
      (h₃ : c.length = ys.length) :
      (beside .nil xs.length (.roll E.length ys.length)).act (a ++ b ++ (c ++ r)) = a ++ c ++ (b ++ r) := by
    rw [List.append_assoc a b,beside_act _ _ _ _ h₁,← h₂,← h₃,← List.append_assoc b c r,Shuffle.roll_append]
    simp [Shuffle.act]
  have lb (D : Seq) : (blanks D : Rows).length = D.length := List.length_map ..
  have vz' := view_act vz (beside .nil xs.length (.roll E.length ys.length))
  rw [key _ _ _ _ rfl rfl rfl,key _ _ _ _ lp ((lb D).trans lE.symm) lq,← blanks_app] at vz'
  have pm : (xs ++ E ++ (ys ++ F)).Perm (xs ++ ys ++ (E ++ F)) := by
    simpa only [List.append_assoc] using (List.perm_append_comm_assoc E ys F).append_left xs
  have en' : Enumerates Ω (xs ++ ys ++ (E ++ F)) :=
    ⟨pm.nodup_iff.mp en.1,fun z => pm.mem_iff.symm.trans (en.2 z)⟩
  have dr := (drawn_pad _).mp (view_drawn (boundary_of_fit o en' vz'.1) vz')
  have iso := dz.drawn.iso dr
  have len : (p ++ q).length = (xs ++ ys).length := by simp [lp,lq]
  refine stores_of ?_ dz.closed (fun u m => len ▸ dz.low m) en' iso
  have := vz'.1
  unfold FitsAt at this
  rw [List.map_append (l₁:=xs ++ ys),ctx_app,List.map_append (l₁:=ctx (p ++ q))] at this
  rw [← dz.seq]
  exact (List.append_inj this (by rw [List.length_map,List.length_map,ctx,List.length_map,len])).1

end PWS.LKStar.Units.Structural.Program.Check

namespace PWS.LKStar.G12

open Units.Structural.Program.Check

theorem b4_sound : Qb4Sound := by
  intro Γ Δ Ω i j A f X Y zs ws x y z k m n σ S h
  have jx := (Units.Structural.Atomic.full_iff S.first.inc S.first.fin X).mp S.left
  have jy := (Units.Structural.Atomic.full_iff S.second.inc S.second.fin Y).mp S.right
  obtain ⟨z₁,z₂,E,a₁,a₂,x',D,rfl,hz,ha,la,lE,dx,sx,e,v⟩ :=
    stored_rows S.holds.1 S.first jx S.nodup.1 S.ports.1
  obtain ⟨w₁,w₂,F,b₁,b₂,y',D',rfl,hw,hb,lb,lF,dy,sy,d,w⟩ :=
    stored_rows S.holds.2 S.second jy S.nodup.2 S.ports.2
  have hd : y'.ty = x'.ty.dual := by rw [(f.tail e v.1).1,(f.swap.tail d w.1).1]
  subst hz
  rw [← ha] at h
  rw [← hb] at h
  obtain ⟨p,q,c,dz⟩ := (run_spec σ n).1 _ _ _ _ _ _ _ _ _ dx dy sx sy hd h
  obtain ⟨Z,st,r⟩ := stored_result f S.first S.second S.out jx jy e d v w (sx.perm List.perm_middle)
    (sy.perm List.perm_middle) la lb lE lF c dz
  refine ⟨Z,?_,r⟩
  have er {α : Type} (a b : List α) (x : α) : (a ++ x :: b).eraseIdx a.length = a ++ b := by
    rw [List.eraseIdx_append_of_length_le (by simp)]; simp
  rw [← hw,er,er]
  exact st

end PWS.LKStar.G12
