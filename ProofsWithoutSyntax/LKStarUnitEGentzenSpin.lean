import ProofsWithoutSyntax.LKStarUnitEGentzenBroken
import ProofsWithoutSyntax.LKStarUnitEGentzenRepresent

/-! The actual and rule can be used on the returned proofs. Excision
at a cut-free interface implements precisely the lost-input calculation. -/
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
open PWS.LKStar.Gentzen (Shuffle)

variable {x y z : Slot} {l m k : Rows} {K : Set ℕ} {u : Addr} {xs ys zs : List Addr}
  {p q : Code}

lemma tensor_code (h : Free p (ctx (x :: l))) (g : Free q (ctx (y :: m))) :
    Free (.tensor l.length p q) (conj x.ty y.ty :: ctx (l ++ m)) := by
  rw [ctx_cons] at h g
  simpa using Judges.tensor h g

lemma tensor_broken (a : Paint p (x::l)) (b : Paint q (y::m))
    (h : Sound (x::l)) (g : Sound (y::m)) (d : Disjoint (ends (x::l)) (ends (y::m)))
    (n : Perm.Nice (u :: (xs ++ ys))) (c : xs.length = l.length) (e : ys.length = m.length) :
    ∃ f : ((Code.tensor l.length p q).write (u :: (xs ++ ys))).Wire → ℕ,
      Function.Injective f ∧ Weak.Full.lax ((Code.tensor l.length p q).write (u :: (xs ++ ys))) f = broken x y l m u (xs ++ ys) := by
  obtain ⟨f,i,t⟩ := a.draws h.nd (split_left n) (by simp [c])
  obtain ⟨j,o,v⟩ := b.draws g.nd (split_right n) (by simp [e])
  have hp := (a.free.printed (split_left n) (by simp [c])).wf
  have hq := (b.free.printed (split_right n) (by simp [e])).wf
  have nd : Elementary.Fresh ((x::l) ++ (y::m)) := (h.mix g d).nd
  have r : (Code.tensor l.length p q).write (u :: (xs ++ ys)) =
      .and u (p.write ((0::u)::xs)) (q.write ((1::u)::ys)) := by
    simp [Code.write,← c]
  rw [r]
  refine ⟨Sum.elim f j,Weak.Full.sum_inj i o (ink_disjoint hp hq t v nd),?_⟩
  change Perm.andOp u (Perm.andV (fork true) u (Weak.Full.lax _ f) (Weak.Full.lax _ j))
    (Weak.Full.lax _ f) (Weak.Full.lax _ j) = _
  rw [t,v]
  simp only [ink,broken,List.map_cons,List.map_append]
  have r' : Perm.andV (fork true) u
      (table ((0::u)::xs) (x.draw :: l.map Cell.draw))
      (table ((1::u)::ys) (y.draw :: m.map Cell.draw)) =
      some (fork true x.draw y.draw) := by simp [Perm.andV,table]
  rw [r']
  exact table_and (by simp [c]) n _ _ _ _

theorem Lost.rep (v : Lost x l y m k K) (h : Sound (x::l)) (g : Sound (y::m))
    (d : Disjoint (ends (x::l)) (ends (y::m))) (a : Paint p (x::l)) (b : Paint q (y::m))
    (s : Sound (Cell.gap (conj x.ty y.ty) :: k)) (t : ctx k = ctx l ++ ctx m) :
    Rep (.tensor l.length p q) (Cell.gap (conj x.ty y.ty) :: k) := by
  have w : ctx (Cell.gap (conj x.ty y.ty) :: k) = conj x.ty y.ty :: ctx (l ++ m) := by
    rw [ctx_cons,t,ctx_app]; rfl
  apply rep_of_all s (w.symm ▸ tensor_code a.free b.free)
  intro zs r
  have e := r.len
  simp only [w,List.length_cons,ctx_len] at e
  obtain _ | ⟨u,zs⟩ := zs
  · cases e
  obtain ⟨xs,ys,rfl,c,i⟩ := unpack (u:=zs) (v:=l) (w:=m) (Nat.succ.inj e)
  obtain ⟨f,j,o⟩ := tensor_broken a b h g d r.nice c i
  refine ⟨f,j,?_⟩
  let t' := r.print (a:=.tensor l.length p q) (w.symm ▸ tensor_code a.free b.free)
  have eq : ((Code.tensor l.length p q).write (u :: (xs ++ ys))).concl =
      table (u::(xs ++ ys)) (conj x.ty y.ty :: ctx (l ++ m)) := t'.proves.2.1.trans (by rw [w])
  change Weak.Full.sem _ f = _
  have ord : ((Code.tensor l.length p q).write (u :: (xs ++ ys))).Ordinary := t'.ord
  rw [Weak.Full.sem_ordinary ord,eq,o,v.hub h g d r.nice.nodup (Nat.succ.inj e)]
  exact v.cut h g _ _

theorem Rep.spin (a : Rep p (x::l)) (b : Rep q (y::m))
    (d : Disjoint (ends (x::l)) (ends (y::m))) (v : Spin x l y m z k) :
    Rep (.tensor l.length p q) (z :: k) := by
  obtain ⟨p',e,r⟩ := a.witness
  obtain ⟨q',f,t⟩ := b.witness
  have h := a.sound
  have g := b.sound
  have s := v.sound h g d
  have u := v.types
  have c : Convert (ctx (z :: k)) (.tensor l.length p q) (.tensor l.length p' q') := by
    rw [ctx_cons] at e f
    simpa [u.1,u.2] using e.tensor f
  apply Rep.change _ c.symm
  cases v with
  | join => exact (r.rep h).tensor (t.rep g) d
  | left _ j => exact (lost_left h g d j).rep h g d r t s u.2
  | right _ j => exact (lost_right h g d j).rep h g d r t s u.2

end PWS.LKStar.Units.Structural.Gentzen
