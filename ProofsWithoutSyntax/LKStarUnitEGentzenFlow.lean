import ProofsWithoutSyntax.LKStarUnitEGentzenPhase
import ProofsWithoutSyntax.LKStarUnitECompoundMeasure

/-! Isolate a single orientation of the rank-one list calculation.
This definition is used only for comparing the two specifications. -/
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

inductive Flow : Cut
  | erase (A : Formula) (l : Rows) (y : Slot) (m : Rows) :
      Flow (gap A) l y m l (blanks (ctx m))
  | copy {x y : Slot} {l m v w : Rows} :
      x.val ≠ none → y.val ≠ none → Receive forest (run forest 0) x l y m v w →
      Flow x l y m v w

lemma Flow.round (h : Flow x l y m v w) :
    Round forest (run forest 0) x l y m v w := by
  cases h with
  | erase => exact .erase (.left ..)
  | copy a b g => exact .left a b g

lemma Flow.other (h : Flow x l y m v w) :
    Round forest (run forest 0) y m x l w v := by
  cases h with
  | erase => exact .erase (.right ..)
  | copy a b g => exact .right b a g

def Along (L R : Port) (Z : Annals Ω) :=
  ∃ xs ys x l y m v w,
    Enumerates L.Γ (L.x::xs) ∧ Enumerates R.Γ (R.x::ys) ∧
    View L.X (L.x::xs) (x::l) ∧ Sound (x::l) ∧
    View R.X (R.x::ys) (y::m) ∧ Sound (y::m) ∧
    Flow x l y m v w ∧ View Z (xs ++ ys) (v ++ w)

lemma Along.map (t : Along L R Z) (g : Z.toData.Iso Z'.toData) : Along L R Z' := by
  obtain ⟨_,_,_,_,_,_,_,_,e,d,h,s,k,u,b,r⟩ := t
  exact ⟨_,_,_,_,_,_,_,_,e,d,h,s,k,u,b,r.map g⟩

lemma rotate_map {α β γ : Type} {h : α → γ} {k : β → γ} {a b : List α} {u t : List β}
    (e : (a ++ b).map h = (u ++ t).map k) (d : a.length = u.length) :
    (b ++ a).map h = (t ++ u).map k := by
  simp only [List.map_append] at e ⊢
  obtain ⟨x,y⟩ := List.append_inj e (by simpa using d)
  rw [x,y]

lemma rotate_view (h : View Z (xs ++ ys) (v ++ w)) (d : xs.length = v.length) :
    View Z (ys ++ xs) (w ++ v) := by
  obtain ⟨t,N,a,b⟩ := h
  refine ⟨?_,N,⟨rotate_map a.slots d,?_⟩,b⟩
  · unfold FitsAt at *
    simp only [ctx,List.map_map] at t ⊢
    exact rotate_map t d
  · exact fun z n => a.off z (by simpa only [List.mem_append,or_comm] using n)

lemma length_out (f : Atomic.Frame L R Ω) (u : Enumerates L.Γ (L.x::xs))
    (a : View L.X (L.x::xs) (x::l)) (b : View R.X (R.x::ys) (y::m))
    (d : Enumerates R.Γ (R.x::ys)) (s : Sound (x::l)) (t : Sound (y::m))
    (g : Round forest (run forest 0) x l y m v w) :
    xs.length = v.length ∧ ys.length = w.length := by
  obtain ⟨e,h⟩ := (ofPorts f).tail u a.1
  obtain ⟨k,r⟩ := (ofPorts f).swap.tail d b.1
  obtain ⟨p,q,_⟩ := Round.safe (run_correct 0).1 g (by rw [e,k]) s t
  exact ⟨(h.replace p).length,(r.replace q).length⟩

theorem large_iff (f : Atomic.Frame L R Ω) :
    Large forest L.x R.x L.X R.X Z ↔ Along L R Z ∨ Along R L Z := by
  constructor
  · rintro ⟨xs,ys,x,l,y,m,v,w,e,d,a,s,b,t,k,g⟩
    have h := ((ofPorts f).tail e a.1).1
    have r : Round forest (run forest 0) x l y m v w := by
      unfold Calculate at k
      rw [h] at k
      exact k
    have z := (length_out f e a b d s t r).1
    cases r with
    | erase j =>
      cases j with
      | left => exact .inl ⟨_,_,_,_,_,_,_,_,e,d,a,s,b,t,.erase ..,g⟩
      | right => exact .inr ⟨_,_,_,_,_,_,_,_,d,e,b,t,a,s,.erase ..,rotate_view g z⟩
    | left i j u => exact .inl ⟨_,_,_,_,_,_,_,_,e,d,a,s,b,t,.copy i j u,g⟩
    | right i j u => exact .inr ⟨_,_,_,_,_,_,_,_,d,e,b,t,a,s,.copy j i u,rotate_view g z⟩
  · rintro (⟨_,_,_,_,_,_,_,_,e,d,a,s,b,t,k,g⟩|⟨_,_,_,_,_,_,_,_,d,e,b,t,a,s,k,g⟩)
    · refine ⟨_,_,_,_,_,_,_,_,e,d,a,s,b,t,?_,g⟩
      rw [Calculate,((ofPorts f).tail e a.1).1]; exact k.round
    · refine ⟨_,_,_,_,_,_,_,_,e,d,a,s,b,t,?_,
        rotate_view g (length_out f.swap d b a e t s k.round).1⟩
      rw [Calculate,((ofPorts f).tail e a.1).1]; exact k.other

lemma hit_iff (h : View L.X (L.x::xs) (x::l)) : Nonempty L.Hit ↔ x.val ≠ none := by
  obtain ⟨_,N,a,t⟩ := h
  rw [← (List.cons.inj a.slots).1,← t.hit]
  exact ⟨fun ⟨i⟩ => ⟨_,(L.fibre i).2⟩,fun ⟨x,e⟩ => ⟨L.fibre.symm ⟨x,e⟩⟩⟩

lemma Flow.allowed (u : Flow x l y m v w) (h : View L.X (L.x::xs) (x::l))
    (g : View R.X (R.x::ys) (y::m)) : Allowed L R := by
  intro a
  cases u with
  | erase => exact ((hit_iff h).mp a rfl).elim
  | copy _ b _ => exact (hit_iff g).mpr b

theorem along_total (f : Atomic.Frame L R Ω) (ok : Allowed L R)
    (a : Target L.Γ) (b : Target R.Γ) (o : Perm.Incomp Ω)
    (h : JoinOK L.X) (g : JoinOK R.X) : ∃ Z : Annals Ω, Along L R Z := by
  obtain ⟨xs,e⟩ := enumerate_first a L.lit
  obtain ⟨ys,d⟩ := enumerate_first b R.lit
  obtain ⟨x,l,u,s⟩ := present_head a.inc e h
  obtain ⟨y,m,z,t⟩ := present_head b.inc d g
  obtain ⟨hx,i⟩ := (ofPorts f).tail e u.1
  obtain ⟨hy,j⟩ := (ofPorts f).swap.tail d z.1
  have k : y.ty = x.ty.dual := by rw [hx,hy]
  have c : ∃ v w, Flow x l y m v w := by
    cases x with
    | gap => exact ⟨_,_,.erase ..⟩
    | hit p =>
      have pos : (hit p).val ≠ none := by simp [Cell.val]
      have r := (hit_iff z).mp (ok ((hit_iff u).mpr pos))
      obtain ⟨_,_,q⟩ := Receive.total (run_correct 0).1 (run_correct 0).2
        (by rw [hx]; simp [rank]) k s t (by rw [hx]; trivial) pos r
      exact ⟨_,_,.copy pos r q⟩
  obtain ⟨v,w,r⟩ := c
  obtain ⟨i',j',s'⟩ := Round.safe (run_correct 0).1 r.round k s t
  obtain ⟨Z,p,_⟩ := realize o ((ofPorts f).enumerates e d)
    ((i.replace i').app (j.replace j')) s'
  exact ⟨Z,_,_,_,_,_,_,_,_,e,d,u,s,z,t,r,p⟩

end Graft

end PWS.LKStar.Units.Structural.Gentzen
