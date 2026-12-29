import ProofsWithoutSyntax.LKStarUnitECompoundSweep

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Compound

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val NetAt)

open Cell
variable {R : Cut} {A : Formula} {z x : Slot} {f p k l m : Rows} {w : Marks} {n : ℕ}

def Positive : Formula → Prop
  | .disj .. => False
  | _ => True

lemma input_cons_inv (e : input w = x :: l) :
    ∃ b t, w = (x,b) :: t ∧ input t = l := by
  rcases w with _|⟨⟨y,b⟩,t⟩
  · cases e
  rw [input_cons,List.cons.injEq] at e
  exact ⟨b,t,by rw [e.1],e.2⟩

lemma input_split (e : input w = l ++ m) : ∃ u v, w = u ++ v ∧ input u = l ∧ input v = m := by
  induction l generalizing w with
  | nil => exact ⟨[],w,rfl,rfl,e⟩
  | cons x l ih =>
    obtain ⟨b,t,rfl,h⟩ := input_cons_inv e
    obtain ⟨u,v,rfl,i,j⟩ := ih h
    exact ⟨(x,b)::u,v,rfl,congrArg (List.cons _) i,j⟩

/-- The opposite port has to be live only when the cut formula is truth.
There a marked singleton could not be consumed. -/
theorem Factor.sweep (s : Safe R) (r : TotalBelow R n) (occupied : A = top → z.val ≠ none)
    (a : z.ty = A.dual) (j : Sound (z :: f)) (u : Positive A) (v : rank A < n+1)
    (h : Factor l) (e : input w = l) (d : Proper A w) :
    ∃ p k, Sweep forest R A z f w p k := by
  induction h generalizing w with
  | one i =>
    obtain ⟨t,w,rfl,ew⟩ := input_cons_inv e
    have hw : w = [] := List.map_eq_nil_iff.mp ew
    subst w
    cases t
    · exact ⟨_,_,.one i⟩
    · have eq : top = A := (proper_true.mp d).1.1
      exact (occupied eq.symm (by rw [bot_gap (a.trans (congrArg dual eq.symm))]; rfl)).elim
  | ax b i =>
    obtain ⟨t,w,rfl,ew⟩ := input_cons_inv e
    obtain ⟨q,w,rfl,ew2⟩ := input_cons_inv ew
    have hw : w = [] := List.map_eq_nil_iff.mp ew2
    subst w
    cases t <;> cases q
    · exact ⟨_,_,.ax b i⟩
    · exact ⟨_,_,.plugR i (proper_true.mp (proper_false.mp d)).1.1⟩
    · exact ⟨_,_,.plugL i (proper_true.mp d).1.1⟩
    · have eq : lit b false = lit b true :=
        (proper_true.mp d).1.1.trans (proper_true.mp (proper_true.mp d).2).1.1.symm
      cases eq
  | perm p _ ih =>
    obtain ⟨t,g,b⟩ := lift_perm _ p.symm e
    obtain ⟨l,k,h⟩ := ih b (fun x m => d x (g.mem_iff.mpr m))
    obtain ⟨m,c⟩ := Route.exists g.symm (h.safe s a j).1
    exact ⟨_,_,.perm c h⟩
  | gap B _ ih =>
    obtain ⟨b,w,rfl,ew⟩ := input_cons_inv e
    cases b with
    | true => exact ((proper_true.mp d).1.2 rfl).elim
    | false =>
      obtain ⟨_,_,h⟩ := ih ew (proper_false.mp d)
      exact ⟨_,_,.gap B h⟩
  | @par x y l _ ih =>
    obtain ⟨b,w,rfl,ew⟩ := input_cons_inv e
    cases b with
    | true =>
      have g := (proper_true.mp d).1.1
      rw [par_ty] at g
      subst A; exact False.elim u
    | false =>
      have i : input ((x,false)::(y,false)::w) = x::y::l := by simp [ew]
      obtain ⟨p,k,h⟩ := ih i (by simp [proper_false.mp d])
      have hp := (h.safe s a j).1
      rw [stay_false,stay_false,ctx_cons,ctx_cons] at hp
      obtain ⟨b,p,rfl,_,hp⟩ := cons_ctx hp
      obtain ⟨c,p,rfl,_,_⟩ := cons_ctx hp
      exact ⟨_,_,.par h⟩

  | @sum x y t l g i k _ ih =>
    obtain ⟨b,w,rfl,ew⟩ := input_cons_inv e
    have q : input ((x,b)::(y,b)::w) = x::y::l := by simp [ew]
    cases b with
    | true =>
      obtain ⟨⟨ha,_⟩,d⟩ := proper_true.mp d
      have hx := g.types.2.symm.trans ha
      obtain ⟨_,_,h⟩ := ih q (proper_true.mpr ⟨⟨hx,i⟩,
        proper_true.mpr ⟨⟨g.types.1.symm.trans hx,k⟩,d⟩⟩)
      exact ⟨_,_,.split g h⟩
    | false =>
      obtain ⟨p,_,h⟩ := ih q (by simp [proper_false.mp d])
      have hp := (h.safe s a j).1
      rw [stay_false,stay_false,ctx_cons,ctx_cons] at hp
      obtain ⟨b,p,rfl,hb,hp⟩ := cons_ctx hp
      obtain ⟨c,p,rfl,hc,_⟩ := cons_ctx hp
      obtain ⟨_,m⟩ := AddCell.exists (hb.trans (g.types.1.trans hc.symm))
      exact ⟨_,_,.sum g m h⟩
  | mix _ _ i k =>
    obtain ⟨w,t,rfl,b,c⟩ := input_split e
    obtain ⟨d,g⟩ := proper_app.mp d
    obtain ⟨p,_,h⟩ := i b d
    obtain ⟨q,_,m⟩ := k c g
    obtain ⟨_,_,l⟩ := Parallel.total p q ((h.safe s a j).2.1.trans (m.safe s a j).2.1.symm)
    exact ⟨_,_,.mix h m l⟩
  | @tensor b c l m _ _ i k =>
    obtain ⟨r',w,rfl,ew⟩ := input_cons_inv e
    obtain ⟨w,t,rfl,h,g⟩ := input_split ew
    have dt : Proper A (w ++ t) := fun x q => d x (List.mem_cons_of_mem _ q)
    obtain ⟨dw,dt⟩ := proper_app.mp dt
    obtain ⟨p,_,i⟩ := i (w:=(hit b,false)::w) (by simp [h]) (proper_false.mpr dw)
    obtain ⟨q,_,k⟩ := k (w:=(hit c,false)::t) (by simp [g]) (proper_false.mpr dt)
    obtain ⟨hp,hd,_⟩ := i.safe s a j
    obtain ⟨hq,he,_⟩ := k.safe s a j
    obtain ⟨x,p,rfl,hx,_⟩ := cons_ctx hp
    obtain ⟨y,q,rfl,hy,_⟩ := cons_ctx hq
    cases r' with
    | false =>
      obtain ⟨_,_,_,o⟩ := Rejoin.total x y p q (hd.trans he.symm)
      exact ⟨_,_,.tensor i k o⟩
    | true =>
      have ha : conj b.1 c.1 = A := (proper_true.mp d).1.1
      have eq : conj x.ty y.ty = A := (congrArg₂ conj hx hy).trans ha
      obtain ⟨_,_,o⟩ := Principal.total s r (x:=x) (y:=y) (l:=p) (m:=q)
        (by rw [eq]; exact v) (a.trans (congrArg dual eq.symm)) hd he
        (i.safe s a j).2.2 (k.safe s a j).2.2 j
      exact ⟨_,_,.fire ha i k o⟩

end PWS.LKStar.Units.Structural.Compound
