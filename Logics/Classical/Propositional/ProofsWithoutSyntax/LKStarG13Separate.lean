import ProofsWithoutSyntax.LKStarG12Shared
import ProofsWithoutSyntax.LKStarAgreementInvariant
import ProofsWithoutSyntax.LKStarG12Timing

/-!
# G13 E1: the criterion for single copies, on the two inputs

`Clean` of G8k speaks about the cut formula in place between the two inputs. `Separate` says the
same about the tables of the two inputs alone. For a connective w of the cut formula, two links
hang together if a chain of the following steps leads from one to the other: an edge outside the
port, or a common subformula of the cut formula that branches off above w. The criterion is that
no such chain leads from one input to the other below w, or from one side of a conjunction of an
input to the other.

`e1` proves the equivalence for Mix-free inputs that use a compound formula as a single copy.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G13

open PWS.LKStar.Formula Hughes Hughes.Linking
open PWS.LKStar.G12 (Input NoMix Agreement)
open PWS.LKStar.G12.Fibres (indices indices_spec)
open Perm (Addr ASeq)
open Image (Annals)

variable {κ μ : Type}

/-- The leaf of the port at which an end of one of the inputs lies, if it does. -/
def seat (T : Table κ) (U : Table μ) (i j : Addr) : Token (κ ⊕ μ) → Option Path
  | (.inl k,b) => if (T.loc (k,b)).1 = i then some (T.loc (k,b)).2 else none
  | (.inr k,b) => if (U.loc (k,b)).1 = j then some (U.loc (k,b)).2 else none

/-- One step between links that hang together around the connective at w. -/
inductive Tie (T : Table κ) (U : Table μ) (i j : Addr) (w : Path) : κ ⊕ μ → κ ⊕ μ → Prop
  | left {u v} (a : T.adj u v = true) (n : (T.loc u).1 ≠ i) : Tie T U i j w (.inl u.1) (.inl v.1)
  | right {u v} (a : U.adj u v = true) (n : (U.loc u).1 ≠ j) : Tie T U i j w (.inr u.1) (.inr v.1)
  | port {x y p q} (a : seat T U i j x = some p) (b : seat T U i j y = some q)
      (h : Beside w p q) : Tie T U i j w x.1 y.1

/-- The links hang together around the connective at w. -/
abbrev Tied (T : Table κ) (U : Table μ) (i j : Addr) (w : Path) : κ ⊕ μ → κ ⊕ μ → Prop :=
  Relation.EqvGen (Tie T U i j w)

/-- The paths p and q part at w. -/
def Fork (w p q : Path) : Prop := ∃ a p' q', p = w ++ a :: p' ∧ q = w ++ (!a) :: q'

/-- **The criterion for single copies.** -/
structure Separate (T : Table κ) (U : Table μ) (i j : Addr) : Prop where
  /-- Below w no link of one input hangs together with a link of the other. -/
  sides : ∀ w u v, (T.loc u).1 = i → w <+: (T.loc u).2 → (U.loc v).1 = j → w <+: (U.loc v).2 →
    ¬ Tied T U i j w (.inl u.1) (.inr v.1)
  /-- Two ends that are joined at w hang together in no other way. -/
  first : ∀ w u v, (T.loc u).1 = i → T.adj u v = true → Fork w (T.loc u).2 (T.loc v).2 →
    ¬ Tied T U i j w (.inl u.1) (.inl v.1)
  second : ∀ w u v, (U.loc u).1 = j → U.adj u v = true → Fork w (U.loc u).2 (U.loc v).2 →
    ¬ Tied T U i j w (.inr u.1) (.inr v.1)

/-! ## The same as `Clean` -/

variable {Γ Δ Ω : ASeq} {i j c : Addr} {A : Formula} {P P' : Annals Γ} {Q Q' : Annals Δ}

/-- The ends at the cut are the ends at the ports. -/
lemma seat_iff (f : Compound.Frame Γ Δ Ω i j A) (h : Clear Ω c)
    (x : Token ((ofAnnals P).ι ⊕ (ofAnnals Q).ι)) (p : Path) :
    seat (indices P) (indices Q) i j x = some p ↔
      ∃ s, ((ofAnnals P).encode (ofAnnals Q) f h).loc x = (c,s :: p) := by
  obtain ⟨k|k,b⟩ := x
  · change (if ((ofAnnals P).loc (k,b)).1 = i then _ else _) = _ ↔
      ∃ s, plant i c false ((ofAnnals P).loc (k,b)) = _
    by_cases r : ((ofAnnals P).loc (k,b)).1 = i
    · rw [ite_eq_left r]
      have : (ofAnnals P).loc (k,b) = (i,((ofAnnals P).loc (k,b)).2) := Prod.ext r rfl
      rw [this,plant_at]
      exact ⟨fun e => ⟨false,congrArg (fun q => (c,false :: q)) (Option.some.inj e)⟩,
        fun ⟨s,e⟩ => congrArg some (List.cons.inj (congrArg Prod.snd e)).2⟩
    · rw [ite_eq_right r,plant_off r]
      exact ⟨fun e => (Option.some_ne_none _ e.symm).elim,fun ⟨s,e⟩ =>
        ((plant_first f h).off r ((ofAnnals P).leaf (k,b)).live (congrArg Prod.fst e)).elim⟩
  · change (if ((ofAnnals Q).loc (k,b)).1 = j then _ else _) = _ ↔
      ∃ s, plant j c true ((ofAnnals Q).loc (k,b)) = _
    by_cases r : ((ofAnnals Q).loc (k,b)).1 = j
    · rw [ite_eq_left r]
      have : (ofAnnals Q).loc (k,b) = (j,((ofAnnals Q).loc (k,b)).2) := Prod.ext r rfl
      rw [this,plant_at]
      exact ⟨fun e => ⟨true,congrArg (fun q => (c,true :: q)) (Option.some.inj e)⟩,
        fun ⟨s,e⟩ => congrArg some (List.cons.inj (congrArg Prod.snd e)).2⟩
    · rw [ite_eq_right r,plant_off r]
      exact ⟨fun e => (Option.some_ne_none _ e.symm).elim,fun ⟨s,e⟩ =>
        ((plant_second f h).off r ((ofAnnals Q).leaf (k,b)).live (congrArg Prod.fst e)).elim⟩

lemma tie_iff (f : Compound.Frame Γ Δ Ω i j A) (h : Clear Ω c) (w : Path)
    (k l : (ofAnnals P).ι ⊕ (ofAnnals Q).ι) :
    Tie (indices P) (indices Q) i j w k l ↔ Hung (start f h (ofAnnals P) (ofAnnals Q)) c w k l := by
  have outL (u : Token (ofAnnals P).ι) : (plant i c false ((ofAnnals P).loc u)).1 ∉
      ({c} : Finset Addr) ↔ ((ofAnnals P).loc u).1 ≠ i := by
    rw [Finset.mem_singleton]
    exact not_congr ((plant_first f h).plant_root ((ofAnnals P).leaf u))
  have outR (u : Token (ofAnnals Q).ι) : (plant j c true ((ofAnnals Q).loc u)).1 ∉
      ({c} : Finset Addr) ↔ ((ofAnnals Q).loc u).1 ≠ j := by
    rw [Finset.mem_singleton]
    exact not_congr ((plant_second f h).plant_root ((ofAnnals Q).leaf u))
  constructor
  · rintro (⟨a,n⟩|⟨a,n⟩|⟨a,b,m⟩)
    · rename_i u v
      exact .edge (S:=start f h (ofAnnals P) (ofAnnals Q)) (u:=(.inl u.1,u.2)) (v:=(.inl v.1,v.2))
        (of_decide_eq_true a : (ofAnnals P).C.Adj u v) ((outL u).mpr n)
    · rename_i u v
      exact .edge (S:=start f h (ofAnnals P) (ofAnnals Q)) (u:=(.inr u.1,u.2)) (v:=(.inr v.1,v.2))
        (of_decide_eq_true a : (ofAnnals Q).C.Adj u v) ((outR u).mpr n)
    · obtain ⟨s,a⟩ := (seat_iff f h _ _).mp a
      obtain ⟨t,b⟩ := (seat_iff f h _ _).mp b
      exact .port (S:=start f h (ofAnnals P) (ofAnnals Q)) a b m
  · rintro (⟨a,n⟩|⟨e,m,n⟩|⟨a,b,m⟩)
    · rename_i u v
      obtain ⟨u|u,s⟩ := u <;> obtain ⟨v|v,t⟩ := v
      · exact .left (u:=(u,s)) (v:=(v,t))
          (decide_eq_true (show (ofAnnals P).C.Adj (u,s) (v,t) from a)) ((outL (u,s)).mp n)
      · exact ((outL (u,s)).mp n a.1).elim
      · exact ((outR (u,s)).mp n a.2).elim
      · exact .right (u:=(u,s)) (v:=(v,t))
          (decide_eq_true (show (ofAnnals Q).C.Adj (u,s) (v,t) from a)) ((outR (u,s)).mp n)
    · exact (n (Finset.mem_singleton.mp m)).elim
    · exact .port ((seat_iff f h _ _).mpr ⟨_,a⟩) ((seat_iff f h _ _).mpr ⟨_,b⟩) m

lemma eqv_mono {α : Type} {r s : α → α → Prop} (h : ∀ a b, r a b → s a b) {a b : α}
    (k : Relation.EqvGen r a b) : Relation.EqvGen s a b := by
  induction k with
  | rel a b k => exact .rel _ _ (h a b k)
  | refl a => exact .refl a
  | symm _ _ _ k => exact .symm _ _ k
  | trans _ _ _ _ _ k l => exact .trans _ _ _ k l

lemma tied_iff (f : Compound.Frame Γ Δ Ω i j A) (h : Clear Ω c) (w : Path)
    (k l : (ofAnnals P).ι ⊕ (ofAnnals Q).ι) : Tied (indices P) (indices Q) i j w k l ↔
      Conn (start f h (ofAnnals P) (ofAnnals Q)) c w k l :=
  ⟨eqv_mono fun k l => (tie_iff f h w k l).mp,eqv_mono fun k l => (tie_iff f h w k l).mpr⟩

/-- For single copies `Clean` is the condition on the two tables. -/
theorem clean_iff (f : Compound.Frame Γ Δ Ω i j A) (fin : {z | Ω z ≠ none}.Finite)
    (o : OnceEach P Q i j A) : Clean f P Q ↔ Separate (indices P) (indices Q) i j := by
  obtain ⟨c,h⟩ := exists_clear fin
  rw [(criteria_at f h).1]
  let S := start f h (ofAnnals P) (ofAnnals Q)
  have locL (u : Token (ofAnnals P).ι) {p} (e : (ofAnnals P).loc u = (i,p)) :
      S.X.loc (.inl u.1,u.2) = (c,false :: p) := by
    change plant i c false ((ofAnnals P).loc u) = _
    rw [e,plant_at]
  have locR (u : Token (ofAnnals Q).ι) {p} (e : (ofAnnals Q).loc u = (j,p)) :
      S.X.loc (.inr u.1,u.2) = (c,true :: p) := by
    change plant j c true ((ofAnnals Q).loc u) = _
    rw [e,plant_at]
  constructor
  · intro k
    refine ⟨?_,?_,?_⟩
    · rintro w u v hu ⟨p,hp⟩ hv ⟨q,hq⟩ r
      have a := locL u (p:=w ++ p) (Prod.ext hu hp.symm)
      have b := locR v (p:=w ++ q) (Prod.ext hv hq.symm)
      exact Bool.false_ne_true (k w a b ((tied_iff f h w _ _).mp r)).1
    · rintro w u v hu a ⟨b,p,q,hp,hq⟩ r
      have a : (ofAnnals P).C.Adj u v := of_decide_eq_true a
      have hv := ((ofAnnals P).hom a).1.symm.trans hu
      have x := locL u (Prod.ext hu hp)
      have y := locL v (Prod.ext hv hq)
      refine ((k w x y ((tied_iff f h w _ _).mp r)).2 rfl rfl).elim (fun e => ?_) fun n => n ?_
      · cases b <;> cases e
      · exact S.X.hom (u:=(.inl u.1,u.2)) (v:=(.inl v.1,v.2)) a
    · rintro w u v hu a ⟨b,p,q,hp,hq⟩ r
      have a : (ofAnnals Q).C.Adj u v := of_decide_eq_true a
      have hv := ((ofAnnals Q).hom a).1.symm.trans hu
      have x := locR u (Prod.ext hu hp)
      have y := locR v (Prod.ext hv hq)
      refine ((k w x y ((tied_iff f h w _ _).mp r)).2 rfl rfl).elim (fun e => ?_) fun n => n ?_
      · cases b <;> cases e
      · exact S.X.hom (u:=(.inr u.1,u.2)) (v:=(.inr v.1,v.2)) a
  · intro k w u v s t p q hu hv r
    have r := (tied_iff f h w _ _).mpr r
    -- the end of an input at the cut
    have side {x : Token ((ofAnnals P).ι ⊕ (ofAnnals Q).ι)} {s p} (e : S.X.loc x = (c,s :: p)) :
        (s = false ∧ ∃ u, x = (.inl u.1,u.2) ∧ (ofAnnals P).loc u = (i,p)) ∨
          s = true ∧ ∃ u, x = (.inr u.1,u.2) ∧ (ofAnnals Q).loc u = (j,p) := by
      obtain ⟨x|x,b⟩ := x
      · left
        change plant i c false ((ofAnnals P).loc (x,b)) = _ at e
        have m := ((plant_first f h).plant_root ((ofAnnals P).leaf (x,b))).mp (by rw [e])
        have z : (ofAnnals P).loc (x,b) = (i,((ofAnnals P).loc (x,b)).2) := Prod.ext m rfl
        rw [z,plant_at] at e
        obtain ⟨rfl,d⟩ := List.cons.inj (congrArg Prod.snd e)
        exact ⟨rfl,(x,b),rfl,Prod.ext m d⟩
      · right
        change plant j c true ((ofAnnals Q).loc (x,b)) = _ at e
        have m := ((plant_second f h).plant_root ((ofAnnals Q).leaf (x,b))).mp (by rw [e])
        have z : (ofAnnals Q).loc (x,b) = (j,((ofAnnals Q).loc (x,b)).2) := Prod.ext m rfl
        rw [z,plant_at] at e
        obtain ⟨rfl,d⟩ := List.cons.inj (congrArg Prod.snd e)
        exact ⟨rfl,(x,b),rfl,Prod.ext m d⟩
    have cross {B : Formula} {s : Bool} {x y : Path} {l m : Loc} (el : l = (c,s :: x))
        (em : m = (c,s :: y)) (e : B = cond s A.dual A) (a : (raw S.Γ).Adj l m) : Cross B x y := by
      subst el em e
      exact cross_inside.mp ((raw_at (l:=(c,s :: x)) (cut_at (Ω:=Ω) (A:=A))).mp a).2
    rcases side hu with ⟨rfl,u,rfl,eu⟩|⟨rfl,u,rfl,eu⟩ <;>
      rcases side hv with ⟨rfl,v,rfl,ev⟩|⟨rfl,v,rfl,ev⟩
    · refine ⟨rfl,fun {a b p' q'} hp hq => or_iff_not_imp_left.mpr fun n x => ?_⟩
      subst hp hq
      obtain rfl : b = !a := by cases a <;> cases b <;> simp_all
      refine k.first w u v (by rw [show (indices P).loc u = _ from eu])
        (decide_eq_true (o.1.adj eu ev (cross hu hv rfl x))) ?_ r
      exact ⟨a,p',q',congrArg Prod.snd eu,congrArg Prod.snd ev⟩
    · exact (k.sides w u v (by rw [show (indices P).loc u = _ from eu])
        (by rw [show (indices P).loc u = _ from eu]; exact ⟨p,rfl⟩)
        (by rw [show (indices Q).loc v = _ from ev])
        (by rw [show (indices Q).loc v = _ from ev]; exact ⟨q,rfl⟩) r).elim
    · exact (k.sides w v u (by rw [show (indices P).loc v = _ from ev])
        (by rw [show (indices P).loc v = _ from ev]; exact ⟨q,rfl⟩)
        (by rw [show (indices Q).loc u = _ from eu])
        (by rw [show (indices Q).loc u = _ from eu]; exact ⟨p,rfl⟩) (.symm _ _ r)).elim
    · refine ⟨rfl,fun {a b p' q'} hp hq => or_iff_not_imp_left.mpr fun n x => ?_⟩
      subst hp hq
      obtain rfl : b = !a := by cases a <;> cases b <;> simp_all
      refine k.second w u v (by rw [show (indices Q).loc u = _ from eu])
        (decide_eq_true (o.2.adj eu ev (cross hu hv rfl x))) ?_ r
      exact ⟨a,p',q',congrArg Prod.snd eu,congrArg Prod.snd ev⟩

/-- **E1.** For Mix-free inputs that use the compound formula as a single copy, early collection
agrees with G8b iff the two inputs are separate. -/
theorem e1 (f : Compound.Frame Γ Δ Ω i j A) (I : Input f) (N : NoMix P Q)
    (o : OnceEach P Q i j A) : Agreement f P Q ↔ Separate (indices P) (indices Q) i j := by
  rw [← clean_iff f (f.finite I.first I.second) o]
  exact ⟨G12.a1 Γ Δ Ω i j A f P Q I N o,
    fun k => clean_agrees f I.first I.second I.out N.1 N.2 o k⟩

/-- Isomorphic inputs get the same answer. -/
theorem e1_invariant (f : Compound.Frame Γ Δ Ω i j A) (fin : {z | Ω z ≠ none}.Finite)
    (o : OnceEach P Q i j A) (o' : OnceEach P' Q' i j A) (x : P.toData.Iso P'.toData)
    (y : Q.toData.Iso Q'.toData) :
    Separate (indices P) (indices Q) i j ↔ Separate (indices P') (indices Q') i j := by
  rw [← clean_iff f fin o,← clean_iff f fin o']
  exact (criteria_iso f fin x y).1

end PWS.LKStar.G13
