import ProofsWithoutSyntax.LKStarG12Erase
import ProofsWithoutSyntax.LKStarG11Small

/-! # c3: weakenings and marks above a proof commute

With Mix an axiom is a contraction of two copies of itself, one of them dead (`split`). A
weakening can move to either copy. So two neighbouring weakenings or marks can be exchanged at the
axioms, and by induction above every proof without `∗` (`flat`). The schemes `ww`, `m2wk`,
`m2comm` and `m2idem` are therefore redundant. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Erase

variable [Fam]

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Weak (addRoot)
open PWS.LKStar.Weak.Marked
open PWS.LKStar.Weak.Marked.Small (Two)
open PWS.LKStar.Syn.Need (Nm R sch)

variable {p q t u P Q : MPT} {x y z a b : Addr} {A B D : Formula} {r : URule} {n : ℕ}

abbrev W := Walk core

/-- The two inputs of a unary rule. -/
def i₀ : URule → ℕ | .ctr => 2 | _ => 0
def i₁ : URule → ℕ | .ctr => 3 | _ => 1

lemma keep {n : Nm} (m : R n p q) (k : n ∈ basic := by simp [basic]) : Route p q :=
  Route.rule (List.mem_append_left _ k) m

lemma law (e : FRule p q) (h : MGood p) : MGood q := by
  have l := e.law h
  exact h.build l.1 l.2.1

/-! ## Weakenings move up -/

lemma intoR (side : .wandR ∈ Fam.more) (d : Indep y x) : Route (.wk y B (.and x p q)) (.and x p (.wk y B q)) := by
  intro h
  obtain ⟨l,b,c,e,f,_,_⟩ := h.wk.and_facts
  have n := h.1.2
  rw [Weak.Marked.and_concl_of_ne d.ne (d.ne_cons 0) (d.ne_cons 1),Option.or_eq_none_iff] at n
  apply Walk.symm
  apply Route.rule (List.mem_append_right _ side) (.wandR (d.ne_cons 1))
  refine h.build ⟨h.wk.1.1,⟨h.wk.1.2.1,n.2⟩,l,?_,c,?_,?_⟩ ?_
  · simp [MPT.concl,addRoot,(d.ne_cons 1).symm,b]
  · simp [MPT.concl,addRoot,d.ne.symm,e]
  · intro z
    by_cases k : z = y
    · exact .inl (k ▸ n.1)
    simpa [MPT.concl,addRoot,k] using f z
  funext z
  by_cases k : z = y
  · simp [MPT.concl,addRoot,andOp,k,d.ne,d.ne_cons,n.1]
  simp [MPT.concl,addRoot,andSeq,andV,andOp,k,(d.ne_cons 1).symm]

lemma intoL (side : .wandL ∈ Fam.more) (d : Indep y x) :
    Route (.wk y B (.and x p q)) (.and x (.wk y B p) q) := by
  intro h
  obtain ⟨l,b,c,e,f,_,_⟩ := h.wk.and_facts
  have n := h.1.2
  rw [Weak.Marked.and_concl_of_ne d.ne (d.ne_cons 0) (d.ne_cons 1),Option.or_eq_none_iff] at n
  apply Walk.symm
  apply Route.rule (List.mem_append_right _ side) (.wandL (d.ne_cons 0))
  refine h.build ⟨⟨h.wk.1.1,n.1⟩,h.wk.1.2.1,?_,b,?_,e,?_⟩ ?_
  · simp [MPT.concl,addRoot,(d.ne_cons 0).symm,l]
  · simp [MPT.concl,addRoot,d.ne.symm,c]
  · intro z
    by_cases k : z = y
    · exact .inr (k ▸ n.2)
    simpa [MPT.concl,addRoot,k] using f z
  funext z
  by_cases k : z = y
  · simp [MPT.concl,addRoot,andOp,k,d.ne,d.ne_cons]
  simp [MPT.concl,addRoot,andSeq,andV,andOp,k,(d.ne_cons 0).symm]

lemma wun (t : Two r) (b : y ∉ Inputs r x) :
    Route (.un r x (.wk y A p)) (.wk y A (.un r x p)) := by
  rcases t with rfl | rfl
  · exact keep (.wun_or2 b)
  · exact keep (.wun_ctr b)

lemma intoUn (t : Two r) (d : Indep y x) :
    Route (.wk y A (.un r x p)) (.un r x (.wk y A p)) := by
  intro h
  have n := h.1.2
  simp only [MPT.concl,unOp_of_ne _ _ d.ne (d.not_mem_inputs r)] at n
  have c := r.seq_congr (x:=x) (Γ:=(MPT.wk y A p).concl) (Γ':=p.concl)
    (fun i _ => by simp [MPT.concl,addRoot,(d.ne_cons i).symm])
  apply Walk.symm
  apply wun t (d.not_mem_inputs r)
  refine h.build ⟨⟨h.wk.1.1,n⟩,by rw [c]; exact h.wk.1.2.1,
    by simp [MPT.concl,addRoot,d.ne.symm,h.wk.1.2.2]⟩ ?_
  funext z
  simp only [MPT.concl] at c ⊢
  rw [c]
  by_cases k : z = y
  · subst z; rw [unOp_of_ne _ _ d.ne (d.not_mem_inputs r)]; simp [addRoot]
  simp [addRoot,unOp,k]

lemma comm : Route (.mix p q) (.mix q p) := .perm .mixComm

lemma intoMixL : Route (.wk y A (.mix p q)) (.mix (.wk y A p) q) := by
  intro h
  have n : p.concl y = none ∧ q.concl y = none := by
    have := h.1.2; simpa [MPT.concl,mixOp] using this
  apply Walk.symm
  apply keep .wmixL
  refine h.build ⟨⟨h.wk.1.1,n.1⟩,h.wk.1.2.1,fun z => ?_⟩ ?_
  · by_cases k : z = y
    · exact .inr (k ▸ n.2)
    simpa [MPT.concl,addRoot,k] using h.wk.1.2.2 z
  funext z
  by_cases k : z = y <;> simp [MPT.concl,addRoot,mixOp,k]

lemma intoMixR : Route (.wk y A (.mix p q)) (.mix p (.wk y A q)) :=
  comm.wk.trans (intoMixL.trans comm)

lemma markR (a : q.concl y ≠ none) : Route (.mark y (.mix p q)) (.mix p (.mark y q)) :=
  comm.mark.trans ((keep (.m2mixL a)).trans comm)

lemma m2un (t : Two r) : Route (.mark x (.un r x p)) (.un r x (.mark (i₀ r::x) (.mark (i₁ r::x) p))) := by
  rcases t with rfl | rfl
  · exact keep .m2un_or2
  · exact keep .m2un_ctr

lemma m2side (t : Two r) (n : y ≠ x) : Route (.mark y (.un r x p)) (.un r x (.mark y p)) := by
  rcases t with rfl | rfl
  · exact keep (.m2side_or2 n)
  · exact keep (.m2side_ctr n)

/-- A mark can be put over a weakening of another root. -/
lemma mark_over (h : MGood (.wk x A (.mark y p))) : MGood (.mark y (.wk x A p)) := by
  have n : y ≠ x := by rintro rfl; exact h.1.1.2 h.1.2
  exact h.build ⟨⟨h.1.1.1,h.1.2⟩,by simpa [MPT.concl,addRoot,n] using h.1.1.2⟩ rfl

lemma swap_over (h : MGood (.wk x A (.wk y B p))) : MGood (.wk y B (.wk x A p)) := law .ww h

/-! ## Words of weakenings and marks -/

inductive Letter
  | wk (x : Addr) (A : Formula)
  | mark (x : Addr)

open Letter

def put : Letter → MPT → MPT
  | .wk x A, p => .wk x A p
  | .mark x, p => .mark x p

def app (ω : List Letter) (p : MPT) : MPT := ω.foldr put p

variable {l : Letter} {ω v w : List Letter}

@[simp] lemma app_nil : app [] p = p := rfl
@[simp] lemma app_cons : app (l::ω) p = put l (app ω p) := rfl
lemma app_append : app (v ++ w) p = app v (app w p) := by simp [app]

lemma Route.put (e : Route p q) : Route (put l p) (put l q) := by
  cases l with
  | wk => exact e.wk
  | mark => exact e.mark

lemma Route.app (e : Route p q) : Route (app ω p) (app ω q) := by
  induction ω with
  | nil => exact e
  | cons _ _ i => exact i.put

/-- Neighbouring weakenings and marks above `q` commute. -/
structure Calm (q : MPT) : Prop where
  ww {x y : Addr} {A B : Formula} : Route (.wk y B (.wk x A q)) (.wk x A (.wk y B q))
  mw {x y : Addr} {A : Formula} : MGood (.wk x A (.mark y q)) → W (.mark y (.wk x A q)) (.wk x A (.mark y q))
  mm {x y : Addr} : Route (.mark y (.mark x q)) (.mark x (.mark y q))
  one {x : Addr} : Route (.mark x (.mark x q)) (.mark x q)

def Flat (p : MPT) : Prop := ∀ ω, Calm (app ω p)

lemma Flat.put (f : Flat p) : Flat (put l p) := fun ω => by
  have := f (ω ++ [l]); rwa [app_append] at this

/-! ## Unary rules -/

def lift (r : URule) (x : Addr) : Letter → List Letter
  | .wk y A => [.wk y A]
  | .mark y => if y = x then [.mark (i₀ r::x),.mark (i₁ r::x)] else [.mark y]

lemma push_un (t : Two r) :
    Route (app ω (.un r x p)) (.un r x (app (ω.flatMap (lift r x)) p)) := by
  induction ω with
  | nil => exact .refl _
  | cons l ω i =>
    refine Route.trans i.put ?_
    rw [List.flatMap_cons,app_append]
    cases l with
    | wk y A =>
      intro h
      have d : Indep y x := by
        refine h.apart x ?_
        simp [MPT.concl,unOp,h.wk.1.2.1]
      exact intoUn t d h
    | mark y =>
      by_cases e : y = x
      · subst e; simp only [lift,if_true]; exact m2un t
      · simp only [lift,if_neg e]; exact m2side t e

lemma flat_two (t : Two r) (f : Flat p) : Flat (.un r x p) := by
  intro ω
  have c := f (ω.flatMap (lift r x))
  have c1 (l) : Calm (app (l :: ω.flatMap (lift r x)) p) := f _
  have c2 (l m) : Calm (app (l :: m :: ω.flatMap (lift r x)) p) := f _
  have P (v) : Route (app (v ++ ω) (.un r x p))
      (.un r x (app (v.flatMap (lift r x)) (app (ω.flatMap (lift r x)) p))) := by
    have := push_un (x := x) (p := p) (ω := v ++ ω) t
    rwa [List.flatMap_append,app_append (v := List.flatMap _ _)] at this
  have join {v w} (h : MGood (app (v ++ ω) (.un r x p))) (h' : MGood (app (w ++ ω) (.un r x p)))
      (e : MGood (app (v.flatMap (lift r x)) (app (ω.flatMap (lift r x)) p)) →
        MGood (app (w.flatMap (lift r x)) (app (ω.flatMap (lift r x)) p)) →
        W (app (v.flatMap (lift r x)) (app (ω.flatMap (lift r x)) p))
          (app (w.flatMap (lift r x)) (app (ω.flatMap (lift r x)) p))) :
      W (app (v ++ ω) (.un r x p)) (app (w ++ ω) (.un r x p)) := by
    have a := P v h
    have a' := P w h'
    exact a.trans ((e (Route.good a h).un (Route.good a' h').un).un.trans a'.symm)
  constructor
  · intro y z A B h
    exact join (v := [.wk z B,.wk y A]) (w := [.wk y A,.wk z B]) h (law .ww h) fun g _ => c.ww g
  · intro y z A h
    refine join (v := [.mark z,.wk y A]) (w := [.wk y A,.mark z]) (mark_over h) h fun _ g => ?_
    by_cases e : z = x
    · subst e
      simp only [lift,List.flatMap_cons,List.flatMap_nil,if_true,List.append_nil,List.cons_append,
        List.nil_append,app_cons,put,app_nil] at g ⊢
      have a := (c1 (.mark (i₁ r::z))).mw g
      have g' := (mark_over g).mark
      exact (c.mw g').mark.trans a
    · simp only [lift,List.flatMap_cons,List.flatMap_nil,if_neg e,List.append_nil,List.cons_append,
        List.nil_append,app_cons,put,app_nil] at g ⊢
      exact c.mw g
  · intro y z h
    refine join (v := [.mark z,.mark y]) (w := [.mark y,.mark z]) h (law .m2comm h) fun g _ => ?_
    by_cases e : z = x <;> by_cases e' : y = x
    · subst e; subst e'; exact .refl _
    · subst e
      simp only [lift,List.flatMap_cons,List.flatMap_nil,if_true,if_neg e',List.append_nil,
        List.cons_append,List.nil_append,app_cons,put,app_nil] at g ⊢
      have a := (c.mm g.mark).mark (x := i₀ r::z)
      exact a.trans ((c1 (.mark (i₁ r::z))).mm (Route.good a g))
    · subst e'
      simp only [lift,List.flatMap_cons,List.flatMap_nil,if_true,if_neg e,List.append_nil,
        List.cons_append,List.nil_append,app_cons,put,app_nil] at g ⊢
      have a := (c1 (.mark (i₁ r::y))).mm g
      exact a.trans (c.mm (Route.good a g).mark).mark
    · simp only [lift,List.flatMap_cons,List.flatMap_nil,if_neg e,if_neg e',List.append_nil,
        List.cons_append,List.nil_append,app_cons,put,app_nil] at g ⊢
      exact c.mm g
  · intro y h
    refine join (v := [.mark y,.mark y]) (w := [.mark y]) h h.mark fun g _ => ?_
    by_cases e : y = x
    · subst e
      simp only [lift,List.flatMap_cons,List.flatMap_nil,if_true,List.append_nil,
        List.cons_append,List.nil_append,app_cons,put,app_nil] at g ⊢
      have a := ((c1 (.mark (i₁ r::y))).mm g.mark).mark (x := i₀ r::y)
      have g₁ := Route.good a g
      have a₁ := (c2 (.mark (i₁ r::y)) (.mark (i₁ r::y))).one g₁
      have g₂ := Route.good a₁ g₁
      exact a.trans (a₁.trans (c.one g₂.mark).mark)
    · simp only [lift,List.flatMap_cons,List.flatMap_nil,if_neg e,List.append_nil,
        List.cons_append,List.nil_append,app_cons,put,app_nil] at g ⊢
      exact c.one g

lemma fillR : Route (.un (.or₀ B) x p) (.un .or₂ x (.wk (1::x) B p)) := by
  intro h
  have b := h.child_none h.un_seq 1
  simp [MPT.concl,unOp,URule.digits] at b
  obtain ⟨A,k⟩ := Option.ne_none_iff_exists'.mp
    (URule.input_ne_none h.1.2.1 (z:=0::x) (by simp [URule.digits]))
  apply Walk.symm
  apply keep .o3b
  refine h.build ⟨⟨h.un.1,b⟩,by simp [URule.seq,MPT.concl,addRoot,k],
    by simp [MPT.concl,addRoot,h.1.2.2]⟩ ?_
  funext y
  by_cases e : y = 1::x
  · simp [MPT.concl,e,b,unOp,URule.digits]
  simp [MPT.concl,addRoot,URule.seq,unOp,URule.digits,e,k]

lemma fillL : Route (.un (.or₁ A) x p) (.un .or₂ x (.wk (0::x) A p)) := by
  intro h
  have b := h.child_none h.un_seq 0
  simp [MPT.concl,unOp,URule.digits] at b
  obtain ⟨B,k⟩ := Option.ne_none_iff_exists'.mp
    (URule.input_ne_none h.1.2.1 (z:=1::x) (by simp [URule.digits]))
  apply Walk.symm
  apply keep .o3a
  refine h.build ⟨⟨h.un.1,b⟩,by simp [URule.seq,MPT.concl,addRoot,k],
    by simp [MPT.concl,addRoot,h.1.2.2]⟩ ?_
  funext y
  by_cases e : y = 0::x
  · simp [MPT.concl,e,b,unOp,URule.digits]
  simp [MPT.concl,addRoot,URule.seq,unOp,URule.digits,e,k]

lemma good_app (e : W p q) (h : MGood (app ω p)) : MGood (app ω q) := by
  have : Route (app ω p) (app ω q) := Route.app fun _ => e
  exact Route.good (this h) h

/-- A walk between two proofs carries over what holds above one of them. -/
lemma Flat.of_walk (f : Flat q) (e : W p q) : Flat p := by
  intro ω
  have a (v : List Letter) : W (app v (app ω p)) (app v (app ω q)) := by
    have k : ∀ v, W (app v p) (app v q) := by
      intro v
      induction v with
      | nil => exact e
      | cons l _ i => cases l with
        | wk => exact i.wk
        | mark => exact i.mark
    simpa only [app_append] using k (v ++ ω)
  have c := f ω
  have g {v} (h : MGood (app v (app ω p))) : MGood (app v (app ω q)) := Route.good (a v) h
  constructor
  · intro x y A B h
    exact (a [.wk y B,.wk x A]).trans ((c.ww (g (v := [.wk y B,.wk x A]) h)).trans
      (a [.wk x A,.wk y B]).symm)
  · intro x y A h
    exact (a [.mark y,.wk x A]).trans ((c.mw (g (v := [.wk x A,.mark y]) h)).trans
      (a [.wk x A,.mark y]).symm)
  · intro x y h
    exact (a [.mark y,.mark x]).trans ((c.mm (g (v := [.mark y,.mark x]) h)).trans
      (a [.mark x,.mark y]).symm)
  · intro x h
    exact (a [.mark x,.mark x]).trans ((c.one (g (v := [.mark x,.mark x]) h)).trans
      (a [.mark x]).symm)

/-! ## Rules with two premises -/

@[simp] lemma concl_marks {y : Addr} : (put (.mark y) p).concl = p.concl := rfl

/-- How letters are shared between two premises. Weakenings go to the right. -/
structure Cell (f : MPT → MPT → MPT) (γ : ASeq) (d₁ d₂ : Addr → Option Addr) : Prop where
  left {p q t : MPT} : Route p q → Route (f p t) (f q t)
  right {p q t : MPT} : Route p q → Route (f t p) (f t q)
  good {p q : MPT} : MGood (f p q) → MGood p ∧ MGood q
  wk {y : Addr} {A : Formula} {P Q : MPT} : P.concl = γ → Route (.wk y A (f P Q)) (f P (.wk y A Q))
  mark {y : Addr} {P Q : MPT} : P.concl = γ →
    Route (.mark y (f P Q)) (f ((d₁ y).elim P (.mark · P)) ((d₂ y).elim Q (.mark · Q)))

variable {f : MPT → MPT → MPT} {γ : ASeq} {d₁ d₂ : Addr → Option Addr}

def goL (d₁ : Addr → Option Addr) : Letter → List Letter
  | .wk _ _ => []
  | .mark y => (d₁ y).elim [] fun z => [.mark z]
def goR (d₂ : Addr → Option Addr) : Letter → List Letter
  | .wk y A => [.wk y A]
  | .mark y => (d₂ y).elim [] fun z => [.mark z]

lemma concl_goL : (app (ω.flatMap (goL d₁)) p).concl = p.concl := by
  induction ω with
  | nil => rfl
  | cons l ω i =>
    rw [List.flatMap_cons,app_append]
    cases l with
    | wk => simpa [goL] using i
    | mark y => cases h : d₁ y <;> simpa [goL,h] using i

lemma Cell.push (c : Cell f γ d₁ d₂) (e : p.concl = γ) :
    Route (app ω (f p q)) (f (app (ω.flatMap (goL d₁)) p) (app (ω.flatMap (goR d₂)) q)) := by
  induction ω with
  | nil => exact .refl _
  | cons l ω i =>
    refine Route.trans i.put ?_
    rw [List.flatMap_cons,List.flatMap_cons,app_append,app_append]
    have e' := concl_goL (ω := ω) (d₁ := d₁) (p := p) |>.trans e
    cases l with
    | wk y A => exact c.wk e'
    | mark y =>
      have := c.mark (y := y) (Q := app (ω.flatMap (goR d₂)) q) e'
      cases h : d₁ y <;> cases h' : d₂ y <;> simpa [goL,goR,h,h',Erase.put] using this

lemma flat_bin (c : Cell f γ d₁ d₂) (e : p.concl = γ) (F : Flat p) (G : Flat q) : Flat (f p q) := by
  intro ω
  have c₁ := F (ω.flatMap (goL d₁))
  have c₂ := G (ω.flatMap (goR d₂))
  have P (v) := c.push (q := q) (ω := v ++ ω) e
  simp only [List.flatMap_append,app_append (w := List.flatMap _ _)] at P
  have join {v w} (h : MGood (app (v ++ ω) (f p q))) (h' : MGood (app (w ++ ω) (f p q)))
      (a : MGood (app (v.flatMap (goL d₁)) (app (ω.flatMap (goL d₁)) p)) →
        W (app (v.flatMap (goL d₁)) (app (ω.flatMap (goL d₁)) p))
          (app (w.flatMap (goL d₁)) (app (ω.flatMap (goL d₁)) p)))
      (b : MGood (app (v.flatMap (goR d₂)) (app (ω.flatMap (goR d₂)) q)) →
        MGood (app (w.flatMap (goR d₂)) (app (ω.flatMap (goR d₂)) q)) →
        W (app (v.flatMap (goR d₂)) (app (ω.flatMap (goR d₂)) q))
          (app (w.flatMap (goR d₂)) (app (ω.flatMap (goR d₂)) q))) :
      W (app (v ++ ω) (f p q)) (app (w ++ ω) (f p q)) := by
    have g := Route.good (P v h) h
    have k := c.left (t := app (v.flatMap (goR d₂)) (app (ω.flatMap (goR d₂)) q)) a g
    have g' := Route.good k g
    have m := c.right (t := app (w.flatMap (goL d₁)) (app (ω.flatMap (goL d₁)) p))
      (fun x => b x (c.good (Route.good (P w h') h')).2) g'
    exact (P v h).trans (k.trans (m.trans (P w h').symm))
  constructor
  · intro y z A B h
    exact join (v := [.wk z B,.wk y A]) (w := [.wk y A,.wk z B]) h (law .ww h)
      (fun _ => .refl _) fun g _ => c₂.ww g
  · intro y z A h
    refine join (v := [.mark z,.wk y A]) (w := [.wk y A,.mark z]) (mark_over h) h
      (fun _ => ?_) fun _ g => ?_
    · simp only [goL,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.nil_append]
      exact .refl _
    · cases h : d₂ z with
      | none => simp only [goR,List.flatMap_cons,List.flatMap_nil,h,Option.elim]; exact .refl _
      | some _ =>
        simp only [goR,List.flatMap_cons,List.flatMap_nil,h,Option.elim] at g ⊢
        exact c₂.mw g
  · intro y z h
    refine join (v := [.mark z,.mark y]) (w := [.mark y,.mark z]) h (law .m2comm h)
      (fun g => ?_) fun g _ => ?_
    · cases h : d₁ z <;> cases h' : d₁ y <;>
        simp only [goL,List.flatMap_cons,List.flatMap_nil,h,h',Option.elim] at g ⊢ <;>
        first | exact .refl _ | exact c₁.mm g
    · cases h : d₂ z <;> cases h' : d₂ y <;>
        simp only [goR,List.flatMap_cons,List.flatMap_nil,h,h',Option.elim] at g ⊢ <;>
        first | exact .refl _ | exact c₂.mm g
  · intro y h
    refine join (v := [.mark y,.mark y]) (w := [.mark y]) h h.mark (fun g => ?_) fun g _ => ?_
    · cases h : d₁ y <;>
        simp only [goL,List.flatMap_cons,List.flatMap_nil,h,Option.elim] at g ⊢ <;>
        first | exact .refl _ | exact c₁.one g
    · cases h : d₂ y <;>
        simp only [goR,List.flatMap_cons,List.flatMap_nil,h,Option.elim] at g ⊢ <;>
        first | exact .refl _ | exact c₂.one g

lemma mix_cell : Cell .mix γ (fun y => if γ y ≠ none then some y else none)
    (fun y => if γ y ≠ none then none else some y) where
  left e := e.mixL
  right e := e.mixR
  good h := h.mix
  wk _ := intoMixR
  mark := by
    intro y P Q e h
    by_cases k : γ y ≠ none
    · simp only [if_pos k]; exact (keep (.m2mixL (e ▸ k))) h
    · simp only [if_neg k]
      have : Q.concl y ≠ none := by
        have := h.1.2
        push Not at k
        rw [← e] at k
        simpa [MPT.concl,mixOp,k] using this
      exact markR this h

lemma and_cell (side : .wandR ∈ Fam.more) : Cell (.and x) γ
    (fun y => if y = x then some (0::x) else if γ y ≠ none then some y else none)
    (fun y => if y = x then some (1::x) else if γ y ≠ none then none else some y) where
  left e := e.andL
  right e := e.andR
  good h := h.and
  wk _ := fun h => by
    refine intoR side (h.apart x ?_) h
    have := h.wk.and_self
    exact this
  mark := by
    intro y P Q e h
    by_cases j : y = x
    · subst j; simp only [if_true]; exact (keep .m2and) h
    have m : (MPT.and x P Q).concl y ≠ none := h.1.2
    have d := roots_indep h.mark.2 h.mark.and_self m (Ne.symm j)
    by_cases k : γ y ≠ none
    · simp only [if_neg j,if_pos k]; exact (keep (.m2andL (e ▸ k) (d.symm.ne_cons 0))) h
    · simp only [if_neg j,if_neg k]
      have : Q.concl y ≠ none := by
        push Not at k
        rw [← e] at k
        rw [Weak.Marked.and_concl_of_ne j (d.symm.ne_cons 0) (d.symm.ne_cons 1)] at m
        simpa [k] using m
      exact (keep (.m2andR this (d.symm.ne_cons 1))) h

lemma and_cell' (side : .wandL ∈ Fam.more) : Cell (fun q p => .and x p q) γ
    (fun y => if y = x then some (1::x) else if γ y ≠ none then some y else none)
    (fun y => if y = x then some (0::x) else if γ y ≠ none then none else some y) where
  left e := e.andR
  right e := e.andL
  good h := ⟨h.and.2,h.and.1⟩
  wk _ := fun h => intoL side (h.apart x h.wk.and_self) h
  mark := by
    intro y P Q e h
    by_cases j : y = x
    · subst j; simp only [if_true]; exact (keep .m2and) h
    have m : (MPT.and x Q P).concl y ≠ none := h.1.2
    have d := roots_indep h.mark.2 h.mark.and_self m (Ne.symm j)
    by_cases k : γ y ≠ none
    · simp only [if_neg j,if_pos k]; exact (keep (.m2andR (e ▸ k) (d.symm.ne_cons 1))) h
    · simp only [if_neg j,if_neg k]
      have : Q.concl y ≠ none := by
        push Not at k
        rw [← e] at k
        rw [Weak.Marked.and_concl_of_ne j (d.symm.ne_cons 0) (d.symm.ne_cons 1)] at m
        simpa [k] using m
      exact (keep (.m2andL this (d.symm.ne_cons 0))) h

lemma flat_and (F : Flat p) (G : Flat q) : Flat (.and x p q) :=
  Fam.side.elim (fun s => flat_bin (and_cell s) rfl F G)
    fun s => flat_bin (f := fun q p => .and x p q) (and_cell' s) rfl G F

/-! ## Axioms -/

/-- An axiom, dead or not. -/
def leaf (k : Bool) (a b : Addr) (n : ℕ) : MPT := if k then dax a b n else .ax a b n

lemma leaf_concl {k} : (leaf k a b n).concl = (MPT.ax a b n).concl := by cases k <;> rfl

lemma leaf_wf {k} (h : a ≠ b) : (leaf k a b n).WF := by
  cases k
  · exact h
  · exact ⟨h,by simp [MPT.concl,axOp]⟩

lemma leaf_addr {k} {σ : Addr → Addr} : (leaf k a b n).readdress σ = leaf k (σ a) (σ b) n := by
  cases k <;> rfl

/-- The two copies of an axiom. The upper one is dead. -/
def two (k : Bool) (a b : Addr) (n : ℕ) : MPT := .mix (dax (3::a) (3::b) n) (leaf k (2::a) (2::b) n)

lemma absorb : Route (.mix (dax x y n) p) (.wk x (.lit n false) (.wk y (.lit n true) p)) :=
  keep .absorb

lemma split_back {k} (d : Indep a b) (h : MGood (leaf k a b n)) :
    MGood (.un .ctr b (.un .ctr a (two k a b n))) ∧
    W (.un .ctr b (.un .ctr a (two k a b n))) (leaf k a b n) := by
  have ne := d.ne
  have i2 := d.ne_cons 2
  have i3 := d.ne_cons 3
  have j2 := d.symm.ne_cons 2
  have j3 := d.symm.ne_cons 3
  have g : MGood (.un .ctr b (.un .ctr a (two k a b n))) := by
    have s2 : (2::a) ≠ a := by simp
    have s3 : (3::a) ≠ a := by simp
    have t2 : (2::b) ≠ b := by simp
    have t3 : (3::b) ≠ b := by simp
    have co (n b) : contractible (.lit n b) = true := rfl
    have c : (two k a b n).concl = fun z => if z = 2::a ∨ z = 3::a then some (.lit n false) else
        if z = 2::b ∨ z = 3::b then some (.lit n true) else none := by
      funext z
      simp only [two,MPT.concl,leaf_concl,dax,mixOp,axOp]
      by_cases e1 : z = 2::a <;> by_cases e2 : z = 3::a <;> by_cases e3 : z = 2::b <;>
        by_cases e4 : z = 3::b <;> simp_all [Formula.lit]
    have c' : (MPT.un .ctr a (two k a b n)).concl = fun z => if z = a then some (.lit n false) else
        if z = 2::b ∨ z = 3::b then some (.lit n true) else none := by
      funext z
      simp only [MPT.concl,c]
      by_cases e : z = a
      · subst e; simp [unOp,URule.seq,co]
      by_cases e1 : z = 2::a
      · subst e1; simp [unOp,URule.digits,ne]
      by_cases e2 : z = 3::a
      · subst e2; simp [unOp,URule.digits,ne]
      simp [unOp,URule.digits,e,e1,e2]
    refine h.build ⟨⟨⟨⟨(by simpa using ne : (3::a) ≠ 3::b),by simp [MPT.concl,axOp]⟩,leaf_wf (by simpa using ne),?_⟩,?_,?_⟩,?_,?_⟩ ?_
    · intro z
      simp only [leaf_concl,dax,MPT.concl,axOp]
      by_cases e1 : z = 2::a <;> by_cases e2 : z = 2::b <;> simp_all
    · simp [c,URule.seq,co]
    · simp [c,ne,i2,i3]
    · simp [c',URule.seq,co,i2.symm,i3.symm]
    · simp [c',ne.symm]
    · funext z
      rw [leaf_concl]
      simp only [MPT.concl]
      simp only [MPT.concl] at c'
      rw [c']
      by_cases e : z = b
      · subst e; simp [unOp,URule.seq,co,axOp,ne.symm,i2.symm,i3.symm]
      by_cases e1 : z = 2::b
      · subst e1; simp [unOp,URule.digits,axOp,i2.symm]
      by_cases e2 : z = 3::b
      · subst e2; simp [unOp,URule.digits,axOp,i3.symm]
      simp [unOp,URule.digits,axOp,e,e1,e2]
  refine ⟨g,?_⟩
  have a₁ := absorb (g.un.un)
  have g₁ := Route.good (a₁.un (x := a) (r := .ctr)).un g
  have a₂ := (keep .o2b) g₁.un
  have e₂ : (MPT.wk (3::b) (.lit n true) (leaf k (2::a) (2::b) n)).readdress (dropCopy a 2) =
      .wk (3::b) (.lit n true) (leaf k a (2::b) n) := by
    have o (i) : dropCopy a 2 (i::b) = i::b := drop_out fun s =>
      (List.suffix_cons_iff.mp s).elim (d.ne_cons i) d.1
    simp only [MPT.readdress,leaf_addr,o]
    rw [show dropCopy a 2 (2::a) = a from drop_append a 2 []]
  rw [e₂] at a₂
  have g₂ := Route.good a₂.un g₁
  have a₃ := (keep .o2b) g₂
  have e₃ : (leaf k a (2::b) n).readdress (dropCopy b 2) = leaf k a b n := by
    rw [leaf_addr,show dropCopy b 2 (2::b) = b from drop_append b 2 [],drop_out d.2]
  rw [e₃] at a₃
  exact a₁.un.un.trans (a₂.un.trans a₃)

end PWS.LKStar.G12.Erase
