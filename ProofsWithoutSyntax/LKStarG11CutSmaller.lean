import ProofsWithoutSyntax.LKStarG11CutABC
import ProofsWithoutSyntax.LKStarHughesEvery

/-!
# The example of `Smaller`

At this literal cut of two Mix-free proofs G8b has two results with seven links each, and they
are also the results of Hughes. McKinley copies the kingdom and gets six links. If the whole
right net is copied instead, his reductions reach one of the two.
-/

noncomputable section

namespace PWS.LKStar.McKinley

open PWS.LKStar.Formula PWS.LKStar.Graph
open PWS.LKStar.Image hiding ends Rows
open PWS.LKStar.Compound (Cell Row Rows Sound live ends View FitsAt Layout Picture)
open PWS.LKStar.Compound.Examples (Positions Check board port)
open Perm (Val andVal Addr ASeq NetAt)
open PWS.LKStar.Hughes (terms_ext)

namespace Smaller

/-- All wires of the right net. -/
def everything : Set ℕ := {3,4,5}

lemma everything_subnet : Subnet everything start.vals := by
  let P₀ : Arm ℕ := ({(0,true),(1,true)},{(3,false),(4,false)})
  have only {P : Arm ℕ} {u v : Token ℕ} (s : Side start.vals P u v)
      (n : ¬ Within everything (P.1 + P.2)) (h : u.1 ∈ everything ∨ v.1 ∈ everything) : P = P₀ := by
    obtain ⟨t,b⟩ := s
    have hu : u ∈ P.1 + P.2 := Multiset.mem_add.mpr (b.imp And.left And.left)
    have hv : v ∈ P.1 + P.2 := Multiset.mem_add.mpr (b.symm.imp And.right And.right)
    have k : ∃ w ∈ P.1 + P.2, w.1 ∈ everything := h.elim (fun h => ⟨u,hu,h⟩) fun h => ⟨v,hv,h⟩
    obtain ⟨w,hw,kw⟩ := k
    rcases tensors t with h|h|h|h|h
    · exact h
    all_goals subst h
    · exfalso; simp at hw; rcases hw with rfl|rfl <;> simp [everything] at kw
    · exfalso; simp at hw; rcases hw with rfl|rfl|rfl <;> simp [everything] at kw
    · exact (n (by simp [Within,everything])).elim
    · exact (n (by simp [Within,everything])).elim
  intro l g c out ⟨e₁,h₁,i₁⟩ ⟨e₂,h₂,i₂⟩
  have m₁ := List.mem_of_mem_head? h₁
  have m₂ := List.mem_of_mem_getLast? h₂
  have a₁ := only (g.1 e₁ m₁) (out e₁ m₁) (.inl i₁)
  have a₂ := only (g.1 e₂ m₂) (out e₂ m₂) (.inr i₂)
  obtain rfl := List.inj_on_of_nodup_map g.2 m₁ m₂ (a₁.trans a₂.symm)
  have no {u : Token ℕ} (h : u ∈ P₀.1) : u.1 ∉ everything := by
    simp only [P₀,Multiset.insert_eq_cons,Multiset.mem_cons,Multiset.mem_singleton] at h
    rcases h with rfl|rfl <;> simp [everything]
  have q := (g.1 e₁ m₁).2
  rw [a₁] at q
  exact q.elim (fun q => no q.1 i₁) fun q => no q.2 i₂

/-- Two witnesses over (p̄ ∧ p̄) ∧ r. -/
def twins : Val ℕ := ⟨(big true 2 6 8 10).1,
  Expansion.plus (big true 2 6 8 10).2 (big true 2 7 9 11).2⟩

def twoR : Val ℕ := ⟨lit 2 true,Expansion.plus (Expansion.one 10 : Expansion ℕ) (Expansion.one 11 : Expansion ℕ)⟩

def wholeMiddle : State ℕ := ⟨[⟨atom 0 true 0,two false 6 8⟩,⟨atom 0 true 2,two false 7 9⟩],
  [.hit (andVal (small false 0 2) (atom 1 false 4)),.hit (atom 1 true 4),.hit twins,.hit twoR]⟩

lemma copy_big (b : Bool) : subV number (subV (copy b) (big true 2 3 4 5)) =
    big true 2 (2*3+b.toNat) (2*4+b.toNat) (2*5+b.toNat) := by
  simp only [big,subV_and,sub_copy]

lemma wholeStep₁ : Step start wholeMiddle := by
  have w : Within everything (Perm.Val.toks (two false 3 4)) := by
    rw [toks_two]; simp [Within,everything]
  have n : ∀ u ∈ Perm.Val.toks (atom 0 true 0) + Perm.Val.toks (atom 0 true 1),
      u.1 ∉ everything := by
    rw [toks_atom,toks_atom]; simp [everything]
  have h := Step.contraction (C:=lit 0 true) .atom .atom (Expansion.one 0 : Expansion ℕ)
    (Expansion.one 1 : Expansion ℕ) (two false 3 4) everything (cs:=[]) (r:=left.tail ++ right.tail)
    w n everything_subnet
  have o0 : 0 ∉ everything := by simp [everything]
  have o1 : 1 ∉ everything := by simp [everything]
  have o2 : 2 ∉ everything := by simp [everything]
  have i5 : 5 ∈ everything := by simp [everything]
  have e₁ : subV number (dupV everything (big false 1 0 1 2)) =
      andVal (small false 0 2) (atom 1 false 4) := by
    rw [big,Example15.dup_and (by rw [toks_and,toks_atom,toks_atom,toks_atom]; simp [Within,everything]),
      Example15.dup_and (by rw [toks_atom,toks_atom]; simp [Within,everything]),subV_and,subV_and,
      Example15.dup_atom_out o0,Example15.dup_atom_out o1,Example15.dup_atom_out o2]; rfl
  have e₂ : subV number (dupV everything (big true 2 3 4 5)) = twins := by
    have w : Within everything (Perm.Val.toks (andVal (atom 0 true 3) (atom 0 true 4)) +
        Perm.Val.toks (atom 2 false 5)) := by
      rw [toks_and,toks_atom,toks_atom,toks_atom]; simp [Within,everything]
    have p : dupV everything (big true 2 3 4 5) = ⟨(big true 2 3 4 5).1,
        Expansion.plus (subV (copy false) (big true 2 3 4 5)).2
          (subV (copy true) (big true 2 3 4 5)).2⟩ :=
      Sigma.ext rfl (heq_of_eq ((join_one _ _).trans (ite_eq_left w)))
    have q (b : Bool) := eq_of_heq (Sigma.mk.inj (copy_big b)).2
    rw [p]
    refine Sigma.ext rfl (heq_of_eq ?_)
    refine Eq.trans (Example15.sub_plus _ _) ?_
    exact congrArg₂ Expansion.plus (q false) (q true)
  have e₃ : subV number (dupV everything (atom 2 true 5)) = twoR := Example15.dup_atom_in i5
  refine h.to rfl (congrArg₂ State.mk ?_ ?_)
  · exact congrArg₂ (fun a b => [a,b])
      (congrArg₂ Cut.mk (sub_copy (a:=0) (s:=true) (b:=false) (i:=0))
        (sub_copy_two (s:=false) (b:=false) (i:=3) (j:=4)))
      (congrArg₂ Cut.mk (sub_copy (a:=0) (s:=true) (b:=false) (i:=1))
        (sub_copy_two (s:=false) (b:=true) (i:=3) (j:=4)))
  · change [Cell.hit (subV number (dupV everything (big false 1 0 1 2))),
      .hit (subV number (dupV everything (atom 1 true 2))),
      .hit (subV number (dupV everything (big true 2 3 4 5))),
      .hit (subV number (dupV everything (atom 2 true 5)))] = _
    rw [e₁,e₂,e₃,Example15.dup_atom_out o2]

/-! ## The two yanks -/

open PWS.LKStar.Hughes (Draft Sketched drawn_and drawn_atom drawn_plus_lit drawn_plus_conj)

lemma toks_drawn {v : Val ℕ} {d : Draft} (h : Sketched (graph v) d) {u : Token ℕ}
    (m : u ∈ v.toks) : u ∈ d.1.map Prod.fst := by
  obtain ⟨p,m⟩ := Graph.mem_support.mp m
  change (u,p) ∈ (graph v).vertices at m
  rw [h.1] at m
  exact List.mem_map_of_mem (f:=Prod.fst) m

abbrev bigD (i j k : ℕ) : Draft := .pair true (.pair true (.leaf i true) (.leaf j true)) (.leaf k false)

lemma big_drawn (i j k : ℕ) : Sketched (graph (big true 2 i j k)) (bigD i j k) :=
  drawn_and (drawn_and (drawn_atom ..) (drawn_atom ..)) (drawn_atom ..)

lemma twins_drawn : Sketched (graph twins) (.glue (bigD 6 8 10) (bigD 7 9 11)) :=
  drawn_plus_conj (big_drawn 6 8 10) (big_drawn 7 9 11)

lemma twoR_drawn : Sketched (graph twoR) (.glue (.leaf 10 true) (.leaf 11 true)) :=
  drawn_plus_lit (drawn_atom 2 true 10) (drawn_atom 2 true 11)

lemma still {v : Val ℕ} {d : Draft} (h : Sketched (graph v) d) {x : ℕ} {T : Expansion ℕ}
    (n : (x,false) ∉ d.1.map Prod.fst) : subV (put x true T) v = v :=
  put_self fun m => n (toks_drawn h m)

def wholeLast : State ℕ := ⟨[⟨atom 0 true 2,two false 7 9⟩],
  [.hit (andVal (andVal (two false 6 8) (atom 0 false 2)) (atom 1 false 4)),.hit (atom 1 true 4),
    .hit twins,.hit twoR]⟩

lemma wholeStep₂ : Step wholeMiddle wholeLast := by
  have h := Step.yank (a:=0) (x:=0)
    (T:=(Expansion.plus (.one 6) (.one 8) : Expansion ℕ))
    (cs:=[⟨atom 0 true 2,two false 7 9⟩]) (r:=wholeMiddle.roots)
  generalize e : (Expansion.plus (.one 6) (.one 8) : Expansion ℕ) = T at h
  refine h.to (by rw [← e]; rfl) (congrArg₂ State.mk ?_ ?_)
  · refine congrArg (fun a => [a]) (congrArg₂ Cut.mk (put_atom (by simp)) ?_)
    rw [sub_two,put_out (by simp),put_out (by simp)]; rfl
  · change [Cell.hit (subV (put 0 true T) (andVal (small false 0 2) (atom 1 false 4))),
      .hit (subV (put 0 true T) (atom 1 true 4)),.hit (subV (put 0 true T) twins),
      .hit (subV (put 0 true T) twoR)] = _
    rw [subV_and,small,subV_and,put_atom (a:=1) (by simp),put_atom (a:=1) (by simp),
      put_atom (a:=0) (y:=2) (by simp),sub_atom,show put 0 true T (0,false) = T from put_hit _ _ _,
      still twins_drawn (by decide),still twoR_drawn (by decide),← e]
    rfl

def wholeResult : Rows :=
  [.hit (andVal (andVal (two false 6 8) (two false 7 9)) (atom 1 false 4)),.hit (atom 1 true 4),
    .hit twins,.hit twoR]

lemma wholeStep₃ : Step wholeLast ⟨[],wholeResult⟩ := by
  have h := Step.yank (a:=0) (x:=2)
    (T:=(Expansion.plus (.one 7) (.one 9) : Expansion ℕ)) (cs:=[]) (r:=wholeLast.roots)
  generalize e : (Expansion.plus (.one 7) (.one 9) : Expansion ℕ) = T at h
  refine h.to (by rw [← e]; rfl) (congrArg₂ State.mk rfl ?_)
  change [Cell.hit (subV (put 2 true T) (andVal (andVal (two false 6 8) (atom 0 false 2)) (atom 1 false 4))),
    .hit (subV (put 2 true T) (atom 1 true 4)),.hit (subV (put 2 true T) twins),
    .hit (subV (put 2 true T) twoR)] = _
  rw [subV_and,subV_and,put_atom (a:=1) (by simp),put_atom (a:=1) (by simp),sub_atom,
    show put 2 true T (2,false) = T from put_hit _ _ _,sub_two,put_out (by simp),put_out (by simp),
    still twins_drawn (by decide),still twoR_drawn (by decide),← e]
  rfl

theorem whole_steps : Steps start ⟨[],wholeResult⟩ :=
  .head wholeStep₁ (.head wholeStep₂ (.single wholeStep₃))

/-! ## The tables -/

open PWS.LKStar.Hughes (Sheet Drafted view_plots drawn_both early_board Lists EliminateEarly Eliminate
  early_literal mixfree_agreement outcomes Tables suited)
open PWS.LKStar.Hughes.Eval (Plots Tab Ctx seqOf survey hub)
open PWS.LKStar.Hughes.Boards (dl root_at port_code)

def sheetS (s : Bool) (q c d i j k : ℕ) : Sheet :=
  [(512,lit 0 (!s),.glue (dl i !s) (dl j !s)),
    (c,conj (conj (lit 0 s) (lit 0 s)) (lit q false),.pair true (.pair true (dl i s) (dl j s)) (dl k false)),
    (d,lit q true,dl k true)]
def sheetR : Sheet := [(1,conj (conj (lit 0 false) (lit 0 false)) (lit 1 false),
    .pair true (.pair true (.glue (dl 6 false) (dl 8 false)) (.glue (dl 7 false) (dl 9 false)))
      (dl 4 false)),(2,lit 1 true,dl 4 true),
  (4,conj (conj (lit 0 true) (lit 0 true)) (lit 2 false),.glue (bigD 6 8 10) (bigD 7 9 11)),
  (8,lit 2 true,.glue (dl 10 true) (dl 11 true))]

def tabX : Tab := [(⟨1,[false,false],20⟩,⟨512,[],0⟩),(⟨1,[false,true],17⟩,⟨512,[],0⟩),
  (⟨1,[true],5⟩,⟨2,[],0⟩)]
def tabY : Tab := [(⟨512,[],0⟩,⟨4,[false,false],24⟩),(⟨512,[],0⟩,⟨4,[false,true],18⟩),
  (⟨4,[true],10⟩,⟨8,[],0⟩)]
def tableR : Tab := [(⟨1,[true],340⟩,⟨2,[],0⟩),(⟨1,[false,false],273⟩,⟨4,[false,false],1152⟩),
  (⟨1,[false,true],69⟩,⟨4,[false,false],4608⟩),(⟨1,[false,false],273⟩,⟨4,[false,true],1032⟩),
  (⟨1,[false,true],69⟩,⟨4,[false,true],4128⟩),(⟨4,[true],136⟩,⟨8,[],0⟩),
  (⟨4,[true],544⟩,⟨8,[],0⟩)]
def goalS : Ctx := [(1,conj (conj (lit 0 false) (lit 0 false)) (lit 1 false)),(2,lit 1 true),
  (4,conj (conj (lit 0 true) (lit 0 true)) (lit 2 false)),(8,lit 2 true)]

lemma plotsX : Plots (sheetS false 1 1 2 0 1 2) [0,1,2] tabX :=
  ⟨rfl,by decide,by decide +kernel,by decide +kernel,by decide +kernel⟩
lemma plotsY : Plots (sheetS true 2 4 8 3 4 5) [3,4,5] tabY :=
  ⟨rfl,by decide,by decide +kernel,by decide +kernel,by decide +kernel⟩
lemma plotsR : Plots sheetR [4,6,7,8,9,10,11] tableR :=
  ⟨rfl,by decide,by decide +kernel,by decide +kernel,by decide +kernel⟩

lemma two_drawn (s : Bool) (i j : ℕ) : Sketched (graph (two s i j)) (.glue (dl i s) (dl j s)) :=
  drawn_plus_lit (drawn_atom 0 s i) (drawn_atom 0 s j)

lemma draftX : Drafted (port :: zs) left (sheetS false 1 1 2 0 1 2) :=
  ⟨root_at (by decide +kernel),rfl,two_drawn ..,root_at (by decide +kernel),rfl,
    drawn_and (drawn_and (drawn_atom ..) (drawn_atom ..)) (drawn_atom ..),
    root_at (by decide +kernel),rfl,drawn_atom ..,trivial⟩
lemma draftY : Drafted (port :: ws) right (sheetS true 2 4 8 3 4 5) :=
  ⟨root_at (by decide +kernel),rfl,two_drawn ..,root_at (by decide +kernel),rfl,
    drawn_and (drawn_and (drawn_atom ..) (drawn_atom ..)) (drawn_atom ..),
    root_at (by decide +kernel),rfl,drawn_atom ..,trivial⟩
lemma draftR : Drafted (zs ++ ws) wholeResult sheetR :=
  ⟨root_at (by decide +kernel),rfl,drawn_and (drawn_and (two_drawn ..) (two_drawn ..)) (drawn_atom ..),
    root_at (by decide +kernel),rfl,drawn_atom ..,root_at (by decide +kernel),rfl,twins_drawn,
    root_at (by decide +kernel),rfl,twoR_drawn,trivial⟩

lemma goal_S : Ω = seqOf goalS := Hughes.board_seq _ _

/-- **G8b, Hughes and McKinley on the example of `Smaller`.** G8b has exactly two results. Both
have seven links and no Mix, and they are the results of Hughes, with garbage collected at any
time. If the whole right net is copied, McKinley's reductions reach one of them. -/
theorem whole_copy (f : Compound.Frame Γ Δ Ω port port (lit 0 true)) {X : Annals Γ} {Y : Annals Δ}
    (vX : View X (port :: zs) left) (vY : View Y (port :: ws) right)
    (sX : Atomic.StrongAt X 0) (sY : Atomic.StrongAt Y 0) :
    Lists (Compound.Reduce f X Y) [(7,0),(7,0)] ∧
      (∀ Z, Eliminate f X Y Z ↔ Compound.Reduce f X Y Z) ∧
      (∀ Z, EliminateEarly f X Y Z ↔ Compound.Reduce f X Y Z) ∧
      ∃ Z, Reaches port port X Y Z ∧ Compound.Reduce f X Y Z := by
  have a := view_plots vX draftX plotsX
  have b := view_plots vY draftY plotsY
  have o : Compound.Target Ω := by
    rw [goal_S]; exact ⟨Hughes.Eval.flat_incomp (by decide +kernel),Hughes.Eval.seqOf_finite _⟩
  obtain ⟨c,clear⟩ := Hughes.exists_clear o.fin
  have all (Z) : Eliminate f X Y Z ↔ Compound.Reduce f X Y Z := mixfree_agreement sX sY clear Z
  have first (Z) : EliminateEarly f X Y Z ↔ Compound.Reduce f X Y Z :=
    (early_literal sX sY clear Z).trans (all Z)
  have t := early_board f goal_S port_code port_code (by decide +kernel) a b
  refine ⟨?_,all,first,?_⟩
  · have e : Compound.Reduce f X Y = EliminateEarly f X Y := funext fun Z => propext (first Z).symm
    rw [e]
    exact t.lists goal_S (Hughes.Eval.flat_incomp (by decide +kernel)) (fun i =>
      (Hughes.eliminateEarly_congr (iso_refl _) (iso_refl _) i).mp) (by decide +kernel)
  · obtain ⟨pX,eX,fX⟩ := posX.target
    obtain ⟨pY,eY,fY⟩ := posY.target
    obtain ⟨pZ,eZ,fZ⟩ := posZ.target
    have d : Disjoint (ends left) (ends right) := by
      rw [left,right,ends_side,ends_side]
      apply Multiset.disjoint_left.mpr
      rintro ⟨a,b⟩; simp only [Multiset.insert_eq_cons,Multiset.mem_add,Multiset.mem_cons,
        Multiset.mem_singleton,Multiset.notMem_zero,Prod.mk.injEq,or_false]; omega
    have good : start.Good := start_good (a:=two true 0 1) (b:=two false 3 4) rfl left_sound right_sound d
    obtain ⟨Z,vZ,_⟩ := Compound.realize pZ.inc eZ (l:=wholeResult) fZ (whole_steps.good good).sound
    refine ⟨Z,⟨zs,ws,_,_,_,_,_,eX,eY,vX,vY,left_sound,right_sound,d,whole_steps,vZ⟩,(first Z).mp ?_⟩
    exact t.mem (fun i => (Hughes.eliminateEarly_congr (iso_refl _) (iso_refl _) i).mp)
      (view_plots vZ draftR plotsR) (by decide +kernel)

end Smaller

end PWS.LKStar.McKinley
