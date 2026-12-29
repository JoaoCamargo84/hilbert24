import ProofsWithoutSyntax.LKStarMcKinleySlim
import ProofsWithoutSyntax.LKStarMcKinleyRows
import ProofsWithoutSyntax.LKStarMcKinleyFine
import ProofsWithoutSyntax.LKStarMcKinleyLemma60

/-!
# McKinley's Example 15

The set of wires that is copied on page 44 is not a subnet, the net on page 45 is not
AC-correct, and the net printed as the result on page 47 is correct but neither a result of
his reductions nor one of G8b. Atom 0 is p and atom 1 is q.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.McKinley

open PWS.LKStar.Formula PWS.LKStar.Graph
open PWS.LKStar.Image hiding ends Rows hit blanks
open PWS.LKStar.Compound (Cell Row Rows Slot Sound live ends View FitsAt Layout Picture)
open PWS.LKStar.Compound.Examples (Positions Check board port)
open Perm (Val andVal Addr ASeq NetAt)

namespace Example15

variable {ι κ : Type}

/-! ## The trees -/

/-- (p ∨ p) ∧ q with two witnesses, (∗ ∨ i) ∧ k and (j ∨ ∗) ∧ l. -/
def w₁ (i k : ι) : Val ι := andVal (Image.right (lit 0 true) (atom 0 true i)) (atom 1 true k)
def w₂ (j l : ι) : Val ι := andVal (Image.left (atom 0 true j) (lit 0 true)) (atom 1 true l)
def inner (i j k l : ℕ) : Val ℕ :=
  ⟨conj (disj (lit 0 true) (lit 0 true)) (lit 1 true),contract .tensor (w₁ i k).2 (w₂ j l).2⟩

/-- (p̄ ∧ p̄) ∨ q̄. -/
def tee (o n m : ι) : Val ι := both (andVal (atom 0 false o) (atom 0 false n)) (atom 1 false m)

/-- p̄ with three wires. -/
def three (i j k : ι) : Val ι := ⟨lit 0 false,contract .atom (Expansion.one i : Expansion ι)
  (contract (A:=lit 0 false) .atom (Expansion.one j : Expansion ι) (Expansion.one k : Expansion ι))⟩

/-- q̄ ∧ q̄. -/
def twin (k l : ι) : Val ι := andVal (atom 1 false k) (atom 1 false l)

def cutX (i j c k l : ℕ) : Val ℕ := andVal (inner i j k l) (atom 0 true c)
def cutY (o n m z : ℕ) : Val ℕ := both (tee o n m) (atom 0 false z)

/-- The first net, over ((p ∨ p) ∧ q) ∧ p, p̄, q̄ ∧ q̄. -/
def first : Rows := [.hit (cutX 0 1 2 3 4),.hit (three 0 1 2),.hit (twin 4 3)]

/-- The second net, over the dual and (p ∨ p) ∧ (q ∧ p). -/
def second : Rows := [.hit (cutY 5 6 7 8),.hit (dee 5 6 7 8)]

/-- The witness with a doubled q leaf. -/
def wide (i j k l c : ℕ) : Val ℕ := andVal (both (atom 0 true j) (atom 0 true i))
  (andVal ⟨lit 1 true,contract .atom (Expansion.one k : Expansion ℕ) (Expansion.one l : Expansion ℕ)⟩
    (atom 0 true c))

/-- The result as printed on page 47. -/
def printed : Rows := [.hit (three 0 1 2),.hit (twin 4 3),.hit (wide 0 1 3 4 2)]

/-- Permutations of explicit lists. -/
macro "rearrange" : tactic => `(tactic| (rw [← Multiset.coe_eq_coe]; simp only [← Multiset.cons_coe,Multiset.coe_nil,← Multiset.singleton_add]; ac_rfl))

lemma perm₃ {α : Type} (a b c : α) : [a,b,c].Perm [c,a,b] := by rearrange

lemma ax' (a : ℕ) (i : ℕ) : Build [atom a true i,atom a false i] :=
  (build_ax a i).perm (.swap ..)

lemma contract_three {l : List (Val ℕ)} {i j k : ℕ}
    (h : Build (atom 0 false i :: atom 0 false j :: atom 0 false k :: l)) :
    Build (three i j k :: l) := by
  have a : Build (atom 0 false j :: atom 0 false k :: atom 0 false i :: l) :=
    h.perm ((List.Perm.swap ..).trans (.cons _ (.swap ..)))
  have b := Build.ctr (A:=lit 0 false) .atom (Expansion.one j : Expansion ℕ) (Expansion.one k : Expansion ℕ) a
  exact Build.ctr (A:=lit 0 false) .atom (Expansion.one i : Expansion ℕ) _ (b.perm (.swap ..))

lemma toks_three (i j k : ℕ) : Perm.Val.toks (three i j k) = {(i,false),(j,false),(k,false)} :=
  supp_lit (a:=0) (s:=false) _

lemma toks_inner (i j k l : ℕ) : Perm.Val.toks (inner i j k l) =
    {(i,true)} + {(k,true)} + ({(j,true)} + {(l,true)}) := by
  have a : Perm.Val.toks (inner i j k l) = Perm.Val.toks (w₁ i k) + Perm.Val.toks (w₂ j l) := by
    refine (supp_conj ..).trans ((Multiset.add_bind _ _ _).trans ?_)
    refine congrArg₂ (· + ·) (supp_conj ..).symm (supp_conj ..).symm
  rw [a,w₁,w₂,toks_and,toks_and,Image.toks_left,Image.toks_right,Smaller.toks_atom,Smaller.toks_atom,
    Smaller.toks_atom,Smaller.toks_atom]

lemma toks_tee (o n m : ℕ) : Perm.Val.toks (tee o n m) =
    {(o,false)} + {(n,false)} + {(m,false)} := by
  rw [tee,toks_or,toks_and,Smaller.toks_atom,Smaller.toks_atom,Smaller.toks_atom]

lemma toks_twin (k l : ℕ) : Perm.Val.toks (twin k l) = {(k,false)} + {(l,false)} := by
  rw [twin,toks_and,Smaller.toks_atom,Smaller.toks_atom]

lemma toks_wide (i j k l c : ℕ) : Perm.Val.toks (wide i j k l c) =
    {(j,true)} + {(i,true)} + ({(k,true),(l,true)} + {(c,true)}) := by
  have e : Perm.Val.toks (⟨lit 1 true,contract .atom (Expansion.one k : Expansion ℕ)
    (Expansion.one l : Expansion ℕ)⟩ : Val ℕ) = {(k,true),(l,true)} := supp_lit (a:=1) (s:=true) _
  rw [wide,toks_and,toks_and,toks_or,e,Smaller.toks_atom,Smaller.toks_atom,Smaller.toks_atom]

lemma ends_hits (l : List (Val ℕ)) : ends (l.map Cell.hit) = (l.map Perm.Val.toks).sum := by
  induction l with
  | nil => rfl
  | cons v l ih => rw [List.map_cons,List.map_cons,List.sum_cons,← ih]; exact Compound.ends_cons ..

lemma live_mem {v : Val ℕ} {l : Rows} : v ∈ live l ↔ Cell.hit v ∈ l := by
  induction l with
  | nil => exact iff_of_false (fun h => nomatch h) (fun h => nomatch h)
  | cons x l ih =>
    cases x with
    | gap A => rw [Compound.live_gap,ih]; simp
    | hit w => rw [Compound.live_hit,List.mem_cons,ih]; simp

lemma ends_first : ends first = {(0,true)} + {(3,true)} + ({(1,true)} + {(4,true)}) + {(2,true)} +
    ({(0,false),(1,false),(2,false)} + ({(4,false)} + {(3,false)} + 0)) := by
  refine (ends_hits [cutX 0 1 2 3 4,three 0 1 2,twin 4 3]).trans ?_
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,cutX,toks_and,toks_inner,
    toks_three,toks_twin,Smaller.toks_atom]

lemma ends_second : ends second = {(5,false)} + {(6,false)} + {(7,false)} + {(8,false)} +
    ({(5,true)} + {(6,true)} + ({(7,true)} + {(8,true)}) + 0) := by
  refine (ends_hits [cutY 5 6 7 8,dee 5 6 7 8]).trans ?_
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,cutY,toks_or,toks_tee,
    toks_dee,Smaller.toks_atom]

lemma ends_printed : ends printed = {(0,false),(1,false),(2,false)} + ({(4,false)} + {(3,false)} +
    ({(1,true)} + {(0,true)} + ({(3,true),(4,true)} + {(2,true)}) + 0)) := by
  refine (ends_hits [three 0 1 2,twin 4 3,wide 0 1 3 4 2]).trans ?_
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,toks_three,toks_twin,toks_wide]

theorem first_sound : Sound first := by
  refine Compound.sound_of ?_ (by rw [ends_first]; decide)
  have a : Build (w₁ 0 3 :: [atom 0 false 0,atom 1 false 3]) :=
    ((ax' 0 0).right (lit 0 true)).tensor (ax' 1 3)
  have b : Build (w₂ 1 4 :: [atom 0 false 1,atom 1 false 4]) :=
    ((ax' 0 1).left (lit 0 true)).tensor (ax' 1 4)
  have a : Build (atom 1 false 3 :: [w₁ 0 3,atom 0 false 0]) := a.perm (perm₃ _ _ _)
  have b : Build (atom 1 false 4 :: [w₂ 1 4,atom 0 false 1]) := b.perm (perm₃ _ _ _)
  have c : Build [twin 4 3,w₂ 1 4,atom 0 false 1,w₁ 0 3,atom 0 false 0] := b.tensor a
  have c : Build [w₁ 0 3,w₂ 1 4,atom 0 false 0,atom 0 false 1,twin 4 3] :=
    c.perm (by rearrange)
  have d : Build (inner 0 1 3 4 :: [atom 0 false 0,atom 0 false 1,twin 4 3]) :=
    Build.ctr .tensor (w₁ 0 3).2 (w₂ 1 4).2 c
  have e : Build [cutX 0 1 2 3 4,atom 0 false 0,atom 0 false 1,twin 4 3,atom 0 false 2] :=
    d.tensor (ax' 0 2)
  have e : Build [atom 0 false 0,atom 0 false 1,atom 0 false 2,cutX 0 1 2 3 4,twin 4 3] :=
    e.perm (by rearrange)
  exact (contract_three e).perm (.swap ..)

theorem second_sound : Sound second := by
  refine Compound.sound_of ?_ (by rw [ends_second]; decide)
  have a : Build [andVal (atom 0 false 5) (atom 0 false 6),atom 0 true 5,atom 0 true 6] :=
    (build_ax 0 5).tensor (build_ax 0 6)
  have a : Build [both (atom 0 true 5) (atom 0 true 6),andVal (atom 0 false 5) (atom 0 false 6)] :=
    Build.both (a.perm (by rearrange))
  have b : Build [andVal (atom 1 true 7) (atom 0 true 8),atom 1 false 7,atom 0 false 8] :=
    (ax' 1 7).tensor (ax' 0 8)
  have c : Build [dee 5 6 7 8,andVal (atom 0 false 5) (atom 0 false 6),atom 1 false 7,
    atom 0 false 8] := a.tensor b
  have c : Build [tee 5 6 7,atom 0 false 8,dee 5 6 7 8] :=
    Build.both (c.perm (by rearrange))
  exact Build.both c

theorem printed_sound : Sound printed := by
  refine Compound.sound_of ?_ (by rw [ends_printed]; decide)
  have a : Build [twin 4 3,atom 1 true 4,atom 1 true 3] := (build_ax 1 4).tensor (build_ax 1 3)
  have a : Build [⟨lit 1 true,contract .atom (Expansion.one 3 : Expansion ℕ)
      (Expansion.one 4 : Expansion ℕ)⟩,twin 4 3] :=
    Build.ctr (A:=lit 1 true) .atom _ _ (a.perm (by rearrange))
  have b := a.tensor (ax' 0 2)
  have c : Build [atom 0 true 1,atom 0 false 1,atom 0 true 0,atom 0 false 0] :=
    (ax' 0 1).mix (ax' 0 0)
  have c : Build [both (atom 0 true 1) (atom 0 true 0),atom 0 false 1,atom 0 false 0] :=
    Build.both (c.perm (by rearrange))
  have d : Build [wide 0 1 3 4 2,atom 0 false 1,atom 0 false 0,twin 4 3,atom 0 false 2] := c.tensor b
  have d : Build [atom 0 false 0,atom 0 false 1,atom 0 false 2,twin 4 3,wide 0 1 3 4 2] :=
    d.perm (by rearrange)
  exact contract_three d

/-! ## Page 44 -/

/-- The two nets joined by the cut. -/
def start : State ℕ := ⟨[⟨cutX 0 1 2 3 4,cutY 5 6 7 8⟩],first.tail ++ second.tail⟩

/-- The net after the first two steps. -/
def page44 : State ℕ := ⟨[⟨inner 0 1 3 4,tee 5 6 7⟩],
  [.hit (three 0 1 8),.hit (twin 4 3),.hit (dee 5 6 7 8)]⟩

lemma join_one {α β : Type} (x : α) (g : α → Expansion β) : join (.one x) g = g x :=
  Hughes.terms_ext (Multiset.singleton_bind _ _)

lemma join_plus {α β : Type} (s t : Expansion α) (g : α → Expansion β) :
    join (.plus s t) g = .plus (join s g) (join t g) := Hughes.terms_ext (Multiset.add_bind _ _ _)

variable {f : Token ι → Expansion κ}

lemma sub_three {i j k : ι} {i' j' k' : κ} (hi : f (i,false) = .one i')
    (hj : f (j,false) = .one j') (hk : f (k,false) = .one k') :
    subV f (three i j k) = three i' j' k' := by
  refine congrArg (Smaller.lits 0 false) ((join_plus _ _ _).trans
    (congrArg₂ Expansion.plus ((join_one _ _).trans hi) ?_))
  exact (join_plus _ _ _).trans (congrArg₂ Expansion.plus
    ((join_one _ _).trans hj) ((join_one _ _).trans hk))

lemma sub_atom {a : ℕ} {i : ι} {j : κ} {s : Bool} (h : f (i,s) = .one j) :
    subV f (atom a s i) = atom a s j := congrArg (Sigma.mk (lit a s)) ((join_one _ _).trans h)

lemma sub_or (v w : Val ι) :
    subV f (both v w) = both (subV f v) (subV f w) := rfl

lemma sub_twin {k l : ι} {k' l' : κ} (hk : f (k,false) = .one k')
    (hl : f (l,false) = .one l') : subV f (twin k l) = twin k' l' := by
  rw [twin,subV_and,sub_atom hk,sub_atom hl]; rfl

lemma sub_tee {o n m : ι} {o' n' m' : κ} (ho : f (o,false) = .one o')
    (hn : f (n,false) = .one n') (hm : f (m,false) = .one m') :
    subV f (tee o n m) = tee o' n' m' := by
  rw [tee,sub_or,subV_and,sub_atom ho,sub_atom hn,sub_atom hm]; rfl

lemma sub_w₁ {i k : ι} {i' k' : κ} (hi : f (i,true) = .one i')
    (hk : f (k,true) = .one k') : subV f (w₁ i k) = w₁ i' k' := by
  have e : subV f (Image.right (lit 0 true) (atom 0 true i)) =
    Image.right (lit 0 true) (subV f (atom 0 true i)) := rfl
  rw [w₁,subV_and,e,sub_atom hi,sub_atom hk]; rfl

lemma sub_w₂ {i k : ι} {i' k' : κ} (hi : f (i,true) = .one i')
    (hk : f (k,true) = .one k') : subV f (w₂ i k) = w₂ i' k' := by
  have e : subV f (Image.left (atom 0 true i) (lit 0 true)) =
    Image.left (subV f (atom 0 true i)) (lit 0 true) := rfl
  rw [w₂,subV_and,e,sub_atom hi,sub_atom hk]; rfl

lemma sub_inner {f : Token ℕ → Expansion ℕ} {i j k l i' j' k' l' : ℕ} (hi : f (i,true) = .one i')
    (hj : f (j,true) = .one j') (hk : f (k,true) = .one k') (hl : f (l,true) = .one l') :
    subV f (inner i j k l) = inner i' j' k' l' := by
  have a := sub_w₁ hi hk
  have b := sub_w₂ hj hl
  refine Sigma.ext rfl (heq_of_eq ?_)
  have m {α β : Type} (g : α → β) (x y : Expansion α) : Expansion.map g (.plus x y) =
      .plus (Expansion.map g x) (Expansion.map g y) := Hughes.terms_ext (Multiset.map_add g x.terms y.terms)
  exact (m _ _ _).trans (congrArg₂ Expansion.plus (eq_of_heq (Sigma.mk.inj a).2)
    (eq_of_heq (Sigma.mk.inj b).2))

theorem steps44 : Steps start page44 := by
  have a : Step start ⟨[⟨inner 0 1 3 4,tee 5 6 7⟩,⟨atom 0 true 2,atom 0 false 8⟩],start.roots⟩ :=
    .logical
  have b : Step ⟨[⟨inner 0 1 3 4,tee 5 6 7⟩,⟨atom 0 true 2,atom 0 false 8⟩],start.roots⟩
      ⟨[⟨atom 0 true 2,atom 0 false 8⟩,⟨inner 0 1 3 4,tee 5 6 7⟩],start.roots⟩ := .order (.swap ..)
  have c := Step.yank (a:=0) (x:=2) (T:=(Expansion.one 8 : Expansion ℕ))
    (cs:=[⟨inner 0 1 3 4,tee 5 6 7⟩]) (r:=start.roots)
  refine .head a (.head b (.single (c.to rfl (congrArg₂ State.mk ?_ ?_))))
  · refine congrArg (fun c => [c]) (congrArg₂ Cut.mk ?_ ?_)
    · exact sub_inner (ite_eq_right (by decide)) (ite_eq_right (by decide)) (ite_eq_right (by decide))
        (ite_eq_right (by decide))
    · exact sub_tee (ite_eq_right (by decide)) (ite_eq_right (by decide)) (ite_eq_right (by decide))
  · change [Cell.hit (subV _ (three 0 1 2)),.hit (subV _ (twin 4 3)),.hit (subV _ (dee 5 6 7 8))] = _
    rw [dee_sub,sub_twin (ite_eq_right (by decide)) (ite_eq_right (by decide)),
      sub_three (ite_eq_right (by decide)) (ite_eq_right (by decide)) (ite_eq_left (by decide))]

lemma inputs_apart : Disjoint (ends first) (ends second) := by
  rw [ends_first,ends_second]
  apply Multiset.disjoint_left.mpr
  rintro ⟨a,b⟩
  simp only [Multiset.insert_eq_cons,Multiset.mem_add,Multiset.mem_cons,Multiset.mem_singleton,
    Multiset.notMem_zero,Prod.mk.injEq,or_false]
  omega

theorem start_good : start.Good :=
  McKinley.start_good (a:=cutX 0 1 2 3 4) (b:=cutY 5 6 7 8) rfl first_sound second_sound inputs_apart

/-- The wires o, n and m, which are shaded on page 44. -/
def shaded : Set ℕ := {5,6,7}

/-- The shaded set consists of the wires of the negative tree of the cut, but it is not a
subnet. A path goes from o through the outer conjunction of D to m. -/
theorem shaded_not_subnet : Within shaded (Perm.Val.toks (tee 5 6 7)) ∧
    ¬ Subnet shaded page44.vals := by
  constructor
  · rw [toks_tee]; simp [Within,shaded]
  · intro V
    have := forced (o:=5) (n:=6) (m:=7) (z:=8) V
      (List.mem_append_right _ (live_mem.mpr (by simp [page44]))) (by simp [shaded])
      (by simp [shaded])
    simp [shaded] at this

/-! ## Page 45 -/

/-- The net that the contraction rule gives when the shaded set is copied. -/
def page45 : State ℕ := State.sub number
  ⟨⟨subV (copy false) ⟨_,(w₁ 0 3).2⟩,subV (copy false) (tee 5 6 7)⟩ ::
    ⟨subV (copy false) ⟨_,(w₂ 1 4).2⟩,subV (copy true) (tee 5 6 7)⟩ ::
      ([] : List (Cut ℕ)).flatMap (Cut.dup shaded),
    page44.roots.map (cell (some ∘ dupV shaded))⟩

/-- The root D of the net on page 45. -/
def dee45 : Val ℕ := andVal (both (Smaller.two true 10 11) (Smaller.two true 12 13))
  (andVal ⟨lit 1 true,contract .atom (Expansion.one 14 : Expansion ℕ) (Expansion.one 15 : Expansion ℕ)⟩
    (atom 0 true 16))

/-- Its wires. The shaded wires are doubled. -/
def drawn : State ℕ := ⟨[⟨w₁ 0 6,tee 10 12 14⟩,⟨w₂ 2 8,tee 11 13 15⟩],
  [.hit (three 0 2 16),.hit (twin 8 6),
    .hit dee45]⟩

lemma dup_atom_out {T : Set ℕ} {a i : ℕ} {s : Bool} (h : i ∉ T) :
    subV number (dupV T (atom a s i)) = atom a s (2*i) := by
  have e : dupV T (atom a s i) = atom a s (i,false) :=
    sub_atom (f:=twice T) (ite_eq_right h)
  rw [e]
  exact sub_atom rfl

lemma dup_atom_in {T : Set ℕ} {a i : ℕ} {s : Bool} (h : i ∈ T) :
    subV number (dupV T (atom a s i)) = ⟨lit a s,contract .atom
      (Expansion.one (2*i) : Expansion ℕ) (Expansion.one (2*i+1) : Expansion ℕ)⟩ := by
  refine congrArg (Sigma.mk (lit a s)) ?_
  refine (congrArg (fun e => join e fun x => number (x,s)) ((join_one _ _).trans (ite_eq_left h))).trans ?_
  exact (join_plus _ _ _).trans (congrArg₂ Expansion.plus (join_one _ _) (join_one _ _))

lemma dup_and {T : Set ℕ} {v w : Val ℕ} (n : ¬ Within T (v.toks + w.toks)) :
    dupV T (andVal v w) = andVal (dupV T v) (dupV T w) :=
  Sigma.ext rfl (heq_of_eq ((join_one _ _).trans (ite_eq_right n)))

theorem page45_eq : page45 = drawn := by
  have n0 : 0 ∉ shaded := by simp [shaded]
  have n1 : 1 ∉ shaded := by simp [shaded]
  have n3 : 3 ∉ shaded := by simp [shaded]
  have n4 : 4 ∉ shaded := by simp [shaded]
  have n8 : 8 ∉ shaded := by simp [shaded]
  refine congrArg₂ State.mk ?_ ?_
  · refine congrArg₂ (fun a b => [a,b]) (congrArg₂ Cut.mk ?_ ?_) (congrArg₂ Cut.mk ?_ ?_)
    · change subV number (subV (copy false) (w₁ 0 3)) = _
      rw [sub_w₁ (i':=(0,false)) (k':=(3,false)) rfl rfl]; exact sub_w₁ rfl rfl
    · change subV number (subV (copy false) (tee 5 6 7)) = _
      rw [sub_tee (f:=copy false) (o':=(5,false)) (n':=(6,false)) (m':=(7,false)) rfl rfl rfl]
      exact sub_tee rfl rfl rfl
    · change subV number (subV (copy false) (w₂ 1 4)) = _
      rw [sub_w₂ (i':=(1,false)) (k':=(4,false)) rfl rfl]; exact sub_w₂ rfl rfl
    · change subV number (subV (copy true) (tee 5 6 7)) = _
      rw [sub_tee (f:=copy true) (o':=(5,true)) (n':=(6,true)) (m':=(7,true)) rfl rfl rfl]
      exact sub_tee rfl rfl rfl
  · change [Cell.hit (subV number (dupV shaded (three 0 1 8))),.hit (subV number (dupV shaded (twin 4 3))),
      .hit (subV number (dupV shaded (dee 5 6 7 8)))] = _
    have a : subV number (dupV shaded (three 0 1 8)) = three 0 2 16 := by
      have : dupV shaded (three 0 1 8) = three (0,false) (1,false) (8,false) :=
        sub_three (f:=twice shaded) (ite_eq_right n0) (ite_eq_right n1) (ite_eq_right n8)
      rw [this]; exact sub_three rfl rfl rfl
    have b : subV number (dupV shaded (twin 4 3)) = twin 8 6 := by
      rw [twin,dup_and (by rw [Smaller.toks_atom,Smaller.toks_atom]; simp [Within,n4]),subV_and,
        dup_atom_out n4,dup_atom_out n3]; rfl
    have o (v w : Val ℕ) : subV number (dupV shaded (both v w)) =
      both (subV number (dupV shaded v)) (subV number (dupV shaded w)) := rfl
    have c : subV number (dupV shaded (dee 5 6 7 8)) = dee45 := by
      rw [dee,dup_and (by rw [toks_and,toks_or]; simp [Within,shaded]),subV_and,o,
        dup_and (by simp [Within,shaded]),subV_and,
        dup_atom_in (by simp [shaded]),dup_atom_in (by simp [shaded]),dup_atom_in (by simp [shaded]),
        dup_atom_out n8]
      rfl
    rw [a,b,c]

lemma toks_w₁ (i k : ℕ) : Perm.Val.toks (w₁ i k) = {(i,true)} + {(k,true)} := by
  rw [w₁,toks_and,Image.toks_right,Smaller.toks_atom,Smaller.toks_atom]

lemma toks_w₂ (i k : ℕ) : Perm.Val.toks (w₂ i k) = {(i,true)} + {(k,true)} := by
  rw [w₂,toks_and,Image.toks_left,Smaller.toks_atom,Smaller.toks_atom]

lemma toks_pair (a : ℕ) (s : Bool) (i j : ℕ) : Perm.Val.toks (⟨lit a s,contract .atom
    (Expansion.one i : Expansion ℕ) (Expansion.one j : Expansion ℕ)⟩ : Val ℕ) = {(i,s),(j,s)} :=
  supp_lit (a:=a) (s:=s) _

lemma drawn_vals : drawn.vals = [andVal (w₁ 0 6) (tee 10 12 14),andVal (w₂ 2 8) (tee 11 13 15),
  three 0 2 16,twin 8 6,dee45] := rfl

lemma bag_drawn : bag drawn.vals = {(0,true)} + {(6,true)} + ({(10,false)} + {(12,false)} + {(14,false)}) +
    ({(2,true)} + {(8,true)} + ({(11,false)} + {(13,false)} + {(15,false)}) +
      ({(0,false),(2,false),(16,false)} + ({(8,false)} + {(6,false)} +
        ({(10,true),(11,true)} + {(12,true),(13,true)} + ({(14,true),(15,true)} + {(16,true)}) + 0)))) := by
  rw [drawn_vals]
  simp only [bag_cons,bag_nil,toks_and,toks_w₁,toks_w₂,toks_tee,toks_three,toks_twin,dee45,toks_or,
    Smaller.toks_two,toks_pair,Smaller.toks_atom]

/-- The net on page 45 is not AC-correct. The cycle runs from o₁ through the outer
conjunction of D to m₀, through the first cut to w, through q̄ ∧ q̄ to v and through the
second cut back to o₁. -/
theorem page45_incorrect : ¬ ACCorrect page45.vals := by
  rw [page45_eq]
  have d : (bag drawn.vals).Nodup := by rw [bag_drawn]; decide
  have p : Paired drawn.vals := by
    unfold Paired
    rw [bag_drawn]; decide
  rw [correct_iff_nice d p,nice_iff_cycle d]
  intro h
  let P₁ : Arm ℕ := ({(10,true),(11,true)} + {(12,true),(13,true)},{(14,true),(15,true)} + {(16,true)})
  let P₂ : Arm ℕ := ({(0,true)} + {(6,true)},{(10,false)} + {(12,false)} + {(14,false)})
  let P₃ : Arm ℕ := ({(8,false)},{(6,false)})
  let P₄ : Arm ℕ := ({(2,true)} + {(8,true)},{(11,false)} + {(13,false)} + {(15,false)})
  have mk {v w : Val ℕ} {P : Arm ℕ} (m : andVal v w ∈ drawn.vals) (a : v.toks = P.1)
      (b : w.toks = P.2) : Tens drawn.vals P :=
    ⟨_,m,arms_and.mpr (.inl (Prod.ext a.symm b.symm))⟩
  have t₁ : Tens drawn.vals P₁ := mk
    (v:=both (Smaller.two true 10 11) (Smaller.two true 12 13)) (w:=andVal ⟨lit 1 true,contract .atom
      (Expansion.one 14 : Expansion ℕ) (Expansion.one 15 : Expansion ℕ)⟩ (atom 0 true 16))
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (by rw [toks_or,Smaller.toks_two,Smaller.toks_two])
    (by rw [toks_and,toks_pair,Smaller.toks_atom])
  have t₂ : Tens drawn.vals P₂ := mk (v:=w₁ 0 6) (w:=tee 10 12 14) (by rw [drawn_vals]; simp)
    (toks_w₁ _ _) (toks_tee _ _ _)
  have t₃ : Tens drawn.vals P₃ := mk (v:=atom 1 false 8) (w:=atom 1 false 6)
    (by rw [drawn_vals]; simp [twin]) (Smaller.toks_atom _ _ _) (Smaller.toks_atom _ _ _)
  have t₄ : Tens drawn.vals P₄ := mk (v:=w₂ 2 8) (w:=tee 11 13 15) (by rw [drawn_vals]; simp)
    (toks_w₂ _ _) (toks_tee _ _ _)
  refine h [⟨P₁,(11,true),(14,true)⟩,⟨P₂,(14,false),(6,true)⟩,⟨P₃,(6,false),(8,false)⟩,
    ⟨P₄,(8,true),(11,false)⟩] ⟨by simp,⟨?_,?_⟩,?_⟩
  · intro e m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl
    · exact ⟨t₁,.inl (by simp [P₁])⟩
    · exact ⟨t₂,.inr (by simp [P₂])⟩
    · exact ⟨t₃,.inr (by simp [P₃])⟩
    · exact ⟨t₄,.inl (by simp [P₄])⟩
  · change [P₁,P₂,P₃,P₄].Nodup
    decide
  · rw [Cycle.chain_coe_cons]
    simp [Next,Ports.flip]

/-! ## The printed result and McKinley's reductions -/

abbrev zs : List Addr := [[0],[1]]
abbrev ws : List Addr := [[2]]
abbrev Γ : ASeq := board (port :: zs) (Compound.ctx first)
abbrev Δ : ASeq := board (port :: ws) (Compound.ctx second)
abbrev Ω : ASeq := board (zs ++ ws) (Compound.ctx printed)

/-- The cut formula ((p ∨ p) ∧ q) ∧ p. -/
abbrev F : Formula := conj (conj (disj (lit 0 true) (lit 0 true)) (lit 1 true)) (lit 0 true)

lemma posX : Positions (port :: zs) first := ⟨by decide,by decide,rfl⟩
lemma posY : Positions (port :: ws) second := ⟨by decide,by decide,rfl⟩
lemma posZ : Positions (zs ++ ws) printed := ⟨by decide,by decide,rfl⟩

theorem frame : Compound.Frame Γ Δ Ω port port F := by
  obtain ⟨_,i,u⟩ := posX.target
  obtain ⟨_,j,v⟩ := posY.target
  obtain ⟨_,e,g⟩ := posZ.target
  have c : zs.map Γ = zs.map Ω := rfl
  have d : ws.map Δ = ws.map Ω := rfl
  have n := (List.nodup_append.mp e.1).2.2
  refine ⟨rfl,rfl,fun f k => (List.map_inj_left.mp c _ ((Compound.tail_enum i _).mpr ⟨f,k⟩)).symm,
    fun f k => (List.map_inj_left.mp d _ ((Compound.tail_enum j _).mpr ⟨f,k⟩)).symm,?_,?_⟩
  · intro z r t w k
    exact n z ((Compound.tail_enum i _).mpr ⟨r,t⟩) z ((Compound.tail_enum j _).mpr ⟨w,k⟩) rfl
  · intro z m
    exact (List.mem_append.mp ((e.2 _).mpr m)).imp (Compound.tail_enum i _).mp
      (Compound.tail_enum j _).mp

variable {X : Annals Γ} {Y : Annals Δ} {Z : Annals Ω}

lemma main_cut (i j k l o n m : ℕ) : Main o n m ⟨inner i j k l,tee o n m⟩ := by
  refine ⟨_,_,_,_,(inner i j k l).2,(tee o n m).2,.inl rfl,rfl,?_,?_,?_,?_,?_⟩
  · intro w h
    rcases Multiset.mem_add.mp h with h|h <;> cases Multiset.mem_singleton.mp h
    · exact ⟨slim_atom (b:=True) 0 true i,slim_atom (b:=True) 1 true k⟩
    · exact ⟨slim_atom (b:=True) 0 true j,slim_atom (b:=True) 1 true l⟩
  · exact ⟨slim_and.mpr ⟨slim_atom _ _ _,slim_atom _ _ _⟩,slim_atom 1 false m⟩
  all_goals
    change _ ∈ Perm.Val.toks (tee o n m)
    rw [toks_tee]; simp

lemma wide_not_slim (i j k l c : ℕ) : ¬ SlimV False (wide i j k l c) := fun h => by
  have := (slim_and.mp (slim_and.mp h).2).1 rfl
  cases this

/-- No run of McKinley's reductions reaches the printed result. The run may use any
presentations of the two proofs, any order of the cuts and any subnets. -/
theorem printed_not_reached (vX : View X (port :: zs) first) (vY : View Y (port :: ws) second)
    (vZ : View Z (zs ++ ws) printed) : ¬ Reaches port port X Y Z := by
  obtain ⟨pX,eX,-⟩ := posX.target
  obtain ⟨pY,eY,-⟩ := posY.target
  obtain ⟨pZ,eZ,-⟩ := posZ.target
  rintro ⟨us,vs,a,b,l,m,r,e,d,p,q,h,k,n,s,v⟩
  obtain ⟨g,ea,ml,ml'⟩ := heads_match pX.inc eX e vX p first_sound h
  obtain ⟨g',eb,mm,mm'⟩ := heads_match pY.inc eY d vY q second_sound k
  obtain rfl : a = cutX (g 0) (g 1) (g 2) (g 3) (g 4) := Cell.hit.inj ea
  obtain rfl : b = cutY (g' 5) (g' 6) (g' 7) (g' 8) := Cell.hit.inj eb
  have good := McKinley.start_good (a:=cutX (g 0) (g 1) (g 2) (g 3) (g 4))
    (b:=cutY (g' 5) (g' 6) (g' 7) (g' 8)) rfl h k n
  have so := (s.good good).sound
  obtain ⟨t,ht⟩ := row_occurs pZ.inc eZ (frame.enumerates e d) vZ v printed_sound so
  have w : Cell.hit (wide (t 0) (t 1) (t 3) (t 4) (t 2)) ∈ r :=
    ht (.hit (wide 0 1 3 4 2)) (by simp [printed])
  have ne {i : ℕ} (hi : (i,false) ∈ Perm.Val.toks (cutY (g' 5) (g' 6) (g' 7) (g' 8))) : i ≠ g 2 := by
    rintro rfl
    refine Multiset.disjoint_left.mp n (?_ : (g 2,false) ∈ _) ?_
    · refine Hughes.mem_ends.mpr ⟨_,List.mem_cons_of_mem _ (ml' (.hit (three 0 1 2)) (by simp)),?_⟩
      change _ ∈ Perm.Val.toks (three (g 0) (g 1) (g 2))
      rw [toks_three]; simp
    · exact Hughes.mem_ends.mpr ⟨_,List.mem_cons_self,hi⟩
  refine wide_not_slim _ _ _ _ _ (all_runs (o:=g' 5) (n:=g' 6) (m:=g' 7) (y:=g 2) (z:=g' 8)
    (ne ?_) (ne ?_) (ne ?_) ⟨_,_,main_cut _ _ _ _ _ _ _,.inl rfl,?_⟩ s _ (live_mem.mpr w))
  · rw [cutY,toks_or,toks_tee]; simp
  · rw [cutY,toks_or,toks_tee]; simp
  · rw [cutY,toks_or,toks_tee]; simp
  constructor
  · exact live_mem.mpr (List.mem_append_right _ (mm' (.hit (dee 5 6 7 8)) (by simp)))
  · intro x hx
    rcases List.mem_append.mp (live_mem.mp hx) with hx|hx
    · obtain ⟨c,hc,ec⟩ := ml _ hx
      left
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl|rfl <;> cases ec
      · exact rfl
      · exact ⟨rfl,rfl⟩
    · obtain ⟨c,hc,ec⟩ := mm _ hx
      obtain rfl := List.mem_singleton.mp hc
      exact .inr (Cell.hit.inj ec)

/-! ## The printed result and G8b -/

lemma tight_tensor {v w : Val ℕ} (h : Tight (.hit v))
    (k : Tight (.hit w)) : Tight (.hit (andVal v w)) := by
  refine ⟨fun x m => ?_,fun _ => le_rfl⟩
  cases Multiset.mem_singleton.mp m
  exact ⟨h,k⟩

lemma tight_atom (a : ℕ) (s : Bool) (i : ℕ) : Tight (.hit (atom a s i)) := le_rfl

lemma pair_of {α β : Type} {P : α → β → Prop} {l : List α} {m : List β} {y : β}
    (h : List.Forall₂ P l m) (k : y ∈ m) : ∃ x ∈ l, P x y := by
  induction h with
  | nil => cases k
  | cons a _ ih =>
    rcases List.mem_cons.mp k with rfl|k
    · exact ⟨_,List.mem_cons_self,a⟩
    · obtain ⟨x,m,p⟩ := ih k
      exact ⟨x,List.mem_cons_of_mem _ m,p⟩

lemma wide_not_tight (i j k l c : ℕ) : ¬ Tight (.hit (wide i j k l c)) := fun h => by
  have : (2 : ℕ) ≤ 1 := h.join.2.join.1
  omega

/-- The printed result is no result of G8b. -/
theorem printed_not_g8b (vX : View X (port :: zs) first) (vY : View Y (port :: ws) second)
    (vZ : View Z (zs ++ ws) printed) (f : Compound.Frame Γ Δ Ω port port F) :
    ¬ Compound.Reduce f X Y Z := by
  obtain ⟨pX,eX,-⟩ := posX.target
  obtain ⟨pY,eY,-⟩ := posY.target
  obtain ⟨pZ,eZ,-⟩ := posZ.target
  rw [Compound.forest_compatibility (vX.join pX.inc eX first_sound) (vY.join pY.inc eY second_sound)]
  rintro ⟨us,vs,x,l,y,m,p,q,e,d,u,s,v,t,k,w⟩
  obtain ⟨g,rfl,ml,-⟩ := heads_match pX.inc eX e vX u first_sound s
  obtain ⟨g',rfl,mm,-⟩ := heads_match pY.inc eY d vY v second_sound t
  have tx : Tight (Cell.rename g (.hit (cutX 0 1 2 3 4))) := by
    refine tight_tensor (v:=inner (g 0) (g 1) (g 3) (g 4)) (w:=atom 0 true (g 2)) ?_
      (tight_atom _ _ _)
    refine ⟨fun w h => ?_,fun h => nomatch h.2⟩
    rcases Multiset.mem_add.mp h with h|h <;> cases Multiset.mem_singleton.mp h
    · exact ⟨tight_atom 0 true (g 0),tight_atom 1 true (g 3)⟩
    · exact ⟨tight_atom 0 true (g 1),tight_atom 1 true (g 4)⟩
  have ty : Tight (Cell.rename g' (.hit (cutY 5 6 7 8))) :=
    ⟨⟨tight_tensor (tight_atom 0 false (g' 5)) (tight_atom 0 false (g' 6)),
      tight_atom 1 false (g' 7)⟩,tight_atom 0 false (g' 8)⟩
  have R := outer_bound k (B:=conj (disj (lit 0 true) (lit 0 true)) (lit 1 true)) (n:=0) rfl
    ⟨⟨rfl,rfl⟩,rfl⟩ rfl tx ty le_rfl
  obtain ⟨cp,-,so⟩ := (Compound.run_correct _).1 k rfl s t
  obtain ⟨h,ht⟩ := row_occurs pZ.inc eZ (f.enumerates e d) vZ w printed_sound so
  have w : Cell.hit (wide (h 0) (h 1) (h 3) (h 4) (h 2)) ∈ p ++ q :=
    ht (.hit (wide 0 1 3 4 2)) (by simp [printed])
  rcases List.mem_append.mp w with w|w
  · have w : Cell.ty (.hit (wide (h 0) (h 1) (h 3) (h 4) (h 2))) ∈ Compound.ctx l :=
      cp ▸ List.mem_map_of_mem w
    obtain ⟨c,hc,ec⟩ := List.mem_map.mp w
    obtain ⟨c₁,hc₁,rfl⟩ := ml _ hc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc₁
    rcases hc₁ with rfl|rfl <;> cases ec
  · obtain ⟨c,hc,-,R⟩ := pair_of R w
    obtain ⟨c₁,hc₁,rfl⟩ := mm _ hc
    obtain rfl := List.mem_singleton.mp hc₁
    refine wide_not_tight _ _ _ _ _ (Tight.fit ?_ (R (.inr ?_)))
    · exact tight_tensor (v:=both (atom 0 true (g' 5)) (atom 0 true (g' 6)))
        (w:=andVal (atom 1 true (g' 7)) (atom 0 true (g' 8))) ⟨tight_atom 0 true (g' 5),tight_atom 0 true (g' 6)⟩
        (tight_tensor (tight_atom _ _ _) (tight_atom _ _ _))
    · exact fun h => nomatch h.1.1

/-! ## Together -/

lemma strong {Θ : ASeq} {X : Annals Θ} {us : List Addr} {l : Rows} {n : ℕ} (p : Compound.Target Θ)
    (e : Enumerates Θ us) (v : View X us l) (s : Sound l) (j : JoinOK X) (a : Compound.AllLive l)
    (h : (ends l).card = 2 * (1 + Compound.weight l + n)) : Atomic.StrongAt X n :=
  (Check.mixes ⟨p,e,v,s,Compound.images p j⟩ a n).mpr h

/-- Example 15. Both inputs are Mix-free proofs. The printed net is a proof with one Mix, but no
result of McKinley's reductions and none of G8b, although both have results. -/
theorem example15 : ∃ (X : Annals Γ) (Y : Annals Δ) (Z : Annals Ω),
    View X (port :: zs) first ∧ View Y (port :: ws) second ∧ View Z (zs ++ ws) printed ∧
    Atomic.StrongAt X 0 ∧ Atomic.StrongAt Y 0 ∧ Atomic.StrongAt Z 1 ∧
    Compound.Frame Γ Δ Ω port port F ∧ ¬ Reaches port port X Y Z ∧
    (∀ f : Compound.Frame Γ Δ Ω port port F, ¬ Compound.Reduce f X Y Z) ∧
    (∃ Z' : Annals Ω, Reaches port port X Y Z') ∧
    ∀ f : Compound.Frame Γ Δ Ω port port F, ∃ Z' : Annals Ω, Compound.Reduce f X Y Z' := by
  obtain ⟨pX,eX,fX⟩ := posX.target
  obtain ⟨pY,eY,fY⟩ := posY.target
  obtain ⟨pZ,eZ,fZ⟩ := posZ.target
  obtain ⟨X,vX,jX⟩ := Compound.realize pX.inc eX fX first_sound
  obtain ⟨Y,vY,jY⟩ := Compound.realize pY.inc eY fY second_sound
  obtain ⟨Z,vZ,jZ⟩ := Compound.realize pZ.inc eZ fZ printed_sound
  refine ⟨X,Y,Z,vX,vY,vZ,strong pX eX vX first_sound jX (Smaller.live_all ?_) ?_,
    strong pY eY vY second_sound jY (Smaller.live_all ?_) ?_,
    strong pZ eZ vZ printed_sound jZ (Smaller.live_all ?_) ?_,frame,printed_not_reached vX vY vZ,
    printed_not_g8b vX vY vZ,?_,fun f => ?_⟩
  · simp only [first,List.forall_mem_cons]
    exact ⟨⟨_,rfl⟩,⟨_,rfl⟩,⟨_,rfl⟩,fun _ h => nomatch h⟩
  · rw [ends_first]; rfl
  · simp only [second,List.forall_mem_cons]
    exact ⟨⟨_,rfl⟩,⟨_,rfl⟩,fun _ h => nomatch h⟩
  · rw [ends_second]; rfl
  · simp only [printed,List.forall_mem_cons]
    exact ⟨⟨_,rfl⟩,⟨_,rfl⟩,⟨_,rfl⟩,fun _ h => nomatch h⟩
  · rw [ends_printed]; rfl
  · obtain ⟨⟨cs,r⟩,rfl,s,g,-,c⟩ := theorem61 start_good
    have so := g.sound
    obtain ⟨Z',v,-⟩ := Compound.realize (l:=r) pZ.inc eZ (fZ.trans (congrArg (List.map some) c.symm)) so
    exact ⟨Z',zs,ws,_,_,_,_,r,eX,eY,vX,vY,first_sound,second_sound,inputs_apart,s,v⟩
  · obtain ⟨Z',h,-⟩ := Compound.elimination f pX pY pZ.inc jX jY
    exact ⟨Z',h⟩

end Example15

end PWS.LKStar.McKinley
