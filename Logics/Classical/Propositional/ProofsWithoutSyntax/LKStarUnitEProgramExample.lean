import ProofsWithoutSyntax.LKStarUnitEProgramStore
import ProofsWithoutSyntax.LKStarUnitENestedExample

/-! G7e. The first stored duplicate matters.

X proves p ∧ ⊤, ¬p, ¬p with two copies of p ∧ ⊤. One copy has twins over ⊤,
and one of them is stored first. The program opens the copy of the first
stored vertex first. If this vertex is removed instead of its twin, the
other copy comes first, and every strategy of the program gives another
proof of LK\*W. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Program.Examples

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar (Token)
open PWS.LKStar.Units (Formula)
open PWS.LKStar.Units.Structural.Wide (truth atom bag)
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val andVal)
open PWS.LKStar.Units.Structural.Compound
open PWS.LKStar.Units.Structural.Compound.Cell
open PWS.LKStar.Units.Structural.Compound.Examples (P pp pn tt port board Check Positions checked
  cut_rows weak_step list_frame zero_ax plug fold_nil_both fold_nil_left rest marked)
open PWS.LKStar.Units.Structural.Atomic (WeakImage FullImage)
open PWS.LKStar.Units.Structural.CutTree (view_hits iso_hits)
open PWS.LKStar.Units.Image (Annals Collapse collapse_self collapse_exists unitOK_plain)
open PWS.LKStar.Image (iso_refl iso_symm)

/-! ## The stored proofs -/

/-- A sheet with the vertices 0, 1 and so on, stored in this order. -/
def sheet (s : List Formula) (sites : List Place) (pairs edges : List (ℕ × ℕ)) : Sheet where
  seq := s
  vs := (List.range sites.length).map .base
  site
    | .base n => sites[n]?.getD (0,[])
    | _ => (0,[])
  mate
    | .base n => pairs.findSome? fun e =>
        if e.1 = n then some (.base e.2) else if e.2 = n then some (.base e.1) else none
    | _ => none
  adj u v := edges.any fun e =>
    (u == .base e.1 && v == .base e.2) || (u == .base e.2 && v == .base e.1)

lemma sheet_proper {s : List Formula} {sites : List Place} {pairs edges : List (ℕ × ℕ)}
    (h : ∀ e ∈ edges, e.1 < sites.length ∧ e.2 < sites.length) :
    (sheet s sites pairs edges).Proper := by
  intro u v k
  obtain ⟨e,m,k⟩ := List.any_eq_true.mp k
  have inside {n : ℕ} (i : n < sites.length) : Name.base n ∈ (sheet s sites pairs edges).vs :=
    List.mem_map_of_mem (List.mem_range.mpr i)
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at k
  rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨inside (h e m).1,inside (h e m).2⟩
  · exact ⟨inside (h e m).2,inside (h e m).1⟩

/-- Remove a vertex. -/
def without (g : Sheet) (u : Name) : Sheet := { g with vs := g.vs.filter (· != u) }

/-- p ∧ ⊤, ¬p, ¬p. The copies of p ∧ ⊤ are 4 ∧ {0,6} and 1 ∧ 2. The first
one is linked with root 1 and the second one with root 2. -/
def doubled : Sheet := sheet [.conj P .top,P.dual,P.dual]
  [(0,[true]),(0,[false]),(0,[true]),(2,[]),(0,[false]),(1,[]),(0,[true])]
  [(1,3),(4,5)] [(1,2),(4,6),(0,4)]

/-- ¬p ∨ ⊥, p. -/
def partner : Sheet := sheet [.disj P.dual .bot,P] [(0,[false]),(1,[])] [(0,1)] []

/-! ## Their rows -/

/-- p ∧ ⊤ with one wire for each leaf. -/
abbrev both (i j : ℕ) : Val ℕ := andVal (atom 0 false i) (truth j)
abbrev copy (i j : ℕ) : Slot := hit (both i j)

/-- The two copies in X' and in X. -/
abbrev plain : Slot := hit ⟨.conj P .top,.plus (both 0 2).2 (both 1 3).2⟩
abbrev twins : Slot := hit ⟨.conj P .top,.plus
  (andVal (atom 0 false 0) ⟨.top,.plus (.one 2) (.one 4)⟩).2 (both 1 3).2⟩
abbrev receiver : Slot := par (pn 0) (gap .bot)

/-- The wires of the vertices 0, 1 and so on. -/
def ends (l : List (Token ℕ)) : Name → Token ℕ
  | .base n => l[n]?.getD (0,false)
  | _ => (0,false)

lemma reads_doubled : Reads doubled [twins,pn 0,pn 1]
    (ends [(4,false),(1,false),(3,false),(1,true),(0,false),(0,true),(2,false)]) := by
  decide +kernel

lemma reads_collapse : Reads doubled.collapse [plain,pn 0,pn 1]
    (ends [(2,false),(1,false),(3,false),(1,true),(0,false),(0,true)]) := by
  decide +kernel

lemma reads_partner : Reads partner [receiver,pp 0] (ends [(0,true),(0,false)]) := by
  decide +kernel

lemma picks_last : Picks doubled (without doubled (.base 0)).vs := by
  constructor <;> decide +kernel

/-! ## The runs, evaluated by the kernel -/

/-- The roots ¬p, ¬p of a result. It keeps the axiom of one of them. -/
abbrev outcome (b : Bool) : Rows := if b then [gap P.dual,pn 0] else [pn 0,gap P.dual]

/-- The strategy ends on x and y, and its weak result has the rows l. Root k
is p. -/
def Gives (c r : Bool) (x y : Sheet) (l : Rows) (k : ℕ) : Prop :=
  ∃ h : (run (standard c r) 10 (.cut x 0 y 0)).isSome = true,
    Reads ((run (standard c r) 10 (.cut x 0 y 0)).get h).collapse l
      fun u => (0,(((run (standard c r) 10 (.cut x 0 y 0)).get h).site u).1 != k)

lemma gives_all (c r : Bool) : Gives c r doubled partner (outcome c ++ [pp 0]) 2 := by
  unfold Gives
  cases c <;> cases r <;> decide +kernel

lemma gives_last (c r : Bool) :
    Gives c r (without doubled (.base 0)) partner (outcome (!c) ++ [pp 0]) 2 := by
  unfold Gives
  cases c <;> cases r <;> decide +kernel

lemma gives_all_swap (c r : Bool) : Gives c r partner doubled ([pp 0] ++ outcome c) 0 := by
  unfold Gives
  cases c <;> cases r <;> decide +kernel

lemma gives_last_swap (c r : Bool) :
    Gives c r partner (without doubled (.base 0)) ([pp 0] ++ outcome (!c)) 0 := by
  unfold Gives
  cases c <;> cases r <;> decide +kernel

lemma Gives.result {c r : Bool} {x y : Sheet} {l : Rows} {k : ℕ} (h : Gives c r x y l k)
    {Ω : ASeq} {Z : Annals Ω} {zs : List Addr} (v : View Z zs l) :
    Result (standard c r) x 0 y 0 zs Z :=
  let ⟨e,h⟩ := h
  ⟨10,_,(Option.some_get e).symm,h.stores v⟩

/-! ## The rows are proofs -/

private lemma disjoint_of {s t : Multiset (Token ℕ)} (h : ∀ a ∈ s, a ∉ t) : Disjoint s t :=
  Multiset.disjoint_left.mpr fun {a} => h a

lemma copy_sound (i j : ℕ) (h : i ≠ j) : Sound [copy i j,pn i] :=
  (Sound.ax 0 i).tensor (l:=[pn i]) (m:=[]) (Sound.one j)
    (by simp [Multiset.disjoint_left,Compound.ends,live,Cell.val,bag,pn,Compound.Examples.neg,h])

lemma plain_sound : Sound [plain,pn 0,pn 1] := by
  have h : Sound [copy 0 2,pn 0,copy 1 3,pn 1] :=
    (copy_sound 0 2 (by decide)).mix (copy_sound 1 3 (by decide))
      (disjoint_of (by decide +kernel))
  exact (h.perm (.cons _ (.swap ..))).add (.plus (.conj P .top) _ _)

lemma twins_sound : Sound [twins,pn 0,pn 1] := by
  have two : Sound [hit ⟨.top,.plus (.one 2) (.one 4)⟩] :=
    ((Sound.one 2).mix (Sound.one 4) (disjoint_of (by decide +kernel))).add (.plus .top _ _)
  have a : Sound [hit (andVal (atom 0 false 0) ⟨.top,.plus (.one 2) (.one 4)⟩),pn 0] :=
    (Sound.ax 0 0).tensor (l:=[pn 0]) (m:=[]) two (disjoint_of (by decide +kernel))
  have h := a.mix (copy_sound 1 3 (by decide)) (disjoint_of (by decide +kernel))
  exact (h.perm (.cons _ (.swap ..))).add (.plus (.conj P .top) _ _)

lemma receiver_sound : Sound [receiver,pp 0] :=
  Sound.closePar ((((Sound.ax 0 0).perm (.swap ..)).gap .bot).perm (.swap ..))

/-! ## Two results of the cut -/

/-- One copy of p ∧ ⊤ is cut against ¬p ∨ ⊥. -/
lemma one_copy (i j : ℕ) : Sweep forest (Compound.run forest 2) (.conj P .top) receiver [pp 0]
    [(copy i j,true),(pn i,false)] [pn 0] [pp 0] := by
  refine Sweep.fire (a:=atom 0 false i) (b:=truth j) (w:=[(pn i,false)]) (t:=[])
    (l:=[pn i]) (m:=[]) rfl (zero_ax 0 i) (.one j) ?_
  exact ⟨pn 0,gap .bot,[pn 0],[],[gap P],[gap P],[pp 0],[gap P],rfl,.inl
    ⟨[pn 0,gap P],gap .bot,[pp 0],plug 0 i 0 1 [P] [gap .bot,pp 0],Round.erase (.right ..),rfl⟩,
    rfl,rfl,rfl,fold_nil_both [P],fold_nil_left [pp 0]⟩

/-- The second copy goes to the premise with the operand ⊤ of the first one.
The cut of this premise against ⊥ erases it. -/
lemma two_copies (i j i' j' : ℕ) : Sweep forest (Compound.run forest 2) (.conj P .top) receiver
    [pp 0] [(copy i j,true),(pn i,false),(copy i' j',true),(pn i',false)]
    [pn 0,gap P.dual] [pp 0] := by
  refine Sweep.fire (a:=atom 0 false i) (b:=truth j) (w:=[(pn i,false)])
    (t:=[(copy i' j',true),(pn i',false)]) (l:=[pn i]) (m:=[pn 1]) rfl (zero_ax 0 i)
    (Sweep.mix (w:=[(tt j,false)]) (.one j) (one_copy i' j') ⟨rfl,fold_nil_left [pp 1]⟩) ?_
  exact ⟨pn 0,gap .bot,[pn 0],[gap P.dual],[gap P],[gap P],[pp 0],[gap P],rfl,.inl
    ⟨[pn 0,gap P],gap .bot,[pp 0],plug 0 i 0 1 [P] [gap .bot,pp 0],Round.erase (.right ..),rfl⟩,
    rfl,rfl,rfl,fold_nil_both [P],fold_nil_left [pp 0]⟩

/-- The copy which is opened first keeps its axiom. -/
lemma results (b : Bool) :
    Calculate forest plain [pn 0,pn 1] receiver [pp 0] (outcome b) [pp 0] := by
  refine Round.left (by simp [Cell.val]) (by simp [par,Cell.val]) ⟨True.intro,?_⟩
  refine Sweep.split (.plus (.conj P .top) _ _) ?_
  cases b
  · refine Sweep.perm ?_ (two_copies 0 2 1 3)
    exact ⟨[marked (copy 0 2),rest (pn 0) (pn 0),marked (copy 1 3),rest (pn 1) (gap P.dual)],_,
      .cons _ (.swap ..),
      by simp [Fits,rest,marked,pn,Compound.Examples.neg,Cell.ty,atom,Formula.dual],
      rfl,rfl,rfl,rfl⟩
  · refine Sweep.perm ?_ (two_copies 1 3 0 2)
    exact ⟨[marked (copy 1 3),rest (pn 1) (pn 0),marked (copy 0 2),rest (pn 0) (gap P.dual)],
      [marked (copy 0 2),marked (copy 1 3),rest (pn 0) (gap P.dual),rest (pn 1) (pn 0)],
      .trans (.cons _ (.swap ..)) (.trans (.swap ..) (.cons _ (.cons _ (.swap ..)))),
      by simp [Fits,rest,marked,pn,Compound.Examples.neg,Cell.ty,atom,Formula.dual],
      rfl,rfl,rfl,rfl⟩

/-! ## The theorems -/

abbrev leftPlaces : List Addr := [port,[0],[1]]

/-- X lies in full LK and has two twins. X' is the proof of LK\*W without one
of them. Remove the twin which is stored later, as the program does. Then
every strategy has the same result in LK\*W as for X. Remove the twin which
is stored first. Then the sheet is a sheet of X' as well, but every strategy
has a result which is not isomorphic to the other one. The orientation of
the cut does not matter. -/
theorem first_twin_matters : ∃ (Γ Δ Ω : ASeq) (f : Frame Γ Δ Ω port port (.conj P .top))
    (X X' : Annals Γ) (Y : Annals Δ) (Z : Bool → Annals Ω),
    FullImage X ∧ ¬ WeakImage X ∧ Collapse X X' ∧ WeakImage X' ∧ WeakImage Y ∧
    Stores doubled leftPlaces X ∧ Stores partner [port,[2]] Y ∧
    Stores doubled.collapse leftPlaces X' ∧
    Stores (without doubled (.base 0)) leftPlaces X' ∧
    (∀ b, WeakReduce f X Y (Z b) ∧ WeakReduce f X' Y (Z b)) ∧
    ¬ (Z false).toData.Iso (Z true).toData ∧
    ∀ c r, let σ := standard c r
      Result σ doubled 0 partner 0 [[0],[1],[2]] (Z c) ∧
      Result σ doubled.collapse 0 partner 0 [[0],[1],[2]] (Z c) ∧
      Result σ (without doubled (.base 0)) 0 partner 0 [[0],[1],[2]] (Z !c) ∧
      Result σ partner 0 doubled 0 [[2],[0],[1]] (Z c) ∧
      Result σ partner 0 (without doubled (.base 0)) 0 [[2],[0],[1]] (Z !c) := by
  have n : leftPlaces.Nodup := by decide
  obtain ⟨X,a⟩ := checked (zs:=leftPlaces) (l:=[twins,pn 0,pn 1]) ⟨n,by simp,rfl⟩ twins_sound
  obtain ⟨X',a'⟩ : ∃ X' : Annals (board leftPlaces (ctx [twins,pn 0,pn 1])),
      Check X' leftPlaces [plain,pn 0,pn 1] :=
    checked (zs:=leftPlaces) (l:=[plain,pn 0,pn 1]) ⟨n,by simp,rfl⟩ plain_sound
  obtain ⟨Y,b⟩ := checked (zs:=[port,[2]]) (l:=[receiver,pp 0]) ⟨by decide,by simp,rfl⟩
    receiver_sound
  have k : Positions ([[0],[1]] ++ [[2]]) ([pn 0,pn 1] ++ [pp 0]) := ⟨by decide,by simp,rfl⟩
  obtain ⟨t,e,g⟩ := k.target
  have f := list_frame (A:=.conj P .top) a'.enum b.enum e a'.view.1 b.view.1 g rfl rfl
  have sx := reads_doubled.stores a.view
  have sx' := reads_collapse.stores a'.view
  have col : Collapse X X' := by
    obtain ⟨V,h⟩ := collapse_exists X
    exact h.map (iso_refl _) ((sx.collapse n h).iso sx')
  have cut (q : Bool) := cut_rows a' b f t e (results q)
  choose Z c r using cut
  have uy := (b.unit (by decide +kernel)).2
  have cy : Collapse Y Y := (collapse_self ((unitOK_plain b.images.graph).mp uy)).mpr (iso_refl _)
  have w (q : Bool) : WeakReduce f X' Y (Z q) := by
    refine weak_step f (r q) ((c q).unit ?_).2 (c q).images.graph
    cases q <;> decide +kernel
  have w' (q : Bool) := (collapse_first f a.target b.target t.inc a.images.graph b.images.graph
    col cy).mpr (w q)
  have strong : ¬ WeakImage X := by
    intro h
    obtain ⟨m,_⟩ := (collapse_self ((unitOK_plain a.images.graph).mp (a.images.weak.mp h))).mp col
    have s : Nat.card X.W = Nat.card X'.W := Nat.card_congr m
    rw [a.size,a'.size] at s
    revert s
    decide +kernel
  have apart : ¬ (Z false).toData.Iso (Z true).toData := by
    intro i
    have h := iso_hits i [0]
    rw [view_hits (c false).view 0 rfl rfl,view_hits (c true).view 0 rfl rfl] at h
    revert h
    decide +kernel
  have proper : doubled.Proper := sheet_proper (by decide)
  refine ⟨_,_,_,f,X,X',Y,Z,a.images.full,strong,col,
    a'.images.weak.mpr ((unitOK_plain a'.images.graph).mpr col.2),b.images.weak.mpr uy,sx,
    reads_partner.stores b.view,sx',sx.picks n picks_last col,fun q => ⟨w' q,w q⟩,apart,
    fun q s => ?_⟩
  have h := (gives_all q s).result (c q).view
  exact ⟨h,(result_drops (standard_blind q s) proper.collapse (.refl _)).mpr h,
    (gives_last q s).result (c _).view,
    (gives_all_swap q s).result ((c q).view.swap (by cases q <;> rfl)),
    (gives_last_swap q s).result ((c _).view.swap (by cases q <;> rfl))⟩

/-- No duplicates are needed for this. The sheets x and x' store the same
proof of LK\*W in different orders, and every strategy has two results which
are not isomorphic. -/
theorem order_matters : ∃ (Γ Δ Ω : ASeq) (x x' y : Sheet) (X : Annals Γ) (Y : Annals Δ),
    WeakImage X ∧ WeakImage Y ∧ Stores x leftPlaces X ∧ Stores x' leftPlaces X ∧
    Stores y [port,[2]] Y ∧ ∀ c r, ∃ Z Z' : Annals Ω,
      Result (standard c r) x 0 y 0 [[0],[1],[2]] Z ∧
      Result (standard c r) x' 0 y 0 [[0],[1],[2]] Z' ∧ ¬ Z.toData.Iso Z'.toData := by
  obtain ⟨Γ,Δ,Ω,_,_,X,Y,Z,_,_,_,u,v,_,s,x,x',_,n,h⟩ := first_twin_matters
  refine ⟨Γ,Δ,Ω,_,_,_,X,Y,u,v,x,x',s,fun c r => ⟨Z c,Z !c,(h c r).2.1,(h c r).2.2.1,?_⟩⟩
  cases c
  · exact n
  · exact fun i => n (iso_symm i)

end PWS.LKStar.Units.Structural.Program.Examples
