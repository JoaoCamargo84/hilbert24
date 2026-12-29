import ProofsWithoutSyntax.LKStarAgreementControls
import ProofsWithoutSyntax.LKStarHughesMixFree
import ProofsWithoutSyntax.LKStarHughesEvery

/-!
# The results at the example of G8i for smaller copies

The two Mix-free inputs of `Smaller` have two results of G8b, each with seven links. They are
also the results of Hughes's procedure. McKinley's reductions reach one of them if
the whole second proof is copied, and a net with six links if a smaller subnet is copied.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.McKinley.Smaller

open PWS.LKStar.Formula PWS.LKStar.Graph
open PWS.LKStar.Image hiding ends Rows
open PWS.LKStar.Compound (Cell Row Rows Sound live ends View FitsAt Layout Picture)
open PWS.LKStar.Compound.Examples (Positions Check board port)
open Perm (Val andVal Addr ASeq NetAt)
open Grid (terms_ext)

/-! ## The run that copies the whole second proof -/

def W : Set ℕ := {3,4,5}

/-- Two witnesses over (p ∧ p) ∧ q. -/
def bigs (i j k l m n : ℕ) : Val ℕ := ⟨conj (conj (lit 0 true) (lit 0 true)) (lit 2 false),
  Expansion.plus (.one ((small true i j).2,(Expansion.one k : Expansion ℕ)))
    (.one ((small true l m).2,(Expansion.one n : Expansion ℕ)))⟩

def ends₂ (i j : ℕ) : Val ℕ := lits 2 true (.plus (.one i) (.one j))

def whole : Rows :=
  [.hit (andVal (andVal (two false 6 8) (two false 7 9)) (atom 1 false 4)),.hit (atom 1 true 4),
    .hit (bigs 6 8 10 7 9 11),.hit (ends₂ 10 11)]

/-- The cut is the only tensor that leaves the second proof. -/
lemma subnet_whole : Subnet W start.vals := by
  intro l g c out ⟨e₁,h₁,i₁⟩ ⟨e₂,h₂,i₂⟩
  have near (e : Item (Arm ℕ) (Token ℕ)) (s : Side start.vals e.at_ e.a e.b)
      (n : ¬ Within W (e.at_.1 + e.at_.2)) (i : e.a.1 ∈ W) :
      e.at_ = ({(0,true),(1,true)},{(3,false),(4,false)}) ∧
        (e.b = (0,true) ∨ e.b = (1,true)) := by
    obtain ⟨⟨p,q⟩,⟨a,x⟩,⟨b,y⟩⟩ := e
    obtain ⟨t,s⟩ := s
    rcases tensors t with h|h|h|h|h <;> cases h <;>
      simp [W,Within] at s i n ⊢ <;> grind
  have mid (e : Item (Arm ℕ) (Token ℕ)) (s : Side start.vals e.at_ e.a e.b)
      (i : e.a = (0,false) ∨ e.a = (1,false)) :
      e.b = (0,false) ∨ e.b = (1,false) ∨ e.b = (2,false) := by
    obtain ⟨⟨p,q⟩,⟨a,x⟩,⟨b,y⟩⟩ := e
    obtain ⟨t,s⟩ := s
    rcases tensors t with h|h|h|h|h <;> cases h <;>
      simp at s i ⊢ <;> grind
  have dead (e : Item (Arm ℕ) (Token ℕ)) (s : Side start.vals e.at_ e.a e.b) :
      e.a ≠ (2,true) ∧ ((e.a = (0,true) ∨ e.a = (1,true)) →
        e.at_ = ({(0,true),(1,true)},{(3,false),(4,false)})) := by
    obtain ⟨⟨p,q⟩,⟨a,x⟩,⟨b,y⟩⟩ := e
    obtain ⟨t,s⟩ := s
    rcases tensors t with h|h|h|h|h <;> cases h <;>
      simp at s ⊢ <;> grind
  rcases l with _|⟨e,_|⟨f,_|⟨k,l⟩⟩⟩
  · cases h₁
  · obtain rfl : e = e₁ := Option.some.inj h₁
    obtain rfl : e = e₂ := Option.some.inj h₂
    rcases near e (g.1 e (by simp)) (out e (by simp)) i₁ with ⟨_,h|h⟩ <;>
      rw [h] at i₂ <;> simp [W] at i₂
  · obtain rfl : e = e₁ := Option.some.inj h₁
    obtain rfl : f = e₂ := Option.some.inj h₂
    have se := g.1 e (by simp)
    have sf := g.1 f (by simp)
    have n : Ports.flip e.b = f.a := (List.isChain_cons_cons.mp c).1.1
    have h : f.a = (0,false) ∨ f.a = (1,false) :=
      (near e se (out e (by simp)) i₁).2.imp (fun h => by rw [← n,h]; rfl)
        (fun h => by rw [← n,h]; rfl)
    rcases mid f sf h with h|h|h <;> rw [h] at i₂ <;> simp [W] at i₂
  · obtain rfl : e = e₁ := Option.some.inj h₁
    have se := g.1 e (by simp)
    have sf := g.1 f (by simp)
    have sk := g.1 k (by simp)
    obtain ⟨⟨n,-⟩,c⟩ := List.isChain_cons_cons.mp c
    obtain ⟨⟨m,-⟩,-⟩ := List.isChain_cons_cons.mp c
    have n : Ports.flip e.b = f.a := n
    have m : Ports.flip f.b = k.a := m
    obtain ⟨a,h⟩ := near e se (out e (by simp)) i₁
    have h : f.a = (0,false) ∨ f.a = (1,false) :=
      h.imp (fun h => by rw [← n,h]; rfl) (fun h => by rw [← n,h]; rfl)
    have ne : e.at_ ≠ k.at_ := fun j => by
      have := g.2
      simp [j] at this
    rcases mid f sf h with h|h|h
    · exact ne (a.trans ((dead k sk).2 (.inl (by rw [← m,h]; rfl))).symm)
    · exact ne (a.trans ((dead k sk).2 (.inr (by rw [← m,h]; rfl))).symm)
    · exact (dead k sk).1 (by rw [← m,h]; rfl)

variable {κ : Type} {f : Token ℕ → Expansion κ}

lemma sub_small (s : Bool) (i j : ℕ) :
    subV f (small s i j) = andVal (lits 0 s (f (i,s))) (lits 0 s (f (j,s))) := by
  rw [small,subV_and,sub_atom,sub_atom]

lemma sub_bigs (i j k l m n : ℕ) : subV f (bigs i j k l m n) =
    ⟨conj (conj (lit 0 true) (lit 0 true)) (lit 2 false),
      Expansion.plus (.one ((subV f (small true i j)).2,(subV f (atom 2 false k)).2))
        (.one ((subV f (small true l m)).2,(subV f (atom 2 false n)).2))⟩ := rfl

lemma snd_eq {A : Formula} {u v : Tree ℕ A} (h : (⟨A,u⟩ : Val ℕ) = ⟨A,v⟩) : u = v :=
  eq_of_heq (Sigma.mk.inj h).2

/-- Two witnesses are equal if their parts are. -/
lemma two_eq {A B : Formula} {a a' c c' : Tree ℕ A} {b b' d d' : Tree ℕ B}
    (h₁ : (⟨A,a⟩ : Val ℕ) = ⟨A,a'⟩) (h₂ : (⟨B,b⟩ : Val ℕ) = ⟨B,b'⟩)
    (h₃ : (⟨A,c⟩ : Val ℕ) = ⟨A,c'⟩) (h₄ : (⟨B,d⟩ : Val ℕ) = ⟨B,d'⟩) :
    (⟨conj A B,Expansion.plus (.one (a,b)) (.one (c,d))⟩ : Val ℕ) =
      ⟨conj A B,Expansion.plus (.one (a',b')) (.one (c',d'))⟩ := by
  rw [snd_eq h₁,snd_eq h₂,snd_eq h₃,snd_eq h₄]

/-- Both copies of a tree inside the copied subnet. -/
lemma dup_twice {a : Val ℕ} {b : Val ℕ} {S : Set ℕ} (w : Within S (andVal a b).toks) :
    subV number (dupV S (andVal a b)) = ⟨conj a.1 b.1,Expansion.plus
      (.one ((subV number (subV (copy false) a)).2,(subV number (subV (copy false) b)).2))
      (.one ((subV number (subV (copy true) a)).2,(subV number (subV (copy true) b)).2))⟩ := by
  rw [toks_and] at w
  refine Sigma.ext rfl (heq_of_eq ?_)
  exact congrArg (Expansion.map _) ((join_one _ _).trans (ite_eq_left w))

lemma dup_lit {a i : ℕ} {s : Bool} {S : Set ℕ} (h : i ∈ S) :
    subV number (dupV S (atom a s i)) = lits a s (.plus (.one (2*i)) (.one (2*i+1))) := by
  have e : dupV S (atom a s i) = lits a s (.plus (copy false (i,s)) (copy true (i,s))) :=
    congrArg (lits a s) ((join_one _ _).trans (ite_eq_left h))
  rw [e]
  exact congrArg (lits a s) ((join_plus _ _ _).trans
    (congrArg₂ Expansion.plus (fresh_one false i s) (fresh_one true i s)))

lemma dup_apart {a b : Val ℕ} {S : Set ℕ} (n : ¬ Within S (a.toks + b.toks)) :
    dupV S (andVal a b) = andVal (dupV S a) (dupV S b) :=
  Sigma.ext rfl (heq_of_eq ((join_one _ _).trans (ite_eq_right n)))

lemma dup_away {a : ℕ} {s : Bool} {i : ℕ} {S : Set ℕ} (h : i ∉ S) :
    subV number (dupV S (atom a s i)) = atom a s (2*i) := by
  have e : dupV S (atom a s i) = lits a s (copy false (i,s)) :=
    congrArg (lits a s) ((join_one _ _).trans (ite_eq_right h))
  rw [e]
  exact congrArg (lits a s) (fresh_one false i s)

def middle₂ : State ℕ := ⟨[⟨atom 0 true 0,two false 6 8⟩,⟨atom 0 true 2,two false 7 9⟩],
  [.hit (andVal (small false 0 2) (atom 1 false 4)),.hit (atom 1 true 4),
    .hit (bigs 6 8 10 7 9 11),.hit (ends₂ 10 11)]⟩

lemma step₁' : Step start middle₂ := by
  have w : Within W (Perm.Val.toks (two false 3 4)) := by
    rw [toks_two]; simp [Within,W]
  have n : ∀ u ∈ Perm.Val.toks (atom 0 true 0) + Perm.Val.toks (atom 0 true 1), u.1 ∉ W := by
    rw [toks_atom,toks_atom]; simp [W]
  have h := Step.contraction (C:=lit 0 true) .atom .atom (Expansion.one 0 : Expansion ℕ)
    (Expansion.one 1 : Expansion ℕ) (two false 3 4) W (cs:=[]) (r:=left.tail ++ right.tail) w n
      subnet_whole
  have o0 : 0 ∉ W := by simp [W]
  have o1 : 1 ∉ W := by simp [W]
  have o2 : 2 ∉ W := by simp [W]
  have i5 : 5 ∈ W := by simp [W]
  have e₁ : subV number (dupV W (big false 1 0 1 2)) =
      andVal (small false 0 2) (atom 1 false 4) := by
    rw [big,dup_apart (by rw [toks_and,toks_atom,toks_atom,toks_atom]; simp [Within,W]),
      dup_apart (by rw [toks_atom,toks_atom]; simp [Within,W]),subV_and,subV_and,
      dup_away o0,dup_away o1,dup_away o2]; rfl
  have e₂ : subV number (dupV W (big true 2 3 4 5)) = bigs 6 8 10 7 9 11 := by
    have c (b : Bool) : subV number (subV (copy b) (andVal (atom 0 true 3) (atom 0 true 4))) =
        small true (6+b.toNat) (8+b.toNat) := by
      rw [subV_and,subV_and,sub_copy,sub_copy]; rfl
    rw [big,dup_twice (by rw [toks_and,toks_and,toks_atom,toks_atom,toks_atom]; simp [Within,W])]
    exact two_eq (A:=conj (lit 0 true) (lit 0 true)) (B:=lit 2 false) (c false)
      (sub_copy (a:=2) (s:=false) (b:=false) (i:=5)) (c true)
      (sub_copy (a:=2) (s:=false) (b:=true) (i:=5))
  refine h.to rfl (congrArg₂ State.mk ?_ ?_)
  · exact congrArg₂ (fun a b => [a,b])
      (congrArg₂ Cut.mk (sub_copy (a:=0) (s:=true) (b:=false) (i:=0))
        (sub_copy_two (s:=false) (b:=false) (i:=3) (j:=4)))
      (congrArg₂ Cut.mk (sub_copy (a:=0) (s:=true) (b:=false) (i:=1))
        (sub_copy_two (s:=false) (b:=true) (i:=3) (j:=4)))
  · change [Cell.hit (subV number (dupV W (big false 1 0 1 2))),
      .hit (subV number (dupV W (atom 1 true 2))),
      .hit (subV number (dupV W (big true 2 3 4 5))),.hit (subV number (dupV W (atom 2 true 5)))] = _
    rw [e₁,e₂,dup_away o2,dup_lit i5]; rfl

lemma put_bigs {x i j k l m n : ℕ} {s : Bool} {T : Expansion ℕ}
    (h : ∀ y ∈ [i,j,l,m], (y,true) ≠ (x,!s)) (hk : (k,false) ≠ (x,!s)) (hn : (n,false) ≠ (x,!s)) :
    subV (put x s T) (bigs i j k l m n) = bigs i j k l m n := by
  have e {i j : ℕ} (hi : (i,true) ≠ (x,!s)) (hj : (j,true) ≠ (x,!s)) :
      subV (put x s T) (small true i j) = small true i j := by
    rw [sub_small,put_out hi,put_out hj]; rfl
  exact two_eq (A:=conj (lit 0 true) (lit 0 true)) (B:=lit 2 false)
    (e (h i (by simp)) (h j (by simp))) (put_atom (a:=2) hk)
    (e (h l (by simp)) (h m (by simp))) (put_atom (a:=2) hn)

lemma put_ends {x i j : ℕ} {s : Bool} {T : Expansion ℕ} (h : (i,true) ≠ (x,!s))
    (k : (j,true) ≠ (x,!s)) : subV (put x s T) (ends₂ i j) = ends₂ i j := by
  rw [ends₂,sub_lits,join_plus,join_one,join_one,put_out h,put_out k]

def last₂ : State ℕ := ⟨[⟨atom 0 true 2,two false 7 9⟩],
  [.hit (andVal (andVal (two false 6 8) (atom 0 false 2)) (atom 1 false 4)),.hit (atom 1 true 4),
    .hit (bigs 6 8 10 7 9 11),.hit (ends₂ 10 11)]⟩

lemma step₂' : Step middle₂ last₂ := by
  have h := Step.yank (a:=0) (x:=0)
    (T:=(Expansion.plus (.one 6) (.one 8) : Expansion ℕ))
    (cs:=[⟨atom 0 true 2,two false 7 9⟩]) (r:=middle₂.roots)
  generalize e : (Expansion.plus (.one 6) (.one 8) : Expansion ℕ) = T at h
  refine h.to (by rw [← e]; rfl) (congrArg₂ State.mk ?_ ?_)
  · refine congrArg (fun a => [a]) (congrArg₂ Cut.mk (put_atom (by simp)) ?_)
    rw [sub_two,put_out (by simp),put_out (by simp)]; rfl
  · change [Cell.hit (subV (put 0 true T) (andVal (small false 0 2) (atom 1 false 4))),
      .hit (subV (put 0 true T) (atom 1 true 4)),
      .hit (subV (put 0 true T) (bigs 6 8 10 7 9 11)),
      .hit (subV (put 0 true T) (ends₂ 10 11))] = _
    rw [subV_and,small,subV_and,put_atom (a:=1) (by simp),put_atom (a:=1) (by simp),
      put_bigs (by simp) (by simp) (by simp),put_ends (by simp) (by simp),
      put_atom (a:=0) (y:=2) (by simp),sub_atom,
      show put 0 true T (0,false) = T from put_hit _ _ _,← e]
    rfl

lemma step₃' : Step last₂ ⟨[],whole⟩ := by
  have h := Step.yank (a:=0) (x:=2)
    (T:=(Expansion.plus (.one 7) (.one 9) : Expansion ℕ)) (cs:=[]) (r:=last₂.roots)
  generalize e : (Expansion.plus (.one 7) (.one 9) : Expansion ℕ) = T at h
  refine h.to (by rw [← e]; rfl) (congrArg₂ State.mk rfl ?_)
  change [Cell.hit (subV (put 2 true T) (andVal (andVal (two false 6 8) (atom 0 false 2)) (atom 1 false 4))),
    .hit (subV (put 2 true T) (atom 1 true 4)),
    .hit (subV (put 2 true T) (bigs 6 8 10 7 9 11)),
    .hit (subV (put 2 true T) (ends₂ 10 11))] = _
  rw [subV_and,subV_and,put_atom (a:=1) (by simp),put_atom (a:=1) (by simp),
    put_bigs (by simp) (by simp) (by simp),put_ends (by simp) (by simp),sub_atom,
    show put 2 true T (2,false) = T from put_hit _ _ _,sub_two,put_out (by simp),
    put_out (by simp),← e]
  rfl

theorem steps_whole : Steps start ⟨[],whole⟩ := .head step₁' (.head step₂' (.single step₃'))

/-! ## The tables -/

open Hughes Hughes.Eval Mend.Controls

def tabL : Tab := [(⟨1,[false,false],20⟩,⟨512,[],0⟩),(⟨1,[false,true],17⟩,⟨512,[],0⟩),
  (⟨1,[true],5⟩,⟨2,[],0⟩)]
def tabR : Tab := [(⟨512,[],0⟩,⟨4,[false,false],24⟩),(⟨512,[],0⟩,⟨4,[false,true],18⟩),
  (⟨4,[true],10⟩,⟨8,[],0⟩)]
def roots : Ctx := [(1,conj (conj (lit 0 false) (lit 0 false)) (lit 1 false)),(2,lit 1 true),
  (4,conj (conj (lit 0 true) (lit 0 true)) (lit 2 false)),(8,lit 2 true)]

abbrev outputs : List Tab := runs (scheme (lit 0 true) roots) (hub (scheme (lit 0 true) roots)) 8
  [128] (Hughes.Eval.join 128 512 512 tabL tabR)

def tabW : Tab := [(⟨1,[true],1300⟩,⟨2,[],0⟩),(⟨1,[false,false],1281⟩,⟨4,[false,false],96⟩),
  (⟨1,[false,false],1281⟩,⟨4,[false,true],72⟩),(⟨4,[true],40⟩,⟨8,[],0⟩),
  (⟨1,[false,true],21⟩,⟨4,[false,false],6144⟩),(⟨1,[false,true],21⟩,⟨4,[false,true],4608⟩),
  (⟨4,[true],2560⟩,⟨8,[],0⟩)]

lemma drawn : Drawn [512,1,2] left tabL id ∧ Drawn [512,4,8] right tabR (· + 3) := by decide

lemma drawn_whole : Drawn [1,2,4,8] whole tabW
    (fun k => [4,6,8,10,7,9,11].getD k (k + 20)) := by decide +kernel

lemma outputs_apart : outputs.length = 2 ∧ (∀ R ∈ outputs, R ≠ [] ∧ R.length = 7) ∧
    (outputs.Pairwise fun R C => R.length ≠ C.length ∨ stock 2 R ≠ stock 2 C) ∧
      tabW ∈ outputs := by decide +kernel

/-- G8b has two results on these Mix-free inputs, each with seven links. They are the results of
Hughes's procedure, whenever garbage is collected, and McKinley's reductions reach one. -/
theorem two_results : ∃ (X : Annals Γ) (Y : Annals Δ)
    (Z : Annals Ω) (f : Compound.Frame Γ Δ Ω port port (lit 0 true)),
    Atomic.StrongAt X 0 ∧ Atomic.StrongAt Y 0 ∧
    Exactly 2 (Compound.Reduce f X Y) ∧ (∀ Z, Compound.Reduce f X Y Z → Nat.card Z.W = 14) ∧
    (∀ Z, Eliminate f X Y Z ↔ Compound.Reduce f X Y Z) ∧
    (∀ Z, EliminateEarly f X Y Z ↔ Compound.Reduce f X Y Z) ∧
    Reaches port port X Y Z ∧ Compound.Reduce f X Y Z := by
  obtain ⟨pX,eX,fX⟩ := posX.target
  obtain ⟨pY,eY,fY⟩ := posY.target
  obtain ⟨pZ,eZ,fZ⟩ := posZ.target
  obtain ⟨X,vX,jX⟩ := Compound.realize pX.inc eX fX left_sound
  obtain ⟨Y,vY,jY⟩ := Compound.realize pY.inc eY fY right_sound
  have d : Disjoint (ends left) (ends right) := by
    rw [left,right,ends_side,ends_side]
    apply Multiset.disjoint_left.mpr
    rintro ⟨a,b⟩; simp only [Multiset.insert_eq_cons,Multiset.mem_add,Multiset.mem_cons,
      Multiset.mem_singleton,Multiset.notMem_zero,Prod.mk.injEq,or_false]; omega
  have good : start.Good := start_good (a:=two true 0 1) (b:=two false 3 4) rfl left_sound right_sound d
  have sZ : Sound whole := (steps_whole.good good).sound
  obtain ⟨Z,vZ,jZ⟩ := Compound.realize pZ.inc eZ (l:=whole) fZ sZ
  have cX : (ends left).card = 6 := by rw [left,ends_side]; rfl
  have cY : (ends right).card = 6 := by rw [right,ends_side]; rfl
  have mX := mixfree pX eX vX left_sound jX (live_all (by
    simp only [left,side,List.forall_mem_cons]
    exact ⟨⟨_,rfl⟩,⟨_,rfl⟩,⟨_,rfl⟩,fun _ h => nomatch h⟩)) (by rw [cX,left,weight_side])
  have mY := mixfree pY eY vY right_sound jY (live_all (by
    simp only [right,side,List.forall_mem_cons]
    exact ⟨⟨_,rfl⟩,⟨_,rfl⟩,⟨_,rfl⟩,fun _ h => nomatch h⟩)) (by rw [cY,right,weight_side])
  have f := frame
  have clear : Clear Ω (dec 128) := clear_board (by decide) (by decide)
  have any (Z) : Eliminate f X Y Z ↔ Compound.Reduce f X Y Z := mixfree_agreement mX mY clear Z
  have early (Z) : EliminateEarly f X Y Z ↔ Compound.Reduce f X Y Z :=
    (early_literal mX mY clear Z).trans (any Z)
  have sX : (ofAnnals X).Shows tabL.table := by
    refine drawn.1.shows ?_
    simpa only [List.map_cons,List.map_nil,dec_port,dec₀,dec₁] using vX
  have sY : (ofAnnals Y).Shows tabR.table := by
    refine drawn.2.shows ?_
    simpa only [List.map_cons,List.map_nil,dec_port,dec₂,dec₃] using vY
  have sW : (ofAnnals Z).Shows tabW.table := by
    refine drawn_whole.shows ?_
    rw [show [1,2,4,8].map dec = zs ++ ws by
      simp only [List.map_cons,List.map_nil,dec₀,dec₁,dec₂,dec₃]; rfl]
    exact vZ
  have forms : Forms Ω (spell (scheme (lit 0 true) roots)) := by
    have := board_forms (G:=roots) (F:=scheme (lit 0 true) roots) (by decide)
    rw [show roots.map (fun r => dec r.1) = zs ++ ws by
      simp only [roots,List.map_cons,List.map_nil,dec₀,dec₁,dec₂,dec₃]; rfl] at this
    exact this
  obtain ⟨all,back⟩ := (cut_tables f dec_port dec_port clear sX sY (cuts_spec (by decide)) forms).1
  obtain ⟨len,ne,apart,mem⟩ := outputs_apart
  have congr {Y₁ Z₁ : Annals Ω} (i : Y₁.toData.Iso Z₁.toData) (k : EliminateEarly f X Y Y₁) :=
    (eliminateEarly_congr (Image.iso_refl _) (Image.iso_refl _) i).mp k
  have two : Exactly 2 (EliminateEarly f X Y) :=
    len ▸ exactly 2 (fun R m => (ne R m).1) apart congr all back
  rw [show EliminateEarly f X Y = Compound.Reduce f X Y from funext fun Z => propext (early Z)] at two
  refine ⟨X,Y,Z,f,mX,mY,two,fun Z z => ?_,any,early,
    ⟨zs,ws,_,_,_,_,_,eX,eY,vX,vY,left_sound,right_sound,d,steps_whole,vZ⟩,(early Z).mp ?_⟩
  · obtain ⟨R,m,s⟩ := all Z ((early Z).mpr z)
    have c := (s.resolve_left (ne R m).1).card
    rw [Fintype.card_fin,(ne R m).2] at c
    rw [Hughes.Examples.links_half,c]
  · obtain ⟨V,v,s⟩ := (back tabW mem).resolve_left (ne _ mem).1
    exact congr (ofAnnals_iso.mp (Linking.shows_iso s sW)) v

end PWS.LKStar.McKinley.Smaller
