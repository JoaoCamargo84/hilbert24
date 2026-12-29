import ProofsWithoutSyntax.LKStarMcKinleyReach

/-!
# A reduct that G8b misses

The two inputs are Mix-free proofs with three links, cut on a contracted literal. The
copied subnet is the smallest one, the two wires of the port. The rest of its proof is
not copied, so the reduct has six links. Both results of G8b have a number of links
that is odd.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.McKinley

open PWS.LKStar.Formula PWS.LKStar.Graph
open PWS.LKStar.Image hiding ends Rows
open PWS.LKStar.Compound (Cell Row Rows Sound live ends View FitsAt Layout Picture)
open PWS.LKStar.Compound.Examples (Positions Check board port)
open Perm (Val andVal Addr ASeq NetAt)

namespace Smaller

/-- The witness over (s ∧ s) ∧ q. -/
def big (s : Bool) (q i j k : ℕ) : Val ℕ :=
  andVal (andVal (atom 0 s i) (atom 0 s j)) (atom q false k)

def two (s : Bool) (i j : ℕ) : Val ℕ :=
  ⟨lit 0 s,contract .atom (Expansion.one i : Expansion ℕ) (Expansion.one j : Expansion ℕ)⟩

def side (s : Bool) (q i j k : ℕ) : Rows :=
  [.hit (two (!s) i j),.hit (big s q i j k),.hit (atom q true k)]

lemma ax (s : Bool) (i : ℕ) : Sound [.hit (atom 0 s i),.hit (atom 0 (!s) i)] := by
  cases s
  · exact .ax 0 i
  · exact (Sound.ax 0 i).perm (.swap ..)

lemma toks_atom (a : ℕ) (s : Bool) (i : ℕ) : Perm.Val.toks (atom a s i) = {(i,s)} :=
  supp_lit (a:=a) (s:=s) (Expansion.one i : Expansion ℕ)

lemma toks_two (s : Bool) (i j : ℕ) : Perm.Val.toks (two s i j) = {(i,s),(j,s)} :=
  supp_lit (a:=0) (s:=s) (contract .atom (Expansion.one i : Expansion ℕ) (Expansion.one j : Expansion ℕ))

lemma ends_side (s : Bool) (q i j k : ℕ) : ends (side s q i j k) =
    {(i,!s),(j,!s)} + ({(i,s)} + {(j,s)} + {(k,false)} + ({(k,true)} + 0)) := by
  simp only [side,big,ends,Compound.live_hit,bag_cons,toks_and,toks_atom,toks_two]
  rfl

lemma side_nodup (s : Bool) (q : ℕ) {i j k : ℕ} (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) :
    (ends (side s q i j k)).Nodup := by
  rw [ends_side]
  cases s <;> simp [Multiset.nodup_cons,a,b,c,a.symm,b.symm,c.symm]

lemma side_sound (s : Bool) (q : ℕ) {i j k : ℕ} (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) :
    Sound (side s q i j k) := by
  refine Compound.sound_of ?_ (side_nodup s q a b c)
  have h := ((ax s i).build.tensor (ax s j).build).tensor (Sound.ax q k).build
  have h : Build [big s q i j k,atom 0 (!s) i,atom 0 (!s) j,atom q true k] := h
  exact Build.ctr .atom _ _ (h.perm (by
    exact (List.Perm.swap ..).trans (.cons _ (.swap ..))))

def left : Rows := side false 1 0 1 2
def right : Rows := side true 2 3 4 5

lemma left_sound : Sound left := side_sound _ _ (by decide) (by decide) (by decide)
lemma right_sound : Sound right := side_sound _ _ (by decide) (by decide) (by decide)

/-- The reduct. One root has a doubled literal in each arm, the other has two inner
witnesses in one outer witness. -/
def result : Rows :=
  [.hit (andVal (andVal (two false 6 8) (two false 7 9)) (atom 1 false 4)),.hit (atom 1 true 4),
    .hit (andVal ⟨conj (lit 0 true) (lit 0 true),
      Expansion.plus (.one ((Expansion.one 6 : Expansion ℕ),(Expansion.one 8 : Expansion ℕ)))
        (.one ((Expansion.one 7 : Expansion ℕ),(Expansion.one 9 : Expansion ℕ)))⟩ (atom 2 false 10)),
    .hit (atom 2 true 10)]

def start : State ℕ := ⟨[⟨two true 0 1,two false 3 4⟩],left.tail ++ right.tail⟩

def S : Set ℕ := {3,4}

/-- The five tensors of the starting net. -/
lemma tensors {P : Arm ℕ} (h : Tens start.vals P) :
    P = ({(0,true),(1,true)},{(3,false),(4,false)}) ∨
    P = ({(0,false)},{(1,false)}) ∨ P = ({(0,false)} + {(1,false)},{(2,false)}) ∨
    P = ({(3,true)},{(4,true)}) ∨ P = ({(3,true)} + {(4,true)},{(5,false)}) := by
  obtain ⟨v,m,h⟩ := h
  have e : start.vals = [andVal (two true 0 1) (two false 3 4),big false 1 0 1 2,atom 1 true 2,
    big true 2 3 4 5,atom 2 true 5] := rfl
  rw [e] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  have non {a : ℕ} {s : Bool} {i : ℕ} {Q : Arm ℕ} : ¬ Arms (atom a s i).1 (atom a s i).2 Q := id
  have non₂ {s : Bool} {i j : ℕ} {Q : Arm ℕ} : ¬ Arms (two s i j).1 (two s i j).2 Q := id
  rcases m with rfl|rfl|rfl|rfl|rfl
  · rcases arms_and.mp h with h|h|h
    · exact .inl (by rw [h,toks_two,toks_two])
    · exact (non₂ h).elim
    · exact (non₂ h).elim
  · rcases arms_and.mp h with h|h|h
    · exact .inr (.inr (.inl (by rw [h,toks_and,toks_atom,toks_atom,toks_atom])))
    · rcases arms_and.mp h with h|h|h
      · exact .inr (.inl (by rw [h,toks_atom,toks_atom]))
      · exact (non h).elim
      · exact (non h).elim
    · exact (non h).elim
  · exact (non h).elim
  · rcases arms_and.mp h with h|h|h
    · exact .inr (.inr (.inr (.inr (by rw [h,toks_and,toks_atom,toks_atom,toks_atom]))))
    · rcases arms_and.mp h with h|h|h
      · exact .inr (.inr (.inr (.inl (by rw [h,toks_atom,toks_atom]))))
      · exact (non h).elim
      · exact (non h).elim
    · exact (non h).elim
  · exact (non h).elim

/-- No path of the net leaves the two wires of the port and comes back. -/
lemma subnet : Subnet S start.vals := by
  intro l g c out ⟨e₁,h₁,i₁⟩ ⟨e₂,h₂,i₂⟩
  have near (e : Item (Arm ℕ) (Token ℕ)) (s : Side start.vals e.at_ e.a e.b)
      (n : ¬ Within S (e.at_.1 + e.at_.2)) (i : e.a.1 ∈ S) :
      e.at_ = ({(0,true),(1,true)},{(3,false),(4,false)}) ∧ (e.b = (0,true) ∨ e.b = (1,true)) ∨
      e.b = (5,false) := by
    obtain ⟨⟨p,q⟩,⟨a,x⟩,⟨b,y⟩⟩ := e
    obtain ⟨t,s⟩ := s
    rcases tensors t with h|h|h|h|h <;> cases h <;>
      simp [S,Within] at s i n ⊢ <;> grind
  have mid (e : Item (Arm ℕ) (Token ℕ)) (s : Side start.vals e.at_ e.a e.b)
      (i : e.a = (0,false) ∨ e.a = (1,false)) :
      e.b = (0,false) ∨ e.b = (1,false) ∨ e.b = (2,false) := by
    obtain ⟨⟨p,q⟩,⟨a,x⟩,⟨b,y⟩⟩ := e
    obtain ⟨t,s⟩ := s
    rcases tensors t with h|h|h|h|h <;> cases h <;>
      simp at s i ⊢ <;> grind
  have dead (e : Item (Arm ℕ) (Token ℕ)) (s : Side start.vals e.at_ e.a e.b) :
      e.a ≠ (5,true) ∧ e.a ≠ (2,true) ∧ ((e.a = (0,true) ∨ e.a = (1,true)) →
        e.at_ = ({(0,true),(1,true)},{(3,false),(4,false)})) := by
    obtain ⟨⟨p,q⟩,⟨a,x⟩,⟨b,y⟩⟩ := e
    obtain ⟨t,s⟩ := s
    rcases tensors t with h|h|h|h|h <;> cases h <;>
      simp at s ⊢ <;> grind
  rcases l with _|⟨e,_|⟨f,_|⟨k,l⟩⟩⟩
  · cases h₁
  · obtain rfl : e = e₁ := Option.some.inj h₁
    obtain rfl : e = e₂ := Option.some.inj h₂
    rcases near e (g.1 e (by simp)) (out e (by simp)) i₁ with ⟨_,h|h⟩|h <;>
      rw [h] at i₂ <;> simp [S] at i₂
  · obtain rfl : e = e₁ := Option.some.inj h₁
    obtain rfl : f = e₂ := Option.some.inj h₂
    have se := g.1 e (by simp)
    have sf := g.1 f (by simp)
    have n : Ports.flip e.b = f.a := (List.isChain_cons_cons.mp c).1.1
    rcases near e se (out e (by simp)) i₁ with ⟨_,h|h⟩|h
    · have := mid f sf (.inl (by rw [← n,h]; rfl))
      rcases this with h|h|h <;> rw [h] at i₂ <;> simp [S] at i₂
    · have := mid f sf (.inr (by rw [← n,h]; rfl))
      rcases this with h|h|h <;> rw [h] at i₂ <;> simp [S] at i₂
    · exact (dead f sf).1 (by rw [← n,h]; rfl)
  · obtain rfl : e = e₁ := Option.some.inj h₁
    have se := g.1 e (by simp)
    have sf := g.1 f (by simp)
    have sk := g.1 k (by simp)
    obtain ⟨⟨n,-⟩,c⟩ := List.isChain_cons_cons.mp c
    obtain ⟨⟨m,-⟩,-⟩ := List.isChain_cons_cons.mp c
    have n : Ports.flip e.b = f.a := n
    have m : Ports.flip f.b = k.a := m
    rcases near e se (out e (by simp)) i₁ with ⟨a,h⟩|h
    · have h : f.a = (0,false) ∨ f.a = (1,false) :=
        h.imp (fun h => by rw [← n,h]; rfl) (fun h => by rw [← n,h]; rfl)
      have ne : e.at_ ≠ k.at_ := fun j => by
        have := g.2
        simp [j] at this
      rcases mid f sf h with h|h|h
      · exact ne (a.trans ((dead k sk).2.2 (.inl (by rw [← m,h]; rfl))).symm)
      · exact ne (a.trans ((dead k sk).2.2 (.inr (by rw [← m,h]; rfl))).symm)
      · exact (dead k sk).2.1 (by rw [← m,h]; rfl)
    · exact (dead f sf).1 (by rw [← n,h]; rfl)

/-! ## The three reductions -/

open Grid (terms_ext)

variable {κ : Type} {f : Token ℕ → Expansion κ}

lemma join_one {α β : Type} (x : α) (g : α → Expansion β) : join (.one x) g = g x :=
  terms_ext (Multiset.singleton_bind _ _)

lemma join_plus {α β : Type} (s t : Expansion α) (g : α → Expansion β) :
    join (.plus s t) g = .plus (join s g) (join t g) := terms_ext (Multiset.add_bind _ _ _)

/-- A tree over a literal. -/
def lits (a : ℕ) (s : Bool) (T : Expansion κ) : Val κ := ⟨lit a s,T⟩

lemma sub_lits (a : ℕ) (s : Bool) (T : Expansion ℕ) :
    subV f (lits a s T) = lits a s (join T fun x => f (x,s)) := rfl

lemma sub_atom (a : ℕ) (s : Bool) (i : ℕ) : subV f (atom a s i) = lits a s (f (i,s)) :=
  congrArg (lits a s) (join_one _ _)

lemma sub_two (s : Bool) (i j : ℕ) :
    subV f (two s i j) = lits 0 s (.plus (f (i,s)) (f (j,s))) :=
  congrArg (lits 0 s) ((join_plus _ _ _).trans (congrArg₂ Expansion.plus (join_one _ _) (join_one _ _)))

/-- One witness over s ∧ s. -/
def small (s : Bool) (i j : ℕ) : Val ℕ := andVal (atom 0 s i) (atom 0 s j)

/-- Two witnesses over s ∧ s. -/
def pairs (s : Bool) (i j k l : ℕ) : Val ℕ := ⟨conj (lit 0 s) (lit 0 s),
  Expansion.plus (.one ((Expansion.one i : Expansion ℕ),(Expansion.one j : Expansion ℕ)))
    (.one ((Expansion.one k : Expansion ℕ),(Expansion.one l : Expansion ℕ)))⟩

lemma sub_pairs (s : Bool) (i j k l : ℕ) :
    subV f (pairs s i j k l) = ⟨conj (lit 0 s) (lit 0 s),
      Expansion.plus (.one (f (i,s),f (j,s))) (.one (f (k,s),f (l,s)))⟩ := by
  have e (x : ℕ) : join (.one x) (fun x => f (x,s)) = f (x,s) := join_one _ _
  have m {α β : Type} (g : α → β) (x y : α) : Expansion.map g (.plus (.one x) (.one y)) =
      .plus (.one (g x)) (.one (g y)) := rfl
  refine Sigma.ext rfl (heq_of_eq ?_)
  refine (m _ _ _).trans ?_
  exact congrArg₂ (fun a b : Expansion κ × Expansion κ => Expansion.plus (.one a) (.one b))
    (Prod.ext (e i) (e j)) (Prod.ext (e k) (e l))

lemma dup_and {a b : Val ℕ} (n : ¬ Within S (a.toks + b.toks)) :
    dupV S (andVal a b) = andVal (dupV S a) (dupV S b) :=
  Sigma.ext rfl (heq_of_eq ((join_one _ _).trans (ite_eq_right n)))

lemma fresh_one (b : Bool) (x : ℕ) (s : Bool) :
    join (copy b (x,s)) (fun y => number (y,s)) = .one (2*x+b.toNat) := join_one _ _

lemma dup_out {a : ℕ} {s : Bool} {i : ℕ} (h : i ∉ S) :
    subV number (dupV S (atom a s i)) = atom a s (2*i) := by
  have e : dupV S (atom a s i) = lits a s (copy false (i,s)) :=
    congrArg (lits a s) ((join_one _ _).trans (ite_eq_right h))
  rw [e]
  exact congrArg (lits a s) (fresh_one false i s)

lemma sub_copy {a : ℕ} {s b : Bool} {i : ℕ} : subV number (subV (copy b) (atom a s i)) =
    atom a s (2*i+b.toNat) := by
  rw [sub_atom]
  exact congrArg (lits a s) (fresh_one b i s)

lemma sub_copy_two {s b : Bool} {i j : ℕ} : subV number (subV (copy b) (two s i j)) =
    two s (2*i+b.toNat) (2*j+b.toNat) := by
  rw [sub_two]
  exact congrArg (lits 0 s) ((join_plus _ _ _).trans
    (congrArg₂ Expansion.plus (fresh_one b i s) (fresh_one b j s)))

lemma dup_small {s : Bool} {i j : ℕ} (h : i ∈ S) (k : j ∈ S) :
    subV number (dupV S (small s i j)) = pairs s (2*i) (2*j) (2*i+1) (2*j+1) := by
  have w : Within S (Perm.Val.toks (atom 0 s i) + Perm.Val.toks (atom 0 s j)) := by
    rw [toks_atom,toks_atom]
    intro u m
    rcases Multiset.mem_add.mp m with m|m <;> cases Multiset.mem_singleton.mp m <;> assumption
  have e (b : Bool) (x : ℕ) : join (join (.one x) fun y => copy b (y,s)) (fun y => number (y,s)) =
      .one (2*x+b.toNat) := by rw [join_one]; exact fresh_one b x s
  have m {α β : Type} (g : α → β) (x y : α) : Expansion.map g (.plus (.one x) (.one y)) =
      .plus (.one (g x)) (.one (g y)) := rfl
  refine Sigma.ext rfl (heq_of_eq ?_)
  refine (congrArg (Expansion.map _) ((join_one _ _).trans (ite_eq_left w))).trans ?_
  refine (m _ _ _).trans ?_
  exact congrArg₂ (fun a b : Expansion ℕ × Expansion ℕ => Expansion.plus (.one a) (.one b))
    (Prod.ext (e false i) (e false j)) (Prod.ext (e true i) (e true j))

lemma _root_.PWS.LKStar.McKinley.Step.to {a b c d : State ℕ} (h : Step a b) (e : a = c)
    (k : b = d) : Step c d := e ▸ k ▸ h

def middle : State ℕ := ⟨[⟨atom 0 true 0,two false 6 8⟩,⟨atom 0 true 2,two false 7 9⟩],
  [.hit (andVal (small false 0 2) (atom 1 false 4)),.hit (atom 1 true 4),
    .hit (andVal (pairs true 6 8 7 9) (atom 2 false 10)),.hit (atom 2 true 10)]⟩

lemma step₁ : Step start middle := by
  have w : Within S (Perm.Val.toks (two false 3 4)) := by
    rw [toks_two]; simp [Within,S]
  have n : ∀ u ∈ Perm.Val.toks (atom 0 true 0) + Perm.Val.toks (atom 0 true 1), u.1 ∉ S := by
    rw [toks_atom,toks_atom]; simp [S]
  have h := Step.contraction (C:=lit 0 true) .atom .atom (Expansion.one 0 : Expansion ℕ)
    (Expansion.one 1 : Expansion ℕ) (two false 3 4) S (cs:=[]) (r:=left.tail ++ right.tail) w n subnet
  have o0 : 0 ∉ S := by simp [S]
  have o1 : 1 ∉ S := by simp [S]
  have o2 : 2 ∉ S := by simp [S]
  have o5 : 5 ∉ S := by simp [S]
  have i3 : 3 ∈ S := by simp [S]
  have i4 : 4 ∈ S := by simp [S]
  have e₁ : subV number (dupV S (big false 1 0 1 2)) =
      andVal (small false 0 2) (atom 1 false 4) := by
    rw [big,dup_and (by rw [toks_and,toks_atom,toks_atom,toks_atom]; simp [Within,S]),
      dup_and (by rw [toks_atom,toks_atom]; simp [Within,S]),subV_and,subV_and,
      dup_out o0,dup_out o1,dup_out o2]; rfl
  have e₂ : subV number (dupV S (big true 2 3 4 5)) =
      andVal (pairs true 6 8 7 9) (atom 2 false 10) := by
    rw [big,dup_and (by rw [toks_and,toks_atom,toks_atom,toks_atom]; simp [Within,S]),
      subV_and,dup_out o5]
    exact congrArg (fun v => andVal v _) (dup_small i3 i4)
  refine h.to rfl (congrArg₂ State.mk ?_ ?_)
  · exact congrArg₂ (fun a b => [a,b])
      (congrArg₂ Cut.mk (sub_copy (a:=0) (s:=true) (b:=false) (i:=0))
        (sub_copy_two (s:=false) (b:=false) (i:=3) (j:=4)))
      (congrArg₂ Cut.mk (sub_copy (a:=0) (s:=true) (b:=false) (i:=1))
        (sub_copy_two (s:=false) (b:=true) (i:=3) (j:=4)))
  · change [Cell.hit (subV number (dupV S (big false 1 0 1 2))),
      .hit (subV number (dupV S (atom 1 true 2))),
      .hit (subV number (dupV S (big true 2 3 4 5))),.hit (subV number (dupV S (atom 2 true 5)))] = _
    rw [e₁,e₂,dup_out o2,dup_out o5]

lemma put_hit (x : ℕ) (s : Bool) (T : Expansion ℕ) : put x s T (x,!s) = T := ite_eq_left rfl
lemma put_out {x y : ℕ} {s t : Bool} {T : Expansion ℕ} (h : (y,t) ≠ (x,!s)) :
    put x s T (y,t) = .one y := ite_eq_right h

lemma put_atom {a x y : ℕ} {s t : Bool} {T : Expansion ℕ} (h : (y,t) ≠ (x,!s)) :
    subV (put x s T) (atom a t y) = atom a t y := by
  rw [sub_atom,put_out h]; rfl

def last : State ℕ := ⟨[⟨atom 0 true 2,two false 7 9⟩],
  [.hit (andVal (andVal (two false 6 8) (atom 0 false 2)) (atom 1 false 4)),.hit (atom 1 true 4),
    .hit (andVal (pairs true 6 8 7 9) (atom 2 false 10)),.hit (atom 2 true 10)]⟩

lemma step₂ : Step middle last := by
  have h := Step.yank (a:=0) (x:=0)
    (T:=(Expansion.plus (.one 6) (.one 8) : Expansion ℕ))
    (cs:=[⟨atom 0 true 2,two false 7 9⟩]) (r:=middle.roots)
  generalize e : (Expansion.plus (.one 6) (.one 8) : Expansion ℕ) = T at h
  refine h.to (by rw [← e]; rfl) (congrArg₂ State.mk ?_ ?_)
  · refine congrArg (fun a => [a]) (congrArg₂ Cut.mk (put_atom (by simp)) ?_)
    rw [sub_two,put_out (by simp),put_out (by simp)]; rfl
  · change [Cell.hit (subV (put 0 true T) (andVal (small false 0 2) (atom 1 false 4))),
      .hit (subV (put 0 true T) (atom 1 true 4)),
      .hit (subV (put 0 true T) (andVal (pairs true 6 8 7 9) (atom 2 false 10))),
      .hit (subV (put 0 true T) (atom 2 true 10))] = _
    rw [subV_and,small,subV_and,subV_and,put_atom (a:=1) (by simp),put_atom (a:=1) (by simp),
      put_atom (a:=2) (by simp),put_atom (a:=2) (by simp),put_atom (a:=0) (y:=2) (by simp),
      sub_atom,show put 0 true T (0,false) = T from put_hit _ _ _,sub_pairs,put_out (by simp),
      put_out (by simp),put_out (by simp),put_out (by simp),← e]
    rfl

lemma step₃ : Step last ⟨[],result⟩ := by
  have h := Step.yank (a:=0) (x:=2)
    (T:=(Expansion.plus (.one 7) (.one 9) : Expansion ℕ)) (cs:=[]) (r:=last.roots)
  generalize e : (Expansion.plus (.one 7) (.one 9) : Expansion ℕ) = T at h
  refine h.to (by rw [← e]; rfl) (congrArg₂ State.mk rfl ?_)
  change [Cell.hit (subV (put 2 true T) (andVal (andVal (two false 6 8) (atom 0 false 2)) (atom 1 false 4))),
    .hit (subV (put 2 true T) (atom 1 true 4)),
    .hit (subV (put 2 true T) (andVal (pairs true 6 8 7 9) (atom 2 false 10))),
    .hit (subV (put 2 true T) (atom 2 true 10))] = _
  rw [subV_and,subV_and,subV_and,put_atom (a:=1) (by simp),put_atom (a:=1) (by simp),
    put_atom (a:=2) (by simp),put_atom (a:=2) (by simp),sub_atom,
    show put 2 true T (2,false) = T from put_hit _ _ _,sub_two,sub_pairs,put_out (by simp),
    put_out (by simp),put_out (by simp),put_out (by simp),put_out (by simp),put_out (by simp),← e]
  rfl

theorem steps : Steps start ⟨[],result⟩ := .head step₁ (.head step₂ (.single step₃))

/-! ## The comparison -/

lemma toks_pairs (s : Bool) (i j k l : ℕ) :
    Perm.Val.toks (pairs s i j k l) = {(i,s)} + {(j,s)} + ({(k,s)} + {(l,s)}) := by
  have e (x : ℕ) : supp (lit 0 s) (Expansion.one x : Expansion ℕ) = {(x,s)} := toks_atom 0 s x
  refine (supp_conj ..).trans ?_
  refine (Multiset.add_bind _ _ _).trans ?_
  refine congrArg₂ (· + ·) ((Multiset.singleton_bind _ _).trans ?_)
    ((Multiset.singleton_bind _ _).trans ?_)
  · exact congrArg₂ (· + ·) (e i) (e j)
  · exact congrArg₂ (· + ·) (e k) (e l)

lemma ends_result : (ends result).card = 12 := by
  have e : result = [.hit (andVal (andVal (two false 6 8) (two false 7 9)) (atom 1 false 4)),
    .hit (atom 1 true 4),.hit (andVal (pairs true 6 8 7 9) (atom 2 false 10)),
    .hit (atom 2 true 10)] := rfl
  rw [e]
  simp only [ends,Compound.live_hit,bag_cons,toks_and,toks_atom,toks_two,toks_pairs]
  rfl

lemma weight_result : Compound.weight result = 5 := by
  change (1 + (1 + (0 + 0) + 0)) + (0 + ((1 + ((1 + (0 + 0)) + (1 + (0 + 0)) + 0)) + (0 + 0))) = 5
  rfl

lemma weight_side (s : Bool) (q i j k : ℕ) : Compound.weight (side s q i j k) = 2 := by
  change 0 + ((1 + (1 + (0 + 0) + 0)) + (0 + 0)) = 2
  rfl

abbrev zs : List Addr := [[0],[1]]
abbrev ws : List Addr := [[2],[3]]
abbrev Γ : ASeq := board (port :: zs) (Compound.ctx left)
abbrev Δ : ASeq := board (port :: ws) (Compound.ctx right)
abbrev Ω : ASeq := board (zs ++ ws) (Compound.ctx result)

lemma places (l : Rows) (us : List Addr) (h : us.length = l.length) (n : us.Nodup)
    (k : ∀ z ∈ us, z.length = 1) : Positions us l := ⟨n,k,h⟩

lemma posX : Positions (port :: zs) left := places _ _ rfl (by decide) (by decide)
lemma posY : Positions (port :: ws) right := places _ _ rfl (by decide) (by decide)
lemma posZ : Positions (zs ++ ws) result := places _ _ rfl (by decide) (by decide)

/-- The two inputs over their roots, with the port at [9]. -/
theorem frame : Compound.Frame Γ Δ Ω port port (lit 0 true) := by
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

lemma mixfree {Θ : ASeq} {X : Annals Θ} {us : List Addr} {l : Rows} (p : Compound.Target Θ)
    (e : Enumerates Θ us) (v : View X us l) (s : Sound l) (j : JoinOK X) (a : Compound.AllLive l)
    (h : (ends l).card = 2 * (1 + Compound.weight l)) : Atomic.StrongAt X 0 :=
  (Check.mixes ⟨p,e,v,s,Compound.images p j⟩ a 0).mpr h

lemma live_all {l : Rows} (h : ∀ x ∈ l, ∃ v, x = Cell.hit v) : Compound.AllLive l := by
  intro x m
  obtain ⟨v,rfl⟩ := h x m
  simp [Cell.val]

lemma parity {w z a b m : ℕ} (h : w = z) (n : z = 12) (p : a = 6) (q : b = 6)
    (c : w + 2 * m = a + m * b) : False := by
  subst h p q; omega

/-- Two Mix-free proofs whose cut has a Mix-free reduct by McKinley's reductions that is
not a result of G8b. The reduct has six links and every result of G8b has an odd number. -/
theorem mckinley_not_g8b : ∃ (X : Annals Γ) (Y : Annals Δ) (Z : Annals Ω),
    Atomic.StrongAt X 0 ∧ Atomic.StrongAt Y 0 ∧ Atomic.StrongAt Z 0 ∧
    Compound.Frame Γ Δ Ω port port (lit 0 true) ∧
    Reaches port port X Y Z ∧ ∀ f : Compound.Frame Γ Δ Ω port port (lit 0 true),
      ¬ Compound.Reduce f X Y Z := by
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
  have sZ : Sound result := (steps.good good).sound
  obtain ⟨Z,vZ,jZ⟩ := Compound.realize pZ.inc eZ fZ sZ
  have cX : (ends left).card = 6 := by rw [left,ends_side]; rfl
  have cY : (ends right).card = 6 := by rw [right,ends_side]; rfl
  have nX := (vX.card eX.1 left_sound).trans cX
  have nY := (vY.card eY.1 right_sound).trans cY
  have nZ := (vZ.card eZ.1 sZ).trans ends_result
  refine ⟨X,Y,Z,mixfree pX eX vX left_sound jX (live_all ?_) (by rw [cX,left,weight_side]),
    mixfree pY eY vY right_sound jY (live_all ?_) (by rw [cY,right,weight_side]),
    mixfree pZ eZ vZ sZ jZ (live_all ?_) (by rw [ends_result,weight_result]),
    frame,⟨zs,ws,_,_,_,_,_,eX,eY,vX,vY,left_sound,right_sound,d,steps,vZ⟩,?_⟩
  · simp only [left,side,List.forall_mem_cons]
    exact ⟨⟨_,rfl⟩,⟨_,rfl⟩,⟨_,rfl⟩,fun _ h => nomatch h⟩
  · simp only [right,side,List.forall_mem_cons]
    exact ⟨⟨_,rfl⟩,⟨_,rfl⟩,⟨_,rfl⟩,fun _ h => nomatch h⟩
  · simp only [result,List.forall_mem_cons]
    exact ⟨⟨_,rfl⟩,⟨_,rfl⟩,⟨_,rfl⟩,⟨_,rfl⟩,fun _ h => nomatch h⟩
  · rintro f (⟨k,⟨e,-⟩⟩|⟨k,⟨e,-⟩⟩)
    · exact parity (Nat.card_congr (e : (Atomic.compose _ k).W ≃ Z.W)) nZ nX nY
        (Atomic.compose_card (f.atom X Y) k)
    · exact parity (Nat.card_congr (e : (Atomic.compose _ k).W ≃ Z.W)) nZ nY nX
        (Atomic.compose_card (f.atom X Y).swap k)

end Smaller

end PWS.LKStar.McKinley
