import ProofsWithoutSyntax.LKStarG13NetSteps
import ProofsWithoutSyntax.LKStarUnitEFollow

/-!
# G13 I4: the strategy with ⊤ and ⊥ is finite

On a whole net the void cuts disappear first. Then a cut of maximal rank is reduced. A contraction
copies the kingdom of the negative tree, with its wires of ⊤, and a weakening deletes a subnet, with
its wires of ⊤.

`Act.ends`: every run is finite. `Act.stops_iff`: a run stops exactly at a net without cuts.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.G13.Net

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units PWS.LKStar.Units.Formula
open PWS.LKStar.Units.Structural.Perm (Val andVal)
open PWS.LKStar.Units.Structural.Compound (Cell Row live ctx split_exp)
open PWS.LKStar.Units.Structural.Wide (bag Raw both left right bag_append)
open PWS.LKStar.Units.Structural.G13.Dress (dress dress_dual dress_inj)
open PWS.LKStar.McKinley (join Within copy twice spread keep Clean some? number fresh put half isPos)
open PWS.LKStar.Hughes (terms_ext)

variable {ι κ : Type} {A B : Formula} {R S R' : Set ℕ} {N M : State ℕ} {l m : List (Val ι)}

/-! ## The notions of the strategy -/

/-- The smallest subnet around a set of wires. -/
def kingdom (l : List (Val ι)) (M : Multiset (Token ι)) : Set ι := McKinley.kingdom (l.map wearV) M

namespace Cut

/-- The rank of a cut counts the connectives of its formula. -/
def rank (c : Cut ι) : ℕ := LKStar.Image.rank (dress c.left.1)

/-- The tree over the positive formula: a positive literal, a conjunction or ⊥. -/
def pos (c : Cut ι) : Val ι := if isPos (dress c.left.1) then c.left else c.right

lemma wear_rank (c : Cut ι) : c.wear.rank = c.rank := rfl

lemma wear_pos (c : Cut ι) : c.wear.pos = wearV c.pos := by
  unfold pos McKinley.Cut.pos
  change (if isPos (dress c.left.1) = true then _ else _) = _
  split_ifs <;> rfl

lemma wear_toks (c : Cut ι) : c.wear.val.toks = c.val.toks := by rw [wear_val,toks_wear]

end Cut

/-- No cut of the region has a larger rank. -/
def Top (R : Set ℕ) (c : Cut ℕ) (cs : List (Cut ℕ)) : Prop :=
  ∀ d ∈ cs, Within R d.val.toks → d.rank ≤ c.rank

lemma top_wear {c : Cut ℕ} {cs : List (Cut ℕ)} :
    McKinley.Top R c.wear (cs.map Cut.wear) ↔ Top R c cs := by
  unfold McKinley.Top Top
  simp only [List.forall_mem_map,Cut.wear_toks,Cut.wear_rank]

/-- One step of the strategy in the region R. The last argument is the new region. -/
inductive Move (R : Set ℕ) : State ℕ → State ℕ → Set ℕ → Prop
  | order {cs ds v r M R'} (p : cs.Perm ds) : Move R ⟨ds,v,r⟩ M R' → Move R ⟨cs,v,r⟩ M R'
  | turn {x y cs v r M R'} (i : Within R (Cut.val ⟨x,y⟩).toks) :
      Move R ⟨⟨y,x⟩ :: cs,v,r⟩ M R' → Move R ⟨⟨x,y⟩ :: cs,v,r⟩ M R'
  | logical {a b c d cs v r} (i : Within R (Cut.val ⟨andVal a b,both c d⟩).toks)
      (t : Top R ⟨andVal a b,both c d⟩ cs) :
      Move R ⟨⟨andVal a b,both c d⟩ :: cs,v,r⟩ ⟨⟨a,c⟩ :: ⟨b,d⟩ :: cs,v,r⟩ R
  | yank {a x T cs v r}
      (i : Within R (Cut.val ⟨⟨lit a true,(Expansion.one x : Expansion ℕ)⟩,⟨lit a false,T⟩⟩).toks)
      (t : Top R ⟨⟨lit a true,(Expansion.one x : Expansion ℕ)⟩,⟨lit a false,T⟩⟩ cs) :
      Move R ⟨⟨⟨lit a true,(Expansion.one x : Expansion ℕ)⟩,⟨lit a false,T⟩⟩ :: cs,v,r⟩
        (State.sub (put x true T) ⟨cs,v,r⟩) R
  /-- The kingdom of the negative tree is copied. -/
  | contraction {C : Formula} (p : Positive C) (c : Contractible C) (s₁ s₂ : Tree ℕ C) (t : Val ℕ)
      (S : Set ℕ) {cs v r} (eS : S = kingdom (State.vals ⟨⟨⟨C,contract c s₁ s₂⟩,t⟩ :: cs,v,r⟩) t.toks)
      (i : Within R (Cut.val ⟨⟨C,contract c s₁ s₂⟩,t⟩).toks) (top : Top R ⟨⟨C,contract c s₁ s₂⟩,t⟩ cs)
      (k : ∀ u ∈ supp C s₁ + supp C s₂, u.1 ∉ S)
      (free : ∀ d ∈ cs, Within R d.val.toks → d.rank = Cut.rank ⟨⟨C,contract c s₁ s₂⟩,t⟩ →
        ∀ u ∈ d.pos.toks, u.1 ∉ S) :
      Move R ⟨⟨⟨C,contract c s₁ s₂⟩,t⟩ :: cs,v,r⟩ (State.split ⟨cs,v,r⟩ S s₁ s₂ t) (half R)
  | weak₁ (a b c : Val ℕ) (D : Formula) (S : Set ℕ) {cs v r}
      (i : Within R (Cut.val ⟨andVal a b,left c D⟩).toks) (top : Top R ⟨andVal a b,left c D⟩ cs)
      (V : Subnet S (State.vals ⟨⟨andVal a b,left c D⟩ :: cs,v,r⟩)) (h : Within S b.toks)
      (k : ∀ u ∈ a.toks + c.toks, u.1 ∉ S) (n : ∀ P, Tens (State.vals ⟨cs,v,r⟩) P → Clean S P) :
      Move R ⟨⟨andVal a b,left c D⟩ :: cs,v,r⟩ ((State.prune S ⟨cs,v,r⟩).cons ⟨a,c⟩) R
  | weak₂ (a b d : Val ℕ) (C : Formula) (S : Set ℕ) {cs v r}
      (i : Within R (Cut.val ⟨andVal a b,right C d⟩).toks) (top : Top R ⟨andVal a b,right C d⟩ cs)
      (V : Subnet S (State.vals ⟨⟨andVal a b,right C d⟩ :: cs,v,r⟩)) (h : Within S a.toks)
      (k : ∀ u ∈ b.toks + d.toks, u.1 ∉ S) (n : ∀ P, Tens (State.vals ⟨cs,v,r⟩) P → Clean S P) :
      Move R ⟨⟨andVal a b,right C d⟩ :: cs,v,r⟩ ((State.prune S ⟨cs,v,r⟩).cons ⟨b,d⟩) R

/-! ## Kingdoms -/

lemma kingdom_congr {l m : List (LKStar.Perm.Val ι)} (h : ∀ P, McKinley.Tens l P ↔ McKinley.Tens m P)
    (M : Multiset (Token ι)) : McKinley.kingdom l M = McKinley.kingdom m M := by
  unfold McKinley.kingdom
  simp only [McKinley.subnet_congr h]

lemma kingdom_dress (N : State ι) (E : Multiset ι) (M : Multiset (Token ι)) :
    McKinley.kingdom (N.over E).vals M = kingdom N.vals M :=
  kingdom_congr (fun _ => State.tens_over) M

lemma kingdom_dress' (N : State ι) (M : Multiset (Token ι)) :
    McKinley.kingdom N.dress.vals M = kingdom N.vals M := kingdom_dress N _ M

lemma subnet_over {N : State ι} {E : Multiset ι} {S : Set ι} :
    McKinley.Subnet S (N.over E).vals ↔ Subnet S N.vals :=
  McKinley.subnet_congr fun _ => State.tens_over

lemma subnet_dress {N : State ι} {S : Set ι} : McKinley.Subnet S N.dress.vals ↔ Subnet S N.vals :=
  subnet_over

lemma kingdom_subnet (l : List (Val ι)) (M : Multiset (Token ι)) : Subnet (kingdom l M) l :=
  McKinley.kingdom_subnet M

lemma within_kingdom (l : List (Val ι)) (M : Multiset (Token ι)) : Within (kingdom l M) M :=
  McKinley.within_kingdom M

/-! ## The strategy uses the reductions -/

theorem Move.steps (h : Move R N M R') : Relation.TransGen Step N M := by
  induction h with
  | order p _ ih => exact .head (.order p) ih
  | turn _ _ ih => exact .head .turn ih
  | logical => exact .single .logical
  | yank => exact .single .yank
  | contraction p c s₁ s₂ t S eS _ _ k _ =>
    exact .single (.contraction p c s₁ s₂ t S (eS ▸ within_kingdom _ _) k (eS ▸ kingdom_subnet _ _))
  | weak₁ a b c D S _ _ _ h k n => exact .single (.weak₁ a b c D S h k n)
  | weak₂ a b d C S _ _ _ h k n => exact .single (.weak₂ a b d C S h k n)

theorem Move.good (h : Move R N M R') (g : N.Good) : M.Good := Steps.good h.steps.to_reflTransGen g

/-- **Every step of the strategy is a step of the strategy without constants.** -/
theorem Move.simulates (h : Move R N M R') (g : N.Good) : McKinley.Move R N.dress M.dress R' := by
  induction h with
  | @order cs ds v r M R' p h ih =>
    have e : crown (State.vals ⟨cs,v,r⟩) = crown (State.vals ⟨ds,v,r⟩) :=
      crown_perm ((p.map _).append_right _)
    have ih := ih ((Step.order p).good g)
    rw [← State.over_crown,← e] at ih
    rw [← State.over_crown]
    exact .order (p.map _) ih
  | @turn x y cs v r M R' i h ih =>
    obtain ⟨E,p,q⟩ := dress_turn x y ⟨cs,v,r⟩
    have ih := ih (Step.turn.good g)
    refine (iff_of_eq (congrArg (McKinley.Move R · _ _) p)).mpr (.turn ?_ ?_)
    · have := Cut.wear_toks ⟨x,y⟩
      change (McKinley.Cut.val ⟨wearV x,wearV y⟩).toks = _ at this
      rw [this]; exact i
    · exact (iff_of_eq (congrArg (McKinley.Move R · _ _) q)).mp ih
  | @logical a b c d cs v r i t =>
    obtain ⟨E,p,q⟩ := dress_logical a b c d ⟨cs,v,r⟩
    have w := wear_and a b (both c d)
    refine (iff_of_eq (congrArg₂ (McKinley.Move R · · _) p q)).mpr (.logical ?_ ?_)
    · have := Cut.wear_toks ⟨andVal a b,both c d⟩
      rw [w] at this
      exact this ▸ i
    · have := top_wear.mpr t
      rw [w] at this
      exact this
  | @yank a x T cs v r i t =>
    obtain ⟨p,q⟩ := dress_yank (a:=a) (T:=T) (R:=⟨cs,v,r⟩) (yank_apart (R:=⟨cs,v,r⟩) g)
    refine (iff_of_eq (congrArg₂ (McKinley.Move R · · _) p q)).mpr (.yank ?_ ?_)
    · have := Cut.wear_toks ⟨⟨lit a true,(Expansion.one x : Expansion ℕ)⟩,⟨lit a false,T⟩⟩
      exact this ▸ i
    · exact top_wear.mpr t
  | @contraction C p c s₁ s₂ t S cs v r eS i top k free =>
    obtain ⟨E,c',a,b⟩ := dress_split (S:=S) p c s₁ s₂ t ⟨cs,v,r⟩
    have w : Within S t.toks := eS ▸ within_kingdom _ _
    have cut : Cut.wear ⟨⟨C,contract c s₁ s₂⟩,t⟩ =
        (⟨⟨dress C,LKStar.contract c' (wear C s₁) (wear C s₂)⟩,wearV t⟩ : McKinley.Cut ℕ) := by
      have := congrArg McKinley.State.cuts a
      exact (List.cons.inj this).1
    refine (iff_of_eq (congrArg₂ (McKinley.Move R · · _) a (b w k))).mpr ?_
    refine .contraction (positive_dress p) c' (wear C s₁) (wear C s₂) (wearV t) S ?_ ?_ ?_
      (fun u m => k u (supp_split s₁ s₂ ▸ m)) ?_
    · have q := kingdom_dress' (State.cons ⟨⟨C,contract c s₁ s₂⟩,t⟩ ⟨cs,v,r⟩) t.toks
      rw [a] at q
      rw [toks_wear]
      exact eS.trans q.symm
    · have := Cut.wear_toks ⟨⟨C,contract c s₁ s₂⟩,t⟩
      rw [cut] at this
      exact this ▸ i
    · have := top_wear.mpr top
      rw [cut] at this
      exact this
    · intro d m w' e u n
      obtain ⟨d,md,rfl⟩ := List.mem_map.mp m
      rw [Cut.wear_pos,toks_wear] at n
      exact free d md (by rwa [Cut.wear_toks] at w') e u n
  | @weak₁ a b c D S cs v r i t V h k n =>
    obtain ⟨E,p,q⟩ := dress_weak₁ (S:=S) a b c D ⟨cs,v,r⟩
    have w := wear_and a b (left c D)
    refine (iff_of_eq (congrArg₂ (McKinley.Move R · · _) p (q h k n))).mpr ?_
    refine .weak₁ (wearV a) (wearV b) (wearV c) (dress D) S ?_ ?_ ?_ (by rw [toks_wear]; exact h)
      (by rw [toks_wear,toks_wear]; exact k) fun P t => n P (State.tens_over.mp t)
    · have := Cut.wear_toks ⟨andVal a b,left c D⟩
      rw [w] at this
      exact this ▸ i
    · have := top_wear.mpr t
      rw [w] at this
      exact this
    · have := subnet_dress.mpr V
      exact (iff_of_eq (congrArg (fun N => McKinley.Subnet S (McKinley.State.vals N)) p)).mp this
  | @weak₂ a b c D S cs v r i t V h k n =>
    obtain ⟨E,p,q⟩ := dress_weak₂ (S:=S) a b c D ⟨cs,v,r⟩
    have w := wear_and a b (right D c)
    refine (iff_of_eq (congrArg₂ (McKinley.Move R · · _) p (q h k n))).mpr ?_
    refine .weak₂ (wearV a) (wearV b) (wearV c) (dress D) S ?_ ?_ ?_ (by rw [toks_wear]; exact h)
      (by rw [toks_wear,toks_wear]; exact k) fun P t => n P (State.tens_over.mp t)
    · have := Cut.wear_toks ⟨andVal a b,right D c⟩
      rw [w] at this
      exact this ▸ i
    · have := top_wear.mpr t
      rw [w] at this
      exact this
    · have := subnet_dress.mpr V
      exact (iff_of_eq (congrArg (fun N => McKinley.Subnet S (McKinley.State.vals N)) p)).mp this

theorem Move.region (h : Move R N M R') (g : N.Good) (V : Subnet R N.vals) : Subnet R' M.vals :=
  subnet_dress.mp ((h.simulates g).region (subnet_dress.mpr V))

/-- One step down, on good nets. -/
def Runs (b a : State ℕ × Set ℕ) : Prop := Move a.2 a.1 b.1 b.2

/-- **The strategy is finite in every region.** -/
theorem terminates (g : N.Good) (V : Subnet R N.vals) : Acc Runs (N,R) := by
  have a := McKinley.terminates (State.good_dress.mpr g) (subnet_dress.mpr V)
  suffices ∀ p : McKinley.State ℕ × Set ℕ, Acc McKinley.Runs p →
      ∀ N R, (State.dress N,R) = p → N.Good → Acc Runs (N,R) from this _ a N R rfl g
  intro p a
  induction a with
  | intro p _ ih =>
    rintro N R rfl g
    exact ⟨_,fun ⟨M,R'⟩ h => ih (M.dress,R') (Move.simulates h g) M R' rfl (Move.good h g)⟩

/-! ## Reading a cut from its form without constants -/

lemma perm_map {α β : Type} (f : α → β) {l : List α} {m : List β} (h : (l.map f).Perm m) :
    ∃ k, l.Perm k ∧ m = k.map f := by
  generalize e : l.map f = n at h
  induction h generalizing l with
  | nil => exact ⟨l,.refl _,e.symm⟩
  | cons x _ ih =>
    obtain ⟨a,l,rfl,rfl,rfl⟩ := List.map_eq_cons_iff.mp e
    obtain ⟨k,p,rfl⟩ := ih rfl
    exact ⟨a :: k,p.cons a,rfl⟩
  | swap x y n =>
    obtain ⟨a,l',rfl,rfl,e'⟩ := List.map_eq_cons_iff.mp e
    obtain ⟨b,l'',rfl,rfl,rfl⟩ := List.map_eq_cons_iff.mp e'
    exact ⟨b :: a :: l'',.swap b a l'',rfl⟩
  | trans _ _ ih ik =>
    obtain ⟨k,p,rfl⟩ := ih e
    obtain ⟨k',p',rfl⟩ := ik rfl
    exact ⟨k',p.trans p',rfl⟩

section Read
variable {v : Val ι}

lemma read_pos {a : ℕ} {t : Expansion ι} (h : wearV v = ⟨.lit a true,t⟩) :
    ∃ b, a = b + 1 ∧ v = ⟨lit b true,t⟩ := by
  obtain ⟨A,s⟩ := v
  cases A with
  | top => cases (Sigma.mk.inj h).1
  | bot => exact nomatch s
  | lit b r => cases h; exact ⟨b,rfl,rfl⟩
  | conj => cases (Sigma.mk.inj h).1
  | disj => cases (Sigma.mk.inj h).1

lemma read_neg {a : ℕ} {t : Expansion ι} (h : wearV v = ⟨.lit (a + 1) false,t⟩) :
    v = ⟨lit a false,t⟩ := by
  obtain ⟨A,s⟩ := v
  cases A with
  | top => cases (Sigma.mk.inj h).1
  | bot => exact nomatch s
  | lit b r => cases h; rfl
  | conj => cases (Sigma.mk.inj h).1
  | disj => cases (Sigma.mk.inj h).1

lemma read_and {a b : LKStar.Perm.Val ι} (h : wearV v = LKStar.Perm.andVal a b) :
    ∃ a' b', v = andVal a' b' ∧ wearV a' = a ∧ wearV b' = b := by
  obtain ⟨A,s⟩ := v
  obtain ⟨C,c⟩ := a
  obtain ⟨D,d⟩ := b
  cases A with
  | top => cases (Sigma.mk.inj h).1
  | bot => exact nomatch s
  | lit b r => cases (Sigma.mk.inj h).1
  | disj => cases (Sigma.mk.inj h).1
  | conj A B =>
    obtain ⟨e₁,e₂⟩ := LKStar.Formula.conj.inj (Sigma.mk.inj h).1
    subst e₁ e₂
    have e := congrArg Expansion.terms (eq_of_heq (Sigma.mk.inj h).2)
    obtain ⟨w,e₁,e₂⟩ := Multiset.map_eq_singleton.mp e
    obtain ⟨p,q⟩ := Prod.mk.inj e₂
    refine ⟨⟨A,w.1⟩,⟨B,w.2⟩,congrArg _ (terms_ext e₁),?_,?_⟩
    · exact congrArg (Sigma.mk (dress A)) p
    · exact congrArg (Sigma.mk (dress B)) q

lemma read_both {a b : LKStar.Perm.Val ι} (h : wearV v = LKStar.Image.both a b) :
    ∃ a' b', v = both a' b' ∧ wearV a' = a ∧ wearV b' = b := by
  obtain ⟨A,s⟩ := v
  obtain ⟨C,c⟩ := a
  obtain ⟨D,d⟩ := b
  cases A with
  | top => cases (Sigma.mk.inj h).1
  | bot => exact nomatch s
  | lit b r => cases (Sigma.mk.inj h).1
  | conj => cases (Sigma.mk.inj h).1
  | disj A B =>
    obtain ⟨e₁,e₂⟩ := LKStar.Formula.disj.inj (Sigma.mk.inj h).1
    subst e₁ e₂
    have e := eq_of_heq (Sigma.mk.inj h).2
    cases s with
    | left s => exact nomatch e
    | right s => exact nomatch e
    | both s t =>
      obtain ⟨p,q⟩ := OrTree.both.inj e
      exact ⟨⟨A,s⟩,⟨B,t⟩,rfl,congrArg (Sigma.mk (dress A)) p,congrArg (Sigma.mk (dress B)) q⟩

lemma read_left {c : LKStar.Perm.Val ι} {D : LKStar.Formula} (h : wearV v = LKStar.Image.left c D) :
    ∃ c' D', v = left c' D' ∧ wearV c' = c := by
  obtain ⟨A,s⟩ := v
  obtain ⟨C,c⟩ := c
  cases A with
  | top => cases (Sigma.mk.inj h).1
  | bot => exact nomatch s
  | lit b r => cases (Sigma.mk.inj h).1
  | conj => cases (Sigma.mk.inj h).1
  | disj A B =>
    obtain ⟨e₁,e₂⟩ := LKStar.Formula.disj.inj (Sigma.mk.inj h).1
    subst e₁ e₂
    have e := eq_of_heq (Sigma.mk.inj h).2
    cases s with
    | left s => exact ⟨⟨A,s⟩,B,rfl,congrArg (Sigma.mk (dress A)) (OrTree.left.inj e)⟩
    | right s => exact nomatch e
    | both s t => exact nomatch e

lemma read_right {d : LKStar.Perm.Val ι} {C : LKStar.Formula} (h : wearV v = LKStar.Image.right C d) :
    ∃ C' d', v = right C' d' ∧ wearV d' = d := by
  obtain ⟨A,s⟩ := v
  obtain ⟨D,d⟩ := d
  cases A with
  | top => cases (Sigma.mk.inj h).1
  | bot => exact nomatch s
  | lit b r => cases (Sigma.mk.inj h).1
  | conj => cases (Sigma.mk.inj h).1
  | disj A B =>
    obtain ⟨e₁,e₂⟩ := LKStar.Formula.disj.inj (Sigma.mk.inj h).1
    subst e₁ e₂
    have e := eq_of_heq (Sigma.mk.inj h).2
    cases s with
    | right s => exact ⟨A,⟨B,s⟩,rfl,congrArg (Sigma.mk (dress B)) (OrTree.right.inj e)⟩
    | left s => exact nomatch e
    | both s t => exact nomatch e

lemma read_sum {C : LKStar.Formula} (p : McKinley.Positive C) (c : LKStar.Contractible C)
    {s₁ s₂ : LKStar.Tree ι C} (h : wearV v = ⟨C,LKStar.contract c s₁ s₂⟩) :
    ∃ (C' : Formula) (_ : Positive C') (c' : Contractible C') (t₁ t₂ : Tree ι C'),
      v = ⟨C',contract c' t₁ t₂⟩ ∧ wearV ⟨C',t₁⟩ = ⟨C,s₁⟩ ∧ wearV ⟨C',t₂⟩ = ⟨C,s₂⟩ := by
  obtain ⟨A,s⟩ := v
  have e₀ : dress A = C := (Sigma.mk.inj h).1
  subst e₀
  have e := eq_of_heq (Sigma.mk.inj h).2
  cases A with
  | top => cases p
  | bot => exact nomatch s
  | disj => cases p
  | lit a b =>
    cases p
    cases c
    exact ⟨_,.atom,.atom,s₁,s₂,congrArg _ e,rfl,rfl⟩
  | conj A B =>
    cases c
    have e : Expansion.map id (Expansion.plus (s₁ : Expansion (LKStar.Tree ι (dress A) × LKStar.Tree ι (dress B))) s₂) =
        Expansion.map (fun w : Tree ι A × Tree ι B => (wear A w.1,wear B w.2)) s :=
      (terms_ext (Multiset.map_id _)).trans e.symm
    obtain ⟨r₁,r₂,q,a,b⟩ := split_exp _ _ _ _ _ e
    have a := (terms_ext (Multiset.map_id _) : Expansion.map id s₁ = s₁).symm.trans a
    have b := (terms_ext (Multiset.map_id _) : Expansion.map id s₂ = s₂).symm.trans b
    exact ⟨_,.tensor,.tensor,r₁,r₂,congrArg _ q,congrArg (Sigma.mk (dress (conj A B))) a.symm,
      congrArg (Sigma.mk (dress (conj A B))) b.symm⟩

end Read

/-! ## A step is possible -/

/-- **A step without constants comes from a step with constants.** -/
theorem lift {X M' : McKinley.State ℕ} (h : McKinley.Move R X M' R') :
    ∀ (N : State ℕ) (E : Multiset ℕ), X = N.over E → ∃ M R'', Move R N M R'' := by
  -- the notions of the strategy for the first cut
  have inside {c : Cut ℕ} {x : McKinley.Cut ℕ} (e : c.wear = x) (i : Within R x.val.toks) :
      Within R c.val.toks := by rw [← Cut.wear_toks,e]; exact i
  have big {c : Cut ℕ} {x : McKinley.Cut ℕ} {cs} (e : c.wear = x)
      (t : McKinley.Top R x (cs.map Cut.wear)) : Top R c cs := top_wear.mp (e ▸ t)
  induction h with
  | @order cs ds r M R' p h ih =>
    rintro ⟨cs',v,r'⟩ E e
    obtain ⟨e₁,e₂⟩ := McKinley.State.mk.inj e
    obtain ⟨ds',q,rfl⟩ := perm_map Cut.wear (e₁ ▸ p)
    obtain ⟨M,R'',k⟩ := ih ⟨ds',v,r'⟩ E (congrArg _ e₂)
    exact ⟨M,R'',.order q k⟩
  | @turn x y cs r M R' i h ih =>
    rintro ⟨cs',v,r'⟩ E e
    obtain ⟨e₁,e₂⟩ := McKinley.State.mk.inj e
    obtain ⟨⟨a,b⟩,ds,rfl,e₃,e₄⟩ := List.map_eq_cons_iff.mp e₁.symm
    obtain ⟨e₅,e₆⟩ := McKinley.Cut.mk.inj e₃
    obtain ⟨M,R'',k⟩ := ih ⟨⟨b,a⟩ :: ds,v,r'⟩ E
      (congrArg₂ McKinley.State.mk (congrArg₂ List.cons (congrArg₂ McKinley.Cut.mk e₆.symm e₅.symm) e₄.symm) e₂)
    exact ⟨M,R'',.turn (inside e₃ i) k⟩
  | @logical a b c d cs r i t =>
    rintro ⟨cs',v,r'⟩ E e
    obtain ⟨e₁,e₂⟩ := McKinley.State.mk.inj e
    obtain ⟨⟨x,y⟩,ds,rfl,e₃,rfl⟩ := List.map_eq_cons_iff.mp e₁.symm
    obtain ⟨e₅,e₆⟩ := McKinley.Cut.mk.inj e₃
    obtain ⟨a',b',rfl,-,-⟩ := read_and e₅
    obtain ⟨c',d',rfl,-,-⟩ := read_both e₆
    exact ⟨_,_,.logical (inside e₃ i) (big e₃ t)⟩
  | @yank a x T cs r i t =>
    rintro ⟨cs',v,r'⟩ E e
    obtain ⟨e₁,e₂⟩ := McKinley.State.mk.inj e
    obtain ⟨⟨u,w⟩,ds,rfl,e₃,rfl⟩ := List.map_eq_cons_iff.mp e₁.symm
    obtain ⟨e₅,e₆⟩ := McKinley.Cut.mk.inj e₃
    obtain ⟨b,rfl,rfl⟩ := read_pos e₅
    obtain rfl := read_neg e₆
    exact ⟨_,_,.yank (inside e₃ i) (big e₃ t)⟩
  | @contraction C p c s₁ s₂ t S cs r eS i top k free =>
    rintro ⟨cs',v,r'⟩ E e
    have e' := e
    obtain ⟨e₁,e₂⟩ := McKinley.State.mk.inj e
    obtain ⟨⟨u,w⟩,ds,rfl,e₃,rfl⟩ := List.map_eq_cons_iff.mp e₁.symm
    obtain ⟨e₅,e₆⟩ := McKinley.Cut.mk.inj e₃
    obtain ⟨C',p',c',t₁,t₂,rfl,h₁,h₂⟩ := read_sum p c e₅
    obtain rfl : wearV w = t := e₆
    have tk : (wearV w).toks = w.toks := toks_wear w
    refine ⟨_,_,.contraction p' c' t₁ t₂ w S ?_ (inside e₃ i) (big e₃ top) ?_ ?_⟩
    · refine eS.trans ?_
      rw [e',kingdom_dress,tk]
    · intro z m
      refine k z ?_
      have a : McKinley.supp C s₁ = supp C' t₁ := by
        have := congrArg LKStar.Perm.Val.toks h₁
        rw [toks_wear] at this
        exact this.symm
      have b : McKinley.supp C s₂ = supp C' t₂ := by
        have := congrArg LKStar.Perm.Val.toks h₂
        rw [toks_wear] at this
        exact this.symm
      rw [a,b]; exact m
    · intro d m w' q z n
      refine free d.wear (List.mem_map_of_mem m) (by rw [Cut.wear_toks]; exact w') ?_ z
        (by rw [Cut.wear_pos,toks_wear]; exact n)
      refine q.trans ?_
      exact congrArg LKStar.Image.rank (Sigma.mk.inj e₅).1
  | @weak₁ a b c D S cs r i t V h k n =>
    rintro ⟨cs',v,r'⟩ E e
    have e' := e
    obtain ⟨e₁,e₂⟩ := McKinley.State.mk.inj e
    obtain ⟨⟨x,y⟩,ds,rfl,e₃,rfl⟩ := List.map_eq_cons_iff.mp e₁.symm
    obtain ⟨e₅,e₆⟩ := McKinley.Cut.mk.inj e₃
    obtain ⟨a',b',rfl,rfl,rfl⟩ := read_and e₅
    obtain ⟨c',D',rfl,rfl⟩ := read_left e₆
    simp only [toks_wear] at h k
    refine ⟨_,_,.weak₁ a' b' c' D' S (inside e₃ i) (big e₃ t) ?_ h k fun P q => n P ?_⟩
    · rw [e'] at V; exact subnet_over.mp V
    · rw [e₂]; exact State.tens_over (N:=⟨ds,v,r'⟩).mpr q
  | @weak₂ a b c D S cs r i t V h k n =>
    rintro ⟨cs',v,r'⟩ E e
    have e' := e
    obtain ⟨e₁,e₂⟩ := McKinley.State.mk.inj e
    obtain ⟨⟨x,y⟩,ds,rfl,e₃,rfl⟩ := List.map_eq_cons_iff.mp e₁.symm
    obtain ⟨e₅,e₆⟩ := McKinley.Cut.mk.inj e₃
    obtain ⟨a',b',rfl,rfl,rfl⟩ := read_and e₅
    obtain ⟨D',c',rfl,rfl⟩ := read_right e₆
    simp only [toks_wear] at h k
    refine ⟨_,_,.weak₂ a' b' c' D' S (inside e₃ i) (big e₃ t) ?_ h k fun P q => n P ?_⟩
    · rw [e'] at V; exact subnet_over.mp V
    · rw [e₂]; exact State.tens_over (N:=⟨ds,v,r'⟩).mpr q

/-- **A region with a cut has a step.** -/
theorem progress (g : N.Good) (V : Subnet R N.vals) (e : ∃ c ∈ N.cuts, Within R c.val.toks) :
    ∃ M R', Move R N M R' := by
  obtain ⟨c,m,w⟩ := e
  obtain ⟨M,R',h⟩ := McKinley.progress (State.good_dress.mpr g) (subnet_dress.mpr V)
    ⟨c.wear,List.mem_map_of_mem m,by rw [Cut.wear_toks]; exact w⟩
  exact lift h N _ rfl

lemma Move.cut (h : Move R N M R') (g : N.Good) : ∃ c ∈ N.cuts, Within R c.val.toks := by
  obtain ⟨c,m,w⟩ := (h.simulates g).cut
  obtain ⟨d,m',rfl⟩ := List.mem_map.mp m
  exact ⟨d,m',by rwa [Cut.wear_toks] at w⟩

/-- **The strategy stops exactly if the region contains no cut.** -/
theorem stops_iff (g : N.Good) (V : Subnet R N.vals) :
    (¬ ∃ M R', Move R N M R') ↔ ∀ c ∈ N.cuts, ¬ Within R c.val.toks :=
  ⟨fun h c m w => h (progress g V ⟨c,m,w⟩),fun h ⟨_,_,k⟩ => by
    obtain ⟨c,m,w⟩ := k.cut g
    exact h c m w⟩

/-! ## The strategy on whole nets -/

lemma subnet_all (l : List (Val ι)) : Subnet Set.univ l := McKinley.subnet_all fun _ _ => trivial

lemma Move.univ (h : Move Set.univ N M R') : R' = Set.univ := by
  generalize e : (Set.univ : Set ℕ) = R at h
  induction h with
  | order _ _ ih | turn _ _ ih => exact ih
  | contraction => rw [← e]; rfl
  | _ => rfl

/-- One step of the strategy on a whole net. The void cuts disappear first. -/
inductive Act : State ℕ → State ℕ → Prop
  | void (S : Set ℕ) {N : State ℕ} (ne : live N.voids ≠ []) (w : ∀ t ∈ live N.voids, Within S t.toks)
      (n : ∀ P, Tens N.vals P → Clean S P) (k : ∃ u ∈ bag N.vals, u.1 ∉ S) : Act N (N.prune S)
  | move {N M : State ℕ} {R' : Set ℕ} (e : live N.voids = []) (h : Move Set.univ N M R') : Act N M

/-- The void cuts can disappear without deleting everything. -/
def Anchored (N : State ℕ) : Prop := live N.voids = [] ∨ ∃ S : Set ℕ,
  (∀ t ∈ live N.voids, Within S t.toks) ∧ (∀ P, Tens N.vals P → Clean S P) ∧ ∃ u ∈ bag N.vals, u.1 ∉ S

theorem Act.steps (h : Act N M) : Relation.TransGen Step N M := by
  cases h with
  | void S ne w n k => exact .single (.void S ne w n k)
  | move _ h => exact h.steps

theorem Act.good (h : Act N M) (g : N.Good) : M.Good := Steps.good h.steps.to_reflTransGen g

lemma cells_none {f : Val ι → Option (Val κ)} {r : Row ι} (h : ∀ v ∈ live r, f v = none) :
    live (r.map (cell f)) = [] := by
  rw [live_cell]
  exact List.filterMap_eq_nil_iff.mpr h

lemma cells_empty {f : Val ι → Option (Val κ)} {r : Row ι} (h : live r = []) :
    live (r.map (cell f)) = [] := cells_none fun v m => by rw [h] at m; cases m

lemma Move.voids (h : Move R N M R') (e : live N.voids = []) : live M.voids = [] := by
  induction h with
  | order _ _ ih | turn _ _ ih => exact ih e
  | logical => exact e
  | yank => exact cells_empty e
  | contraction => exact cells_empty (cells_empty e)
  | weak₁ | weak₂ => exact cells_empty e

/-- After the first step no void cut is left. -/
theorem Act.voids (h : Act N M) : live M.voids = [] := by
  cases h with
  | move e h => exact h.voids e
  | void S ne w n k =>
    refine cells_none fun v m => (pruneV_none fun P a => n P ?_).mpr (w v m)
    refine ⟨wearV v,List.mem_map_of_mem (List.mem_append_right _ ?_),a⟩
    rw [Compound.live_app]
    exact List.mem_append_left _ m

/-- **Every run of the strategy is finite.** -/
theorem Act.ends (g : N.Good) : Acc (fun b a => Act a b) N := by
  have late : ∀ p : State ℕ × Set ℕ, Acc Runs p → p.2 = Set.univ → live p.1.voids = [] →
      Acc (fun b a => Act a b) p.1 := by
    intro p a
    induction a with
    | intro p _ ih =>
      intro u e
      refine ⟨_,fun M h => ?_⟩
      cases h with
      | void S ne => exact (ne e).elim
      | @move _ _ R' _ h => exact ih (M,R') (by rw [← u] at h; exact h) h.univ (h.voids e)
  have done {M : State ℕ} (g : M.Good) (e : live M.voids = []) : Acc (fun b a => Act a b) M :=
    late (M,Set.univ) (terminates g (subnet_all _)) rfl e
  exact ⟨_,fun M h => done (h.good g) h.voids⟩

/-- **A run stops exactly at a net without cuts.** -/
theorem Act.stops_iff (g : N.Good) (a : Anchored N) :
    (¬ ∃ M, Act N M) ↔ N.cuts = [] ∧ live N.voids = [] := by
  constructor
  · intro h
    have e : live N.voids = [] := by
      by_contra ne
      obtain ⟨S,w,n,k⟩ := a.resolve_left ne
      exact h ⟨_,.void S ne w n k⟩
    refine ⟨?_,e⟩
    by_contra ne
    obtain ⟨c,m⟩ := List.exists_mem_of_ne_nil _ ne
    obtain ⟨M,R',k⟩ := progress g (subnet_all _) ⟨c,m,fun _ _ => trivial⟩
    exact h ⟨M,.move e k⟩
  · rintro ⟨e,v⟩ ⟨M,h⟩
    cases h with
    | void S ne => exact ne v
    | move _ h =>
      obtain ⟨c,m,-⟩ := h.cut g
      rw [e] at m; cases m

end PWS.LKStar.Units.Structural.G13.Net
