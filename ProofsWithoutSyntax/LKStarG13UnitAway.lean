import ProofsWithoutSyntax.LKStarUnitDMCanon
import ProofsWithoutSyntax.LKStarUnitDWAnnals
import ProofsWithoutSyntax.LKStarMCanon

/-! # G13 A1: literals for the constants

`away b p` replaces ⊤ and ⊥ by literals of two new variables. An address `z` becomes `z` with a last
digit 0. A truth axiom becomes an axiom whose other end belongs to one extra root `b`, with last
digit 1. Binary rules contract the two copies of this root. The drawing at the other roots is
unchanged and the extra root puts no condition on the surviving wires, so equal proofs stay equal
(`away_hub`). -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.G13.Away

open PWS.LKStar.Units PWS.LKStar.Units.Structural PWS.LKStar.Units.Formula
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Incomp)
open PWS.LKStar.Units.Structural.Weak (WPT Drawing endsAt)
open PWS.LKStar.Graph

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [pol : Policy]

variable {ι α : Type} {Γ : ASeq} {A B : Formula} {x y z b : Addr} {p q : WPT} {a a' c : α}
  {N M : Addr → Option α}

/-! ## Formulas -/

/-- The variables 0 and 1 stand for the constants. -/
def tr : Formula → LKStar.Formula
  | .top => .lit 0 false
  | .bot => .lit 1 false
  | .lit n s => .lit (n+2) s
  | .conj A B => .conj (tr A) (tr B)
  | .disj A B => .disj (tr A) (tr B)

lemma tr_inj : Function.Injective tr := by
  intro A
  induction A with
  | top | bot | lit => intro B h; cases B <;> simp_all [tr]
  | conj _ _ i j | disj _ _ i j =>
    intro B h
    cases B <;> simp only [tr,LKStar.Formula.conj.injEq,LKStar.Formula.disj.injEq,reduceCtorEq] at h
    rw [i h.1,j h.2]

lemma tr_contractible (wid : pol.wide = true) (A : Formula) :
    LKStar.Perm.contractible (tr A) = Perm.contractible A := by
  cases A <;> simp [tr,LKStar.Perm.contractible,Perm.contractible,wid]

def trR : Perm.URule → LKStar.Perm.URule
  | .or₀ B => .or₀ (tr B)
  | .or₁ A => .or₁ (tr A)
  | .or₂ => .or₂
  | .ctr => .ctr

@[simp] lemma trR_digits (r : Perm.URule) : (trR r).digits = r.digits := by cases r <;> rfl

/-- The formula graphs agree up to labels. -/
lemma leaves (A : Formula) : ∃ e : (toFm A).toGraph.V ≃ (LKStar.toFm (tr A)).toGraph.V,
    (∀ u v, (LKStar.toFm (tr A)).toGraph.G.Adj (e u) (e v) ↔ (toFm A).toGraph.G.Adj u v) ∧
      ∀ u, LKStar.fmPath (tr A) (e u) = fmPath A u := by
  have one {G H : SimpleGraph Unit} (u v : Unit) : G.Adj u v ↔ H.Adj u v :=
    iff_of_false (fun h => h.ne rfl) (fun h => h.ne rfl)
  induction A with
  | top | bot => exact ⟨Equiv.refl _,one,fun _ => rfl⟩
  | lit n s => cases s <;> exact ⟨Equiv.refl _,one,fun _ => rfl⟩
  | conj A B i j =>
    obtain ⟨e,a,c⟩ := i
    obtain ⟨f,b,d⟩ := j
    refine ⟨Equiv.sumCongr e f,?_,?_⟩
    · rintro (u | u) (v | v)
      · exact a u v
      · exact Iff.rfl
      · exact Iff.rfl
      · exact b u v
    · rintro (u | u)
      · exact congrArg _ (c u)
      · exact congrArg _ (d u)
  | disj A B i j =>
    obtain ⟨e,a,c⟩ := i
    obtain ⟨f,b,d⟩ := j
    refine ⟨Equiv.sumCongr e f,?_,?_⟩
    · rintro (u | u) (v | v)
      · exact a u v
      · exact Iff.rfl
      · exact Iff.rfl
      · exact b u v
    · rintro (u | u)
      · exact congrArg _ (c u)
      · exact congrArg _ (d u)

lemma skew_tr (A : Formula) (g : Graph ι) : LKStar.Weak.Skew (tr A) g ↔ Weak.Skew A g := by
  obtain ⟨e,a,c⟩ := leaves A
  constructor
  · intro h u v m w k
    obtain ⟨t,s,n,l,o⟩ := h (u := u) (a := e v) (by rw [c]; exact m) (e w) ((a _ _).mpr k)
    refine ⟨t,e.symm s,?_,l,fun o' => o ?_⟩
    · rw [← c,e.apply_symm_apply]; exact n
    · rw [← a,e.apply_symm_apply] at o'; exact o'
  · intro h u v m w k
    obtain ⟨t,s,n,l,o⟩ := h (u := u) (a := e.symm v) (by rw [← c,e.apply_symm_apply]; exact m)
      (e.symm w) ((a _ _).mp (by simpa using k))
    exact ⟨t,e s,by rw [c]; exact n,l,fun o' => o ((a _ _).mp (by simpa using o'))⟩

/-- A root with a literal puts no condition on a graph. -/
lemma skew_lit (n : ℕ) (s : Bool) (g : Graph ι) : LKStar.Weak.Skew (.lit n s) g := by
  intro u v m w k
  cases s <;> exact (k.ne rfl).elim

/-! ## Addresses -/

/-- The address belongs to the extra root. -/
def Side (b : Addr) : Prop := b.getLast? = some 1

lemma Side.cons (h : Side b) (d : ℕ) : Side (d :: b) := by
  cases b with
  | nil => cases h
  | cons e b => simpa [Side] using h

lemma Side.ne (h : Side b) (x : Addr) : b ≠ x ++ [0] := by rintro rfl; simp [Side] at h
lemma Side.ne' (h : Side b) (x : Addr) : x ++ [0] ≠ b := (h.ne x).symm
lemma Side.up (h : Side b) (d : ℕ) (x : Addr) : b ≠ d :: (x ++ [0]) := h.ne (d :: x)
lemma low_up (h : Side b) (d : ℕ) (x : Addr) : x ++ [0] ≠ d :: b := ((h.cons d).ne x).symm
lemma low_eq : x ++ [0] = y ++ [0] ↔ x = y := by simp
lemma low_cons {d : ℕ} : x ++ [0] = d :: (y ++ [0]) ↔ x = d :: y := low_eq (y := d :: y)

/-- Place `N` at the addresses with last digit 0 and `a` at `b`. -/
def spread (b : Addr) (a : α) (N : Addr → Option α) : Addr → Option α := fun z =>
  if z = b then some a else if z.getLast? = some 0 then N z.dropLast else none

@[simp] lemma spread_self : spread b a N b = some a := by simp [spread]
lemma spread_low (h : Side b) (x : Addr) : spread b a N (x ++ [0]) = N x := by
  simp [spread,h.ne' x]
lemma spread_up (h : Side b) (d : ℕ) (x : Addr) : spread b a N (d :: (x ++ [0])) = N (d :: x) :=
  spread_low h (d :: x)
lemma spread_none (h : z ≠ b) (k : ∀ x, z ≠ x ++ [0]) : spread b a N z = none := by
  have : z.getLast? ≠ some 0 := fun e => by
    obtain ⟨x,rfl⟩ := List.getLast?_eq_some_iff.mp e
    exact k x rfl
  simp [spread,h,this]

lemma eq_spread {F : Addr → Option α} (h : Side b) (s : F b = some a) (l : ∀ x, F (x ++ [0]) = N x)
    (o : ∀ z, z ≠ b → (∀ x, z ≠ x ++ [0]) → F z = none) : F = spread b a N := by
  funext z
  by_cases e : z = b
  · subst e; simp [s]
  by_cases k : ∃ x, z = x ++ [0]
  · obtain ⟨x,rfl⟩ := k; rw [l,spread_low h]
  · push Not at k; rw [o z e k,spread_none e k]

lemma un_spread (h : Side b) (r : Perm.URule) (v : Option α) :
    LKStar.Perm.unOp (trR r) (x ++ [0]) v (spread b a N) = spread b a (Perm.unOp r x v N) := by
  have side {z : Addr} (k : ∀ y, z ≠ y ++ [0]) : z ≠ x ++ [0] ∧
      z ∉ (trR r).digits.map (· :: (x ++ [0])) := by
    refine ⟨k x,fun m => ?_⟩
    obtain ⟨d,-,rfl⟩ := List.mem_map.mp m
    exact k (d :: x) rfl
  refine eq_spread h ?_ (fun z => ?_) fun z e k => ?_
  · obtain ⟨u,w⟩ := side h.ne
    simp only [LKStar.Perm.unOp,u,w,ite_false,spread_self]
  · have m : z ++ [0] ∈ (trR r).digits.map (· :: (x ++ [0])) ↔ z ∈ r.digits.map (· :: x) := by
      simp only [trR_digits,List.mem_map]
      exact exists_congr fun d => and_congr_right fun _ => by
        rw [eq_comm,low_cons,eq_comm]
    simp only [LKStar.Perm.unOp,Perm.unOp,low_eq,m,spread_low h]
  · obtain ⟨u,w⟩ := side k
    simp only [LKStar.Perm.unOp,u,w,ite_false,spread_none e k]

lemma mix_spread (h : Side b) :
    LKStar.Perm.unOp .ctr b (some c) (LKStar.Perm.mixOp (spread (2::b) a N) (spread (3::b) a' M)) =
      spread b c (Perm.mixOp N M) := by
  refine eq_spread h (by simp [LKStar.Perm.unOp]) (fun z => ?_) fun z e k => ?_
  · simp only [LKStar.Perm.unOp,h.ne' z,LKStar.Perm.URule.digits,List.map_cons,List.map_nil,
      List.mem_cons,low_up h 2 z,low_up h 3 z,List.not_mem_nil,or_self,ite_false,LKStar.Perm.mixOp,
      spread_low (h.cons 2),spread_low (h.cons 3),Perm.mixOp]
  · by_cases u : z = 2 :: b
    · simp [LKStar.Perm.unOp,u,LKStar.Perm.URule.digits]
    by_cases w : z = 3 :: b
    · simp [LKStar.Perm.unOp,w,LKStar.Perm.URule.digits]
    simp [LKStar.Perm.unOp,e,u,w,LKStar.Perm.URule.digits,LKStar.Perm.mixOp,spread_none u k,
      spread_none w k]

lemma and_spread (h : Side b) (v : Option α) :
    LKStar.Perm.unOp .ctr b (some c) (LKStar.Perm.andOp (x ++ [0]) v (spread (2::b) a N)
      (spread (3::b) a' M)) = spread b c (Perm.andOp x v N M) := by
  refine eq_spread h (by simp [LKStar.Perm.unOp]) (fun z => ?_) fun z e k => ?_
  · simp only [LKStar.Perm.unOp,h.ne' z,LKStar.Perm.URule.digits,List.map_cons,List.map_nil,
      List.mem_cons,low_up h 2 z,low_up h 3 z,List.not_mem_nil,or_self,ite_false,LKStar.Perm.andOp,
      spread_low (h.cons 2),spread_low (h.cons 3),Perm.andOp,low_eq,low_cons]
  · by_cases u : z = 2 :: b
    · simp [LKStar.Perm.unOp,u,LKStar.Perm.URule.digits]
    by_cases w : z = 3 :: b
    · simp [LKStar.Perm.unOp,w,LKStar.Perm.URule.digits]
    have k₀ : z ≠ 0 :: (x ++ [0]) := k (0 :: x)
    have k₁ : z ≠ 1 :: (x ++ [0]) := k (1 :: x)
    simp [LKStar.Perm.unOp,e,u,w,LKStar.Perm.URule.digits,LKStar.Perm.andOp,spread_none u k,
      spread_none w k,k x,k₀,k₁]

lemma andV_spread (h : Side b) (f : α → α → α) :
    LKStar.Perm.andV f (x ++ [0]) (spread (2::b) a N) (spread (3::b) a' M) = Perm.andV f x N M := by
  simp only [LKStar.Perm.andV,spread_up (h.cons 2),spread_up (h.cons 3),Perm.andV]
  cases N (0::x) <;> cases M (1::x) <;> rfl

/-! ## Proofs -/

/-- The translation. The extra root is `b`. -/
def away : Addr → WPT → LKStar.Weak.WPT
  | b, .one a => .ax (a ++ [0]) b 0
  | b, .ax x y n => .wk b (.lit 0 true) (.ax (x ++ [0]) (y ++ [0]) (n+2))
  | b, .un r x p => .un (trR r) (x ++ [0]) (away b p)
  | b, .wk x A p => .wk (x ++ [0]) (tr A) (away b p)
  | b, .and x p q => .un .ctr b (.and (x ++ [0]) (away (2::b) p) (away (3::b) q))
  | b, .mix p q => .un .ctr b (.mix (away (2::b) p) (away (3::b) q))

/-- The translated sequent. -/
def goal (b : Addr) (Γ : ASeq) : LKStar.Perm.ASeq := spread b (.lit 0 true) fun z => (Γ z).map tr

lemma seq_goal (wid : pol.wide = true) (h : Side b) (r : Perm.URule) :
    (trR r).seq (x ++ [0]) (goal b Γ) = (r.seq x Γ).map tr := by
  cases r with
  | or₀ | or₁ =>
    simp only [trR,LKStar.Perm.URule.seq,Perm.URule.seq,goal,spread_up h,Option.map_map]; rfl
  | or₂ =>
    simp only [trR,LKStar.Perm.URule.seq,Perm.URule.seq,goal,spread_up h]
    cases Γ (0::x) <;> cases Γ (1::x) <;> rfl
  | ctr =>
    simp only [trR,LKStar.Perm.URule.seq,Perm.URule.seq,goal,spread_up h]
    cases Γ (2::x) <;> cases Γ (3::x) <;> try rfl
    rename_i A B
    simp only [Option.map_some,tr_contractible wid,tr_inj.eq_iff]
    split_ifs <;> rfl

lemma map_op {β : Type} (f : α → β) (r : Perm.URule) (v : Option α) :
    (fun z => (Perm.unOp r x v N z).map f) = Perm.unOp r x (v.map f) fun z => (N z).map f :=
  funext fun z => Perm.map_unOp f r x v N z

lemma map_and {β : Type} (f : α → β) (v : Option α) :
    (fun z => (Perm.andOp x v N M z).map f) =
      Perm.andOp x (v.map f) (fun z => (N z).map f) fun z => (M z).map f := by
  funext z
  unfold Perm.andOp
  split_ifs <;> simp [Option.map_or]

lemma ctr_lit : LKStar.Perm.URule.ctr.seq b (fun z =>
    if z = 2::b ∨ z = 3::b then some (.lit 0 true) else none) = some (.lit 0 true) := by
  simp [LKStar.Perm.URule.seq,LKStar.Perm.contractible]

lemma side_of {F : LKStar.Perm.ASeq} (s : F (2::b) = some (.lit 0 true))
    (t : F (3::b) = some (.lit 0 true)) :
    LKStar.Perm.URule.ctr.seq b F = some (.lit 0 true) := by
  simp [LKStar.Perm.URule.seq,s,t,LKStar.Perm.contractible]

lemma mix_at_two :
    LKStar.Perm.mixOp (spread (2::b) a N) (spread (3::b) a' M) (2::b) = some a := by
  simp [LKStar.Perm.mixOp]

lemma mix_at_three (h : Side b) :
    LKStar.Perm.mixOp (spread (2::b) a N) (spread (3::b) a' M) (3::b) = some a' := by
  have : spread (2::b) a N (3::b) = none := spread_none (by simp) (h.cons 3).ne
  simp [LKStar.Perm.mixOp,this]

lemma and_at_two (h : Side b) (v : Option α) : LKStar.Perm.andOp (x ++ [0]) v
    (spread (2::b) a N) (spread (3::b) a' M) (2::b) = some a := by
  simp [LKStar.Perm.andOp,(h.cons 2).ne x,(h.cons 2).up 0 x,(h.cons 2).up 1 x,-List.cons.injEq]

lemma and_at_three (h : Side b) (v : Option α) : LKStar.Perm.andOp (x ++ [0]) v
    (spread (2::b) a N) (spread (3::b) a' M) (3::b) = some a' := by
  have : spread (2::b) a N (3::b) = none := spread_none (by simp) (h.cons 3).ne
  simp [LKStar.Perm.andOp,(h.cons 3).ne x,(h.cons 3).up 0 x,(h.cons 3).up 1 x,this,
    -List.cons.injEq]

theorem away_concl (wid : pol.wide = true) (p : WPT) : ∀ {b : Addr}, Side b →
    (away b p).concl = goal b p.concl := by
  induction p with
  | one a =>
    intro b h
    refine eq_spread h ?_ (fun z => ?_) fun z e k => ?_
    · simp [away,LKStar.Weak.WPT.concl,LKStar.Perm.axOp,h.ne a]
    · simp only [away,LKStar.Weak.WPT.concl,LKStar.Perm.axOp,low_eq,h.ne' z,ite_false,WPT.concl,
        Perm.oneOp]
      split_ifs <;> rfl
    · simp [away,LKStar.Weak.WPT.concl,LKStar.Perm.axOp,e,k a]
  | ax x y n =>
    intro b h
    refine eq_spread h ?_ (fun z => ?_) fun z e k => ?_
    · simp [away,LKStar.Weak.WPT.concl,LKStar.Weak.addRoot]
    · simp only [away,LKStar.Weak.WPT.concl,LKStar.Weak.addRoot,LKStar.Perm.axOp,low_eq,h.ne' z,
        ite_false,WPT.concl,Perm.axOp]
      split_ifs <;> rfl
    · simp [away,LKStar.Weak.WPT.concl,LKStar.Weak.addRoot,LKStar.Perm.axOp,e,k x,k y]
  | un r x p i =>
    intro b h
    simp only [away,LKStar.Weak.WPT.concl,i h,seq_goal wid h]
    unfold goal
    rw [un_spread h,← map_op]; rfl
  | wk x A p i =>
    intro b h
    simp only [away,LKStar.Weak.WPT.concl,i h]
    refine eq_spread h ?_ (fun z => ?_) fun z e k => ?_
    · simp [LKStar.Weak.addRoot,h.ne x,goal]
    · simp only [LKStar.Weak.addRoot,low_eq,goal,spread_low h,WPT.concl,Weak.addRoot]
      split_ifs <;> rfl
    · simp [LKStar.Weak.addRoot,k x,goal,spread_none e k]
  | and x p q i j =>
    intro b h
    simp only [away,LKStar.Weak.WPT.concl,i (h.cons 2),j (h.cons 3)]
    unfold goal
    rw [side_of (and_at_two h _) (and_at_three h _),and_spread h]
    refine congrArg (spread b _) (Eq.trans ?_ (map_and tr _).symm)
    refine congrArg (Perm.andOp x · _ _) ?_
    simp only [LKStar.Perm.andSeq,LKStar.Perm.andV,spread_up (h.cons 2),spread_up (h.cons 3),
      Perm.andSeq,Perm.andV]
    cases p.concl (0::x) <;> cases q.concl (1::x) <;> rfl
  | mix p q i j =>
    intro b h
    simp only [away,LKStar.Weak.WPT.concl,i (h.cons 2),j (h.cons 3)]
    unfold goal
    rw [side_of mix_at_two (mix_at_three h),mix_spread h]
    refine congrArg (spread b _) (funext fun z => ?_)
    simp [Perm.mixOp,WPT.concl,Option.map_or]

lemma goal_low (h : Side b) (x : Addr) : goal b Γ (x ++ [0]) = (Γ x).map tr := spread_low h x

lemma goal_none (h : Side b) (n : Γ x = none) : goal b Γ (x ++ [0]) = none := by
  rw [goal_low h,n]; rfl

lemma goal_disj {Δ : ASeq} (h : Side b) (d : Perm.Disj Γ Δ) :
    LKStar.Perm.Disj (goal (2::b) Γ) (goal (3::b) Δ) := by
  intro z
  by_cases u : z = 2 :: b
  · exact .inr (spread_none (by rw [u]; simp) (by rw [u]; exact (h.cons 2).ne))
  by_cases k : ∃ x, z = x ++ [0]
  · obtain ⟨x,rfl⟩ := k
    exact (d x).imp (goal_none (h.cons 2)) (goal_none (h.cons 3))
  · push Not at k
    exact .inl (spread_none u k)

theorem away_wf (wid : pol.wide = true) {p : WPT} : p.WF → ∀ {b : Addr}, Side b →
    (away b p).WF := by
  induction p with
  | one a => exact fun _ b h => h.ne' a
  | ax x y n =>
    intro w b h
    refine ⟨fun e => w (low_eq.mp e),?_⟩
    simp [LKStar.Weak.WPT.concl,LKStar.Perm.axOp,h.ne x,h.ne y]
  | un r x p i =>
    intro w b h
    refine ⟨i w.1 h,?_,?_⟩
    · rw [away_concl wid _ h,seq_goal wid h]
      simpa using w.2.1
    · rw [away_concl wid _ h]; exact goal_none h w.2.2
  | wk x A p i =>
    intro w b h
    exact ⟨i w.1 h,by rw [away_concl wid _ h]; exact goal_none h w.2⟩
  | and x p q i j =>
    intro w b h
    obtain ⟨wp,wq,a₀,b₁,ax,bx,d⟩ := w
    refine ⟨⟨i wp (h.cons 2),j wq (h.cons 3),?_,?_,?_,?_,?_⟩,?_,?_⟩
    · rw [away_concl wid _ (h.cons 2)]
      exact fun e => a₀ (by simpa using (goal_low (h.cons 2) (0::x)).symm.trans e)
    · rw [away_concl wid _ (h.cons 3)]
      exact fun e => b₁ (by simpa using (goal_low (h.cons 3) (1::x)).symm.trans e)
    · rw [away_concl wid _ (h.cons 2)]; exact goal_none (h.cons 2) ax
    · rw [away_concl wid _ (h.cons 3)]; exact goal_none (h.cons 3) bx
    · rw [away_concl wid _ (h.cons 2),away_concl wid _ (h.cons 3)]; exact goal_disj h d
    · simp only [LKStar.Weak.WPT.concl,away_concl wid _ (h.cons 2),away_concl wid _ (h.cons 3)]
      unfold goal
      rw [side_of (and_at_two h _) (and_at_three h _)]
      simp
    · simp only [LKStar.Weak.WPT.concl,away_concl wid _ (h.cons 2),away_concl wid _ (h.cons 3)]
      unfold goal
      simp [LKStar.Perm.andOp,h.ne x,h.up 0 x,h.up 1 x,
        spread_none (List.cons_ne_self 2 b).symm h.ne,spread_none (List.cons_ne_self 3 b).symm h.ne]
  | mix p q i j =>
    intro w b h
    obtain ⟨wp,wq,d⟩ := w
    refine ⟨⟨i wp (h.cons 2),j wq (h.cons 3),?_⟩,?_,?_⟩
    · rw [away_concl wid _ (h.cons 2),away_concl wid _ (h.cons 3)]; exact goal_disj h d
    · simp only [LKStar.Weak.WPT.concl,away_concl wid _ (h.cons 2),away_concl wid _ (h.cons 3)]
      unfold goal
      rw [side_of mix_at_two (mix_at_three h)]
      simp
    · simp only [LKStar.Weak.WPT.concl,away_concl wid _ (h.cons 2),away_concl wid _ (h.cons 3)]
      unfold goal
      simp [LKStar.Perm.mixOp,spread_none (List.cons_ne_self 2 b).symm h.ne,
        spread_none (List.cons_ne_self 3 b).symm h.ne]

lemma goal_incomp (h : Side b) (i : Incomp Γ) : LKStar.Perm.Incomp (goal b Γ) := by
  have live {z : Addr} (e : goal b Γ z ≠ none) : z = b ∨ ∃ x, z = x ++ [0] ∧ Γ x ≠ none := by
    by_cases u : z = b
    · exact .inl u
    by_cases k : ∃ x, z = x ++ [0]
    · obtain ⟨x,rfl⟩ := k
      exact .inr ⟨x,rfl,fun n => e (goal_none h n)⟩
    · push Not at k
      exact (e (spread_none u k)).elim
  have last {u v : Addr} {n : ℕ} (s : u <:+ v) (e : u.getLast? = some n) : v.getLast? = some n := by
    obtain ⟨w,rfl⟩ := s
    obtain ⟨u',rfl⟩ := List.getLast?_eq_some_iff.mp e
    simp [← List.append_assoc]
  intro y z hy hz s
  rcases live hy with rfl | ⟨u,rfl,hu⟩ <;> rcases live hz with rfl | ⟨v,rfl,hv⟩
  · rfl
  · have := last s h; simp at this
  · have := last s (n := 0) (by simp)
    rw [Side,this] at h; cases h
  · obtain ⟨w,e⟩ := s
    rw [← List.append_assoc,low_eq] at e
    rw [i u v hu hv ⟨w,e⟩]

theorem away_proves (wid : pol.wide = true) (h : Side b) (hp : Weak.WProves p Γ) :
    LKStar.Weak.WProves (away b p) (goal b Γ) := by
  obtain ⟨w,rfl,i⟩ := hp
  exact ⟨away_wf wid w h,away_concl wid _ h,goal_incomp h i⟩

/-! ## Drawings -/

def awayWire : (b : Addr) → (p : WPT) → (away b p).Wire ≃ p.Wire
  | _, .one _ | _, .ax .. => Equiv.refl _
  | b, .un _ _ p | b, .wk _ _ p => awayWire b p
  | b, .mix p q | b, .and _ p q => Equiv.sumCongr (awayWire (2::b) p) (awayWire (3::b) q)

/-- Isolated tokens of one sign. -/
def dust (m : Multiset ι) : Graph ι := ⟨m.map fun w => ((w,true),[]),0⟩

/-- The wires of the truth axioms. -/
def truths : (p : WPT) → (p.Wire → ι) → Multiset ι
  | .one _, f => {f ()}
  | .ax .., _ => 0
  | .un _ _ p, f | .wk _ _ p, f => truths p f
  | .mix p q, f | .and _ p q, f => truths p (f ∘ Sum.inl) + truths q (f ∘ Sum.inr)

lemma merge_dust (m n : Multiset ι) : Graph.merge (dust m) (dust n) = dust (m + n) := by
  simp [Graph.merge,dust]

lemma ctr_dust {F : Drawing ι} {m n : Multiset ι} (s : F (2::b) = some (dust m))
    (t : F (3::b) = some (dust n)) :
    LKStar.Perm.URule.ctr.graph b F = some (dust (m + n)) := by
  simp [LKStar.Perm.URule.graph,s,t,merge_dust]

lemma graph_spread (h : Side b) (r : Perm.URule) {g : Graph ι} {N : Drawing ι} :
    (trR r).graph (x ++ [0]) (spread b g N) = r.graph x N := by
  cases r <;> simp only [trR,LKStar.Perm.URule.graph,Perm.URule.graph,spread_up h]
  · cases N (0::x) <;> cases N (1::x) <;> rfl
  · cases N (2::x) <;> cases N (3::x) <;> rfl

theorem away_lax (p : WPT) : ∀ {b : Addr}, Side b → ∀ f : p.Wire → ι,
    LKStar.Weak.lax (away b p) (f ∘ awayWire b p) = spread b (dust (truths p f)) (Weak.lax p f) := by
  induction p with
  | one a =>
    intro b h f
    refine eq_spread h ?_ (fun z => ?_) fun z e k => ?_
    · simp only [away,LKStar.Weak.lax,LKStar.Perm.axOp,h.ne a,ite_false,ite_true]; rfl
    · simp only [away,LKStar.Weak.lax,LKStar.Perm.axOp,low_eq,h.ne' z,ite_false,Weak.lax,
        Perm.oneOp]
      rfl
    · simp [away,LKStar.Weak.lax,LKStar.Perm.axOp,e,k a]
  | ax x y n =>
    intro b h f
    refine eq_spread h ?_ (fun z => ?_) fun z e k => ?_
    · simp only [away,LKStar.Weak.lax,LKStar.Weak.addRoot,ite_true]; rfl
    · simp only [away,LKStar.Weak.lax,LKStar.Weak.addRoot,LKStar.Perm.axOp,low_eq,h.ne' z,
        ite_false,Weak.lax,Perm.axOp]
      rfl
    · simp [away,LKStar.Weak.lax,LKStar.Weak.addRoot,LKStar.Perm.axOp,e,k x,k y]
  | un r x p i =>
    intro b h f
    change p.Wire → ι at f
    change LKStar.Perm.unOp (trR r) (x ++ [0]) ((trR r).graph (x ++ [0])
      (LKStar.Weak.lax (away b p) (f ∘ awayWire b p)))
      (LKStar.Weak.lax (away b p) (f ∘ awayWire b p)) = _
    rw [i h f,graph_spread h,un_spread h]; rfl
  | wk x A p i =>
    intro b h f
    change p.Wire → ι at f
    change LKStar.Weak.addRoot (x ++ [0]) Graph.empty
      (LKStar.Weak.lax (away b p) (f ∘ awayWire b p)) = _
    rw [i h f]
    refine eq_spread h ?_ (fun z => ?_) fun z e k => ?_
    · simp only [LKStar.Weak.addRoot,h.ne x,ite_false,spread_self]; rfl
    · simp only [LKStar.Weak.addRoot,low_eq,spread_low h,Weak.lax,Weak.addRoot]
    · simp [LKStar.Weak.addRoot,k x,spread_none e k]
  | and x p q i j =>
    intro b h f
    change p.Wire ⊕ q.Wire → ι at f
    have u := i (h.cons 2) (f ∘ Sum.inl)
    have v := j (h.cons 3) (f ∘ Sum.inr)
    change LKStar.Perm.unOp .ctr b (LKStar.Perm.URule.ctr.graph b (LKStar.Perm.andOp (x ++ [0])
      (LKStar.Perm.andV (Graph.fork true) (x ++ [0])
        (LKStar.Weak.lax (away (2::b) p) ((f ∘ Sum.inl) ∘ awayWire (2::b) p))
        (LKStar.Weak.lax (away (3::b) q) ((f ∘ Sum.inr) ∘ awayWire (3::b) q)))
        (LKStar.Weak.lax (away (2::b) p) ((f ∘ Sum.inl) ∘ awayWire (2::b) p))
        (LKStar.Weak.lax (away (3::b) q) ((f ∘ Sum.inr) ∘ awayWire (3::b) q))))
      (LKStar.Perm.andOp (x ++ [0]) (LKStar.Perm.andV (Graph.fork true) (x ++ [0])
        (LKStar.Weak.lax (away (2::b) p) ((f ∘ Sum.inl) ∘ awayWire (2::b) p))
        (LKStar.Weak.lax (away (3::b) q) ((f ∘ Sum.inr) ∘ awayWire (3::b) q)))
        (LKStar.Weak.lax (away (2::b) p) ((f ∘ Sum.inl) ∘ awayWire (2::b) p))
        (LKStar.Weak.lax (away (3::b) q) ((f ∘ Sum.inr) ∘ awayWire (3::b) q))) = _
    rw [u,v,ctr_dust (and_at_two h _) (and_at_three h _),and_spread h]
    exact congrArg (spread b _) (congrArg (Perm.andOp x · _ _) (andV_spread h _))
  | mix p q i j =>
    intro b h f
    change p.Wire ⊕ q.Wire → ι at f
    have u := i (h.cons 2) (f ∘ Sum.inl)
    have v := j (h.cons 3) (f ∘ Sum.inr)
    change LKStar.Perm.unOp .ctr b (LKStar.Perm.URule.ctr.graph b (LKStar.Perm.mixOp
        (LKStar.Weak.lax (away (2::b) p) ((f ∘ Sum.inl) ∘ awayWire (2::b) p))
        (LKStar.Weak.lax (away (3::b) q) ((f ∘ Sum.inr) ∘ awayWire (3::b) q))))
      (LKStar.Perm.mixOp
        (LKStar.Weak.lax (away (2::b) p) ((f ∘ Sum.inl) ∘ awayWire (2::b) p))
        (LKStar.Weak.lax (away (3::b) q) ((f ∘ Sum.inr) ∘ awayWire (3::b) q))) = _
    rw [u,v,ctr_dust mix_at_two (mix_at_three h),mix_spread h]
    rfl

/-! ## The surviving wires -/

theorem away_allowed (h : Side b) (N : Drawing ι) (g : Graph ι) (K : Set ι) :
    LKStar.Weak.Allowed (goal b Γ) (spread b g N) ∅ K ↔ Weak.Allowed Γ N ∅ K := by
  constructor
  · intro a z A k e
    obtain ⟨s,-⟩ := a (z := z ++ [0]) (A := tr A) (g := k)
      ⟨by rw [goal_low h,e.1]; rfl,by rw [spread_low h,e.2]⟩
    exact ⟨(skew_tr _ _).mp s,fun _ => id⟩
  · intro a z D k e
    refine ⟨?_,fun _ => id⟩
    by_cases u : z = b
    · subst u
      have := e.1
      simp only [goal,spread_self,Option.some.injEq] at this
      subst this
      exact skew_lit _ _ _
    by_cases w : ∃ x, z = x ++ [0]
    · obtain ⟨x,rfl⟩ := w
      have e₁ := e.1
      have e₂ := e.2
      rw [goal_low h] at e₁
      rw [spread_low h] at e₂
      obtain ⟨A,m,rfl⟩ := Option.map_eq_some_iff.mp e₁
      exact (skew_tr _ _).mpr (a ⟨m,e₂⟩).1
    · push Not at w
      have := e.2
      rw [spread_none u w] at this
      cases this

theorem away_hubs (h : Side b) (N : Drawing ι) (g : Graph ι) :
    LKStar.Weak.Hub (goal b Γ) (spread b g N) ∅ = Weak.Hub Γ N ∅ := by
  ext i
  simp only [Weak.Hub,LKStar.Weak.Hub,Set.mem_ofPred_eq,away_allowed h]

lemma cut_spread (h : Side b) (N : Drawing ι) (g : Graph ι) (K : Set ι) :
    LKStar.Weak.cut (spread b g N) K = spread b (keep K g) (Weak.cut N K) := by
  refine eq_spread h ?_ (fun z => ?_) fun z e k => ?_
  · simp [LKStar.Weak.cut]
  · simp only [LKStar.Weak.cut,spread_low h,Weak.cut]
  · simp [LKStar.Weak.cut,spread_none e k]

lemma keep_dust (K : Set ι) (m : Multiset ι) : keep K (dust m) = dust (m.filter (· ∈ K)) := by
  simp only [keep,dust,Multiset.filter_map,Multiset.filter_zero]
  rfl

/-! ## Truth axioms in the drawing -/

lemma truths_range (p : WPT) (f : p.Wire → ι) {w : ι} (h : w ∈ truths p f) :
    ∃ i, w = f i ∧ p.atom i = none := by
  induction p with
  | one => exact ⟨(),by simpa [truths] using h,rfl⟩
  | ax => simp [truths] at h
  | un _ _ _ i | wk _ _ _ i => exact i f h
  | mix _ _ i j | and _ _ _ i j =>
    rcases Multiset.mem_add.mp h with h | h
    · obtain ⟨w,e,a⟩ := i _ h; exact ⟨.inl w,e,a⟩
    · obtain ⟨w,e,a⟩ := j _ h; exact ⟨.inr w,e,a⟩

lemma mem_truths (p : WPT) (f : p.Wire → ι) (i : p.Wire) (h : p.atom i = none) :
    f i ∈ truths p f := by
  induction p with
  | one => exact Multiset.mem_singleton_self _
  | ax => cases h
  | un _ _ _ k | wk _ _ _ k => exact k f i h
  | mix _ _ k l | and _ _ _ k l =>
    rcases i with i | i
    · exact Multiset.mem_add.mpr (.inl (k _ i h))
    · exact Multiset.mem_add.mpr (.inr (l _ i h))

lemma truths_nodup (p : WPT) (f : p.Wire → ι) (h : Function.Injective f) :
    (truths p f).Nodup := by
  induction p with
  | one => exact Multiset.nodup_singleton _
  | ax => exact Multiset.nodup_zero
  | un _ _ _ i | wk _ _ _ i => exact i f h
  | mix _ _ i j | and _ _ _ i j =>
    refine Multiset.nodup_add.mpr ⟨i _ (h.comp Sum.inl_injective),j _ (h.comp Sum.inr_injective),?_⟩
    refine Multiset.disjoint_left.mpr fun a b => ?_
    obtain ⟨u,rfl,-⟩ := truths_range _ _ a
    obtain ⟨v,e,-⟩ := truths_range _ _ b
    cases h e

/-- A surviving wire belongs to a truth axiom when only one of its ends occurs. -/
lemma live_truth (g : Weak.WGood p) {l : p.Wire → ι} (hl : Function.Injective l) {K : Set ι}
    {u : ι} : u ∈ truths p l ∧ u ∈ K ↔
      (∃ z, (u,false) ∈ endsAt (Weak.cut (Weak.lax p l) K) z) ∧
        ∀ z, (u,true) ∉ endsAt (Weak.cut (Weak.lax p l) K) z := by
  have cuts (s : Bool) (z : Addr) : (u,s) ∈ endsAt (Weak.cut (Weak.lax p l) K) z ↔
      (u,s) ∈ endsAt (Weak.lax p l) z ∧ u ∈ K := by
    unfold Weak.cut endsAt
    cases e : Weak.lax p l z <;> simp [e]
  have alive (i : p.Wire) (z : Addr) (m : (l i,true) ∈ endsAt (Weak.lax p l) z) :
      p.atom i ≠ none := by
    intro n
    cases e : Weak.lax p l z with
    | none => rw [Weak.endsAt_of_none e] at m; exact Multiset.notMem_zero _ m
    | some k =>
      obtain ⟨A,c⟩ := Option.ne_none_iff_exists'.mp
        (show p.concl z ≠ none from fun n => by rw [(Weak.lax_none g.1).mpr n] at e; cases e)
      rw [Weak.endsAt_of_some e] at m
      have h := Weak.live_lax (f := l) (name := Function.extend l p.atom fun _ => none) g
        (fun w => hl.extend_apply _ _ w) ⟨c,e⟩ m
      simp only [hl.extend_apply,n,hasEnd] at h
      cases h
  simp only [cuts]
  constructor
  · rintro ⟨m,k⟩
    obtain ⟨i,rfl,n⟩ := truths_range p l m
    obtain ⟨z,e⟩ := Weak.end_exists g.1 l i false (by simp [hasEnd])
    exact ⟨⟨z,e,k⟩,fun z e => alive i z e.1 n⟩
  · rintro ⟨⟨z,e,k⟩,o⟩
    obtain ⟨i,rfl⟩ := (Weak.distinct_lax g.1 hl).range _ _ e
    refine ⟨mem_truths p l i ?_,k⟩
    by_contra n
    obtain ⟨z,e⟩ := Weak.end_exists g.1 l i true (by simpa [hasEnd,Option.isSome_iff_ne_none] using n)
    exact o z ⟨e,k⟩

/-- Equal proofs stay equal. -/
theorem away_hub (wid : pol.wide = true) (s : Side b) (hp : Weak.WProves p Γ)
    (hq : Weak.WProves q Γ) (h : Weak.HubIso p q) :
    LKStar.Weak.HubIso (away b p) (away b q) := by
  obtain ⟨κ,l,j,hl,hj,e⟩ := ((Weak.Marked.theoremC hp hq).mp h).sound
    ((Weak.Marked.embed_good _).mpr hp.good)
  have el : l = (l ∘ (Weak.Marked.embWire p).symm) ∘ Weak.Marked.embWire p := by
    funext w; simp
  have ej : j = (j ∘ (Weak.Marked.embWire q).symm) ∘ Weak.Marked.embWire q := by
    funext w; simp
  rw [el,ej,Weak.Marked.sem_embed,Weak.Marked.sem_embed] at e
  replace hl := hl.comp (Weak.Marked.embWire p).symm.injective
  replace hj := hj.comp (Weak.Marked.embWire q).symm.injective
  generalize l ∘ (Weak.Marked.embWire p).symm = l at e hl
  generalize j ∘ (Weak.Marked.embWire q).symm = j at e hj
  have ap := away_proves wid s hp
  have aq := away_proves wid s hq
  refine LKStar.Weak.Marked.Iso.ordinary
    ⟨κ,(l ∘ awayWire b p) ∘ LKStar.Weak.Marked.embWire _,
      (j ∘ awayWire b q) ∘ LKStar.Weak.Marked.embWire _,
      (hl.comp (Equiv.injective _)).comp (Equiv.injective _),
      (hj.comp (Equiv.injective _)).comp (Equiv.injective _),?_⟩ ap.good aq.good
  rw [LKStar.Weak.Marked.sem_embed,LKStar.Weak.Marked.sem_embed]
  unfold LKStar.Weak.collected
  unfold Weak.collected at e
  rw [hp.2.1,hq.2.1] at e
  rw [away_lax _ s,away_lax _ s,ap.2.1,aq.2.1,away_hubs s,away_hubs s,cut_spread s,cut_spread s,
    keep_dust,keep_dust,e]
  congr 2
  refine (Multiset.Nodup.ext ((truths_nodup _ _ hl).filter _) ((truths_nodup _ _ hj).filter _)).mpr
    fun u => ?_
  simp only [Multiset.mem_filter]
  rw [live_truth hp.good hl,live_truth hq.good hj,e]

end PWS.LKStar.Units.Structural.G13.Away
