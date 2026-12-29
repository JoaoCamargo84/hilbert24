import ProofsWithoutSyntax.LKStarG13UnitAway
import ProofsWithoutSyntax.LKStarG9RawStep
import ProofsWithoutSyntax.LKStarUnitSchema

/-! # G13 A1: from literals back to constants

`back S t` undoes `away` on every marked proof `t` of a translated sequent. It deletes the rules at
the extra root. A mark there becomes a mark on each truth axiom above it, counted with multiplicity:
`S` counts the marks that lie below. Conclusions, contexts and readdressings are respected
(`back_concl`, `back_plug`, `back_readdress`). -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.G13.Away

open PWS.LKStar.Units PWS.LKStar.Units.Structural PWS.LKStar.Units.Formula
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Incomp)
open PWS.LKStar.Units.Structural.Weak.Marked

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [pol : Policy]

/-- Marked proofs without constants. -/
abbrev LP := PWS.LKStar.Weak.Marked.MPT

variable {Δ : LKStar.Perm.ASeq} {x y z u b : Addr} {p q t : LP} {S S' : Addr → ℕ}

/-! ## Addresses -/

/-- The address belongs to an original root. -/
def Low (z : Addr) : Prop := z.getLast? = some 0

lemma low_iff : Low z ↔ ∃ x, z = x ++ [0] := List.getLast?_eq_some_iff
@[simp] lemma low_mk (x : Addr) : Low (x ++ [0]) := by simp [Low]
lemma last_suffix {u v : Addr} {n : ℕ} (s : u <:+ v) (e : u.getLast? = some n) :
    v.getLast? = some n := by
  obtain ⟨w,rfl⟩ := s
  obtain ⟨u',rfl⟩ := List.getLast?_eq_some_iff.mp e
  simp [← List.append_assoc]
lemma Low.up (h : Low x) (s : x <:+ z) : Low z := last_suffix s h
lemma Side.up' (h : Side x) (s : x <:+ z) : Side z := last_suffix s h
lemma Side.not_low (h : Side z) : ¬ Low z := fun l => by rw [Side,l] at h; cases h
lemma Low.not_side (h : Low z) : ¬ Side z := fun l => l.not_low h
lemma Low.cons (h : Low x) (d : ℕ) : Low (d :: x) := h.up (List.suffix_cons d x)
lemma low_drop (h : Low x) : x.dropLast ++ [0] = x := by
  obtain ⟨y,rfl⟩ := low_iff.mp h; simp
lemma low_drop_cons (h : Low x) (d : ℕ) : (d :: x).dropLast = d :: x.dropLast := by
  obtain ⟨y,rfl⟩ := low_iff.mp h
  rw [← List.cons_append,List.dropLast_concat,List.dropLast_concat]
lemma suffix_low : x ++ [0] <:+ y ++ [0] ↔ x <:+ y := by
  constructor
  · rintro ⟨w,e⟩
    rw [← List.append_assoc,low_eq] at e
    exact ⟨w,e⟩
  · rintro ⟨w,rfl⟩
    exact ⟨w,by simp⟩

/-! ## Formulas and rules -/

def tb : LKStar.Formula → Formula
  | .lit 0 _ => .top
  | .lit 1 _ => .bot
  | .lit (n+2) s => .lit n s
  | .conj A B => .conj (tb A) (tb B)
  | .disj A B => .disj (tb A) (tb B)

@[simp] lemma tb_tr (A : Formula) : tb (tr A) = A := by induction A <;> simp_all [tr,tb]

lemma tr_ne (A : Formula) : tr A ≠ .lit 0 true := by cases A <;> simp [tr]

def bR : LKStar.Perm.URule → Perm.URule
  | .or₀ B => .or₀ (tb B)
  | .or₁ A => .or₁ (tb A)
  | .or₂ => .or₂
  | .ctr => .ctr

@[simp] lemma bR_trR (r : Perm.URule) : bR (trR r) = r := by cases r <;> simp [trR,bR]

/-! ## The sequents on the way -/

/-- Translated formulas at the original roots, the extra literal at the others. -/
def Fit (Δ : LKStar.Perm.ASeq) : Prop :=
  ∀ z F, Δ z = some F → (Side z ∧ F = .lit 0 true) ∨ (Low z ∧ ∃ A, F = tr A)

lemma fit_goal {Γ : ASeq} (h : Side b) : Fit (goal b Γ) := by
  intro z F e
  by_cases u : z = b
  · subst u
    simp only [goal,spread_self,Option.some.injEq] at e
    exact .inl ⟨h,e.symm⟩
  by_cases k : ∃ x, z = x ++ [0]
  · obtain ⟨x,rfl⟩ := k
    rw [goal_low h] at e
    obtain ⟨A,-,rfl⟩ := Option.map_eq_some_iff.mp e
    exact .inr ⟨low_mk x,A,rfl⟩
  · push Not at k
    rw [goal,spread_none u k] at e; cases e

lemma Fit.low (h : Fit Δ) (l : Low z) {F : LKStar.Formula} (e : Δ z = some F) : ∃ A, F = tr A :=
  (h z F e).elim (fun k => (k.1.not_low l).elim) And.right
lemma Fit.side (h : Fit Δ) (l : Side z) {F : LKStar.Formula} (e : Δ z = some F) :
    F = .lit 0 true := (h z F e).elim And.right fun k => (l.not_low k.1).elim

theorem Fit.ax {a b : Addr} {n : ℕ} (w : a ≠ b) (h : Fit (LKStar.Weak.Marked.MPT.ax a b n).concl) :
    Low a ∧ ((n = 0 ∧ Side b) ∨ ∃ m, n = m+2 ∧ Low b) := by
  constructor
  · rcases h a (.lit n false) (by simp [LKStar.Weak.Marked.MPT.concl,LKStar.Perm.axOp]) with k | k
    · cases k.2
    · exact k.1
  · rcases h b (.lit n true) (by simp [LKStar.Weak.Marked.MPT.concl,LKStar.Perm.axOp,w.symm])
      with ⟨s,k⟩ | ⟨l,A,k⟩
    · exact .inl ⟨by cases k; rfl,s⟩
    · cases A with
      | lit m s => exact .inr ⟨m,by cases k; rfl,l⟩
      | _ => cases k

theorem Fit.wk {A : LKStar.Formula} (w : (LKStar.Weak.Marked.MPT.wk x A p).WF)
    (h : Fit (LKStar.Weak.Marked.MPT.wk x A p).concl) :
    Fit p.concl ∧ ((Low x ∧ ∃ B, A = tr B) ∨ (Side x ∧ A = .lit 0 true)) := by
  constructor
  · intro z F e
    have : z ≠ x := by rintro rfl; rw [w.2] at e; cases e
    exact h z F (by simpa [LKStar.Weak.Marked.MPT.concl,LKStar.Weak.addRoot,this] using e)
  · exact (h x A (by simp [LKStar.Weak.Marked.MPT.concl,LKStar.Weak.addRoot])).symm

theorem Fit.mix (w : (LKStar.Weak.Marked.MPT.mix p q).WF)
    (h : Fit (LKStar.Weak.Marked.MPT.mix p q).concl) :
    Fit p.concl ∧ Fit q.concl := by
  constructor
  · exact fun z F e => h z F (by simp [LKStar.Weak.Marked.MPT.concl,LKStar.Perm.mixOp,e])
  · intro z F e
    have := (w.2.2 z).resolve_right (by rw [e]; simp)
    exact h z F (by simp [LKStar.Weak.Marked.MPT.concl,LKStar.Perm.mixOp,this,e])

theorem Fit.and (w : (LKStar.Weak.Marked.MPT.and x p q).WF)
    (h : Fit (LKStar.Weak.Marked.MPT.and x p q).concl) :
    Low x ∧ Fit p.concl ∧ Fit q.concl := by
  obtain ⟨wa,wb,a₀,b₁,ax,bx,d⟩ := w
  obtain ⟨C,hC⟩ := Option.ne_none_iff_exists'.mp a₀
  obtain ⟨D,hD⟩ := Option.ne_none_iff_exists'.mp b₁
  rcases h x (.conj C D) (by simp [LKStar.Weak.Marked.MPT.concl,LKStar.Perm.andOp,
    LKStar.Perm.andSeq,LKStar.Perm.andV,hC,hD]) with ⟨_,k⟩ | ⟨l,A,k⟩
  · cases k
  cases A <;> simp only [tr,LKStar.Formula.conj.injEq,reduceCtorEq] at k
  obtain ⟨rfl,rfl⟩ := k
  refine ⟨l,fun z F e => ?_,fun z F e => ?_⟩
  · by_cases z₀ : z = 0 :: x
    · subst z₀; rw [hC] at e; cases e; exact .inr ⟨l.cons 0,_,rfl⟩
    have z₁ : z ≠ 1 :: x := by
      rintro rfl; exact absurd ((d _).resolve_right b₁) (by rw [e]; simp)
    have zx : z ≠ x := by rintro rfl; rw [ax] at e; cases e
    exact h z F (by simp [LKStar.Weak.Marked.MPT.concl,LKStar.Perm.andOp,z₀,z₁,zx,e])
  · by_cases z₁ : z = 1 :: x
    · subst z₁; rw [hD] at e; cases e; exact .inr ⟨l.cons 1,_,rfl⟩
    have z₀ : z ≠ 0 :: x := by
      rintro rfl; exact absurd ((d _).resolve_left a₀) (by rw [e]; simp)
    have zx : z ≠ x := by rintro rfl; rw [bx] at e; cases e
    have := (d z).resolve_right (by rw [e]; simp)
    exact h z F (by simp [LKStar.Weak.Marked.MPT.concl,LKStar.Perm.andOp,z₀,z₁,zx,e,this])

theorem Fit.un {r : LKStar.Perm.URule} (w : (LKStar.Weak.Marked.MPT.un r x p).WF)
    (h : Fit (LKStar.Weak.Marked.MPT.un r x p).concl) :
    Fit p.concl ∧ ((Low x ∧ ∃ s, r = trR s) ∨ (Side x ∧ r = .ctr)) := by
  obtain ⟨F,hF⟩ := Option.ne_none_iff_exists'.mp w.2.1
  have hx := h x F (by simpa [LKStar.Weak.Marked.MPT.concl,LKStar.Perm.unOp] using hF)
  have side : ∀ z G, p.concl z = some G → z ∉ r.digits.map (· :: x) →
      (Side z ∧ G = .lit 0 true) ∨ (Low z ∧ ∃ A, G = tr A) := fun z G e n => h z G (by
    have : z ≠ x := by rintro rfl; rw [w.2.2] at e; cases e
    simpa only [LKStar.Weak.Marked.MPT.concl,LKStar.Perm.unOp,this,n,ite_false] using e)
  cases r with
  | or₀ B =>
    obtain ⟨C,hC,e⟩ := Option.map_eq_some_iff.mp hF
    rcases hx with ⟨-,k⟩ | ⟨l,A,rfl⟩
    · subst k; cases e
    obtain ⟨A₁,A₂,rfl⟩ : ∃ A₁ A₂, A = .disj A₁ A₂ := by
      cases A <;> first | exact ⟨_,_,rfl⟩ | cases e
    simp only [tr,LKStar.Formula.disj.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    refine ⟨fun z G k => ?_,.inl ⟨l,.or₀ _,rfl⟩⟩
    by_cases n : z ∈ (LKStar.Perm.URule.or₀ (tr A₂)).digits.map (· :: x)
    · obtain rfl : z = 0 :: x := by simpa [LKStar.Perm.URule.digits] using n
      rw [hC] at k; cases k; exact .inr ⟨l.cons 0,_,rfl⟩
    · exact side z G k n
  | or₁ B =>
    obtain ⟨C,hC,e⟩ := Option.map_eq_some_iff.mp hF
    rcases hx with ⟨-,k⟩ | ⟨l,A,rfl⟩
    · subst k; cases e
    obtain ⟨A₁,A₂,rfl⟩ : ∃ A₁ A₂, A = .disj A₁ A₂ := by
      cases A <;> first | exact ⟨_,_,rfl⟩ | cases e
    simp only [tr,LKStar.Formula.disj.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    refine ⟨fun z G k => ?_,.inl ⟨l,.or₁ _,rfl⟩⟩
    by_cases n : z ∈ (LKStar.Perm.URule.or₁ (tr A₁)).digits.map (· :: x)
    · obtain rfl : z = 1 :: x := by simpa [LKStar.Perm.URule.digits] using n
      rw [hC] at k; cases k; exact .inr ⟨l.cons 1,_,rfl⟩
    · exact side z G k n
  | or₂ =>
    obtain ⟨C,hC⟩ := Option.ne_none_iff_exists'.mp (LKStar.Perm.URule.input_ne_none w.2.1
      (LKStar.Perm.mem_inputs.mpr ⟨0,by simp [LKStar.Perm.URule.digits],rfl⟩))
    obtain ⟨D,hD⟩ := Option.ne_none_iff_exists'.mp (LKStar.Perm.URule.input_ne_none w.2.1
      (LKStar.Perm.mem_inputs.mpr ⟨1,by simp [LKStar.Perm.URule.digits],rfl⟩))
    simp only [LKStar.Perm.URule.seq,hC,hD,Option.some.injEq] at hF
    rcases hx with ⟨-,k⟩ | ⟨l,A,rfl⟩
    · subst k; cases hF
    cases A <;> simp only [tr,LKStar.Formula.disj.injEq,reduceCtorEq] at hF
    obtain ⟨rfl,rfl⟩ := hF
    refine ⟨fun z G k => ?_,.inl ⟨l,.or₂,rfl⟩⟩
    by_cases n : z ∈ LKStar.Perm.URule.or₂.digits.map (· :: x)
    · obtain rfl | rfl : z = 0 :: x ∨ z = 1 :: x := by simpa [LKStar.Perm.URule.digits] using n
      · rw [hC] at k; cases k; exact .inr ⟨l.cons 0,_,rfl⟩
      · rw [hD] at k; cases k; exact .inr ⟨l.cons 1,_,rfl⟩
    · exact side z G k n
  | ctr =>
    obtain ⟨C,hC,hD,cC⟩ := LKStar.Perm.ctr_seq_ne_none w.2.1
    rw [LKStar.Perm.ctr_seq_eq hC hD cC] at hF; cases hF
    refine ⟨fun z G k => ?_,hx.symm.imp (fun k => ⟨k.1,.ctr,rfl⟩) fun k => ⟨k.1,rfl⟩⟩
    by_cases n : z ∈ LKStar.Perm.URule.ctr.digits.map (· :: x)
    · obtain rfl | rfl : z = 2 :: x ∨ z = 3 :: x := by simpa [LKStar.Perm.URule.digits] using n
      · rw [hC] at k; cases k
        exact hx.imp (fun k => ⟨k.1.cons 2,k.2⟩) fun k => ⟨k.1.cons 2,k.2⟩
      · rw [hD] at k; cases k
        exact hx.imp (fun k => ⟨k.1.cons 3,k.2⟩) fun k => ⟨k.1.cons 3,k.2⟩
    · exact side z G k n

/-! ## The way back -/

/-- `k` marks on a truth axiom. -/
def dots (a : Addr) : ℕ → MPT
  | 0 => .one a
  | k+1 => .mark a (dots a k)

/-- One more mark at `x`. -/
def bump (S : Addr → ℕ) (x : Addr) : Addr → ℕ := fun z => if x <:+ z then S z + 1 else S z

def back : (Addr → ℕ) → LP → MPT
  | S, .ax a b 0 => dots a.dropLast (S b)
  | _, .ax a b (n+1) => .ax a.dropLast b.dropLast (n-1)
  | _, .star => .star
  | S, .un r x p => if Low x then .un (bR r) x.dropLast (back S p) else back S p
  | S, .wk x A p => if Low x then .wk x.dropLast (tb A) (back S p) else back S p
  | S, .mark x p => if Low x then .mark x.dropLast (back S p) else back (bump S x) p
  | S, .and x p q => .and x.dropLast (back S p) (back S q)
  | S, .mix p q => .mix (back S p) (back S q)

section steps
variable {r : LKStar.Perm.URule} {A : LKStar.Formula}

lemma back_un (h : Low x) : back S (.un r x p) = .un (bR r) x.dropLast (back S p) := by
  simp [back,h]
lemma back_un' (h : ¬ Low x) : back S (.un r x p) = back S p := by simp [back,h]
lemma back_wk (h : Low x) : back S (.wk x A p) = .wk x.dropLast (tb A) (back S p) := by
  simp [back,h]
lemma back_wk' (h : ¬ Low x) : back S (.wk x A p) = back S p := by simp [back,h]
lemma back_mark (h : Low x) : back S (.mark x p) = .mark x.dropLast (back S p) := by
  simp [back,h]
lemma back_mark' (h : ¬ Low x) : back S (.mark x p) = back (bump S x) p := by simp [back,h]

end steps

lemma dots_concl (a : Addr) (k : ℕ) : (dots a k).concl = Perm.oneOp a .top := by
  induction k <;> simp_all [dots,MPT.concl]

lemma dots_wf (a : Addr) (k : ℕ) : (dots a k).WF := by
  induction k with
  | zero => trivial
  | succ k i => exact ⟨i,by rw [dots_concl]; simp [Perm.oneOp]⟩

lemma dots_readdress (σ : Addr → Addr) (a : Addr) (k : ℕ) :
    (dots a k).readdress σ = dots (σ a) k := by
  induction k <;> simp_all [dots,MPT.readdress]

/-- The original roots. -/
def view (Δ : LKStar.Perm.ASeq) : ASeq := fun x => (Δ (x ++ [0])).map tb

lemma view_goal {Γ : ASeq} (h : Side b) : view (goal b Γ) = Γ := by
  funext x
  rw [view,goal_low h,Option.map_map]
  exact (congrArg (Option.map · (Γ x)) (funext tb_tr)).trans Option.map_id'

lemma view_incomp (h : LKStar.Perm.Incomp Δ) : Incomp (view Δ) := by
  intro y z a b s
  exact low_eq.mp (h _ _ (fun e => a (by simp [view,e])) (fun e => b (by simp [view,e]))
    (suffix_low.mpr s))

lemma view_seq (wid : pol.wide = true) (h : Fit Δ) (r : Perm.URule) :
    r.seq x (view Δ) = ((trR r).seq (x ++ [0]) Δ).map tb := by
  have v (d : ℕ) : view Δ (d :: x) = (Δ (d :: (x ++ [0]))).map tb := rfl
  cases r with
  | or₀ B =>
    simp only [Perm.URule.seq,trR,LKStar.Perm.URule.seq,v,Option.map_map]
    cases Δ (0 :: (x ++ [0])) <;> simp [tb]
  | or₁ B =>
    simp only [Perm.URule.seq,trR,LKStar.Perm.URule.seq,v,Option.map_map]
    cases Δ (1 :: (x ++ [0])) <;> simp [tb]
  | or₂ =>
    simp only [Perm.URule.seq,trR,LKStar.Perm.URule.seq,v]
    cases Δ (0 :: (x ++ [0])) <;> cases Δ (1 :: (x ++ [0])) <;> rfl
  | ctr =>
    simp only [Perm.URule.seq,trR,LKStar.Perm.URule.seq,v]
    cases a : Δ (2 :: (x ++ [0])) <;> cases b : Δ (3 :: (x ++ [0])) <;> try rfl
    obtain ⟨A,rfl⟩ := h.low ((low_mk x).cons 2) a
    obtain ⟨B,rfl⟩ := h.low ((low_mk x).cons 3) b
    simp only [Option.map_some,tb_tr,tr_contractible wid,tr_inj.eq_iff]
    split_ifs <;> simp

theorem back_concl (wid : pol.wide = true) (t : LP) : ∀ S : Addr → ℕ, t.WF → Fit t.concl →
    (back S t).WF ∧ (back S t).concl = view t.concl := by
  induction t with
  | ax a b n =>
    intro S w h
    obtain ⟨la,k⟩ := h.ax w
    obtain ⟨a,rfl⟩ := low_iff.mp la
    rcases k with ⟨rfl,sb⟩ | ⟨m,rfl,lb⟩
    · refine ⟨dots_wf _ _,?_⟩
      simp only [back,dots_concl,List.dropLast_concat]
      funext z
      simp only [Perm.oneOp,view,LKStar.Weak.Marked.MPT.concl,LKStar.Perm.axOp,low_eq,sb.ne' z,
        ite_false]
      split_ifs <;> rfl
    · obtain ⟨b,rfl⟩ := low_iff.mp lb
      refine ⟨fun e => w (by simpa using e),?_⟩
      funext z
      simp only [back,List.dropLast_concat,MPT.concl,Perm.axOp,view,
        LKStar.Weak.Marked.MPT.concl,LKStar.Perm.axOp,low_eq]
      split_ifs <;> rfl
  | star => exact fun _ _ _ => ⟨trivial,rfl⟩
  | mark x p i =>
    intro S w h
    by_cases l : Low x
    · obtain ⟨c,e⟩ := i S w.1 h
      obtain ⟨y,rfl⟩ := low_iff.mp l
      rw [back_mark l,List.dropLast_concat]
      exact ⟨⟨c,by rw [e]; simpa [view] using w.2⟩,e⟩
    · rw [back_mark' l]; exact i _ w.1 h
  | wk x A p i =>
    intro S w h
    obtain ⟨hp,h⟩ := h.wk w
    obtain ⟨c,e⟩ := i S w.1 hp
    by_cases l : Low x
    · obtain ⟨y,rfl⟩ := low_iff.mp l
      rw [back_wk l,List.dropLast_concat]
      refine ⟨⟨c,by rw [e,view,w.2]; rfl⟩,?_⟩
      funext z
      simp only [MPT.concl,Weak.addRoot,e,view,LKStar.Weak.Marked.MPT.concl,LKStar.Weak.addRoot,
        low_eq]
      split_ifs <;> rfl
    · rw [back_wk' l]
      refine ⟨c,e.trans (funext fun z => ?_)⟩
      have : z ++ [0] ≠ x := fun k => l (k ▸ low_mk z)
      simp [view,LKStar.Weak.Marked.MPT.concl,LKStar.Weak.addRoot,this]
  | un r x p i =>
    intro S w h
    obtain ⟨hp,h⟩ := h.un w
    obtain ⟨c,e⟩ := i S w.1 hp
    by_cases l : Low x
    · obtain ⟨-,s,rfl⟩ := h.resolve_right fun k => k.1.not_low l
      obtain ⟨y,rfl⟩ := low_iff.mp l
      rw [back_un l,List.dropLast_concat,bR_trR]
      refine ⟨⟨c,by rw [e,view_seq wid hp]; simpa using w.2.1,by rw [e,view,w.2.2]; rfl⟩,?_⟩
      funext z
      have m : z ++ [0] ∈ (trR s).digits.map (· :: (y ++ [0])) ↔ z ∈ s.digits.map (· :: y) := by
        simp only [trR_digits,List.mem_map]
        exact exists_congr fun d => and_congr_right fun _ => by rw [eq_comm,low_cons,eq_comm]
      simp only [MPT.concl,Perm.unOp,e,view_seq wid hp,view,LKStar.Weak.Marked.MPT.concl,
        LKStar.Perm.unOp,low_eq,m]
      split_ifs <;> rfl
    · obtain ⟨-,rfl⟩ := h.resolve_left fun k => l k.1
      rw [back_un' l]
      refine ⟨c,e.trans (funext fun z => ?_)⟩
      have n₀ : z ++ [0] ≠ x := fun k => l (k ▸ low_mk z)
      have n (d : ℕ) : z ++ [0] ≠ d :: x := fun k => by
        have : Low (d :: x) := k ▸ low_mk z
        cases x with
        | nil =>
          have hx := w.2.1
          have := h.resolve_left fun k => l k.1
          cases this.1
        | cons e x => exact l (by simpa [Low] using this)
      simp [view,LKStar.Weak.Marked.MPT.concl,LKStar.Perm.unOp,n₀,n,LKStar.Perm.URule.digits]
  | mix p q i j =>
    intro S w h
    obtain ⟨hp,hq⟩ := h.mix w
    obtain ⟨a,b⟩ := i S w.1 hp
    obtain ⟨c,d⟩ := j S w.2.1 hq
    refine ⟨⟨a,c,?_⟩,?_⟩
    · rw [b,d]
      exact fun z => (w.2.2 (z ++ [0])).imp (fun e => by rw [view,e]; rfl)
        fun e => by rw [view,e]; rfl
    · funext z
      simp [back,MPT.concl,Perm.mixOp,b,d,view,LKStar.Weak.Marked.MPT.concl,LKStar.Perm.mixOp,
        Option.map_or]
  | and x p q i j =>
    intro S w h
    obtain ⟨l,hp,hq⟩ := h.and w
    obtain ⟨a,b⟩ := i S w.1 hp
    obtain ⟨c,d⟩ := j S w.2.1 hq
    obtain ⟨y,rfl⟩ := low_iff.mp l
    obtain ⟨-,-,p₀,q₁,px,qx,dis⟩ := w
    simp only [back,List.dropLast_concat]
    refine ⟨⟨a,c,?_,?_,?_,?_,?_⟩,?_⟩
    · rw [b]; intro e; exact p₀ (by simpa [view] using e)
    · rw [d]; intro e; exact q₁ (by simpa [view] using e)
    · rw [b,view,px]; rfl
    · rw [d,view,qx]; rfl
    · rw [b,d]
      exact fun z => (dis (z ++ [0])).imp (fun e => by rw [view,e]; rfl)
        fun e => by rw [view,e]; rfl
    · funext z
      simp only [MPT.concl,Perm.andOp,b,d,view,LKStar.Weak.Marked.MPT.concl,LKStar.Perm.andOp,
        low_eq,low_cons]
      split_ifs
      · obtain ⟨C,hC⟩ := Option.ne_none_iff_exists'.mp p₀
        obtain ⟨D,hD⟩ := Option.ne_none_iff_exists'.mp q₁
        simp [Perm.andSeq,Perm.andV,LKStar.Perm.andSeq,LKStar.Perm.andV,view,hC,hD,tb]
      · rfl
      · rfl
      · simp [Option.map_or]

theorem back_good (wid : pol.wide = true) (g : LKStar.Weak.Marked.MGood t) (h : Fit t.concl) :
    MGood (back S t) := by
  obtain ⟨a,b⟩ := back_concl wid t S g.1 h
  exact ⟨a,by rw [b]; exact view_incomp g.2⟩

/-- A proof returns to itself. -/
theorem back_away (p : Weak.WPT) : ∀ {b : Addr}, Side b →
    back (fun _ => 0) (LKStar.Weak.Marked.embed (away b p)) = embed p := by
  induction p with
  | one a => intro b h; simp [away,LKStar.Weak.Marked.embed,back,dots,embed]
  | ax x y n =>
    intro b h
    simp only [away,LKStar.Weak.Marked.embed,back_wk' h.not_low,back,List.dropLast_concat,embed]
    rfl
  | un r x p i =>
    intro b h
    simp only [away,LKStar.Weak.Marked.embed,back_un (low_mk x),i h,List.dropLast_concat,bR_trR,
      embed]
  | wk x A p i =>
    intro b h
    simp only [away,LKStar.Weak.Marked.embed,back_wk (low_mk x),i h,List.dropLast_concat,tb_tr,
      embed]
  | and x p q i j | mix p q i j =>
    intro b h
    simp only [away,LKStar.Weak.Marked.embed,back_un' h.not_low,back,i (h.cons 2),j (h.cons 3),
      List.dropLast_concat,embed]

lemma dots_starFree (a : Addr) (k : ℕ) : (dots a k).StarFree := by
  induction k with
  | zero => trivial
  | succ _ i => exact i

lemma back_starFree (t : LP) : ∀ S : Addr → ℕ, t.StarFree → (back S t).StarFree := by
  induction t with
  | ax a b n => intro S _; cases n <;> simp [back,dots_starFree,MPT.StarFree]
  | star => exact fun _ h => h.elim
  | un _ x _ i | wk x _ _ i =>
    intro S h
    by_cases l : Low x
    · simpa [back,l,MPT.StarFree] using i S h
    · simpa [back,l] using i S h
  | mark x _ i =>
    intro S h
    by_cases l : Low x
    · simpa [back,l,MPT.StarFree] using i S h
    · simpa [back,l] using i _ h
  | mix _ _ i j | and _ _ _ i j => exact fun S h => ⟨i S h.1,j S h.2⟩

lemma dots_mixes (a : Addr) (k : ℕ) : mMixes (dots a k) = 0 := by
  induction k with
  | zero => rfl
  | succ _ i => exact i

lemma back_mixes (t : LP) : ∀ S : Addr → ℕ, mMixes (back S t) = LKStar.Weak.Marked.mMixes t := by
  induction t with
  | ax a b n =>
    intro S; cases n <;> simp [back,dots_mixes,mMixes,LKStar.Weak.Marked.mMixes]
  | star => exact fun _ => rfl
  | un _ x _ i | wk x _ _ i =>
    intro S
    by_cases l : Low x <;> simp [back,l,mMixes,LKStar.Weak.Marked.mMixes,i]
  | mark x _ i =>
    intro S
    by_cases l : Low x <;> simp [back,l,mMixes,LKStar.Weak.Marked.mMixes,i]
  | mix _ _ i j | and _ _ _ i j =>
    intro S; simp [back,mMixes,LKStar.Weak.Marked.mMixes,i,j]

/-! ## Contexts -/

/-- The context on the way back and the marks counted at its hole. -/
def ctxB : (Addr → ℕ) → LKStar.Weak.Marked.Context → Context × (Addr → ℕ)
  | S, .hole => (.hole,S)
  | S, .wk x A C =>
    if Low x then (.wk x.dropLast (tb A) (ctxB S C).1,(ctxB S C).2) else ctxB S C
  | S, .un r x C =>
    if Low x then (.un (bR r) x.dropLast (ctxB S C).1,(ctxB S C).2) else ctxB S C
  | S, .mark x C =>
    if Low x then (.mark x.dropLast (ctxB S C).1,(ctxB S C).2) else ctxB (bump S x) C
  | S, .andL x C q => (.andL x.dropLast (ctxB S C).1 (back S q),(ctxB S C).2)
  | S, .andR x p C => (.andR x.dropLast (back S p) (ctxB S C).1,(ctxB S C).2)
  | S, .mixL C q => (.mixL (ctxB S C).1 (back S q),(ctxB S C).2)
  | S, .mixR p C => (.mixR (back S p) (ctxB S C).1,(ctxB S C).2)

lemma back_plug (C : LKStar.Weak.Marked.Context) (t : LP) : ∀ S : Addr → ℕ,
    back S (C.plug t) = (ctxB S C).1.plug (back (ctxB S C).2 t) := by
  induction C with
  | hole => exact fun _ => rfl
  | wk x _ _ i | un _ x _ i | mark x _ i =>
    intro S
    by_cases l : Low x <;>
      simp [LKStar.Weak.Marked.Context.plug,back,ctxB,l,Context.plug,i]
  | andL _ _ _ i | andR _ _ _ i | mixL _ _ i | mixR _ _ i =>
    intro S; simp [LKStar.Weak.Marked.Context.plug,back,ctxB,Context.plug,i]

/-- The count is constant above each root. -/
def Flat (Δ : LKStar.Perm.ASeq) (S : Addr → ℕ) : Prop :=
  ∀ r z, Δ r ≠ none → r <:+ z → S z = S r

lemma Flat.un {r : LKStar.Perm.URule} (g : LKStar.Weak.Marked.MGood (.un r x p))
    (h : Flat (LKStar.Weak.Marked.MPT.un r x p).concl S) : Flat p.concl S := by
  intro i z m s
  by_cases n : i ∈ r.digits.map (· :: x)
  · obtain ⟨d,-,rfl⟩ := List.mem_map.mp n
    have hx : (LKStar.Weak.Marked.MPT.un r x p).concl x ≠ none := by
      simpa [LKStar.Weak.Marked.MPT.concl,LKStar.Perm.unOp] using g.1.2.1
    rw [h x z hx ((List.suffix_cons d x).trans s),h x _ hx (List.suffix_cons d x)]
  · exact h i z (LKStar.Weak.Marked.wconcl_un_ne_none_of m n g.1.2.2) s

lemma Flat.wk {A : LKStar.Formula} (h : Flat (LKStar.Weak.Marked.MPT.wk x A p).concl S) :
    Flat p.concl S := by
  intro i z m s
  refine h i z ?_ s
  by_cases e : i = x <;> simp [LKStar.Weak.Marked.MPT.concl,LKStar.Weak.addRoot,e,m]

lemma Flat.mix (h : Flat (LKStar.Weak.Marked.MPT.mix p q).concl S) :
    Flat p.concl S ∧ Flat q.concl S := by
  constructor <;> refine fun i z m s => h i z ?_ s <;>
    simp [LKStar.Weak.Marked.MPT.concl,LKStar.Perm.mixOp,Option.or_eq_none_iff,m]

lemma Flat.and (g : LKStar.Weak.Marked.MGood (.and x p q))
    (h : Flat (LKStar.Weak.Marked.MPT.and x p q).concl S) :
    Flat p.concl S ∧ Flat q.concl S := by
  have hx : (LKStar.Weak.Marked.MPT.and x p q).concl x ≠ none := by
    simpa [LKStar.Weak.Marked.MPT.concl,LKStar.Perm.andOp] using
      LKStar.Weak.Marked.andSeq_live g.1.2.2.1 g.1.2.2.2.1
  have key (i z : Addr) (m : p.concl i ≠ none ∨ q.concl i ≠ none) (s : i <:+ z) : S z = S i := by
    by_cases a : i = 0 :: x
    · subst a
      rw [h x z hx ((List.suffix_cons 0 x).trans s),h x _ hx (List.suffix_cons 0 x)]
    by_cases b : i = 1 :: x
    · subst b
      rw [h x z hx ((List.suffix_cons 1 x).trans s),h x _ hx (List.suffix_cons 1 x)]
    have c : i ≠ x := by
      rintro rfl; exact m.elim (· g.1.2.2.2.2.1) (· g.1.2.2.2.2.2.1)
    refine h i z ?_ s
    simp only [LKStar.Weak.Marked.MPT.concl,LKStar.Perm.andOp,a,b,c,ite_false,ne_eq,
      Option.or_eq_none_iff]
    tauto
  exact ⟨fun i z m => key i z (.inl m),fun i z m => key i z (.inr m)⟩

lemma Flat.mark (g : LKStar.Weak.Marked.MGood (.mark x p)) (h : Flat p.concl S) :
    Flat p.concl (bump S x) := by
  intro i z m s
  by_cases a : x <:+ z
  · have e : x = i := by
      rcases List.suffix_or_suffix_of_suffix a s with k | k
      · exact g.2 _ _ g.1.2 m k
      · exact (g.2 _ _ m g.1.2 k).symm
    subst e
    simp [bump,a,h x z m s]
  · have : ¬ x <:+ i := fun k => a (k.trans s)
    simp [bump,a,this,h i z m s]

lemma flat_zero : Flat Δ fun _ => 0 := fun _ _ _ _ => rfl

/-- The hole of a context inherits both conditions. -/
theorem ctx_inherit (C : LKStar.Weak.Marked.Context) : ∀ S : Addr → ℕ,
    LKStar.Weak.Marked.MGood (C.plug t) → Fit (C.plug t).concl → Flat (C.plug t).concl S →
    Fit t.concl ∧ Flat t.concl (ctxB S C).2 := by
  induction C with
  | hole => exact fun _ _ h k => ⟨h,k⟩
  | wk x A C i =>
    intro S g h k
    obtain ⟨a,b⟩ := i S g.wk (h.wk g.1).1 k.wk
    exact ⟨a,by unfold ctxB; split_ifs <;> exact b⟩
  | un r x C i =>
    intro S g h k
    obtain ⟨a,b⟩ := i S g.un (h.un g.1).1 (k.un g)
    exact ⟨a,by unfold ctxB; split_ifs <;> exact b⟩
  | mark x C i =>
    intro S g h k
    by_cases l : Low x
    · obtain ⟨a,b⟩ := i S g.mark h k
      exact ⟨a,by simpa [ctxB,l] using b⟩
    · obtain ⟨a,b⟩ := i (bump S x) g.mark h (k.mark g)
      exact ⟨a,by simpa [ctxB,l] using b⟩
  | andL x C q i => exact fun S g h k => i S g.and.1 (h.and g.1).2.1 (k.and g).1
  | andR x p C i => exact fun S g h k => i S g.and.2 (h.and g.1).2.2 (k.and g).2
  | mixL C q i => exact fun S g h k => i S g.mix.1 (h.mix g.1).1 k.mix.1
  | mixR p C i => exact fun S g h k => i S g.mix.2 (h.mix g.1).2 k.mix.2

/-! ## Counts and addresses -/

lemma back_congr (t : LP) : ∀ S S' : Addr → ℕ, (∀ z, t.Occurs z → S z = S' z) →
    back S t = back S' t := by
  induction t with
  | ax a b n =>
    intro S S' h
    cases n with
    | zero => simp only [back,h b (.inr rfl)]
    | succ => rfl
  | star => exact fun _ _ _ => rfl
  | un _ _ _ i | wk _ _ _ i =>
    intro S S' h
    simp only [back,i S S' fun z o => h z (.inr o)]
  | mark x p i =>
    intro S S' h
    by_cases l : Low x
    · simp only [back,l,ite_true,i S S' h]
    · simp only [back,l,ite_false]
      refine i _ _ fun z o => ?_
      simp only [bump,h z o]
  | mix _ _ i j =>
    intro S S' h
    simp only [back,i S S' fun z o => h z (.inl o),j S S' fun z o => h z (.inr o)]
  | and _ _ _ i j =>
    intro S S' h
    simp only [back,i S S' fun z o => h z (.inr (.inl o)),j S S' fun z o => h z (.inr (.inr o))]

/-- Readdressing. The original addresses move by `σ'`. The extra ones keep their order and
their count. -/
theorem back_readdress {σ σ' : Addr → Addr} (t : LP) : ∀ S S₀ : Addr → ℕ, t.WF → Fit t.concl →
    (∀ z, t.Occurs z → Low z → σ z = σ' z.dropLast ++ [0]) →
    (∀ z, t.Occurs z → ¬ Low z → ¬ Low (σ z)) →
    (∀ u z, t.Occurs u → t.Occurs z → ¬ Low u → ¬ Low z → (σ u <:+ σ z ↔ u <:+ z)) →
    (∀ z, t.Occurs z → ¬ Low z → S (σ z) = S₀ z) →
    back S (t.readdress σ) = (back S₀ t).readdress σ' := by
  induction t with
  | ax a b n =>
    intro S S₀ w h low side ord cnt
    obtain ⟨la,h⟩ := h.ax w
    rcases h with ⟨rfl,sb⟩ | ⟨m,rfl,lb⟩
    · simp only [LKStar.Weak.Marked.MPT.readdress,back,dots_readdress,cnt b (.inr rfl) sb.not_low,
        low a (.inl rfl) la,List.dropLast_concat]
    · simp only [LKStar.Weak.Marked.MPT.readdress,back,MPT.readdress,low a (.inl rfl) la,
        low b (.inr rfl) lb,List.dropLast_concat]
  | star => exact fun _ _ _ _ _ _ _ _ => rfl
  | un r x p i =>
    intro S S₀ w h low side ord cnt
    have e := i S S₀ w.1 (h.un w).1 (fun z o => low z (.inr o)) (fun z o => side z (.inr o))
      (fun u z o k => ord u z (.inr o) (.inr k)) fun z o => cnt z (.inr o)
    by_cases l : Low x
    · have m := low x (.inl rfl) l
      simp only [LKStar.Weak.Marked.MPT.readdress,m,back_un (low_mk _),back_un l,MPT.readdress,e,
        List.dropLast_concat]
    · simp only [LKStar.Weak.Marked.MPT.readdress,back_un' (side x (.inl rfl) l),back_un' l,e]
  | wk x A p i =>
    intro S S₀ w h low side ord cnt
    have e := i S S₀ w.1 (h.wk w).1 (fun z o => low z (.inr o)) (fun z o => side z (.inr o))
      (fun u z o k => ord u z (.inr o) (.inr k)) fun z o => cnt z (.inr o)
    by_cases l : Low x
    · have m := low x (.inl rfl) l
      simp only [LKStar.Weak.Marked.MPT.readdress,m,back_wk (low_mk _),back_wk l,MPT.readdress,e,
        List.dropLast_concat]
    · simp only [LKStar.Weak.Marked.MPT.readdress,back_wk' (side x (.inl rfl) l),back_wk' l,e]
  | mark x p i =>
    intro S S₀ w h low side ord cnt
    have ox : p.Occurs x := LKStar.Weak.Marked.MPT.occurs_of_concl w.2
    by_cases l : Low x
    · have m := low x ox l
      simp only [LKStar.Weak.Marked.MPT.readdress,m,back_mark (low_mk _),back_mark l,MPT.readdress,
        List.dropLast_concat]
      rw [i S S₀ w.1 h low side ord cnt]
    · simp only [LKStar.Weak.Marked.MPT.readdress,back_mark' (side x ox l),back_mark' l]
      refine i _ _ w.1 h low side ord fun z o k => ?_
      simp only [bump,ord x z ox o l k,cnt z o k]
  | mix p q i j =>
    intro S S₀ w h low side ord cnt
    simp only [LKStar.Weak.Marked.MPT.readdress,back,MPT.readdress]
    rw [i S S₀ w.1 (h.mix w).1 (fun z o => low z (.inl o)) (fun z o => side z (.inl o))
      (fun u z o k => ord u z (.inl o) (.inl k)) fun z o => cnt z (.inl o),
      j S S₀ w.2.1 (h.mix w).2 (fun z o => low z (.inr o)) (fun z o => side z (.inr o))
      (fun u z o k => ord u z (.inr o) (.inr k)) fun z o => cnt z (.inr o)]
  | and x p q i j =>
    intro S S₀ w h low side ord cnt
    obtain ⟨l,hp,hq⟩ := h.and w
    simp only [LKStar.Weak.Marked.MPT.readdress,back,MPT.readdress,low x (.inl rfl) l,
      List.dropLast_concat]
    rw [i S S₀ w.1 hp (fun z o => low z (.inr (.inl o))) (fun z o => side z (.inr (.inl o)))
      (fun u z o k => ord u z (.inr (.inl o)) (.inr (.inl k))) fun z o => cnt z (.inr (.inl o)),
      j S S₀ w.2.1 hq (fun z o => low z (.inr (.inr o))) (fun z o => side z (.inr (.inr o)))
      (fun u z o k => ord u z (.inr (.inr o)) (.inr (.inr k))) fun z o => cnt z (.inr (.inr o))]

end PWS.LKStar.Units.Structural.G13.Away
