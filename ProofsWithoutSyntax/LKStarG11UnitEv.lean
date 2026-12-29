import ProofsWithoutSyntax.LKStarUnitRawFamily
import ProofsWithoutSyntax.LKStarG11SmallFamily

/-! # G11-b: truth values of the roots of a full proof with units

`Vl` fixes which ends of an axiom count (`L`), which weakened literals count (`W`) and whether a
conjunction needs both conjuncts. `ev v t z` is the value of the root `z` of `t`. No link is
followed, so the values are compositional. `T` is the value of ⊤ in an axiom. A weakened constant
has value false. The rotations, the expansions, D and O1–O4 keep them
(`Local values`), and `ev_upper`, `ev_lower` bound them by the formula at the root. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Weak.Full

open PWS.LKStar.Units PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm

variable {p q t u h ρ : FPT} {x y z a b c : Addr} {A B C D : Formula} {Γ : ASeq} {r : URule}

namespace Val

structure Vl where
  both : Bool
  L : ℕ → Bool → Prop
  W : ℕ → Bool → Prop
  T : Prop
  le : ∀ n b, W n b → L n b

variable (v : Vl)

/-- The value of a conjunction. -/
def Vl.op (P Q : Prop) : Prop := if v.both then P ∧ Q else P ∨ Q

/-- The value of a formula. -/
def Vl.val (τ : Prop) (f : ℕ → Bool → Prop) : Formula → Prop
  | .lit n b => f n b
  | .top => τ
  | .bot => False
  | .conj A B => v.op (val τ f A) (val τ f B)
  | .disj A B => val τ f A ∨ val τ f B

def Vl.w (A : Formula) : Prop := v.val False v.W A
def Vl.s (A : Formula) : Prop := v.val v.T v.L A

/-- The value written by a unary rule. -/
def Vl.rv (x : Addr) (N : Addr → Prop) : URule → Prop
  | .or₀ B => N (0::x) ∨ v.w B
  | .or₁ A => v.w A ∨ N (1::x)
  | .or₂ => N (0::x) ∨ N (1::x)
  | .ctr => N (2::x) ∨ N (3::x)

def ev : FPT → Addr → Prop
  | .one a, z => z = a ∧ v.T
  | .ax a c n, z => (z = a ∧ v.L n false) ∨ (z = c ∧ v.L n true)
  | .ident a c A, z => (z = a ∧ v.s A) ∨ (z = c ∧ v.s A.dual)
  | .un r x t, z => (z = x ∧ v.rv x (ev t) r) ∨ (z ≠ x ∧ z ∉ Inputs r x ∧ ev t z)
  | .and x p q, z => (z = x ∧ v.op (ev p (0::x)) (ev q (1::x))) ∨
      (z ≠ x ∧ z ≠ 0::x ∧ z ≠ 1::x ∧ (ev p z ∨ ev q z))
  | .mix p q, z => ev p z ∨ ev q z
  | .wk x A t, z => (z = x ∧ v.w A) ∨ (z ≠ x ∧ ev t z)
  | .star, _ => False
  | .mark _ t, z => ev t z

variable {v}

lemma op_mono {P Q P' Q' : Prop} (f : P → P') (g : Q → Q') (h : v.op P Q) : v.op P' Q' := by
  unfold Vl.op at *; split_ifs at * <;> tauto

lemma val_mono {τ τ' : Prop} (t : τ → τ') {f g : ℕ → Bool → Prop} (h : ∀ n b, f n b → g n b) :
    v.val τ f A → v.val τ' g A := by
  induction A with
  | lit => exact h _ _
  | top => exact t
  | bot => exact id
  | conj _ _ i j => exact op_mono i j
  | disj _ _ i j => exact Or.imp i j

lemma w_le : v.w A → v.s A := val_mono False.elim v.le

/-- Only roots have a value. -/
lemma ev_live (w : t.WF) (e : ev v t z) : t.concl z ≠ none := by
  induction t generalizing z with
  | one a =>
    rcases e with ⟨rfl,-⟩
    simp [FPT.concl,oneOp]
  | ax a c n =>
    by_cases k : z = a
    · simp [FPT.concl,axOp,k]
    · rcases e with ⟨rfl,-⟩ | ⟨rfl,-⟩
      · exact (k rfl).elim
      · simp [FPT.concl,axOp,k]
  | ident a c A =>
    by_cases k : z = a
    · simp [FPT.concl,axOp,k]
    · rcases e with ⟨rfl,-⟩ | ⟨rfl,-⟩
      · exact (k rfl).elim
      · simp [FPT.concl,axOp,k]
  | un r x t i =>
    rcases e with ⟨rfl,-⟩ | ⟨n,m,e⟩
    · simpa [FPT.concl] using w.2.1
    · simp only [FPT.concl]; rw [unOp_of_ne _ _ n m]; exact i w.1 e
  | and x p q i j =>
    rcases e with ⟨rfl,-⟩ | ⟨n,n₀,n₁,e⟩
    · simp only [FPT.concl,andOp_self]; exact andSeq_live w.2.2.1 w.2.2.2.1
    · rw [and_concl_of_ne n n₀ n₁]
      rcases e with e | e
      · have := i w.1 e; cases h : p.concl z <;> simp_all
      · have := j w.2.1 e; cases h : p.concl z <;> simp_all
  | mix p q i j =>
    rcases e with e | e
    · exact mix_ne_none_left (i w.1 e)
    · exact mix_ne_none_right (j w.2.1 e)
  | wk x A t i =>
    by_cases k : z = x
    · simp [FPT.concl,addRoot,k]
    · rcases e with ⟨e,-⟩ | ⟨-,e⟩
      · exact (k e).elim
      · simpa [FPT.concl,addRoot,k] using i w.1 e
  | star => exact e.elim
  | mark _ _ i => exact i w.1 e

lemma ev_none (w : t.WF) (e : t.concl z = none) : ¬ ev v t z := fun k => ev_live w k e

lemma occ_live (e : t.concl z ≠ none) : t.Occurs z := by
  induction t with
  | one a =>
    simp only [FPT.concl,oneOp] at e
    split_ifs at e with h
    exacts [h,(e rfl).elim]
  | ax a c n | ident a c A =>
    simp only [FPT.concl,axOp] at e
    split_ifs at e with h₁ h₂
    exacts [.inl h₁,.inr h₂,(e rfl).elim]
  | star => exact (e rfl).elim
  | mark _ _ i => exact i e
  | wk x A t i =>
    by_cases k : z = x
    · exact .inl k
    · exact .inr (i (by simpa [FPT.concl,addRoot,k] using e))
  | mix p q i j =>
    cases hp : p.concl z with
    | some => exact .inl (i (by simp [hp]))
    | none => exact .inr (j (by simpa [FPT.concl,mixOp,hp] using e))
  | un r x t i =>
    by_cases k : z = x
    · exact .inl k
    by_cases m : z ∈ Inputs r x
    · simp only [FPT.concl] at e; rw [unOp_input _ _ m] at e; exact (e rfl).elim
    · simp only [FPT.concl] at e; rw [unOp_of_ne _ _ k m] at e; exact .inr (i e)
  | and x p q i j =>
    by_cases k : z = x
    · exact .inl k
    by_cases k₀ : z = 0::x
    · subst k₀; simp [FPT.concl,andOp] at e
    by_cases k₁ : z = 1::x
    · subst k₁; simp [FPT.concl,andOp] at e
    rw [and_concl_of_ne k k₀ k₁] at e
    cases hp : p.concl z with
    | some => exact .inr (.inl (i (by simp [hp])))
    | none => exact .inr (.inr (j (by simpa [hp] using e)))

/-! ## Contexts -/

lemma ev_plug (C : Context) (e : ev v p = ev v q) : ev v (C.plug p) = ev v (C.plug q) := by
  induction C with
  | hole => exact e
  | _ => rename_i i; funext z; simp only [Context.plug,ev,i]

/-! ## Readdressing -/

lemma ev_readdress {σ : Addr → Addr} (w : t.WF)
    (k : ∀ y, t.Principals y → ∀ d, σ (d::y) = d :: σ y)
    (inj : ∀ y z, t.Occurs y → t.Occurs z → σ y = σ z → y = z) (z : Addr) :
    ev v (t.readdress σ) z ↔ ∃ y, σ y = z ∧ ev v t y := by
  induction t generalizing z with
  | one a =>
    simp only [FPT.readdress,ev]
    constructor
    · rintro ⟨rfl,e⟩; exact ⟨a,rfl,rfl,e⟩
    · rintro ⟨y,rfl,rfl,e⟩; exact ⟨rfl,e⟩
  | ax a c n | ident a c A =>
    simp only [FPT.readdress,ev]
    constructor
    · rintro (⟨rfl,e⟩ | ⟨rfl,e⟩)
      · exact ⟨a,rfl,.inl ⟨rfl,e⟩⟩
      · exact ⟨c,rfl,.inr ⟨rfl,e⟩⟩
    · rintro ⟨y,rfl,(⟨rfl,e⟩ | ⟨rfl,e⟩)⟩
      · exact .inl ⟨rfl,e⟩
      · exact .inr ⟨rfl,e⟩
  | star => simp [FPT.readdress,ev]
  | mark x t i => exact i w.1 k inj z
  | mix p q i j =>
    have I := i w.1 (fun y m => k y (.inl m)) (fun y z a b => inj y z (.inl a) (.inl b)) z
    have J := j w.2.1 (fun y m => k y (.inr m)) (fun y z a b => inj y z (.inr a) (.inr b)) z
    simp only [FPT.readdress,ev,I,J]
    constructor
    · rintro (⟨y,e,f⟩ | ⟨y,e,f⟩)
      exacts [⟨y,e,.inl f⟩,⟨y,e,.inr f⟩]
    · rintro ⟨y,e,f | f⟩
      exacts [.inl ⟨y,e,f⟩,.inr ⟨y,e,f⟩]
  | wk x A t i =>
    have I := i w.1 k (fun y z a b => inj y z (.inr a) (.inr b)) z
    simp only [FPT.readdress,ev,I]
    constructor
    · rintro (⟨rfl,e⟩ | ⟨n,y,rfl,f⟩)
      · exact ⟨x,rfl,.inl ⟨rfl,e⟩⟩
      · exact ⟨y,rfl,.inr ⟨by rintro rfl; exact n rfl,f⟩⟩
    · rintro ⟨y,rfl,(⟨rfl,e⟩ | ⟨n,f⟩)⟩
      · exact .inl ⟨rfl,e⟩
      · exact .inr ⟨fun e => n (inj _ _ (.inr (occ_live (ev_live w.1 f))) (.inl rfl) e),
          y,rfl,f⟩
  | un r x t i =>
    have I := i w.1 (fun y m => k y (.inr m)) (fun y z a b => inj y z (.inr a) (.inr b))
    have occ {d} (hd : d ∈ r.digits) : t.Occurs (d::x) :=
      occ_live (r.finput_ne_none w.2.1 (mem_inputs.mpr ⟨d,hd,rfl⟩))
    have at' {d} (hd : d ∈ r.digits) : ev v (t.readdress σ) (d::σ x) ↔ ev v t (d::x) := by
      rw [I,← k x (.inl rfl) d]
      constructor
      · rintro ⟨y,e,f⟩
        obtain rfl := inj _ _ (.inr (occ_live (ev_live w.1 f))) (.inr (occ hd)) e
        exact f
      · exact fun f => ⟨_,rfl,f⟩
    have R : v.rv (σ x) (ev v (t.readdress σ)) r ↔ v.rv x (ev v t) r := by
      cases r with
      | or₀ => exact or_congr_left (at' (by simp [URule.digits]))
      | or₁ => exact or_congr_right (at' (by simp [URule.digits]))
      | or₂ | ctr => exact or_congr (at' (by simp [URule.digits])) (at' (by simp [URule.digits]))
    simp only [FPT.readdress,ev,R,I]
    constructor
    · rintro (⟨rfl,e⟩ | ⟨n,m,y,rfl,f⟩)
      · exact ⟨x,rfl,.inl ⟨rfl,e⟩⟩
      · refine ⟨y,rfl,.inr ⟨by rintro rfl; exact n rfl,fun g => m ?_,f⟩⟩
        obtain ⟨d,hd,rfl⟩ := mem_inputs.mp g
        exact mem_inputs.mpr ⟨d,hd,(k x (.inl rfl) d)⟩
    · rintro ⟨y,rfl,(⟨rfl,e⟩ | ⟨n,m,f⟩)⟩
      · exact .inl ⟨rfl,e⟩
      · have o := occ_live (ev_live w.1 f)
        refine .inr ⟨fun e => n (inj _ _ (.inr o) (.inl rfl) e),fun g => m ?_,y,rfl,f⟩
        obtain ⟨d,hd,e⟩ := mem_inputs.mp g
        rw [← k x (.inl rfl) d] at e
        exact mem_inputs.mpr ⟨d,hd,inj _ _ (.inr o) (.inr (occ hd)) e⟩
  | and x p q i j =>
    have I := i w.1 (fun y m => k y (.inr (.inl m)))
      (fun y z a b => inj y z (.inr (.inl a)) (.inr (.inl b)))
    have J := j w.2.1 (fun y m => k y (.inr (.inr m)))
      (fun y z a b => inj y z (.inr (.inr a)) (.inr (.inr b)))
    have o₀ : p.Occurs (0::x) := occ_live w.2.2.1
    have o₁ : q.Occurs (1::x) := occ_live w.2.2.2.1
    have R₀ : ev v (p.readdress σ) (0::σ x) ↔ ev v p (0::x) := by
      rw [I,← k x (.inl rfl) 0]
      constructor
      · rintro ⟨y,e,f⟩
        obtain rfl := inj _ _ (.inr (.inl (occ_live (ev_live w.1 f)))) (.inr (.inl o₀)) e
        exact f
      · exact fun f => ⟨_,rfl,f⟩
    have R₁ : ev v (q.readdress σ) (1::σ x) ↔ ev v q (1::x) := by
      rw [J,← k x (.inl rfl) 1]
      constructor
      · rintro ⟨y,e,f⟩
        obtain rfl := inj _ _ (.inr (.inr (occ_live (ev_live w.2.1 f)))) (.inr (.inr o₁)) e
        exact f
      · exact fun f => ⟨_,rfl,f⟩
    simp only [FPT.readdress,ev,R₀,R₁,I,J]
    constructor
    · rintro (⟨rfl,e⟩ | ⟨n,n₀,n₁,⟨y,rfl,f⟩ | ⟨y,rfl,f⟩⟩)
      · exact ⟨x,rfl,.inl ⟨rfl,e⟩⟩
      · exact ⟨y,rfl,.inr ⟨by rintro rfl; exact n rfl,
          by rintro rfl; exact n₀ (k x (.inl rfl) 0),by rintro rfl; exact n₁ (k x (.inl rfl) 1),
          .inl f⟩⟩
      · exact ⟨y,rfl,.inr ⟨by rintro rfl; exact n rfl,
          by rintro rfl; exact n₀ (k x (.inl rfl) 0),by rintro rfl; exact n₁ (k x (.inl rfl) 1),
          .inr f⟩⟩
    · rintro ⟨y,rfl,(⟨rfl,e⟩ | ⟨n,n₀,n₁,f⟩)⟩
      · exact .inl ⟨rfl,e⟩
      · have o : p.Occurs y ∨ q.Occurs y := f.imp (fun f => occ_live (ev_live w.1 f))
          fun f => occ_live (ev_live w.2.1 f)
        refine .inr ⟨fun e => n (inj _ _ (.inr o) (.inl rfl) e),
          fun e => n₀ (inj _ _ (.inr o) (.inr (.inl o₀)) (e.trans (k x (.inl rfl) 0).symm)),
          fun e => n₁ (inj _ _ (.inr o) (.inr (.inr o₁)) (e.trans (k x (.inl rfl) 1).symm)),?_⟩
        exact f.imp (fun f => ⟨y,rfl,f⟩) fun f => ⟨y,rfl,f⟩

lemma ev_equiv {σ : Addr ≃ Addr} (w : t.WF)
    (k : ∀ y, t.Principals y → ∀ d, σ (d::y) = d :: σ y) (z : Addr) :
    ev v (t.readdress σ) z ↔ ev v t (σ.symm z) := by
  rw [ev_readdress w k fun _ _ _ _ e => σ.injective e]
  constructor
  · rintro ⟨y,rfl,f⟩; simpa using f
  · exact fun f => ⟨_,by simp,f⟩

/-! ## Bounds by the formula -/

/-- A weakened formula of the same shape gives a lower bound. -/
lemma ev_lower (w : t.WF) (e : t.concl z = some A) (k : v.w A) : ev v t z := by
  induction t generalizing z A with
  | one a =>
    simp only [FPT.concl,oneOp] at e
    split_ifs at e with h <;> cases e
    exact k.elim
  | ax a c n =>
    simp only [FPT.concl,axOp] at e
    split_ifs at e with h₁ h₂ <;> cases e
    · exact .inl ⟨h₁,v.le _ _ k⟩
    · exact .inr ⟨h₂,v.le _ _ k⟩
  | ident a c B =>
    simp only [FPT.concl,axOp] at e
    split_ifs at e with h₁ h₂ <;> cases e
    · exact .inl ⟨h₁,w_le k⟩
    · exact .inr ⟨h₂,w_le k⟩
  | star => cases e
  | mark _ _ i => exact i w.1 e k
  | wk x B t i =>
    by_cases n : z = x
    · simp only [FPT.concl,addRoot,n,if_true] at e; cases e; exact .inl ⟨n,k⟩
    · exact .inr ⟨n,i w.1 (by simpa [FPT.concl,addRoot,n] using e) k⟩
  | mix p q i j =>
    simp only [FPT.concl,mixOp] at e
    cases hp : p.concl z with
    | some B => rw [hp] at e; cases e; exact .inl (i w.1 hp k)
    | none => rw [hp] at e; exact .inr (j w.2.1 e k)
  | un r x t i =>
    by_cases n : z = x
    · refine .inl ⟨n,?_⟩
      subst n
      simp only [FPT.concl,unOp_self] at e
      cases r with
      | or₀ B =>
        simp only [URule.fseq,Option.map_eq_some_iff] at e
        obtain ⟨D,h₀,rfl⟩ := e
        exact k.imp_left (i w.1 h₀)
      | or₁ B =>
        simp only [URule.fseq,Option.map_eq_some_iff] at e
        obtain ⟨D,h₀,rfl⟩ := e
        exact k.imp_right (i w.1 h₀)
      | or₂ =>
        obtain ⟨D,E,h₀,h₁,rfl⟩ := or2_fseq_some e
        exact k.imp (i w.1 h₀) (i w.1 h₁)
      | ctr =>
        obtain ⟨D,h₂,h₃⟩ := fctr_seq_ne_none w.2.1
        rw [fctr_seq_eq h₂ h₃] at e; cases e
        exact .inl (i w.1 h₂ k)
    · by_cases m : z ∈ Inputs r x
      · simp only [FPT.concl] at e; rw [unOp_input _ _ m] at e; cases e
      · simp only [FPT.concl] at e; rw [unOp_of_ne _ _ n m] at e
        exact .inr ⟨n,m,i w.1 e k⟩
  | and x p q i j =>
    by_cases n : z = x
    · refine .inl ⟨n,?_⟩
      subst n
      obtain ⟨D,hD⟩ := Option.ne_none_iff_exists'.mp w.2.2.1
      obtain ⟨E,hE⟩ := Option.ne_none_iff_exists'.mp w.2.2.2.1
      simp only [FPT.concl,andOp_self,andSeq,andV,hD,hE] at e
      cases e
      exact op_mono (i w.1 hD) (j w.2.1 hE) k
    by_cases n₀ : z = 0::x
    · subst n₀; simp [FPT.concl,andOp] at e
    by_cases n₁ : z = 1::x
    · subst n₁; simp [FPT.concl,andOp] at e
    rw [and_concl_of_ne n n₀ n₁] at e
    refine .inr ⟨n,n₀,n₁,?_⟩
    cases hp : p.concl z with
    | some B => rw [hp] at e; cases e; exact .inl (i w.1 hp k)
    | none => rw [hp] at e; exact .inr (j w.2.1 e k)

/-- A literal occurs in the formula. -/
def Leafs (n : ℕ) (b : Bool) : Formula → Prop
  | .lit m c => m = n ∧ c = b
  | .top | .bot => False
  | .conj A B | .disj A B => Leafs n b A ∨ Leafs n b B

/-- A literal occurs in the sequent. -/
def Avail (Γ : ASeq) (n : ℕ) (b : Bool) : Prop := ∃ z A, Γ z = some A ∧ Leafs n b A

lemma leafs_dual {n : ℕ} {b : Bool} : Leafs n b A.dual ↔ Leafs n (!b) A := by
  induction A with
  | lit m c => cases b <;> cases c <;> simp [Formula.dual,Leafs]
  | top | bot => exact Iff.rfl
  | conj _ _ i j | disj _ _ i j => exact or_congr i j

lemma val_leafs {τ : Prop} {f g : ℕ → Bool → Prop} (h : ∀ n b, Leafs n b A → f n b → g n b) :
    v.val τ f A → v.val τ g A := by
  induction A with
  | lit => exact h _ _ ⟨rfl,rfl⟩
  | top | bot => exact id
  | conj _ _ i j => exact op_mono (i fun n b m => h n b (Or.inl m)) (j fun n b m => h n b (Or.inr m))
  | disj _ _ i j => exact Or.imp (i fun n b m => h n b (Or.inl m)) (j fun n b m => h n b (Or.inr m))

/-- The literals that can count in a proof of `Γ`: a counting end of an axiom needs the dual
literal in the sequent. -/
def Vl.cap (v : Vl) (Γ : ASeq) (n : ℕ) (b : Bool) : Prop := v.W n b ∨ (v.L n b ∧ Avail Γ n (!b))

lemma avail_un {n : ℕ} {b : Bool} (w : (FPT.un r x t).WF) (h : Avail t.concl n b) :
    Avail (FPT.un r x t).concl n b := by
  obtain ⟨z,A,e,l⟩ := h
  by_cases m : z ∈ Inputs r x
  · have s : ∃ B, r.fseq x t.concl = some B ∧ Leafs n b B := by
      cases r with
      | or₀ B =>
        obtain rfl := List.mem_singleton.mp m
        exact ⟨.disj A B,by simp only [URule.fseq,e]; rfl,Or.inl l⟩
      | or₁ B =>
        obtain rfl := List.mem_singleton.mp m
        exact ⟨.disj B A,by simp only [URule.fseq,e]; rfl,Or.inr l⟩
      | or₂ =>
        obtain ⟨F,hF⟩ := Option.ne_none_iff_exists'.mp w.2.1
        obtain ⟨D,E,h₀,h₁,rfl⟩ := or2_fseq_some hF
        refine ⟨_,hF,?_⟩
        rcases List.mem_cons.mp m with rfl | m
        · rw [h₀] at e; cases e; exact Or.inl l
        · obtain rfl := List.mem_singleton.mp m; rw [h₁] at e; cases e; exact Or.inr l
      | ctr =>
        obtain ⟨D,h₂,h₃⟩ := fctr_seq_ne_none w.2.1
        refine ⟨D,fctr_seq_eq h₂ h₃,?_⟩
        rcases List.mem_cons.mp m with rfl | m
        · rw [h₂] at e; cases e; exact l
        · obtain rfl := List.mem_singleton.mp m; rw [h₃] at e; cases e; exact l
    obtain ⟨B,f,g⟩ := s
    exact ⟨x,B,by simpa [FPT.concl] using f,g⟩
  · have k : z ≠ x := by rintro rfl; rw [w.2.2] at e; cases e
    exact ⟨z,A,by simp only [FPT.concl]; rw [unOp_of_ne _ _ k m]; exact e,l⟩

lemma avail_wk {n : ℕ} {b : Bool} (w : (FPT.wk x B t).WF) (h : Avail t.concl n b) :
    Avail (FPT.wk x B t).concl n b := by
  obtain ⟨z,A,e,l⟩ := h
  have k : z ≠ x := by rintro rfl; rw [w.2] at e; cases e
  exact ⟨z,A,by simp [FPT.concl,addRoot,k,e],l⟩

lemma avail_andL {n : ℕ} {b : Bool} (w : (FPT.and x p q).WF) (h : Avail p.concl n b) :
    Avail (FPT.and x p q).concl n b := by
  obtain ⟨z,A,e,l⟩ := h
  obtain ⟨E,hE⟩ := Option.ne_none_iff_exists'.mp w.2.2.2.1
  by_cases k₀ : z = 0::x
  · subst k₀
    exact ⟨x,.conj A E,by simp [FPT.concl,andSeq,andV,e,hE],Or.inl l⟩
  have k : z ≠ x := by rintro rfl; rw [w.2.2.2.2.1] at e; cases e
  have k₁ : z ≠ 1::x := by
    rintro rfl; rcases w.2.2.2.2.2.2 (1::x) with f | f
    · rw [f] at e; cases e
    · exact w.2.2.2.1 f
  exact ⟨z,A,by rw [and_concl_of_ne k k₀ k₁,e]; rfl,l⟩

lemma avail_andR {n : ℕ} {b : Bool} (w : (FPT.and x p q).WF) (h : Avail q.concl n b) :
    Avail (FPT.and x p q).concl n b := by
  obtain ⟨z,A,e,l⟩ := h
  obtain ⟨E,hE⟩ := Option.ne_none_iff_exists'.mp w.2.2.1
  by_cases k₁ : z = 1::x
  · subst k₁
    exact ⟨x,.conj E A,by simp [FPT.concl,andSeq,andV,e,hE],Or.inr l⟩
  have k : z ≠ x := by rintro rfl; rw [w.2.2.2.2.2.1] at e; cases e
  have o : p.concl z = none := (w.2.2.2.2.2.2 z).resolve_right (by simp [e])
  have k₀ : z ≠ 0::x := by rintro rfl; exact w.2.2.1 o
  exact ⟨z,A,by rw [and_concl_of_ne k k₀ k₁,o,e]; rfl,l⟩

lemma cap_mono {Γ Δ : ASeq} (h : ∀ n b, Avail Γ n b → Avail Δ n b) (n b) :
    v.cap Γ n b → v.cap Δ n b := Or.imp_right (And.imp_right (h _ _))

/-- **Upper bound.** Only the literals with a possible partner count. -/
lemma ev_upper (w : t.WF) (k : ev v t z) :
    ∃ A, t.concl z = some A ∧ v.val v.T (v.cap t.concl) A := by
  induction t generalizing z with
  | one a =>
    obtain ⟨rfl,l⟩ := k
    exact ⟨.top,by simp [FPT.concl,oneOp],l⟩
  | ax a c n =>
    have ca : (FPT.ax a c n).concl a = some (.lit n false) := by simp [FPT.concl,axOp]
    have cc : (FPT.ax a c n).concl c = some (.lit n true) := by
      simp [FPT.concl,axOp,show c ≠ a from Ne.symm w]
    rcases k with ⟨rfl,l⟩ | ⟨rfl,l⟩
    · exact ⟨_,ca,.inr ⟨l,_,_,cc,rfl,rfl⟩⟩
    · exact ⟨_,cc,.inr ⟨l,_,_,ca,rfl,rfl⟩⟩
  | ident a c A =>
    have ca : (FPT.ident a c A).concl a = some A := by simp [FPT.concl,axOp]
    have cc : (FPT.ident a c A).concl c = some A.dual := by
      simp [FPT.concl,axOp,show c ≠ a from Ne.symm w.2]
    rcases k with ⟨rfl,l⟩ | ⟨rfl,l⟩
    · exact ⟨_,ca,val_leafs (fun n b m l => .inr ⟨l,_,_,cc,leafs_dual.mpr (by simpa using m)⟩) l⟩
    · exact ⟨_,cc,val_leafs (fun n b m l => .inr ⟨l,_,_,ca,leafs_dual.mp m⟩) l⟩
  | star => exact k.elim
  | mark _ _ i => exact i w.1 k
  | wk x B t i =>
    rcases k with ⟨rfl,l⟩ | ⟨n,k⟩
    · exact ⟨B,by simp [FPT.concl,addRoot],val_mono False.elim (fun _ _ h => .inl h) l⟩
    · obtain ⟨A,e,l⟩ := i w.1 k
      exact ⟨A,by simp [FPT.concl,addRoot,n,e],val_mono id (cap_mono fun _ _ => avail_wk w) l⟩
  | mix p q i j =>
    rcases k with k | k
    · obtain ⟨A,e,l⟩ := i w.1 k
      refine ⟨A,by simp [FPT.concl,mixOp,e],val_mono id (cap_mono ?_) l⟩
      rintro n b ⟨z,B,e,l⟩; exact ⟨z,B,by simp [FPT.concl,mixOp,e],l⟩
    · obtain ⟨A,e,l⟩ := j w.2.1 k
      have o {z B} (e : q.concl z = some B) : p.concl z = none :=
        (w.2.2 z).resolve_right (by simp [e])
      refine ⟨A,by simp [FPT.concl,mixOp,e,o e],val_mono id (cap_mono ?_) l⟩
      rintro n b ⟨z,B,e,l⟩; exact ⟨z,B,by simp [FPT.concl,mixOp,e,o e],l⟩
  | un r x t i =>
    have mono {A} := val_mono (v := v) (A := A) (τ := v.T) id (cap_mono (v := v) fun n b => avail_un (n := n) (b := b) w)
    rcases k with ⟨rfl,k⟩ | ⟨n,m,k⟩
    · obtain ⟨F,hF⟩ := Option.ne_none_iff_exists'.mp w.2.1
      refine ⟨F,by simpa [FPT.concl] using hF,?_⟩
      cases r with
      | or₀ B =>
        simp only [URule.fseq,Option.map_eq_some_iff] at hF
        obtain ⟨D,h₀,rfl⟩ := hF
        refine k.imp (fun k => ?_) (val_mono False.elim fun _ _ h => .inl h)
        obtain ⟨A,e,l⟩ := i w.1 k
        rw [h₀] at e; cases e; exact mono l
      | or₁ B =>
        simp only [URule.fseq,Option.map_eq_some_iff] at hF
        obtain ⟨D,h₀,rfl⟩ := hF
        refine k.imp (val_mono False.elim fun _ _ h => .inl h) (fun k => ?_)
        obtain ⟨A,e,l⟩ := i w.1 k
        rw [h₀] at e; cases e; exact mono l
      | or₂ =>
        obtain ⟨D,E,h₀,h₁,rfl⟩ := or2_fseq_some hF
        refine k.imp (fun k => ?_) (fun k => ?_)
        · obtain ⟨A,e,l⟩ := i w.1 k
          rw [h₀] at e; cases e; exact mono l
        · obtain ⟨A,e,l⟩ := i w.1 k
          rw [h₁] at e; cases e; exact mono l
      | ctr =>
        obtain ⟨D,h₂,h₃⟩ := fctr_seq_ne_none w.2.1
        rw [fctr_seq_eq h₂ h₃] at hF; cases hF
        rcases k with k | k
        · obtain ⟨A,e,l⟩ := i w.1 k
          rw [h₂] at e; cases e; exact mono l
        · obtain ⟨A,e,l⟩ := i w.1 k
          rw [h₃] at e; cases e; exact mono l
    · obtain ⟨A,e,l⟩ := i w.1 k
      exact ⟨A,by simp only [FPT.concl]; rw [unOp_of_ne _ _ n m]; exact e,mono l⟩
  | and x p q i j =>
    have m₁ {A} := val_mono (v := v) (A := A) (τ := v.T) id (cap_mono (v := v) fun n b => avail_andL (n := n) (b := b) w)
    have m₂ {A} := val_mono (v := v) (A := A) (τ := v.T) id (cap_mono (v := v) fun n b => avail_andR (n := n) (b := b) w)
    rcases k with ⟨rfl,k⟩ | ⟨n,n₀,n₁,k⟩
    · obtain ⟨D,hD⟩ := Option.ne_none_iff_exists'.mp w.2.2.1
      obtain ⟨E,hE⟩ := Option.ne_none_iff_exists'.mp w.2.2.2.1
      refine ⟨.conj D E,by simp [FPT.concl,andSeq,andV,hD,hE],op_mono (fun k => ?_) (fun k => ?_) k⟩
      · obtain ⟨A,e,l⟩ := i w.1 k
        rw [hD] at e; cases e; exact m₁ l
      · obtain ⟨A,e,l⟩ := j w.2.1 k
        rw [hE] at e; cases e; exact m₂ l
    · rcases k with k | k
      · obtain ⟨A,e,l⟩ := i w.1 k
        exact ⟨A,by rw [and_concl_of_ne n n₀ n₁,e]; rfl,m₁ l⟩
      · obtain ⟨A,e,l⟩ := j w.2.1 k
        have o := (w.2.2.2.2.2.2 z).resolve_right (by simp [e])
        exact ⟨A,by rw [and_concl_of_ne n n₀ n₁,o,e]; rfl,m₂ l⟩

end Val

end PWS.LKStar.Units.Structural.Weak.Full
