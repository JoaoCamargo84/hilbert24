import ProofsWithoutSyntax.LKStarG11ActLaws

/-! # Coloured tokens

A state follows a few axioms, the *tokens*, through a proof. It records which tokens have been
used and, for each colour of contact, the roots that the token of this colour reaches. A choice
`Col` says which contacts a unary rule may join, which pairs of contacts a conjunction may
consume, when a conjunction may consume the contacts of one premise alone, and when a root with
contacts may be marked. `Col.invariant` turns the laws of a choice into an invariant. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Syn.Need

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Weak.Marked PWS.LKStar.Weak.Marked.Free
open PWS.LKStar.Weak (addRoot Sole)
open Act (unS andS mem_unS mem_andS mem_unS_self mem_andS_self unS_comm mem_unS_child mem_andS_child
  andS_unL andS_unR input_cases)

variable {p q t : MPT} {x y z : Addr} {A B : Formula} {r r' : URule} {Γ : ASeq}

/-- An address without its leading contraction digits. -/
def base : Addr → Addr
  | 2::x => base x
  | 3::x => base x
  | x => x

@[ext] structure St (ι κ : Type) where
  S : κ → Set Addr
  U : Set ι

namespace St
variable {ι κ : Type}

/-- The colours at a root. -/
def at' (u : St ι κ) (z : Addr) : Set κ := {c | z ∈ u.S c}

def none' : St ι κ := ⟨fun _ => ∅,∅⟩

def un (r : URule) (x : Addr) (u : St ι κ) : St ι κ :=
  ⟨fun c => unS r x (u.S c) (i₀ r::x ∈ u.S c ∨ i₁ r::x ∈ u.S c),u.U⟩

def and (x : Addr) (u v : St ι κ) (o : Set κ) : St ι κ :=
  ⟨fun c => andS x (u.S c) (v.S c) (c ∈ o),u.U ∪ v.U⟩

def add (u v : St ι κ) : St ι κ := ⟨fun c => u.S c ∪ v.S c,u.U ∪ v.U⟩

def move (τ : Addr ≃ Addr) (u : St ι κ) : St ι κ := ⟨fun c => {z | τ.symm z ∈ u.S c},u.U⟩

variable {u v w : St ι κ} {o o' : Set κ}

lemma add_comm (u v : St ι κ) : u.add v = v.add u := by
  ext <;> simp [add,or_comm]

lemma at_un_self : (u.un r x).at' x = u.at' (i₀ r::x) ∪ u.at' (i₁ r::x) := by
  ext c; simp [at',un,mem_unS_self]
lemma at_un (n : z ≠ x) (a : z ≠ i₀ r::x) (b : z ≠ i₁ r::x) : (u.un r x).at' z = u.at' z := by
  ext c; simp [at',un,mem_unS n,a,b]
lemma at_un_child (i : Indep x y) (d : ℕ) : (u.un r y).at' (d::x) = u.at' (d::x) := by
  ext c; exact mem_unS_child i
lemma at_and_self : (u.and x v o).at' x = o := by
  ext c; simp [at',and,mem_andS_self]
lemma at_and (n : z ≠ x) (a : z ≠ 0::x) (b : z ≠ 1::x) :
    (u.and x v o).at' z = u.at' z ∪ v.at' z := by
  ext c; simp [at',and,mem_andS n,a,b]
lemma at_and_child (i : Indep x y) (d : ℕ) :
    (u.and y v o).at' (d::x) = u.at' (d::x) ∪ v.at' (d::x) := by
  ext c; exact mem_andS_child i
lemma at_move (τ : Addr ≃ Addr) : (u.move τ).at' (τ z) = u.at' z := by
  ext c; simp [at',move]
lemma at_move' (τ : Addr ≃ Addr) : (u.move τ).at' z = u.at' (τ.symm z) := rfl
lemma at_none : (none' : St ι κ).at' z = ∅ := by ext; simp [at',none']

lemma un_comm (i : Indep x y) : (u.un r' y).un r x = (u.un r x).un r' y := by
  ext c z
  · have a := fun d => mem_unS_child (d := d) (r := r') (u := u.S c)
      (o := i₀ r'::y ∈ u.S c ∨ i₁ r'::y ∈ u.S c) i
    have b := fun d => mem_unS_child (d := d) (r := r) (u := u.S c)
      (o := i₀ r::x ∈ u.S c ∨ i₁ r::x ∈ u.S c) i.symm
    simp only [un,a,b]
    rw [unS_comm i]
  · rfl

lemma and_unL (i : Indep x y) (a : v.at' y = ∅) (b : ∀ d, v.at' (d::y) = ∅) :
    (u.un r y).and x v o = (u.and x v o).un r y := by
  ext c z
  · have k {z} (h : v.at' z = ∅) : z ∉ v.S c := fun m => (h ▸ m : c ∈ (∅ : Set κ))
    simp only [un,and,mem_andS_child i.symm,k (b _),or_false]
    rw [andS_unL i (k a) (fun d => k (b d))]
  · rfl

lemma and_unR (i : Indep x y) (a : u.at' y = ∅) (b : ∀ d, u.at' (d::y) = ∅) :
    u.and x (v.un r y) o = (u.and x v o).un r y := by
  ext c z
  · have k {z} (h : u.at' z = ∅) : z ∉ u.S c := fun m => (h ▸ m : c ∈ (∅ : Set κ))
    simp only [un,and,mem_andS_child i.symm,k (b _),false_or]
    rw [andS_unR i (k a) (fun d => k (b d))]
  · rfl

end St

/-- A map of addresses that keeps apart the bases of the occurrences of `p`. -/
def Keep (τ : Addr → Addr) (p : MPT) : Prop :=
  ∀ a b, p.Occurs a → p.Occurs b → (base (τ a) = base (τ b) ↔ base a = base b)

lemma Keep.sub {τ : Addr → Addr} (k : Keep τ p) (h : ∀ z, q.Occurs z → p.Occurs z) : Keep τ q :=
  fun a b ha hb => k a b (h a ha) (h b hb)

structure Col (ι κ : Type) where
  /-- the contacts of a token at the negative and the positive end -/
  neg : ι → Set κ
  pos : ι → Set κ
  on : URule → Set κ → Set κ → Prop
  act : Set κ → Set κ → Set κ → Prop
  half : St ι κ → Addr → Prop
  perm : ASeq → St ι κ → Addr → Prop

namespace Col
variable {ι κ : Type} (M : Col ι κ)

def one (i : ι) (x y : Addr) : St ι κ :=
  ⟨fun c => {z | z = x ∧ c ∈ M.neg i ∨ z = y ∧ c ∈ M.pos i},{i}⟩

/-- The two ways to form a conjunction. -/
def Join (x : Addr) (u v : St ι κ) (o : Set κ) : Prop :=
  M.act (u.at' (0::x)) (v.at' (1::x)) o ∨
    o = ∅ ∧ (u.at' (0::x) = ∅ ∧ M.half v (1::x) ∨ v.at' (1::x) = ∅ ∧ M.half u (0::x))

def eval : MPT → St ι κ → Prop
  | .ax x y _ => fun s => s = .none' ∨ ∃ i, s = M.one i x y
  | .star | .mix .. => fun _ => False
  | .un r x p => fun s => ∃ u, eval p u ∧ M.on r (u.at' (i₀ r::x)) (u.at' (i₁ r::x)) ∧ s = u.un r x
  | .wk _ _ p => eval p
  | .mark x p => fun s => eval p s ∧ M.perm p.concl s x
  | .and x p q => fun s => ∃ u v o, eval p u ∧ eval q v ∧ Disjoint u.U v.U ∧ M.Join x u v o ∧
      s = u.and x v o

variable {M} {u v w s : St ι κ} {o o' : Set κ} {n : ℕ} {G : Formula → Prop} {out : Nm → Prop}

lemma eval_wk : M.eval (.wk x A p) s ↔ M.eval p s := Iff.rfl
lemma eval_mark : M.eval (.mark x p) s ↔ M.eval p s ∧ M.perm p.concl s x := Iff.rfl
lemma eval_un : M.eval (.un r x p) s ↔ ∃ u, M.eval p u ∧
    M.on r (u.at' (i₀ r::x)) (u.at' (i₁ r::x)) ∧ s = u.un r x := Iff.rfl
lemma eval_and : M.eval (.and x p q) s ↔ ∃ u v o, M.eval p u ∧ M.eval q v ∧ Disjoint u.U v.U ∧
    M.Join x u v o ∧ s = u.and x v o := Iff.rfl

lemma ctx (C : Context) (c : p.concl = q.concl) (e : M.eval p = M.eval q) :
    M.eval (C.plug p) = M.eval (C.plug q) := by
  induction C with
  | hole => exact e
  | mark y C i => funext s; simp only [Context.plug,eval,i,plug_concl C c]
  | _ => rename_i i; simp only [Context.plug,eval,i]

lemma one_at {i : ι} (n : z ≠ x) (m : z ≠ y) : (M.one i x y).at' z = ∅ := by
  ext c; simp [St.at',one,n,m]

/-- Contacts are at roots. -/
lemma roots (h : p.WF) (e : M.eval p s) (m : s.at' z ≠ ∅) : p.concl z ≠ none := by
  induction p generalizing s z with
  | ax a b n =>
    rcases e with rfl | ⟨i,rfl⟩
    · exact (m St.at_none).elim
    · by_cases ea : z = a
      · simp [MPT.concl,axOp,ea]
      by_cases eb : z = b
      · simp only [MPT.concl,axOp]; split_ifs <;> simp
      exact (m (one_at ea eb)).elim
  | star | mix => exact e.elim
  | mark x p i => exact i h.1 e.1 m
  | wk x A p i =>
    simp only [MPT.concl,addRoot]
    split_ifs
    · simp
    · exact i h.1 e m
  | un r x p i =>
    obtain ⟨u,e,-,rfl⟩ := e
    by_cases n : z = x
    · subst n; simpa only [MPT.concl,unOp_self] using h.2.1
    have ab : z ≠ i₀ r::x ∧ z ≠ i₁ r::x := by
      constructor <;> · rintro rfl; exact m (by ext c; simp [St.at',St.un,mem_unS n])
    rw [St.at_un n ab.1 ab.2] at m
    simp only [MPT.concl]
    rw [unOp_of_ne _ _ n (by cases r <;> simpa [URule.digits,i₀,i₁] using (by
      first | exact ab.1 | exact ab.2 | exact ab))]
    exact i h.1 e m
  | and x p q i j =>
    obtain ⟨u,v,o,e,f,-,-,rfl⟩ := e
    by_cases n : z = x
    · subst n; simpa only [MPT.concl,andOp_self] using andSeq_live h.2.2.1 h.2.2.2.1
    have ab : z ≠ 0::x ∧ z ≠ 1::x := by
      constructor <;> · rintro rfl; exact m (by ext c; simp [St.at',St.and,mem_andS n])
    rw [St.at_and n ab.1 ab.2] at m
    rw [Weak.Marked.and_concl_of_ne n ab.1 ab.2]
    by_cases k : u.at' z = ∅
    · rw [k,Set.empty_union] at m
      have := j h.2.1 f m
      cases p.concl z <;> simp_all
    · exact or_ne_none_left (i h.1 e k)

lemma absent (h : p.WF) (e : p.concl z = none) (k : M.eval p s) : s.at' z = ∅ := by
  by_contra m; exact roots h k m e

/-- The scheme that moves a mark past a unary rule. -/
def sideNm : URule → Nm
  | .or₀ _ => .m2side_or0
  | .or₁ _ => .m2side_or1
  | .or₂ => .m2side_or2
  | .ctr => .m2side_ctr

/-- What the schemes and the rotations need. -/
structure Laws (M : Col ι κ) (G : Formula → Prop) (out : Nm → Prop) : Prop where
  half_none : ∀ {u z}, u.at' z = ∅ → M.half u z
  perm_none : ∀ {Γ u z}, u.at' z = ∅ → M.perm Γ u z
  half_perm : ∀ {p u z}, MGood p → In G p.concl → p.concl z ≠ none → M.eval p u → M.half u z →
    M.perm p.concl u z
  leaf : ∀ {x y n i}, MGood (.ax x y n) → ¬ M.perm (MPT.ax x y n).concl (M.one i x y) x ∧
    ¬ M.perm (MPT.ax x y n).concl (M.one i x y) y
  half_move : ∀ {τ : Addr ≃ Addr} {u z}, M.half (u.move τ) (τ z) ↔ M.half u z
  perm_move : ∀ {τ : Addr ≃ Addr} {p u z}, p.WF → Respects τ p → Keep τ p → M.eval p u → p.concl z ≠ none →
    (M.perm (p.readdress τ).concl (u.move τ) (τ z) ↔ M.perm p.concl u z)
  on_none : ∀ r, M.on r ∅ ∅
  on_left : ∀ a, M.on .ctr ∅ a
  on_right : ∀ a, M.on .ctr a ∅
  on_comm : ∀ {a b}, M.on .ctr a b → M.on .ctr b a
  on_assoc : ∀ {a b c}, M.on .ctr a b → M.on .ctr (a ∪ b) c → M.on .ctr b c ∧ M.on .ctr a (b ∪ c)
  on_or₁ : ∀ {a B}, M.on .or₂ ∅ a ↔ M.on (.or₁ B) ∅ a
  on_or₀ : ∀ {a B}, M.on .or₂ a ∅ ↔ M.on (.or₀ B) a ∅
  /-- a unary rule does not see whether an independent root is half open or marked -/
  half_un : ∀ {r y p u z}, MGood (.un r y p) → In G p.concl → M.eval p u →
    M.on r (u.at' (i₀ r::y)) (u.at' (i₁ r::y)) → Indep y z → (M.half (u.un r y) z ↔ M.half u z)
  perm_un : ∀ {r y p u z}, MGood (.un r y p) → In G p.concl → M.eval p u →
    M.on r (u.at' (i₀ r::y)) (u.at' (i₁ r::y)) → Indep y z → p.concl z ≠ none →
    ¬ out (sideNm r) →
    (M.perm (MPT.un r y p).concl (u.un r y) z ↔ M.perm p.concl u z)
  perm_root : ∀ {r y p u}, MGood (.un r y p) → In G p.concl → M.eval p u →
    M.on r (u.at' (i₀ r::y)) (u.at' (i₁ r::y)) →
    (M.perm (MPT.un r y p).concl (u.un r y) y ↔
      M.perm p.concl u (i₀ r::y) ∧ M.perm p.concl u (i₁ r::y))
  perm_wk : ∀ {x A p u z}, MGood (.wk x A p) → In G (MPT.wk x A p).concl → M.eval p u →
    p.concl z ≠ none → ¬ out .m2wk → (M.perm (MPT.wk x A p).concl u z ↔ M.perm p.concl u z)
  /-- a conjunction beside a half open root -/
  half_andL : ∀ {y p q u v o z}, MGood (.and y p q) → In G (MPT.and y p q).concl → M.eval p u →
    M.eval q v → Disjoint u.U v.U → M.Join y u v o → Indep y z → p.concl z ≠ none →
    (M.half (u.and y v o) z ↔ M.half u z)
  half_andR : ∀ {y p q u v o z}, MGood (.and y p q) → In G (MPT.and y p q).concl → M.eval p u →
    M.eval q v → Disjoint u.U v.U → M.Join y u v o → Indep y z → q.concl z ≠ none →
    (M.half (u.and y v o) z ↔ M.half v z)
  perm_andL : ∀ {y p q u v o z}, MGood (.and y p q) → In G (MPT.and y p q).concl → M.eval p u →
    M.eval q v → Disjoint u.U v.U → M.Join y u v o → Indep y z → p.concl z ≠ none →
    ¬ out .m2andL → (M.perm (MPT.and y p q).concl (u.and y v o) z ↔ M.perm p.concl u z)
  perm_andR : ∀ {y p q u v o z}, MGood (.and y p q) → In G (MPT.and y p q).concl → M.eval p u →
    M.eval q v → Disjoint u.U v.U → M.Join y u v o → Indep y z → q.concl z ≠ none →
    ¬ out .m2andR → (M.perm (MPT.and y p q).concl (u.and y v o) z ↔ M.perm q.concl v z)
  act_perm : ∀ {y p q u v o}, MGood (.and y p q) → In G (MPT.and y p q).concl → M.eval p u →
    M.eval q v → Disjoint u.U v.U → M.act (u.at' (0::y)) (v.at' (1::y)) o →
    ¬ M.perm p.concl u (0::y) ∧ ¬ M.perm q.concl v (1::y) ∧
      ¬ M.perm (MPT.and y p q).concl (u.and y v o) y

/-! ## Moving addresses -/

lemma move_un {τ : Addr ≃ Addr} (d : ∀ d, τ (d::x) = d::τ x) :
    (u.un r x).move τ = (u.move τ).un r (τ x) := by
  have e (z : Addr) (k : ℕ) : τ.symm z = k::x ↔ z = k::τ x := by rw [Equiv.symm_apply_eq,d]
  have e' (z : Addr) : τ.symm z = x ↔ z = τ x := Equiv.symm_apply_eq _
  ext c z
  · simp only [St.move,St.un,unS,Set.mem_setOf_eq,ne_eq,e,e',← d,Equiv.symm_apply_apply]
  · rfl

lemma move_and {τ : Addr ≃ Addr} (d : ∀ d, τ (d::x) = d::τ x) :
    (u.and x v o).move τ = (u.move τ).and (τ x) (v.move τ) o := by
  have e (z : Addr) (k : ℕ) : τ.symm z = k::x ↔ z = k::τ x := by rw [Equiv.symm_apply_eq,d]
  have e' (z : Addr) : τ.symm z = x ↔ z = τ x := Equiv.symm_apply_eq _
  ext c z
  · simp only [St.move,St.and,andS,Set.mem_setOf_eq,ne_eq,e,e']
  · rfl

lemma move_one {τ : Addr ≃ Addr} {i : ι} : (M.one i x y).move τ = M.one i (τ x) (τ y) := by
  ext c z
  · simp only [St.move,one,Set.mem_setOf_eq,Equiv.symm_apply_eq]
  · rfl

lemma move_symm {τ : Addr ≃ Addr} : (u.move τ.symm).move τ = u := by
  ext c z <;> simp [St.move]
lemma move_symm' {τ : Addr ≃ Addr} : (u.move τ).move τ.symm = u := by
  ext c z <;> simp [St.move]

variable (L : M.Laws G out)
include L

lemma readdress {τ : Addr ≃ Addr} (h : p.WF) (d : Respects τ p) (k : Keep τ p) :
    M.eval (p.readdress τ) (s.move τ) ↔ M.eval p s := by
  have inj {a b : St ι κ} : a.move τ = b.move τ ↔ a = b :=
    ⟨fun e => by rw [← move_symm' (u := a) (τ := τ),e,move_symm'],fun e => e ▸ rfl⟩
  induction p generalizing s with
  | ax a b n =>
    simp only [MPT.readdress,eval,← move_one,inj]
    rw [show (St.none' : St ι κ) = St.none'.move τ from rfl,inj]
    rfl
  | star | mix => rfl
  | wk x A p i => exact i h.1 (fun y a => d y a) (k.sub fun z a => .inr a)
  | mark x p i =>
    have ih := i (s := s) h.1 (fun y a => d y a) (k.sub fun z a => a)
    simp only [MPT.readdress,eval,ih]
    exact and_congr_right fun e => L.perm_move h.1 (fun y a => d y a) (k.sub fun z a => a) e h.2
  | un r x p i =>
    have ih : ∀ s : St ι κ, M.eval (p.readdress τ) (s.move τ) ↔ M.eval p s :=
      fun s => i (s := s) h.1 (fun y a => d y (.inr a)) (k.sub fun z a => .inr a)
    have dx := d x (.inl rfl)
    simp only [MPT.readdress,eval_un]
    constructor
    · rintro ⟨u,e,o,f⟩
      rw [← move_symm (u := u) (τ := τ)] at e o f
      rw [ih] at e
      rw [← move_un dx,inj] at f
      rw [← dx,← dx,St.at_move,St.at_move] at o
      exact ⟨_,e,o,f⟩
    · rintro ⟨u,e,o,rfl⟩
      refine ⟨_,(ih u).mpr e,?_,move_un dx⟩
      rw [← dx,← dx,St.at_move,St.at_move]; exact o
  | and x p q i j =>
    have ih : ∀ s : St ι κ, M.eval (p.readdress τ) (s.move τ) ↔ M.eval p s :=
      fun s => i (s := s) h.1 (fun y a => d y (.inr (.inl a))) (k.sub fun z a => .inr (.inl a))
    have jh : ∀ s : St ι κ, M.eval (q.readdress τ) (s.move τ) ↔ M.eval q s := fun s => j (s := s) h.2.1 (fun y a => d y (.inr (.inr a)))
      (k.sub fun z a => .inr (.inr a))
    have dx := d x (.inl rfl)
    have J {u v : St ι κ} {o} : M.Join (τ x) (u.move τ) (v.move τ) o ↔ M.Join x u v o := by
      simp only [Join,← dx,St.at_move,L.half_move]
    simp only [MPT.readdress,eval_and]
    constructor
    · rintro ⟨u,v,o,e,f,a,b,g⟩
      rw [← move_symm (u := u) (τ := τ)] at e a b g
      rw [← move_symm (u := v) (τ := τ)] at f a b g
      rw [ih] at e
      rw [jh] at f
      rw [J] at b
      rw [← move_and dx,inj] at g
      exact ⟨_,_,o,e,f,a,b,g⟩
    · rintro ⟨u,v,o,e,f,a,b,rfl⟩
      exact ⟨_,_,o,(ih u).mpr e,(jh v).mpr f,a,J.mpr b,move_and dx⟩

end Col
end PWS.LKStar.Syn.Need
