import ProofsWithoutSyntax.LKStarG12Act
import ProofsWithoutSyntax.LKStarG11ColourLaws

/-! # c3: sets of roots that contractions combine

A state consists of sets of roots and a value `T`. A choice `Fd` says how unary rules and
conjunctions combine the sets at their inputs, and what axioms, weakenings and marks do. The sets
`tr` are forgotten at every conjunction and Mix. The rotations preserve the states of every such
choice (`rot`), so that only the schemes have to be checked for each one. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Field

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Weak.Marked PWS.LKStar.Weak.Marked.Free
open PWS.LKStar.Weak (addRoot)
open PWS.LKStar.Syn.Need (i₀ i₁ respects_symm un_roots ctr_roots comm_spec assoc_spec aaL_facts aaR_facts
  andS_aa00 andS_aa01 andS_aa10 andS_aa11)
open PWS.LKStar.Syn.Need.Act (unS andS mem_unS mem_andS mem_unS_self mem_andS_self unS_comm
  mem_unS_child mem_andS_child andS_unL andS_unR)
open PWS.LKStar.G12.Need.Act (union_un union_andL andS_swap)

variable {κ τ : Type} {p q t : MPT} {x y z : Addr} {A B : Formula} {r r' : URule} {Γ : ASeq}

@[ext] structure Fs (κ τ : Type) where
  S : κ → Set Addr
  T : τ

def Fs.b (u : Fs κ τ) (z : Addr) : κ → Prop := fun k => z ∈ u.S k
def Fs.move (σ : Addr ≃ Addr) (u : Fs κ τ) : Fs κ τ := ⟨fun k => {z | σ.symm z ∈ u.S k},u.T⟩

structure Fd (κ τ : Type) where
  tr : κ → Prop
  op : URule → κ → Prop → Prop → Prop
  ext : URule → (κ → Prop) → (κ → Prop) → τ → τ
  conOk : (κ → Prop) → (κ → Prop) → Prop
  con : κ → (κ → Prop) → (κ → Prop) → Prop
  add : τ → τ → τ
  apart : τ → τ → Prop
  leaf : Addr → Addr → ℕ → Fs κ τ → Prop
  weak : ASeq → Addr → Formula → Fs κ τ → Fs κ τ → Prop
  marks : (κ → Prop) → Prop

namespace Fd
variable (M : Fd κ τ)

def un (r : URule) (x : Addr) (u : Fs κ τ) : Fs κ τ :=
  ⟨fun k => unS r x (u.S k) (M.op r k (i₀ r::x ∈ u.S k) (i₁ r::x ∈ u.S k)),
    M.ext r (u.b (i₀ r::x)) (u.b (i₁ r::x)) u.T⟩

def and (x : Addr) (u v : Fs κ τ) : Fs κ τ :=
  ⟨fun k => if M.tr k then ∅ else andS x (u.S k) (v.S k) (M.con k (u.b (0::x)) (v.b (1::x))),
    M.add u.T v.T⟩

def mix (u v : Fs κ τ) : Fs κ τ :=
  ⟨fun k => if M.tr k then ∅ else u.S k ∪ v.S k,M.add u.T v.T⟩

def eval : MPT → Fs κ τ → Prop
  | .ax x y n => M.leaf x y n
  | .star => fun _ => False
  | .un r x p => fun s => ∃ u, eval p u ∧ s = M.un r x u
  | .wk x A p => fun s => ∃ u, eval p u ∧ M.weak p.concl x A u s
  | .mark x p => fun s => eval p s ∧ M.marks (s.b x)
  | .and x p q => fun s => ∃ u v, eval p u ∧ eval q v ∧ M.apart u.T v.T ∧
      M.conOk (u.b (0::x)) (v.b (1::x)) ∧ s = M.and x u v
  | .mix p q => fun s => ∃ u v, eval p u ∧ eval q v ∧ M.apart u.T v.T ∧ s = M.mix u v

/-- Bits outside the forgotten sets agree. -/
def Same (a b : κ → Prop) : Prop := ∀ k, ¬ M.tr k → (a k ↔ b k)

structure Laws : Prop where
  op_comm : ∀ k a b, M.op .ctr k a b ↔ M.op .ctr k b a
  op_assoc : ∀ k a b c, M.op .ctr k (M.op .ctr k a b) c ↔ M.op .ctr k a (M.op .ctr k b c)
  op_none : ∀ r k, M.tr k → ¬ M.op r k False False
  ext_comm : ∀ a b T, M.ext .ctr a b T = M.ext .ctr b a T
  ext_assoc : ∀ a b c T, M.ext .ctr (fun k => M.op .ctr k (a k) (b k)) c (M.ext .ctr a b T) =
    M.ext .ctr a (fun k => M.op .ctr k (b k) (c k)) (M.ext .ctr b c T)
  ext_swap : ∀ r r' a b c d T, M.ext r a b (M.ext r' c d T) = M.ext r' c d (M.ext r a b T)
  ext_add : ∀ r a b T T', M.add (M.ext r a b T) T' = M.ext r a b (M.add T T')
  ext_same : ∀ r {a a' b b'} T, M.Same a a' → M.Same b b' → M.ext r a b T = M.ext r a' b' T
  ok_same : ∀ {a a' b b'}, M.Same a a' → M.Same b b' → (M.conOk a b ↔ M.conOk a' b')
  con_same : ∀ k {a a' b b'}, ¬ M.tr k → M.Same a a' → M.Same b b' → (M.con k a b ↔ M.con k a' b')
  add_comm : ∀ a b, M.add a b = M.add b a
  add_assoc : ∀ a b c, M.add (M.add a b) c = M.add a (M.add b c)
  apart_symm : ∀ {a b}, M.apart a b → M.apart b a
  apart_ext : ∀ r a b T T', M.apart (M.ext r a b T) T' ↔ M.apart T T'
  apart_add : ∀ a b c, M.apart (M.add a b) c ↔ M.apart a c ∧ M.apart b c
  leaf_roots : ∀ {x y n s k z}, M.leaf x y n s → z ∈ s.S k → z = x ∨ z = y
  weak_roots : ∀ {Γ x A u s k z}, M.weak Γ x A u s → z ∈ s.S k → z = x ∨ z ∈ u.S k
  leaf_move : ∀ {σ : Addr ≃ Addr} {x y n s}, M.leaf x y n s → M.leaf (σ x) (σ y) n (s.move σ)
  weak_move : ∀ {σ : Addr ≃ Addr} {Γ x A u s}, M.weak Γ x A u s →
    M.weak (fun z => Γ (σ.symm z)) (σ x) A (u.move σ) (s.move σ)

variable {M} {u v w s : Fs κ τ} {k : κ}

lemma eval_wk : M.eval (.wk x A p) s ↔ ∃ u, M.eval p u ∧ M.weak p.concl x A u s := Iff.rfl
lemma eval_mark : M.eval (.mark x p) s ↔ M.eval p s ∧ M.marks (s.b x) := Iff.rfl
lemma eval_un : M.eval (.un r x p) s ↔ ∃ u, M.eval p u ∧ s = M.un r x u := Iff.rfl
lemma eval_and : M.eval (.and x p q) s ↔ ∃ u v, M.eval p u ∧ M.eval q v ∧ M.apart u.T v.T ∧
    M.conOk (u.b (0::x)) (v.b (1::x)) ∧ s = M.and x u v := Iff.rfl
lemma eval_mix : M.eval (.mix p q) s ↔ ∃ u v, M.eval p u ∧ M.eval q v ∧ M.apart u.T v.T ∧
    s = M.mix u v := Iff.rfl

lemma ctx (C : Context) (c : p.concl = q.concl) (e : M.eval p = M.eval q) :
    M.eval (C.plug p) = M.eval (C.plug q) := by
  induction C with
  | hole => exact e
  | wk y A C i => funext s; simp only [Context.plug,eval,i,plug_concl C c]
  | _ => rename_i i; simp only [Context.plug,eval,i]

lemma mem_un (n : z ≠ x) : z ∈ (M.un r x u).S k ↔ z ∈ u.S k ∧ z ≠ i₀ r::x ∧ z ≠ i₁ r::x := mem_unS n
lemma mem_un_self : x ∈ (M.un r x u).S k ↔ M.op r k (i₀ r::x ∈ u.S k) (i₁ r::x ∈ u.S k) :=
  mem_unS_self
lemma mem_mix : z ∈ (M.mix u v).S k ↔ ¬ M.tr k ∧ (z ∈ u.S k ∨ z ∈ v.S k) := by
  simp only [mix]; split_ifs with h <;> simp [h]
lemma mem_and (n : z ≠ x) : z ∈ (M.and x u v).S k ↔
    ¬ M.tr k ∧ (z ∈ u.S k ∨ z ∈ v.S k) ∧ z ≠ 0::x ∧ z ≠ 1::x := by
  simp only [and]; split_ifs with h <;> simp [h,mem_andS n]
lemma mem_and_self : x ∈ (M.and x u v).S k ↔
    ¬ M.tr k ∧ M.con k (u.b (0::x)) (v.b (1::x)) := by
  simp only [and]; split_ifs with h <;> simp [h,mem_andS_self]

/-- The sets contain only roots. -/
lemma roots (L : M.Laws) (h : p.WF) (e : M.eval p s) (m : z ∈ s.S k) : p.concl z ≠ none := by
  induction p generalizing s z with
  | ax a b n =>
    rcases L.leaf_roots e m with rfl | rfl <;> simp only [MPT.concl,axOp] <;> split_ifs <;> simp
  | star => exact e.elim
  | mark x p i => exact i h.1 e.1 m
  | wk x A p i =>
    obtain ⟨u,e,f⟩ := e
    simp only [MPT.concl,addRoot]
    split_ifs with g
    · simp
    · exact i h.1 e ((L.weak_roots f m).resolve_left g)
  | mix p q i j =>
    obtain ⟨u,v,e,f,-,rfl⟩ := e
    rcases (mem_mix.mp m).2 with m | m
    · exact mix_ne_none_left (i h.1 e m)
    · exact mix_ne_none_right (j h.2.1 f m)
  | un r x p i =>
    obtain ⟨u,e,rfl⟩ := e
    by_cases n : z = x
    · subst n; simpa only [MPT.concl,unOp_self] using h.2.1
    have ab := (mem_un n).mp m
    simp only [MPT.concl]
    rw [unOp_of_ne _ _ n (by cases r <;> simpa [URule.digits,i₀,i₁] using (by
      first | exact ab.2.1 | exact ab.2.2 | exact ab.2))]
    exact i h.1 e ab.1
  | and x p q i j =>
    obtain ⟨u,v,e,f,-,-,rfl⟩ := e
    by_cases n : z = x
    · subst n; simpa only [MPT.concl,andOp_self] using andSeq_live h.2.2.1 h.2.2.2.1
    obtain ⟨-,m,ab⟩ := (mem_and n).mp m
    rw [Weak.Marked.and_concl_of_ne n ab.1 ab.2]
    rcases m with m | m
    · exact or_ne_none_left (i h.1 e m)
    · have := j h.2.1 f m
      cases p.concl z <;> simp_all

lemma absent (L : M.Laws) (h : p.WF) (e : p.concl z = none) (k : M.eval p s) (c : κ) : z ∉ s.S c :=
  fun m => roots L h k m e

/-! ## Moving addresses -/

lemma move_symm (σ : Addr ≃ Addr) : (u.move σ.symm).move σ = u := by
  ext c z <;> simp [Fs.move]
lemma move_symm' (σ : Addr ≃ Addr) : (u.move σ).move σ.symm = u := by
  ext c z <;> simp [Fs.move]
lemma move_b (σ : Addr ≃ Addr) : (u.move σ).b (σ z) = u.b z := by
  funext k; simp [Fs.b,Fs.move]

lemma move_un {σ : Addr ≃ Addr} (d : ∀ d, σ (d::x) = d::σ x) :
    (M.un r x u).move σ = M.un r (σ x) (u.move σ) := by
  have e (z : Addr) (k : ℕ) : σ.symm z = k::x ↔ z = k::σ x := by rw [Equiv.symm_apply_eq,d]
  have e' (z : Addr) : σ.symm z = x ↔ z = σ x := Equiv.symm_apply_eq _
  refine Fs.ext ?_ ?_
  · funext c; ext z
    simp only [Fs.move,un,unS,Set.mem_setOf_eq,ne_eq,e,e',← d,Equiv.symm_apply_apply]
  · simp only [un,← d,move_b]; rfl

lemma move_and {σ : Addr ≃ Addr} (d : ∀ d, σ (d::x) = d::σ x) :
    (M.and x u v).move σ = M.and (σ x) (u.move σ) (v.move σ) := by
  have e (z : Addr) (k : ℕ) : σ.symm z = k::x ↔ z = k::σ x := by rw [Equiv.symm_apply_eq,d]
  have e' (z : Addr) : σ.symm z = x ↔ z = σ x := Equiv.symm_apply_eq _
  refine Fs.ext ?_ rfl
  funext c; ext z
  simp only [and,← d,move_b]
  simp only [Fs.move]
  split_ifs
  · rfl
  · simp only [andS,Set.mem_setOf_eq,ne_eq,e,e']

lemma move_mix {σ : Addr ≃ Addr} : (M.mix u v).move σ = M.mix (u.move σ) (v.move σ) := by
  refine Fs.ext ?_ rfl
  funext c; ext z; simp only [mix,Fs.move]; split_ifs <;> rfl

lemma forward (L : M.Laws) {σ : Addr ≃ Addr} (d : Respects σ p) (e : M.eval p s) :
    M.eval (p.readdress σ) (s.move σ) := by
  induction p generalizing s with
  | ax => exact L.leaf_move e
  | star => exact e.elim
  | wk x A p i =>
    obtain ⟨u,e,f⟩ := e
    refine ⟨_,i (fun y a => d y a) e,?_⟩
    rw [show (p.readdress σ).concl = _ from funext (concl_readdress σ p fun y a => d y a)]
    exact L.weak_move f
  | mark x p i => exact ⟨i (fun y a => d y a) e.1,by rw [move_b]; exact e.2⟩
  | un r x p i =>
    obtain ⟨u,e,rfl⟩ := e
    exact ⟨_,i (fun y a => d y (.inr a)) e,move_un (d x (.inl rfl))⟩
  | mix p q i j =>
    obtain ⟨u,v,e,f,a,rfl⟩ := e
    exact ⟨_,_,i (fun y a => d y (.inl a)) e,j (fun y a => d y (.inr a)) f,a,move_mix⟩
  | and x p q i j =>
    obtain ⟨u,v,e,f,a,b,rfl⟩ := e
    have dx := d x (.inl rfl)
    exact ⟨_,_,i (fun y a => d y (.inr (.inl a))) e,j (fun y a => d y (.inr (.inr a))) f,a,
      by rw [← dx,← dx,move_b,move_b]; exact b,move_and dx⟩

lemma readdress (L : M.Laws) {σ : Addr ≃ Addr} (d : Respects σ p) :
    M.eval (p.readdress σ) (s.move σ) ↔ M.eval p s := by
  refine ⟨fun e => ?_,forward L d⟩
  have := forward L (respects_symm d) e
  have i : p.readdress (σ.symm ∘ σ) = p := by
    clear this e d
    induction p <;> simp only [MPT.readdress, Function.comp_apply, Equiv.symm_apply_apply, *]
  rwa [readdress_twice,i,move_symm'] at this

/-! ## Unary rules -/

lemma b_un (i : Indep x y) (d : ℕ) : (M.un r y u).b (d::x) = u.b (d::x) :=
  funext fun _ => propext (mem_unS_child i)

lemma rot_uu (L : M.Laws) (i : Indep x y) :
    M.un r x (M.un r' y u) = M.un r' y (M.un r x u) := by
  refine Fs.ext (funext fun k => ?_) ?_
  · have a := fun d => mem_unS_child (d := d) (r := r') (u := u.S k)
      (o := M.op r' k (i₀ r'::y ∈ u.S k) (i₁ r'::y ∈ u.S k)) i
    have b := fun d => mem_unS_child (d := d) (r := r) (u := u.S k)
      (o := M.op r k (i₀ r::x ∈ u.S k) (i₁ r::x ∈ u.S k)) i.symm
    simp only [un,a,b]; rw [unS_comm i]
  · change M.ext r ((M.un r' y u).b _) ((M.un r' y u).b _) (M.ext r' _ _ _) =
      M.ext r' ((M.un r x u).b _) ((M.un r x u).b _) (M.ext r _ _ _)
    rw [b_un i,b_un i,b_un i.symm,b_un i.symm,L.ext_swap]

lemma un_comm (L : M.Laws) (h : MGood (.un .ctr x p)) (e : M.eval p u) :
    M.un .ctr x (u.move (commMap x)) = M.un .ctr x u := by
  obtain ⟨-,a,b,c⟩ := comm_spec h
  have two : (commMap x).symm (2::x) = 3::x := commMap_symm_two x
  have three : (commMap x).symm (3::x) = 2::x := commMap_symm_three x
  refine Fs.ext (funext fun k => ?_) ?_
  · ext z
    by_cases f : z = x
    · subst f
      rw [mem_un_self,mem_un_self]
      change M.op .ctr k ((commMap z).symm (2::z) ∈ u.S k) ((commMap z).symm (3::z) ∈ u.S k) ↔ _
      rw [two,three]; exact L.op_comm _ _ _
    rw [mem_un f,mem_un f]
    change ((commMap x).symm z ∈ u.S k ∧ z ≠ 2::x ∧ z ≠ 3::x) ↔ (z ∈ u.S k ∧ z ≠ 2::x ∧ z ≠ 3::x)
    refine and_congr_left fun ⟨n₂,n₃⟩ => ?_
    constructor
    · intro w
      rcases ctr_roots h (roots L h.un.1 e w) with e | e | e
      · exact (n₃ (by rw [← a,← e,Equiv.apply_symm_apply])).elim
      · exact (n₂ (by rw [← b,← e,Equiv.apply_symm_apply])).elim
      · have := c _ e
        rw [Equiv.apply_symm_apply] at this
        exact this ▸ w
    · intro w
      rcases ctr_roots h (roots L h.un.1 e w) with e | e | e
      · exact (n₂ e).elim
      · exact (n₃ e).elim
      · rwa [show (commMap x).symm z = z from by rw [Equiv.symm_apply_eq,c _ e]]
  · change M.ext .ctr (u.b ((commMap x).symm (2::x))) (u.b ((commMap x).symm (3::x))) u.T = _
    rw [two,three]; exact L.ext_comm _ _ _

lemma un_assoc (L : M.Laws) (h : MGood (.un .ctr x (.un .ctr (2::x) p))) (hu : M.eval p u) :
    M.un .ctr x (M.un .ctr (3::x) (u.move (assocMap x))) = M.un .ctr x (M.un .ctr (2::x) u) := by
  obtain ⟨-,a,b,c,e⟩ := assoc_spec h
  have s₁ : (assocMap x).symm (2::x) = 2::2::x := assocMap_symm_2 x
  have s₂ : (assocMap x).symm (2::3::x) = 3::2::x := assocMap_symm_23 x
  have s₃ : (assocMap x).symm (3::3::x) = 3::x := assocMap_symm_33 x
  have n₃ (d e k : ℕ) : k::x ≠ d::e::x := by intro f; have := congrArg List.length f; simp at this
  have root {z : Addr} {k} (w : z ∈ u.S k) :
      z = 2::2::x ∨ z = 3::2::x ∨ z = 3::x ∨ Indep x z := by
    have w := roots L h.un.un.1 hu w
    rcases ctr_roots h.un w with i | i | i
    · exact .inl i
    · exact .inr (.inl i)
    have m : (MPT.un .ctr (2::x) p).concl z ≠ none := by
      simp only [MPT.concl]
      rw [unOp_of_ne _ _ i.ne.symm (i.symm.not_mem_inputs _)]
      exact w
    rcases ctr_roots h m with j | j | j
    · exact (i.ne j.symm).elim
    · exact .inr (.inr (.inl j))
    · exact .inr (.inr (.inr j))
  have l₂ {u : Fs κ τ} : (M.un .ctr (2::x) u).b (2::x) =
      fun k => M.op .ctr k (u.b (2::2::x) k) (u.b (3::2::x) k) := funext fun _ => propext mem_un_self
  have l₃ {u : Fs κ τ} : (M.un .ctr (2::x) u).b (3::x) = u.b (3::x) := by
    funext k; refine propext ((mem_un (by simp)).trans ?_); simp [i₀,i₁,n₃,Fs.b]
  have k₃ {u : Fs κ τ} : (M.un .ctr (3::x) u).b (3::x) =
      fun k => M.op .ctr k (u.b (2::3::x) k) (u.b (3::3::x) k) := funext fun _ => propext mem_un_self
  have k₂ {u : Fs κ τ} : (M.un .ctr (3::x) u).b (2::x) = u.b (2::x) := by
    funext k; refine propext ((mem_un (by simp)).trans ?_); simp [i₀,i₁,n₃,Fs.b]
  have b₂ : (u.move (assocMap x)).b (2::x) = u.b (2::2::x) := by rw [← s₁]; rfl
  have b₂₃ : (u.move (assocMap x)).b (2::3::x) = u.b (3::2::x) := by rw [← s₂]; rfl
  have b₃₃ : (u.move (assocMap x)).b (3::3::x) = u.b (3::x) := by
    change u.b ((assocMap x).symm (3::3::x)) = _; rw [s₃]
  refine Fs.ext (funext fun k => ?_) ?_
  · ext z
    by_cases f : z = x
    · subst f
      rw [mem_un_self,mem_un_self]
      change M.op .ctr k ((M.un .ctr (3::z) (u.move (assocMap z))).b (2::z) k)
        ((M.un .ctr (3::z) (u.move (assocMap z))).b (3::z) k) ↔
        M.op .ctr k ((M.un .ctr (2::z) u).b (2::z) k) ((M.un .ctr (2::z) u).b (3::z) k)
      rw [k₂,k₃,l₂,l₃,b₂,b₂₃,b₃₃]
      exact (L.op_assoc _ _ _ _).symm
    rw [mem_un f,mem_un f]
    change (_ ∧ z ≠ 2::x ∧ z ≠ 3::x) ↔ (_ ∧ z ≠ 2::x ∧ z ≠ 3::x)
    refine and_congr_left fun ⟨g₂,g₃⟩ => ?_
    rw [mem_un g₂,mem_un g₃]
    change ((assocMap x).symm z ∈ u.S k ∧ z ≠ 2::3::x ∧ z ≠ 3::3::x) ↔
      (z ∈ u.S k ∧ z ≠ 2::2::x ∧ z ≠ 3::2::x)
    constructor
    · rintro ⟨w,h₂,h₃⟩
      rcases root w with i | i | i | i
      · exact (g₂ (by rw [← a,← i,Equiv.apply_symm_apply])).elim
      · exact (h₂ (by rw [← b,← i,Equiv.apply_symm_apply])).elim
      · exact (h₃ (by rw [← c,← i,Equiv.apply_symm_apply])).elim
      have j := e _ i
      rw [Equiv.apply_symm_apply] at j
      rw [← j] at w i
      refine ⟨w,?_,?_⟩
      · rintro rfl; exact i.1 ⟨[2,2],rfl⟩
      · rintro rfl; exact i.1 ⟨[3,2],rfl⟩
    · rintro ⟨w,h₂,h₃⟩
      rcases root w with i | i | i | i
      · exact (h₂ i).elim
      · exact (h₃ i).elim
      · exact (g₃ i).elim
      refine ⟨by rwa [show (assocMap x).symm z = z from by rw [Equiv.symm_apply_eq,e _ i]],?_,?_⟩
      · rintro rfl; exact i.1 ⟨[2,3],rfl⟩
      · rintro rfl; exact i.1 ⟨[3,3],rfl⟩
  · change M.ext .ctr ((M.un .ctr (3::x) (u.move (assocMap x))).b (2::x))
        ((M.un .ctr (3::x) (u.move (assocMap x))).b (3::x))
        (M.ext .ctr ((u.move (assocMap x)).b (2::3::x)) ((u.move (assocMap x)).b (3::3::x)) u.T) =
      M.ext .ctr ((M.un .ctr (2::x) u).b (2::x)) ((M.un .ctr (2::x) u).b (3::x))
        (M.ext .ctr (u.b (2::2::x)) (u.b (3::2::x)) u.T)
    rw [k₂,k₃,l₂,l₃,b₂,b₂₃,b₃₃]
    exact (L.ext_assoc _ _ _ _).symm

/-! ## Conjunctions and Mix -/

lemma same_mix (a : ∀ k, z ∉ v.S k) : M.Same ((M.mix u v).b z) (u.b z) := fun k h => by
  simp [Fs.b,mem_mix,h,a]
lemma same_mix' (a : ∀ k, z ∉ u.S k) : M.Same ((M.mix u v).b z) (v.b z) := fun k h => by
  simp [Fs.b,mem_mix,h,a]
lemma same_and (i : Indep x y) (d : ℕ) (a : ∀ k, d::x ∉ v.S k) :
    M.Same ((M.and y u v).b (d::x)) (u.b (d::x)) := fun k h => by
  simp [Fs.b,mem_and (i.cons_ne d),h,a,i.cons_ne_cons]
lemma same_and' (i : Indep x y) (d : ℕ) (a : ∀ k, d::x ∉ u.S k) :
    M.Same ((M.and y u v).b (d::x)) (v.b (d::x)) := fun k h => by
  simp [Fs.b,mem_and (i.cons_ne d),h,a,i.cons_ne_cons]
lemma same_refl (a : κ → Prop) : M.Same a a := fun _ _ => Iff.rfl

lemma op_congr {k} {a b a' b' : Prop} (h : a ↔ a') (h' : b ↔ b') : M.op r k a b = M.op r k a' b' := by
  rw [propext h,propext h']

lemma mix_un (L : M.Laws) (a : ∀ k, y ∉ v.S k) (b : ∀ k d, d::y ∉ v.S k) :
    M.mix (M.un r y u) v = M.un r y (M.mix u v) := by
  refine Fs.ext (funext fun k => ?_) ?_
  · by_cases t : M.tr k
    · ext z
      rw [mem_mix]
      refine iff_of_false (fun m => m.1 t) fun m => ?_
      by_cases f : z = y
      · subst f
        rw [mem_un_self] at m
        have e (z) : (z ∈ (M.mix u v).S k) = False := eq_false fun m => (mem_mix.mp m).1 t
        rw [e,e] at m; exact L.op_none _ _ t m
      · exact (mem_mix.mp ((mem_un f).mp m).1).1 t
    · simp only [un,mix,t,if_false]
      rw [union_un (a k) (b k)]
      congr 1
      exact op_congr (by simp [b]) (by simp [b])
  · change M.add (M.ext _ _ _ _) _ = M.ext _ _ _ (M.add _ _)
    rw [L.ext_add]
    exact L.ext_same _ _ (fun k h => (same_mix (fun k => b k _) k h).symm)
      (fun k h => (same_mix (fun k => b k _) k h).symm)

lemma and_unL (L : M.Laws) (i : Indep x y) (a : ∀ k, y ∉ v.S k) (b : ∀ k d, d::y ∉ v.S k) :
    M.and x (M.un r y u) v = M.un r y (M.and x u v) := by
  refine Fs.ext (funext fun k => ?_) ?_
  · by_cases t : M.tr k
    · ext z
      have e (z) : (z ∈ (M.and x u v).S k) = False := eq_false fun m => by simp [and,t] at m
      refine iff_of_false (fun m => by simp [and,t] at m) fun m => ?_
      by_cases f : z = y
      · subst f
        rw [mem_un_self,e,e] at m; exact L.op_none _ _ t m
      · have := ((mem_un f).mp m).1; rw [e] at this; exact this
    · have c (d) : (M.un r y u).b (d::x) = u.b (d::x) := b_un i d
      have g (d) : (d::y ∈ (M.and x u v).S k) ↔ d::y ∈ u.S k := by
        rw [mem_and (i.symm.cons_ne d)]; simp [t,b,i.symm.cons_ne_cons]
      change (if M.tr k then ∅ else andS x ((M.un r y u).S k) (v.S k) _) = unS r y _ _
      rw [if_neg t,c]
      change andS x (unS r y _ _) _ _ = _
      rw [andS_unL i (a k) (b k),op_congr (g _) (g _)]
      simp only [and,t,if_false]
  · change M.add (M.ext _ _ _ _) _ = M.ext _ _ _ (M.add _ _)
    rw [L.ext_add]
    exact L.ext_same _ _ (fun k h => (same_and i.symm _ (fun k => b k _) k h).symm)
      (fun k h => (same_and i.symm _ (fun k => b k _) k h).symm)

lemma and_unR (L : M.Laws) (i : Indep x y) (a : ∀ k, y ∉ u.S k) (b : ∀ k d, d::y ∉ u.S k) :
    M.and x u (M.un r y v) = M.un r y (M.and x u v) := by
  refine Fs.ext (funext fun k => ?_) ?_
  · by_cases t : M.tr k
    · ext z
      have e (z) : (z ∈ (M.and x u v).S k) = False := eq_false fun m => by simp [and,t] at m
      refine iff_of_false (fun m => by simp [and,t] at m) fun m => ?_
      by_cases f : z = y
      · subst f
        rw [mem_un_self,e,e] at m; exact L.op_none _ _ t m
      · have := ((mem_un f).mp m).1; rw [e] at this; exact this
    · have c (d) : (M.un r y v).b (d::x) = v.b (d::x) := b_un i d
      have g (d) : (d::y ∈ (M.and x u v).S k) ↔ d::y ∈ v.S k := by
        rw [mem_and (i.symm.cons_ne d)]; simp [t,b,i.symm.cons_ne_cons]
      change (if M.tr k then ∅ else andS x (u.S k) ((M.un r y v).S k) _) = unS r y _ _
      rw [if_neg t,c]
      change andS x _ (unS r y _ _) _ = _
      rw [andS_unR i (a k) (b k),op_congr (g _) (g _)]
      simp only [and,t,if_false]
  · change M.add _ (M.ext _ _ _ _) = M.ext _ _ _ (M.add _ _)
    rw [L.add_comm,L.ext_add,L.add_comm v.T]
    exact L.ext_same _ _ (fun k h => (same_and' i.symm _ (fun k => b k _) k h).symm)
      (fun k h => (same_and' i.symm _ (fun k => b k _) k h).symm)

lemma mix_comm (L : M.Laws) : M.eval (.mix p q) s ↔ M.eval (.mix q p) s := by
  have c (u v : Fs κ τ) : M.mix u v = M.mix v u := by
    refine Fs.ext (funext fun k => ?_) (L.add_comm _ _)
    simp only [mix,Set.union_comm]
  constructor <;> · rintro ⟨u,v,e,f,a,rfl⟩; exact ⟨v,u,f,e,L.apart_symm a,c _ _⟩

lemma mix_child (L : M.Laws) (h : MGood (.mix p q)) (m : p.concl y ≠ none) (e : M.eval q v) :
    (∀ k, y ∉ v.S k) ∧ ∀ k d, d::y ∉ v.S k := by
  refine ⟨absent L h.mix.2.1 ((h.1.2.2 y).resolve_left m) e,fun k d => absent L h.mix.2.1 ?_ e k⟩
  have := h.child_none (mix_ne_none_left (t₁ := p) (t₂ := q) m) d
  simp only [MPT.concl,mixOp] at this
  exact (Option.or_eq_none_iff.mp this).2

lemma rot_mixL (L : M.Laws) (h : MGood (.mix (.un r y p) q)) :
    M.eval (.mix (.un r y p) q) s ↔ M.eval (.un r y (.mix p q)) s := by
  constructor
  · rintro ⟨_,v,⟨u,e,rfl⟩,f,d,rfl⟩
    obtain ⟨k,k'⟩ := mix_child L h h.mix.1.un_seq f
    exact ⟨_,⟨u,v,e,f,(L.apart_ext _ _ _ _ _).mp d,rfl⟩,mix_un L k k'⟩
  · rintro ⟨_,⟨u,v,e,f,d,rfl⟩,rfl⟩
    obtain ⟨k,k'⟩ := mix_child L h h.mix.1.un_seq f
    exact ⟨_,v,⟨u,e,rfl⟩,f,(L.apart_ext _ _ _ _ _).mpr d,(mix_un L k k').symm⟩

lemma apart_right (L : M.Laws) {a b c : τ} : M.apart c (M.add a b) ↔ M.apart c a ∧ M.apart c b := by
  constructor
  · intro h
    have := (L.apart_add _ _ _).mp (L.apart_symm h)
    exact ⟨L.apart_symm this.1,L.apart_symm this.2⟩
  · rintro ⟨h,h'⟩; exact L.apart_symm ((L.apart_add _ _ _).mpr ⟨L.apart_symm h,L.apart_symm h'⟩)

lemma mix_assoc (L : M.Laws) : M.mix (M.mix u v) w = M.mix u (M.mix v w) := by
  refine Fs.ext (funext fun k => ?_) (L.add_assoc _ _ _)
  simp only [mix]; split_ifs
  · rfl
  · exact Set.union_assoc _ _ _

lemma mix_andL (L : M.Laws) (a : ∀ k, x ∉ w.S k) (b : ∀ k d, d::x ∉ w.S k) :
    M.mix (M.and x u v) w = M.and x (M.mix u w) v := by
  refine Fs.ext (funext fun k => ?_) ?_
  · by_cases t : M.tr k
    · simp [mix,and,t]
    simp only [mix,and,t,if_false]
    rw [union_andL (a k) (b k 0) (b k 1)]
    congr 1
    exact propext (L.con_same k t (fun k h => (same_mix (fun k => b k 0) k h).symm) (same_refl _))
  · change M.add (M.add _ _) _ = M.add (M.add _ _) _
    rw [L.add_assoc,L.add_assoc,L.add_comm v.T]

lemma mix_andR (L : M.Laws) (a : ∀ k, x ∉ w.S k) (b : ∀ k d, d::x ∉ w.S k) :
    M.mix (M.and x u v) w = M.and x u (M.mix v w) := by
  refine Fs.ext (funext fun k => ?_) (L.add_assoc _ _ _)
  by_cases t : M.tr k
  · simp [mix,and,t]
  simp only [mix,and,t,if_false]
  rw [andS_swap,union_andL (a k) (b k 0) (b k 1),andS_swap]
  congr 1
  exact propext (L.con_same k t (same_refl _) (fun k h => (same_mix (fun k => b k 1) k h).symm))

lemma rot_ma00 (L : M.Laws) (h : MGood (.mix (.and x p q) t)) :
    M.eval (.mix (.and x p q) t) s ↔ M.eval (.and x (.mix p t) q) s := by
  have J {u v w : Fs κ τ} (f : M.eval t w) :
      M.conOk ((M.mix u w).b (0::x)) (v.b (1::x)) ↔ M.conOk (u.b (0::x)) (v.b (1::x)) :=
    L.ok_same (same_mix fun k => (mix_child L h h.mix.1.and_self f).2 k 0) (same_refl _)
  constructor
  · rintro ⟨_,w,⟨u,v,e,f,d,j,rfl⟩,f',d',rfl⟩
    obtain ⟨k,k'⟩ := mix_child L h h.mix.1.and_self f'
    have d' := (L.apart_add _ _ _).mp d'
    exact ⟨_,v,⟨u,w,e,f',d'.1,rfl⟩,f,(L.apart_add _ _ _).mpr ⟨d,L.apart_symm d'.2⟩,
      (J f').mpr j,mix_andL L k k'⟩
  · rintro ⟨_,v,⟨u,w,e,f',a,rfl⟩,f,b,j,rfl⟩
    obtain ⟨k,k'⟩ := mix_child L h h.mix.1.and_self f'
    have b := (L.apart_add _ _ _).mp b
    exact ⟨_,w,⟨u,v,e,f,b.1,(J f').mp j,rfl⟩,f',(L.apart_add _ _ _).mpr ⟨a,L.apart_symm b.2⟩,
      (mix_andL L k k').symm⟩

lemma rot_ma01 (L : M.Laws) (h : MGood (.mix (.and x p q) t)) :
    M.eval (.mix (.and x p q) t) s ↔ M.eval (.and x p (.mix q t)) s := by
  have J {u v w : Fs κ τ} (f : M.eval t w) :
      M.conOk (u.b (0::x)) ((M.mix v w).b (1::x)) ↔ M.conOk (u.b (0::x)) (v.b (1::x)) :=
    L.ok_same (same_refl _) (same_mix fun k => (mix_child L h h.mix.1.and_self f).2 k 1)
  constructor
  · rintro ⟨_,w,⟨u,v,e,f,d,j,rfl⟩,f',d',rfl⟩
    obtain ⟨k,k'⟩ := mix_child L h h.mix.1.and_self f'
    have d' := (L.apart_add _ _ _).mp d'
    exact ⟨u,_,e,⟨v,w,f,f',d'.2,rfl⟩,(apart_right L).mpr ⟨d,d'.1⟩,(J f').mpr j,mix_andR L k k'⟩
  · rintro ⟨u,_,e,⟨v,w,f,f',a,rfl⟩,b,j,rfl⟩
    obtain ⟨k,k'⟩ := mix_child L h h.mix.1.and_self f'
    have b := (apart_right L).mp b
    exact ⟨_,w,⟨u,v,e,f,b.1,(J f').mp j,rfl⟩,f',(L.apart_add _ _ _).mpr ⟨b.2,a⟩,
      (mix_andR L k k').symm⟩

lemma side_child (L : M.Laws) (h : MGood t) (m : t.concl y ≠ none)
    (o : ∀ z, t.concl z = none → z ≠ x → z ≠ 0::x → z ≠ 1::x → q.concl z = none) (i : Indep x y)
    (n : q.concl y = none) (g : q.WF) (e : M.eval q v) : (∀ k, y ∉ v.S k) ∧ ∀ k d, d::y ∉ v.S k :=
  ⟨absent L g n e,fun k d => absent L g (o _ (h.child_none m d) (i.symm.cons_ne d)
    (i.symm.cons_ne_cons d 0) (i.symm.cons_ne_cons d 1)) e k⟩

lemma rot_andL (L : M.Laws) (i : Indep x y) (h : MGood (.and x (.un r y p) q)) :
    M.eval (.and x (.un r y p) q) s ↔ M.eval (.un r y (.and x p q)) s := by
  have m := h.and.1.un_seq
  have S {v} (f : M.eval q v) := side_child (x := x) (y := y) L h
    (by rw [Weak.Marked.and_concl_of_ne i.ne.symm (i.symm.ne_cons 0) (i.symm.ne_cons 1)]
        exact or_ne_none_left m)
    (fun z e a b c => by
      rw [Weak.Marked.and_concl_of_ne a b c] at e; exact (Option.or_eq_none_iff.mp e).2) i
    ((h.1.2.2.2.2.2.2 y).resolve_left m) h.and.2.1 f
  constructor
  · rintro ⟨_,v,⟨u,e,rfl⟩,f,a,b,rfl⟩
    obtain ⟨k,k'⟩ := S f
    rw [b_un i] at b
    exact ⟨_,⟨u,v,e,f,(L.apart_ext _ _ _ _ _).mp a,b,rfl⟩,and_unL L i k k'⟩
  · rintro ⟨_,⟨u,v,e,f,a,b,rfl⟩,rfl⟩
    obtain ⟨k,k'⟩ := S f
    exact ⟨_,v,⟨u,e,rfl⟩,f,(L.apart_ext _ _ _ _ _).mpr a,by rw [b_un i]; exact b,(and_unL L i k k').symm⟩

lemma rot_andR (L : M.Laws) (i : Indep x y) (h : MGood (.and x q (.un r y p))) :
    M.eval (.and x q (.un r y p)) s ↔ M.eval (.un r y (.and x q p)) s := by
  have m := h.and.2.un_seq
  have n := (h.1.2.2.2.2.2.2 y).resolve_right m
  have S {v} (f : M.eval q v) := side_child (x := x) (y := y) L h
    (by rw [Weak.Marked.and_concl_of_ne i.ne.symm (i.symm.ne_cons 0) (i.symm.ne_cons 1),n]
        simpa using m)
    (fun z e a b c => by
      rw [Weak.Marked.and_concl_of_ne a b c] at e; exact (Option.or_eq_none_iff.mp e).1) i
    n h.and.1.1 f
  constructor
  · rintro ⟨v,_,f,⟨u,e,rfl⟩,a,b,rfl⟩
    obtain ⟨k,k'⟩ := S f
    rw [b_un i] at b
    exact ⟨_,⟨v,u,f,e,L.apart_symm ((L.apart_ext _ _ _ _ _).mp (L.apart_symm a)),b,rfl⟩,
      and_unR L i k k'⟩
  · rintro ⟨_,⟨v,u,f,e,a,b,rfl⟩,rfl⟩
    obtain ⟨k,k'⟩ := S f
    exact ⟨v,_,f,⟨u,e,rfl⟩,L.apart_symm ((L.apart_ext _ _ _ _ _).mpr (L.apart_symm a)),
      by rw [b_un i]; exact b,(and_unR L i k k').symm⟩

end Fd
end PWS.LKStar.G12.Field
