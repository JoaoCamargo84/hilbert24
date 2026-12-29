import ProofsWithoutSyntax.LKStarG12TintInvariant
import ProofsWithoutSyntax.LKStarG11WeakMark

/-! # c3: marks beside a weakening or a Mix

The tokens of `LKStarG11WeakMark`, with Mix. A contact of a single token may be marked only when
there is a root that is not a copy of a contact. Only the scheme that moves a mark past a weakening
and the two that move it into a Mix can change whether there is one. So one of them is needed. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Tint.MarkMix

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Weak.Marked PWS.LKStar.Weak.Marked.Free
open PWS.LKStar.Weak (addRoot Sole)
open PWS.LKStar.Syn hiding Frame Schema.Step
open PWS.LKStar.Syn.Need (Nm R sch Closed In In.wk In.un In.andL In.andR i₀ i₁ base St Keep Keep.sub un_roots ctr_roots comm_spec assoc_spec
  aaL_facts aaR_facts drop_equiv indep_cons base_suffix base_two base_three keep_of suffix_moved
  andS_aa00 andS_aa01 andS_aa10 andS_aa11)
open PWS.LKStar.Syn.Need.Act (unS andS mem_unS mem_andS mem_unS_self mem_andS_self unS_comm
  mem_unS_child mem_andS_child andS_unL andS_unR input_cases)
open PWS.LKStar.Syn.Need.Col (st_ext NoOr closed_noOr move_eq)
open PWS.LKStar.G12.Erase (Real)

open PWS.LKStar.G12.Tint PWS.LKStar.G12.Tint.Col

open PWS.LKStar.Syn.Need.Act (side l d)
open PWS.LKStar.G12.Need (needed_of)
open Weak.WPT

abbrev State := St (Fin 2) (Fin 2)

def full (u : State) : Prop := ∀ i, i ∈ u.U

/-- A root that is not a copy of a contact. -/
def free (Γ : ASeq) (u : State) : Prop :=
  ∃ r, Γ r ≠ none ∧ ∀ c s, s ∈ u.S c → base r ≠ base s ∨ Γ r ≠ Γ s

def on (r : URule) (a b : Set (Fin 2)) : Prop := r = .ctr ∨ a = ∅ ∧ b = ∅

def model : Col (Fin 2) (Fin 2) where
  neg i := {i}
  pos i := {i}
  on := on
  act _ _ _ := False
  half u z := u.at' z = ∅ ∨ u.at' z = Set.univ
  perm Γ u z := u.at' z = ∅ ∨ full u ∨ free Γ u

variable {p q t : MPT} {x y z s : Addr} {u v w : State} {o : Set (Fin 2)} {c : Fin 2} {r : URule}

lemma join_nil (j : model.Join x u v o) : o = ∅ ∧ (u.at' (0::x) = ∅ ∨ u.at' (0::x) = Set.univ) ∧
    (v.at' (1::x) = ∅ ∨ v.at' (1::x) = Set.univ) := by
  rcases j with j | ⟨h,⟨a,b⟩ | ⟨a,b⟩⟩
  · exact j.elim
  · exact ⟨h,.inl a,b⟩
  · exact ⟨h,b,.inl a⟩

/-- An unused token has no contact, and contacts are literals. -/
def Inv (Γ : ASeq) (u : State) : Prop :=
  (∀ c, c ∉ u.U → u.S c = ∅) ∧ ∀ c s, s ∈ u.S c → ∃ n b, Γ s = some (.lit n b)

lemma ctr_copies (h : MGood (.un .ctr x p)) : ∃ A, p.concl (2::x) = some A ∧
    p.concl (3::x) = some A ∧ (MPT.un .ctr x p).concl x = some A := by
  obtain ⟨A,a,b,k⟩ := ctr_seq_ne_none h.1.2.1
  exact ⟨A,a,b,by simp only [MPT.concl,unOp_self]; exact ctr_seq_eq a b k⟩

lemma un_away (n : z ≠ x) (a : z ≠ i₀ r::x) (b : z ≠ i₁ r::x) :
    (MPT.un r x p).concl z = p.concl z := by
  simp only [MPT.concl]
  exact unOp_of_ne _ _ n (by cases r <;> simp_all [URule.digits,i₀,i₁])

theorem inv (h : MGood p) (e : model.eval p u) : Inv p.concl u := by
  induction p generalizing u with
  | ax a b n =>
    rcases e with rfl | ⟨i,rfl⟩
    · exact ⟨fun _ _ => rfl,fun _ _ m => m.elim⟩
    · refine ⟨fun c k => ?_,fun c s k => ?_⟩
      · have : c ≠ i := k
        ext w; simp [one,model,this]
      · have ab : a ≠ b := h.1
        rcases k with ⟨rfl,-⟩ | ⟨rfl,-⟩
        · exact ⟨_,_,by simp [MPT.concl,axOp]; exact ⟨rfl,rfl⟩⟩
        · exact ⟨_,_,by simp [MPT.concl,axOp,ab.symm]; exact ⟨rfl,rfl⟩⟩
  | star => exact e.elim
  | mix p q i j =>
    obtain ⟨u,v,e,f,-,rfl⟩ := e
    obtain ⟨a,b⟩ := i h.mix.1 e
    obtain ⟨a',b'⟩ := j h.mix.2 f
    refine ⟨fun c k => ?_,fun c s m => ?_⟩
    · simp only [St.add,a c fun m => k (.inl m),a' c fun m => k (.inr m),Set.union_empty]
    · rcases m with m | m
      · obtain ⟨n,b₁,l⟩ := b c s m
        exact ⟨n,b₁,by simp only [MPT.concl,mixOp,l]; rfl⟩
      · obtain ⟨n,b₁,l⟩ := b' c s m
        have : p.concl s = none := (h.1.2.2 s).resolve_right (by rw [l]; simp)
        exact ⟨n,b₁,by simp only [MPT.concl,mixOp,this,l]; rfl⟩
  | mark x p i => exact i h.mark e.1
  | wk x A p i =>
    obtain ⟨a,b⟩ := i h.wk e
    refine ⟨a,fun c s m => ?_⟩
    have n : s ≠ x := by rintro rfl; exact mem_none (absent h.wk.1 h.1.2 e) m
    obtain ⟨k,b',l⟩ := b c s m
    exact ⟨k,b',by simp only [MPT.concl,addRoot,n,if_false]; exact l⟩
  | un r x p i =>
    obtain ⟨u,e,d,rfl⟩ := e
    obtain ⟨a,b⟩ := i h.un e
    refine ⟨fun c k => by ext w; simp [St.un,unS,a c k],fun c s m => ?_⟩
    by_cases n : s = x
    · subst n
      rw [St.un,mem_unS_self] at m
      rcases d with rfl | ⟨d,d'⟩
      · obtain ⟨A,h₁,h₂,h₃⟩ := ctr_copies h
        rw [h₃,← h₁]
        rcases m with m | m
        · exact b c _ m
        · rw [h₁,← h₂]; exact b c _ m
      · rcases m with m | m
        exacts [(mem_none d m).elim,(mem_none d' m).elim]
    · obtain ⟨m,n₀,n₁⟩ := (mem_unS n).mp m
      rw [un_away n n₀ n₁]; exact b c s m
  | and x p q i j =>
    obtain ⟨u,v,o,e,f,d,k,rfl⟩ := e
    obtain ⟨rfl,-,-⟩ := join_nil k
    obtain ⟨a,b⟩ := i h.and.1 e
    obtain ⟨a',b'⟩ := j h.and.2 f
    refine ⟨fun c l => ?_,fun c s m => ?_⟩
    · ext w; simp [St.and,andS,a c fun m => l (.inl m),a' c fun m => l (.inr m)]
    · by_cases n : s = x
      · subst n; rw [St.and,mem_andS_self] at m; exact m.elim
      obtain ⟨m,n₀,n₁⟩ := (mem_andS n).mp m
      rw [Weak.Marked.and_concl_of_ne n n₀ n₁]
      have := h.1.2.2.2.2.2.2 s
      rcases m with m | m
      · obtain ⟨n,b₁,l⟩ := b c s m
        exact ⟨n,b₁,by rw [l]; rfl⟩
      · obtain ⟨n,b₁,l⟩ := b' c s m
        have : p.concl s = none := this.resolve_right (by rw [l]; simp)
        exact ⟨n,b₁,by rw [this,l]; rfl⟩

/-- An input that a rule forbids as a contact is a free root. -/
lemma free_input {d : ℕ} (h : MGood p) (e : model.eval p u) (b : base (d::x) = d::x)
    (k : p.concl (d::x) ≠ none) (n : u.at' (d::x) = ∅) : free p.concl u := by
  refine ⟨d::x,k,fun c s m => .inl fun f => ?_⟩
  have r := roots h.1 e (z := s) (fun l => mem_none l m)
  have : d::x <:+ s := by rw [← b,f]; exact base_suffix s
  exact mem_none n (h.2 _ _ k r this ▸ m)

lemma full_of (I : Inv p.concl u) (h : u.at' z = Set.univ) : full u := fun i => by
  by_contra k
  have : i ∈ u.at' z := by rw [h]; trivial
  have m : z ∈ u.S i := this
  rw [I.1 i k] at m; exact m

/-- A new root that is no literal is free. -/
lemma free_new {Γ : ASeq} (I : Inv Γ u) (k : Γ x ≠ none) (n : ∀ m b, Γ x ≠ some (.lit m b)) :
    free Γ u := ⟨x,k,fun c s m => .inr fun f => by
  obtain ⟨a,b,l⟩ := I.2 c s m
  exact n a b (f.trans l)⟩

lemma perm_input {d : ℕ} (h : MGood p) (e : model.eval p u) (b : base (d::x) = d::x)
    (k : p.concl (d::x) ≠ none) (n : u.at' (d::x) = ∅ ∨ u.at' (d::x) = Set.univ) :
    full u ∨ free p.concl u := by
  rcases n with n | n
  · exact .inr (free_input h e b k n)
  · exact .inl (full_of (inv h e) n)

/-- A disjunction leaves a free root on both sides. -/
lemma un_or (h : MGood (.un r x p)) (e : model.eval p u)
    (a : model.on r (u.at' (i₀ r::x)) (u.at' (i₁ r::x))) (n : r ≠ .ctr) :
    free p.concl u ∧ free (MPT.un r x p).concl (u.un r x) := by
  have a' := a.resolve_left n
  have I : Inv (MPT.un r x p).concl (u.un r x) := inv h ⟨u,e,a,rfl⟩
  have k := h.1.2.1
  have new : (∀ m b, (MPT.un r x p).concl x ≠ some (.lit m b)) := by
    simp only [MPT.concl,unOp_self]
    intro m b
    cases r
    · simp only [URule.seq]; cases p.concl (0::x) <;> simp
    · simp only [URule.seq]; cases p.concl (1::x) <;> simp
    · simp only [URule.seq]; cases p.concl (0::x) <;> cases p.concl (1::x) <;> simp
    · exact (n rfl).elim
  refine ⟨?_,free_new I (by simpa only [MPT.concl,unOp_self] using h.1.2.1) new⟩
  cases r
  · exact free_input (d:=0) h.un e rfl (by rintro l; simp [URule.seq,l] at k) a'.1
  · exact free_input (d:=1) h.un e rfl (by rintro l; simp [URule.seq,l] at k) a'.2
  · exact free_input (d:=0) h.un e rfl (by rintro l; simp [URule.seq,l] at k) a'.1
  · exact (n rfl).elim

lemma un_ctr (h : MGood (.un .ctr x p)) (e : model.eval p u) :
    free (MPT.un .ctr x p).concl (u.un .ctr x) ↔ free p.concl u := by
  obtain ⟨A,h₂,h₃,hx⟩ := ctr_copies h
  let f (z : Addr) : Addr := if z = 2::x ∨ z = 3::x then x else z
  have fb (z) : base (f z) = base z := by
    simp only [f]; split_ifs with k
    · rcases k with rfl | rfl
      exacts [base_two.symm,base_three.symm]
    · rfl
  have fc {z} (k : p.concl z ≠ none) : (MPT.un .ctr x p).concl (f z) = p.concl z := by
    simp only [f]; split_ifs with l
    · rcases l with rfl | rfl
      exacts [hx.trans h₂.symm,hx.trans h₃.symm]
    · push Not at l
      exact un_away (by rintro rfl; exact k h.1.2.2) l.1 l.2
  have fs {z} (k : (MPT.un .ctr x p).concl z ≠ none) : ∃ z', p.concl z' ≠ none ∧ f z' = z := by
    by_cases n : z = x
    · exact ⟨2::x,by rw [h₂]; simp,by simp [f,n]⟩
    have a : z ≠ 2::x ∧ z ≠ 3::x := by
      constructor <;> rintro rfl <;> simp [MPT.concl,unOp,URule.digits] at k
    exact ⟨z,by rwa [un_away (r := .ctr) n a.1 a.2] at k,by simp [f,a]⟩
  have r {c s} (m : s ∈ u.S c) : p.concl s ≠ none := roots h.un.1 e fun l => mem_none l m
  have cf {c s} (m : s ∈ u.S c) : f s ∈ (u.un .ctr x).S c := by
    simp only [f]; split_ifs with l
    · exact mem_unS_self.mpr (by rcases l with rfl | rfl; exacts [.inl m,.inr m])
    · push Not at l
      exact (mem_unS (by rintro rfl; exact r m h.1.2.2)).mpr ⟨m,l.1,l.2⟩
  have cs {c s} (m : s ∈ (u.un .ctr x).S c) : ∃ s', s' ∈ u.S c ∧ f s' = s := by
    by_cases n : s = x
    · subst n
      rcases mem_unS_self.mp m with m | m
      · exact ⟨_,m,by simp [f,i₀]⟩
      · exact ⟨_,m,by simp [f,i₁]⟩
    · obtain ⟨m,a,b⟩ := (mem_unS n).mp m
      exact ⟨s,m,by simp only [f]; rw [if_neg (by rintro (l | l); exacts [a l,b l])]⟩
  constructor
  · rintro ⟨z,k,l⟩
    obtain ⟨z,k',rfl⟩ := fs k
    refine ⟨z,k',fun c s m => ?_⟩
    have := l c _ (cf m)
    rwa [fb,fb,fc k',fc (r m)] at this
  · rintro ⟨z,k,l⟩
    refine ⟨f z,by rw [fc k]; exact k,fun c s m => ?_⟩
    obtain ⟨s,m',rfl⟩ := cs m
    rw [fb,fb,fc k,fc (r m')]; exact l c s m'

lemma and_free (h : MGood (.and x p q)) (e : model.eval p u) (f : model.eval q v)
    (d : Disjoint u.U v.U) (j : model.Join x u v o) :
    free (MPT.and x p q).concl (u.and x v o) := by
  refine free_new (x := x) (inv h ⟨u,v,o,e,f,d,j,rfl⟩) h.and_self ?_
  simp only [MPT.concl,andOp_self,andSeq,andV]
  cases p.concl (0::x) <;> cases q.concl (1::x) <;> simp

theorem laws : model.Laws (fun _ => True) (fun n => n = .m2wk ∨ n = .m2mixL ∨ n = .m2mixR) := by
  constructor
  case half_none => exact .inl
  case perm_none => exact .inl
  case half_perm =>
    rintro p u z h - - e (k | k)
    · exact .inl k
    · exact .inr (.inl (full_of (inv h e) k))
  case leaf =>
    intro x y n i h
    have xy : x ≠ y := h.1
    have no : ¬ (full (model.one i x y) ∨ free (MPT.ax x y n).concl (model.one i x y)) := by
      rintro (k | ⟨r,k,l⟩)
      · have a : 0 = i := k 0
        have b : 1 = i := k 1
        exact absurd (a.trans b.symm) (by decide)
      · have : r = x ∨ r = y := by
          by_contra m; push Not at m
          exact k (by simp [MPT.concl,axOp,m.1,m.2])
        rcases this with rfl | rfl
        · exact (l i r (.inl ⟨rfl,rfl⟩)).elim (· rfl) (· rfl)
        · exact (l i r (.inr ⟨rfl,rfl⟩)).elim (· rfl) (· rfl)
    constructor <;> rintro (k | k)
    · exact mem_none k (.inl ⟨rfl,rfl⟩ : x ∈ (model.one i x y).S i)
    · exact no k
    · exact mem_none k (.inr ⟨rfl,rfl⟩ : y ∈ (model.one i x y).S i)
    · exact no k
  case half_move => intro τ u z; simp only [model,St.at_move]
  case perm_move =>
    intro τ p u z h d k e _
    simp only [model,St.at_move]
    refine or_congr_right (or_congr_right ?_)
    have r {c s} (m : s ∈ u.S c) : p.concl s ≠ none := roots h e fun l => mem_none l m
    have cc (z) : (p.readdress τ).concl (τ z) = p.concl z := by
      rw [concl_readdress _ _ d,Equiv.symm_apply_apply]
    have occ {z} (m : p.concl z ≠ none) : p.Occurs z := MPT.occurs_of_concl m
    constructor
    · rintro ⟨z,m,l⟩
      obtain ⟨z,rfl⟩ := τ.surjective z
      rw [cc] at m
      refine ⟨z,m,fun c s n => ?_⟩
      have := l c (τ s) (by change τ.symm (τ s) ∈ u.S c; rwa [Equiv.symm_apply_apply])
      rwa [cc,cc,ne_eq,k z s (occ m) (occ (r n))] at this
    · rintro ⟨z,m,l⟩
      refine ⟨τ z,by rwa [cc],fun c s n => ?_⟩
      obtain ⟨s,rfl⟩ := τ.surjective s
      have n' : s ∈ u.S c := by
        change τ.symm (τ s) ∈ u.S c at n; rwa [Equiv.symm_apply_apply] at n
      rw [cc,cc,ne_eq,k z s (occ m) (occ (r n'))]; exact l c s n'
  case on_none => exact fun _ => .inr ⟨rfl,rfl⟩
  case on_left => exact fun _ => .inl rfl
  case on_right => exact fun _ => .inl rfl
  case on_comm => exact fun _ => .inl rfl
  case on_assoc => exact fun _ _ => ⟨.inl rfl,.inl rfl⟩
  case on_or₁ => intro a B; simp [model,on]
  case on_or₀ => intro a B; simp [model,on]
  case half_un =>
    intro r y p u z _ _ _ _ i
    simp only [model,St.at_un i.ne.symm (i.cons_ne _).symm (i.cons_ne _).symm]
  case perm_un =>
    intro r y p u z h _ e a i _ _
    simp only [model,St.at_un i.ne.symm (i.cons_ne _).symm (i.cons_ne _).symm]
    by_cases n : r = .ctr
    · subst n; exact or_congr_right (or_congr_right (un_ctr h e))
    · obtain ⟨f,g⟩ := un_or h e a n
      exact iff_of_true (.inr (.inr g)) (.inr (.inr f))
  case perm_root =>
    intro r y p u h _ e a
    by_cases n : r = .ctr
    · subst n
      simp only [model,St.at_un_self,Set.union_empty_iff]
      have : full (u.un .ctr y) ↔ full u := Iff.rfl
      rw [un_ctr h e,this]; tauto
    · obtain ⟨f,g⟩ := un_or h e a n
      exact iff_of_true (.inr (.inr g)) ⟨.inr (.inr f),.inr (.inr f)⟩
  case perm_wk => intro _ _ _ _ _ _ _ _ _ no; exact (no (.inl rfl)).elim
  case half_andL =>
    intro y p q u v o z h _ e f d j i m
    simp only [model,(viewL (o := o) h e f d).at' z i m]
  case half_andR =>
    intro y p q u v o z h _ e f d j i m
    simp only [model,(viewR (o := o) h e f d).at' z i m]
  case perm_andL =>
    intro y p q u v o z h _ e f d j i m _
    refine iff_of_true (.inr (.inr (and_free h e f d j))) (.inr ?_)
    exact perm_input (d:=0) h.and.1 e rfl h.1.2.2.1 (join_nil j).2.1
  case perm_andR =>
    intro y p q u v o z h _ e f d j i m _
    refine iff_of_true (.inr (.inr (and_free h e f d j))) (.inr ?_)
    exact perm_input (d:=1) h.and.2 f rfl h.1.2.2.2.1 (join_nil j).2.2
  case half_mix =>
    intro p q u v z h _ e f d m
    have nz : v.at' z = ∅ := absent h.mix.2.1 ((h.1.2.2 z).resolve_left m) f
    simp only [model,at_add,nz,Set.union_empty]
  case perm_mix =>
    intro _ _ _ _ _ _ _ _ _ _ _ no; exact (no ⟨.inr (.inl rfl),.inr (.inr rfl)⟩).elim
  case act_perm => intro _ _ _ _ _ _ _ _ _ _ _ j; exact j.elim

/-! ## The example -/

/-- Two axioms joined by weakenings, with a contraction on one side. -/
def pair : Weak.WPT := side (un .ctr [1,0] (and [6]
  (wk [0,6] (l 6) (ax [2,1,0] [4] 1)) (wk [1,6] (l 7) (ax [3,1,0] [5] 1))))

def core : Weak.WPT := wk [0] (.conj (l 5) (l 1)) (wk [6] (.conj (l 6) (l 7))
  (wk [4] (d 1) (wk [5] (d 1) (ax [1] [2] 0))))

lemma same : PWS.LKStar.Syn.Need.Check.same 14 pair core = true := by decide +kernel

set_option linter.unusedSimpArgs false in
lemma state : ∃ u, model.eval (embed pair) u ∧ u.at' [4] ≠ ∅ := by
  let M := model
  have w : M.eval (.and [6] (.wk [0,6] (l 6) (.ax [2,1,0] [4] 1))
      (.wk [1,6] (l 7) (.ax [3,1,0] [5] 1))) _ :=
    ⟨M.one 0 [2,1,0] [4],M.one 1 [3,1,0] [5],∅,.inr ⟨0,rfl⟩,.inr ⟨1,rfl⟩,by simp [one],
      .inr ⟨rfl,.inl ⟨one_at (by decide) (by decide),.inl (one_at (by decide) (by decide))⟩⟩,rfl⟩
  have z : M.eval (.un .ctr [1,0] (.and [6] (.wk [0,6] (l 6) (.ax [2,1,0] [4] 1))
      (.wk [1,6] (l 7) (.ax [3,1,0] [5] 1)))) _ := ⟨_,w,.inl rfl,rfl⟩
  refine ⟨_,⟨.none',_,∅,.inl rfl,z,by simp [St.none'],
    .inr ⟨rfl,.inl ⟨St.at_none,.inr ?_⟩⟩,rfl⟩,?_⟩
  · refine Set.eq_univ_of_forall fun c => ?_
    fin_cases c <;> simp [M,St.at',St.and,St.un,andS,unS,one,model,i₀,i₁]
  · exact Set.nonempty_iff_ne_empty.mp
      ⟨0,by simp [M,St.at',St.and,St.un,andS,unS,one,model,i₀,i₁]⟩

/-- **One of the schemes that move a mark past a weakening or into a Mix is needed.** -/
theorem markmix_needed (𝓝 : List Schema) (sub : 𝓝 ⊆ linear) (a : s_m2wk ∉ 𝓝) (b : s_m2mixL ∉ 𝓝)
    (c : s_m2mixR ∉ 𝓝) : ¬ Presents 𝓝 := by
  obtain ⟨ha,hb,i⟩ := PWS.LKStar.Syn.Need.Check.same_spec same
  have cl : Closed (fun _ => True) := ⟨fun _ => ⟨trivial,trivial⟩,fun _ => ⟨trivial,trivial⟩⟩
  exact needed_of (invariant laws cl fun _ h => h) cl ha hb (fun _ _ _ => trivial) i
    (ne_of (z := [4]) (x := [1]) (y := [2]) (n := 0) state rfl (by decide) (by decide)) 𝓝 sub
    (by rintro _ (rfl | rfl | rfl) <;> assumption)

end PWS.LKStar.G12.Tint.MarkMix
