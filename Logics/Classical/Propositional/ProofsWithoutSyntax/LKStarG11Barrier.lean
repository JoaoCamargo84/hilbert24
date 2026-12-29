import ProofsWithoutSyntax.LKStarG11ColourSide
import ProofsWithoutSyntax.LKStarG11Direct

/-! # A weakening cannot pass a contraction of two links

A state follows one or two links of a proof. It records the roots they reach (`a`), whether there
are two links (`two`), and whether a contraction has joined them (`b`). The other roots are unused.
`dn` is the set of unused roots that were introduced after the contraction. If an unused
conjunction was introduced before it, all unused roots count as introduced before, because they
can be moved into a premise of this conjunction. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Syn.Need.Barrier

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Weak.Marked PWS.LKStar.Weak.Marked.Free
open PWS.LKStar.Weak (addRoot Sole)
open Act (unS mem_unS mem_unS_self mem_unS_child unS_comm)
open Col (NoOr closed_noOr)

variable {p q t : MPT} {x y z i j k l : Addr} {A B : Formula} {r r' : URule} {Γ Δ Θ : ASeq}
  {X Y : Set Addr} {c c' : Prop} {n : ℕ}

@[ext] structure Bs where
  a : Set Addr
  dn : Set Addr
  two : Prop
  b : Prop

variable {u v w s : Bs} {P Q R : Bs → Prop}

/-- An unused conjunction that was introduced before the contraction. -/
def Anchor (Γ : ASeq) (u : Bs) : Prop :=
  ∃ r C D, Γ r = some (.conj C D) ∧ r ∉ u.a ∧ r ∉ u.dn

def Low (Γ : ASeq) (u : Bs) : Prop := u.b ∧ ¬ Anchor Γ u

/-- Introduce unused roots, after the contraction if `c` holds. -/
def add (X : Set Addr) (c : Prop) (u : Bs) : Bs := ⟨u.a,{z | z ∈ u.dn ∨ c ∧ z ∈ X},u.two,u.b⟩

/-- Both inputs are reached by one of two links. -/
def Meets (r : URule) (x : Addr) (u : Bs) : Prop := i₀ r::x ∈ u.a ∧ i₁ r::x ∈ u.a ∧ u.two

def un (r : URule) (x : Addr) (u : Bs) : Bs :=
  ⟨unS r x u.a (i₀ r::x ∈ u.a ∨ i₁ r::x ∈ u.a),
    {z | ¬ Meets r x u ∧ z ∈ unS r x u.dn (i₀ r::x ∈ u.dn ∧ i₁ r::x ∈ u.dn)},u.two,
    u.b ∨ Meets r x u⟩

/-- The new roots of a conjunction at `x` seen from one premise. -/
def fresh (x j : Addr) (Δ : ASeq) : Set Addr := {z | z = x ∨ z ≠ j ∧ Δ z ≠ none}

/-- A conjunction with the unused input `i` in the premise with links. -/
def side (i : Addr) (X : Set Addr) (u : Bs) : Bs :=
  ⟨u.a,{z | i ∈ u.dn ∧ (z ∈ u.dn ∧ z ≠ i ∨ z ∈ X)},u.two,u.b⟩

def join (i j x : Addr) (u v : Bs) : Bs :=
  ⟨{z | z = x ∨ (z ∈ u.a ∧ z ≠ i ∨ z ∈ v.a ∧ z ≠ j)},∅,True,False⟩

def Comb (i j x : Addr) (Γ Δ : ASeq) (P Q : Bs → Prop) (s : Bs) : Prop :=
  (∃ u, P u ∧ i ∉ u.a ∧ s = side i (fresh x j Δ) u) ∨
  (∃ v, Q v ∧ j ∉ v.a ∧ s = side j (fresh x i Γ) v) ∨
  ∃ u v, P u ∧ Q v ∧ i ∈ u.a ∧ j ∈ v.a ∧ ¬ u.two ∧ ¬ v.two ∧ s = join i j x u v

def eval : MPT → Bs → Prop
  | .ax x y _ => fun s => s = ⟨{x,y},∅,False,False⟩
  | .star | .mix .. => fun _ => False
  | .un r x p => fun s => ∃ u, eval p u ∧ s = un r x u
  | .wk x _ p => fun s => ∃ u, eval p u ∧ s = add {x} (Low p.concl u) u
  | .mark x p => fun s => eval p s ∧ x ∉ s.a
  | .and x p q => Comb (0::x) (1::x) x p.concl q.concl (eval p) (eval q)

lemma join_comm : join i j x u v = join j i x v u := by
  ext z <;> simp only [join]; simp only [Set.mem_setOf_eq]; tauto

lemma comb_comm : Comb i j x Γ Δ P Q s ↔ Comb j i x Δ Γ Q P s := by
  suffices ∀ {i j Γ Δ P Q}, Comb i j x Γ Δ P Q s → Comb j i x Δ Γ Q P s from ⟨this,this⟩
  rintro i j Γ Δ P Q (h | h | ⟨u,v,a,b,c,d,e,f,rfl⟩)
  · exact .inr (.inl h)
  · exact .inl h
  · exact .inr (.inr ⟨v,u,b,a,d,c,f,e,join_comm⟩)

/-! ## What holds at every state -/

structure Inv (Γ : ASeq) (u : Bs) : Prop where
  a : ∀ z ∈ u.a, Γ z ≠ none
  dn : ∀ z ∈ u.dn, Γ z ≠ none
  apart : ∀ z ∈ u.a, z ∉ u.dn
  b : u.b → u.two
  low : ∀ {z}, z ∈ u.dn → u.b
  anchor : Anchor Γ u → u.dn = ∅
  one : ¬ u.two → ∀ r ∈ u.a, ∀ s ∈ u.a, Γ r = Γ s → r = s

lemma Inv.isLow (I : Inv Γ u) (h : z ∈ u.dn) : Low Γ u :=
  ⟨I.low h,fun f => by rw [I.anchor f] at h; exact h⟩

lemma inv_add (I : Inv Γ u) (n : Γ x = none) : Inv (addRoot x A Γ) (add {x} (Low Γ u) u) := by
  have e {z} (k : Γ z ≠ none) : addRoot x A Γ z = Γ z := by
    have : z ≠ x := by rintro rfl; exact k n
    simp [addRoot,this]
  constructor
  · intro z h; rw [e (I.a z h)]; exact I.a z h
  · rintro z (h | ⟨-,rfl⟩)
    · rw [e (I.dn z h)]; exact I.dn z h
    · simp [addRoot]
  · rintro z h (k | ⟨-,rfl⟩)
    exacts [I.apart z h k,I.a _ h n]
  · exact I.b
  · rintro z (h | h); exacts [I.low h,h.1.1]
  · rintro ⟨r,C,D,f,g,h⟩
    simp only [add,Set.mem_setOf_eq,not_or,Set.mem_singleton_iff] at h
    ext z
    simp only [add,Set.mem_setOf_eq,Set.mem_singleton_iff,Set.mem_empty_iff_false,iff_false]
    by_cases k : r = x
    · have nl : ¬ Low Γ u := fun l => h.2 ⟨l,k⟩
      rintro (m | m); exacts [nl (I.isLow m),nl m.1]
    · have an : Anchor Γ u := ⟨r,C,D,by simpa [addRoot,k] using f,g,h.1⟩
      rintro (m | m)
      · rw [I.anchor an] at m; exact m
      · exact m.1.2 an
  · intro h r hr s hs k
    rw [e (I.a r hr),e (I.a s hs)] at k; exact I.one h r hr s hs k

lemma un_away (n : z ≠ x) (a : z ≠ 2::x) (b : z ≠ 3::x) :
    (MPT.un .ctr x p).concl z = p.concl z := Direct.un_away (r := .ctr) n a b

lemma ctr_copies (h : MGood (.un .ctr x p)) : ∃ A, p.concl (2::x) = some A ∧
    p.concl (3::x) = some A ∧ (MPT.un .ctr x p).concl x = some A := by
  obtain ⟨A,a,b,k⟩ := ctr_seq_ne_none h.1.2.1
  exact ⟨A,a,b,by simp only [MPT.concl,unOp_self]; exact ctr_seq_eq a b k⟩

lemma mem_un_a (n : z ≠ x) : z ∈ (un .ctr x u).a ↔ z ∈ u.a ∧ z ≠ 2::x ∧ z ≠ 3::x := mem_unS n
lemma mem_un_a_self : x ∈ (un .ctr x u).a ↔ 2::x ∈ u.a ∨ 3::x ∈ u.a := mem_unS_self
lemma mem_un_dn (n : z ≠ x) : z ∈ (un .ctr x u).dn ↔
    ¬ Meets .ctr x u ∧ z ∈ u.dn ∧ z ≠ 2::x ∧ z ≠ 3::x := and_congr_right fun _ => mem_unS n
lemma mem_un_dn_self : x ∈ (un .ctr x u).dn ↔ ¬ Meets .ctr x u ∧ 2::x ∈ u.dn ∧ 3::x ∈ u.dn :=
  and_congr_right fun _ => mem_unS_self

lemma inv_un (h : MGood (.un .ctr x p)) (I : Inv p.concl u) :
    Inv (MPT.un .ctr x p).concl (un .ctr x u) := by
  obtain ⟨A,h₂,h₃,hx⟩ := ctr_copies h
  have nx := h.1.2.2
  have rt {z} (n : z ≠ x) (a : z ≠ 2::x) (b : z ≠ 3::x) (k : p.concl z ≠ none) :
      (MPT.un .ctr x p).concl z ≠ none := by rwa [un_away n a b]
  have hx' : (MPT.un .ctr x p).concl x ≠ none := by rw [hx]; simp
  constructor
  · intro z m
    by_cases n : z = x
    · subst n; exact hx'
    · obtain ⟨m,a,b⟩ := (mem_un_a n).mp m; exact rt n a b (I.a z m)
  · intro z m
    by_cases n : z = x
    · subst n; exact hx'
    · obtain ⟨-,m,a,b⟩ := (mem_un_dn n).mp m; exact rt n a b (I.dn z m)
  · intro z m m'
    by_cases n : z = x
    · subst n
      obtain ⟨-,a,b⟩ := mem_un_dn_self.mp m'
      rcases mem_un_a_self.mp m with m | m
      exacts [I.apart _ m a,I.apart _ m b]
    · exact I.apart z ((mem_un_a n).mp m).1 ((mem_un_dn n).mp m').2.1
  · rintro (h | h); exacts [I.b h,h.2.2]
  · intro z m
    by_cases n : z = x
    · subst n; exact .inl (I.low (mem_un_dn_self.mp m).2.1)
    · exact .inl (I.low ((mem_un_dn n).mp m).2.1)
  · rintro ⟨r,C,D,f,g,k⟩
    by_cases me : Meets .ctr x u
    · ext z; exact iff_of_false (fun m => m.1 me) id
    have an : Anchor p.concl u := by
      by_cases n : r = x
      · subst n
        rw [mem_un_a_self,not_or] at g
        rw [mem_un_dn_self] at k
        rw [hx] at f
        by_cases d : 2::r ∈ u.dn
        · exact ⟨3::r,C,D,h₃.trans f,g.2,fun e => k ⟨me,d,e⟩⟩
        · exact ⟨2::r,C,D,h₂.trans f,g.1,d⟩
      · have a : r ≠ 2::x ∧ r ≠ 3::x := by
          constructor <;> rintro rfl <;> simp [MPT.concl,unOp,URule.digits] at f
        rw [mem_un_a n] at g; rw [mem_un_dn n] at k; rw [un_away n a.1 a.2] at f
        exact ⟨r,C,D,f,fun e => g ⟨e,a⟩,fun e => k ⟨me,e,a⟩⟩
    ext z
    refine iff_of_false (fun m => ?_) id
    by_cases n : z = x
    · subst n; have := (mem_un_dn_self.mp m).2.1; rw [I.anchor an] at this; exact this
    · have := ((mem_un_dn n).mp m).2.1; rw [I.anchor an] at this; exact this
  · intro nt
    -- every reached root comes from a reached root with the same formula
    have back {z} (m : z ∈ (un .ctr x u).a) : ∃ z', z' ∈ u.a ∧
        p.concl z' = (MPT.un .ctr x p).concl z ∧ z = if z' = 2::x ∨ z' = 3::x then x else z' := by
      by_cases n : z = x
      · subst n
        rcases mem_un_a_self.mp m with m | m
        · exact ⟨_,m,h₂.trans hx.symm,by simp⟩
        · exact ⟨_,m,h₃.trans hx.symm,by simp⟩
      · obtain ⟨m,a,b⟩ := (mem_un_a n).mp m
        exact ⟨z,m,(un_away n a b).symm,by simp [a,b]⟩
    intro r hr s hs e
    obtain ⟨r',a,b,rfl⟩ := back hr
    obtain ⟨s',a',b',rfl⟩ := back hs
    rw [I.one nt r' a s' a' (b.trans (e.trans b'.symm))]

/-- The conclusion of a conjunction, for either order of its premises. -/
structure Concl (i j x : Addr) (Γ Δ Θ : ASeq) : Prop where
  self : ∃ C D, Θ x = some (.conj C D)
  left : ∀ z, Γ z ≠ none → z ≠ i → Θ z = Γ z
  right : ∀ z, Δ z ≠ none → z ≠ j → Θ z = Δ z
  back : ∀ z, Θ z ≠ none → z = x ∨ z ≠ i ∧ Γ z ≠ none ∨ z ≠ j ∧ Δ z ≠ none
  xl : Γ x = none
  xr : Δ x = none
  dis : ∀ z, Γ z = none ∨ Δ z = none
  il : Γ i ≠ none
  jr : Δ j ≠ none

lemma Concl.symm (c : Concl i j x Γ Δ Θ) : Concl j i x Δ Γ Θ :=
  ⟨c.self,c.right,c.left,fun z h => by have := c.back z h; tauto,c.xr,c.xl,fun z => (c.dis z).symm,
    c.jr,c.il⟩

lemma concl_and (h : MGood (.and x p q)) :
    Concl (0::x) (1::x) x p.concl q.concl (MPT.and x p q).concl := by
  obtain ⟨-,-,l,r,xl,xr,d⟩ := h.1
  obtain ⟨A,e⟩ := Option.ne_none_iff_exists'.mp l
  obtain ⟨B,e'⟩ := Option.ne_none_iff_exists'.mp r
  have l1 : p.concl (1::x) = none := (d _).resolve_right r
  have r0 : q.concl (0::x) = none := (d _).resolve_left l
  refine ⟨⟨A,B,by simp [MPT.concl,andOp_self,andSeq,andV,e,e']⟩,fun z m n => ?_,fun z m n => ?_,
    fun z m => ?_,xl,xr,d,l,r⟩
  · have nx : z ≠ x := by rintro rfl; exact m xl
    have n1 : z ≠ 1::x := by rintro rfl; exact m l1
    rw [Weak.Marked.and_concl_of_ne nx n n1,(d z).resolve_left m]; simp
  · have nx : z ≠ x := by rintro rfl; exact m xr
    have n0 : z ≠ 0::x := by rintro rfl; exact m r0
    rw [Weak.Marked.and_concl_of_ne nx n0 n,(d z).resolve_right m]; simp
  · by_cases nx : z = x
    · exact .inl nx
    by_cases n0 : z = 0::x
    · subst n0; simp [MPT.concl,andOp] at m
    by_cases n1 : z = 1::x
    · subst n1; simp [MPT.concl,andOp] at m
    rw [Weak.Marked.and_concl_of_ne nx n0 n1] at m
    by_cases k : p.concl z = none
    · rw [k] at m; exact .inr (.inr ⟨n1,by simpa using m⟩)
    · exact .inr (.inl ⟨n0,k⟩)

lemma inv_side (co : Concl i j x Γ Δ Θ) (I : Inv Γ u) (n : i ∉ u.a) :
    Inv Θ (side i (fresh x j Δ) u) := by
  have keep {z} (m : z ∈ u.a) : Θ z = Γ z := co.left z (I.a z m) fun e => n (e ▸ m)
  obtain ⟨C,D,hx⟩ := co.self
  constructor
  · intro z m; rw [keep m]; exact I.a z m
  · rintro z ⟨-,⟨m,n⟩ | rfl | ⟨n,m⟩⟩
    · rw [co.left z (I.dn z m) n]; exact I.dn z m
    · rw [hx]; simp
    · rw [co.right z m n]; exact m
  · rintro z m ⟨-,⟨m',-⟩ | rfl | ⟨-,m'⟩⟩
    · exact I.apart z m m'
    · exact I.a _ m co.xl
    · exact m' ((co.dis z).resolve_left (I.a z m))
  · exact I.b
  · exact fun m => I.low m.1
  · rintro ⟨r,C',D',f,g,k⟩
    ext z
    refine iff_of_false (fun m => ?_) id
    have lo := I.isLow m.1
    rcases co.back r (by rw [f]; simp) with rfl | ⟨a,b⟩ | ⟨a,b⟩
    · exact k ⟨m.1,.inr (.inl rfl)⟩
    · exact lo.2 ⟨r,C',D',(co.left r b a).symm.trans f,g,fun e => k ⟨m.1,.inl ⟨e,a⟩⟩⟩
    · exact k ⟨m.1,.inr (.inr ⟨a,b⟩)⟩
  · intro nt r hr s hs e
    rw [keep hr,keep hs] at e; exact I.one nt r hr s hs e

lemma inv_join (co : Concl i j x Γ Δ Θ) (I : Inv Γ u) (J : Inv Δ v) : Inv Θ (join i j x u v) := by
  obtain ⟨C,D,hx⟩ := co.self
  refine ⟨?_,fun _ m => m.elim,fun _ _ m => m,fun h => h.elim,fun m => m.elim,fun _ => rfl,
    fun h => (h trivial).elim⟩
  rintro z (rfl | ⟨m,n⟩ | ⟨m,n⟩)
  · rw [hx]; simp
  · rw [co.left z (I.a z m) n]; exact I.a z m
  · rw [co.right z (J.a z m) n]; exact J.a z m

lemma inv_comb (co : Concl i j x Γ Δ Θ) (I : ∀ {u}, P u → Inv Γ u) (J : ∀ {v}, Q v → Inv Δ v)
    (h : Comb i j x Γ Δ P Q s) : Inv Θ s := by
  rcases h with ⟨u,e,n,rfl⟩ | ⟨v,e,n,rfl⟩ | ⟨u,v,e,f,-,-,-,-,rfl⟩
  · exact inv_side co (I e) n
  · exact inv_side co.symm (J e) n
  · exact inv_join co (I e) (J f)

theorem inv (h : MGood p) (g : In NoOr p.concl) (e : eval p u) : Inv p.concl u := by
  induction p generalizing u with
  | ax a b n =>
    subst e
    have ab : a ≠ b := h.1
    refine ⟨?_,fun _ m => m.elim,fun _ _ m => m,fun h => h.elim,fun m => m.elim,fun _ => rfl,?_⟩
    · rintro z (rfl | rfl) <;> simp [MPT.concl,axOp]; split_ifs <;> simp
    · rintro - r (rfl | rfl) s (rfl | rfl) k <;> simp_all [MPT.concl,axOp]
  | star | mix => exact e.elim
  | mark x p i => exact i h.mark g e.1
  | wk x A p i =>
    obtain ⟨u,e,rfl⟩ := e
    exact inv_add (i h.wk (g.wk h) e) h.1.2
  | un r x p i =>
    obtain ⟨u,e,rfl⟩ := e
    obtain rfl := Direct.no_disj (by simp [NoOr]) h g
    exact inv_un h (i h.un (g.un closed_noOr h) e)
  | and x p q i j =>
    exact inv_comb (concl_and h) (fun e => i h.and.1 (g.andL closed_noOr h) e)
      (fun e => j h.and.2 (g.andR closed_noOr h) e) e

end PWS.LKStar.Syn.Need.Barrier
