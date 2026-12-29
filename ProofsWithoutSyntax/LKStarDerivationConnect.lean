import ProofsWithoutSyntax.LKStarDerivationTurn

/-! # The conversions connect all bracketings

Two terms with the same leaves and the same cuts between the same ports
differ by finitely many exchanges of adjacent cuts. For a diagram of cuts
this means that all assemblies of the supplied proofs form one class.
Hence a fixed assembly can be converted into one that supports a
prescribed order of the edges. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Derivation

open PWS.LKStar.Formula
open Image hiding hit blanks ends
open Compound
open Gentzen
open Perm (Addr ASeq)
open Weak.Full (FPT)
open Gentzen.Schedule (pending package Book Supply Assembled Placed)
open Stepwise (Supports)

variable {E : Type} {Γ Γ' Γ₁ Γ₂ Δ Ω Ξ : ASeq} {i j i' j' : Addr} {A B : Formula} {e d : E}
  {x x' y y' z : Term E Γ} {u v : Addr}

/-! ## Finite nonempty sequents -/

lemma tree_finite (t : FPT) : (rootsOf t.concl).Finite := by
  induction t with
  | star => exact Set.finite_empty.subset fun z h => (h rfl).elim
  | mark _ _ ih => exact ih
  | ax p q _ | ident p q _ =>
    refine (Set.toFinite {p,q}).subset fun z h => ?_
    by_contra n
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at n
    exact h (by simp [FPT.concl,Perm.axOp,n.1,n.2])
  | wk x A t ih =>
    refine (ih.insert x).subset fun z h => ?_
    by_contra n
    simp only [Set.mem_insert_iff,not_or] at n
    exact n.2 fun e => h (by simpa [FPT.concl,Weak.addRoot,n.1] using e)
  | un r x t ih =>
    refine (ih.insert x).subset fun z h => ?_
    by_contra n
    simp only [Set.mem_insert_iff,not_or] at n
    refine n.2 fun e => h ?_
    simp [FPT.concl,Perm.unOp,n.1,e]
  | and x p q ih jh =>
    refine ((ih.union jh).insert x).subset fun z h => ?_
    by_contra n
    simp only [Set.mem_insert_iff,Set.mem_union,not_or] at n
    refine n.2.1 fun e => n.2.2 fun f => h ?_
    simp [FPT.concl,Perm.andOp,n.1,e,f]
  | mix p q ih jh =>
    refine (ih.union jh).subset fun z h => ?_
    by_contra n
    simp only [Set.mem_union,not_or] at n
    refine n.1 fun e => n.2 fun f => h ?_
    simp [FPT.concl,Perm.mixOp,e,f]

/-- The conclusion of an ordinary proof is a finite incomparable target. -/
theorem paper_target (p : Paper Γ) : Target Γ :=
  ⟨p.proves.2.2,p.proves.2.1 ▸ tree_finite p.tree⟩

/-- It has at least one formula. -/
theorem paper_live (p : Paper Γ) : ∃ u, Γ u ≠ none := by
  obtain ⟨zs,e⟩ := enumerate (paper_target p).fin
  obtain ⟨L,b⟩ := Stepwise.boundary_of (paper_target p).inc e
  obtain ⟨a,c,_⟩ := Stepwise.display p b
  obtain ⟨l,rfl,r⟩ := Stepwise.free_row c.free
  cases zs with
  | nil =>
    have k := b.len
    cases l with
    | nil => exact (r.sound.ne rfl).elim
    | cons => cases k
  | cons z zs => exact ⟨z,(e.2 z).mp (List.mem_cons_self ..)⟩

/-! ## Leaves, ports and the conclusion -/

lemma leaves_live {b : Book} (h : Bare x) (m : b ∈ leaves x) : ∃ u, b.Γ u ≠ none := by
  induction x with
  | leaf p => cases List.mem_singleton.mp m; exact paper_live p
  | body => cases h
  | cut _ _ _ x y i j => exact (List.mem_append.mp m).elim (i h.1) (j h.2)

lemma leaves_dom {b : Book} (m : b ∈ leaves x) (h : b.Γ u ≠ none) : u ∈ dom x := by
  induction x with
  | leaf p => cases List.mem_singleton.mp m; exact h
  | body => cases m
  | cut _ _ _ x y i j =>
    exact (List.mem_append.mp m).elim (fun m => .inl (i m)) fun m => .inr (j m)

lemma dom_leaves (h : Bare x) : u ∈ dom x ↔ ∃ b ∈ leaves x, b.Γ u ≠ none := by
  constructor
  · intro m
    induction x with
    | leaf p => exact ⟨_,List.mem_cons_self ..,m⟩
    | body => cases h
    | cut _ _ _ x y i j =>
      rcases m with m|m
      · obtain ⟨b,k,l⟩ := i h.1 m; exact ⟨b,List.mem_append_left _ k,l⟩
      · obtain ⟨b,k,l⟩ := j h.2 m; exact ⟨b,List.mem_append_right _ k,l⟩
  · rintro ⟨_,m,k⟩; exact leaves_dom m k

lemma joints_dom {J : Joint E} (m : J ∈ joints x) : J.first ∈ dom x ∧ J.second ∈ dom x := by
  induction x with
  | leaf => cases m
  | body => cases m
  | cut e f o x y i j =>
    rcases List.mem_cons.mp m with m|m
    · subst m
      exact ⟨.inl (dom_live x (by rw [f.first]; simp)),.inr (dom_live y (by rw [f.second]; simp))⟩
    rcases List.mem_append.mp m with m|m
    · exact ⟨.inl (i m).1,.inl (i m).2⟩
    · exact ⟨.inr (j m).1,.inr (j m).2⟩

/-- The leaves and the ports determine the conclusion. -/
theorem conclusion_iff {x : Term E Γ} (c : Clear x) : Γ u = some A ↔
    (∃ b ∈ leaves x, b.Γ u = some A) ∧ ∀ J ∈ joints x, u ≠ J.first ∧ u ≠ J.second := by
  induction x with
  | leaf p =>
    constructor
    · exact fun h => ⟨⟨_,List.mem_cons_self ..,h⟩,by simp [joints]⟩
    · rintro ⟨⟨b,m,h⟩,_⟩; cases List.mem_singleton.mp m; exact h
  | body => cases c
  | @cut Γ Δ Ω i j B e f o x y ih jh =>
    obtain ⟨a,b,w⟩ := c
    have p : i ∈ dom x := dom_live x (by rw [f.first]; simp)
    have q : j ∈ dom y := dom_live y (by rw [f.second]; simp)
    have ne {u v : Addr} (h : u ∈ dom x) (k : v ∈ dom y) : u ≠ v := by
      rintro rfl; exact w.disjoint h k
    constructor
    · intro h
      rcases f.cover (Option.ne_none_iff_exists'.mpr ⟨A,h⟩) with ⟨n,k⟩|⟨n,k⟩
      · obtain ⟨⟨l,m,t⟩,r⟩ := (ih a).mp ((f.left n k).symm.trans h)
        have g := dom_live x k
        refine ⟨⟨l,List.mem_append_left _ m,t⟩,fun J m => ?_⟩
        rcases List.mem_cons.mp m with m|m
        · subst m; exact ⟨n,ne g q⟩
        rcases List.mem_append.mp m with m|m
        · exact r J m
        · exact ⟨ne g (joints_dom m).1,ne g (joints_dom m).2⟩
      · obtain ⟨⟨l,m,t⟩,r⟩ := (jh b).mp ((f.right n k).symm.trans h)
        have g := dom_live y k
        refine ⟨⟨l,List.mem_append_right _ m,t⟩,fun J m => ?_⟩
        rcases List.mem_cons.mp m with m|m
        · subst m; exact ⟨(ne p g).symm,n⟩
        rcases List.mem_append.mp m with m|m
        · exact ⟨(ne (joints_dom m).1 g).symm,(ne (joints_dom m).2 g).symm⟩
        · exact r J m
    · rintro ⟨⟨l,m,t⟩,r⟩
      have r₀ := r _ (List.mem_cons_self ..)
      rcases List.mem_append.mp m with m|m
      · have k := (ih a).mpr ⟨⟨l,m,t⟩,fun J m => r J
          (List.mem_cons_of_mem _ (List.mem_append_left _ m))⟩
        rw [f.left r₀.1 (by rw [k]; simp),k]
      · have k := (jh b).mpr ⟨⟨l,m,t⟩,fun J m => r J
          (List.mem_cons_of_mem _ (List.mem_append_right _ m))⟩
        rw [f.right r₀.2 (by rw [k]; simp),k]

/-- The cuts of a term connect its leaves. A property of addresses that
is constant on each leaf and across each cut is constant. -/
lemma connected {x : Term E Γ} (b : Bare x) {Q : Addr → Prop}
    (l : ∀ b ∈ leaves x, ∀ u v, b.Γ u ≠ none → b.Γ v ≠ none → (Q u ↔ Q v))
    (k : ∀ J ∈ joints x, (Q J.first ↔ Q J.second)) :
    ∀ u ∈ dom x, ∀ v ∈ dom x, (Q u ↔ Q v) := by
  induction x with
  | leaf p => exact fun u a v c => l _ (List.mem_cons_self ..) u v a c
  | body => cases b
  | cut e f o x y ih jh =>
    have h := ih b.1 (fun b m => l b (List.mem_append_left _ m))
      fun J m => k J (List.mem_cons_of_mem _ (List.mem_append_left _ m))
    have g := jh b.2 (fun b m => l b (List.mem_append_right _ m))
      fun J m => k J (List.mem_cons_of_mem _ (List.mem_append_right _ m))
    have c := k _ (List.mem_cons_self ..)
    have p := dom_live x (u:=_) (show _ ≠ none by rw [f.first]; simp)
    have q := dom_live y (u:=_) (show _ ≠ none by rw [f.second]; simp)
    rintro u (a|a) v (r|r)
    · exact h u a v r
    · exact (h u a _ p).trans (c.trans (g _ q v r))
    · exact (g u a _ q).trans (c.symm.trans (h _ p v r))
    · exact g u a v r

/-- One side of a cut lies in one side of any other bracketing in which
the same cut comes last. -/
lemma side_sub {x : Term E Γ₁} {y : Term E Γ} {y' : Term E Δ} (b : Bare x)
    (w : Away (dom y) (dom y')) (l : ∀ b ∈ leaves x, b ∈ leaves y ++ leaves y')
    (k : ∀ J ∈ joints x, J ∈ joints y ++ joints y') (a : u ∈ dom x) (c : u ∈ dom y) :
    dom x ⊆ dom y := by
  intro v m
  refine (connected b (Q:=(· ∈ dom y)) ?_ ?_ u a v m).mp c
  · intro b m u v p q
    rcases List.mem_append.mp (l b m) with m|m
    · exact iff_of_true (leaves_dom m p) (leaves_dom m q)
    · exact iff_of_false (fun h => w.disjoint h (leaves_dom m p))
        fun h => w.disjoint h (leaves_dom m q)
  · intro J m
    rcases List.mem_append.mp (k J m) with m|m
    · exact iff_of_true (joints_dom m).1 (joints_dom m).2
    · exact iff_of_false (fun h => w.disjoint h (joints_dom m).1)
        fun h => w.disjoint h (joints_dom m).2

lemma split_perm {α : Type} {l l' m m' : List α} (h : (l ++ l').Perm (m ++ m')) (Q : α → Prop)
    (a : ∀ t ∈ l, Q t) (b : ∀ t ∈ l', ¬ Q t) (c : ∀ t ∈ m, Q t) (d : ∀ t ∈ m', ¬ Q t) :
    l.Perm m ∧ l'.Perm m' := by
  have p := h.filter (fun t => decide (Q t))
  have q := h.filter (fun t => !decide (Q t))
  simp only [List.filter_append] at p q
  rw [List.filter_eq_self.mpr fun t m => by simpa using a t m,
    List.filter_eq_nil_iff.mpr fun t m => by simpa using b t m,
    List.filter_eq_self.mpr fun t m => by simpa using c t m,
    List.filter_eq_nil_iff.mpr fun t m => by simpa using d t m,List.append_nil,List.append_nil] at p
  rw [List.filter_eq_nil_iff.mpr fun t m => by simpa using a t m,
    List.filter_eq_self.mpr fun t m => by simpa using b t m,
    List.filter_eq_nil_iff.mpr fun t m => by simpa using c t m,
    List.filter_eq_self.mpr fun t m => by simpa using d t m] at q
  exact ⟨p,q⟩

/-- **Terms with the same leaves and the same cuts are convertible.** -/
theorem turns_of_same {x y : Term E Γ} (cx : Clear x) (cy : Clear y) (n : (pending x).Nodup)
    (l : (leaves x).Perm (leaves y)) (k : (joints x).Perm (joints y)) : Turns x y := by
  induction y with
  | leaf p =>
    cases x with
    | leaf q =>
      have e := List.perm_singleton.mp l
      cases (List.cons.inj e).1
      exact .refl
    | body => cases cx
    | cut => exact absurd k.length_eq (by simp [joints])
  | body => cases cy
  | @cut Δ₁ Δ₂ Ω i j A e f o y₁ y₂ ih jh =>
    have m : e ∈ pending x := by
      rw [← joints_names]
      exact List.mem_map.mpr ⟨_,k.mem_iff.mpr (List.mem_cons_self ..),rfl⟩
    obtain ⟨_,t,Γ₁,Γ₂,i',j',A',f',o',x₁,x₂,rfl⟩ := to_root cx m
    have cx := t.clear cx
    have l := t.leaves.symm.trans l
    have k := t.joints.symm.trans k
    have ny : ((joints (.cut e f o y₁ y₂)).map Joint.name).Nodup := by
      refine (k.map Joint.name).nodup_iff.mp ?_
      refine (t.joints.map Joint.name).nodup_iff.mp ?_
      rwa [joints_names]
    have same := List.inj_on_of_nodup_map ny (k.mem_iff.mp (List.mem_cons_self ..))
      (List.mem_cons_self ..) rfl
    obtain ⟨-,rfl,rfl,rfl⟩ := Joint.mk.inj same
    have k' : (joints x₁ ++ joints x₂).Perm (joints y₁ ++ joints y₂) := k.cons_inv
    have l' : (leaves x₁ ++ leaves x₂).Perm (leaves y₁ ++ leaves y₂) := l
    obtain ⟨a₁,a₂,a⟩ := cx
    obtain ⟨b₁,b₂,b⟩ := cy
    have p₁ : i' ∈ dom x₁ := dom_live x₁ (by rw [f'.first]; simp)
    have p₂ : j' ∈ dom x₂ := dom_live x₂ (by rw [f'.second]; simp)
    have q₁ : i' ∈ dom y₁ := dom_live y₁ (by rw [f.first]; simp)
    have q₂ : j' ∈ dom y₂ := dom_live y₂ (by rw [f.second]; simp)
    have s₁ : dom x₁ ⊆ dom y₁ := side_sub a₁.bare b
      (fun b m => l'.mem_iff.mp (List.mem_append_left _ m))
      (fun J m => k'.mem_iff.mp (List.mem_append_left _ m)) p₁ q₁
    have s₂ : dom x₂ ⊆ dom y₂ := side_sub a₂.bare b.symm
      (fun b m => List.perm_append_comm.mem_iff.mp (l'.mem_iff.mp (List.mem_append_right _ m)))
      (fun J m => List.perm_append_comm.mem_iff.mp (k'.mem_iff.mp (List.mem_append_right _ m)))
      p₂ q₂
    obtain ⟨l₁,l₂⟩ := split_perm l' (fun b => ∃ u, b.Γ u ≠ none ∧ u ∈ dom y₁)
      (fun b m => by
        obtain ⟨u,h⟩ := leaves_live a₁.bare m
        exact ⟨u,h,s₁ (leaves_dom m h)⟩)
      (fun _ m ⟨_,h,g⟩ => b.disjoint g (s₂ (leaves_dom m h)))
      (fun b m => by
        obtain ⟨u,h⟩ := leaves_live b₁.bare m
        exact ⟨u,h,leaves_dom m h⟩)
      (fun _ m ⟨_,h,g⟩ => b.disjoint g (leaves_dom m h))
    obtain ⟨k₁,k₂⟩ := split_perm k' (fun J => J.first ∈ dom y₁)
      (fun J m => s₁ (joints_dom m).1) (fun J m g => b.disjoint g (s₂ (joints_dom m).1))
      (fun J m => (joints_dom m).1) (fun J m g => b.disjoint g (joints_dom m).1)
    have same {Γ Γ' : ASeq} {x : Term E Γ} {y : Term E Γ'} (a : Clear x) (b : Clear y)
        (l : (leaves x).Perm (leaves y)) (k : (joints x).Perm (joints y)) : Γ = Γ' := by
      funext u
      refine Option.ext fun A => ?_
      rw [conclusion_iff a,conclusion_iff b]
      simp only [l.mem_iff,k.mem_iff]
    obtain rfl := same a₁ b₁ l₁ k₁
    obtain rfl := same a₂ b₂ l₂ k₂
    have nx : (pending x₁ ++ pending x₂).Nodup := by
      have h := (t.joints.map Joint.name).nodup_iff.mp (by rwa [joints_names])
      rw [joints_names] at h
      exact (List.nodup_cons.mp h).2
    have n₁ := (List.nodup_append.mp nx).1
    have n₂ := (List.nodup_append.mp nx).2.1
    exact t.trans (((ih a₁ b₁ n₁ l₁ k₁).left e f' o' x₂).trans
      ((jh a₂ b₂ n₂ l₂ k₂).right e f' o' y₁))

/-- The conversions decide exactly this. -/
theorem turns_iff {x y : Term E Γ} (cx : Clear x) (cy : Clear y) (n : (pending x).Nodup) :
    Turns x y ↔ (leaves x).Perm (leaves y) ∧ (joints x).Perm (joints y) :=
  ⟨fun t => ⟨t.leaves,t.joints⟩,fun h => turns_of_same cx cy n h.1 h.2⟩

end PWS.LKStar.Derivation
