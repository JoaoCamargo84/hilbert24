import ProofsWithoutSyntax.LKStarG12Global

/-! # c3: M6 follows from M1

A marked proof beside enough other proofs is a weakening of its marked roots (`expose`). The other
proofs are dead copies of the whole sequent (`many`). So M1 gives M6. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Erase

variable [Fam]

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Weak (addRoot)
open PWS.LKStar.Weak.Marked
open PWS.LKStar.Weak.Marked.Small (Two)
open PWS.LKStar.Syn.Need (Nm R sch)

variable {p q t t' u v P Q e : MPT} {x y z a b : Addr} {A B D : Formula} {r : URule} {n N : ℕ}
  {k l K L : List (Addr × Formula)} {Γ : ASeq} {es fs : List MPT} {Y : List Addr}

/-! ## Several proofs beside one -/

def mixes (es : List MPT) (p : MPT) : MPT := es.foldr .mix p

@[simp] lemma mixes_nil : mixes [] p = p := rfl
@[simp] lemma mixes_cons : mixes (e::es) p = .mix e (mixes es p) := rfl
lemma mixes_append : mixes (es ++ fs) p = mixes es (mixes fs p) := by simp [mixes]

def Frees (es : List MPT) : Prop := ∀ e ∈ es, e.StarFree

lemma Frees.tail (h : Frees (e::es)) : Frees es := fun f m => h f (List.mem_cons_of_mem _ m)

lemma mixes_free (h : Frees es) (f : p.StarFree) : (mixes es p).StarFree := by
  induction es with
  | nil => exact f
  | cons e es i => exact ⟨h e (by simp),i h.tail⟩

lemma mixes_walk (e : W p q) : ∀ es, W (mixes es p) (mixes es q)
  | [] => e
  | _::es => (mixes_walk e es).mixR

lemma mixes_core (h : MGood (mixes es p)) : MGood p := by
  induction es with
  | nil => exact h
  | cons _ _ i => exact i h.mix.2

lemma mixes_un (h : MGood (mixes es (.un r x p))) :
    W (mixes es (.un r x p)) (.un r x (mixes es p)) := by
  induction es with
  | nil => exact .refl _
  | cons e es i =>
    have a := (i h.mix.2).mixR (t := e)
    exact a.trans (.perm (.mixR (Route.good a h)))

lemma mixes_andR (h : MGood (mixes es (.and x p q))) :
    W (mixes es (.and x p q)) (.and x p (mixes es q)) := by
  induction es with
  | nil => exact .refl _
  | cons e es i =>
    have a := (i h.mix.2).mixR (t := e)
    exact a.trans (.perm (.ma11 (Route.good a h)))

lemma mixes_andL (h : MGood (mixes es (.and x p q))) :
    W (mixes es (.and x p q)) (.and x (mixes es p) q) := by
  induction es with
  | nil => exact .refl _
  | cons e es i =>
    have a := (i h.mix.2).mixR (t := e)
    exact a.trans (.perm (.ma10 (Route.good a h)))

lemma assoc_back (h : MGood (.mix p (.mix q t))) : MGood (.mix (.mix p q) t) := by
  refine h.build ⟨⟨h.1.1,h.1.2.1.1,fun z => (h.1.2.2 z).imp_right fun c => ?_⟩,h.1.2.1.2.1,
    fun z => ?_⟩ ?_
  · simp only [MPT.concl,mixOp,Option.or_eq_none_iff] at c; exact c.1
  · have c := h.1.2.2 z; have c' := h.1.2.1.2.2 z
    simp only [MPT.concl,mixOp,Option.or_eq_none_iff] at c ⊢
    tauto
  · funext z; simp [MPT.concl,mixOp,Option.or_assoc]

/-- A Mix takes the neighbours into its left side. -/
lemma mixes_mixL (h : MGood (mixes es (.mix p q))) :
    W (mixes es (.mix p q)) (.mix (mixes es p) q) := by
  induction es with
  | nil => exact .refl _
  | cons e es i =>
    have a := (i h.mix.2).mixR (t := e)
    exact a.trans (Walk.perm (.mixAssoc (assoc_back (Route.good a h)))).symm

lemma mixes_mixR (h : MGood (mixes es (.mix p q))) :
    W (mixes es (.mix p q)) (.mix p (mixes es q)) := by
  have a := mixes_walk (comm (mixes_core h)) es
  have g := Route.good a h
  have b := mixes_mixL g
  exact a.trans (b.trans (comm (Route.good b g)))

lemma mixes_wk (h : MGood (mixes es (.wk x A p))) :
    W (mixes es (.wk x A p)) (.wk x A (mixes es p)) := by
  induction es with
  | nil => exact .refl _
  | cons e es i =>
    have a := (i h.mix.2).mixR (t := e)
    exact a.trans (wk_beside (Route.good a h))

/-! ## Marks -/

def mks (Y : List Addr) (p : MPT) : MPT := app (Y.map .mark) p

@[simp] lemma mks_nil : mks [] p = p := rfl
@[simp] lemma mks_cons : mks (y::Y) p = .mark y (mks Y p) := rfl

lemma mks_free : (mks Y p).StarFree ↔ p.StarFree := by
  induction Y with
  | nil => rfl
  | cons _ _ i => exact i

lemma mks_concl : (mks Y p).concl = p.concl := by
  induction Y with
  | nil => rfl
  | cons _ _ i => exact i

lemma mks_good (h : MGood (mks Y p)) : MGood p := good_core h

lemma mks_mark (z : Addr) : mks Y (.mark z p) = mks (Y ++ [z]) p := by
  simp [mks,app]; rfl

lemma mks_wk (f : p.StarFree) (h : MGood (mks Y (.wk z A p))) :
    ∃ Y', (∀ y ∈ Y, y = z ∨ y ∈ Y') ∧ W (mks Y (.wk z A p)) (.wk z A (mks Y' p)) := by
  induction Y with
  | nil => exact ⟨[],by simp,.refl _⟩
  | cons y Y i =>
    obtain ⟨Y',c,w⟩ := i h.mark
    have a := w.mark (x := y)
    have g := Route.good a h
    by_cases e : y = z
    · subst e
      exact ⟨Y',fun v m => (List.mem_cons.mp m).elim .inl (c v),a.trans ((keep .m3) g)⟩
    · refine ⟨y::Y',fun v m => ?_,a.trans (m2wk e g (mks_free.mpr f))⟩
      rcases List.mem_cons.mp m with rfl | m
      · exact .inr (by simp)
      · exact (c v m).imp_right (List.mem_cons_of_mem _)

lemma mks_un (f : p.StarFree) (h : MGood (mks Y (.un r z p))) :
    ∃ Y', (∀ y ∈ Y, if y = z then (∀ i ∈ Inputs r z, i ∈ Y') else y ∈ Y') ∧
      W (mks Y (.un r z p)) (.un r z (mks Y' p)) := by
  induction Y with
  | nil => exact ⟨[],by simp,.refl _⟩
  | cons y Y i =>
    obtain ⟨Y',c,w⟩ := i h.mark
    have a := w.mark (x := y)
    have g := Route.good a h
    have f' : (mks Y' p).StarFree := mks_free.mpr f
    by_cases e : y = z
    · subst e
      refine ⟨Inputs r y ++ Y',fun v m => ?_,a.trans ?_⟩
      · rcases List.mem_cons.mp m with rfl | m
        · rw [if_pos rfl]; exact fun i k => List.mem_append_left _ k
        · have := c v m
          split_ifs at this ⊢
          · exact fun i k => List.mem_append_left _ k
          · exact List.mem_append_right _ this
      · cases r with
        | or₀ => exact m2un0 f' g
        | or₁ => exact m2un1 f' g
        | or₂ => exact m2un (.inl rfl) g
        | ctr => exact m2un (.inr rfl) g
    · refine ⟨y::Y',fun v m => ?_,a.trans ?_⟩
      · rcases List.mem_cons.mp m with rfl | m
        · rw [if_neg e]; simp
        · have := c v m
          split_ifs at this ⊢
          · exact fun i k => List.mem_cons_of_mem _ (this i k)
          · exact List.mem_cons_of_mem _ this
      · cases r with
        | or₀ => exact m2side0 f' e g
        | or₁ => exact m2side1 f' e g
        | or₂ => exact m2side (.inl rfl) e g
        | ctr => exact m2side (.inr rfl) e g

lemma mks_and (h : MGood (mks Y (.and z p q))) :
    ∃ Y₁ Y₂, (∀ y ∈ Y, if y = z then 0::z ∈ Y₁ ∧ 1::z ∈ Y₂ else
        (y ∈ Y₁ ∨ y ∈ Y₂) ∧ y ≠ 0::z ∧ y ≠ 1::z) ∧
      W (mks Y (.and z p q)) (.and z (mks Y₁ p) (mks Y₂ q)) := by
  induction Y with
  | nil => exact ⟨[],[],by simp,.refl _⟩
  | cons y Y i =>
    obtain ⟨Y₁,Y₂,c,w⟩ := i h.mark
    have a := w.mark (x := y)
    have g := Route.good a h
    have m : (MPT.and z (mks Y₁ p) (mks Y₂ q)).concl y ≠ none := g.1.2
    by_cases e : y = z
    · subst e
      refine ⟨(0::y)::Y₁,(1::y)::Y₂,fun v m => ?_,a.trans ((keep .m2and) g)⟩
      have k := c v
      by_cases ev : v = y
      · rw [if_pos ev]; simp
      · have := k ((List.mem_cons.mp m).resolve_left ev)
        rw [if_neg ev] at this ⊢
        exact ⟨this.1.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _),this.2⟩
    have d := roots_indep g.mark.2 g.mark.and_self m (Ne.symm e)
    have n₀ := d.symm.ne_cons 0
    have n₁ := d.symm.ne_cons 1
    have m' := m
    rw [Weak.Marked.and_concl_of_ne e n₀ n₁] at m'
    by_cases k : (mks Y₁ p).concl y = none
    · have k' : (mks Y₂ q).concl y ≠ none := by simpa [k] using m'
      refine ⟨Y₁,y::Y₂,fun v m => ?_,a.trans ((keep (.m2andR k' n₁)) g)⟩
      rcases List.mem_cons.mp m with rfl | m
      · rw [if_neg e]; exact ⟨.inr (by simp),n₀,n₁⟩
      · have := c v m
        split_ifs at this ⊢
        · exact ⟨this.1,List.mem_cons_of_mem _ this.2⟩
        · exact ⟨this.1.imp_right (List.mem_cons_of_mem _),this.2⟩
    · refine ⟨y::Y₁,Y₂,fun v m => ?_,a.trans ((keep (.m2andL k n₀)) g)⟩
      rcases List.mem_cons.mp m with rfl | m
      · rw [if_neg e]; exact ⟨.inl (by simp),n₀,n₁⟩
      · have := c v m
        split_ifs at this ⊢
        · exact ⟨List.mem_cons_of_mem _ this.1,this.2⟩
        · exact ⟨this.1.imp_left (List.mem_cons_of_mem _),this.2⟩

lemma mks_mix (h : MGood (mks Y (.mix p q))) :
    ∃ Y₁ Y₂, (∀ y ∈ Y, y ∈ Y₁ ∨ y ∈ Y₂) ∧ W (mks Y (.mix p q)) (.mix (mks Y₁ p) (mks Y₂ q)) := by
  induction Y with
  | nil => exact ⟨[],[],by simp,.refl _⟩
  | cons y Y i =>
    obtain ⟨Y₁,Y₂,c,w⟩ := i h.mark
    have a := w.mark (x := y)
    have g := Route.good a h
    by_cases k : (mks Y₁ p).concl y = none
    · have k' : (mks Y₂ q).concl y ≠ none := by
        have := g.1.2; simpa [MPT.concl,mixOp,k] using this
      refine ⟨Y₁,y::Y₂,fun v m => ?_,a.trans (markR k' g)⟩
      rcases List.mem_cons.mp m with rfl | m
      · exact .inr (by simp)
      · exact (c v m).imp_right (List.mem_cons_of_mem _)
    · refine ⟨y::Y₁,Y₂,fun v m => ?_,a.trans ((keep (.m2mixL k)) g)⟩
      rcases List.mem_cons.mp m with rfl | m
      · exact .inl (by simp)
      · exact (c v m).imp_left (List.mem_cons_of_mem _)

lemma mks_root (h : MGood (mks Y p)) : ∀ y ∈ Y, p.concl y ≠ none := by
  induction Y with
  | nil => simp
  | cons y Y i =>
    intro v m
    rcases List.mem_cons.mp m with rfl | m
    · have o : (mks Y p).concl v ≠ none := h.1.2
      rwa [mks_concl] at o
    · exact i h.mark v m

/-! ## Weakened inputs -/

abbrev keys (l : List (Addr × Formula)) : List Addr := l.map Prod.fst

lemma wks_nodup (h : MGood (wks l p)) : (keys l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons e l i =>
    rw [keys,List.map_cons,List.nodup_cons]
    refine ⟨fun m => ?_,i h.wk⟩
    obtain ⟨⟨z,B⟩,m,c⟩ := List.mem_map.mp m
    have n : (wks l p).concl e.1 = none := h.1.2
    change z = e.1 at c
    rw [← c,(wks_key (i h.wk) z).1 B m] at n
    cases n

lemma wks_split (l : List (Addr × Formula)) (c : Addr → Prop) :
    ∃ k₁ k₂, l.Perm (k₁ ++ k₂) ∧ (∀ y ∈ keys k₁, ¬ c y) ∧ (∀ y ∈ keys k₂, c y) := by
  refine ⟨l.filter (fun e => ¬ c e.1),l.filter (fun e => ¬ ¬ c e.1),?_,?_,?_⟩
  · have := (List.filter_append_perm (fun e : Addr × Formula => decide (¬ c e.1)) l).symm
    simpa using this
  all_goals
    intro y m
    obtain ⟨e,m',rfl⟩ := List.mem_map.mp m
    simpa using (List.mem_filter.mp m').2

lemma keys_perm (e : l.Perm k) (y : Addr) : y ∈ keys l ↔ y ∈ keys k := (e.map _).mem_iff

lemma keys_append : keys (k ++ l) = keys k ++ keys l := List.map_append

lemma un_wks (f : p.StarFree) (n : ∀ y ∈ keys l, y ∉ Inputs r x) (h : MGood (.un r x (wks l p))) :
    W (.un r x (wks l p)) (wks l (.un r x p)) := by
  induction l with
  | nil => exact .refl _
  | cons e l i =>
    have a := wun' (wks_free.mpr f) (.wun (n e.1 (by simp))) h
    exact a.trans (i (fun y m => n y (List.mem_cons_of_mem _ m)) (Route.good a h).wk).wk

/-- `t` is a proof below weakenings that include the roots `Y`. -/
def Out (t : MPT) (Y : List Addr) : Prop :=
  ∃ K v, v.StarFree ∧ (∀ y ∈ Y, y ∈ keys K) ∧ W t (wks K v)

lemma un_out (f : v.StarFree) (h : MGood (.un r z (wks K v))) :
    ∃ K' v', v'.StarFree ∧ (∀ y ∈ keys K, y ∉ Inputs r z → y ∈ keys K') ∧
      ((∀ i ∈ Inputs r z, i ∈ keys K) → z ∈ keys K') ∧ W (.un r z (wks K v)) (wks K' v') := by
  obtain ⟨k₁,k₂,pe,c₁,c₂⟩ := wks_split K (· ∈ Inputs r z)
  have a := (wks_perm pe f h.un).un (r := r) (x := z)
  have g := Route.good a h
  rw [wks_append] at a g
  have b := un_wks (wks_free.mpr f) c₁ g
  have g' := wks_good (Route.good b g)
  have old {y} (m : y ∈ keys K) (n : y ∉ Inputs r z) : y ∈ keys k₁ := by
    rw [keys_perm pe,keys_append,List.mem_append] at m
    exact m.resolve_right fun m => n (c₂ y m)
  by_cases w : ∀ i ∈ Inputs r z, i ∈ keys K
  · have w₂ : ∀ i ∈ Inputs r z, i ∈ keys k₂ := by
      intro i m
      have := w i m
      rw [keys_perm pe,keys_append,List.mem_append] at this
      exact this.resolve_left fun k => c₁ i k m
    let Γ := (wks k₂ .star).concl
    have nd := wks_nodup g'.un
    have hL : Lists k₂ Γ := by
      refine ⟨nd,fun y B => ⟨(wks_key nd y).1 B,fun e => ?_⟩⟩
      by_cases m : y ∈ keys k₂
      · obtain ⟨⟨y',C⟩,m',e'⟩ := List.mem_map.mp m
        change y' = y at e'
        subst e'
        have := (wks_key (p := .star) nd y').1 C m'
        rw [show (wks k₂ .star).concl y' = some B from e] at this
        cases this; exact m'
      · have := (wks_key (p := .star) nd y).2 m
        rw [show (wks k₂ .star).concl y = some B from e] at this
        cases this
    have same (y) (m : y ∈ keys k₂) : Γ y = (wks k₂ v).concl y := by
      obtain ⟨⟨y',C⟩,m',e'⟩ := List.mem_map.mp m
      change y' = y at e'
      subst e'
      exact ((wks_key (p := .star) nd y').1 C m').trans ((wks_key nd y').1 C m').symm
    have s : r.seq z Γ = r.seq z (wks k₂ v).concl :=
      r.seq_congr fun i m => same _ (w₂ _ (List.mem_map.mpr ⟨i,m,rfl⟩))
    obtain ⟨D,hD⟩ := Option.ne_none_iff_exists'.mp g'.1.2.1
    have nz : Γ z = none := by
      by_contra e
      have m := (hL.key z).mpr e
      have := (hL.key z).mp m
      rw [same z m] at this
      exact this g'.1.2.2
    obtain ⟨l,_,o⟩ := un_weak hL nz (s.trans hD)
    have c := o v f g'
    refine ⟨k₁ ++ (z,D)::l,v,f,fun y m n => ?_,fun _ => by simp [keys],a.trans (b.trans ?_)⟩
    · rw [keys_append]; exact List.mem_append_left _ (old m n)
    · rw [wks_append]; exact wks_walk c k₁
  · exact ⟨k₁,.un r z (wks k₂ v),wks_free.mpr f,fun y m n => old m n,fun k => (w k).elim,a.trans b⟩

/-! ## A marked proof beside others -/

def leaves : MPT → ℕ
  | .ax .. => 1
  | .star => 0
  | .wk _ _ p | .un _ _ p | .mark _ p => leaves p
  | .and _ p q | .mix p q => leaves p + leaves q

lemma mks_leaf {k : Bool} (h : MGood (mks Y (leaf k a b n))) :
    W (mks Y (leaf k a b n)) (leaf (k || decide (Y ≠ [])) a b n) := by
  induction Y with
  | nil => simpa using Walk.refl _
  | cons y Y i =>
    have w := (i h.mark).mark (x := y)
    have g := Route.good w h
    have m := mark_leaf (z := y) [] g
    simpa using w.trans m

lemma dead_out (f : Frees es) (n0 : es ≠ []) (h : MGood (mixes es (dax a b n))) :
    ∃ u, u.StarFree ∧ W (mixes es (dax a b n)) (wks [(a,.lit n false),(b,.lit n true)] u) := by
  induction es with
  | nil => exact (n0 rfl).elim
  | cons e es i =>
    by_cases c : es = []
    · subst c
      exact ⟨e,f e (by simp),(comm h).trans (absorb (Route.good (comm h) h))⟩
    · obtain ⟨u,g,w⟩ := i f.tail c h.mix.2
      have a := w.mixR (t := e)
      have k := Route.good a h
      have a₁ := wk_beside k
      have k₁ := Route.good a₁ k
      exact ⟨.mix e u,⟨f e (by simp),g⟩,a.trans (a₁.trans (wk_beside k₁.wk).wk)⟩

lemma free_append (h : Frees (es ++ fs)) : Frees es ∧ Frees fs :=
  ⟨fun e m => h e (List.mem_append_left _ m),fun e m => h e (List.mem_append_right _ m)⟩

lemma wks_wks_mix (f : p.StarFree) (h : MGood (.mix (wks k p) (wks l q))) :
    W (.mix (wks k p) (wks l q)) (wks (k ++ l) (.mix p q)) := by
  have a : ∀ k, MGood (.mix (wks k p) (wks l q)) →
      W (.mix (wks k p) (wks l q)) (wks k (.mix p (wks l q))) := by
    intro k
    induction k with
    | nil => exact fun _ => .refl _
    | cons e k i =>
      intro h
      have a := (keep .wmixL) h
      exact a.trans (i (Route.good a h).wk).wk
  have b : ∀ l, MGood (.mix p (wks l q)) → W (.mix p (wks l q)) (wks l (.mix p q)) := by
    intro l
    induction l with
    | nil => exact fun _ => .refl _
    | cons e l i =>
      intro h
      have a := wk_beside h
      exact a.trans (i (Route.good a h).wk).wk
  have c := a k h
  rw [wks_append]
  exact c.trans (wks_walk (b l (wks_good (Route.good c h))) k)

lemma and_wks (f : p.StarFree) (g : q.StarFree) (n₁ : ∀ y ∈ keys k, y ≠ 0::x)
    (n₂ : ∀ y ∈ keys l, y ≠ 1::x) (h : MGood (.and x (wks k p) (wks l q))) :
    W (.and x (wks k p) (wks l q)) (wks (k ++ l) (.and x p q)) := by
  have a : ∀ k, (∀ y ∈ keys k, y ≠ 0::x) → MGood (.and x (wks k p) (wks l q)) →
      W (.and x (wks k p) (wks l q)) (wks k (.and x p (wks l q))) := by
    intro k
    induction k with
    | nil => exact fun _ _ => .refl _
    | cons e k i =>
      intro n h
      have a := wandL (n e.1 (by simp)) (wks_free.mpr f) (wks_free.mpr g) h
      exact a.trans (i (fun y m => n y (List.mem_cons_of_mem _ m)) (Route.good a h).wk).wk
  have b : ∀ l, (∀ y ∈ keys l, y ≠ 1::x) → MGood (.and x p (wks l q)) →
      W (.and x p (wks l q)) (wks l (.and x p q)) := by
    intro l
    induction l with
    | nil => exact fun _ _ => .refl _
    | cons e l i =>
      intro n h
      have a := wandR (n e.1 (by simp)) f (wks_free.mpr g) h
      exact a.trans (i (fun y m => n y (List.mem_cons_of_mem _ m)) (Route.good a h).wk).wk
  have c := a k n₁ h
  rw [wks_append]
  exact c.trans (wks_walk (b l n₂ (wks_good (Route.good c h))) k)

lemma key_first (h : z ∈ keys K) : ∃ A l, K.Perm ((z,A)::l) := by
  obtain ⟨⟨z',A⟩,m,e⟩ := List.mem_map.mp h
  change z' = z at e
  subst e
  exact ⟨A,perm_first m⟩

/-- **Beside enough proofs, a marked proof is a weakening of its marked roots.** -/
theorem expose (p : MPT) (f : p.StarFree) (Y : List Addr) (es : List MPT) (fe : Frees es)
    (le : leaves p ≤ es.length) (h : MGood (mixes es (mks Y p))) : Out (mixes es (mks Y p)) Y := by
  induction p generalizing Y es with
  | star => exact f.elim
  | ax a b n =>
    have r := mks_root (mixes_core h)
    by_cases c : Y = []
    · subst c; exact ⟨[],_,mixes_free fe f,by simp,.refl _⟩
    · have w := mixes_walk (mks_leaf (k := false) (mixes_core h)) es
      have e : leaf (false || decide (Y ≠ [])) a b n = dax a b n := by simp [c,leaf]
      rw [e] at w
      have ne : es ≠ [] := by rintro rfl; simp [leaves] at le
      obtain ⟨u,g,w'⟩ := dead_out fe ne (Route.good w h)
      refine ⟨_,u,g,fun y m => ?_,w.trans w'⟩
      have := r y m
      simp only [MPT.concl,axOp] at this
      by_contra q
      simp only [keys,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false,not_or] at q
      exact this (by simp [q.1,q.2])
  | mark z p i =>
    rw [mks_mark] at h ⊢
    obtain ⟨K,v,g,c,w⟩ := i f (Y ++ [z]) es fe le h
    exact ⟨K,v,g,fun y m => c y (List.mem_append_left _ m),w⟩
  | wk z A p i =>
    obtain ⟨Y',c,w⟩ := mks_wk (z := z) (A := A) (p := p) f (mixes_core h)
    have a := mixes_walk w es
    have g := Route.good a h
    have b := mixes_wk g
    have g' := Route.good b g
    obtain ⟨K,v,fv,c',w'⟩ := i f Y' es fe le g'.wk
    refine ⟨(z,A)::K,v,fv,fun y m => ?_,a.trans (b.trans w'.wk)⟩
    rcases c y m with rfl | m
    · simp [keys]
    · exact List.mem_cons_of_mem _ (c' y m)
  | un r z p i =>
    have root := mks_root (mixes_core h)
    have gp := mks_good (mixes_core h)
    obtain ⟨Y',c,w⟩ := mks_un (r := r) (z := z) (p := p) f (mixes_core h)
    have a := mixes_walk w es
    have g := Route.good a h
    have b := mixes_un g
    have g' := Route.good b g
    obtain ⟨K,v,fv,c',w'⟩ := i f Y' es fe le g'.un
    have d := w'.un (r := r) (x := z)
    obtain ⟨K',v',fv',o₁,o₂,w''⟩ := un_out fv (Route.good d g')
    refine ⟨K',v',fv',fun y m => ?_,a.trans (b.trans (d.trans w''))⟩
    have q := c y m
    by_cases e : y = z
    · rw [if_pos e] at q; rw [e]; exact o₂ fun i m => c' i (q i m)
    · rw [if_neg e] at q
      refine o₁ y (c' y q) ?_
      have I := roots_indep gp.2 gp.un_seq (root y m) (Ne.symm e)
      exact I.symm.not_mem_inputs r
  | mix p q i j =>
    obtain ⟨es₁,es₂,rfl,l₁⟩ : ∃ es₁ es₂, es = es₁ ++ es₂ ∧ es₁.length = leaves p :=
      ⟨es.take (leaves p),es.drop (leaves p),(List.take_append_drop _ _).symm,by
        simp only [leaves] at le; simp; omega⟩
    obtain ⟨Y₁,Y₂,c,w⟩ := mks_mix (mixes_core h)
    have a := mixes_walk w (es₁ ++ es₂)
    have g := Route.good a h
    rw [mixes_append (es := es₁) (fs := es₂) (p := .mix (mks Y₁ p) (mks Y₂ q))] at a g
    have b := mixes_walk (mixes_mixR (mixes_core g)) es₁
    have g₁ := Route.good b g
    have b' := mixes_mixL g₁
    have g₂ := Route.good b' g₁
    simp only [leaves,List.length_append] at le
    obtain ⟨K₁,v₁,f₁,c₁,w₁⟩ := i f.1 Y₁ es₁ (free_append fe).1 (by omega) g₂.mix.1
    obtain ⟨K₂,v₂,f₂,c₂,w₂⟩ := j f.2 Y₂ es₂ (free_append fe).2 (by omega) g₂.mix.2
    have d := (w₁.mixL (t := mixes es₂ (mks Y₂ q))).trans (w₂.mixR (t := wks K₁ v₁))
    have d' := wks_wks_mix f₁ (Route.good d g₂)
    refine ⟨K₁ ++ K₂,.mix v₁ v₂,⟨f₁,f₂⟩,fun y m => ?_,a.trans (b.trans (b'.trans (d.trans d')))⟩
    rw [keys_append,List.mem_append]
    exact (c y m).imp (c₁ y) (c₂ y)
  | and z p q i j =>
    obtain ⟨es₁,es₂,rfl,l₁⟩ : ∃ es₁ es₂, es = es₁ ++ es₂ ∧ es₁.length = leaves p :=
      ⟨es.take (leaves p),es.drop (leaves p),(List.take_append_drop _ _).symm,by
        simp only [leaves] at le; simp; omega⟩
    obtain ⟨Y₁,Y₂,c,w⟩ := mks_and (mixes_core h)
    have a := mixes_walk w (es₁ ++ es₂)
    have g := Route.good a h
    rw [mixes_append (es := es₁) (fs := es₂) (p := .and z (mks Y₁ p) (mks Y₂ q))] at a g
    have b := mixes_walk (mixes_andR (mixes_core g)) es₁
    have g₁ := Route.good b g
    have b' := mixes_andL g₁
    have g₂ := Route.good b' g₁
    simp only [leaves,List.length_append] at le
    obtain ⟨K₁,v₁,f₁,c₁,w₁⟩ := i f.1 Y₁ es₁ (free_append fe).1 (by omega) g₂.and.1
    obtain ⟨K₂,v₂,f₂,c₂,w₂⟩ := j f.2 Y₂ es₂ (free_append fe).2 (by omega) g₂.and.2
    have d := (w₁.andL (x := z) (t := mixes es₂ (mks Y₂ q))).trans (w₂.andR (x := z) (t := wks K₁ v₁))
    have g₃ := Route.good d g₂
    have all := a.trans (b.trans (b'.trans d))
    by_cases k : z ∈ Y
    · have o := c z k
      rw [if_pos rfl] at o
      obtain ⟨A,l₁,e₁⟩ := key_first (c₁ _ o.1)
      obtain ⟨B,l₂,e₂⟩ := key_first (c₂ _ o.2)
      have s := ((wks_perm e₁ f₁ g₃.and.1).andL (x := z) (t := wks K₂ v₂)).trans
        ((wks_perm e₂ f₂ g₃.and.2).andR (x := z) (t := wks ((0::z,A)::l₁) v₁))
      have g₄ := Route.good s g₃
      have s' := (keep .o4) g₄
      have g₅ := Route.good s' g₄
      have s'' := (wks_wks_mix f₁ g₅.wk).wk (x := z) (A := .conj A B)
      refine ⟨(z,.conj A B)::(l₁ ++ l₂),.mix v₁ v₂,⟨f₁,f₂⟩,fun y m => ?_,
        all.trans (s.trans (s'.trans s''))⟩
      by_cases e : y = z
      · subst e; simp [keys]
      have q := c y m
      rw [if_neg e] at q
      refine List.mem_cons_of_mem _ ?_
      rw [← keys,keys_append,List.mem_append]
      refine q.1.imp (fun m => ?_) fun m => ?_
      · have := (keys_perm e₁ y).mp (c₁ y m)
        exact (List.mem_cons.mp this).resolve_left q.2.1
      · have := (keys_perm e₂ y).mp (c₂ y m)
        exact (List.mem_cons.mp this).resolve_left q.2.2
    · obtain ⟨k₁,r₁,e₁,n₁,_⟩ := wks_split K₁ (· = 0::z)
      obtain ⟨k₂,r₂,e₂,n₂,_⟩ := wks_split K₂ (· = 1::z)
      have s := ((wks_perm e₁ f₁ g₃.and.1).andL (x := z) (t := wks K₂ v₂)).trans
        ((wks_perm e₂ f₂ g₃.and.2).andR (x := z) (t := wks (k₁ ++ r₁) v₁))
      have g₄ := Route.good s g₃
      rw [wks_append,wks_append] at s g₄
      have s' := and_wks (wks_free.mpr f₁) (wks_free.mpr f₂) n₁ n₂ g₄
      refine ⟨k₁ ++ k₂,.and z (wks r₁ v₁) (wks r₂ v₂),⟨wks_free.mpr f₁,wks_free.mpr f₂⟩,fun y m => ?_,
        all.trans (s.trans s')⟩
      have e : y ≠ z := fun e => k (e ▸ m)
      have q := c y m
      rw [if_neg e] at q
      rw [keys_append,List.mem_append]
      refine q.1.imp (fun m => ?_) fun m => ?_
      · have := (keys_perm e₁ y).mp (c₁ y m)
        rw [keys_append,List.mem_append] at this
        exact this.resolve_right fun m => q.2.1 (‹∀ y ∈ keys r₁, y = 0::z› y m)
      · have := (keys_perm e₂ y).mp (c₂ y m)
        rw [keys_append,List.mem_append] at this
        exact this.resolve_right fun m => q.2.2 (‹∀ y ∈ keys r₂, y = 1::z› y m)

/-! ## Several copies -/

variable {𝓡 : MPT → MPT → Prop}

lemma mixes_congr (h : MGood t' ∧ t'.concl = t.concl) :
    (MGood (mixes es t) → MGood (mixes es t')) ∧ (mixes es t').concl = (mixes es t).concl := by
  induction es with
  | nil => exact ⟨fun _ => h.1,h.2⟩
  | cons e es i =>
    have c : (mixes (e::es) t').concl = (mixes (e::es) t).concl := by
      simp only [mixes_cons,MPT.concl,i.2]
    exact ⟨fun g => g.build ⟨g.1.1,(i.1 g.mix.2).1,fun z =>
      (g.1.2.2 z).imp_right (congrFun i.2 z).trans⟩ c,c⟩

lemma leaves_addr {σ : Addr → Addr} : leaves (p.readdress σ) = leaves p := by
  induction p <;> simp_all [MPT.readdress,leaves]

/-- The relation beside `n` proofs. -/
def Beside (𝓡 : MPT → MPT → Prop) (N n : ℕ) (a b : MPT) : Prop :=
  ∃ es s s', 𝓡 s s' ∧ leaves s = N ∧ es.length = n ∧ Frees es ∧ Bare a ∧ a = mixes es s ∧
    b = mixes es s'

/-- **A relation that holds beside as many proofs as it has axioms holds everywhere.** -/
theorem many (free : ∀ {t t'}, 𝓡 t t' → t.StarFree ∧ t'.StarFree)
    (good : ∀ {t t'}, 𝓡 t t' → MGood t → MGood t' ∧ t'.concl = t.concl)
    (move : ∀ {t t'} {σ : Addr ≃ Addr}, 𝓡 t t' → MGood t → Respects σ t →
      𝓡 (t.readdress σ) (t'.readdress σ))
    (beside : ∀ {t t' es}, 𝓡 t t' → Frees es → leaves t ≤ es.length → MGood (mixes es t) →
      W (mixes es t) (mixes es t'))
    {t t' : MPT} (e : 𝓡 t t') (h : MGood t) (b : Bare t) : W t t' := by
  suffices ∀ d n, n + d = leaves t → ∀ a b, Beside 𝓡 (leaves t) n a b → MGood a → W a b from
    this (leaves t) 0 (by omega) t t' ⟨[],t,t',e,rfl,rfl,by simp [Frees],b,rfl,rfl⟩ h
  intro d
  induction d with
  | zero =>
    rintro n hn _ _ ⟨es,s,s',r,l,m,f,_,rfl,rfl⟩ g
    exact beside r f (by omega) g
  | succ d i =>
    intro n hn a b r g
    have S : Near (Beside 𝓡 (leaves t) n) := by
      constructor
      · rintro _ _ ⟨es,s,s',r,l,m,f,_,rfl,rfl⟩
        exact ⟨mixes_free f (free r).1,mixes_free f (free r).2⟩
      · rintro _ _ ⟨es,s,s',r,l,m,f,_,rfl,rfl⟩ g
        have := mixes_congr (es := es) (good r (mixes_core g))
        exact ⟨this.1 g,this.2⟩
      · rintro _ _ σ ⟨es,s,s',r,l,m,f,b,rfl,rfl⟩ g d
        have red : ∀ p, (mixes es p).readdress σ = mixes (es.map (·.readdress σ)) (p.readdress σ) := by
          intro p
          clear * -
          induction es with
          | nil => rfl
          | cons e es i => simp only [mixes_cons,MPT.readdress,i,List.map_cons]
        have res : Respects σ s := by
          clear * - d
          induction es with
          | nil => exact d
          | cons e es i => exact i fun y m => d y (.inr m)
        refine ⟨es.map (·.readdress σ),_,_,move r (mixes_core g) res,by rw [leaves_addr]; exact l,
          by simpa using m,?_,?_,red _,red _⟩
        · intro e m
          obtain ⟨e,m',rfl⟩ := List.mem_map.mp m
          exact (starFree_readdress _ _).mpr (f e m')
        · intro z B c
          rw [concl_readdress _ _ d] at c
          exact b _ B c
      · rintro _ _ e ⟨es,s,s',r,l,m,f,b,rfl,rfl⟩ g fe be
        refine i (n+1) (by omega) _ _ ⟨e::es,s,s',r,l,by simp [m],?_,?_,rfl,rfl⟩ g
        · intro v k
          rcases List.mem_cons.mp k with rfl | k
          · exact fe
          · exact f v k
        · intro z B c
          simp only [MPT.concl,mixOp] at c
          cases c' : e.concl z with
          | some C => rw [c'] at c; cases c; exact be z _ c'
          | none => rw [c'] at c; exact b z B c
    obtain ⟨es,s,s',_,_,_,_,b,rfl,rfl⟩ := id r
    exact bare_walk S r g b

/-! ## M6 -/

inductive SixR : MPT → MPT → Prop
  | mk {x : Addr} {p q : MPT} : p.StarFree → q.StarFree →
      SixR (.and x (.mark (0::x) p) q) (.and x (.mark (0::x) p) (.mark (1::x) q))

lemma sixR_good (h : SixR t t') (g : MGood t) : MGood t' ∧ t'.concl = t.concl := by
  obtain ⟨_,_⟩ := h
  have l := FRule.m6R.law g
  exact ⟨g.build l.1 l.2.1,l.2.1⟩

lemma sixR_beside (m1 : .m1R ∈ Fam.more) (h : SixR t t') (fe : Frees es)
    (le : leaves t ≤ es.length) (g : MGood (mixes es t)) : W (mixes es t) (mixes es t') := by
  have g' := (mixes_congr (es := es) (sixR_good h (mixes_core g))).1 g
  obtain @⟨x,p,q,a,b⟩ := h
  simp only [leaves] at le
  have c := mixes_andL g
  have c' := mixes_andL g'
  have k := Route.good c g
  have k' := Route.good c' g'
  obtain ⟨K,v,f,o,w⟩ := expose p a [0::x] es fe (by omega) k.and.1
  obtain ⟨A,l,e⟩ := key_first (o (0::x) (by simp))
  have w' := w.trans (wks_perm e f (Route.good w k.and.1))
  have d := w'.andL (x := x) (t := q)
  have d' := w'.andL (x := x) (t := .mark (1::x) q)
  have m : W (.and x (.wk (0::x) A (wks l v)) q) (.and x (.wk (0::x) A (wks l v)) (.mark (1::x) q)) :=
    Route.rule (List.mem_append_right _ m1) .m1R (Route.good d k)
  exact (c.trans d).trans (m.trans (c'.trans d').symm)

lemma sixR_opened (h : SixR t t') (g : MGood t) (m : t.concl z = some (.disj A B)) :
    ∃ s s', W t (.un .or₂ z s) ∧ W t' (.un .or₂ z s') ∧ Relation.ReflTransGen SixR s s' := by
  have g' := (sixR_good h g).1
  obtain @⟨x,p,q,a,b⟩ := h
  have zx : z ≠ x := by
    rintro rfl
    simp only [MPT.concl,andOp_self,andSeq,andV] at m
    split at m <;> cases m
  have I := roots_indep g.2 g.and_self (by rw [m]; simp) zx.symm
  have e := (Weak.Marked.and_concl_of_ne zx (I.symm.ne_cons 0) (I.symm.ne_cons 1)).symm.trans m
  change (p.concl z).or (q.concl z) = _ at e
  have dj : p.concl z = none ∨ q.concl z = none := g.1.2.2.2.2.2.2 z
  rcases dj with c | c
  · obtain ⟨q',f,w⟩ := open_or g.and.2 b (by simpa [c] using e)
    have c₁ := w.andR (x := x) (t := .mark (0::x) p)
    have c₂ : W _ (.un .or₂ z (.and x (.mark (0::x) p) q')) := .perm (.andR I (Route.good c₁ g))
    have d₁ := (w.mark (x := 1::x)).andR (x := x) (t := .mark (0::x) p)
    have k₁ := Route.good d₁ g'
    have d₂ := (m2side (.inl rfl) (I.symm.ne_cons 1).symm k₁.and.2).andR (x := x) (t := .mark (0::x) p)
    have d₃ : W _ (.un .or₂ z (.and x (.mark (0::x) p) (.mark (1::x) q'))) :=
      .perm (.andR I (Route.good d₂ k₁))
    exact ⟨_,_,c₁.trans c₂,d₁.trans (d₂.trans d₃),.single ⟨a,f⟩⟩
  · obtain ⟨p',f,w⟩ := open_or g.and.1.mark a (by simpa [c] using e)
    have o (t) (g : MGood (.and x (.mark (0::x) p) t)) :
        W (.and x (.mark (0::x) p) t) (.un .or₂ z (.and x (.mark (0::x) p') t)) := by
      have c₁ := (w.mark (x := 0::x)).andL (x := x) (t := t)
      have k₁ := Route.good c₁ g
      have c₂ := (m2side (.inl rfl) (I.symm.ne_cons 0).symm k₁.and.1).andL (x := x) (t := t)
      exact c₁.trans (c₂.trans (.perm (.andL I (Route.good c₂ k₁))))
    exact ⟨_,_,o _ g,o _ g',.single ⟨f,b⟩⟩

/-- M6 follows from M1. -/
theorem m6R (m1 : .m1R ∈ Fam.more) (a : p.StarFree) (b : q.StarFree)
    (h : MGood (.and x (.mark (0::x) p) q)) :
    W (.and x (.mark (0::x) p) q) (.and x (.mark (0::x) p) (.mark (1::x) q)) := by
  have fr : ∀ {t t'}, SixR t t' → t.StarFree ∧ t'.StarFree := by
    rintro _ _ ⟨a,b⟩; exact ⟨⟨a,b⟩,⟨a,b⟩⟩
  refine open_all (𝓡 := SixR) fr sixR_good sixR_opened (fun e h b => many fr sixR_good
    (fun h g d => ?_) (sixR_beside m1) e h b) ⟨a,b⟩ h
  · obtain @⟨x,p,q,a,b⟩ := h
    simp only [MPT.readdress,d x (.inl rfl)]
    exact ⟨(starFree_readdress _ _).mpr a,(starFree_readdress _ _).mpr b⟩

inductive SixL : MPT → MPT → Prop
  | mk {x : Addr} {p q : MPT} : p.StarFree → q.StarFree →
      SixL (.and x p (.mark (1::x) q)) (.and x (.mark (0::x) p) (.mark (1::x) q))

lemma sixL_good (h : SixL t t') (g : MGood t) : MGood t' ∧ t'.concl = t.concl := by
  obtain ⟨_,_⟩ := h
  have l := FRule.m6L.law g
  exact ⟨g.build l.1 l.2.1,l.2.1⟩

lemma sixL_beside (m1 : .m1L ∈ Fam.more) (h : SixL t t') (fe : Frees es)
    (le : leaves t ≤ es.length) (g : MGood (mixes es t)) : W (mixes es t) (mixes es t') := by
  have g' := (mixes_congr (es := es) (sixL_good h (mixes_core g))).1 g
  obtain @⟨x,p,q,a,b⟩ := h
  simp only [leaves] at le
  have c := mixes_andR g
  have c' := mixes_andR g'
  have k := Route.good c g
  have k' := Route.good c' g'
  obtain ⟨K,v,f,o,w⟩ := expose q b [1::x] es fe (by omega) k.and.2
  obtain ⟨A,l,e⟩ := key_first (o (1::x) (by simp))
  have w' := w.trans (wks_perm e f (Route.good w k.and.2))
  have d := w'.andR (x := x) (t := p)
  have d' := w'.andR (x := x) (t := .mark (0::x) p)
  have m : W (.and x p (.wk (1::x) A (wks l v))) (.and x (.mark (0::x) p) (.wk (1::x) A (wks l v))) :=
    Route.rule (List.mem_append_right _ m1) .m1L (Route.good d k)
  exact (c.trans d).trans (m.trans (c'.trans d').symm)

lemma sixL_opened (h : SixL t t') (g : MGood t) (m : t.concl z = some (.disj A B)) :
    ∃ s s', W t (.un .or₂ z s) ∧ W t' (.un .or₂ z s') ∧ Relation.ReflTransGen SixL s s' := by
  have g' := (sixL_good h g).1
  obtain @⟨x,p,q,a,b⟩ := h
  have zx : z ≠ x := by
    rintro rfl
    simp only [MPT.concl,andOp_self,andSeq,andV] at m
    split at m <;> cases m
  have I := roots_indep g.2 g.and_self (by rw [m]; simp) zx.symm
  have e := (Weak.Marked.and_concl_of_ne zx (I.symm.ne_cons 0) (I.symm.ne_cons 1)).symm.trans m
  change (p.concl z).or (q.concl z) = _ at e
  have dj : p.concl z = none ∨ q.concl z = none := g.1.2.2.2.2.2.2 z
  rcases dj with c | c
  · obtain ⟨q',f,w⟩ := open_or g.and.2.mark b (by simpa [c] using e)
    have o (t) (g : MGood (.and x t (.mark (1::x) q))) :
        W (.and x t (.mark (1::x) q)) (.un .or₂ z (.and x t (.mark (1::x) q'))) := by
      have c₁ := (w.mark (x := 1::x)).andR (x := x) (t := t)
      have k₁ := Route.good c₁ g
      have c₂ := (m2side (.inl rfl) (I.symm.ne_cons 1).symm k₁.and.2).andR (x := x) (t := t)
      exact c₁.trans (c₂.trans (.perm (.andR I (Route.good c₂ k₁))))
    exact ⟨_,_,o _ g,o _ g',.single ⟨a,f⟩⟩
  · obtain ⟨p',f,w⟩ := open_or g.and.1 a (by simpa [c] using e)
    have c₁ := w.andL (x := x) (t := .mark (1::x) q)
    have c₂ : W _ (.un .or₂ z (.and x p' (.mark (1::x) q))) := .perm (.andL I (Route.good c₁ g))
    have d₁ := (w.mark (x := 0::x)).andL (x := x) (t := .mark (1::x) q)
    have k₁ := Route.good d₁ g'
    have d₂ := (m2side (.inl rfl) (I.symm.ne_cons 0).symm k₁.and.1).andL (x := x) (t := .mark (1::x) q)
    have d₃ : W _ (.un .or₂ z (.and x (.mark (0::x) p') (.mark (1::x) q))) :=
      .perm (.andL I (Route.good d₂ k₁))
    exact ⟨_,_,c₁.trans c₂,d₁.trans (d₂.trans d₃),.single ⟨f,b⟩⟩

/-- M6 follows from M1. -/
theorem m6L (m1 : .m1L ∈ Fam.more) (a : p.StarFree) (b : q.StarFree)
    (h : MGood (.and x p (.mark (1::x) q))) :
    W (.and x p (.mark (1::x) q)) (.and x (.mark (0::x) p) (.mark (1::x) q)) := by
  have fr : ∀ {t t'}, SixL t t' → t.StarFree ∧ t'.StarFree := by
    rintro _ _ ⟨a,b⟩; exact ⟨⟨a,b⟩,⟨a,b⟩⟩
  refine open_all (𝓡 := SixL) fr sixL_good sixL_opened (fun e h b => many fr sixL_good
    (fun h g d => ?_) (sixL_beside m1) e h b) ⟨a,b⟩ h
  · obtain @⟨x,p,q,a,b⟩ := h
    simp only [MPT.readdress,d x (.inl rfl)]
    exact ⟨(starFree_readdress _ _).mpr a,(starFree_readdress _ _).mpr b⟩

end PWS.LKStar.G12.Erase
