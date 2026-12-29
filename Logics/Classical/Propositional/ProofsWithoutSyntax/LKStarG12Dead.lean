import ProofsWithoutSyntax.LKStarG12Flat

/-! # c3: a dead proof beside another proof is a stack of weakenings

`dull e` is `e` with all axioms dead. Beside any proof `r` without `∗` it can be replaced by
weakenings of its roots (`dead`). -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Erase

variable [Fam]

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Weak (addRoot)
open PWS.LKStar.Weak.Marked
open PWS.LKStar.Weak.Marked.Small (Two)
open PWS.LKStar.Syn.Need (Nm R sch)
open Letter

variable {p q t u P Q e : MPT} {x y z a b : Addr} {A B D : Formula} {r : URule} {n : ℕ}
  {k l L : List (Addr × Formula)} {Γ : ASeq}

/-! ## Stacks -/

lemma wks_append : wks (k ++ l) p = wks k (wks l p) := by simp [wks,app]

lemma wks_free : (wks l p).StarFree ↔ p.StarFree := by
  induction l with
  | nil => rfl
  | cons _ _ i => exact i

lemma wks_good (h : MGood (wks l p)) : MGood p := good_core h

lemma wks_perm (e : k.Perm l) (f : p.StarFree) (h : MGood (wks k p)) :
    W (wks k p) (wks l p) := by
  induction e with
  | nil => exact .refl _
  | cons a _ i => exact (i h.wk).wk
  | swap a b l => exact ww h (wks_free.mpr f)
  | trans _ _ i j => exact (i h).trans (j (Route.good (i h) h))

/-- A weakening moves into every unary rule. -/
lemma intoUn' (f : p.StarFree) (h : MGood (.wk y A (.un r x p))) :
    W (.wk y A (.un r x p)) (.un r x (.wk y A p)) := by
  have d : Indep y x := h.apart x (by simp [MPT.concl,unOp,h.wk.1.2.1])
  cases r with
  | or₂ => exact intoUn (.inl rfl) d h
  | ctr => exact intoUn (.inr rfl) d h
  | or₀ B =>
    have a := (fillR (B := B) (p := p)).wk h
    have a₁ := intoUn (.inl rfl) d (Route.good a h)
    have g := Route.good a₁ (Route.good a h)
    have a₂ := (ww g.un f).un (r := .or₂) (x := x)
    exact a.trans (a₁.trans (a₂.trans ((keep .o3b) (Route.good a₂ g))))
  | or₁ B =>
    have a := (fillL (A := B) (p := p)).wk h
    have a₁ := intoUn (.inl rfl) d (Route.good a h)
    have g := Route.good a₁ (Route.good a h)
    have a₂ := (ww g.un f).un (r := .or₂) (x := x)
    exact a.trans (a₁.trans (a₂.trans ((keep .o3a) (Route.good a₂ g))))

lemma wks_un (f : p.StarFree) (h : MGood (wks l (.un r x p))) :
    W (wks l (.un r x p)) (.un r x (wks l p)) := by
  induction l with
  | nil => exact .refl _
  | cons a l i =>
    have b := (i h.wk).wk (x := a.1) (A := a.2)
    exact b.trans (intoUn' (wks_free.mpr f) (Route.good b h))

lemma wks_mark (f : p.StarFree) (h : MGood (wks l (.mark z p))) :
    W (wks l (.mark z p)) (.mark z (wks l p)) := by
  induction l with
  | nil => exact .refl _
  | cons a l i =>
    have b := (i h.wk).wk (x := a.1) (A := a.2)
    have g := Route.good b h
    have n : z ≠ a.1 := by rintro rfl; exact g.1.1.2 g.1.2
    exact b.trans (m2wk n (mark_over g) (wks_free.mpr f)).symm

lemma wks_and (side : .wandR ∈ Fam.more) (h : MGood (wks l (.and x p q))) :
    W (wks l (.and x p q)) (.and x p (wks l q)) := by
  induction l with
  | nil => exact .refl _
  | cons a l i =>
    have b := (i h.wk).wk (x := a.1) (A := a.2)
    have g := Route.good b h
    exact b.trans (intoR side (g.apart x g.wk.and_self) g)

lemma wks_and' (side : .wandL ∈ Fam.more) (h : MGood (wks l (.and x p q))) :
    W (wks l (.and x p q)) (.and x (wks l p) q) := by
  induction l with
  | nil => exact .refl _
  | cons a l i =>
    have b := (i h.wk).wk (x := a.1) (A := a.2)
    have g := Route.good b h
    exact b.trans (intoL side (g.apart x g.wk.and_self) g)

lemma wks_mixL (h : MGood (wks l (.mix p q))) : W (wks l (.mix p q)) (.mix (wks l p) q) := by
  induction l with
  | nil => exact .refl _
  | cons a l i =>
    have b := (i h.wk).wk (x := a.1) (A := a.2)
    exact b.trans (intoMixL (Route.good b h))

lemma wks_mixR (h : MGood (wks l (.mix p q))) : W (wks l (.mix p q)) (.mix p (wks l q)) := by
  induction l with
  | nil => exact .refl _
  | cons a l i =>
    have b := (i h.wk).wk (x := a.1) (A := a.2)
    exact b.trans (intoMixR (Route.good b h))

/-! ## The conclusion of a stack -/

/-- `l` lists the roots of `Γ`. -/
def Lists (l : List (Addr × Formula)) (Γ : ASeq) : Prop :=
  (l.map Prod.fst).Nodup ∧ ∀ z B, (z,B) ∈ l ↔ Γ z = some B

lemma Lists.key (h : Lists l Γ) (z : Addr) : z ∈ l.map Prod.fst ↔ Γ z ≠ none := by
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨z,B⟩,m,rfl⟩; rw [(h.2 z B).mp m]; simp
  · intro m
    obtain ⟨B,e⟩ := Option.ne_none_iff_exists'.mp m
    exact ⟨(z,B),(h.2 z B).mpr e,rfl⟩

lemma wks_key (s : (l.map Prod.fst).Nodup) (z : Addr) :
    (∀ B, (z,B) ∈ l → (wks l p).concl z = some B) ∧
      (z ∉ l.map Prod.fst → (wks l p).concl z = p.concl z) := by
  induction l with
  | nil => simp
  | cons e l i =>
    rw [List.map_cons,List.nodup_cons] at s
    obtain ⟨i₁,i₂⟩ := i s.2
    constructor
    · intro B m
      rcases List.mem_cons.mp m with rfl | m
      · simp [MPT.concl,addRoot]
      · have : z ≠ e.1 := by rintro rfl; exact s.1 (List.mem_map.mpr ⟨_,m,rfl⟩)
        simp [MPT.concl,addRoot,this,i₁ B m]
    · intro m
      rw [List.map_cons,List.mem_cons,not_or] at m
      simp [MPT.concl,addRoot,m.1,i₂ m.2]

lemma wks_concl (h : Lists l Γ) : (wks l p).concl = mixOp Γ p.concl := by
  funext z
  obtain ⟨a₁,a₂⟩ := wks_key (p := p) h.1 z
  cases e : Γ z with
  | some B => rw [a₁ B ((h.2 z B).mpr e)]; simp [mixOp,e]
  | none => rw [a₂ (fun m => (h.key z).mp m e)]; simp [mixOp,e]

lemma wks_wf (s : (l.map Prod.fst).Nodup) (w : p.WF) (f : ∀ z ∈ l.map Prod.fst, p.concl z = none) :
    (wks l p).WF := by
  induction l with
  | nil => exact w
  | cons e l i =>
    rw [List.map_cons,List.nodup_cons] at s
    refine ⟨i s.2 fun z m => f z (by simp [List.mem_map.mp m]),?_⟩
    change (wks l p).concl e.1 = none
    rw [(wks_key s.2 e.1).2 s.1]
    exact f _ (by simp)

/-- A stack of the roots of `e` is well-formed where `e` can be mixed in. -/
lemma good_stack (h : Lists l e.concl) (g : MGood (.mix e p)) : MGood (wks l p) := by
  refine g.build (wks_wf h.1 g.1.2.1 fun z m => ?_) (wks_concl h)
  exact (g.1.2.2 z).resolve_left ((h.key z).mp m)

lemma good_unstack (h : Lists l e.concl) (w : e.WF) (g : MGood (wks l p)) : MGood (.mix e p) := by
  refine g.build ⟨w,(wks_good g).1,fun z => ?_⟩ (wks_concl h).symm
  by_cases k : e.concl z = none
  · exact .inl k
  right
  have m := (h.key z).mpr k
  clear * - m g
  induction l with
  | nil => cases m
  | cons v l i =>
    by_cases c : z ∈ l.map Prod.fst
    · exact i g.wk c
    · have e : z = v.1 := (List.mem_cons.mp m).resolve_right c
      subst e
      have := g.1.2
      by_contra q
      refine q ?_
      have d : ∀ l : List (Addr × Formula), v.1 ∉ l.map Prod.fst →
          (wks l p).concl v.1 = p.concl v.1 := by
        intro l
        induction l with
        | nil => exact fun _ => rfl
        | cons w l i =>
          intro c
          rw [List.map_cons,List.mem_cons,not_or] at c
          simp [MPT.concl,addRoot,c.1,i c.2]
      exact (d l c).symm.trans this

/-! ## Dead proofs -/

/-- All axioms become dead. -/
def dull : MPT → MPT
  | .ax a b n => dax a b n
  | .star => .star
  | .wk x A p => .wk x A (dull p)
  | .un r x p => .un r x (dull p)
  | .mark x p => .mark x (dull p)
  | .and x p q => .and x (dull p) (dull q)
  | .mix p q => .mix (dull p) (dull q)

lemma dull_concl : (dull p).concl = p.concl := by
  induction p with
  | ax | star => rfl
  | wk _ _ _ i | un _ _ _ i | mark _ _ i => simp only [dull,MPT.concl,i]
  | and _ _ _ i j | mix _ _ i j => simp only [dull,MPT.concl,i,j]

lemma dull_wf : (dull p).WF ↔ p.WF := by
  induction p with
  | ax a b n => exact ⟨fun h => h.1,fun h => ⟨h,by simp [MPT.concl,axOp]⟩⟩
  | star => rfl
  | wk _ _ _ i | un _ _ _ i | mark _ _ i => simp only [dull,MPT.WF,i,dull_concl]
  | and _ _ _ i j | mix _ _ i j => simp only [dull,MPT.WF,i,j,dull_concl]

lemma dull_free : (dull p).StarFree ↔ p.StarFree := by
  induction p with
  | ax | star => rfl
  | wk _ _ _ i | un _ _ _ i | mark _ _ i => exact i
  | and _ _ _ i j | mix _ _ i j => exact and_congr i j

lemma and_lists {e₁ e₂ : MPT} {l₁ l₂ : List (Addr × Formula)} (h : MGood (.and x e₁ e₂))
    (eA : e₁.concl (0::x) = some A) (eB : e₂.concl (1::x) = some B)
    (h₁ : Lists ((0::x,A)::l₁) e₁.concl) (h₂ : Lists ((1::x,B)::l₂) e₂.concl) :
    Lists ((x,.conj A B)::(l₁ ++ l₂)) (MPT.and x e₁ e₂).concl := by
  obtain ⟨_,_,_,_,cx,cx',dj⟩ := h.1
  have o₁ := (dj (0::x)).resolve_left (by rw [eA]; simp)
  have o₂ := (dj (1::x)).resolve_right (by rw [eB]; simp)
  have n₁ := List.nodup_cons.mp h₁.1
  have n₂ := List.nodup_cons.mp h₂.1
  have k₁ : ∀ z B, (z,B) ∈ l₁ ↔ z ≠ 0::x ∧ e₁.concl z = some B := by
    intro z C
    rw [← h₁.2,List.mem_cons,Prod.mk.injEq]
    constructor
    · exact fun m => ⟨by rintro rfl; exact n₁.1 (List.mem_map.mpr ⟨_,m,rfl⟩),.inr m⟩
    · rintro ⟨a,b⟩; exact b.resolve_left fun c => a c.1
  have k₂ : ∀ z B, (z,B) ∈ l₂ ↔ z ≠ 1::x ∧ e₂.concl z = some B := by
    intro z C
    rw [← h₂.2,List.mem_cons,Prod.mk.injEq]
    constructor
    · exact fun m => ⟨by rintro rfl; exact n₂.1 (List.mem_map.mpr ⟨_,m,rfl⟩),.inr m⟩
    · rintro ⟨a,b⟩; exact b.resolve_left fun c => a c.1
  constructor
  · rw [List.map_cons,List.nodup_cons,List.map_append,List.nodup_append,List.mem_append]
    refine ⟨?_,n₁.2,n₂.2,?_⟩
    · rintro (m | m) <;> obtain ⟨⟨z,C⟩,m',e⟩ := List.mem_map.mp m <;> change z = x at e <;> subst e
      · rw [((k₁ _ _).mp m').2] at cx; cases cx
      · rw [((k₂ _ _).mp m').2] at cx'; cases cx'
    · rintro z m _ m' rfl
      obtain ⟨⟨z₁,C⟩,o,e⟩ := List.mem_map.mp m
      obtain ⟨⟨z',C'⟩,o',e'⟩ := List.mem_map.mp m'
      change z₁ = z at e
      change z' = z at e'
      subst e; subst e'
      have a := ((k₁ _ _).mp o).2
      have b := ((k₂ _ _).mp o').2
      rcases dj z' with c | c
      · rw [c] at a; cases a
      · rw [c] at b; cases b
  · intro z C
    rw [List.mem_cons,List.mem_append,k₁,k₂,Prod.mk.injEq]
    simp only [MPT.concl]
    by_cases e : z = x
    · subst e; simp [andOp,andSeq,andV,eA,eB,cx,cx',eq_comm]
    by_cases e₀ : z = 0::x
    · subst e₀; simp [andOp,o₁]
    by_cases e₁' : z = 1::x
    · subst e₁'; simp [andOp,o₂]
    simp only [andOp,if_neg e,if_neg e₀,if_neg e₁']
    rcases dj z with c | c <;> simp [c,e,e₀,e₁']

/-- `e` beside `r` is the stack `L`. -/
def Dies (e : MPT) (L : List (Addr × Formula)) (r : MPT) : Prop :=
  MGood (.mix e r) → W (.mix e r) (wks L r)

lemma Dies.of_walk (d : Dies e L q) (w : W p q) : Dies e L p := fun h =>
  (w.mixR (t := e)).trans ((d (Route.good w.mixR h)).trans (wks_walk w L).symm)

section
variable (hL : Lists L e.concl)
include hL

lemma Dies.un (f : p.StarFree) (d : Dies e L p) : Dies e L (.un r x p) := fun h => by
  have a : W (.mix e (.un r x p)) _ := .perm (.mixR h)
  have g := Route.good a h
  exact a.trans ((d g.un).un.trans (wks_un f (good_stack hL h)).symm)

lemma Dies.wk (f : p.StarFree) (d : Dies e L p) : Dies e L (.wk x A p) := fun h => by
  have a : W (.mix e (.wk x A p)) (.wk x A (.mix e p)) :=
    (comm.trans ((keep .wmixL).trans comm.wk)) h
  have g := Route.good a h
  have b := (d g.wk).wk (x := x) (A := A)
  have c := wks_perm (p := p) (k := L ++ [(x,A)]) (l := (x,A)::L)
    (List.perm_append_singleton _ _) f (by rw [wks_append]; exact good_stack hL h)
  rw [wks_append] at c
  exact a.trans (b.trans c.symm)

lemma Dies.mark (f : p.StarFree) (d : Dies e L p) : Dies e L (.mark z p) := fun h => by
  have a : W (.mark z (.mix e p)) (.mix e (.mark z p)) := markR h.1.2.1.2
    (h.build ⟨⟨h.1.1,h.1.2.1.1,h.1.2.2⟩,by
      have := h.1.2.1.2; simp only [MPT.concl,mixOp]; exact fun q => this (by
        cases k : e.concl z <;> simp_all)⟩ rfl)
  have g := Route.good a.symm h
  exact a.symm.trans ((d g.mark).mark.trans (wks_mark f (good_stack hL h)).symm)

lemma Dies.and (d : Dies e L p) (d' : Dies e L q) : Dies e L (.and x p q) := fun h => by
  rcases Fam.side with side | side
  · have a : W (.mix e (.and x p q)) (.and x p (.mix e q)) := .perm (.ma11 h)
    have g := Route.good a h
    exact a.trans ((d' g.and.2).andR.trans (wks_and side (good_stack hL h)).symm)
  · have a : W (.mix e (.and x p q)) (.and x (.mix e p) q) := .perm (.ma10 h)
    have g := Route.good a h
    exact a.trans ((d g.and.1).andL.trans (wks_and' side (good_stack hL h)).symm)

/-- It suffices to know that `e` dies beside every Mix. -/
theorem Dies.spread (b : ∀ p q, p.StarFree → q.StarFree → Dies e L (.mix p q)) (f : p.StarFree)
    (h : MGood p) : Dies e L p := by
  induction p with
  | ax a b' n =>
    have k := split_back (k := false) (leaf_indep (k := false) h) h
    have t : (two false a b' n).StarFree := ⟨trivial,trivial⟩
    exact Dies.of_walk (.un hL (show (MPT.un .ctr a (two false a b' n)).StarFree from t) (.un hL t (b _ _ t.1 t.2))) k.2.symm
  | star => exact f.elim
  | wk x A p i => exact .wk hL f (i f h.wk)
  | mark x p i => exact .mark hL f (i f h.mark)
  | un r x p i => exact .un hL f (i f h.un)
  | and x p q i j => exact .and hL (i f.1 h.and.1) (j f.2 h.and.2)
  | mix p q => exact b p q f.1 f.2

end

lemma Dies.perm (hl : L.Perm l) (f : p.StarFree) (hL : Lists L e.concl) (d : Dies e L p) :
    Dies e l p := fun h => (d h).trans (wks_perm hl f (good_stack hL h))

lemma Lists.perm (h : Lists L Γ) (e : L.Perm l) : Lists l Γ :=
  ⟨(e.map _).nodup_iff.mp h.1,fun z B => e.symm.mem_iff.trans (h.2 z B)⟩

/-- A listed root can be put first. -/
lemma Lists.first (h : Lists L Γ) (m : Γ z = some B) : ∃ l, L.Perm ((z,B)::l) :=
  ⟨_,List.perm_cons_erase ((h.2 z B).mpr m)⟩

lemma perm_first (h : (z,B) ∈ L) : ∃ l, L.Perm ((z,B)::l) := ⟨_,List.perm_cons_erase h⟩

lemma o3c (f : p.StarFree) (h : MGood (.un (.or₀ B) x (.wk (0::x) A p))) :
    W (.un (.or₀ B) x (.wk (0::x) A p)) (.wk x (.disj A B) p) := by
  have a := fillR h
  have g := Route.good a h
  have b := (ww g.un f).un (r := .or₂) (x := x)
  exact a.trans (b.trans (((keep .o3a).trans (keep .o3d)) (Route.good b g)))

lemma drop_id (h : MGood p) (a : ∀ z, p.concl z ≠ none → Indep x z) :
    p.readdress (dropCopy x 2) = p := by
  have o {z w} (m : p.concl w ≠ none) (e : w <:+ z) : ¬ x <:+ z := fun s =>
    (List.suffix_or_suffix_of_suffix s e).elim (a w m).1 (a w m).2
  have i : p.readdress id = p := by
    clear h a o
    induction p <;> simp [MPT.readdress, *]
  refine Eq.trans ?_ i
  refine readdress_congr h.1 (fun y m d => ?_) (fun _ _ _ => rfl) fun z m => drop_out (a z m).1
  obtain ⟨w,m,e⟩ := MPT.exists_root h.1 (MPT.occurs_of_principals m)
  rw [drop_out (o m e),drop_out (o m (e.trans (List.suffix_cons d y)))]

lemma un_lists {I : List (Addr × Formula)} (hL : Lists (I ++ l) Γ) (m : Γ x = none)
    (hI : ∀ z, z ∈ I.map Prod.fst ↔ z ∈ Inputs r x) :
    Lists ((x,D)::l) (unOp r x (some D) Γ) := by
  have n := hL.1
  rw [List.map_append,List.nodup_append] at n
  have k (z B) : (z,B) ∈ l ↔ z ∉ Inputs r x ∧ Γ z = some B := by
    rw [← hL.2,List.mem_append,← hI]
    constructor
    · exact fun m => ⟨fun c => n.2.2 z c z (List.mem_map.mpr ⟨_,m,rfl⟩) rfl,.inr m⟩
    · rintro ⟨a,b⟩; exact b.resolve_left fun c => a (List.mem_map.mpr ⟨_,c,rfl⟩)
  constructor
  · rw [List.map_cons,List.nodup_cons]
    refine ⟨fun c' => ?_,n.2.1⟩
    obtain ⟨⟨z,C⟩,c,e⟩ := List.mem_map.mp c'
    change z = x at e
    subst e
    rw [((k _ _).mp c).2] at m; cases m
  · intro z C
    rw [List.mem_cons,k,Prod.mk.injEq]
    by_cases e : z = x
    · subst e; simp [unOp,m,eq_comm]
    by_cases e' : z ∈ Inputs r x
    · have : z ∈ r.digits.map (· :: x) := e'
      simp only [unOp,if_neg e,if_pos this]; simp [e,e']
    · rw [unOp_of_ne _ _ e e']; simp [e,e']

/-- Weakened inputs of a unary rule give a weakening of its output. -/
lemma un_weak (hL : Lists L Γ) (m : Γ x = none) (s : r.seq x Γ = some D) :
    ∃ l, Lists ((x,D)::l) (unOp r x (some D) Γ) ∧ ∀ p, p.StarFree → MGood (.un r x (wks L p)) →
      W (.un r x (wks L p)) (wks ((x,D)::l) p) := by
  cases r with
  | or₀ B =>
    simp only [URule.seq,Option.map_eq_some_iff] at s
    obtain ⟨A,a,rfl⟩ := s
    obtain ⟨l,e⟩ := hL.first a
    refine ⟨l,un_lists (I := [(0::x,A)]) (hL.perm e) m (by simp [URule.digits,eq_comm]),fun p f h => ?_⟩
    have b := (wks_perm e f h.un).un (r := .or₀ B) (x := x)
    exact b.trans (o3c (wks_free.mpr f) (Route.good b h))
  | or₁ A =>
    simp only [URule.seq,Option.map_eq_some_iff] at s
    obtain ⟨B,a,rfl⟩ := s
    obtain ⟨l,e⟩ := hL.first a
    refine ⟨l,un_lists (I := [(1::x,B)]) (hL.perm e) m (by simp [URule.digits,eq_comm]),fun p f h => ?_⟩
    have b := (wks_perm e f h.un).un (r := .or₁ A) (x := x)
    exact b.trans ((keep .o3d) (Route.good b h))
  | or₂ =>
    simp only [URule.seq] at s
    split at s
    · rename_i A B a a'
      cases s
      obtain ⟨l₁,e₁⟩ := hL.first a
      obtain ⟨l,e₂⟩ := perm_first (L := l₁) (z := 1::x) (B := B)
        (by have := (e₁.mem_iff).mp ((hL.2 _ _).mpr a'); simpa using this)
      have e := e₁.trans (e₂.cons _)
      refine ⟨l,un_lists (I := [(0::x,A),(1::x,B)]) (hL.perm e) m (by simp [URule.digits,eq_comm]),
        fun p f h => ?_⟩
      have b := (wks_perm e f h.un).un (r := .or₂) (x := x)
      exact b.trans (((keep .o3a).trans (keep .o3d)) (Route.good b h))
    · cases s
  | ctr =>
    obtain ⟨A,a,a',c⟩ := ctr_seq_ne_none (x := x) (Γ := Γ) (by rw [s]; simp)
    rw [ctr_seq_eq a a' c] at s
    obtain rfl := Option.some.inj s
    obtain ⟨l₁,e₁⟩ := hL.first a'
    obtain ⟨l,e₂⟩ := perm_first (L := l₁) (z := 2::x) (B := A)
      (by have := (e₁.mem_iff).mp ((hL.2 _ _).mpr a); simpa using this)
    have e := e₁.trans (e₂.cons _)
    refine ⟨l,un_lists (I := [(3::x,A),(2::x,A)]) (hL.perm e) m
      (by simp [URule.digits,eq_comm,or_comm]),fun p f h => ?_⟩
    have b := (wks_perm e f h.un).un (r := .ctr) (x := x)
    have g : MGood (.un .ctr x (.wk (3::x) A (.wk (2::x) A (wks l p)))) := Route.good b h
    have c : W (.un .ctr x (.wk (3::x) A (.wk (2::x) A (wks l p))))
      ((MPT.wk (2::x) A (wks l p)).readdress (dropCopy x 2)) := (keep .o2b) g
    refine b.trans ?_
    have i : (wks l p).readdress (dropCopy x 2) = wks l p := by
      clear m
      refine drop_id g.un.wk.wk fun z m => ?_
      have n₂ : z ≠ 2::x := by rintro rfl; exact m g.un.wk.1.2
      have n₃ : z ≠ 3::x := by
        rintro rfl
        have := g.un.1.2
        exact m (by simpa [MPT.concl,addRoot] using this)
      have n : z ≠ x := by
        rintro rfl
        have := g.1.2.2
        refine m (by simpa [MPT.concl,addRoot] using this)
      refine roots_indep g.2 g.un_seq ?_ n.symm
      simp only [MPT.concl]
      rw [unOp_of_ne _ _ n (by simp [URule.digits,n₂,n₃])]
      simpa [MPT.concl,addRoot,n₂,n₃] using m
    rw [MPT.readdress,i,show dropCopy x 2 (2::x) = x from drop_append x 2 []] at c
    exact c

/-- **A dead proof beside any other proof is a stack of weakenings.** -/
theorem dead (h : MGood e) (f : e.StarFree) : ∃ L, Lists L e.concl ∧
    ∀ p, p.StarFree → Dies (dull e) L p := by
  induction e with
  | star => exact f.elim
  | ax a b n =>
    have d := leaf_indep (k := false) h
    refine ⟨[(a,.lit n false),(b,.lit n true)],⟨by simp [d.ne],fun z B => ?_⟩,fun p _ h => absorb h⟩
    have := d.ne
    simp only [MPT.concl,axOp,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false]
    by_cases e₁ : z = a
    · subst e₁; simp [this,eq_comm]
    by_cases e₂ : z = b
    · subst e₂; simp [this.symm,eq_comm]
    simp [e₁,e₂]
  | mark x e i =>
    obtain ⟨L,hL,d⟩ := i h.mark f
    refine ⟨L,hL,fun p k g => ?_⟩
    have m : (dull e).concl x ≠ none := g.1.1.2
    have a : MGood (.mark x (.mix (dull e) p)) :=
      g.build ⟨⟨g.1.1.1,g.1.2.1,g.1.2.2⟩,by simp [MPT.concl,mixOp,m]⟩ rfl
    have b := (keep (.m2mixL m)) a
    have c := (d p k a.mark).mark (x := x)
    have g' := Route.good c a
    refine b.symm.trans (c.trans ?_)
    rw [dull_concl] at m
    obtain ⟨B,e'⟩ := Option.ne_none_iff_exists'.mp m
    obtain ⟨l,s⟩ := hL.first e'
    have w := wks_perm s k g'.mark
    exact w.mark.trans (((keep .m3) (Route.good w.mark g')).trans w.symm)
  | wk x A e i =>
    obtain ⟨L,hL,d⟩ := i h.wk f
    refine ⟨(x,A)::L,⟨?_,fun z B => ?_⟩,fun p k g => ?_⟩
    · rw [List.map_cons,List.nodup_cons]
      exact ⟨fun m => (hL.key x).mp m h.1.2,hL.1⟩
    · by_cases e' : z = x
      · subst e'
        have : (z,B) ∉ L := fun m => absurd h.1.2 (by simp [(hL.2 z B).mp m])
        simp [MPT.concl,addRoot,this,eq_comm]
      · simp [MPT.concl,addRoot,e',hL.2]
    · have a := (keep .wmixL) g
      exact a.trans (d p k (Route.good a g).wk).wk
  | mix e₁ e₂ i j =>
    obtain ⟨L₁,h₁,d₁⟩ := i h.mix.1 f.1
    obtain ⟨L₂,h₂,d₂⟩ := j h.mix.2 f.2
    refine ⟨L₁ ++ L₂,⟨?_,fun z B => ?_⟩,fun p k g => ?_⟩
    · rw [List.map_append,List.nodup_append]
      refine ⟨h₁.1,h₂.1,?_⟩
      rintro z m _ m' rfl
      exact (h.1.2.2 z).elim ((h₁.key z).mp m) ((h₂.key z).mp m')
    · rw [List.mem_append,h₁.2,h₂.2]
      simp only [MPT.concl,mixOp]
      rcases h.1.2.2 z with c | c <;> simp [c]
    · have a : W (.mix (.mix (dull e₁) (dull e₂)) p) _ := .perm (.mixAssoc g)
      have g₁ := Route.good a g
      have b := (d₂ p k g₁.mix.2).mixR (t := dull e₁)
      rw [wks_append]
      exact a.trans (b.trans (d₁ _ (wks_free.mpr k) (Route.good b g₁)))
  | un r x e i =>
    obtain ⟨L,hL,d⟩ := i h.un f
    obtain ⟨D,s⟩ := Option.ne_none_iff_exists'.mp h.1.2.1
    obtain ⟨l,hl,w⟩ := un_weak hL h.1.2.2 s
    refine ⟨(x,D)::l,by simp only [MPT.concl,s]; exact hl,fun p k g => ?_⟩
    have a : W (.mix (.un r x (dull e)) p) _ := .perm (.mixL g)
    have g₁ := Route.good a g
    have b := (d p k g₁.un).un (r := r) (x := x)
    exact a.trans (b.trans (w p k (Route.good b g₁)))
  | and x e₁ e₂ i j =>
    obtain ⟨L₁,h₁,d₁⟩ := i h.and.1 f.1
    obtain ⟨L₂,h₂,d₂⟩ := j h.and.2 f.2
    obtain ⟨A,eA⟩ := Option.ne_none_iff_exists'.mp h.1.2.2.1
    obtain ⟨B,eB⟩ := Option.ne_none_iff_exists'.mp h.1.2.2.2.1
    obtain ⟨l₁,s₁⟩ := h₁.first eA
    obtain ⟨l₂,s₂⟩ := h₂.first eB
    have hL := and_lists h eA eB (h₁.perm s₁) (h₂.perm s₂)
    refine ⟨(x,.conj A B)::(l₁ ++ l₂),hL,fun p k g => ?_⟩
    refine Dies.spread (by rw [dull_concl]; exact hL) ?_ k g.mix.2 g
    clear g k p
    intro p q k k' g
    have a₀ : W (.mix (.mix (.and x (dull e₁) (dull e₂)) p) q) _ := .perm (.mixAssoc (by
      refine g.build ⟨⟨g.1.1,g.1.2.1.1,fun z => (g.1.2.2 z).imp_right fun c => ?_⟩,g.1.2.1.2.1,fun z => ?_⟩ ?_
      · simp only [MPT.concl,mixOp,Option.or_eq_none_iff] at c; exact c.1
      · have c := g.1.2.2 z; have c' := g.1.2.1.2.2 z
        simp only [MPT.concl,mixOp,Option.or_eq_none_iff] at c ⊢
        tauto
      · funext z; simp [MPT.concl,dull,mixOp,Option.or_assoc]))
    have g₀ := Route.good a₀.symm g
    have a₁ : W (.mix (.and x (dull e₁) (dull e₂)) p) _ := .perm (.ma00 g₀.mix.1)
    have g₁ := Route.good (a₁.mixL (t := q)) g₀
    have a₂ : W (.mix (.and x (.mix (dull e₁) p) (dull e₂)) q) _ := .perm (.ma01 g₁)
    have g₂ := Route.good a₂ g₁
    have b₁ := ((d₁ p k g₂.and.1).trans (wks_perm s₁ k (good_stack (by rw [dull_concl]; exact h₁)
      g₂.and.1))).andL (x := x) (t := .mix (dull e₂) q)
    have g₃ := Route.good b₁ g₂
    have b₂ := ((d₂ q k' g₂.and.2).trans (wks_perm s₂ k' (good_stack (by rw [dull_concl]; exact h₂)
      g₂.and.2))).andR (x := x) (t := wks ((0::x,A)::l₁) p)
    have g₄ := Route.good b₂ g₃
    have c := (keep .o4) g₄
    have g₅ := Route.good c g₄
    refine a₀.symm.trans (a₁.mixL.trans (a₂.trans (b₁.trans (b₂.trans (c.trans ?_)))))
    -- both stacks are pulled out of the Mix
    have hs : MGood (wks ((x,.conj A B)::(l₁ ++ l₂)) (.mix p q)) :=
      good_stack (by rw [dull_concl]; exact hL) g
    have u : MGood (wks (l₁ ++ l₂) (.mix p q)) := hs.wk
    rw [wks_append] at u
    have v₂ := wks_mixR (wks_good u)
    have v₁ := wks_mixL (l := l₁) (Route.good (wks_walk v₂ l₁) u)
    change W _ (.wk x (.conj A B) (wks (l₁ ++ l₂) (.mix p q)))
    rw [wks_append]
    exact ((wks_walk v₂ l₁).trans v₁).symm.wk

end PWS.LKStar.G12.Erase
