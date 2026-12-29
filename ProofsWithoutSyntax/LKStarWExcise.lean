import ProofsWithoutSyntax.LKStarWRestrict

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm

variable {ι κ : Type}

open PWS.LKStar.Graph

variable {Γ Δ : ASeq} {N M : Drawing ι} {S : Set Addr} {K J : Set ι}
  {t p q : WPT} {x y z : Addr} {A B : Formula} {r : URule} {f : t.Wire → ι}
  {g k : Graph ι} {name : ι → ℕ}

/-! ## Syntactic excision

The only tests are on addresses, formulas and conclusions of smaller
derivations. In particular, neither graphs nor a skew condition enter here.
We carry the original labels through each collapse. -/

namespace Part

variable {a b : Part ι}

def rebuild (r : URule) (x : Addr) (Γ : ASeq) (a : Part ι) : Part ι :=
  match r with
  | .or₀ B => if a.concl (0::x) = none then a else a.unary (.or₀ B) x
  | .or₁ A => if a.concl (1::x) = none then a else a.unary (.or₁ A) x
  | .or₂ =>
    if a.concl (0::x) = none then
      if a.concl (1::x) = none then a else a.unary (.or₁ ((Γ (0::x)).getD (.lit 0 false))) x
    else if a.concl (1::x) = none then a.unary (.or₀ ((Γ (1::x)).getD (.lit 0 false))) x
    else a.unary .or₂ x
  | .ctr =>
    if a.concl (2::x) = none then
      if a.concl (3::x) = none then a else a.rise x 3
    else if a.concl (3::x) = none then a.rise x 2 else a.unary .ctr x

end Part

def prune : (t : WPT) → (t.Wire → ι) → Set Addr → Part ι
  | .ax x y n, f, S =>
    if x ∈ S ∨ y ∈ S then .zero else .tree (.ax x y n) f
  | .wk _ _ t, f, S => prune t f S
  | .un r x t, f, S => (prune t f (pull S r x)).rebuild r x t.concl
  | .mix p q, f, S => (prune p (f ∘ Sum.inl) S).join (prune q (f ∘ Sum.inr) S)
  | .and x p q, f, S =>
    let a := prune p (f ∘ Sum.inl) (force S (0::x) (x ∈ S))
    let b := prune q (f ∘ Sum.inr) (force S (1::x) (x ∈ S))
    if a.concl (0::x) = none then
      a.join (prune q (f ∘ Sum.inr) (force S (1::x) True))
    else if b.concl (1::x) = none then
      (prune p (f ∘ Sum.inl) (force S (0::x) True)).join b
    else a.pair x b

def excise (t : WPT) (S : Set Addr) := (prune t id S).proof
def ε (t : WPT) := excise t ∅

namespace Part

variable {a b : Part ι}

lemma OK.none (ha : a.OK) : a.draw z = none ↔ a.concl z = none := by
  cases a with
  | zero => simp [draw,concl]
  | tree u j =>
    change Perm.direct u j z = none ↔ _
    rw [direct_eq_E ha.1]
    simp [Perm.E,annotate_eq_none,concl]

def Shows (a : Part ι) (z : Addr) (A : Formula) (g : Graph ι) : Prop :=
  (g.Active → Slot a.concl a.draw z A g) ∧ (¬g.Active → a.concl z = none)

lemma Shows.dead (h : a.Shows z A g) : a.concl z = none ↔ ¬ g.Active :=
  ⟨fun e m => (h.1 m).live e,h.2⟩

lemma Shows.transfer (h : a.Shows z A g) (c : b.concl y = a.concl z)
    (e : b.draw y = a.draw z) : b.Shows y A g :=
  ⟨fun m => ⟨c.trans (h.1 m).1,e.trans (h.1 m).2⟩,fun m => c.trans (h.2 m)⟩

lemma shows_empty (h : a.concl z = none) : a.Shows z A empty :=
  ⟨fun m => (inactive_empty m).elim, fun _ => h⟩
end Part

structure Result (t : WPT) (f : t.Wire → ι) (S : Set Addr) (a : Part ι) : Prop where
  ok : a.OK
  sub : a.wires ⊆ Set.range f
  valid : Valid t f S a.wires
  max : ∀ J, Valid t f S J → ∀ i, f i ∈ J → f i ∈ a.wires
  absent : ∀ z, t.concl z = none → a.concl z = none
  shows : Each t.concl (lax t f) fun z A g => a.Shows z A (keep a.wires g)

variable {a b : Part ι}

lemma Result.inc (l : Result t f S a) (h : WGood t) : Incomp a.concl :=
  fun z w nz nw => h.2 z w (mt (l.absent z) nz) (mt (l.absent w) nw)

lemma Result.max_active (l : Result t f S a) (h : WGood t) (hf : Function.Injective f)
    (v : Valid t f S K) (e : At t f z A g) (m : (keep K g).Active) : (keep a.wires g).Active := by
  obtain ⟨u,hu⟩ := m
  obtain ⟨w,b⟩ := keep_token.mp hu
  obtain ⟨i,hi⟩ := slot_range h hf e w
  exact ⟨u,keep_token.mpr ⟨w,hi ▸ l.max K v i (hi.symm ▸ b)⟩⟩

/-- The local effect of rebuilding a unary inference. -/
structure Edited (a b : Part ι) (r : URule) (x : Addr) (A : Formula) (g : Graph ι) : Prop where
  ok : b.OK
  wires : b.wires = a.wires
  main : b.Shows x A g
  del : ∀ z ∈ Inputs r x, b.concl z = none
  side : ∀ z, z ≠ x → z ∉ Inputs r x → b.concl z = a.concl z ∧ b.draw z = a.draw z

lemma edited_drop (h : a.OK) (n : a.concl x = none) (d : ¬g.Active)
    (m : ∀ z ∈ Inputs r x, a.concl z = none) : Edited a a r x A g :=
  ⟨h,rfl,⟨fun w => (d w).elim,fun _ => n⟩,m,fun _ _ _ => ⟨rfl,rfl⟩⟩

lemma edited_rule {s : URule} (h : a.OK) (n : a.concl x = none) (l : g.Active)
    (p : s.seq x a.concl = some A) (q : s.graph x a.draw = some g)
    (sub : ∀ z ∈ Inputs s x, z ∈ Inputs r x)
    (del : ∀ z ∈ Inputs r x, z ∉ Inputs s x → a.concl z = none) :
    Edited a (a.unary s x) r x A g := by
  cases a with
  | zero => cases s <;> simp [URule.seq,Part.concl] at p
  | tree u j =>
    change s.seq x u.concl = some A at p
    change s.graph x (Perm.direct u j) = some g at q
    refine ⟨⟨⟨h.1,by rw [p]; simp,n⟩,h.2⟩,rfl,⟨fun _ => ?_,fun d => (d l).elim⟩,?_,?_⟩
    · simp [Slot,Part.concl,Part.draw,Part.unary,PT.concl,Perm.direct,p,q]
    · intro z hz
      by_cases e : z ∈ Inputs s x
      · exact unOp_input _ _ e
      have m : z ≠ x := by
        obtain ⟨d,_,rfl⟩ := mem_inputs.mp hz
        exact cons_ne_self _ _
      exact (unOp_of_ne _ _ m e).trans (del _ hz e)
    · intro z m e
      have k : z ∉ Inputs s x := fun w => e (sub _ w)
      exact ⟨unOp_of_ne _ _ m k,unOp_of_ne _ _ m k⟩

lemma edited_rise {c : ℕ} (h : a.OK) (inc : Incomp a.concl) (s : Sole a.concl x c)
    (m : a.Shows (c::x) A g) (d : c ∈ r.digits) :
    Edited a (a.rise x c) r x A g := by
  obtain ⟨l,w,e,j,u⟩ := Part.rise_spec h inc s
  refine ⟨l,w,m.transfer e j,?_,?_⟩
  · intro z hz
    obtain ⟨i,_,rfl⟩ := mem_inputs.mp hz
    rw [(u _ (cons_ne_self _ _)).1]
    split
    · rfl
    next n => by_contra b; exact n (s.only _ b (List.suffix_cons _ _))
  · intro z n k
    have ne : z ≠ c::x := fun eq => k (mem_inputs.mpr ⟨_,d,eq⟩)
    simpa only [ite_eq_right ne] using u z n

lemma Result.sole {c : ℕ} (h : WGood (.un .ctr x t)) (l : Result t f S a)
    (n : a.concl (c::x) ≠ none)
    (d : ∀ z ∈ Inputs .ctr x, z ≠ c::x → a.concl z = none) :
    Sole a.concl x c := by
  refine ⟨n,?_⟩
  intro z nz e
  by_contra ne
  have k : z ∉ Inputs .ctr x := fun b => nz (d _ b ne)
  have m : z ≠ x := by rintro rfl; exact nz (l.absent _ h.1.2.2)
  have y : (WPT.un .ctr x t).concl z ≠ none := by
    simp only [WPT.concl,unOp_of_ne _ _ m k]
    exact mt (l.absent _) nz
  exact m (h.2 _ _ h.un_seq y e).symm

lemma edited_or0 (h : a.OK) (n : a.concl x = none)
    (l : a.Shows (0::x) A g) (B : Formula) :
    Edited a (a.rebuild (.or₀ B) x Γ) (.or₀ B) x (.disj A B) (fork false g empty) := by
  simp only [Part.rebuild]
  split
  next d => exact edited_drop h n (by simp [l.dead.mp d]) (by simp [Inputs,URule.digits,d])
  next d =>
    have u := not_not.mp (mt l.dead.mpr d)
    have s := l.1 u
    exact edited_rule h n (by simp [u]) (by simp [URule.seq,s.1]) (by simp [URule.graph,s.2])
      (fun _ => id) (fun _ a b => (b a).elim)

lemma edited_or1 (h : a.OK) (n : a.concl x = none)
    (l : a.Shows (1::x) B k) (A : Formula) :
    Edited a (a.rebuild (.or₁ A) x Γ) (.or₁ A) x (.disj A B) (fork false empty k) := by
  simp only [Part.rebuild]
  split
  next d => exact edited_drop h n (by simp [l.dead.mp d]) (by simp [Inputs,URule.digits,d])
  next d =>
    have u := not_not.mp (mt l.dead.mpr d)
    have s := l.1 u
    exact edited_rule h n (by simp [u]) (by simp [URule.seq,s.1]) (by simp [URule.graph,s.2])
      (fun _ => id) (fun _ a b => (b a).elim)

lemma edited_or2 (h : a.OK) (n : a.concl x = none) (p : Γ (0::x) = some A)
    (q : Γ (1::x) = some B) (l : a.Shows (0::x) A g) (m : a.Shows (1::x) B k)
    (hg : Typed name A g) (hk : Typed name B k) :
    Edited a (a.rebuild .or₂ x Γ) .or₂ x (.disj A B) (fork false g k) := by
  simp only [Part.rebuild,p,q,Option.getD_some]
  by_cases b : g.Active
  · have s := l.1 b
    rw [ite_eq_right s.live]
    split
    next d =>
      rw [hk.inactive (m.dead.mp d)]
      exact edited_rule h n (by simp [b]) (by simp [URule.seq,s.1]) (by simp [URule.graph,s.2])
        (by simp [Inputs,URule.digits]) (by simp [Inputs,URule.digits,d])
    next d =>
      have u := m.1 (not_not.mp (mt m.dead.mpr d))
      exact edited_rule h n (by simp [b]) (by simp [URule.seq,s.1,u.1])
        (by simp [URule.graph,s.2,u.2]) (fun _ => id) (fun _ a b => (b a).elim)
  rw [ite_eq_left (l.2 b)]
  split
  next d =>
    exact edited_drop h n (by simp [b,m.dead.mp d]) (by simp [Inputs,URule.digits,d,l.2 b])
  next d =>
    rw [hg.inactive b]
    have w := not_not.mp (mt m.dead.mpr d)
    have u := m.1 w
    exact edited_rule h n (by simp [w]) (by simp [URule.seq,u.1]) (by simp [URule.graph,u.2])
      (by simp [Inputs,URule.digits]) (by simp [Inputs,URule.digits,l.2 b])

lemma edited_ctr (h : WGood (.un .ctr x t)) (l : Result t f S a)
    (m : a.Shows (2::x) A g) (j : a.Shows (3::x) A k) (w : contractible A = true)
    (hg : Typed name A g) (hk : Typed name A k) :
    Edited a (a.rebuild .ctr x t.concl) .ctr x A (merge g k) := by
  have n := l.absent x h.1.2.2
  simp only [Part.rebuild]
  by_cases b : g.Active
  · have s := m.1 b
    rw [ite_eq_right s.live]
    split
    next d =>
      rw [hk.inactive (j.dead.mp d),show merge g empty = g by simp [merge,empty]]
      exact edited_rise l.ok (l.inc h.un) (l.sole h s.live (by simp [Inputs,URule.digits,d])) m
        (by simp [URule.digits])
    next d =>
      have u := j.1 (not_not.mp (mt j.dead.mpr d))
      exact edited_rule l.ok n (by simp [b]) (ctr_seq_eq s.1 u.1 w)
        (by simp [URule.graph,s.2,u.2]) (fun _ => id) (fun _ a b => (b a).elim)
  rw [ite_eq_left (m.2 b)]
  split
  next d =>
    exact edited_drop l.ok n (by simp [b,j.dead.mp d]) (by simp [Inputs,URule.digits,d,m.2 b])
  next d =>
    rw [hg.inactive b,show merge empty k = k by simp [merge,empty]]
    exact edited_rise l.ok (l.inc h.un) (l.sole h d (by simp [Inputs,URule.digits,m.2 b])) j
      (by simp [URule.digits])

lemma Result.edit (h : WGood (.un r x t)) (hf : Function.Injective f)
    (l : Result t f S a) (e : At (.un r x t) f x A g) :
    Edited a (a.rebuild r x t.concl) r x A (keep a.wires g) := by
  have n := l.absent _ h.1.2.2
  have ty := typed_any h.un hf
  cases r with
  | or₀ B =>
    obtain ⟨_,_,b⟩ := input_slot h f 0 (by simp [URule.digits])
    obtain ⟨rfl,rfl⟩ := e.unique (or0_slot B b)
    rw [keep_fork,keep_empty]
    exact edited_or0 l.ok n (l.shows b) _
  | or₁ A =>
    obtain ⟨_,_,b⟩ := input_slot h f 1 (by simp [URule.digits])
    obtain ⟨rfl,rfl⟩ := e.unique (or1_slot A b)
    rw [keep_fork,keep_empty]
    exact edited_or1 l.ok n (l.shows b) _
  | or₂ =>
    obtain ⟨_,_,b⟩ := input_slot h f 0 (by simp [URule.digits])
    obtain ⟨_,_,c⟩ := input_slot h f 1 (by simp [URule.digits])
    obtain ⟨rfl,rfl⟩ := e.unique (or2_slot b c)
    rw [keep_fork]
    exact edited_or2 l.ok n b.1 c.1 (l.shows b) (l.shows c) ((ty b).keep _) ((ty c).keep _)
  | ctr =>
    obtain ⟨_,_,_,b,c,w⟩ := split_ctr h f
    obtain ⟨rfl,rfl⟩ := e.unique (ctr_slot b c w)
    rw [keep_merge]
    exact edited_ctr h l (l.shows b) (l.shows c) w ((ty b).keep _) ((ty c).keep _)

lemma Result.un (h : WGood (.un r x t)) (hf : Function.Injective f)
    (l : Result t f (pull S r x) a) : Result (.un r x t) f S (a.rebuild r x t.concl) := by
  obtain ⟨A,g,e⟩ := slot_of h.1 f h.un_seq
  have u := l.edit h hf e
  refine ⟨u.ok,by rw [u.wires]; exact l.sub,?_,?_,?_,?_⟩
  · rw [u.wires]; exact (valid_un h hf).mpr l.valid
  · intro J v
    rw [u.wires]
    exact l.max J ((valid_un h hf).mp v)
  · intro z d
    have n : z ≠ x := by rintro rfl; exact h.un_seq d
    by_cases b : z ∈ Inputs r x
    · exact u.del _ b
    exact (u.side z n b).1.trans (l.absent _ (by simpa only [WPT.concl,unOp_of_ne _ _ n b] using d))
  intro z B k d
  rw [u.wires]
  by_cases n : z = x
  · subst z
    obtain ⟨rfl,rfl⟩ := d.unique e
    exact u.main
  obtain ⟨w,b⟩ := (un_side n).mp d
  exact (l.shows w).transfer (u.side z n b).1 (u.side z n b).2

lemma Result.wk (h : WGood (.wk x A t)) (l : Result t f S a) : Result (.wk x A t) f S a := by
  refine ⟨l.ok,l.sub,(valid_wk h).mpr l.valid,fun J v => l.max J ((valid_wk h).mp v),?_,?_⟩
  · intro z d
    apply l.absent
    by_cases e : z = x
    · simp [WPT.concl,addRoot,e] at d
    simpa [WPT.concl,addRoot,e] using d
  intro z B k d
  rcases (wk_slot h).mp d with ⟨rfl,rfl,rfl⟩|b
  · rw [keep_empty]; exact Part.shows_empty (l.absent _ h.1.2)
  exact l.shows b

lemma ax_slots {n : ℕ} {j : (WPT.ax x y n).Wire → ι} (h : WGood (.ax x y n)) :
    At (.ax x y n) j z A g ↔
     (z = x ∧ A = .lit n false ∧ g = point (j ()) false) ∨
     (z = y ∧ A = .lit n true ∧ g = point (j ()) true) := by
  have d : x ≠ y := h.1
  by_cases m : z = x
  · subst z; simp [At,Slot,WPT.concl,lax,axOp,d,eq_comm]
  by_cases l : z = y <;> simp [At,Slot,WPT.concl,lax,axOp,l,m,d.symm,eq_comm]

lemma active_point (i : ι) (b : Bool) : (point i b).Active := ⟨(i,b),by simp [point,support]⟩

lemma skew_lit (n : ℕ) (b : Bool) (g : Graph ι) : Skew (.lit n b) g := by
  intro u a _ c e
  have h : a = c := by cases b <;> exact @Subsingleton.elim Unit _ _ _
  subst c
  exact ((FG (.lit n b)).G.irrefl e).elim

lemma valid_ax {n : ℕ} {j : (WPT.ax x y n).Wire → ι} (h : WGood (.ax x y n)) :
    Valid (.ax x y n) j S K ↔ (j () ∈ K → ¬ (x ∈ S ∨ y ∈ S)) := by
  constructor
  · intro v m
    have e (b) : (keep K (point (j ()) b)).Active := by simp [m,active_point]
    exact not_or.mpr ⟨(v ((ax_slots h).mpr (.inl ⟨rfl,rfl,rfl⟩))).2 (e _),
      (v ((ax_slots h).mpr (.inr ⟨rfl,rfl,rfl⟩))).2 (e _)⟩
  intro v z A g d
  rcases (ax_slots h).mp d with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · refine ⟨skew_lit _ _ _,?_⟩
    by_cases m : j () ∈ K
    · exact fun _ => (not_or.mp (v m)).1
    simp [m]
  refine ⟨skew_lit _ _ _,?_⟩
  by_cases m : j () ∈ K
  · exact fun _ => (not_or.mp (v m)).2
  simp [m]

lemma result_ax {n : ℕ} {j : (WPT.ax x y n).Wire → ι} (h : WGood (.ax x y n))
    (hj : Function.Injective j) (S : Set Addr) :
    Result (.ax x y n) j S (prune (.ax x y n) j S) := by
  rw [prune]
  split
  next d =>
    refine ⟨trivial,Set.empty_subset _,(valid_ax h).mpr (by simp [Part.wires]),?_,fun _ _ => rfl,?_⟩
    · intro J v i m
      cases i
      exact ((valid_ax h).mp v m d).elim
    intro z A g e
    have l : keep (∅ : Set ι) g = empty := by simp [keep,empty]
    rw [Part.wires,l]; exact Part.shows_empty rfl
  next d =>
    refine ⟨⟨h.1,hj⟩,Set.Subset.rfl,(valid_ax h).mpr (fun _ => d),
      fun _ _ i _ => ⟨i,rfl⟩,fun _ e => e,?_⟩
    intro z A g e
    have eq : keep (Set.range j) g = g :=
      (keep_of_range (K:=Set.range j) (J:=Set.univ) h hj (fun i => iff_of_true ⟨i,rfl⟩ trivial) e).trans (keep_all _)
    have m : g.Active := by
      rcases (ax_slots h).mp e with ⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;> exact active_point _ _
    change Part.Shows _ z A (keep (Set.range j) g)
    rw [eq]
    exact ⟨fun _ => e,fun w => (w m).elim⟩
