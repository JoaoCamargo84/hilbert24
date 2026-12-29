import ProofsWithoutSyntax.LKStarUnitDMMove

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Weak.Marked

-- Contraction of constants is a local choice of calculus.
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [pol : Policy]

open PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm

variable {ι κ : Type}

open PWS.LKStar.Graph

variable {Γ Δ : ASeq} {N M : Drawing ι} {S : Set Addr} {K J : Set ι}
  {t p q : MPT} {x y z : Addr} {A B : Formula} {r : URule} {f : t.Wire → ι}
  {g k : Graph ι} {name : ι → Option ℕ}

lemma Steps.wk {b : Bool} (m : Steps b p q) : Steps b (.wk x A p) (.wk x A q) :=
  m.ctx (.wk x A .hole)
lemma Steps.un {b : Bool} (m : Steps b p q) : Steps b (.un r x p) (.un r x q) :=
  m.ctx (.un r x .hole)
lemma Steps.mark {b : Bool} (m : Steps b p q) : Steps b (.mark x p) (.mark x q) :=
  m.ctx (.mark x .hole)
lemma Steps.andL {b : Bool} (m : Steps b p q) : Steps b (.and x p t) (.and x q t) :=
  m.ctx (.andL x .hole t)
lemma Steps.andR {b : Bool} (m : Steps b p q) : Steps b (.and x t p) (.and x t q) :=
  m.ctx (.andR x t .hole)
lemma Steps.mixL {b : Bool} (m : Steps b p q) : Steps b (.mix p t) (.mix q t) :=
  m.ctx (.mixL .hole t)
lemma Steps.mixR {b : Bool} (m : Steps b p q) : Steps b (.mix t p) (.mix t q) :=
  m.ctx (.mixR t .hole)

variable {v w u : MPT} {a b : Part ι}

/-- A weakening stack, from its base to its outside. -/
inductive Pads (p : MPT) : MPT → Prop where
  | base : Pads p p
  | wk {x : Addr} {A : Formula} {t : MPT} : Pads p t → Pads p (.wk x A t)

lemma Pads.sub (a : Pads p t) (h : MGood t) (m : p.concl x ≠ none) : t.concl x = p.concl x := by
  induction a with
  | base => rfl
  | @wk z A q _ i =>
    have c := i h.wk
    have n : x ≠ z := by rintro rfl; exact m (c.symm.trans h.1.2)
    simpa [MPT.concl,addRoot,n] using c

lemma Pads.good (a : Pads p t) (h : MGood t) : MGood p := by
  induction a with
  | base => exact h
  | wk _ i => exact i h.wk

lemma Pads.expose (s : Pads p t) (h : MGood t) (n : p.concl x = none)
    (m : t.concl x ≠ none) : ∃ v, Pads p v ∧ LocalEq t (.wk x ((t.concl x).getD (lit 0 false)) v) := by
  induction s with
  | base => exact (m n).elim
  | @wk y A t d i =>
    by_cases e : x = y
    · subst y
      refine ⟨t,d,?_⟩
      simp only [MPT.concl,addRoot,ite_true,Option.getD_some]
      exact Steps.refl _
    have c : (MPT.wk y A t).concl x = t.concl x := by simp [MPT.concl,addRoot,e]
    obtain ⟨v,l,u⟩ := i h.wk (c ▸ m)
    refine ⟨.wk y A v,.wk l,?_⟩
    rw [c]
    have f := u.wk (x:=y) (A:=A)
    exact f.trans (Travel.single .ww (f.good h))

lemma Pads.unique (a : Pads p t) (b : Pads p q) (ht : MGood t) (hq : MGood q)
    (c : t.concl = q.concl) : LocalEq t q := by
  induction b generalizing t with
  | base =>
    cases a with
    | base => exact Steps.refl _
    | @wk x A v a =>
      have n : p.concl x ≠ none := by rw [← c]; simp [MPT.concl,addRoot]
      exact (n ((a.sub ht.wk n).symm.trans ht.1.2)).elim
  | @wk x A q b i =>
    have e : t.concl x = some A := by rw [c]; simp [MPT.concl,addRoot]
    have n : p.concl x = none := by
      by_contra m; exact m ((b.sub hq.wk m).symm.trans hq.1.2)
    obtain ⟨v,d,m⟩ := a.expose ht n (by simp [e])
    rw [e,Option.getD_some] at m
    have w := m.good ht
    have f : v.concl = q.concl := by
      funext z
      by_cases l : z = x
      · subst z; exact w.1.2.trans hq.1.2.symm
      simpa [MPT.concl,addRoot,l] using congrFun (m.structural.2.symm.trans c) z
    exact m.trans (i d w.wk hq.wk f).wk

/-- The proof returned by excision, with its surviving-wire labels forgotten. -/
def node (a : Part ι) : MPT :=
  match a with
  | .zero => .star
  | .tree u _ => embed (strong u)

@[simp] lemma node_concl (a : Part ι) : (node a).concl = a.concl := by
  cases a <;> simp [node,MPT.concl,Part.concl]

def Normal (t u : MPT) := ∃ v, LocalEq t v ∧ Pads u v

lemma Normal.refl (t : MPT) : Normal t t := ⟨_,Steps.refl _,.base⟩
lemma Normal.of_eq (e : LocalEq t p) : Normal t p := ⟨_,e,.base⟩
lemma Normal.pre (e : LocalEq t p) (n : Normal p q) : Normal t q := by
  obtain ⟨v,b,a⟩ := n
  exact ⟨v,e.trans b,a⟩
lemma Normal.wk (n : Normal t p) : Normal (.wk x A t) p := by
  obtain ⟨v,b,a⟩ := n
  exact ⟨_,b.wk,.wk a⟩

lemma Normal.finish (n : Normal t p) (h : MGood t) (d : Pads p q) (w : MGood q)
    (c : q.concl = t.concl) : LocalEq t q := by
  obtain ⟨v,b,a⟩ := n
  exact b.trans (a.unique d (b.good h) w (b.structural.2.symm.trans c.symm))

lemma Normal.dead (n : Normal t p) (h : MGood t) (z : p.concl x = none)
    (m : t.concl x ≠ none) :
    ∃ A v, LocalEq t (.wk x A v) ∧ Pads p v := by
  obtain ⟨v,b,a⟩ := n
  obtain ⟨w,d,e⟩ := a.expose (b.good h) z (by rw [← b.structural.2]; exact m)
  exact ⟨_,w,b.trans e,d⟩

end PWS.LKStar.Units.Structural.Weak.Marked
end

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Weak.Marked

-- Contraction of constants is a local choice of calculus.
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [pol : Policy]

open PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm

variable {ι κ : Type}

open PWS.LKStar.Graph

variable {Γ Δ : ASeq} {N M : Drawing ι} {S : Set Addr} {K J : Set ι}
  {t p q : MPT} {x y z : Addr} {A B : Formula} {r : URule} {f : t.Wire → ι}
  {g k : Graph ι} {name : ι → Option ℕ}

variable {u v w : MPT} {a b : Part ι}

/-- Move every outer weakening through a rule, stopping at its specified base. -/
lemma Pads.through (C : Context) (d : Pads p v) (h : MGood (C.plug v))
    (step : ∀ (u : MPT) (y : Addr) (B : Formula), Pads p u → MGood (C.plug (.wk y B u)) →
      Rule (C.plug (.wk y B u)) (.wk y B (C.plug u)))
    (done : MGood (C.plug p) → Normal (C.plug p) t) : Normal (C.plug v) t := by
  induction d with
  | base => exact done h
  | wk d ih =>
    have e := Travel.single (step _ _ _ d h) h
    exact Normal.pre e (ih (e.good h).wk).wk

lemma Pads.no_wk (d : Pads p v) (h : MGood (.wk y B v)) (l : p.concl x ≠ none) : y ≠ x := by
  rintro rfl
  exact l ((d.sub h.wk l).symm.trans h.1.2)

lemma normal_mix (h : MGood (.mix p q)) (s : Normal p (node a)) (d : Normal q (node b)) :
    Normal (.mix p q) (node (a.join b)) := by
  obtain ⟨v,e,l⟩ := s
  obtain ⟨w,f,r⟩ := d
  have c := (e.mixL (t:=q)).trans (f.mixR (t:=v))
  apply Normal.pre c
  apply l.through (.mixL .hole w) (c.good h) (fun _ _ _ _ _ => .wmixL)
  intro k
  apply r.through (.mixR (node a) .hole) k (fun _ _ _ _ _ => .wmixR)
  intro z
  cases a with
  | zero => exact .of_eq (Travel.single .m5L z)
  | tree u j =>
    cases b with
    | zero => exact .of_eq (Travel.single .m5R z)
    | tree => exact Normal.refl _

lemma normal_pair (h : MGood (.and x p q)) (s : Normal p (node a)) (d : Normal q (node b))
    (ha : a.concl (0::x) ≠ none) (hb : b.concl (1::x) ≠ none) :
    Normal (.and x p q) (node (a.pair x b)) := by
  obtain ⟨v,e,l⟩ := s
  obtain ⟨w,f,r⟩ := d
  have c := (e.andL (t:=q) (x:=x)).trans (f.andR (t:=v))
  apply Normal.pre c
  apply l.through (.andL x .hole w) (c.good h)
    (fun _ _ _ k u => .wandL (k.no_wk u.and.1 (by simpa using ha)))
  intro k
  apply r.through (.andR x (node a) .hole) k
    (fun _ _ _ k u => .wandR (k.no_wk u.and.2 (by simpa using hb)))
  intro _
  cases a with
  | zero => exact (ha rfl).elim
  | tree =>
    cases b with
    | zero => exact (hb rfl).elim
    | tree => exact Normal.refl _

lemma normal_both (h : MGood (.and x p q)) (s : Normal p (node a)) (d : Normal q (node b))
    (ha : a.concl (0::x) = none) (hb : b.concl (1::x) = none) :
    Normal (.and x p q) (node (a.join b)) := by
  obtain ⟨A,v,e,l⟩ := s.dead h.and.1 (by simpa using ha) h.and_facts.1
  obtain ⟨B,w,f,r⟩ := d.dead h.and.2 (by simpa using hb) h.and_facts.2.1
  have c := (e.andL (t:=q) (x:=x)).trans (f.andR (t:=.wk _ _ v))
  have u := c.trans (Travel.single .o4 (c.good h))
  exact .pre u (normal_mix (u.good h).wk ⟨_,Steps.refl _,l⟩ ⟨_,Steps.refl _,r⟩).wk

lemma normal_un (h : MGood (.un r x p)) (s : Normal p (node a))
    (ha : ∀ z ∈ Inputs r x, a.concl z ≠ none) :
    Normal (.un r x p) (node (a.unary r x)) := by
  obtain ⟨v,e,l⟩ := s
  have c := e.un (r:=r) (x:=x)
  apply Normal.pre c
  apply l.through (.un r x .hole) (c.good h)
    (fun u y B k w => .wun (fun b => k.no_wk w.un (by simpa using ha y b) rfl))
  intro w
  cases a with
  | zero =>
    have d := w.1.2.1
    cases r <;> exact (d rfl).elim
  | tree => exact Normal.refl _

lemma normal_or0 (h : MGood (.un (.or₀ B) x p)) (s : Normal p (node a)) :
    Normal (.un (.or₀ B) x p) (node (a.rebuild (.or₀ B) x p.concl)) := by
  simp only [Part.rebuild]
  split
  next n =>
    obtain ⟨A,v,e,l⟩ := s.dead h.un (by simpa using n)
      (URule.input_ne_none h.1.2.1 (by simp [URule.digits]))
    have c := e.un (r:=.or₀ B) (x:=x)
    exact .pre (c.trans (Travel.single .o3c (c.good h))) (Normal.wk ⟨_,Steps.refl _,l⟩)
  next n => exact normal_un h s (by simpa [Inputs,URule.digits])

lemma normal_or1 (h : MGood (.un (.or₁ A) x p)) (s : Normal p (node a)) :
    Normal (.un (.or₁ A) x p) (node (a.rebuild (.or₁ A) x p.concl)) := by
  simp only [Part.rebuild]
  split
  next n =>
    obtain ⟨B,v,e,l⟩ := s.dead h.un (by simpa using n)
      (URule.input_ne_none h.1.2.1 (by simp [URule.digits]))
    have c := e.un (r:=.or₁ A) (x:=x)
    exact .pre (c.trans (Travel.single .o3d (c.good h))) (Normal.wk ⟨_,Steps.refl _,l⟩)
  next n => exact normal_un h s (by simpa [Inputs,URule.digits])

lemma normal_or2 (h : MGood (.un .or₂ x p)) (s : Normal p (node a)) :
    Normal (.un .or₂ x p) (node (a.rebuild .or₂ x p.concl)) := by
  by_cases n : a.concl (0::x) = none
  · obtain ⟨A,v,e,l⟩ := s.dead h.un (by simpa using n)
      (URule.input_ne_none h.1.2.1 (by simp [URule.digits]))
    have c := e.un (r:=.or₂) (x:=x)
    have m := c.trans (Travel.single .o3a (c.good h))
    apply Normal.pre m
    have u := normal_or1 (m.good h) (a:=a) ⟨_,Steps.refl _,l⟩
    simpa [Part.rebuild,n,e.structural.2,MPT.concl,addRoot] using u
  by_cases k : a.concl (1::x) = none
  · obtain ⟨B,v,e,l⟩ := s.dead h.un (by simpa using k)
      (URule.input_ne_none h.1.2.1 (by simp [URule.digits]))
    have c := e.un (r:=.or₂) (x:=x)
    have m := c.trans (Travel.single .o3b (c.good h))
    apply Normal.pre m
    have u := normal_or0 (m.good h) (a:=a) ⟨_,Steps.refl _,l⟩
    simpa [Part.rebuild,n,k,e.structural.2,MPT.concl,addRoot] using u
  simpa [Part.rebuild,n,k] using normal_un h s (by simp [Inputs,URule.digits,n,k])

lemma embed_readdress (σ : Addr → Addr) (p : WPT) :
    embed (p.readdress σ) = (embed p).readdress σ := by
  induction p <;> simp [WPT.readdress,MPT.readdress,embed, *]

lemma bound_strong (u : PT) : bound (embed (strong u)) = Weak.bound u := by
  induction u <;> simp [bound,Weak.bound,embed,strong, *]

lemma node_rise {c : ℕ} (h : MGood (node a)) (s : Sole (node a).concl x c) :
    node (a.rise x c) = (node a).readdress (dropCopy x c) := by
  rw [readdress_drop h s]
  cases a with
  | zero => exact (s.main rfl).elim
  | tree u j =>
    simp only [Part.rise,node,strong_readdress,embed_readdress,promote,Weak.promote,bound_strong]

lemma Pads.rename (σ : Addr → Addr) (a : Pads p v) :
    Pads (p.readdress σ) (v.readdress σ) := by
  induction a with
  | base => exact .base
  | wk _ ih => exact .wk ih

lemma pads_drop {c : ℕ} (h : MGood v) (s : Sole v.concl x c) (d : Pads (node a) v) :
    Pads (node (if a.concl (c::x) = none then a else a.rise x c)) (v.readdress (dropCopy x c)) := by
  have ha := d.good h
  have root (z) (m : (node a).concl z ≠ none) : v.concl z ≠ none := (d.sub h m).symm ▸ m
  split
  next e =>
    have n : ∀ z, (node a).concl z ≠ none → ¬x <:+ z := by
      intro z m u
      rw [s.only z (root z m) u,node_concl,e] at m
      contradiction
    have e : (node a).readdress (dropCopy x c) = node a := by
      have k : ∀ y, (node a).Principals y → ∀ d, dropCopy x c (d::y) = d :: dropCopy x c y := by
        intro y u
        exact drop_children h s y (by
          have sub {p t : MPT} (d : Pads p t) (g : p.Principals y) : t.Principals y := by
            induction d with
            | base => exact g
            | wk _ ih => exact ih
          exact sub d u)
      have r := readdress_congr (τ:=id) ha.1 k (by intros; rfl) (fun z m => drop_out (n z m))
      have i (t : MPT) : t.readdress id = t := by
        induction t <;> simp [MPT.readdress, *]
      exact r.trans (i _)
    exact e ▸ d.rename (dropCopy x c)
  next e =>
    rw [node_rise ha ⟨by simpa using e,fun z m => s.only z (root z m)⟩]
    exact d.rename _

lemma normal_copy {c d : ℕ} (b : Copies d c) (h : MGood (.un .ctr x p))
    (s : Normal p (node a)) (e : a.concl (d::x) = none) :
    Normal (.un .ctr x p) (node (if a.concl (c::x) = none then a else a.rise x c)) := by
  obtain ⟨A,v,f,l⟩ := s.dead h.un (by simpa using e)
    (URule.input_ne_none h.1.2.1 (by rcases b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [URule.digits]))
  have m := f.un (r:=.ctr) (x:=x)
  have w := m.good h
  exact ⟨_,m.trans (Travel.single (.o2 b) w),pads_drop w.un.wk (only_copy b w).1 l⟩

lemma normal_ctr (h : MGood (.un .ctr x p)) (s : Normal p (node a)) :
    Normal (.un .ctr x p) (node (a.rebuild .ctr x p.concl)) := by
  by_cases n : a.concl (2::x) = none
  · simpa only [Part.rebuild,ite_eq_left n] using normal_copy (.inl ⟨rfl,rfl⟩) h s n
  by_cases k : a.concl (3::x) = none
  · simpa [Part.rebuild,n,k] using normal_copy (.inr ⟨rfl,rfl⟩) h s k
  simpa [Part.rebuild,n,k] using normal_un h s (by simp [Inputs,URule.digits,n,k])

lemma normal_rebuild (h : MGood (.un r x p)) (s : Normal p (node a)) :
    Normal (.un r x p) (node (a.rebuild r x p.concl)) := by
  cases r with
  | or₀ => exact normal_or0 h s
  | or₁ => exact normal_or1 h s
  | or₂ => exact normal_or2 h s
  | ctr => exact normal_ctr h s

end PWS.LKStar.Units.Structural.Weak.Marked
end

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Weak.Marked

-- Contraction of constants is a local choice of calculus.
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [pol : Policy]

open PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm

variable {ι κ : Type}

open PWS.LKStar.Graph

variable {Γ Δ : ASeq} {N M : Drawing ι} {S : Set Addr} {K J : Set ι}
  {t p q : MPT} {x y z : Addr} {A B : Formula} {r : URule} {f : t.Wire → ι}
  {g k : Graph ι} {name : ι → Option ℕ}

variable {l : List Addr}

lemma marks_append (a b : List Addr) (t : MPT) : marks (a ++ b) t = marks a (marks b t) := by
  induction a <;> simp [marks, *]

lemma unmarked_good (h : MGood (marks l t)) : MGood t := by
  exact ⟨((marks_wf _ _).mp h.1).1,by simpa using h.2⟩

lemma push_wk (l : List Addr) (h : MGood (marks l (.wk x A p))) :
    ∃ k, LocalEq (marks l (.wk x A p)) (.wk x A (marks k p)) ∧
      ∀ z, z ≠ x → (z ∈ k ↔ z ∈ l) := by
  induction l with
  | nil => exact ⟨[],Steps.refl _,by simp⟩
  | cons y l ih =>
    obtain ⟨k,e,m⟩ := ih h.mark
    have c := e.mark (x:=y)
    by_cases n : y = x
    · subst y
      exact ⟨k,c.trans (Travel.single .m3 (c.good h)),fun z v => by simp [v,m z v]⟩
    exact ⟨y::k,c.trans (Travel.single (.m2wk n) (c.good h)),fun z v => by simp [m z v]⟩

lemma push_un (l : List Addr) (h : MGood (marks l (.un r x p))) :
    ∃ k, LocalEq (marks l (.un r x p)) (.un r x (marks k p)) ∧
      ∀ z, z ≠ x → (z ∈ k ↔ if z ∈ Inputs r x then x ∈ l else z ∈ l) := by
  induction l with
  | nil => exact ⟨[],Steps.refl _,by simp⟩
  | cons y l ih =>
    obtain ⟨k,e,m⟩ := ih h.mark
    have c := e.mark (x:=y)
    by_cases n : y = x
    · subst y
      refine ⟨Inputs r x ++ k,by rw [marks_append]; exact c.trans (Travel.single .m2un (c.good h)),?_⟩
      intro z nx
      -- At the principal address there is no root in the premise.
      by_cases u : z ∈ Inputs r x
      · simp [u]
      simp [nx,u,m z nx]
    have w : y ∉ Inputs r x := by
      intro a
      have v := h.1.2
      rw [marks_concl] at v
      exact v (unOp_input _ _ a)
    refine ⟨y::k,c.trans (Travel.single (.m2side n) (c.good h)),?_⟩
    intro z nx; simp only [List.mem_cons,m z nx]; split <;> grind

lemma push_mix (l : List Addr) (h : MGood (marks l (.mix p q))) :
    ∃ j k, LocalEq (marks l (.mix p q)) (.mix (marks j p) (marks k q)) ∧
      (∀ z, p.concl z ≠ none → (z ∈ j ↔ z ∈ l)) ∧
      (∀ z, q.concl z ≠ none → (z ∈ k ↔ z ∈ l)) := by
  induction l with
  | nil => exact ⟨[],[],Steps.refl _,by simp⟩
  | cons y l ih =>
    obtain ⟨j,k,e,a,b⟩ := ih h.mark
    have c := e.mark (x:=y)
    have v := h.1.2
    rw [marks_concl] at v
    by_cases n : p.concl y ≠ none
    · have w := ((unmarked_good h.mark).1.2.2 y).resolve_left n
      refine ⟨y::j,k,c.trans (Travel.single (.m2mixL (by simpa using n)) (c.good h)),?_,?_⟩
      · intro z u; simp [a z u]
      intro z u; simp [b z u,show z ≠ y by rintro rfl; exact u w]
    have m : q.concl y ≠ none := by simpa [MPT.concl,mixOp,not_not.mp n] using v
    refine ⟨j,y::k,c.trans (Travel.single (.m2mixR (by simpa using m)) (c.good h)),?_,?_⟩
    · intro z u; simp [a z u,show z ≠ y by rintro rfl; exact n u]
    intro z u; simp [b z u]

lemma push_and (l : List Addr) (h : MGood (marks l (.and x p q))) :
    ∃ j k, LocalEq (marks l (.and x p q)) (.and x (marks j p) (marks k q)) ∧
      (∀ z, p.concl z ≠ none → (z ∈ j ↔ if z = 0::x then x ∈ l else z ∈ l)) ∧
      (∀ z, q.concl z ≠ none → (z ∈ k ↔ if z = 1::x then x ∈ l else z ∈ l)) := by
  induction l with
  | nil => exact ⟨[],[],Steps.refl _,by simp⟩
  | cons y l ih =>
    obtain ⟨j,k,e,a,b⟩ := ih h.mark
    have c := e.mark (x:=y)
    obtain ⟨_,_,px,qx,d,_,_⟩ := (unmarked_good h.mark).and_facts
    have v := h.1.2
    rw [marks_concl] at v
    by_cases n : y = x
    · subst y
      refine ⟨(0::x)::j,(1::x)::k,c.trans (Travel.single .m2and (c.good h)),?_,?_⟩
      · intro z u; simp only [List.mem_cons,a z u]; split <;> grind
      intro z u; simp only [List.mem_cons,b z u]; split <;> grind
    have n0 : y ≠ 0::x := by rintro rfl; exact v (andOp_zero _ _ _)
    have n1 : y ≠ 1::x := by rintro rfl; exact v (andOp_one _ _ _)
    by_cases m : p.concl y ≠ none
    · have w := (d y).resolve_left m
      refine ⟨y::j,k,c.trans (Travel.single (.m2andL (by simpa using m) n0) (c.good h)),?_,?_⟩
      · intro z u; simp only [List.mem_cons,a z u]; split <;> grind
      intro z u; simp only [List.mem_cons,b z u]; split <;> grind
    have r : q.concl y ≠ none := by
      simpa [MPT.concl,andOp,n,n0,n1,not_not.mp m] using v
    refine ⟨j,y::k,c.trans (Travel.single (.m2andR (by simpa using r) n1) (c.good h)),?_,?_⟩
    · intro z u; simp only [List.mem_cons,a z u]; split <;> grind
    intro z u; simp only [List.mem_cons,b z u]; split <;> grind

end PWS.LKStar.Units.Structural.Weak.Marked
end

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Weak.Marked

-- Contraction of constants is a local choice of calculus.
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [pol : Policy]

open PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm

variable {ι κ : Type}

open PWS.LKStar.Graph

variable {Γ Δ : ASeq} {N M : Drawing ι} {S : Set Addr} {K J : Set ι}
  {t p q : MPT} {x y z : Addr} {A B : Formula} {r : URule} {f : t.Wire → ι}
  {g k : Graph ι} {name : ι → Option ℕ}

variable {l : List Addr} {a b : Part ι} {n : ℕ}

/-- On a stack above ∗ all markers are absorbed by M2 and M3. -/
lemma absorb (s : Pads .star p) (h : MGood (.mark x p)) : LocalEq (.mark x p) p := by
  induction s with
  | base => exact (h.1.2 rfl).elim
  | @wk y A p _ ih =>
    by_cases e : x = y
    · subst y; exact Travel.single .m3 h
    have c := Travel.single (.m2wk e) h
    exact c.trans (ih (c.good h).wk).wk

lemma marked_one (h : MGood (marks l (.one x))) (m : l ≠ []) :
    Normal (marks l (.one x)) .star := by
  induction l with
  | nil => contradiction
  | cons z l ih =>
    by_cases d : l = []
    · subst l
      have w : z = x := by
        have v := h.1.2
        simp only [marks,MPT.concl,oneOp] at v
        split_ifs at v <;> grind
      subst z
      exact ⟨_,Travel.single .mTruth h,.wk .base⟩
    obtain ⟨v,e,s⟩ := ih h.mark d
    have c := e.mark (x:=z)
    exact ⟨v,c.trans (absorb s (c.good h)),s⟩

lemma marked_ax (h : MGood (marks l (.ax x y n))) (m : l ≠ []) :
    Normal (marks l (.ax x y n)) .star := by
  induction l with
  | nil => contradiction
  | cons z l ih =>
    by_cases d : l = []
    · subst l
      have w : z = x ∨ z = y := by
        have v := h.1.2
        simp only [marks,MPT.concl,axOp] at v
        split_ifs at v <;> grind
      exact ⟨_,Travel.single (.m4 w) h,.wk (.wk .base)⟩
    obtain ⟨v,e,s⟩ := ih h.mark d
    have c := e.mark (x:=z)
    exact ⟨v,c.trans (absorb s (c.good h)),s⟩

/-- The first premise has lost its operand. Expose that weakening and mark the
second premise while its complete proof is still present. -/
lemma dead_left (h : MGood (.and x p q)) (l : Normal p (node a)) (z : a.concl (0::x) = none)
    (r : MGood (.mark (1::x) q) → Normal (.mark (1::x) q) (node b))
    (w : b.concl (1::x) = none) : Normal (.and x p q) (node (a.join b)) := by
  obtain ⟨A,v,e,s⟩ := l.dead h.and.1 (by simpa using z) h.and_facts.1
  have c := e.andL (x:=x) (t:=q)
  have d := c.trans (Travel.single .m1R (c.good h))
  have t := d.good h
  exact .pre d (normal_both t ⟨_,Steps.refl _,.wk s⟩ (r t.and.2) z w)

lemma dead_right (h : MGood (.and x p q)) (r : Normal q (node b)) (w : b.concl (1::x) = none)
    (l : MGood (.mark (0::x) p) → Normal (.mark (0::x) p) (node a))
    (z : a.concl (0::x) = none) : Normal (.and x p q) (node (a.join b)) := by
  obtain ⟨B,v,e,s⟩ := r.dead h.and.2 (by simpa using w) h.and_facts.2.1
  have c := e.andR (x:=x) (t:=p)
  have d := c.trans (Travel.single .m1L (c.good h))
  have t := d.good h
  exact .pre d (normal_both t (l t.and.1) ⟨_,Steps.refl _,.wk s⟩ z w)

/-- The pruned proof cannot retain an occurrence explicitly forced out. -/
lemma absent_forced {u : WPT} {f : u.Wire → ι} (h : WGood u) (hf : Function.Injective f)
    (S : Set Addr) (x : Addr) : (prune u f (force S x True)).concl x = none := by
  have l := prune_result h hf (force S x True)
  by_cases m : u.concl x = none
  · exact l.absent x m
  obtain ⟨_,_,a⟩ := Weak.slot_of h.1 f m
  exact (l.shows a).2 (fun w => (l.valid a).2 w (by simp [force]))

/-- A list represents the forced set on live roots. Order, repetitions and the
behaviour of the predicate outside the domain are irrelevant. -/
def Covers (p : MPT) (l : List Addr) (S : Set Addr) :=
  ∀ z, p.concl z ≠ none → (z ∈ l ↔ z ∈ S)

lemma add_force {D : Prop} (h : Covers p l (force S x D)) : Covers p (x::l) (force S x True) := by
  intro z m
  have e := h z m
  by_cases n : z = x <;> simp [force,n] at e ⊢; assumption

lemma covers_un (h : MGood (.un r x p)) (c : Covers (.un r x p) l S) {k : List Addr}
    (d : ∀ z, z ≠ x → (z ∈ k ↔ if z ∈ Inputs r x then x ∈ l else z ∈ l)) :
    Covers p k (pull S r x) := by
  intro z m
  have nx : z ≠ x := by rintro rfl; exact m h.1.2.2
  rw [d z nx]
  simp only [pull,Set.mem_ofPred_eq]
  split
  · exact c x h.un_seq
  next n => exact c z (wconcl_un_ne_none_of m n h.1.2.2)

lemma covers_and (h : MGood (.and x p q)) (c : Covers (.and x p q) l S) {j k : List Addr}
    (d : ∀ z, p.concl z ≠ none → (z ∈ j ↔ if z = 0::x then x ∈ l else z ∈ l))
    (e : ∀ z, q.concl z ≠ none → (z ∈ k ↔ if z = 1::x then x ∈ l else z ∈ l)) :
    Covers p j (force S (0::x) (x ∈ S)) ∧ Covers q k (force S (1::x) (x ∈ S)) := by
  obtain ⟨a,b,px,qx,_,p1,q0⟩ := h.and_facts
  have mx : (MPT.and x p q).concl x ≠ none := by simpa [MPT.concl] using andSeq_live a b
  constructor
  · intro z m
    rw [d z m]
    simp only [force,Set.mem_ofPred_eq]
    split
    · exact c x mx
    next n =>
      apply c
      rw [and_concl_of_ne (by rintro rfl; exact m px) n (by rintro rfl; exact m p1)]
      exact or_ne_none_left m
  intro z m
  rw [e z m]
  simp only [force,Set.mem_ofPred_eq]
  split
  · exact c x mx
  next n =>
    apply c
    rw [and_concl_of_ne (by rintro rfl; exact m qx) (by rintro rfl; exact m q0) n]
    simp [m]

/-- Lemma R before prescribing an order for the final weakening stack. -/
theorem local_prune (u : WPT) (h : WGood u) (f : u.Wire → ι) (hf : Function.Injective f)
    (S : Set Addr) (l : List Addr) (w : MGood (marks l (embed u))) (c : Covers (embed u) l S) :
    Normal (marks l (embed u)) (node (prune u f S)) := by
  induction u generalizing S l with
  | one x =>
    simp only [prune]
    split
    next a =>
      apply marked_one w
      rintro rfl
      exact List.not_mem_nil ((c x (by simp [embed,MPT.concl,oneOp])).mpr a)
    next a =>
      cases l with
      | nil => exact Normal.refl _
      | cons z l =>
        have m : (embed (.one x)).concl z ≠ none := by simpa using w.1.2
        have v := (c z m).mp (by simp)
        simp only [embed,MPT.concl,oneOp] at m
        split_ifs at m <;> grind
  | ax x y n =>
    simp only [prune]
    split
    next a =>
      apply marked_ax w
      rintro rfl
      rcases a with a|a
      · exact List.not_mem_nil ((c x (by simp [embed,MPT.concl,axOp])).mpr a)
      exact List.not_mem_nil ((c y (by simp [embed,MPT.concl,axOp,show y ≠ x from Ne.symm h.1])).mpr a)
    next a =>
      cases l with
      | nil => exact Normal.refl _
      | cons z l =>
        have m : (embed (.ax x y n)).concl z ≠ none := by simpa using w.1.2
        have v := (c z m).mp (by simp)
        simp only [embed,MPT.concl,axOp] at m
        split_ifs at m <;> grind
  | wk x A p ih =>
    obtain ⟨k,e,d⟩ := push_wk (p:=embed p) (x:=x) (A:=A) l w
    apply Normal.pre e
    apply Normal.wk
    refine ih h.wk f hf S k (e.good w).wk ?_
    intro z m
    have n : z ≠ x := by rintro rfl; exact m (by simpa using h.1.2)
    exact (d z n).trans (c z (by simp only [embed,MPT.concl,addRoot,ite_eq_right n]; exact m))
  | un r x p ih =>
    obtain ⟨k,e,d⟩ := push_un (p:=embed p) (x:=x) (r:=r) l w
    have a := covers_un (p:=embed p) (r:=r) (x:=x) (unmarked_good w) c d
    have m := ih h.un f hf (pull S r x) k (e.good w).un a
    apply Normal.pre e
    simpa only [prune,marks_concl,embed_concl] using normal_rebuild (e.good w) m
  | mix p q ip iq =>
    change p.Wire ⊕ q.Wire → ι at f
    obtain ⟨j,k,e,a,b⟩ := push_mix (p:=embed p) (q:=embed q) l w
    apply Normal.pre e
    have v := e.good w
    exact normal_mix v
      (ip h.mix.1 (f ∘ Sum.inl) (hf.comp Sum.inl_injective) S j v.mix.1
        (fun z m => (a z m).trans (c z (mix_ne_none_left m))))
      (iq h.mix.2 (f ∘ Sum.inr) (hf.comp Sum.inr_injective) S k v.mix.2
        (fun z m => (b z m).trans (c z (mix_ne_none_right m))))
  | and x p q ip iq =>
    change p.Wire ⊕ q.Wire → ι at f
    obtain ⟨j,k,e,a,b⟩ := push_and (p:=embed p) (q:=embed q) (x:=x) l w
    obtain ⟨d,g⟩ := covers_and (p:=embed p) (q:=embed q) (x:=x) (unmarked_good w) c a b
    have v := e.good w
    have lp := ip h.and.1 (f ∘ Sum.inl) (hf.comp Sum.inl_injective)
    have rq := iq h.and.2 (f ∘ Sum.inr) (hf.comp Sum.inr_injective)
    apply Normal.pre e
    simp only [prune]
    split
    next m =>
      exact dead_left v (lp _ j v.and.1 d) m
        (fun t => rq _ ((1::x)::k) t (add_force g))
        (absent_forced h.and.2 (hf.comp Sum.inr_injective) S _)
    next m =>
      split
      next n =>
        exact dead_right v (rq _ k v.and.2 g) n
          (fun t => lp _ ((0::x)::j) t (add_force d))
          (absent_forced h.and.1 (hf.comp Sum.inl_injective) S _)
      next n => exact normal_pair v (lp _ j v.and.1 d) (rq _ k v.and.2 g) m n

/-- Reinsert occurrences in the same order as the weak restore, also above ∗. -/
def put (Γ : ASeq) (x : Addr) (p : MPT) : MPT := .wk x ((Γ x).getD (.lit 0 false)) p

def stack (Γ : ASeq) : List Addr → MPT → MPT
  | [], p => p
  | x::l,p => stack Γ l (put Γ x p)

lemma stack_pads (Γ : ASeq) (l : List Addr) (d : Pads p t) : Pads p (stack Γ l t) := by
  induction l generalizing t with
  | nil => exact d
  | cons x l ih => exact ih (.wk d)

lemma stack_embed (Γ : ASeq) (l : List Addr) (u : WPT) :
    stack Γ l (embed u) = embed (restore Γ l u) := by
  induction l generalizing u with
  | nil => rfl
  | cons x l ih => exact ih (Weak.put Γ x u)

lemma stack_spec (l : List Addr) (d : l.Nodup) (hw : t.WF)
    (s : ∀ z, t.concl z = none ∨ t.concl z = Γ z)
    (e : ∀ z, z ∈ l ↔ Γ z ≠ none ∧ t.concl z = none) :
    (stack Γ l t).WF ∧ (stack Γ l t).concl = Γ := by
  induction l generalizing t with
  | nil =>
    refine ⟨hw,?_⟩
    funext z
    rcases s z with a | a
    · have n : Γ z = none := by by_contra b; exact List.not_mem_nil ((e z).mpr ⟨b,a⟩)
      exact a.trans n.symm
    exact a
  | cons x l ih =>
    obtain ⟨n,d⟩ := List.nodup_cons.mp d
    obtain ⟨a,b⟩ := (e x).mp (by simp)
    obtain ⟨A,c⟩ := Option.ne_none_iff_exists'.mp a
    apply ih (t:=put Γ x t) d ⟨hw,b⟩
    · intro z
      by_cases m : z = x
      · simp [put,MPT.concl,addRoot,m,c]
      simpa [put,MPT.concl,addRoot,m] using s z
    intro z
    by_cases m : z = x
    · simp [put,MPT.concl,addRoot,m,n]
    simpa [put,MPT.concl,addRoot,m] using e z

def baseOf : Option PT → MPT
  | none => .star
  | some u => embed (strong u)

lemma node_eq (a : Part ι) : node a = baseOf a.proof := by cases a <;> rfl

/-- Lemma R with arbitrary input order, repeated marks allowed and arbitrary
output order. The second list enumerates exactly Γ⁻. -/
theorem lemmaR_order {u : WPT} (h : WGood u) (S : Set Addr) (l k : List Addr)
    (hl : ∀ z, z ∈ l ↔ z ∈ S ∧ u.concl z ≠ none)
    (d : k.Nodup) (e : ∀ z, z ∈ k ↔ u.concl z ≠ none ∧ (baseOf (excise u S)).concl z = none) :
    LocalEq (marks l (embed u)) (stack u.concl k (baseOf (excise u S))) := by
  have w : MGood (marks l (embed u)) := by
    have a := (embed_good u).mpr h
    exact ⟨(marks_wf l _).mpr ⟨a.1,fun z m => by rw [embed_concl]; exact ((hl z).mp m).2⟩,
      by rw [marks_concl]; exact a.2⟩
  have c : Covers (embed u) l S := by
    intro z m; rw [embed_concl] at m; simp [hl z,m]
  have r := local_prune u h id Function.injective_id S l w c
  have a : node (prune u id S) = baseOf (excise u S) := node_eq _
  rw [← a] at e ⊢
  have v := prune_result h Function.injective_id S
  obtain ⟨p,b,g⟩ := r
  obtain ⟨hw,hc⟩ := stack_spec k d (g.good (b.good w)).1 (by simpa using v.subseq h) e
  exact Normal.finish ⟨_,b,g⟩ w (stack_pads _ _ .base) ⟨hw,by rw [hc]; exact h.2⟩
    (by rw [hc,marks_concl,embed_concl])

def missing (u : WPT) (S : Set Addr) : List Addr :=
  ((candidates u).filter fun z => u.concl z ≠ none ∧ (baseOf (excise u S)).concl z = none).toList

theorem lemmaR {u : WPT} (h : WGood u) (S : Set Addr) :
    LocalEq (marks (select u S) (embed u))
      (stack u.concl (missing u S) (baseOf (excise u S))) := by
  refine lemmaR_order h S _ _ (mem_select u S) (Finset.nodup_toList _) ?_
  intro z
  simp only [missing,Finset.mem_toList,Finset.mem_filter]
  exact ⟨And.right,fun m => ⟨covered m.1,m⟩⟩

theorem lemmaR_some {u : WPT} {v : PT} (h : WGood u) (e : excise u S = some v) :
    LocalEq (marks (select u S) (embed u)) (embed (restore u.concl (missing u S) (strong v))) := by
  have r := lemmaR h S
  rw [e,baseOf,stack_embed] at r
  exact r

theorem lemmaR_none {u : WPT} (h : WGood u) (e : excise u S = none) :
    LocalEq (marks (select u S) (embed u)) (stack u.concl (missing u S) .star) := by
  have r := lemmaR h S
  rw [e] at r
  exact r

/-- Theorem L. No permutations or global collection steps are used. -/
theorem theoremL {u : WPT} (h : WGood u) : LocalEq (embed u) (embed (gc u)) := by
  have d : (dead u).Nodup :=
    (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)
  have e : excise u ∅ = some (core u) := ε_core u
  have s := lemmaR_order h ∅ [] (dead u) (by simp) d (by simp [e,baseOf,dead,mem_dead])
  rw [e,baseOf,stack_embed] at s
  exact s

end PWS.LKStar.Units.Structural.Weak.Marked
end

/-! # Theorem C‡ for LK with units*W

The two ordinary endpoints have the same addressed sequent. The intermediate
trees may contain ∗ and marks. Every global excision in an excision path is replaced
by the local derivation of Theorem L. The reverse direction uses the marked
semantics at each intermediate tree.
-/

noncomputable section
namespace PWS.LKStar.Units.Structural.Weak.Marked

-- Contraction of constants is a local choice of calculus.
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [pol : Policy]

open PWS.LKStar.Units.Structural.Perm

variable {p q : WPT} {Γ : ASeq}

/-! The identity-labelled form of the marked semantics. The wire types
of an ordinary proof and its embedding are related by `embWire`. -/

theorem markedCP_map {ι : Type} (t : MPT) {f : t.Wire → ι} (hf : Function.Injective f) (z : Addr) :
    (markedCP t z).map (Graph.rename f) = sem t f z :=
  (sem_comp t id hf z).symm

theorem markedCP_embed (p : WPT) (z : Addr) :
    (markedCP (embed p) z).map (Graph.rename (embWire p)) = Weak.CP p z :=
  (markedCP_map _ (embWire p).injective z).trans (congrFun (ordinaryCP p) z)

theorem markedCP_marks (hp : WGood p) (S : Set Addr) (z : Addr) :
    (markedCP (marks (select p S) (embed p)) z).map
        (Graph.rename (embWire p ∘ markWire (select p S) (embed p))) =
      cut (Weak.Ilax p) (Hub p.concl (Weak.Ilax p) S) z :=
  (markedCP_map _ ((embWire p).injective.comp (markWire _ _).injective) z).trans
    (congrFun (conclusion_marks hp S) z)

theorem markedCP_context {C : Context} {t : MPT} (h : MGood (C.plug t)) :
    markedCP (C.plug t) = (C.fill t (tidy t) id).read (C.plug t).concl :=
  lemmaG h Function.injective_id

/-- The common-name comparison is an equality after renaming the two
marked proof drawings. There is no condition on the number of erased wires. -/
theorem iso_iff_markedCP (t u : MPT) :
    Iso t u ↔ ∃ (ι : Type) (f : t.Wire → ι) (g : u.Wire → ι),
      Function.Injective f ∧ Function.Injective g ∧
      ∀ z, (markedCP t z).map (Graph.rename f) = (markedCP u z).map (Graph.rename g) := by
  constructor
  · rintro ⟨ι,f,g,h,k,e⟩
    exact ⟨ι,f,g,h,k,fun z => by rw [markedCP_map _ h,markedCP_map _ k,e]⟩
  rintro ⟨ι,f,g,h,k,e⟩
  exact ⟨ι,f,g,h,k,funext (fun z => by rw [← markedCP_map _ h,← markedCP_map _ k,e])⟩

lemma embed_rotation (m : Weak.Rotation p q) : Rotation (embed p) (embed q) := by
  cases m with
  | uu h w => exact .uu h ((embed_good _).mpr w)
  | andL h w => exact .andL h ((embed_good _).mpr w)
  | andR h w => exact .andR h ((embed_good _).mpr w)
  | mixL w => exact .mixL ((embed_good _).mpr w)
  | mixR w => exact .mixR ((embed_good _).mpr w)
  | mixComm w => exact .mixComm ((embed_good _).mpr w)
  | mixAssoc w => exact .mixAssoc ((embed_good _).mpr w)
  | ma00 w => exact .ma00 ((embed_good _).mpr w)
  | ma01 w => exact .ma01 ((embed_good _).mpr w)
  | ma10 w => exact .ma10 ((embed_good _).mpr w)
  | ma11 w => exact .ma11 ((embed_good _).mpr w)
  | aa00 h d w => exact .aa00 h (by rw [embed_concl]; exact d) ((embed_good _).mpr w)
  | aa01 h d w => exact .aa01 h (by rw [embed_concl]; exact d) ((embed_good _).mpr w)
  | aa10 h d w => exact .aa10 h (by rw [embed_concl]; exact d) ((embed_good _).mpr w)
  | aa11 h d w => exact .aa11 h (by rw [embed_concl]; exact d) ((embed_good _).mpr w)
  | ctrComm w =>
    simp only [embed,embed_readdress]
    exact .ctrComm ((embed_good _).mpr w)
  | ctrAssoc w =>
    simp only [embed,embed_readdress]
    exact .ctrAssoc ((embed_good _).mpr w)

lemma embed_move (m : Weak.Move p q) : MarkedEq (embed p) (embed q) := by
  induction m with
  | root r => exact Steps.one (.perm (embed_rotation r))
  | gc h => exact (theoremL h).promote
  | wk _ ih => exact ih.wk
  | un _ ih => exact ih.un
  | andL _ ih => exact ih.andL
  | andR _ ih => exact ih.andR
  | mixL _ ih => exact ih.mixL
  | mixR _ ih => exact ih.mixR

theorem embed_excEq (m : ExcEq p q) : MarkedEq (embed p) (embed q) := by
  induction m with
  | rel _ _ e => exact embed_move e
  | refl => exact Steps.refl _
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j

/-- Theorem C‡. Only the intermediate derivations use the marked syntax. -/
theorem theoremC (hp : WProves p Γ) (hq : WProves q Γ) :
    HubIso p q ↔ MarkedEq (embed p) (embed q) := by
  refine ⟨fun a => embed_excEq ((theoremB hp hq).mp a),fun m => ?_⟩
  exact (m.sound ((embed_good _).mpr hp.good)).ordinary hp.good hq.good

theorem excEq_iff_markedEq (hp : WProves p Γ) (hq : WProves q Γ) :
    ExcEq p q ↔ MarkedEq (embed p) (embed q) :=
  (theoremB hp hq).symm.trans (theoremC hp hq)

/-- Hughes's graph isomorphism over the fixed target of the whole sequent,
including every occurrence restored by weakening. -/
theorem annalsIso_iff_markedEq (hp : WProves p Γ) (hq : WProves q Γ) :
    (toCombinatorialProof hp).toData.Iso (toCombinatorialProof hq).toData ↔
      MarkedEq (embed p) (embed q) :=
  (annalsIso_iff_excEq hp hq).trans (excEq_iff_markedEq hp hq)

end PWS.LKStar.Units.Structural.Weak.Marked
end
