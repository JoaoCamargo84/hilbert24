import ProofsWithoutSyntax.LKStarMPads

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Marked

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm

variable {ι κ : Type}

open PWS.LKStar.Graph

variable {Γ Δ : ASeq} {N M : Drawing ι} {S : Set Addr} {K J : Set ι}
  {t p q : MPT} {x y z : Addr} {A B : Formula} {r : URule} {f : t.Wire → ι}
  {g k : Graph ι} {name : ι → ℕ}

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
