import ProofsWithoutSyntax.LKStarUnitDFCanon

/-! # Labelled cores of full proofs

The output of syntactic excision on a full proof is either nothing or a full
proof without weakening, together with the original names of its wires. A
contraction with one surviving copy readdresses that copy (`rise`), for any
contracted formula. Compare `Weak.Part`, whose cores are LK* proofs.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Weak.Full

open PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm

variable {ι κ : Type}

open PWS.LKStar.Graph

variable {Γ Δ : ASeq} {N M : Drawing ι} {S : Set Addr} {K J : Set ι}
  {t p q : FPT} {x y z : Addr} {A B : Formula} {r : URule} {f : t.Wire → ι}
  {g k : Graph ι} {name : ι → Option ℕ}

/-- The labelled output contains only the surviving identities. -/
inductive Part (ι : Type) where
  | zero
  | tree (u : FPT) (j : u.Wire → ι)

namespace Part

variable {a b : Part ι}

def proof : Part ι → Option FPT
  | .zero => none
  | .tree u _ => some u

def concl : Part ι → ASeq
  | .zero => fun _ => none
  | .tree u _ => u.concl

def draw : Part ι → Drawing ι
  | .zero => fun _ => none
  | .tree u j => lax u j

def wires : Part ι → Set ι
  | .zero => ∅
  | .tree _ j => Set.range j

def OK : Part ι → Prop
  | .zero => True
  | .tree u j => u.WF ∧ Function.Injective j

def join : Part ι → Part ι → Part ι
  | .zero, a => a
  | a, .zero => a
  | .tree u j, .tree v l => .tree (.mix u v) (Sum.elim j l)

def pair (x : Addr) : Part ι → Part ι → Part ι
  | .tree u j, .tree v l => .tree (.and x u v) (Sum.elim j l)
  | _, _ => .zero

def unary (r : URule) (x : Addr) : Part ι → Part ι
  | .zero => .zero
  | .tree u j => .tree (.un r x u) j

def rise (x : Addr) (c : ℕ) : Part ι → Part ι
  | .zero => .zero
  | .tree u j => .tree (u.readdress (promote u x c)) (j ∘ FPT.readdressWire (promote u x c) u)

lemma rise_spec {c : ℕ} (h : a.OK) (inc : Incomp a.concl) (s : Sole a.concl x c) :
    (a.rise x c).OK ∧ (a.rise x c).wires = a.wires ∧
    (a.rise x c).concl x = a.concl (c::x) ∧ (a.rise x c).draw x = a.draw (c::x) ∧
    ∀ z, z ≠ x → (a.rise x c).concl z = (if z = c::x then none else a.concl z) ∧
      (a.rise x c).draw z = (if z = c::x then none else a.draw z) := by
  cases a with
  | zero => exact (s.main rfl).elim
  | tree u j =>
    let σ := promote u x c
    have hs := promote_children (u:=u) ⟨h.1,inc⟩ s
    have m : σ.symm x = c::x := (σ.symm_apply_eq).mpr (promote_main u x c).symm
    have dr (z : Addr) : lax (u.readdress σ) (j ∘ FPT.readdressWire σ u) z = lax u j (σ.symm z) := by
      rw [lax_readdress σ u h.1 hs]
      congr 1
      funext w
      simp
    refine ⟨⟨(wf_readdress σ u hs).mpr h.1,h.2.comp (FPT.readdressWire σ u).injective⟩,?_,
      (concl_readdress σ u hs x).trans (congrArg u.concl m),
      (dr x).trans (congrArg (lax u j) m),?_⟩
    · change Set.range (j ∘ FPT.readdressWire σ u) = Set.range j
      rw [Set.range_comp,Equiv.range_eq_univ,Set.image_univ]
    intro z n
    simp only [rise,concl,draw,concl_readdress _ _ hs]
    rw [dr]
    by_cases l : x <:+ z
    · have d : u.concl (σ.symm z) = none := by
        by_contra e
        have q := s.only _ e (stemEquiv_symm_cone _ l)
        exact n ((σ.symm.injective) (q.trans m.symm))
      have k : lax u j (σ.symm z) = none := (lax_none h.1).mpr d
      by_cases b : z = c::x
      · simp only [ite_eq_left b]; exact ⟨d,k⟩
      have e : u.concl z = none := by by_contra f; exact b (s.only _ f l)
      have w : lax u j z = none := (lax_none h.1).mpr e
      simp only [ite_eq_right b]
      exact ⟨d.trans e.symm,k.trans w.symm⟩
    have b : z ≠ c::x := by rintro rfl; exact l (List.suffix_cons _ _)
    have e : (promote u x c).symm z = z := stemEquiv_symm_of_not _ l
    simp [σ, b, e]

lemma OK.none (ha : a.OK) : a.draw z = none ↔ a.concl z = none := by
  cases a with
  | zero => simp [draw,concl]
  | tree u j => exact lax_none ha.1

end Part

lemma valid_force {D E : Prop} (a : At t f z A g)
    (v : Valid t f (force S z D) K)
    (w : (keep K g).Active → ¬ E) : Valid t f (force S z E) K := by
  intro y B k b
  by_cases n : y = z
  · subst y
    obtain ⟨rfl,rfl⟩ := b.unique a
    exact ⟨(v a).1,by simpa [force] using w⟩
  simpa [force,n] using v b

lemma valid_erase (a : At t f z A g) (v : Valid t f (force S z True) K) :
    ¬(keep K g).Active := fun m => (v a).2 m (by simp [force])

end PWS.LKStar.Units.Structural.Weak.Full
end

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Weak.Full

open PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm

variable {ι κ : Type}

open PWS.LKStar.Graph

variable {Γ Δ : ASeq} {N M : Drawing ι} {S : Set Addr} {K J : Set ι}
  {t p q : FPT} {x y z : Addr} {A B : Formula} {r : URule} {f : t.Wire → ι}
  {g k : Graph ι} {name : ι → Option ℕ}

/-! # Syntactic excision on full proofs (Theorem A_F)

`prune t f S` is Hughes's syntactic hub, defined directly on full proofs. The
only tests are on addresses, formulas and conclusions of smaller derivations.
Compound identities are pruned by recursion on their η-expansion. Contraction is rebuilt as before for every formula. Marks are
ignored and `∗` gives nothing. `prune_result` proves Theorem A_F. -/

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


/-- The only call to the weak pruner in a full proof is at an identity.
Its argument is the fixed recursively expanded identity, never a chosen
normal form of a surrounding proof. -/
def Part.fromWeak : Weak.Part ι → Part ι
  | .zero => .zero
  | .tree u f => .tree (ofW (strong u)) (f ∘ strongWire u ∘ ofWWire (strong u))

lemma Part.fromWeak_spec {a : Weak.Part ι} (h : a.OK) :
    (fromWeak a).OK ∧ (fromWeak a).wires = a.wires ∧
    (fromWeak a).concl = a.concl ∧ (fromWeak a).draw = a.draw := by
  cases a with
  | zero => exact ⟨trivial,rfl,rfl,rfl⟩
  | tree u j =>
    have w := (strong_wf u).mpr h.1
    refine ⟨⟨ofW_wf w,h.2.comp ((strongWire u).injective.comp (ofWWire _).injective)⟩,
      ?_,
      (ofW_concl w).trans (strong_concl u),?_⟩
    · change Set.range (j ∘ ((ofWWire (strong u)).trans (strongWire u))) = Set.range j
      rw [Set.range_comp,Equiv.range_eq_univ,Set.image_univ]
    exact (ofW_lax _ (j ∘ strongWire u)).trans (strong_lax _ _)

lemma eta_trace (h : FGood (.ident x y A)) :
    WGood (eta x y A) ∧ (eta x y A).concl = (FPT.ident x y A).concl ∧
    ∃ e : (eta x y A).Wire ≃ (FPT.ident x y A).Wire, ∀ (ι : Type) (f : (FPT.ident x y A).Wire → ι),
      Weak.lax (eta x y A) (f ∘ e) = lax (.ident x y A) f := by
  have a : idt x y A = .ident x y A := by
    have w : Compound A := h.1.1
    cases A with
    | lit => contradiction
    | _ => rfl
  obtain ⟨w,path⟩ := normIdt A (a.symm ▸ h)
  rw [a] at path
  have c := (ofW_concl w).symm.trans path.concl.symm
  obtain ⟨e,l⟩ := path.inv.2.2.symm
  let d := (ofWWire (eta x y A)).symm.trans e
  refine ⟨⟨w,by rw [c]; exact h.2⟩,c,d,?_⟩
  intro ι f
  rw [← ofW_lax]
  have m : (f ∘ d) ∘ ofWWire (eta x y A) = f ∘ e := by
    funext v
    change f (e ((ofWWire _).symm (ofWWire _ v))) = f (e v)
    rw [Equiv.symm_apply_apply]
  rw [m]
  exact (l ι f).symm

def idPart (x y : Addr) (A : Formula) (f : (FPT.ident x y A).Wire → ι) (S : Set Addr) : Part ι :=
  if h : FGood (.ident x y A) then
    Part.fromWeak (Weak.prune (eta x y A) (f ∘ ⇑(Classical.choose (eta_trace h).2.2)) S)
  else .tree (.ident x y A) f

def prune : (t : FPT) → (t.Wire → ι) → Set Addr → Part ι
  | .one x, f, S => if x ∈ S then .zero else .tree (.one x) f
  | .ax x y n, f, S =>
    if x ∈ S ∨ y ∈ S then .zero else .tree (.ax x y n) f
  | .ident x y A, f, S => idPart x y A f S
  | .star, _, _ => .zero
  | .mark _ t, f, S => prune t f S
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

def excise (t : FPT) (S : Set Addr) := (prune t id S).proof
def ε (t : FPT) := excise t ∅

namespace Part

variable {a b : Part ι}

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

structure Result (t : FPT) (f : t.Wire → ι) (S : Set Addr) (a : Part ι) : Prop where
  ok : a.OK
  sub : a.wires ⊆ Set.range f
  valid : Valid t f S a.wires
  max : ∀ J, Valid t f S J → ∀ i, f i ∈ J → f i ∈ a.wires
  absent : ∀ z, t.concl z = none → a.concl z = none
  shows : Each t.concl (lax t f) fun z A g => a.Shows z A (keep a.wires g)

variable {a b : Part ι}

lemma Result.inc (l : Result t f S a) (h : FGood t) : Incomp a.concl :=
  fun z w nz nw => h.2 z w (mt (l.absent z) nz) (mt (l.absent w) nw)

lemma Result.max_active (l : Result t f S a) (h : FGood t) (hf : Function.Injective f)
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
    (p : s.fseq x a.concl = some A) (q : s.graph x a.draw = some g)
    (sub : ∀ z ∈ Inputs s x, z ∈ Inputs r x)
    (del : ∀ z ∈ Inputs r x, z ∉ Inputs s x → a.concl z = none) :
    Edited a (a.unary s x) r x A g := by
  cases a with
  | zero => cases s <;> simp [URule.fseq,Part.concl] at p
  | tree u j =>
    change s.fseq x u.concl = some A at p
    change s.graph x (lax u j) = some g at q
    refine ⟨⟨⟨h.1,by rw [p]; simp,n⟩,h.2⟩,rfl,⟨fun _ => ?_,fun d => (d l).elim⟩,?_,?_⟩
    · simp [Slot,Part.concl,Part.draw,Part.unary,FPT.concl,lax,p,q]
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

lemma Result.sole {c : ℕ} (h : FGood (.un .ctr x t)) (l : Result t f S a)
    (n : a.concl (c::x) ≠ none)
    (d : ∀ z ∈ Inputs .ctr x, z ≠ c::x → a.concl z = none) :
    Sole a.concl x c := by
  refine ⟨n,?_⟩
  intro z nz e
  by_contra ne
  have k : z ∉ Inputs .ctr x := fun b => nz (d _ b ne)
  have m : z ≠ x := by rintro rfl; exact nz (l.absent _ h.1.2.2)
  have y : (FPT.un .ctr x t).concl z ≠ none := by
    simp only [FPT.concl,unOp_of_ne _ _ m k]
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
    exact edited_rule h n (by simp [u]) (by simp [URule.fseq,s.1]) (by simp [URule.graph,s.2])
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
    exact edited_rule h n (by simp [u]) (by simp [URule.fseq,s.1]) (by simp [URule.graph,s.2])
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
      exact edited_rule h n (by simp [b]) (by simp [URule.fseq,s.1]) (by simp [URule.graph,s.2])
        (by simp [Inputs,URule.digits]) (by simp [Inputs,URule.digits,d])
    next d =>
      have u := m.1 (not_not.mp (mt m.dead.mpr d))
      exact edited_rule h n (by simp [b]) (by simp [URule.fseq,s.1,u.1])
        (by simp [URule.graph,s.2,u.2]) (fun _ => id) (fun _ a b => (b a).elim)
  rw [ite_eq_left (l.2 b)]
  split
  next d =>
    exact edited_drop h n (by simp [b,m.dead.mp d]) (by simp [Inputs,URule.digits,d,l.2 b])
  next d =>
    rw [hg.inactive b]
    have w := not_not.mp (mt m.dead.mpr d)
    have u := m.1 w
    exact edited_rule h n (by simp [w]) (by simp [URule.fseq,u.1]) (by simp [URule.graph,u.2])
      (by simp [Inputs,URule.digits]) (by simp [Inputs,URule.digits,l.2 b])

lemma edited_ctr (h : FGood (.un .ctr x t)) (l : Result t f S a)
    (m : a.Shows (2::x) A g) (j : a.Shows (3::x) A k)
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
      exact edited_rule l.ok n (by simp [b]) (fctr_seq_eq s.1 u.1)
        (by simp [URule.graph,s.2,u.2]) (fun _ => id) (fun _ a b => (b a).elim)
  rw [ite_eq_left (m.2 b)]
  split
  next d =>
    exact edited_drop l.ok n (by simp [b,j.dead.mp d]) (by simp [Inputs,URule.digits,d,m.2 b])
  next d =>
    rw [hg.inactive b,show merge empty k = k by simp [merge,empty]]
    exact edited_rise l.ok (l.inc h.un) (l.sole h d (by simp [Inputs,URule.digits,m.2 b])) j
      (by simp [URule.digits])

lemma Result.edit (h : FGood (.un r x t)) (hf : Function.Injective f)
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
    obtain ⟨_,_,_,b,c⟩ := split_ctr h f
    obtain ⟨rfl,rfl⟩ := e.unique (ctr_slot b c)
    rw [keep_merge]
    exact edited_ctr h l (l.shows b) (l.shows c) ((ty b).keep _) ((ty c).keep _)

lemma Result.un (h : FGood (.un r x t)) (hf : Function.Injective f)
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
    exact (u.side z n b).1.trans (l.absent _ (by simpa only [FPT.concl,unOp_of_ne _ _ n b] using d))
  intro z B k d
  rw [u.wires]
  by_cases n : z = x
  · subst z
    obtain ⟨rfl,rfl⟩ := d.unique e
    exact u.main
  obtain ⟨w,b⟩ := (un_side n).mp d
  exact (l.shows w).transfer (u.side z n b).1 (u.side z n b).2

lemma Result.wk (h : FGood (.wk x A t)) (l : Result t f S a) : Result (.wk x A t) f S a := by
  refine ⟨l.ok,l.sub,(valid_wk h).mpr l.valid,fun J v => l.max J ((valid_wk h).mp v),?_,?_⟩
  · intro z d
    apply l.absent
    by_cases e : z = x
    · simp [FPT.concl,addRoot,e] at d
    simpa [FPT.concl,addRoot,e] using d
  intro z B k d
  rcases (wk_slot h).mp d with ⟨rfl,rfl,rfl⟩|b
  · rw [keep_empty]; exact Part.shows_empty (l.absent _ h.1.2)
  exact l.shows b

lemma ax_slots {n : ℕ} {j : (FPT.ax x y n).Wire → ι} (h : FGood (.ax x y n)) :
    At (.ax x y n) j z A g ↔
     (z = x ∧ A = .lit n false ∧ g = point (j ()) false) ∨
     (z = y ∧ A = .lit n true ∧ g = point (j ()) true) := by
  have d : x ≠ y := h.1
  by_cases m : z = x
  · subst z; simp [At,Slot,FPT.concl,lax,axOp,d,eq_comm]
  by_cases l : z = y <;> simp [At,Slot,FPT.concl,lax,axOp,l,m,d.symm,eq_comm]

lemma active_point (i : ι) (b : Bool) : (point i b).Active := ⟨(i,b),by simp [point,support]⟩

lemma skew_lit (n : ℕ) (b : Bool) (g : Graph ι) : Skew (.lit n b) g := by
  intro u a _ c e
  have h : a = c := by cases b <;> exact @Subsingleton.elim Unit _ _ _
  subst c
  exact ((FG (.lit n b)).G.irrefl e).elim

lemma valid_ax {n : ℕ} {j : (FPT.ax x y n).Wire → ι} (h : FGood (.ax x y n)) :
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

lemma result_ax {n : ℕ} {j : (FPT.ax x y n).Wire → ι} (h : FGood (.ax x y n))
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

/-! ## Compound identities, `∗` and marks -/



lemma one_slots {j : (FPT.one x).Wire → ι} :
    At (.one x) j z A g ↔ z = x ∧ A = .top ∧ g = point (j ()) false := by
  by_cases m : z = x <;> simp [At,Slot,FPT.concl,lax,oneOp,m,eq_comm]

lemma skew_top (g : Graph ι) : Skew .top g := by
  intro u a _ c e
  have h : a = c := @Subsingleton.elim Unit _ _ _
  subst c
  exact ((FG .top).G.irrefl e).elim

lemma valid_one {j : (FPT.one x).Wire → ι} :
    Valid (.one x) j S K ↔ (j () ∈ K → x ∉ S) := by
  constructor
  · intro v m
    exact (v (one_slots.mpr ⟨rfl,rfl,rfl⟩)).2 (by simp [m,active_point])
  intro v z A g d
  obtain ⟨rfl,rfl,rfl⟩ := one_slots.mp d
  refine ⟨skew_top _,?_⟩
  by_cases m : j () ∈ K
  · exact fun _ => v m
  simp [m]

lemma result_one {j : (FPT.one x).Wire → ι} (h : FGood (.one x))
    (hj : Function.Injective j) (S : Set Addr) :
    Result (.one x) j S (prune (.one x) j S) := by
  rw [prune]
  split
  next d =>
    refine ⟨trivial,Set.empty_subset _,valid_one.mpr (by simp [Part.wires]),?_,fun _ _ => rfl,?_⟩
    · intro J v i m
      cases i
      exact (valid_one.mp v m d).elim
    intro z A g e
    have l : keep (∅ : Set ι) g = empty := by simp [keep,empty]
    rw [Part.wires,l]; exact Part.shows_empty rfl
  next d =>
    refine ⟨⟨h.1,hj⟩,Set.Subset.rfl,valid_one.mpr (fun _ => d),
      fun _ _ i _ => ⟨i,rfl⟩,fun _ e => e,?_⟩
    intro z A g e
    have eq : keep (Set.range j) g = g :=
      (keep_of_range (K:=Set.range j) (J:=Set.univ) h hj (fun i => iff_of_true ⟨i,rfl⟩ trivial) e).trans (keep_all _)
    have m : g.Active := by
      obtain ⟨_,_,rfl⟩ := one_slots.mp e
      exact active_point _ _
    change Part.Shows _ z A (keep (Set.range j) g)
    rw [eq]
    exact ⟨fun _ => e,fun w => (w m).elim⟩

/-- No port test on a compound identity. Erasing a blank side
can leave every singleton on the other side in place. -/
lemma result_ident {j : (FPT.ident x y A).Wire → ι} (h : FGood (.ident x y A))
    (hj : Function.Injective j) (S : Set Addr) :
    Result (.ident x y A) j S (prune (.ident x y A) j S) := by
  rw [prune,idPart,dite_eq_left h]
  let e := Classical.choose (eta_trace h).2.2
  have c := (eta_trace h).2.1
  have b := Classical.choose_spec (eta_trace h).2.2 ι j
  let a := Weak.prune (eta x y A) (j ∘ e) S
  have d : Weak.Result (eta x y A) (j ∘ e) S a :=
    Weak.prune_result (eta_trace h).1 (hj.comp e.injective) S
  obtain ⟨o,k,r,g⟩ := Part.fromWeak_spec d.ok
  have valid (K : Set ι) : Valid (.ident x y A) j S K ↔ Weak.Valid (eta x y A) (j ∘ e) S K := by
    unfold Valid Weak.Valid
    rw [c,b]
  refine ⟨o,?_,?_,?_,?_,?_⟩
  · rw [k]
    exact d.sub.trans (Set.range_comp_subset_range _ _)
  · rw [k,valid]
    exact d.valid
  · intro J v i m
    rw [k]
    obtain ⟨w,rfl⟩ := e.surjective i
    exact d.max J ((valid J).mp v) w m
  · intro z n
    rw [r]
    exact d.absent z (c.symm ▸ n)
  intro z B t v
  have m : Weak.At (eta x y A) (j ∘ e) z B t := ⟨by rw [c]; exact v.1,by rw [b]; exact v.2⟩
  unfold Part.Shows
  rw [r,g,k]
  exact d.shows m

lemma result_star (S : Set Addr) (f : FPT.star.Wire → ι) : Result .star f S .zero := by
  refine ⟨trivial, Set.empty_subset _, ?_, fun _ _ i => i.elim, fun _ _ => rfl, ?_⟩
  · intro z B g e; simp [Slot, FPT.concl] at e
  · intro z B g e; simp [Slot, FPT.concl] at e

lemma Result.mark (l : Result t f S a) : Result (.mark x t) f S a :=
  ⟨l.ok, l.sub, l.valid, l.max, l.absent, l.shows⟩

/-! Joining labelled fragments. The disjoint images of the injections
let us check closure and maximality separately on the two premises. -/

variable {a b c : Part ι} {L R : Set Addr} {i : p.Wire ⊕ q.Wire → ι}

structure Joined (a b c : Part ι) (D : Addr → Prop) : Prop where
  ok : c.OK
  wires : c.wires = a.wires ∪ b.wires
  side : ∀ z, D z → c.concl z = (a.concl z).or (b.concl z) ∧ c.draw z = (a.draw z).or (b.draw z)

lemma sum_inj {α β : Type} {l : α → ι} {r : β → ι} (hl : Function.Injective l)
    (hr : Function.Injective r) (d : Disjoint (Set.range l) (Set.range r)) :
    Function.Injective (Sum.elim l r) := by
  rintro (x|x) (y|y) e
  · exact congrArg Sum.inl (hl e)
  · exact (Set.disjoint_left.mp d ⟨x,rfl⟩ ⟨y,e.symm⟩).elim
  · exact (Set.disjoint_left.mp d ⟨y,e.symm⟩ ⟨x,rfl⟩).elim
  exact congrArg Sum.inr (hr e)

lemma sum_range {α β : Type} (l : α → ι) (r : β → ι) :
    Set.range (Sum.elim l r) = Set.range l ∪ Set.range r := by
  ext w
  constructor
  · rintro ⟨x|x,rfl⟩
    · exact .inl ⟨_,rfl⟩
    exact .inr ⟨_,rfl⟩
  rintro (⟨x,rfl⟩|⟨x,rfl⟩)
  · exact ⟨.inl x,rfl⟩
  exact ⟨.inr x,rfl⟩

lemma joined_mix (ha : a.OK) (hb : b.OK) (d : Disj a.concl b.concl)
    (w : Disjoint a.wires b.wires) : Joined a b (a.join b) (fun _ => True) := by
  cases a with
  | zero =>
    refine ⟨hb,by simp [Part.join,Part.wires],?_⟩
    intro z _
    simp [Part.join,Part.concl,Part.draw]
  | tree u j =>
    cases b with
    | zero =>
      refine ⟨ha,by simp [Part.join,Part.wires],?_⟩
      intro z _
      simp [Part.join,Part.concl,Part.draw]
    | tree v k =>
      exact ⟨⟨⟨ha.1,hb.1,d⟩,sum_inj ha.2 hb.2 w⟩,sum_range j k,fun _ _ => ⟨rfl,rfl⟩⟩

def Remote (x z : Addr) := z ≠ x ∧ z ≠ 0::x ∧ z ≠ 1::x

lemma joined_pair (ha : a.OK) (hb : b.OK) (d : Disj a.concl b.concl)
    (w : Disjoint a.wires b.wires) (m : a.concl x = none) (n : b.concl x = none)
    (e : Slot a.concl a.draw (0::x) A g) (l : Slot b.concl b.draw (1::x) B k) :
    Joined a b (a.pair x b) (Remote x) ∧
    Slot (a.pair x b).concl (a.pair x b).draw x (.conj A B) (fork true g k) ∧
    (a.pair x b).concl (0::x) = none ∧ (a.pair x b).concl (1::x) = none := by
  cases a with
  | zero => exact (e.live rfl).elim
  | tree u j =>
    cases b with
    | zero => exact (l.live rfl).elim
    | tree v i =>
      refine ⟨⟨⟨⟨ha.1,hb.1,e.live,l.live,m,n,d⟩,sum_inj ha.2 hb.2 w⟩,
        sum_range j i,?_⟩,?_,by simp [Part.pair,Part.concl,FPT.concl],by simp [Part.pair,Part.concl,FPT.concl]⟩
      · rintro z ⟨p,q,r⟩
        exact ⟨andOp_of_ne _ _ _ p q r,andOp_of_ne _ _ _ p q r⟩
      simp only [Part.concl,Part.draw,Slot] at e l
      constructor
      · simp [Part.concl,Part.pair,FPT.concl,andSeq,andV,e.1,l.1]
      · change andOp x (andV (fork true) x (lax u j) (lax v i))
          (lax u j) (lax v i) x = some (fork true g k)
        simp [andV,e.2,l.2]

structure Twin (p q : FPT) (i : p.Wire ⊕ q.Wire → ι) (L R : Set Addr) (a b : Part ι) : Prop where
  hp : FGood p
  hq : FGood q
  inj : Function.Injective i
  d : Disj p.concl q.concl
  l : Result p (i ∘ Sum.inl) L a
  r : Result q (i ∘ Sum.inr) R b

namespace Twin

variable {D : Addr → Prop} (h : Twin p q i L R a b)
include h

lemma disj : Disj a.concl b.concl :=
  fun z => (h.d z).imp (h.l.absent z) (h.r.absent z)

lemma sep : Disjoint a.wires b.wires := by
  apply Set.disjoint_left.mpr
  intro w hw he
  obtain ⟨u,rfl⟩ := h.l.sub hw
  obtain ⟨v,e⟩ := h.r.sub he
  cases h.inj e

lemma mix : Joined a b (a.join b) (fun _ => True) := joined_mix h.l.ok h.r.ok h.disj h.sep

lemma sub (e : c.wires = a.wires ∪ b.wires) : c.wires ⊆ Set.range i := by
  rw [e]
  rintro w (m|m)
  · obtain ⟨u,rfl⟩ := h.l.sub m; exact ⟨.inl u,rfl⟩
  obtain ⟨v,rfl⟩ := h.r.sub m; exact ⟨.inr v,rfl⟩

lemma left (e : c.wires = a.wires ∪ b.wires) (u : p.Wire) :
    i (.inl u) ∈ c.wires ↔ i (.inl u) ∈ a.wires := by
  rw [e]
  refine or_iff_left ?_
  intro m
  obtain ⟨_,l⟩ := h.r.sub m
  cases h.inj l

lemma right (e : c.wires = a.wires ∪ b.wires) (v : q.Wire) :
    i (.inr v) ∈ c.wires ↔ i (.inr v) ∈ b.wires := by
  rw [e]
  refine or_iff_right ?_
  intro m
  obtain ⟨_,l⟩ := h.l.sub m
  cases h.inj l

lemma kl (e : c.wires = a.wires ∪ b.wires) (u : At p (i ∘ Sum.inl) z A g) :
    keep c.wires g = keep a.wires g :=
  keep_of_range h.hp (h.inj.comp Sum.inl_injective) (h.left e) u

lemma kr (e : c.wires = a.wires ∪ b.wires) (u : At q (i ∘ Sum.inr) z A g) :
    keep c.wires g = keep b.wires g :=
  keep_of_range h.hq (h.inj.comp Sum.inr_injective) (h.right e) u

lemma vl (e : c.wires = a.wires ∪ b.wires) : Valid p (i ∘ Sum.inl) L c.wires :=
  valid_congr h.hp (h.inj.comp Sum.inl_injective) (fun w => (h.left e w).symm) h.l.valid

lemma vr (e : c.wires = a.wires ∪ b.wires) : Valid q (i ∘ Sum.inr) R c.wires :=
  valid_congr h.hq (h.inj.comp Sum.inr_injective) (fun w => (h.right e w).symm) h.r.valid

lemma greatest (e : c.wires = a.wires ∪ b.wires) (l : Valid p (i ∘ Sum.inl) L K)
    (r : Valid q (i ∘ Sum.inr) R K) (w) : i w ∈ K → i w ∈ c.wires := by
  cases w with
  | inl u => exact fun m => (h.left e u).mpr (h.l.max K l u m)
  | inr v => exact fun m => (h.right e v).mpr (h.r.max K r v m)

lemma absent (m : Joined a b c D) (y : D z) (l : p.concl z = none) (r : q.concl z = none) :
    c.concl z = none := by
  rw [(m.side z y).1,h.l.absent _ l,h.r.absent _ r]; rfl

lemma side (m : Joined a b c D) (y : D z)
    (v : At p (i ∘ Sum.inl) z A g ∨ At q (i ∘ Sum.inr) z A g) :
    c.Shows z A (keep c.wires g) := by
  obtain ⟨d,w⟩ := m.side z y
  rcases v with e|e
  · have n := h.r.absent z ((h.d z).resolve_left e.live)
    rw [h.kl m.wires e]
    exact (h.l.shows e).transfer (by rw [d,n]; simp) (by rw [w,h.r.ok.none.mpr n]; simp)
  have n := h.l.absent z ((h.d z).resolve_right e.live)
  rw [h.kr m.wires e]
  exact (h.r.shows e).transfer (by rw [d,n]; rfl) (by rw [w,h.l.ok.none.mpr n]; rfl)

lemma finish_and (w : FGood (.and x p q)) (m : Joined a b c (Remote x))
    (e : At p (i ∘ Sum.inl) (0::x) A g) (u : At q (i ∘ Sum.inr) (1::x) B k)
    (l : c.concl (0::x) = none) (r : c.concl (1::x) = none)
    (v : Valid (.and x p q) i S c.wires)
    (d : ∀ J, Valid (.and x p q) i S J →
      Valid p (i ∘ Sum.inl) L J ∧ Valid q (i ∘ Sum.inr) R J)
    (s : c.Shows x (.conj A B) (fork true (keep a.wires g) (keep b.wires k))) :
    Result (.and x p q) i S c := by
  refine ⟨m.ok,h.sub m.wires,v,fun J n => h.greatest m.wires (d J n).1 (d J n).2,?_,?_⟩
  · intro z n
    have ne : z ≠ x := by rintro rfl; exact w.and_self n
    by_cases j : z = 0 :: x
    · subst z; exact l
    by_cases y : z = 1 :: x
    · subst z; exact r
    simp only [FPT.concl,andOp_of_ne _ _ _ ne j y,Option.or_eq_none_iff] at n
    exact h.absent m ⟨ne,j,y⟩ n.1 n.2
  intro z C o t
  by_cases n : z = x
  · subst z
    obtain ⟨rfl,rfl⟩ := t.unique (and_main (i:=i) e u)
    rw [keep_fork,h.kl m.wires e,h.kr m.wires u]
    exact s
  have t₀ : z ≠ 0::x := by rintro rfl; exact t.live (w.child_none w.and_self 0)
  have t₁ : z ≠ 1::x := by rintro rfl; exact t.live (w.child_none w.and_self 1)
  exact h.side m ⟨n,t₀,t₁⟩ (((and_side w n).mp t).imp And.left And.left)

end Twin

lemma result_mix (h : FGood (.mix p q)) (hi : Function.Injective i)
    (l : Result p (i ∘ Sum.inl) S a) (r : Result q (i ∘ Sum.inr) S b) :
    Result (.mix p q) i S (a.join b) := by
  have u : Twin p q i S S a b := ⟨h.mix.1,h.mix.2,hi,h.1.2.2,l,r⟩
  have m := u.mix
  refine ⟨m.ok,u.sub m.wires,(valid_mix h).mpr ⟨u.vl m.wires,u.vr m.wires⟩,?_,?_,?_⟩
  · intro J v
    obtain ⟨j,k⟩ := (valid_mix h).mp v
    exact u.greatest m.wires j k
  · intro z d
    simp only [FPT.concl,mixOp,Option.or_eq_none_iff] at d
    exact u.absent m trivial d.1 d.2
  intro z A g v
  exact u.side m trivial ((mix_slot h).mp v)

lemma result_and_dead (h : FGood (.and x p q)) (hi : Function.Injective i)
    (e : At p (i ∘ Sum.inl) (0::x) A g) (u : At q (i ∘ Sum.inr) (1::x) B k)
    {D E : Prop} (l : Result p (i ∘ Sum.inl) (force S (0::x) D) a)
    (r : Result q (i ∘ Sum.inr) (force S (1::x) E) b)
    (n : ¬ (keep a.wires g).Active) (y : ¬ (keep b.wires k).Active)
    (maximal : ∀ J, Valid (.and x p q) i S J →
      Valid p (i ∘ Sum.inl) (force S (0::x) D) J ∧
      Valid q (i ∘ Sum.inr) (force S (1::x) E) J) :
    Result (.and x p q) i S (a.join b) := by
  have t : Twin p q i _ _ a b := ⟨h.and.1,h.and.2,hi,h.1.2.2.2.2.2.2,l,r⟩
  have m := t.mix
  have m' : Joined a b (a.join b) (Remote x) := ⟨m.ok,m.wires,fun z _ => m.side z trivial⟩
  refine t.finish_and h m' e u ?_ ?_ ?_ maximal ?_
  · rw [(m.side _ trivial).1,(l.shows e).2 n,r.absent _ ((t.d _).resolve_left e.live)]; rfl
  · rw [(m.side _ trivial).1,(r.shows u).2 y,l.absent _ ((t.d _).resolve_right u.live)]; rfl
  · apply (valid_and h hi e u).mpr
    have dn : ¬ (keep (a.join b).wires g).Active := by rw [t.kl m.wires e]; exact n
    have dy : ¬ (keep (a.join b).wires k).Active := by rw [t.kr m.wires u]; exact y
    exact ⟨valid_force e (t.vl m.wires) (fun w => (dn w).elim),
      valid_force u (t.vr m.wires) (fun w => (dy w).elim),iff_of_false dn dy⟩
  exact ⟨fun w => (not_or.mpr ⟨n,y⟩ ((active_fork _).mp w)).elim,
    fun _ => t.absent m trivial h.1.2.2.2.2.1 h.1.2.2.2.2.2.1⟩

lemma result_and_live (h : FGood (.and x p q)) (hi : Function.Injective i)
    (e : At p (i ∘ Sum.inl) (0::x) A g) (u : At q (i ∘ Sum.inr) (1::x) B k)
    (l : Result p (i ∘ Sum.inl) (force S (0::x) (x ∈ S)) a)
    (r : Result q (i ∘ Sum.inr) (force S (1::x) (x ∈ S)) b)
    (n : (keep a.wires g).Active) (y : (keep b.wires k).Active) :
    Result (.and x p q) i S (a.pair x b) := by
  have t : Twin p q i _ _ a b := ⟨h.and.1,h.and.2,hi,h.1.2.2.2.2.2.2,l,r⟩
  obtain ⟨m,c,j,o⟩ := joined_pair l.ok r.ok t.disj t.sep
    (l.absent x h.1.2.2.2.2.1) (r.absent x h.1.2.2.2.2.2.1) ((l.shows e).1 n) ((r.shows u).1 y)
  refine t.finish_and h m e u j o ?_ ?_ ⟨fun _ => c,fun d => (d ((active_fork _).mpr (.inl n))).elim⟩
  · apply (valid_and h hi e u).mpr
    refine ⟨t.vl m.wires,t.vr m.wires,?_⟩
    rw [t.kl m.wires e,t.kr m.wires u]
    exact iff_of_true n y
  intro J v
  obtain ⟨v₁,v₂,_⟩ := (valid_and h hi e u).mp v
  exact ⟨v₁,v₂⟩

/-- Syntactic excision, proved correct for any injective common labelling. -/
theorem prune_result (h : FGood t) (hf : Function.Injective f) (S : Set Addr) :
    Result t f S (prune t f S) := by
  induction t generalizing S with
  | one x => exact result_one h hf S
  | ax x y n => exact result_ax h hf S
  | ident x y A => exact result_ident h hf S
  | star => exact result_star S f
  | mark x t ih => exact (ih h.mark hf S).mark
  | wk x A t ih => exact (ih h.wk hf S).wk h
  | un r x t ih => exact (ih h.un hf (pull S r x)).un h hf
  | mix p q ip iq =>
    exact result_mix h hf (ip h.mix.1 (hf.comp Sum.inl_injective) S)
      (iq h.mix.2 (hf.comp Sum.inr_injective) S)
  | and x p q ip iq =>
    change p.Wire ⊕ q.Wire → ι at f
    obtain ⟨_,_,e⟩ := slot_of h.and.1.1 (f ∘ Sum.inl) h.1.2.2.1
    obtain ⟨_,_,u⟩ := slot_of h.and.2.1 (f ∘ Sum.inr) h.1.2.2.2.1
    have lp := ip h.and.1 (hf.comp Sum.inl_injective)
    have rq := iq h.and.2 (hf.comp Sum.inr_injective)
    have l := lp (force S (0::x) (x ∈ S))
    have r := rq (force S (1::x) (x ∈ S))
    simp only [prune]
    split
    next m =>
      have v := rq (force S (1::x) True)
      have n := (l.shows e).dead.mp m
      refine result_and_dead h hf e u l v n (valid_erase u v.valid) ?_
      intro J d
      obtain ⟨a,b,c⟩ := (valid_and h hf e u).mp d
      exact ⟨a,valid_force u b (fun w => (n (l.max_active h.and.1
        (hf.comp Sum.inl_injective) a e (c.mpr w))).elim)⟩
    next m =>
      split
      next j =>
        have v := lp (force S (0::x) True)
        have n := (r.shows u).dead.mp j
        refine result_and_dead h hf e u v r (valid_erase e v.valid) n ?_
        intro J d
        obtain ⟨a,b,c⟩ := (valid_and h hf e u).mp d
        exact ⟨valid_force e a (fun w => (n (r.max_active h.and.2
          (hf.comp Sum.inr_injective) b u (c.mp w))).elim),b⟩
      next j =>
        exact result_and_live h hf e u l r (not_not.mp (mt (l.shows e).dead.mpr m))
          (not_not.mp (mt (r.shows u).dead.mpr j))

end PWS.LKStar.Units.Structural.Weak.Full
end
