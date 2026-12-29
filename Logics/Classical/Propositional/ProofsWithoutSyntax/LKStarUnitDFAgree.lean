import ProofsWithoutSyntax.LKStarUnitDFExcise

/-! # Theorem A_F, cores and garbage collection for full proofs

`theoremA` (Theorem A_F): the hub of the direct drawing with dead set `S` is the
padded drawing of the excised core `ε_S`, with the original wire names. The core
`excCore` of an ordinary full proof is a full proof without weakening; `gc` adds back the
dead conclusion occurrences as weakenings. `corollaryA''` identifies the
combinatorial proof with the drawing of `gc`, and `iso_gc` gives the marked
semantics of `gc`.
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

/-! ## Theorem A_F -/

def collected (t : FPT) (f : t.Wire → ι) (S : Set Addr) : Drawing ι :=
  cut (lax t f) (Hub t.concl (lax t f) S)

variable {a : Part ι}

lemma Result.mem (l : Result t f S a) (i : t.Wire) :
    f i ∈ Hub t.concl (lax t f) S ↔ f i ∈ a.wires :=
  ⟨l.max _ (hub_allowed _ _ _) i,fun m => l.valid.subset_hub m⟩

lemma Result.pad (l : Result t f S a) (h : FGood t) (hf : Function.Injective f) :
    collected t f S = Weak.pad t.concl a.draw := by
  funext z
  by_cases m : t.concl z = none
  · simp [collected,cut,Weak.pad,m,(lax_none h.1).mpr m]
  obtain ⟨A,g,d⟩ := slot_of h.1 f m
  simp only [collected,cut,d.2,Option.map_some,keep_of_range h hf l.mem d,pad_of_some d.1]
  by_cases n : (keep a.wires g).Active
  · rw [((l.shows d).1 n).2]; rfl
  rw [l.ok.none.mpr ((l.shows d).2 n),((typed_any h hf d).keep _).inactive n]
  rfl

lemma Result.subseq (l : Result t f S a) (h : FGood t) (z : Addr) :
    a.concl z = none ∨ a.concl z = t.concl z := by
  by_cases m : t.concl z = none
  · exact .inl (l.absent _ m)
  obtain ⟨A,g,d⟩ := slot_of h.1 f m
  by_cases n : (keep a.wires g).Active
  · exact .inr (((l.shows d).1 n).1.trans d.1.symm)
  exact .inl ((l.shows d).2 n)

/-- **Theorem A_F** (garbage commutation). -/
theorem theoremA (h : FGood t) (S : Set Addr) :
    cut (Ilax t) (Hub t.concl (Ilax t) S) = Weak.pad t.concl (prune t _root_.id S).draw :=
  (prune_result h Function.injective_id S).pad h Function.injective_id

theorem survivors (h : FGood t) (S : Set Addr) :
    (prune t _root_.id S).wires = Hub t.concl (Ilax t) S := by
  ext i
  exact ((prune_result h Function.injective_id S).mem i).symm

theorem excise_spec (h : FGood t) {u : FPT} (v : excise t S = some u) :
    FProves u u.concl ∧ (∀ z, u.concl z = none ∨ u.concl z = t.concl z) ∧
    ∃ j : u.Wire ↪ t.Wire, Set.range j = Hub t.concl (Ilax t) S ∧
      cut (Ilax t) (Hub t.concl (Ilax t) S) = Weak.pad t.concl (lax u j) := by
  have l := prune_result h Function.injective_id S
  have e := survivors h S
  have w := theoremA h S
  unfold excise at v
  cases he : prune t _root_.id S with
  | zero => simp [he,Part.proof] at v
  | tree p j =>
    simp only [he,Part.proof,Option.some.injEq] at v
    subst u
    rw [he] at l e w
    exact ⟨⟨l.ok.1,rfl,l.inc h⟩,l.subseq h,⟨j,l.ok.2⟩,e,w⟩

lemma excise_zero (h : FGood t) (v : excise t S = none) :
    Hub t.concl (Ilax t) S = ∅ ∧
    cut (Ilax t) (Hub t.concl (Ilax t) S) = Weak.pad t.concl (fun _ => none) := by
  have e := survivors h S
  have w := theoremA h S
  unfold excise at v
  cases he : prune t _root_.id S with
  | zero =>
    rw [he] at e w
    exact ⟨e.symm,w⟩
  | tree => simp [he,Part.proof] at v

/-! ## Cores of ordinary proofs -/

lemma rebuild_nonempty (h : a.proof ≠ none) (r : URule) (x : Addr) (Γ : ASeq) :
    (a.rebuild r x Γ).proof ≠ none := by
  cases a with
  | zero => exact (h rfl).elim
  | tree u j =>
    cases r <;> simp only [Part.rebuild] <;> split_ifs <;>
      simp [Part.proof,Part.unary,Part.rise]

lemma join_left {b : Part ι} (h : a.proof ≠ none) : (a.join b).proof ≠ none := by
  cases a <;> cases b <;> simp_all [Part.proof,Part.join]

lemma join_right {b : Part ι} (h : b.proof ≠ none) : (a.join b).proof ≠ none := by
  cases a <;> cases b <;> simp_all [Part.proof,Part.join]

lemma pair_live {b : Part ι} (l : a.proof ≠ none) (r : b.proof ≠ none) :
    (a.pair x b).proof ≠ none := by
  cases a <;> cases b <;> simp_all [Part.proof,Part.pair]

lemma prune_nonempty (t : FPT) (o : t.Ordinary) (f : t.Wire → ι) : (prune t f ∅).proof ≠ none := by
  induction t with
  | one | ax => simp [prune,Part.proof]
  | ident x y A =>
    rw [prune,idPart]
    split
    next h =>
      let j := f ∘ ⇑(Classical.choose (eta_trace h).2.2)
      have n := Weak.prune_nonempty (eta x y A) j
      change (Part.fromWeak (Weak.prune (eta x y A) j ∅)).proof ≠ none
      generalize Weak.prune (eta x y A) j ∅ = a at n ⊢
      cases a with
      | zero => exact (n rfl).elim
      | tree u j => exact fun h => by cases h
    next => exact fun h => by cases h
  | star | mark => exact o.elim
  | wk _ _ _ ih => exact ih o f
  | un r x t ih =>
    have e : pull ∅ r x = ∅ := by ext; simp [pull]
    rw [prune,e]; exact rebuild_nonempty (ih o f) _ _ _
  | mix p q ip _ => exact join_left (ip o.1 (f ∘ Sum.inl))
  | and x p q ip iq =>
    have d (z : Addr) : force ∅ z (x ∈ (∅ : Set Addr)) = ∅ := by ext; simp [force]
    simp only [prune,d]
    split
    · exact join_left (ip o.1 _)
    split
    · exact join_right (iq o.2 _)
    exact pair_live (ip o.1 _) (iq o.2 _)

theorem ε_nonempty (o : t.Ordinary) : ε t ≠ none := prune_nonempty t o _root_.id

/-- The excised core. For an ordinary proof it is `ε t`. -/
def excCore (t : FPT) : FPT := (ε t).getD .star

theorem ε_core (o : t.Ordinary) : ε t = some (excCore t) := by
  obtain ⟨u, e⟩ := Option.ne_none_iff_exists'.mp (ε_nonempty o)
  simp [excCore, e]

theorem core_proves (h : FGood t) (o : t.Ordinary) :
    FProves (excCore t) (excCore t).concl :=
  (excise_spec h (ε_core o)).1

/-- Excision produces ordinary trees without weakening. -/
def Part.Plain : Part ι → Prop
  | .zero => True
  | .tree u _ => u.Ordinary

lemma Part.plain_rebuild {a : Part ι} (h : a.Plain) (r : URule) (x : Addr) (Γ : ASeq) :
    (a.rebuild r x Γ).Plain := by
  cases a with
  | zero => cases r <;> simp only [Part.rebuild] <;> split_ifs <;> trivial
  | tree u j =>
    cases r <;> simp only [Part.rebuild] <;> split_ifs <;>
      simp_all [Part.Plain,Part.unary,Part.rise,FPT.Ordinary,ordinary_readdress]

lemma prune_plain (t : FPT) (f : t.Wire → ι) (S : Set Addr) : (prune t f S).Plain := by
  induction t generalizing S with
  | one | ax => simp only [prune]; split <;> trivial
  | ident x y A =>
    rw [prune,idPart]
    split
    next h =>
      generalize Weak.prune _ _ _ = a
      cases a with
      | zero => trivial
      | tree u j => exact ofW_ordinary _
    next => trivial
  | star => trivial
  | mark _ _ ih | wk _ _ _ ih => exact ih f S
  | un r x t ih => exact Part.plain_rebuild (ih f _) r x t.concl
  | mix p q ip iq =>
    have a := ip (f ∘ Sum.inl) S
    have b := iq (f ∘ Sum.inr) S
    simp only [prune]
    revert a b
    generalize prune p (f ∘ Sum.inl) S = u
    generalize prune q (f ∘ Sum.inr) S = v
    intro a b
    cases u <;> cases v <;> simp_all [Part.join,Part.Plain,FPT.Ordinary]
  | and x p q ip iq =>
    simp only [prune]
    have join (u v : Part ι) (a : u.Plain) (b : v.Plain) : (u.join v).Plain := by
      cases u <;> cases v <;> simp_all [Part.join,Part.Plain,FPT.Ordinary]
    have pair (u v : Part ι) (a : u.Plain) (b : v.Plain) : (u.pair x v).Plain := by
      cases u <;> cases v <;> simp_all [Part.pair,Part.Plain,FPT.Ordinary]
    split
    · exact join _ _ (ip _ _) (iq _ _)
    split
    · exact join _ _ (ip _ _) (iq _ _)
    exact pair _ _ (ip _ _) (iq _ _)

lemma core_ordinary (o : t.Ordinary) : (excCore t).Ordinary := by
  have e := ε_core o
  have pl := prune_plain t _root_.id ∅
  unfold ε excise at e
  cases he : prune t _root_.id ∅ with
  | zero => simp [he, Part.proof] at e
  | tree u j =>
    rw [he] at e pl
    simp only [Part.proof, Option.some.injEq] at e
    rw [← e]; exact pl

/-! ## Garbage collection -/

def candidates : FPT → Finset Addr
  | .one x => {x}
  | .ax x y _ | .ident x y _ => {x,y}
  | .wk x _ t | .un _ x t => insert x (candidates t)
  | .mark _ t => candidates t
  | .star => ∅
  | .mix p q => candidates p ∪ candidates q
  | .and x p q => insert x (candidates p ∪ candidates q)

lemma covered (m : t.concl z ≠ none) : z ∈ candidates t := by
  induction t with
  | one x =>
    simp only [FPT.concl,oneOp] at m
    split_ifs at m <;> simp_all [candidates]
  | ax x y n | ident x y A =>
    simp only [FPT.concl,axOp] at m
    split_ifs at m <;> simp_all [candidates]
  | star => exact (m rfl).elim
  | mark _ _ ih => exact ih m
  | wk x A t ih =>
    simp only [FPT.concl,addRoot] at m
    split at m
    · simp [candidates, *]
    exact Finset.mem_insert_of_mem (ih m)
  | un r x t ih =>
    simp only [FPT.concl,unOp] at m
    split_ifs at m
    · simp [candidates, *]
    · contradiction
    exact Finset.mem_insert_of_mem (ih m)
  | mix p q ip iq =>
    simp only [FPT.concl,mixOp,ne_eq,Option.or_eq_none_iff,not_and_or] at m
    exact Finset.mem_union.mpr (m.imp ip iq)
  | and x p q ip iq =>
    simp only [FPT.concl,andOp] at m
    split_ifs at m
    · simp [candidates, *]
    · contradiction
    · contradiction
    simp only [ne_eq,Option.or_eq_none_iff,not_and_or] at m
    exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (m.imp ip iq))

def deadSet (t : FPT) :=
  (candidates t).filter (fun z => t.concl z ≠ none ∧ (excCore t).concl z = none)

lemma mem_dead : z ∈ deadSet t ↔ t.concl z ≠ none ∧ (excCore t).concl z = none :=
  Finset.mem_filter.trans ⟨And.right,fun h => ⟨covered h.1,h⟩⟩

def dead (t : FPT) := (deadSet t).toList.mergeSort

lemma dead_eq (c : p.concl = q.concl) (d : (excCore p).concl = (excCore q).concl) :
    dead p = dead q := by
  have e : deadSet p = deadSet q := by ext; rw [mem_dead,mem_dead,c,d]
  rw [dead,dead,e]

def put (Γ : ASeq) (z : Addr) (t : FPT) : FPT := .wk z ((Γ z).getD (.lit 0 false)) t

def restore (Γ : ASeq) : List Addr → FPT → FPT
  | [], u => u
  | z::zs, u => restore Γ zs (put Γ z u)

def restoreWire (Γ : ASeq) : (l : List Addr) → (t : FPT) → (restore Γ l t).Wire ≃ t.Wire
  | [], t => Equiv.refl t.Wire
  | z::zs,t => restoreWire Γ zs (put Γ z t)

lemma restore_ordinary (Γ : ASeq) (l : List Addr) (o : t.Ordinary) : (restore Γ l t).Ordinary := by
  induction l generalizing t with
  | nil => exact o
  | cons z l ih => exact ih (t := put Γ z t) o

lemma restore_spec (l : List Addr) (d : l.Nodup) (hw : t.WF)
    (s : ∀ z, t.concl z = none ∨ t.concl z = Γ z)
    (e : ∀ z, z ∈ l ↔ Γ z ≠ none ∧ t.concl z = none)
    (f : t.Wire → ι) :
    (restore Γ l t).WF ∧ (restore Γ l t).concl = Γ ∧
      lax (restore Γ l t) (f ∘ restoreWire Γ l t) = Weak.pad Γ (lax t f) := by
  induction l generalizing t with
  | nil =>
    have c : t.concl = Γ := by
      funext z
      rcases s z with a | a
      · have n : Γ z = none := by by_contra b; exact List.not_mem_nil ((e z).mpr ⟨b,a⟩)
        exact a.trans n.symm
      exact a
    refine ⟨hw,c,?_⟩
    change lax t f = _
    funext z
    rw [← c]
    cases h : lax t f z with
    | none => simp [Weak.pad,(lax_none hw).mp h]
    | some g =>
      have n : t.concl z ≠ none := by intro a; rw [(lax_none hw).mpr a] at h; contradiction
      simp [Weak.pad,n,h]
  | cons x l ih =>
    obtain ⟨n,d⟩ := List.nodup_cons.mp d
    obtain ⟨a,b⟩ := (e x).mp (by simp)
    obtain ⟨A,c⟩ := Option.ne_none_iff_exists'.mp a
    have w : (put Γ x t).WF := ⟨hw,b⟩
    have sub (z) : (put Γ x t).concl z = none ∨ (put Γ x t).concl z = Γ z := by
      by_cases m : z = x
      · simp [put,FPT.concl,addRoot,m,c]
      simpa [put,FPT.concl,addRoot,m] using s z
    have l' (z) : z ∈ l ↔ Γ z ≠ none ∧ (put Γ x t).concl z = none := by
      by_cases m : z = x
      · simp [put,FPT.concl,addRoot,m,n]
      simpa [put,FPT.concl,addRoot,m] using e z
    have pd : Weak.pad Γ (lax (put Γ x t) f) = Weak.pad Γ (lax t f) := by
      funext z
      by_cases m : z = x
      · subst z; simp [put,lax,addRoot,Weak.pad,(lax_none hw).mpr b]
      simp [Weak.pad,put,lax,addRoot,m]
    obtain ⟨v,j,k⟩ := ih d w sub l' f
    exact ⟨v,j,k.trans pd⟩

/-- Garbage collection: the core with the dead occurrences weakened back in. -/
def gc (t : FPT) := restore t.concl (dead t) (excCore t)

def gcWire (t : FPT) : (gc t).Wire ≃ (excCore t).Wire :=
  restoreWire t.concl (dead t) (excCore t)

lemma gc_ordinary (o : t.Ordinary) : (gc t).Ordinary := restore_ordinary _ _ (core_ordinary o)

lemma gc_spec (h : FGood t) (o : t.Ordinary) (j : (excCore t).Wire → ι) :
    FProves (gc t) t.concl ∧
      lax (gc t) (j ∘ gcWire t) = Weak.pad t.concl (lax (excCore t) j) := by
  obtain ⟨v,s,_⟩ := excise_spec h (ε_core o)
  have d : (dead t).Nodup :=
    (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)
  have ms (z) : z ∈ dead t ↔ t.concl z ≠ none ∧ (excCore t).concl z = none := by
    simp [dead,mem_dead]
  obtain ⟨w,e,m⟩ := restore_spec (dead t) d v.1 s ms j
  exact ⟨⟨w,e,h.2⟩,m⟩

theorem gc_proves (h : FGood t) (o : t.Ordinary) : FProves (gc t) t.concl := (gc_spec h o id).1

/-- **Corollary A''** for full proofs. -/
theorem corollaryA'' (h : FGood t) (o : t.Ordinary) :
    ∃ j : (gc t).Wire ↪ t.Wire, Set.range j = Hub t.concl (Ilax t) ∅ ∧
      CP t = lax (gc t) j := by
  obtain ⟨k,e,c⟩ := (excise_spec h (ε_core o)).2.2
  refine ⟨(gcWire t).toEmbedding.trans k,?_,c.trans (gc_spec h o k).2.symm⟩
  change Set.range (k ∘ gcWire t) = _
  rw [Set.range_comp,Equiv.range_eq_univ,Set.image_univ,e]

/-! ## The marked semantics of garbage collection -/

lemma forced_ordinary {t : FPT} (o : t.Ordinary) (f : t.Wire → ι) : forced t f = ∅ := by
  induction t with
  | one | ax | ident => rfl
  | star | mark => exact o.elim
  | wk _ _ _ ih | un _ _ _ ih => exact ih o f
  | and _ _ _ i j | mix _ _ i j =>
    change forced _ (f ∘ Sum.inl) ∪ forced _ (f ∘ Sum.inr) = ∅
    rw [i o.1, j o.2, Set.empty_union]

lemma pool_empty (Γ : ASeq) (N : Drawing ι) : Marked.pool Γ N ∅ = Hub Γ N ∅ := by
  ext i
  simp [Marked.pool, Hub, Marked.Eligible, Marked.Clear]

lemma sem_ordinary (o : t.Ordinary) (f : t.Wire → ι) :
    sem t f = cut (lax t f) (Hub t.concl (lax t f) ∅) := by
  unfold sem Marked.harvest
  rw [forced_ordinary o, pool_empty]

/-- Garbage collection preserves the marked semantics of an ordinary proof. -/
theorem iso_gc (h : FGood t) (o : t.Ordinary) : Iso t (gc t) := by
  obtain ⟨j, r, c⟩ := corollaryA'' h o
  refine ⟨t.Wire, _root_.id, j, Function.injective_id, j.injective, ?_⟩
  have g := gc_proves h o
  rw [sem_ordinary o, sem_ordinary (gc_ordinary o), g.2.1, ← c]
  change CP t = cut (CP t) (Hub t.concl (CP t) ∅)
  unfold CP
  rw [cut_twice]
  congr 1
  apply Set.Subset.antisymm
  · intro i m
    exact ⟨m, (allowed_cut.mpr (by rw [Set.inter_self]; exact hub_allowed _ _ _)).subset_hub m⟩
  · exact Set.inter_subset_left

end PWS.LKStar.Units.Structural.Weak.Full
end

/-! # Full excision agrees with LK*W excision

On an embedded LK*W proof `ofW w`, the excision defined directly on full proofs
computes exactly `Weak.excise w`, its core `excCore` is the embedded `Weak.core w`, and
`gc (ofW w) = ofW (Weak.gc w)`. The labels of the surviving wires do not affect
which subproof is kept.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Weak.Full

open PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm

variable {ι κ : Type}

/-- LK* proofs as full proofs. -/
def ofPT (u : PT) : FPT := ofW (strong u)

@[simp] lemma ofPT_one (x : Addr) : ofPT (.one x) = .one x := rfl
@[simp] lemma ofPT_ax (x y : Addr) (n : ℕ) : ofPT (.ax x y n) = .ax x y n := rfl
@[simp] lemma ofPT_un (r : URule) (x : Addr) (u : PT) : ofPT (.un r x u) = .un r x (ofPT u) := rfl
@[simp] lemma ofPT_and (x : Addr) (u v : PT) : ofPT (.and x u v) = .and x (ofPT u) (ofPT v) := rfl
@[simp] lemma ofPT_mix (u v : PT) : ofPT (.mix u v) = .mix (ofPT u) (ofPT v) := rfl

lemma ofPT_concl {u : PT} (h : u.WF) : (ofPT u).concl = u.concl := by
  rw [ofPT, ofW_concl ((strong_wf u).mpr h), strong_concl]

lemma ofPT_readdress (σ : Addr → Addr) (u : PT) : ofPT (u.readdress σ) = (ofPT u).readdress σ := by
  rw [ofPT, strong_readdress, ofW_readdress]; rfl

lemma bound_ofPT (u : PT) : bound (ofPT u) = Weak.bound u := by
  induction u <;> simp [bound, Weak.bound, *]

lemma promote_ofPT (u : PT) (x : Addr) (c : ℕ) : promote (ofPT u) x c = Weak.promote u x c := by
  simp [promote, Weak.promote, bound_ofPT]

section Agree

variable {A B : Part κ} {a b : Weak.Part ι}

lemma Part.proof_none {P : Part κ} (h : P.proof = none) : P = .zero := by
  cases P <;> simp_all [Part.proof]

lemma concl_agree (e : A.proof = a.proof.map ofPT) (ok : a.OK) : A.concl = a.concl := by
  cases a with
  | zero => rw [Part.proof_none e]; rfl
  | tree u j =>
    cases A with
    | zero => simp [Part.proof, Weak.Part.proof] at e
    | tree U J =>
      simp only [Part.proof, Weak.Part.proof, Option.map_some, Option.some.injEq] at e
      subst U
      exact ofPT_concl ok.1

lemma unary_agree (e : A.proof = a.proof.map ofPT) (r : URule) (x : Addr) :
    (A.unary r x).proof = (a.unary r x).proof.map ofPT := by
  cases a <;> cases A <;> simp_all [Part.proof, Weak.Part.proof, Part.unary, Weak.Part.unary]

lemma rise_agree (e : A.proof = a.proof.map ofPT) (x : Addr) (c : ℕ) :
    (A.rise x c).proof = (a.rise x c).proof.map ofPT := by
  cases a <;> cases A <;> simp_all [Part.proof, Weak.Part.proof, Part.rise, Weak.Part.rise]
  subst_vars
  rw [promote_ofPT, ofPT_readdress]

lemma join_agree (e : A.proof = a.proof.map ofPT) (d : B.proof = b.proof.map ofPT) :
    (A.join B).proof = (a.join b).proof.map ofPT := by
  cases a <;> cases A <;> cases b <;> cases B <;>
    simp_all [Part.proof, Weak.Part.proof, Part.join, Weak.Part.join]

lemma pair_agree (e : A.proof = a.proof.map ofPT) (d : B.proof = b.proof.map ofPT) (x : Addr) :
    (A.pair x B).proof = (a.pair x b).proof.map ofPT := by
  cases a <;> cases A <;> cases b <;> cases B <;>
    simp_all [Part.proof, Weak.Part.proof, Part.pair, Weak.Part.pair]

lemma rebuild_agree (e : A.proof = a.proof.map ofPT) (ok : a.OK) (r : URule) (x : Addr)
    (Γ : ASeq) : (A.rebuild r x Γ).proof = (a.rebuild r x Γ).proof.map ofPT := by
  have c := concl_agree e ok
  cases r <;> simp only [Part.rebuild, Weak.Part.rebuild, c] <;> split_ifs <;>
    first | exact e | exact unary_agree e _ _ | exact rise_agree e _ _

end Agree

/-- **Agreement of excision on LK*W proofs**, for any labellings. -/
theorem prune_ofW : ∀ {w : WPT}, WGood w → ∀ {f : w.Wire → ι}, Function.Injective f →
    ∀ (f' : (ofW w).Wire → κ) (S : Set Addr),
      (prune (ofW w) f' S).proof = (Weak.prune w f S).proof.map ofPT
  | .one x, _, f, _, f', S => by
    change (prune (.one x) f' S).proof = _
    simp only [prune, Weak.prune]
    split_ifs <;> rfl
  | .ax x y n, _, f, _, f', S => by
    simp only [ofW_ax, prune, Weak.prune]
    split_ifs <;> rfl
  | .wk x A w, h, f, hf, f', S => prune_ofW h.wk hf f' S
  | .un r x w, h, f, hf, f', S => by
    have i := prune_ofW h.un hf f' (pull S r x)
    have l := Weak.prune_result h.un hf (pull S r x)
    change ((prune (ofW w) f' (pull S r x)).rebuild r x (ofW w).concl).proof = _
    rw [ofW_concl h.un.1]
    exact rebuild_agree i l.ok r x _
  | .mix p q, h, f, hf, f', S =>
    join_agree (prune_ofW h.mix.1 (hf.comp Sum.inl_injective) (f' ∘ Sum.inl) S)
      (prune_ofW h.mix.2 (hf.comp Sum.inr_injective) (f' ∘ Sum.inr) S)
  | .and x p q, h, f, hf, f', S => by
    have hl := hf.comp (Sum.inl_injective (α := p.Wire) (β := q.Wire))
    have hr := hf.comp (Sum.inr_injective (α := p.Wire) (β := q.Wire))
    have i₁ := prune_ofW h.and.1 hl (f' ∘ Sum.inl) (force S (0::x) (x ∈ S))
    have i₂ := prune_ofW h.and.2 hr (f' ∘ Sum.inr) (force S (1::x) (x ∈ S))
    have i₃ := prune_ofW h.and.1 hl (f' ∘ Sum.inl) (force S (0::x) True)
    have i₄ := prune_ofW h.and.2 hr (f' ∘ Sum.inr) (force S (1::x) True)
    have c₁ := concl_agree i₁ (Weak.prune_result h.and.1 hl _).ok
    have c₂ := concl_agree i₂ (Weak.prune_result h.and.2 hr _).ok
    change (if (prune (ofW p) (f' ∘ Sum.inl) (force S (0::x) (x ∈ S))).concl (0::x) = none then
        (prune (ofW p) (f' ∘ Sum.inl) (force S (0::x) (x ∈ S))).join
          (prune (ofW q) (f' ∘ Sum.inr) (force S (1::x) True))
      else if (prune (ofW q) (f' ∘ Sum.inr) (force S (1::x) (x ∈ S))).concl (1::x) = none then
        (prune (ofW p) (f' ∘ Sum.inl) (force S (0::x) True)).join
          (prune (ofW q) (f' ∘ Sum.inr) (force S (1::x) (x ∈ S)))
      else (prune (ofW p) (f' ∘ Sum.inl) (force S (0::x) (x ∈ S))).pair x
          (prune (ofW q) (f' ∘ Sum.inr) (force S (1::x) (x ∈ S)))).proof = _
    simp only [Weak.prune, c₁, c₂]
    split_ifs
    · exact join_agree i₁ i₄
    · exact join_agree i₃ i₂
    · exact pair_agree i₁ i₂ x

theorem excise_ofW {w : WPT} (h : WGood w) (S : Set Addr) :
    excise (ofW w) S = (Weak.excise w S).map ofPT :=
  prune_ofW h Function.injective_id _root_.id S

theorem core_ofW {w : WPT} (h : WGood w) : excCore (ofW w) = ofPT (Weak.core w) := by
  have e := excise_ofW h ∅
  rw [← ε, ← Weak.ε, Weak.ε_core, ε_core (ofW_ordinary w)] at e
  exact Option.some.inj e

lemma ofW_restore (Γ : ASeq) (l : List Addr) (w : WPT) :
    ofW (Weak.restore Γ l w) = restore Γ l (ofW w) := by
  induction l generalizing w with
  | nil => rfl
  | cons z l ih => exact ih (Weak.put Γ z w)

/-- Garbage collection agrees with LK*W garbage collection. -/
theorem gc_ofW {w : WPT} (h : WGood w) : gc (ofW w) = ofW (Weak.gc w) := by
  have cw := ofW_concl h.1
  have cc : (excCore (ofW w)).concl = (Weak.core w).concl := by
    rw [core_ofW h]; exact ofPT_concl (Weak.core_proves h).1
  have ds : deadSet (ofW w) = Weak.deadSet w := by
    ext z
    rw [mem_dead, Weak.mem_dead, cw, cc]
  rw [gc, Weak.gc, ofW_restore, dead, Weak.dead, ds, cw, core_ofW h]
  rfl

end PWS.LKStar.Units.Structural.Weak.Full
end
