import ProofsWithoutSyntax.LKStarMixFree
import ProofsWithoutSyntax.LKStarWAnnals

/-!
# Mix-free paths with weakening

Use the original contextual moves of Theorem B, including collection in
either direction. MIXFREE.md §§3–4 give the paper proofs and the example.
-/

namespace PWS.LKStar.MixFree

open PWS.LKStar.Perm PWS.LKStar.Weak

def wMixes : WPT → ℕ
  | .ax .. => 0
  | .un _ _ p | .wk _ _ p => wMixes p
  | .and _ p q => wMixes p + wMixes q
  | .mix p q => wMixes p + wMixes q + 1

/-- The number of Mix rules after syntactic excision, before padding. -/
noncomputable def coreMixes (p : WPT) : ℕ := mixes (core p)

/-- A bound on simultaneous occurrences of Mix in each proof of a G5c path. -/
def WeakPath (Γ : ASeq) (k : ℕ) : WPT → WPT → Prop :=
  PathIn (fun p => WProves p Γ ∧ wMixes p ≤ k) Weak.Move

/-- Count each inference once, including each axiom and each weakening. -/
def nodes : WPT → ℕ
  | .ax .. => 1
  | .un _ _ p | .wk _ _ p => nodes p + 1
  | .and _ p q | .mix p q => nodes p + nodes q + 1

/-- Axiom atoms read in left-to-right premise order. -/
def word : WPT → List ℕ
  | .ax _ _ a => [a]
  | .un _ _ p | .wk _ _ p => word p
  | .and _ p q | .mix p q => word p ++ word q

variable {Γ : ASeq} {p q : WPT} {k : ℕ}

lemma wMixes_strong (u : PT) : wMixes (strong u) = mixes u := by
  induction u <;> simp [strong, wMixes, mixes, *]

lemma wMixes_restore (Γ : ASeq) (l : List Addr) (p : WPT) :
    wMixes (restore Γ l p) = wMixes p := by
  induction l generalizing p with
  | nil => rfl
  | cons x l ih => exact ih (put Γ x p)

lemma move_restore (Γ : ASeq) (l : List Addr) (e : Weak.Move p q) :
    Weak.Move (restore Γ l p) (restore Γ l q) := by
  induction l generalizing p q with
  | nil => exact e
  | cons x l ih => exact ih (Weak.Move.wk (x := x) (A := (Γ x).getD (.lit 0 false)) e)

/-- All vertices of a core path admit the very same weakening sequence. -/
lemma restore_proves (hp : WProves p Γ) {v : PT} (hv : Proves v (core p).concl) :
    WProves (restore p.concl (dead p) (strong v)) Γ := by
  have nodup : (dead p).Nodup :=
    (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)
  have sub (z) : (strong v).concl z = none ∨ (strong v).concl z = p.concl z := by
    rw [strong_concl, hv.2.1]
    exact core_sub hp.good z
  have cover (z) : z ∈ dead p ↔ p.concl z ≠ none ∧ (strong v).concl z = none := by
    simp [dead, mem_dead, hv.2.1]
  obtain ⟨wf, eq, _⟩ := restore_spec (dead p) nodup ((strong_wf _).mpr hv.1) sub cover id
  exact ⟨wf, eq.trans hp.2.1, hp.2.2⟩

theorem wMixes_gc (p : WPT) : wMixes (gc p) = coreMixes p := by
  rw [gc, wMixes_restore, wMixes_strong, coreMixes]

/-- The middle of the collection path has a constant Mix count, even if its endpoints
before collection have different counts. -/
lemma core_path (hp : WProves p Γ) (hq : WProves q Γ)
    (e : PermEq (core p) (core q)) (mc : coreMixes p ≤ k) :
    WeakPath Γ k (gc p) (gc q) := by
  have c := hq.2.1.trans hp.2.1.symm
  have a := (permEq_iff_starPath (core_proves hp.good) rfl).mp e
  rw [gc, gc, c, dead_eq c e.sound.2.1]
  refine PathIn.map a (fun v => restore p.concl (dead p) (strong v)) ?_ ?_
  · rintro v ⟨hv, mv⟩
    refine ⟨restore_proves hp hv, ?_⟩
    rw [wMixes_restore, wMixes_strong, mv]
    exact mc
  · exact fun s => move_restore _ _ (strong_move s)

theorem hubIso_iff_core_perm (hp : WProves p Γ) (hq : WProves q Γ) :
    HubIso p q ↔ PermEq (core p) (core q) := by
  refine ⟨fun e => e.core_perm hp.good hq.good (hq.2.1.trans hp.2.1.symm), fun e => ?_⟩
  have h := core_path hp hq e (le_refl _)
  apply (theoremB hp hq).mpr
  exact .trans _ _ _ (.rel _ _ (.gc hp.good))
    (.trans _ _ _ (PathIn.forget h) (.symm _ _ (.rel _ _ (.gc hq.good))))

theorem coreMixes_eq (hp : WProves p Γ) (hq : WProves q Γ) (e : HubIso p q) :
    coreMixes p = coreMixes q := by
  exact permEq_mixes ((hubIso_iff_core_perm hp hq).mp e)

/-- The endpoints and one excised core suffice to bound the whole path. -/
theorem hubIso_iff_weakPath (hp : WProves p Γ) (hq : WProves q Γ)
    (mp : wMixes p ≤ k) (mq : wMixes q ≤ k) (mc : coreMixes p ≤ k) :
    HubIso p q ↔ WeakPath Γ k p q := by
  refine ⟨fun e => ?_, fun path => (theoremB hp hq).mpr (PathIn.forget path)⟩
  have mid := core_path hp hq ((hubIso_iff_core_perm hp hq).mp e) mc
  have l : WeakPath Γ k p (gc p) :=
    PathIn.single ⟨hp, mp⟩ ⟨hp.gc, by rw [wMixes_gc]; exact mc⟩ (.gc hp.good)
  have r : WeakPath Γ k q (gc q) :=
    PathIn.single ⟨hq, mq⟩ ⟨hq.gc, by rw [wMixes_gc, ← coreMixes_eq hp hq e]; exact mc⟩ (.gc hq.good)
  exact PathIn.trans l (PathIn.trans mid (PathIn.symm r))

/-- Mix-free G5c on the classes with Mix-free core, over the full target. -/
theorem annalsIso_iff_weakPath (hp : WProves p Γ) (hq : WProves q Γ)
    (mp : wMixes p = 0) (mq : wMixes q = 0) (mc : coreMixes p = 0) :
    (Weak.toCombinatorialProof hp).toData.Iso (Weak.toCombinatorialProof hq).toData ↔
      WeakPath Γ 0 p q := by
  exact (annalsIso_iff_hubIso hp hq).trans (hubIso_iff_weakPath hp hq mp.le mq.le mc.le)

/-! ## A lower bound on the input size for a surviving Mix -/

section Pruning

variable {ι α : Type}

/-- Read a statistic on the returned tree, with a separate value for total deletion. -/
private def readTree (nil : α) (f : PT → α) (b : Weak.Part ι) :=
  (b.proof.map f).getD nil

private lemma read_core (nil : α) (f : PT → α) (p : WPT) :
    readTree nil f (prune p id ∅) = f (core p) := by
  change ((ε p).map f).getD nil = _
  rw [ε_core]
  rfl

/-- Rebuilding can skip a rule, retain a unary rule or promote a surviving copy. -/
private lemma read_rebuild (nil : α) (f : PT → α)
    (un : ∀ r x t, f (.un r x t) = f t) (ren : ∀ σ t, f (PT.readdress σ t) = f t)
    (b : Weak.Part ι) (r : URule) (x : Addr) (Δ : ASeq) :
    readTree nil f (b.rebuild r x Δ) = readTree nil f b := by
  have u (s : URule) : readTree nil f (b.unary s x) = readTree nil f b := by
    cases b <;> simp [readTree, Weak.Part.unary, Weak.Part.proof, un]
  have v (i : ℕ) : readTree nil f (b.rise x i) = readTree nil f b := by
    cases b <;> simp [readTree, Weak.Part.rise, Weak.Part.proof, ren]
  cases r <;> simp only [Weak.Part.rebuild] <;> split_ifs <;> first | rfl | apply u | apply v

private lemma nodes_pos (p : WPT) : 0 < nodes p := by
  cases p <;> simp [nodes]

private lemma one_node {x : Addr} (z : p.concl x ≠ none) (small : nodes p < 2)
    (f : p.Wire → ι) (S : Set Addr)
    (gone : (prune p f S).concl x = none ∨ x ∈ S) : prune p f S = .zero := by
  cases p with
  | ax i j a =>
    simp only [prune] at gone ⊢
    split
    · rfl
    next h =>
      simp only [h, ite_false] at gone
      rcases gone with g | g
      · exact (z g).elim
      · have xi : x ≠ i := fun e => h (.inl (e ▸ g))
        have xj : x ≠ j := fun e => h (.inr (e ▸ g))
        simp [WPT.concl, axOp, xi, xj] at z
  | wk _ _ t | un _ _ t =>
    have := nodes_pos t
    simp only [nodes] at small
    omega
  | mix l r | and _ l r =>
    have := nodes_pos l
    simp only [nodes] at small
    omega

private abbrev partMix (b : Weak.Part ι) := readTree 0 mixes b

private lemma small_join {x y : Addr} {f : p.Wire → ι} {g : q.Wire → ι} {S T : Set Addr}
    (xp : p.concl x ≠ none) (yq : q.concl y ≠ none) (size : nodes p + nodes q + 1 < 5)
    (left : partMix (prune p f S) = 0) (right : partMix (prune q g T) = 0)
    (lp : (prune p f S).concl x = none ∨ x ∈ S)
    (rq : (prune q g T).concl y = none ∨ y ∈ T) :
    partMix ((prune p f S).join (prune q g T)) = 0 := by
  by_cases small : nodes p < 2
  · rw [one_node xp small f S lp]
    exact right
  rw [one_node yq (by omega) g T rq]
  have h (a : Weak.Part ι) : a.join .zero = a := by cases a <;> rfl
  rw [h]
  exact left

private lemma small_pair (a b : Weak.Part ι) (x : Addr)
    (ha : partMix a = 0) (hb : partMix b = 0) : partMix (a.pair x b) = 0 := by
  cases a <;> cases b <;> try rfl
  change mixes _ + mixes _ = 0
  exact Nat.add_eq_zero_iff.mpr ⟨ha, hb⟩

/-- At a dead conjunction a one-node premise has no remainder once its input dies.
This also applies to the opposite premise when excision runs it again. -/
private lemma small_prune (p : WPT) (hw : p.WF) (m : wMixes p = 0) (size : nodes p < 5)
    (f : p.Wire → ι) (S : Set Addr) : partMix (prune p f S) = 0 := by
  induction p generalizing S with
  | ax =>
    rw [prune]
    split <;> rfl
  | wk _ _ t ih =>
    simp only [nodes] at size
    exact ih hw.1 m (by omega) f S
  | un r x t ih =>
    simp only [nodes] at size
    rw [prune]
    unfold partMix
    rw [read_rebuild 0 mixes (fun _ _ _ => rfl) mixes_readdress]
    exact ih hw.1 m (by omega) f _
  | mix => simp [wMixes] at m
  | and x l r il ir =>
    simp only [nodes] at size
    simp only [wMixes, Nat.add_eq_zero_iff] at m
    obtain ⟨hl, hr, xl, yr, _⟩ := hw
    have L := il hl m.1 (by omega) (f ∘ Sum.inl)
    have R := ir hr m.2 (by omega) (f ∘ Sum.inr)
    simp only [prune]
    split
    next dead =>
      exact small_join xl yr size (L _) (R _) (.inl dead) (.inr (by simp [force]))
    split
    next dead =>
      exact small_join xl yr size (L _) (R _) (.inr (by simp [force])) (.inl dead)
    exact small_pair _ _ x (L _) (R _)

end Pruning

theorem small_core (hp : WProves p Γ) (mp : wMixes p = 0) (size : nodes p < 5) :
    coreMixes p = 0 := by
  rw [coreMixes, ← read_core 0 mixes p]
  exact small_prune p hp.1 mp size id ∅

/-- Minimality in each endpoint, with no bound on any intermediate proof size. -/
theorem obstruction_size (hp : WProves p Γ) (hq : WProves q Γ)
    (mp : wMixes p = 0) (mq : wMixes q = 0)
    (e : HubIso p q) (sep : ¬ WeakPath Γ 0 p q) :
    5 ≤ nodes p ∧ 5 ≤ nodes q := by
  have pos : ¬ coreMixes p ≤ 0 :=
    fun h => sep ((hubIso_iff_weakPath hp hq mp.le mq.le h).mp e)
  have c := coreMixes_eq hp hq e
  exact ⟨le_of_not_gt fun s => pos (small_core hp mp s).le,
    le_of_not_gt fun s => pos (c.trans (small_core hq mq s)).le⟩

namespace Obstruction

def a : Formula := .lit 2 false
def D : WPT := .ax [0] [1] 0
def E : WPT := .ax [2] [3] 1

def connect (l r : WPT) : WPT :=
  .and [4] (.wk [0, 4] a l) (.wk [1, 4] a r)

def P : WPT := connect D E
def Q : WPT := connect E D

def targetSeq : ASeq
  | [0] => some (.lit 0 false)
  | [1] => some (.lit 0 true)
  | [2] => some (.lit 1 false)
  | [3] => some (.lit 1 true)
  | [4] => some (.conj a a)
  | _ => none

private lemma target_incomp : Incomp targetSeq := by
  have len (x) (hx : targetSeq x ≠ none) : x.length = 1 := by
    unfold targetSeq at hx
    split at hx <;> simp_all
  intro x y hx hy h
  exact h.eq_of_length ((len x hx).trans (len y hy).symm)

private lemma target_outside (x : Addr) (h0 : x ≠ [0]) (h1 : x ≠ [1]) (h2 : x ≠ [2])
    (h3 : x ≠ [3]) (h4 : x ≠ [4]) : targetSeq x = none := by
  unfold targetSeq
  split <;> simp_all

private lemma conclusions : P.concl = targetSeq ∧ Q.concl = targetSeq := by
  suffices ∀ z, P.concl z = targetSeq z ∧ Q.concl z = targetSeq z from
    ⟨funext fun z => (this z).1, funext fun z => (this z).2⟩
  intro z
  by_cases h0 : z = [0]
  · subst z; exact ⟨rfl, rfl⟩
  by_cases h1 : z = [1]
  · subst z; exact ⟨rfl, rfl⟩
  by_cases h2 : z = [2]
  · subst z; exact ⟨rfl, rfl⟩
  by_cases h3 : z = [3]
  · subst z; exact ⟨rfl, rfl⟩
  by_cases h4 : z = [4]
  · subst z; exact ⟨rfl, rfl⟩
  rw [target_outside z h0 h1 h2 h3 h4]
  simp [P, Q, connect, D, E, WPT.concl, andOp, addRoot, axOp, h0, h1, h2, h3, h4]
  exact fun h k => ⟨h, k⟩

theorem proves_P : WProves P targetSeq := by
  refine ⟨?_, conclusions.1, target_incomp⟩
  simp [P, connect, D, E, WPT.WF, WPT.concl, Disj, addRoot, axOp]
  intro z
  split_ifs <;> simp_all

theorem proves_Q : WProves Q targetSeq := by
  refine ⟨?_, conclusions.2, target_incomp⟩
  simp [Q, connect, D, E, WPT.WF, WPT.concl, Disj, addRoot, axOp]
  intro z
  split_ifs <;> simp_all

private lemma core_P : core P = .mix (.ax [0] [1] 0) (.ax [2] [3] 1) := by
  apply Option.some.inj
  rw [← ε_core]
  simp [ε, excise, P, connect, D, E, prune, Weak.Part.concl, Weak.Part.join,
    Weak.Part.proof, force, PT.concl, axOp]

private lemma core_Q : core Q = .mix (.ax [2] [3] 1) (.ax [0] [1] 0) := by
  apply Option.some.inj
  rw [← ε_core]
  simp [ε, excise, Q, connect, D, E, prune, Weak.Part.concl, Weak.Part.join,
    Weak.Part.proof, force, PT.concl, axOp]

/-! ### Tracing the formulas of the counterexample through every premise -/

private def permitted : Formula → Prop → Prop
  | .lit n b, forced => (n = 2 ∧ b = false) ∨ (n ≠ 2 ∧ ¬ forced)
  | .conj A B, _ => A = a ∧ B = a
  | .disj .., _ => False

/-- The only occurrences allowed to be forced are the positive atom 2 and its
self-conjunction. No negative copy of 2 can be present. -/
private def Fits (Γ : ASeq) (S : Set Addr) :=
  ∀ z A, Γ z = some A → permitted A (z ∈ S)

variable {x : Addr} {S : Set Addr} {A : Formula} {r : URule}

private lemma fits_target : Fits targetSeq ∅ := by
  intro z B hz
  unfold targetSeq at hz
  split at hz <;> cases hz <;> simp [permitted]

private lemma fits_wk (h : WGood (.wk x A p)) (l : Fits (WPT.wk x A p).concl S) :
    Fits p.concl S := by
  intro z B hz
  have n : z ≠ x := by rintro rfl; simp [h.1.2] at hz
  exact l z B (by simp [WPT.concl, addRoot, n, hz])

private lemma fits_un (h : WGood (.un r x p)) (l : Fits (WPT.un r x p).concl S) :
    r = .ctr ∧ Fits p.concl (pull S r x) := by
  cases r with
  | or₀ B =>
    obtain ⟨_, _, i⟩ := input_slot h id 0 (by simp [URule.digits])
    exact False.elim (l _ _ (or0_slot B i).1)
  | or₁ A =>
    obtain ⟨_, _, i⟩ := input_slot h id 1 (by simp [URule.digits])
    exact False.elim (l _ _ (or1_slot A i).1)
  | or₂ =>
    obtain ⟨_, _, i⟩ := input_slot h id 0 (by simp [URule.digits])
    obtain ⟨_, _, j⟩ := input_slot h id 1 (by simp [URule.digits])
    exact False.elim (l _ _ (or2_slot i j).1)
  | ctr =>
    refine ⟨rfl, ?_⟩
    intro z B hz
    by_cases d : z ∈ Inputs .ctr x
    · obtain ⟨C, i, j, c⟩ := ctr_seq_ne_none h.1.2.1
      have nz : p.concl z = some C := by
        simp [Inputs, URule.digits] at d
        rcases d with rfl | rfl
        · exact i
        · exact j
      have eq := Option.some.inj (hz.symm.trans nz)
      subst B
      have main := l x C (by simp [WPT.concl, ctr_seq_eq i j c])
      simpa only [pull, Set.mem_ofPred_eq, d, ↓reduceIte] using main
    have n : z ≠ x := by rintro rfl; simp [h.1.2.2] at hz
    have side := l z B (by rw [WPT.concl, unOp_of_ne _ _ n d]; exact hz)
    simpa only [pull, Set.mem_ofPred_eq, d, ↓reduceIte] using side

private lemma fits_and (h : WGood (.and x p q)) (l : Fits (WPT.and x p q).concl S) :
    p.concl (0 :: x) = some a ∧ q.concl (1 :: x) = some a ∧
    (∀ flag, Fits p.concl (force S (0 :: x) flag)) ∧
    (∀ flag, Fits q.concl (force S (1 :: x) flag)) := by
  obtain ⟨hp, hq, i, j, u, v, d⟩ := id h.1
  obtain ⟨B, ib⟩ := Option.ne_none_iff_exists'.mp i
  obtain ⟨C, jc⟩ := Option.ne_none_iff_exists'.mp j
  have main : B = a ∧ C = a :=
    l x (.conj B C) (by simp [WPT.concl, andSeq, andV, ib, jc])
  obtain ⟨rfl, rfl⟩ := main
  refine ⟨ib, jc, ?_, ?_⟩
  · intro flag z F hz
    by_cases e : z = 0 :: x
    · subst z
      have t := Option.some.inj (hz.symm.trans ib)
      rw [t]
      exact .inl ⟨rfl, rfl⟩
    have n : z ≠ x := by rintro rfl; simp [u] at hz
    have right := (d z).resolve_left (by simp [hz])
    have f : z ≠ 1 :: x := by rintro rfl; exact j right
    have side := l z F (by rw [WPT.concl, andOp_of_ne _ _ _ n e f, hz]; rfl)
    simpa [force, e] using side
  · intro flag z F hz
    by_cases e : z = 1 :: x
    · subst z
      have t := Option.some.inj (hz.symm.trans jc)
      rw [t]
      exact .inl ⟨rfl, rfl⟩
    have n : z ≠ x := by rintro rfl; simp [v] at hz
    have left := (d z).resolve_right (by simp [hz])
    have f : z ≠ 0 :: x := by rintro rfl; exact i left
    have side := l z F (by rw [WPT.concl, andOp_of_ne _ _ _ n f e, left]; exact hz)
    simpa [force, e] using side

private lemma word_readdress (σ : Addr → Addr) (p : WPT) :
    word (p.readdress σ) = word p := by
  induction p <;> simp [WPT.readdress, word, *]

variable {ι : Type}

private abbrev partWord (b : Weak.Part ι) := readTree [] (word ∘ strong) b

private lemma word_rebuild (b : Weak.Part ι) (r : URule) (x : Addr) (Δ : ASeq) :
    partWord (b.rebuild r x Δ) = partWord b :=
  read_rebuild [] (word ∘ strong) (fun _ _ _ => rfl)
    (fun σ t => by simp [strong_readdress, word_readdress]) b r x Δ

private lemma word_join (b c : Weak.Part ι) :
    partWord (b.join c) = partWord b ++ partWord c := by
  cases b <;> cases c <;>
    simp [partWord, readTree, Weak.Part.join, Weak.Part.proof, strong, word]

/-- The literal singled out by the target carries the empty drawing at every root
where it occurs. This property can be propagated before looking at any forced set. -/
private def EmptyA (p : WPT) (f : p.Wire → ι) : Prop :=
  ∀ z g, At p f z a g → g = Graph.empty

private lemma empty_ctr (h : WGood (.un .ctr x p)) {f : p.Wire → ι}
    (u : EmptyA p f) : EmptyA (.un .ctr x p) f := by
  intro z g b
  by_cases e : z = x
  · subst z
    obtain ⟨B, k, l, s, t, c⟩ := split_ctr h f
    obtain ⟨rfl, rfl⟩ := b.unique (ctr_slot s t c)
    rw [u _ _ s, u _ _ t]
    simp [Graph.merge, Graph.empty]
  exact u _ _ ((un_side e).mp b).1

private lemma empty_and (h : WGood (.and x p q)) {f : (WPT.and x p q).Wire → ι}
    (u : EmptyA p (f ∘ Sum.inl)) (v : EmptyA q (f ∘ Sum.inr)) :
    EmptyA (.and x p q) f := by
  intro z g b
  by_cases e : z = x
  · subst z
    obtain ⟨_, _, s⟩ := slot_of h.1.1 (f ∘ Sum.inl) h.1.2.2.1
    obtain ⟨_, _, t⟩ := slot_of h.1.2.1 (f ∘ Sum.inr) h.1.2.2.2.1
    have bad := (b.unique (and_main (i := f) s t)).1
    cases bad
  rcases (and_side h e).mp b with ⟨s, _⟩ | ⟨t, _⟩
  · exact u _ _ s
  · exact v _ _ t

private lemma input_disappears (h : WGood p) {f : p.Wire → ι} (hf : Function.Injective f)
    (u : EmptyA p f) (e : p.concl x = some a) (S : Set Addr) :
    (prune p f S).concl x = none := by
  obtain ⟨_, g, s⟩ := slot_of h.1 f (show p.concl x ≠ none by simp [e])
  have j := u x g ⟨e, s.2⟩
  exact ((prune_result h hf S).shows s).2 (by simp [j])

/-- On this target the forced addresses cannot reach an axiom, so all axioms survive
in order. The second induction conclusion detects the dead input at a conjunction. -/
private lemma prune_word (p : WPT) (h : WGood p) (mf : wMixes p = 0) (l : Fits p.concl S)
    (f : p.Wire → ι) (hf : Function.Injective f) :
    partWord (prune p f S) = word p ∧ EmptyA p f := by
  induction p generalizing S with
  | ax x y n =>
    have ne : x ≠ y := h.1
    have neg := l y (.lit n true) (by simp [WPT.concl, axOp, ne.symm])
    simp [permitted] at neg
    have pos := l x (.lit n false) (by simp [WPT.concl, axOp])
    simp [permitted, neg.1] at pos
    constructor
    · rw [prune]
      split
      · next bad => exact (bad.elim pos neg.2).elim
      · rfl
    intro z g b
    rcases (ax_slots h).mp b with ⟨_, e, _⟩ | ⟨_, e, _⟩
    · exact (neg.1 (Formula.lit.inj e).1.symm).elim
    · cases e
  | wk x B t ih =>
    obtain ⟨w, u⟩ := ih h.wk mf (fits_wk h l) f hf
    refine ⟨w, ?_⟩
    intro z g b
    rcases (wk_slot h).mp b with ⟨_, _, e⟩ | s
    · exact e
    · exact u _ _ s
  | un r x t ih =>
    obtain ⟨rfl, fit⟩ := fits_un h l
    obtain ⟨w, u⟩ := ih h.un mf fit f hf
    refine ⟨?_, empty_ctr h u⟩
    rw [prune, word_rebuild]
    exact w
  | mix => simp [wMixes] at mf
  | and x t v it iv =>
    obtain ⟨a0, _, tfit, vfit⟩ := fits_and h l
    simp only [wMixes, Nat.add_eq_zero_iff] at mf
    have ft := hf.comp (Sum.inl_injective (α := t.Wire) (β := v.Wire))
    have fv := hf.comp (Sum.inr_injective (α := t.Wire) (β := v.Wire))
    obtain ⟨wt, u⟩ := it h.and.1 mf.1 (tfit (x ∈ S)) _ ft
    obtain ⟨wv, k⟩ := iv h.and.2 mf.2 (vfit True) _ fv
    refine ⟨?_, empty_and h u k⟩
    have dead := input_disappears h.and.1 ft u a0 (force S (0 :: x) (x ∈ S))
    simp only [prune, dead, ↓reduceIte, word_join, wt, wv, word]

private lemma word_restore (Γ : ASeq) (l : List Addr) (p : WPT) :
    word (restore Γ l p) = word p := by
  induction l generalizing p with
  | nil => rfl
  | cons x l ih => exact ih (put Γ x p)

private lemma word_gc (h : WGood p) (mf : wMixes p = 0) (l : Fits p.concl ∅) :
    word (gc p) = word p := by
  rw [gc, word_restore]
  exact (read_core [] (word ∘ strong) p).symm.trans
    (prune_word p h mf l id Function.injective_id).1

/-! ### A path invariant for all proof sizes

Retain the full word up to length two and send every longer word to `none`.
This gives an equality preserved in both directions, even though a rotation of
two conjunctions can change the order of three or more axioms.
-/

private def short (l : List ℕ) : Option (List ℕ) :=
  if l.length ≤ 2 then some l else none

private lemma short_append (l r : List ℕ) :
    short (l ++ r) = (short l).bind fun xs => (short r).bind fun ys => short (xs ++ ys) := by
  by_cases hl : l.length ≤ 2
  · by_cases hr : r.length ≤ 2
    · simp [short, hl, hr]
    have n : ¬ (l ++ r).length ≤ 2 := by rw [List.length_append]; omega
    simp only [short, hl, hr, n, ↓reduceIte]
    rfl
  have n : ¬ (l ++ r).length ≤ 2 := by rw [List.length_append]; omega
  simp only [short, hl, n, ↓reduceIte]
  rfl

private lemma word_pos (t : WPT) : 0 < (word t).length := by
  induction t <;> simp only [word, List.length_append, List.length_cons, List.length_nil] <;> omega

private lemma short_three (u v w : WPT) :
    short (word u ++ (word v ++ word w)) = none := by
  have := word_pos u
  have := word_pos v
  have := word_pos w
  simp [short]
  omega

private lemma rotation_short (s : Weak.Rotation p q) (m : wMixes p = 0) :
    short (word p) = short (word q) := by
  cases s <;> simp [wMixes, word, word_readdress, short_three] at m ⊢

private lemma fits_clear (l : Fits Γ S) : Fits Γ ∅ := by
  intro z B hz
  have b := l z B hz
  cases B <;> simp [permitted] at b ⊢ <;> tauto

private lemma move_short (s : Weak.Move p q) (h : WGood p) (mf : wMixes p = 0)
    (l : Fits p.concl ∅) : short (word p) = short (word q) := by
  induction s with
  | root r => exact rotation_short r mf
  | gc => exact congrArg short (word_gc h mf l).symm
  | wk _ ih => exact ih h.wk mf (fits_wk h l)
  | un _ ih => exact ih h.un mf (fits_clear (fits_un h l).2)
  | mixL | mixR => simp [wMixes] at mf
  | andL _ ih =>
    have u := ih h.and.1 (Nat.add_eq_zero_iff.mp mf).1
      (fits_clear ((fits_and h l).2.2.1 False))
    rw [word, word, short_append, short_append, u]
  | andR _ ih =>
    have u := ih h.and.2 (Nat.add_eq_zero_iff.mp mf).2
      (fits_clear ((fits_and h l).2.2.2 False))
    rw [word, word, short_append, short_append, u]

private abbrev Vertex := { t : WPT // WProves t targetSeq ∧ wMixes t ≤ 0 }

private lemma path_short {v w : Vertex}
    (e : Relation.EqvGen (fun b c : Vertex => Weak.Move b.val c.val) v w) :
    short (word v.val) = short (word w.val) := by
  induction e with
  | rel b c s =>
    have hp := b.property.1
    exact move_short s hp.good (Nat.eq_zero_of_le_zero b.property.2)
      (by rw [hp.2.1]; exact fits_target)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ i j => exact i.trans j

/-- The invariant for this particular target, including inverse collections. -/
theorem word_eq (path : WeakPath targetSeq 0 p q) (few : (word p).length ≤ 2) :
    word p = word q := by
  obtain ⟨hp, hq, e⟩ := path
  have eq : short (word p) = short (word q) := path_short e
  simp only [short, few, ↓reduceIte] at eq
  split at eq
  · exact Option.some.inj eq
  · contradiction

/-- The least Mix bound for this pair is exactly one. -/
theorem five_node_pair :
    nodes P = 5 ∧ nodes Q = 5 ∧ wMixes P = 0 ∧ wMixes Q = 0 ∧
    coreMixes P = 1 ∧ coreMixes Q = 1 ∧
    (Weak.toCombinatorialProof proves_P).toData.Iso
      (Weak.toCombinatorialProof proves_Q).toData ∧
    WeakPath targetSeq 1 P Q ∧ ¬ WeakPath targetSeq 0 P Q := by
  have cp : coreMixes P = 1 := by rw [coreMixes, core_P]; rfl
  have cq : coreMixes Q = 1 := by rw [coreMixes, core_Q]; rfl
  have e : HubIso P Q := by
    apply (hubIso_iff_core_perm proves_P proves_Q).mpr
    have h := core_proves proves_P.good
    rw [core_P] at h
    rw [core_P, core_Q]
    exact .root (.mixComm ⟨h.1, h.2.2⟩)
  refine ⟨rfl, rfl, rfl, rfl, cp, cq, (annalsIso_iff_hubIso proves_P proves_Q).mpr e,
    (hubIso_iff_weakPath proves_P proves_Q (by decide) (by decide) cp.le).mp e, ?_⟩
  intro h
  have eq := word_eq h (by decide)
  exact (by decide : word P ≠ word Q) eq

end Obstruction
end PWS.LKStar.MixFree
