import ProofsWithoutSyntax.LKStarG13ProcRules

/-!
# G13 I3: the four systems of steps

`Step r thin` has one of the two rules for ⊤ and ⊥ and merges twins if `thin` holds. Without ⊤ and
⊥ all of them are Hughes's steps, and `Step .copy false` is exactly his system (`hughes_step`).

* `terminates`: no sequence of steps is infinite.
* `run_good`, `run_tight`: each state of a run stays well formed, lax and in the image.
* `normal_iff`, `run_extends`: a run can go on until no cut, no garbage and no twin is left.
* `cut_agree`: if garbage is collected first, the two rules for ⊤ and ⊥ give the same.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G13.Proc

open PWS.LKStar.Formula PWS.LKStar.Hughes
open PWS.LKStar.Hughes.Linking
open PWS.LKStar.Perm (Addr ASeq)
open PWS.LKStar.Graph (litLabel)

variable {s t u : State} {c : Addr} {R : Set Addr} {r : Rule} {thin : Bool}

/-! ## Steps -/

/-- Reduction of the cut root c. -/
inductive CutBy (r : Rule) (s : State) (c : Addr) (t : State) : Prop
  | usual (h : Cut s c t) (n : r = .drop → ¬ Constant (s.Γ c))
  | drop (e : r = .drop) (h : Constant (s.Γ c)) (out : t.Γ = Function.update s.Γ c none)
      (cuts : t.cuts = s.cuts.erase c) (iso : (s.X.rest c (within_update s.Γ c)).Iso t.X)

/-- One of two twins is deleted. -/
def Merges (s t : State) : Prop :=
  t.Γ = s.Γ ∧ t.cuts = s.cuts ∧ ∃ k l, k ≠ l ∧ Twin s.X k l ∧ (s.X.keep {k}ᶜ).Iso t.X

inductive Step (r : Rule) (thin : Bool) (s t : State) : Prop
  | cut (c : Addr) (m : c ∈ s.cuts) (h : CutBy r s c t)
  | collect (h : Collects s t)
  | merge (e : thin = true) (h : Merges s t)

/-- With ⊤ and ⊥ as literals and without merging this is Hughes's system. -/
theorem hughes_step : Step .copy false s t ↔ Hughes.Step s t := by
  constructor
  · rintro (⟨c,m,⟨h,_⟩|⟨e,_⟩⟩|h|⟨e,_⟩)
    · exact .inl ⟨c,m,h⟩
    · cases e
    · exact .inr h
    · cases e
  · rintro (⟨c,m,h⟩|h)
    · exact .cut c m (.usual h nofun)
    · exact .collect h

/-- What every state of a run satisfies. -/
structure Good (R : Set Addr) (s : State) : Prop where
  ok : s.Ok
  spares : Spares R s.rest
  opened : Open R s.X
  lax : s.X.Lax

lemma Good.root (g : Good R s) : Spares R s.Γ := fun z m => by
  have := g.spares z m
  unfold State.rest at this
  split at this
  · cases this
  · exact this

lemma Good.off (g : Good R s) (m : c ∈ s.cuts) : c ∉ R ∧ 0 :: c ∉ R ∧ 1 :: c ∉ R := by
  have k {z} (n : z ∈ R) := outside (v:=z) g.ok m (by rw [g.spares z n]; simp)
  exact ⟨fun n => (k n).1 rfl,fun n => (k n).2 false rfl,fun n => (k n).2 true rfl⟩

lemma CutBy.ok (h : CutBy r s c t) (o : s.Ok) (m : c ∈ s.cuts) : t.Ok ∧ t.rest = s.rest := by
  cases h with
  | usual h => exact h.ok o m
  | drop _ _ out cuts => exact literal_ok o m out cuts

lemma CutBy.weight (h : CutBy r s c t) (o : s.Ok) (m : c ∈ s.cuts) : t.weight + 1 = s.weight := by
  cases h with
  | usual h => exact h.weight o m
  | drop _ e out cuts =>
    obtain ⟨b,e⟩ := e
    have k : Cut s c ⟨_,s.cuts.erase c,s.X.literal e false⟩ :=
      .literal 0 b false e rfl rfl (.refl _)
    have w := k.weight o m
    unfold State.weight at w ⊢
    rw [out,cuts]
    exact w

lemma CutBy.lax (h : CutBy r s c t) (g : Good R s) (m : c ∈ s.cuts) : t.X.Lax := by
  obtain ⟨Θ,K,Y⟩ := t
  cases h with
  | usual h => exact h.lax g.lax
  | drop _ e out _ iso =>
    obtain ⟨b,e⟩ := e
    cases out
    exact iso.lax.mp (rest_lax g.lax e g.opened (g.off m).1 _)

lemma CutBy.opened (h : CutBy r s c t) (g : Good R s) (m : c ∈ s.cuts) : Open R t.X := by
  obtain ⟨n,n₀,n₁⟩ := g.off m
  obtain ⟨Θ,K,Y⟩ := t
  cases h with
  | usual h =>
    cases h with
    | orAnd A B f h out _ iso => cases out; exact (g.opened.reduceOr f h n n₀ n₁).iso iso
    | andOr A B f h out _ iso => cases out; exact (g.opened.reduceAnd f h n n₀ n₁).iso iso
    | literal x b side h out _ iso => cases out; exact (g.opened.literal h side).iso iso
  | drop _ _ out _ iso => cases out; exact (g.opened.rest _).iso iso

lemma CutBy.tight (h : CutBy r s c t) (l : s.X.Tight) : t.X.Tight := by
  obtain ⟨Θ,K,Y⟩ := t
  cases h with
  | usual h => exact h.tight l
  | drop _ _ out _ iso => cases out; exact iso.tight rfl (tight_rest l _)

lemma Merges.ok (h : Merges s t) (o : s.Ok) : t.Ok ∧ t.rest = s.rest := by
  obtain ⟨Θ,K,Y⟩ := t
  obtain ⟨out,cuts,_⟩ := h
  cases out
  cases cuts
  exact ⟨⟨o.cut,o.clear⟩,rfl⟩

lemma Merges.lax (h : Merges s t) (g : Good R s) : t.X.Lax := by
  obtain ⟨Θ,K,Y⟩ := t
  obtain ⟨out,_,k,l,n,w,iso⟩ := h
  cases out
  exact iso.lax.mp (twin_lax g.root g.opened w n g.lax)

lemma Merges.opened (h : Merges s t) (g : Open R s.X) : Open R t.X := by
  obtain ⟨Θ,K,Y⟩ := t
  obtain ⟨out,_,k,l,_,_,iso⟩ := h
  cases out
  exact (g.keep _).iso iso

lemma Merges.tight (h : Merges s t) (l : s.X.Tight) : t.X.Tight := by
  obtain ⟨Θ,K,Y⟩ := t
  obtain ⟨out,_,k,l',_,_,iso⟩ := h
  cases out
  exact iso.tight rfl (l.keep _)

lemma keep_card (X : Linking s.Γ) (i : X.ι) : Nat.card (X.keep {i}ᶜ).ι + 1 = Nat.card X.ι := by
  change Nat.card ({i}ᶜ : Set X.ι) + 1 = _
  have := Set.ncard_add_ncard_compl ({i} : Set X.ι)
  rw [Set.ncard_singleton] at this
  rw [Nat.card_coe_set_eq]
  omega

lemma Merges.count (h : Merges s t) :
    t.weight = s.weight ∧ Nat.card t.X.ι + 1 = Nat.card s.X.ι := by
  obtain ⟨Θ,K,Y⟩ := t
  obtain ⟨out,cuts,k,_,_,_,iso⟩ := h
  cases out
  cases cuts
  refine ⟨rfl,?_⟩
  obtain ⟨e,_⟩ := iso
  rw [← Nat.card_congr e]
  exact keep_card _ _

/-- **Every step keeps the state well formed and lax**, and it never touches the other roots. -/
theorem Step.good (h : Step r thin s t) (g : Good R s) : Good R t ∧ t.rest = s.rest := by
  rcases h with ⟨c,m,h⟩|h|⟨_,h⟩
  · obtain ⟨o,e⟩ := h.ok g.ok m
    exact ⟨⟨o,e ▸ g.spares,h.opened g m,h.lax g m⟩,e⟩
  · obtain ⟨o,e⟩ := h.ok g.ok
    refine ⟨⟨o,e ▸ g.spares,?_,h.lax g.lax⟩,e⟩
    obtain ⟨Θ,K,Y⟩ := t
    obtain ⟨out,_,i,_,iso⟩ := h
    cases out
    exact (g.opened.keep _).iso iso
  · obtain ⟨o,e⟩ := h.ok g.ok
    exact ⟨⟨o,e ▸ g.spares,h.opened g.opened,h.lax g⟩,e⟩

/-- **Every step keeps the test for the image.** -/
theorem Step.tight (h : Step r thin s t) (l : s.X.Tight) : t.X.Tight := by
  rcases h with ⟨c,m,h⟩|h|⟨_,h⟩
  · exact h.tight l
  · exact Hughes.Step.tight (.inr h) l
  · exact h.tight l

lemma Step.ok (h : Step r thin s t) (o : s.Ok) : t.Ok ∧ t.rest = s.rest := by
  rcases h with ⟨c,m,h⟩|h|⟨_,h⟩
  · exact h.ok o m
  · exact h.ok o
  · exact h.ok o

/-- **No sequence of steps is infinite**, with either rule for ⊤ and ⊥. -/
theorem terminates (r : Rule) (thin : Bool) :
    WellFounded fun t s : State => s.Ok ∧ Step r thin s t := by
  refine Subrelation.wf (r:=InvImage (Prod.Lex (· < ·) (· < ·))
    fun s : State => (s.weight,Nat.card s.X.ι)) ?_
    (InvImage.wf _ (Nat.lt_wfRel.wf.prod_lex Nat.lt_wfRel.wf))
  have tidy {s t : State} (h : t.weight = s.weight ∧ Nat.card t.X.ι + 1 = Nat.card s.X.ι) :
      InvImage (Prod.Lex (· < ·) (· < ·)) (fun s : State => (s.weight,Nat.card s.X.ι)) t s := by
    change Prod.Lex _ _ (t.weight,Nat.card t.X.ι) _
    rw [h.1]
    exact Prod.Lex.right _ (by omega)
  rintro t s ⟨o,⟨c,m,h⟩|h|⟨_,h⟩⟩
  · refine Prod.Lex.left _ _ ?_
    have := h.weight o m
    omega
  · exact tidy h.count
  · exact tidy h.count

/-! ## Runs -/

abbrev Run (r : Rule) (thin : Bool) : State → State → Prop := Relation.ReflTransGen (Step r thin)

theorem run_good (h : Run r thin s t) (g : Good R s) : Good R t ∧ t.rest = s.rest := by
  induction h with
  | refl => exact ⟨g,rfl⟩
  | tail _ h ih =>
    obtain ⟨a,b⟩ := h.good ih.1
    exact ⟨a,b.trans ih.2⟩

theorem run_tight (h : Run r thin s t) (l : s.X.Tight) : t.X.Tight := by
  induction h with
  | refl => exact l
  | tail _ h ih => exact h.tight ih

/-- No garbage is left, and no two twins if they are merged. -/
def Tidy (thin : Bool) (s : State) : Prop :=
  s.X.Lifts Set.univ ∧ (thin = true → ∀ k l, Twin s.X k l → k = l)

/-- No cut is left either. -/
def Stop (thin : Bool) (s : State) : Prop := s.cuts = ∅ ∧ Tidy thin s

lemma cut_exists (r : Rule) (o : s.Ok) (m : c ∈ s.cuts) : ∃ t, CutBy r s c t := by
  by_cases h : r = .drop ∧ Constant (s.Γ c)
  · exact ⟨⟨_,_,s.X.rest c (within_update s.Γ c)⟩,.drop h.1 h.2 rfl rfl (.refl _)⟩
  · obtain ⟨t,k⟩ := progress o m
    exact ⟨t,.usual k fun e n => h ⟨e,n⟩⟩

/-- A state without garbage and twins, or a step that removes one. -/
lemma tidy_or (thin : Bool) (s : State) :
    Tidy thin s ∨ ∃ t, Collects s t ∨ (thin = true ∧ Merges s t) := by
  by_cases h : s.X.Lifts Set.univ
  · by_cases k : thin = true → ∀ k l, Twin s.X k l → k = l
    · exact .inl ⟨h,k⟩
    · push Not at k
      obtain ⟨e,k,l,w,n⟩ := k
      exact .inr ⟨⟨s.Γ,s.cuts,s.X.keep {k}ᶜ⟩,.inr ⟨e,rfl,rfl,k,l,n,w,.refl _⟩⟩
  · rw [Linking.lifts_iff] at h
    push Not at h
    obtain ⟨i,_,f⟩ := h
    exact .inr ⟨⟨s.Γ,s.cuts,s.X.keep {i}ᶜ⟩,.inl ⟨rfl,rfl,i,f,.refl _⟩⟩

theorem normal_iff (o : s.Ok) : (∀ t, ¬ Step r thin s t) ↔ Stop thin s := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · by_contra n
      obtain ⟨c,m⟩ := Finset.nonempty_iff_ne_empty.mpr n
      obtain ⟨t,k⟩ := cut_exists r o m
      exact h t (.cut c m k)
    · rcases tidy_or thin s with k|⟨t,k|⟨e,k⟩⟩
      · exact k
      · exact (h t (.collect k)).elim
      · exact (h t (.merge e k)).elim
  · rintro ⟨a,b,d⟩ t (⟨c,m,_⟩|⟨_,_,i,f,_⟩|⟨e,_,_,k,l,n,w,_⟩)
    · rw [a] at m; exact Finset.notMem_empty c m
    · exact Linking.lifts_iff.mp b i (Set.mem_univ i) f
    · exact n (d e k l w)

/-- Every run can be continued to its end. -/
theorem run_extends (r : Rule) (thin : Bool) (o : s.Ok) : ∃ t, Run r thin s t ∧ Stop thin t := by
  induction s using (terminates r thin).induction with
  | _ s ih =>
  by_cases h : ∀ t, ¬ Step r thin s t
  · exact ⟨s,.refl,(normal_iff o).mp h⟩
  · push Not at h
    obtain ⟨t,h⟩ := h
    obtain ⟨u,k,f⟩ := ih t ⟨o,h⟩ (h.ok o).1
    exact ⟨u,.head h k,f⟩

/-! ## Garbage first -/

/-- A cut is reduced only when no garbage and no twins are left. -/
inductive Eager (r : Rule) (thin : Bool) (s t : State) : Prop
  | cut (k : Tidy thin s) (c : Addr) (m : c ∈ s.cuts) (h : CutBy r s c t)
  | collect (h : Collects s t)
  | merge (e : thin = true) (h : Merges s t)

lemma Eager.step (h : Eager r thin s t) : Step r thin s t := by
  rcases h with ⟨_,c,m,h⟩|h|⟨e,h⟩
  · exact .cut c m h
  · exact .collect h
  · exact .merge e h

abbrev Rush (r : Rule) (thin : Bool) : State → State → Prop :=
  Relation.ReflTransGen (Eager r thin)

lemma rush_run (h : Rush r thin s t) : Run r thin s t :=
  Relation.ReflTransGen.mono (fun _ _ => Eager.step) _ _ h

theorem rush_extends (r : Rule) (thin : Bool) (o : s.Ok) :
    ∃ t, Rush r thin s t ∧ Stop thin t := by
  induction s using (terminates r thin).induction with
  | _ s ih =>
  have go {t} (h : Eager r thin s t) : ∃ t, Rush r thin s t ∧ Stop thin t := by
    obtain ⟨u,k,f⟩ := ih t ⟨o,h.step⟩ (h.step.ok o).1
    exact ⟨u,.head h k,f⟩
  rcases tidy_or thin s with k|⟨t,k|⟨e,k⟩⟩
  · by_cases n : s.cuts = ∅
    · exact ⟨s,.refl,n,k⟩
    · obtain ⟨c,m⟩ := Finset.nonempty_iff_ne_empty.mpr n
      obtain ⟨t,h⟩ := cut_exists r o m
      exact go (.cut k c m h)
  · exact go (.collect k)
  · exact go (.merge e k)

/-- In a linking that lifts no token lies over a cut on ⊤ and ⊥. -/
theorem none_over (g : Good R s) (l : s.X.Lifts Set.univ) (m : c ∈ s.cuts)
    (h : Constant (s.Γ c)) (v : Token s.X.ι) : (s.X.loc v).1 ≠ c := by
  obtain ⟨b,e⟩ := h
  intro k
  have n := (g.off m).1
  have q := constant_side e g.opened n k
  have a : (raw s.Γ).Adj (s.X.loc v) (c,[!b]) := by
    rw [q]
    refine (raw_at (l:=(c,[b])) e).mpr ⟨rfl,?_⟩
    cases b <;> exact ⟨⟨_,rfl⟩,_,rfl⟩
  obtain ⟨w,_,d,_⟩ := l (Set.mem_univ _) a
  have f := s.X.hom d
  have k' : (s.X.loc w).1 = c := f.1.symm.trans k
  rw [q,constant_side e g.opened n k'] at f
  exact (raw s.Γ).irrefl f

/-- If no token lies over a literal cut, its reduction only removes the cut. -/
theorem literal_missed {Γ : ASeq} {X : Linking Γ} {x : ℕ} {b : Bool}
    (e : Γ c = some (conj (lit x b) (lit x (!b)))) (n : ∀ v, (X.loc v).1 ≠ c) (side : Bool) :
    (X.literal e side).Iso (X.rest c (within_update Γ c)) := by
  have key {i : Addr} {y : ℕ} {a : Bool} (d d' : Bool)
      (f : Facing (Function.update Γ c (some (cond d (lit x (!b)) (lit x b))))
        (Function.update Γ c (some (cond d' (lit x (!b)) (lit x b))))
        (Function.update Γ c none) c c y a) :
      ((X.project e d).insert (X.project e d') f).Iso (X.rest c (within_update Γ c)) := by
    have none (k : (X.project e d).ι) : k ∉ (X.project e d).hits c a := fun m =>
      n (k.val,a) ((strip_root c _).symm.trans m)
    let φ : ((X.project e d).insert (X.project e d') f).ι ≃ (X.rest c (within_update Γ c)).ι :=
      { toFun := Sum.elim (fun k => ⟨k.val.val,fun s => n _⟩) fun k => (none _ k.1.property).elim
        invFun := fun k => .inl ⟨⟨k.val,fun s m => n _ m.1⟩,none _⟩
        left_inv := by
          rintro (k|k)
          · rfl
          · exact (none _ k.1.property).elim
        right_inv := fun _ => rfl }
    refine ⟨φ,?_,?_⟩
    · rintro ⟨k|k,s⟩ ⟨l|l,s'⟩
      · exact Iff.rfl
      · exact (none _ l.1.property).elim
      · exact (none _ k.1.property).elim
      · exact (none _ k.1.property).elim
    · rintro ⟨k|k,s⟩
      · exact (strip_off (n _)).symm
      · exact (none _ k.1.property).elim
  cases side
  · exact key (i:=c) false true facing_first
  · exact key (i:=c) true false facing_second

/-- **The two rules for ⊤ and ⊥ agree if garbage is collected first.** -/
theorem cut_agree (g : Good R s) (l : s.X.Lifts Set.univ) (m : c ∈ s.cuts) :
    CutBy .copy s c t ↔ CutBy .drop s c t := by
  by_cases h : Constant (s.Γ c)
  · have n := none_over g l m h
    obtain ⟨Θ,K,Y⟩ := t
    constructor
    · rintro (⟨k,_⟩|⟨e,_⟩)
      · obtain ⟨b,e⟩ := h
        have lit : ∃ side, (s.X.literal e side).Iso Y ∧ Θ = Function.update s.Γ c none ∧
            K = s.cuts.erase c := by
          cases k with
          | orAnd A B f h => cases Option.some.inj (e.symm.trans h)
          | andOr A B f h => cases Option.some.inj (e.symm.trans h)
          | literal x b' side h out cuts iso =>
            obtain ⟨rfl,rfl⟩ : 0 = x ∧ b = b' := by
              simpa using (Option.some.inj (e.symm.trans h))
            exact ⟨side,iso,out,cuts⟩
        obtain ⟨side,iso,out,cuts⟩ := lit
        exact .drop rfl ⟨b,e⟩ out cuts ((literal_missed e n side).symm.trans iso)
      · cases e
    · rintro (⟨_,k⟩|⟨_,_,out,cuts,iso⟩)
      · exact (k rfl h).elim
      · obtain ⟨b,e⟩ := h
        exact .usual (.literal 0 b false e out cuts ((literal_missed e n false).trans iso)) nofun
  · constructor
    · rintro (⟨k,_⟩|⟨e,_⟩)
      · exact .usual k fun _ => h
      · cases e
    · rintro (⟨k,_⟩|⟨_,k,_⟩)
      · exact .usual k nofun
      · exact (h k).elim

theorem rush_agree (g : Good R s) : Rush .copy thin s t ↔ Rush .drop thin s t := by
  have one {r r' : Rule} (sw : ∀ {s t : State} {c : Addr}, Good R s → s.X.Lifts Set.univ →
      c ∈ s.cuts → CutBy r s c t → CutBy r' s c t) (h : Rush r thin s t) : Rush r' thin s t := by
    induction h with
    | refl => exact .refl
    | tail k h ih =>
      refine ih.tail ?_
      have g' := (run_good (rush_run k) g).1
      rcases h with ⟨d,c,m,h⟩|h|⟨e,h⟩
      · exact .cut d c m (sw g' d.1 m h)
      · exact .collect h
      · exact .merge e h
  exact ⟨one fun g l m => (cut_agree g l m).mp,one fun g l m => (cut_agree g l m).mpr⟩

/-- With ⊤ and ⊥ as literals and without merging this is the early system of G8h. -/
theorem hughes_eager : Eager .copy false s t ↔ Hughes.Eager s t := by
  constructor
  · rintro (⟨k,c,m,⟨h,_⟩|⟨e,_⟩⟩|h|⟨e,_⟩)
    · exact .inr ⟨k.1,c,m,h⟩
    · cases e
    · exact .inl h
    · cases e
  · rintro (h|⟨l,c,m,h⟩)
    · exact .collect h
    · exact .cut ⟨l,nofun⟩ c m (.usual h nofun)

end PWS.LKStar.G13.Proc
