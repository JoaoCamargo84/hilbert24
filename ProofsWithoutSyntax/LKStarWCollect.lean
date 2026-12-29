import ProofsWithoutSyntax.LKStarWPadding

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm

variable {ι κ : Type}

open PWS.LKStar.Graph

variable {Γ Δ : ASeq} {N M : Drawing ι} {S : Set Addr} {K J : Set ι}
  {t p q : WPT} {x y z : Addr} {A B : Formula} {r : URule} {f : t.Wire → ι}
  {g k : Graph ι} {name : ι → ℕ}

/-! Garbage-collected form. Dead roots are inserted in increasing address order. -/

def candidates : WPT → Finset Addr
  | .ax x y _ => {x,y}
  | .wk x _ t | .un _ x t => insert x (candidates t)
  | .mix p q => candidates p ∪ candidates q
  | .and x p q => insert x (candidates p ∪ candidates q)

lemma covered (m : t.concl z ≠ none) : z ∈ candidates t := by
  induction t with
  | ax x y n =>
    simp only [WPT.concl,axOp] at m
    split_ifs at m <;> simp_all [candidates]
  | wk x A t ih =>
    simp only [WPT.concl,addRoot] at m
    split at m
    · simp [candidates, *]
    exact Finset.mem_insert_of_mem (ih m)
  | un r x t ih =>
    simp only [WPT.concl,unOp] at m
    split_ifs at m
    · simp [candidates, *]
    · contradiction
    exact Finset.mem_insert_of_mem (ih m)
  | mix p q ip iq =>
    simp only [WPT.concl,mixOp,ne_eq,Option.or_eq_none_iff,not_and_or] at m
    exact Finset.mem_union.mpr (m.imp ip iq)
  | and x p q ip iq =>
    simp only [WPT.concl,andOp] at m
    split_ifs at m
    · simp [candidates, *]
    · contradiction
    · contradiction
    simp only [ne_eq,Option.or_eq_none_iff,not_and_or] at m
    exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (m.imp ip iq))

def deadSet (t : WPT) :=
  (candidates t).filter (fun z => t.concl z ≠ none ∧ (core t).concl z = none)

lemma mem_dead : z ∈ deadSet t ↔ t.concl z ≠ none ∧ (core t).concl z = none :=
  Finset.mem_filter.trans ⟨And.right,fun h => ⟨covered h.1,h⟩⟩

def dead (t : WPT) := (deadSet t).toList.mergeSort

lemma dead_eq (c : p.concl = q.concl) (d : (core p).concl = (core q).concl) :
    dead p = dead q := by
  have e : deadSet p = deadSet q := by ext; rw [mem_dead,mem_dead,c,d]
  rw [dead,dead,e]

def put (Γ : ASeq) (z : Addr) (t : WPT) : WPT := .wk z ((Γ z).getD (.lit 0 false)) t

def restore (Γ : ASeq) : List Addr → WPT → WPT
  | [], u => u
  | z::zs, u => restore Γ zs (put Γ z u)

def restoreWire (Γ : ASeq) : (l : List Addr) → (t : WPT) → (restore Γ l t).Wire ≃ t.Wire
  | [], t => Equiv.refl t.Wire
  | z::zs,t => restoreWire Γ zs (put Γ z t)

lemma restore_spec (l : List Addr) (d : l.Nodup) (hw : t.WF)
    (s : ∀ z, t.concl z = none ∨ t.concl z = Γ z)
    (e : ∀ z, z ∈ l ↔ Γ z ≠ none ∧ t.concl z = none)
    (f : t.Wire → ι) :
    (restore Γ l t).WF ∧ (restore Γ l t).concl = Γ ∧
      lax (restore Γ l t) (f ∘ restoreWire Γ l t) = pad Γ (lax t f) := by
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
    | none => simp [pad,(lax_none hw).mp h]
    | some g =>
      have n : t.concl z ≠ none := by intro a; rw [(lax_none hw).mpr a] at h; contradiction
      simp [pad,n,h]
  | cons x l ih =>
    obtain ⟨n,d⟩ := List.nodup_cons.mp d
    obtain ⟨a,b⟩ := (e x).mp (by simp)
    obtain ⟨A,c⟩ := Option.ne_none_iff_exists'.mp a
    have w : (put Γ x t).WF := ⟨hw,b⟩
    have sub (z) : (put Γ x t).concl z = none ∨ (put Γ x t).concl z = Γ z := by
      by_cases m : z = x
      · simp [put,WPT.concl,addRoot,m,c]
      simpa [put,WPT.concl,addRoot,m] using s z
    have l' (z) : z ∈ l ↔ Γ z ≠ none ∧ (put Γ x t).concl z = none := by
      by_cases m : z = x
      · simp [put,WPT.concl,addRoot,m,n]
      simpa [put,WPT.concl,addRoot,m] using e z
    have pd : pad Γ (lax (put Γ x t) f) = pad Γ (lax t f) := by
      funext z
      by_cases m : z = x
      · subst z; simp [put,lax,addRoot,pad,(lax_none hw).mpr b]
      simp [pad,put,lax,addRoot,m]
    obtain ⟨v,j,k⟩ := ih d w sub l' f
    exact ⟨v,j,k.trans pd⟩

def gc (t : WPT) := restore t.concl (dead t) (strong (core t))

def gcWire (t : WPT) : (gc t).Wire ≃ (core t).Wire :=
  (restoreWire t.concl (dead t) (strong (core t))).trans (strongWire (core t))

lemma gc_spec (h : WGood t) (j : (core t).Wire → ι) :
    WProves (gc t) t.concl ∧ lax (gc t) (j ∘ gcWire t) = pad t.concl (Perm.direct (core t) j) := by
  obtain ⟨v,s,_⟩ := excise_spec h (ε_core t)
  have d : (dead t).Nodup :=
    (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)
  have ms (z) : z ∈ dead t ↔ t.concl z ≠ none ∧ (strong (core t)).concl z = none := by
    simp [dead,mem_dead]
  obtain ⟨w,e,m⟩ := restore_spec (dead t) d ((strong_wf _).mpr v.1)
    (by simpa using s) ms (j ∘ strongWire (core t))
  rw [strong_lax] at m
  exact ⟨⟨w,e,h.2⟩,m⟩

theorem gc_proves (h : WGood t) : WProves (gc t) t.concl := (gc_spec h id).1

theorem corollaryA'' (h : WGood t) :
    ∃ j : (gc t).Wire ↪ t.Wire, Set.range j = Hub t.concl (Ilax t) ∅ ∧
      CP t = lax (gc t) j := by
  obtain ⟨k,e,c⟩ := (excise_spec h (ε_core t)).2.2
  refine ⟨(gcWire t).toEmbedding.trans k,?_,c.trans (gc_spec h k).2.symm⟩
  change Set.range (k ∘ gcWire t) = _
  rw [Set.range_comp,Equiv.range_eq_univ,Set.image_univ,e]
