import ProofsWithoutSyntax.LKStarM

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Marked

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm

variable {ι κ : Type}

open PWS.LKStar.Graph

variable {Γ Δ : ASeq} {N M : Drawing ι} {S : Set Addr} {K J : Set ι}
  {t p q : MPT} {x y z : Addr} {A B : Formula} {r : URule} {f : t.Wire → ι}
  {g k : Graph ι} {name : ι → ℕ}

variable {D E : Set (Token ι)}

def Clear (D : Set (Token ι)) (K : Set ι) := ∀ ⦃u⦄, u ∈ D → u.1 ∉ K

def Eligible (Γ : ASeq) (N : Drawing ι) (D : Set (Token ι)) (K : Set ι) :=
  Allowed Γ N ∅ K ∧ Clear D K

def pool (Γ : ASeq) (N : Drawing ι) (D : Set (Token ι)) : Set ι :=
  {i | ∃ K, Eligible Γ N D K ∧ i ∈ K}

theorem pool_valid (Γ : ASeq) (N : Drawing ι) (D : Set (Token ι)) :
    Eligible Γ N D (pool Γ N D) := by
  refine ⟨allowed_union (U := {K | Eligible Γ N D K}) (fun _ h => h.1), ?_⟩
  rintro u d ⟨K,h,i⟩
  exact h.2 d i

theorem Eligible.subset_pool (h : Eligible Γ N D K) : K ⊆ pool Γ N D :=
  fun _ i => ⟨K,h,i⟩

theorem pool_greatest (Γ : ASeq) (N : Drawing ι) (D : Set (Token ι)) :
    IsGreatest {K | Eligible Γ N D K} (pool Γ N D) :=
  ⟨pool_valid _ _ _, fun _ h => Eligible.subset_pool h⟩

def harvest (Γ : ASeq) (N : Drawing ι) (D : Set (Token ι)) := cut N (pool Γ N D)
def sem (t : MPT) (f : t.Wire → ι) := harvest t.concl (lax t f) (forced t f)

def markedCP (t : MPT) := sem t id

theorem sem_embed (p : WPT) (j : p.Wire → ι) :
    sem (embed p) (j ∘ embWire p) = collected p j ∅ := by
  simp [sem,harvest,embed_concl,embed_lax,forced_embed,pool,Eligible,Clear,Hub,collected]

theorem ordinaryCP (p : WPT) : sem (embed p) (embWire p) = Weak.CP p := sem_embed p id

def marks : List Addr → MPT → MPT
  | [], p => p
  | x :: l, p => .mark x (marks l p)

def markWire : (l : List Addr) → (t : MPT) → (marks l t).Wire ≃ t.Wire
  | [], _ => Equiv.refl _
  | _ :: l, p => markWire l p

@[simp] lemma marks_concl (l : List Addr) (t : MPT) : (marks l t).concl = t.concl := by
  induction l <;> simp [marks,MPT.concl, *]

@[simp] lemma marks_wf (l : List Addr) (t : MPT) :
    (marks l t).WF ↔ t.WF ∧ ∀ x ∈ l, t.concl x ≠ none := by
  induction l <;> simp [marks,MPT.WF, *,and_left_comm,and_comm]

lemma lax_marks (l : List Addr) (t : MPT) (f : t.Wire → ι) :
    lax (marks l t) (f ∘ markWire l t) = lax t f := by
  induction l with
  | nil => rfl
  | cons _ _ ih => exact ih

def passing (N : Drawing ι) (S : Set Addr) : Set (Token ι) :=
  {u | ∃ z ∈ S, u ∈ endsAt N z}

lemma forced_marks (l : List Addr) (t : MPT) (f : t.Wire → ι) :
    forced (marks l t) (f ∘ markWire l t) = forced t f ∪ passing (lax t f) {z | z ∈ l} := by
  induction l with
  | nil => simp [marks,markWire,passing]; rfl
  | cons x l ih =>
    change forced (marks l t) (f ∘ markWire l t) ∪ {u | u ∈ endsAt (lax (marks l t)
      (f ∘ markWire l t)) x} = _
    rw [ih,lax_marks]
    ext u
    simp [passing]
    grind

/-- Enumerate just the live roots of an arbitrary forced set. -/
def select (p : WPT) (S : Set Addr) : List Addr :=
  ((candidates p).filter fun z => z ∈ S ∧ p.concl z ≠ none).toList

@[simp] lemma mem_select (p : WPT) (S : Set Addr) (z : Addr) :
    z ∈ select p S ↔ z ∈ S ∧ p.concl z ≠ none := by
  simp only [select,Finset.mem_toList,Finset.mem_filter]
  exact ⟨And.right,fun h => ⟨covered h.2,h⟩⟩

lemma select_good {p : WPT} (h : WGood p) (S : Set Addr) : MGood (marks (select p S) (embed p)) := by
  simpa [MGood] using (show p.WF ∧ Incomp p.concl from h)

lemma eligible_passing {p : WPT} (h : p.WF) (j : p.Wire → ι) {l : List Addr}
    (hl : ∀ z, p.concl z ≠ none → (z ∈ l ↔ z ∈ S)) :
    Eligible p.concl (Weak.lax p j) (passing (Weak.lax p j) {z | z ∈ l}) K ↔
    Allowed p.concl (Weak.lax p j) S K := by
  constructor
  · rintro ⟨a,d⟩ z A g hz
    refine ⟨(a hz).1,?_⟩
    rintro ⟨u,m⟩ s
    obtain ⟨w,i⟩ := keep_token.mp m
    exact d (u := u) ⟨z,(hl z hz.live).mpr s,by simpa [endsAt,hz.2] using w⟩ i
  · intro a
    refine ⟨fun _ _ _ e => ⟨(a e).1,by simp⟩,?_⟩
    rintro u ⟨z,m,w⟩ i
    have n := Weak.has_end_here h w
    obtain ⟨A,g,e⟩ := Weak.slot_of h j n
    exact (a e).2 ⟨u,keep_token.mpr ⟨by simpa [endsAt,e.2] using w,i⟩⟩ ((hl z n).mp m)

theorem sem_marks {p : WPT} (h : p.WF) (j : p.Wire → ι) {l : List Addr}
    (hl : ∀ z, p.concl z ≠ none → (z ∈ l ↔ z ∈ S)) :
    sem (marks l (embed p)) ((j ∘ embWire p) ∘ markWire l (embed p)) = collected p j S := by
  unfold sem harvest collected
  rw [marks_concl,forced_marks,forced_embed,Set.empty_union,lax_marks,embed_lax,embed_concl]
  simp only [pool,Hub,eligible_passing h j hl]

theorem conclusion_marks {p : WPT} (h : WGood p) (S : Set Addr) :
    sem (marks (select p S) (embed p)) (embWire p ∘ markWire (select p S) (embed p)) =
      cut (Weak.Ilax p) (Hub p.concl (Weak.Ilax p) S) :=
  sem_marks h.1 id (fun z hz => by simp [hz])
