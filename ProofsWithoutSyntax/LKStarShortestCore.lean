import ProofsWithoutSyntax.LKStarShortestSize

/-!
# Minimum derivation length over a fixed strict combinatorial proof

All lengths count every axiom and inference. The Boolean parameter is
true when Mix is available. Exchange of addresses has no cost.
-/

namespace PWS.LKStar.Shortest
open Perm Weak Weak.Full Image
open MixFree (nodes wMixes coreMixes)

variable {Γ : ASeq} {u v : WPT} {t : PT} {ι : Type}

lemma embed (h : WProves u Γ) : FProves (ofW u) Γ :=
  ⟨ofW_wf h.1,(ofW_concl h.1).trans h.2.1,h.2.2⟩

lemma embed_size (u : WPT) : size (ofW u) = nodes u := by
  induction u <;> simp_all [ofW,ofM,Marked.embed,size,nodes]

lemma strong_size (t : PT) : nodes (strong t) = t.nodes := by
  induction t <;> simp_all [nodes,strong,PT.nodes]

lemma weak_account (h : WProves u Γ) :
    nodes u + 1 = width Γ + excess (ofW u) := by
  have a := (account (embed h).1 (ofW_ordinary u)).2
  rw [embed_size,(embed h).2.1] at a
  exact a

/-- With d = 0 count the excess. With d = 1 charge Mix as much as conjunction. -/
def toll (d : ℕ) : WPT → ℕ
  | .ax .. => 0
  | .wk _ _ u => toll d u
  | .un r _ u => toll d u + fee r
  | .and _ u v => toll d u + toll d v + 1
  | .mix u v => toll d u + toll d v + d

lemma toll_eq (d : ℕ) (u : WPT) :
    toll d u = excess (ofW u) + d * wMixes u := by
  induction u <;> simp only [ofW,ofM,Marked.embed,toll,excess,wMixes,Nat.mul_add,
    Nat.mul_zero,Nat.mul_one] at * <;> omega

lemma toll_shift (d : ℕ) (t : PT) (σ : Addr → Addr) :
    toll d (strong (t.readdress σ)) = toll d (strong t) := by
  induction t <;> simp_all only [PT.readdress,strong,toll]

def partToll (d : ℕ) (a : Weak.Part ι) : ℕ :=
  (a.proof.map (fun t => toll d (strong t))).getD 0

variable {d : ℕ} {a b : Weak.Part ι}

lemma part_join (d : ℕ) (a b : Weak.Part ι) :
    partToll d (a.join b) ≤ partToll d a + partToll d b + d := by
  cases a <;> cases b <;> simp [partToll,Weak.Part.join,Weak.Part.proof,strong,toll]

lemma part_pair (d : ℕ) (x : Addr) (a b : Weak.Part ι) :
    partToll d (a.pair x b) ≤ partToll d a + partToll d b + 1 := by
  cases a <;> cases b <;> simp [partToll,Weak.Part.pair,Weak.Part.proof,strong,toll]

lemma part_rise (d : ℕ) (x : Addr) (j : ℕ) (a : Weak.Part ι) :
    partToll d (a.rise x j) = partToll d a := by
  cases a <;> simp [partToll,Weak.Part.rise,Weak.Part.proof,toll_shift]

lemma part_unary (d : ℕ) (x : Addr) (r : URule) (a : Weak.Part ι) :
    partToll d (a.unary r x) ≤ partToll d a + fee r := by
  cases a <;> simp [partToll,Weak.Part.unary,Weak.Part.proof,strong,toll]

lemma part_rebuild (d : ℕ) (x : Addr) (r : URule) (Γ : ASeq) (a : Weak.Part ι) :
    partToll d (a.rebuild r x Γ) ≤ partToll d a + fee r := by
  cases r <;> simp only [Weak.Part.rebuild] <;> split_ifs <;>
    first
    | exact part_unary _ _ _ _
    | apply (part_unary ..).trans; exact Nat.add_le_add_left (show 1 ≤ 2 by decide +kernel) _
    | rw [part_rise]; omega
    | omega

/-- The estimate also holds under an arbitrary set of deletion requests. -/
theorem prune_bound (hd : d ≤ 1) (u : WPT) (f : u.Wire → ι) (S : Set Addr) :
    partToll d (Weak.prune u f S) ≤ toll d u := by
  induction u generalizing S with
  | ax => rw [Weak.prune]; split <;> exact le_refl 0
  | wk _ _ _ ih => exact ih f S
  | un _ _ _ ih =>
    rw [Weak.prune,toll]
    exact (part_rebuild ..).trans (Nat.add_le_add_right (ih ..) _)
  | mix l r il ir =>
    rw [Weak.prune,toll]
    exact (part_join ..).trans (Nat.add_le_add_right (Nat.add_le_add (il ..) (ir ..)) _)
  | and x l r il ir =>
    simp only [Weak.prune,toll]
    split
    · exact (part_join ..).trans (Nat.add_le_add (Nat.add_le_add (il ..) (ir ..)) hd)
    split
    · exact (part_join ..).trans (Nat.add_le_add (Nat.add_le_add (il ..) (ir ..)) hd)
    exact (part_pair ..).trans (Nat.add_le_add_right (Nat.add_le_add (il ..) (ir ..)) _)

lemma toll_gc (hd : d ≤ 1) (u : WPT) : toll d (gc u) ≤ toll d u := by
  have p := prune_bound hd u id ∅
  unfold partToll at p
  rw [show (Weak.prune u id ∅).proof = some (core u) from ε_core u] at p
  have r (l : List Addr) (v : WPT) : toll d (restore u.concl l v) = toll d v := by
    induction l generalizing v with
    | nil => rfl
    | cons x l ih => exact ih (put u.concl x v)
  rw [gc,r]
  exact p

/-- Excision and restoring precisely the unhit roots never increases size. -/
theorem gc_bound (h : WProves u Γ) : nodes (gc u) ≤ nodes u := by
  have e := toll_gc (d:=0) (by decide +kernel) u
  simp only [toll_eq,Nat.zero_mul,Nat.add_zero] at e
  have i := weak_account h
  have j := weak_account h.gc
  omega

/-- A second lower bound tracks Mix occurrences created by excision. -/
theorem gc_mix_bound (h : WProves u Γ) :
    nodes (gc u) + coreMixes u ≤ nodes u + wMixes u := by
  have e := toll_gc (d:=1) (by decide +kernel) u
  simp only [toll_eq,Nat.one_mul] at e
  have m : wMixes (gc u) = coreMixes u := by
    rw [gc,MixFree.wMixes_restore,MixFree.wMixes_strong]; rfl
  have i := weak_account h
  have j := weak_account h.gc
  omega

lemma gc_size (u : WPT) : nodes (gc u) = (core u).nodes + (dead u).length := by
  have r (l : List Addr) (v : WPT) : nodes (restore u.concl l v) = nodes v + l.length := by
    induction l generalizing v with
    | nil => rfl
    | cons x l ih =>
      simp only [restore,ih,put,nodes,List.length_cons]
      omega
  rw [gc,r,strong_size]

lemma gc_core (h : WProves u Γ) : core (gc u) = core u := by
  rw [gc,Image.core_restore,Image.core_strong (core_proves h.good).1]

lemma gc_iso (h : WProves u Γ) :
    (Weak.toCombinatorialProof h).toData.Iso (Weak.toCombinatorialProof h.gc).toData := by
  rw [Weak.annalsIso_iff_hubIso h h.gc,MixFree.hubIso_iff_core_perm h h.gc,gc_core h]
  exact .refl _

lemma gc_size_eq (h : WProves u Γ) (k : WProves v Γ) (i : Weak.HubIso u v) :
    nodes (gc u) = nodes (gc v) := by
  have c := k.2.1.trans h.2.1.symm
  have j := (i.core_iso h.good k.good c).1
  rw [gc_size,gc_size,(i.core_perm h.good k.good c).nodes,dead_eq c j]

/-- Use true for either calculus with Mix and false for its Mix-free fragment. -/
def Allows (mix : Bool) (m : ℕ) := mix = true ∨ m = 0

def weakLengths (mix : Bool) (X : Annals Γ) : Set ℕ :=
  {n | ∃ (u : WPT) (h : WProves u Γ), Allows mix (wMixes u) ∧
       X.toData.Iso (Weak.toCombinatorialProof h).toData ∧ nodes u = n}

def fullLengths (mix : Bool) (X : Annals Γ) : Set ℕ :=
  {n | ∃ (p : FPT) (h : FProves p Γ) (o : p.Ordinary), Allows mix (fMixes p) ∧
       X.toData.Iso (Full.toCombinatorialProof h o).toData ∧ size p = n}

def strongLengths (mix : Bool) (X : Annals Γ) : Set ℕ :=
  {n | ∃ (t : PT) (h : Proves t Γ), Allows mix (MixFree.mixes t) ∧
       X.toData.Iso (strongProof h).toData ∧ t.nodes = n}

variable {mix : Bool} {X : Annals Γ} {n : ℕ}

theorem weak_subset_full (mix : Bool) (X : Annals Γ) :
    weakLengths mix X ⊆ fullLengths mix X := by
  rintro _ ⟨u,h,m,i,rfl⟩
  refine ⟨_,embed h,ofW_ordinary u,by rw [fMixes_ofW]; exact m,?_,embed_size u⟩
  exact iso_trans i (iso_symm
    (Full.toCombinatorialProof_indep (embed h) (ofW_ordinary u) h (LaxEq.refl _)))

theorem full_lower (e : n ∈ fullLengths mix X) : width Γ ≤ n + 1 := by
  obtain ⟨p,h,o,_,_,rfl⟩ := e
  exact (Nat.le_add_right _ _).trans (root_bound h o)

/-- On LK* every representative has the same length, even with a Mix restriction. -/
theorem strong_constant (h : Proves t Γ) (i : X.toData.Iso (strongProof h).toData)
    (m : Allows mix (MixFree.mixes t)) :
    strongLengths mix X = {t.nodes} := by
  ext n
  constructor
  · rintro ⟨s,k,_,j,rfl⟩
    have w := (Weak.annalsIso_iff_hubIso (strong_proves k) (strong_proves h)).mp
      (iso_trans (iso_symm j) i)
    have e := (MixFree.hubIso_iff_core_perm (strong_proves k) (strong_proves h)).mp w
    rw [core_strong k.1,core_strong h.1] at e
    exact e.nodes
  · intro eq
    exact ⟨t,h,m,i,(Set.mem_singleton_iff.mp eq).symm⟩

/-- Exact weak minimum. The construction uses only the core and the unhit roots.
It is also optimal without Mix whenever the core contains no Mix. -/
theorem weak_minimum (h : WProves u Γ)
    (i : X.toData.Iso (Weak.toCombinatorialProof h).toData)
    (m : Allows mix (coreMixes u)) :
    IsLeast (weakLengths mix X) ((core u).nodes + (dead u).length) := by
  rw [← gc_size]
  constructor
  · refine ⟨_,h.gc,?_,iso_trans i (gc_iso h),rfl⟩
    rw [gc,MixFree.wMixes_restore,MixFree.wMixes_strong]
    exact m
  · rintro _ ⟨v,k,_,j,rfl⟩
    have w := (Weak.annalsIso_iff_hubIso h k).mp (iso_trans (iso_symm i) j)
    rw [gc_size_eq h k w]
    exact gc_bound k

theorem weak_mixfree_lower (h : WProves u Γ)
    (i : X.toData.Iso (Weak.toCombinatorialProof h).toData)
    (e : n ∈ weakLengths false X) :
    (core u).nodes + (dead u).length + coreMixes u ≤ n := by
  obtain ⟨v,k,m,j,rfl⟩ := e
  have w := (Weak.annalsIso_iff_hubIso h k).mp (iso_trans (iso_symm i) j)
  have z : wMixes v = 0 := m.resolve_left (by decide +kernel)
  rw [← gc_size,gc_size_eq h k w,MixFree.coreMixes_eq h k w]
  simpa [z] using gc_mix_bound k

end PWS.LKStar.Shortest
