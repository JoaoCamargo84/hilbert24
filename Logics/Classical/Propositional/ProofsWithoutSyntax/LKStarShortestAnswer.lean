import ProofsWithoutSyntax.LKStarShortestScan

/-!
# Exact minima over a fixed Annals proof

The two public formulas are DP.solve on the graph alone and DP.answer
when a decoding is already given. Neither contains a minimization over
derivations. The finite table is a mathematical specification.
-/
noncomputable section
open scoped Classical
namespace PWS.LKStar.Shortest.DP
open Perm Weak Weak.Full Image

variable {Γ : ASeq} {X : Annals Γ} {ι : Type} {N : NetAt ι} {s : Mode}
  {n m : ℕ} {D : Finset Addr}

def least (T : Finset ℕ) : Option ℕ :=
  if a : T.Nonempty then some (T.min' a) else none

def answer (s : Mode) (X : Annals Γ) (D : Finset Addr) (N : NetAt ι) : Option ℕ :=
  least (scan s Γ D N (budget s.mix X (price Γ N)))

def Exact (S : Set ℕ) : Option ℕ → Prop
  | none => ∀ n, n ∉ S
  | some n => IsLeast S n

lemma Exact.some {S : Set ℕ} {v : Option ℕ} (a : Exact S v) :
    v = .some n ↔ IsLeast S n := by
  cases v with
  | none => exact ⟨fun e => by contradiction,fun h => False.elim (a _ h.1)⟩
  | some m =>
    change IsLeast S m at a
    constructor
    · intro e; cases e; exact a
    · exact fun h => congrArg Option.some (a.unique h)

lemma Exact.none {S : Set ℕ} {v : Option ℕ} (a : Exact S v) :
    v = .none ↔ S = ∅ := by
  cases v with
  | none => exact ⟨fun _ => Set.eq_empty_iff_forall_notMem.mpr a,fun _ => rfl⟩
  | some m =>
    change IsLeast S m at a
    exact ⟨fun e => by contradiction,fun h => False.elim (Set.eq_empty_iff_forall_notMem.mp h _ a.1)⟩

lemma least_exact {S : Set ℕ} {T : Finset ℕ}
    (l : ∀ n ∈ T, n ∈ S) (u : ∀ n ∈ S, ∃ j ∈ T, j ≤ n) : Exact S (least T) := by
  unfold least
  split
  · rename_i b
    refine ⟨l _ (T.min'_mem b),?_⟩
    intro n a
    obtain ⟨j,t,h⟩ := u n a
    exact (Finset.min'_le T j t).trans h
  · rename_i b
    intro n a
    obtain ⟨j,t,_⟩ := u n a
    exact b ⟨j,t⟩

/-- Any valid reconstruction gives an exact answer. The round bound
depends on the graph and target alone. No cutoff is supplied by a user. -/
theorem answer_exact [Finite ι] (hi : Incomp Γ) (eq : (D : Set Addr) = rootsOf Γ)
    (d : Signing X ι) (r : Decodes d.C d.tips N) (s : Mode) :
    Exact (lengths s X) (answer s X D N) := by
  have hf : (rootsOf Γ).Finite := eq ▸ D.finite_toSet
  apply least_exact (fun _ => scan_sound hi hf d r)
  intro n e
  by_cases b : n ≤ budget s.mix X (price Γ N)
  · exact scan_covers hi hf eq d r e b
  obtain ⟨j,l,z⟩ := budget_suffices hi hf (forest_minimum hi hf d r) e
  obtain ⟨k,a,t⟩ := scan_covers hi hf eq d r l z
  exact ⟨k,a,by omega⟩

def Decodable (X : Annals Γ) :=
  ∃ N : NetAt (Quotient X.colouring),
    ∃ d : Signing X (Quotient X.colouring), Decodes d.C d.tips N

lemma decodable_iff (hi : Incomp Γ) (hf : (rootsOf Γ).Finite) : Decodable X ↔ JoinOK X := by
  constructor
  · rintro ⟨N,d,r⟩
    obtain ⟨u,h,_,i,_⟩ := (forest_minimum hi hf d r).1
    exact (weak_image_iff hi hf X).mp ⟨u,h,i⟩
  · intro j
    obtain ⟨d,N,_,r,_⟩ := (reconstruction X hi).mp j
    exact ⟨N,d,r⟩

/-- Choose a decoding of the graph by the G6 join test. Any signing
and any decoding work. No choice of sequent proof enters the definition. -/
def solve (s : Mode) (X : Annals Γ) (hf : (rootsOf Γ).Finite) : Option ℕ :=
  if j : Decodable X then answer s X hf.toFinset (Classical.choose j) else none

theorem solve_exact (hi : Incomp Γ) (hf : (rootsOf Γ).Finite) (s : Mode) (X : Annals Γ) :
    Exact (lengths s X) (solve s X hf) := by
  unfold solve
  split
  · rename_i j
    obtain ⟨d,r⟩ := Classical.choose_spec j
    exact answer_exact hi (by simp) d r s
  · rename_i j
    intro n t
    obtain ⟨p,h,o,_,i,_⟩ := length_iff.mp t
    exact j ((decodable_iff hi hf).mpr ((full_image_iff hi hf X).mp ⟨p,h,o,i⟩))

theorem no_representative (hi : Incomp Γ) (hf : (rootsOf Γ).Finite) :
    solve s X hf = none ↔ lengths s X = ∅ :=
  (solve_exact hi hf s X).none

/-- Exact minimum for LK*W without Mix, including a positive Mix count
in the strong core. -/
theorem weak_mixfree_minimum (hi : Incomp Γ) (hf : (rootsOf Γ).Finite) :
    solve ⟨false,false⟩ X hf = some n ↔ IsLeast (weakLengths false X) n :=
  (solve_exact hi hf ⟨false,false⟩ X).some

/-- Exact minimum for ordinary full LK, with or without Mix. -/
theorem full_minimum (hi : Incomp Γ) (hf : (rootsOf Γ).Finite) (mix : Bool) :
    solve ⟨true,mix⟩ X hf = some n ↔ IsLeast (fullLengths mix X) n :=
  (solve_exact hi hf ⟨true,mix⟩ X).some

end PWS.LKStar.Shortest.DP
