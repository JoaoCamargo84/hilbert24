import ProofsWithoutSyntax.LKStarG12PathDecide

/-!
# G13 E2 and E4: every ranking ends

The criteria of G12 quantify over the orders `Ranked` of the nodes of the cut formula and of
excluded terms. `PathWords` lists them level by level and needs a proof that some level is empty.
Here such a level exists for every table: a node lowers `load`, the number of symbols still in the
frontier, and an exclusion keeps it and shortens the list of terms (`letters_less`). So
`exhausts` gives the bound that `Nat.find` computes, and `decideSaturates` decides the test for all
finite tables without a certificate.
-/

namespace PWS.LKStar.G12.Fibres

open PWS.LKStar.Formula Hughes Hughes.Linking
open Perm (Addr ASeq)

section Measure

noncomputable section
open scoped Classical

variable {κ : Type} [DecidableEq κ] {Ω : ASeq} {c : Addr} {A : Formula}
  {T : Table κ} {S : List κ} {full : Bool} {u p : Note κ}

/-- The number of leaves and connectives. -/
def symbols : Formula → ℕ
  | .lit _ _ => 1
  | .conj D E => symbols D + symbols E + 1
  | .disj D E => symbols D + symbols E + 1

/-- The part of the cut formula that waits at a root of the frontier. -/
def load : Option Formula → ℕ
  | some (.conj D _) => symbols D
  | _ => 0

/-- The symbols left in the frontier. -/
def Note.front (u : Note κ) : ℕ := ∑ z ∈ u.roots.toFinset, load (u.labels z)

def Note.size (T : Table κ) (S : List κ) (u : Note κ) : ℕ ×ₗ ℕ :=
  toLex (u.front,(terms T S u.word).length)

omit [DecidableEq κ] in
lemma leaf_front {z : Addr} {s : Bool} (m : z ∈ u.roots) (l : 0 < load (u.labels z)) :
    (u.leaf z s).front < u.front := by
  unfold Note.front Note.leaf
  rw [Note.other_eq,← Finset.add_sum_erase _ (fun y => load (u.labels y)) (List.mem_toFinset.mpr m)]
  have e : ∑ y ∈ u.roots.toFinset.erase z, load (Function.update u.labels z none y) =
      ∑ y ∈ u.roots.toFinset.erase z, load (u.labels y) :=
    Finset.sum_congr rfl fun y k => by rw [Function.update_of_ne (Finset.ne_of_mem_erase k)]
  change ∑ y ∈ u.roots.toFinset.erase z, load (Function.update u.labels z none y) < _
  omega

omit [DecidableEq κ] in
lemma fork_front {z : Addr} {o : Bool} {D E : Formula} (m : z ∈ u.roots)
    (l : symbols D + symbols E < load (u.labels z)) : (u.fork z o D E).front < u.front := by
  unfold Note.front Note.fork
  simp only [List.toFinset_cons,Note.other_eq]
  rw [← Finset.add_sum_erase _ (fun y => load (u.labels y)) (List.mem_toFinset.mpr m)]
  set K := u.roots.toFinset.erase z
  set Γ := split u.labels z (.conj D D.dual) (.conj E E.dual) with hΓ
  have e₀ : load (Γ (0::z)) = symbols D := by simp [hΓ,load]
  have e₁ : load (Γ (1::z)) = symbols E := by simp [hΓ,load]
  have rest : ∑ y ∈ (K.erase (1::z)).erase (0::z), load (Γ y) ≤ ∑ y ∈ K, load (u.labels y) := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun y k => ?_)) (Finset.sum_le_sum_of_subset
      ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)))
    have a := Finset.ne_of_mem_erase k
    have b := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase k)
    have d := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase k))
    simp [hΓ,split,a,b,d]
  have two : ∑ y ∈ insert (0::z) (insert (1::z) K), load (Γ y) ≤
      load (Γ (0::z)) + (load (Γ (1::z)) + ∑ y ∈ (K.erase (1::z)).erase (0::z), load (Γ y)) := by
    have s : insert (0::z) (insert (1::z) K) =
        insert (0::z) (insert (1::z) ((K.erase (1::z)).erase (0::z))) := by
      ext y
      by_cases a : y = 0::z <;> by_cases b : y = 1::z <;> simp [a,b]
    rw [s,Finset.sum_insert (by simp),Finset.sum_insert (by simp)]
  omega

/-- Every letter lowers the frontier, or keeps it and removes a term. -/
theorem letters_less (h : p ∈ u.letters T S full) : p.size T S < u.size T S := by
  rcases List.mem_append.mp h with h|h
  · obtain ⟨x,m,rfl⟩ := List.mem_map.mp h
    refine Prod.Lex.right _ ?_
    change ((terms T S u.word).filter _).length < _
    exact List.length_filter_lt_length_iff_exists.mpr ⟨x,(List.mem_filter.mp m).1,by simp⟩
  · split at h
    · exact absurd h (by simp)
    obtain ⟨z,m,k⟩ := List.mem_flatMap.mp h
    refine Prod.Lex.left _ _ ?_
    unfold Note.nodes at k
    split at k
    · rename_i s e
      have l : 0 < load (u.labels z) := by rw [e]; simp [load,symbols]
      simp only [List.mem_cons,List.not_mem_nil,or_false] at k
      rcases k with rfl|rfl <;> exact leaf_front m l
    · rename_i D E e
      rw [List.mem_singleton] at k
      subst k
      exact fork_front m (by rw [e]; simp [load,symbols])
    · rename_i D E e
      rw [List.mem_singleton] at k
      subst k
      exact fork_front m (by rw [e]; simp [load,symbols])
    · exact absurd k (by simp)

/-- The words n letters above those of the list. -/
def climb (T : Table κ) (S : List κ) (full : Bool) : ℕ → List (Note κ) → List (Note κ)
  | 0,L => L
  | n+1,L => climb T S full n (L.flatMap fun a => a.letters T S full)

lemma climb_nil (n : ℕ) : climb T S full n [] = [] := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

lemma climb_append (n : ℕ) (L M : List (Note κ)) :
    climb T S full n (L ++ M) = climb T S full n L ++ climb T S full n M := by
  induction n generalizing L M with
  | zero => rfl
  | succ n ih => simp only [climb,List.flatMap_append,ih]

lemma climb_succ (n : ℕ) (L : List (Note κ)) : climb T S full (n+1) L =
    (climb T S full n L).flatMap fun a => a.letters T S full := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    change climb T S full (n+1) (L.flatMap _) = _
    rw [ih]
    rfl

lemma climb_more {n m : ℕ} {L : List (Note κ)} (e : climb T S full n L = []) (h : n ≤ m) :
    climb T S full m L = [] := by
  induction h with
  | refl => exact e
  | step _ ih => rw [Nat.succ_eq_add_one,climb_succ,ih]; rfl

lemma level_climb (n : ℕ) : Note.level T S Ω c A full n = climb T S full n [Note.seed Ω c A] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [climb_succ,← ih]; rfl

lemma climb_ends (u : Note κ) : ∃ n, climb T S full n [u] = [] := by
  induction h : u.size T S using WellFoundedLT.induction generalizing u with
  | ind s ih =>
    subst h
    have key : ∀ L : List (Note κ), (∀ p ∈ L, p.size T S < u.size T S) →
        ∃ n, climb T S full n L = [] := by
      intro L
      induction L with
      | nil => exact fun _ => ⟨0,rfl⟩
      | cons p L i =>
        intro k
        obtain ⟨n,a⟩ := ih _ (k p (by simp)) p rfl
        obtain ⟨m,b⟩ := i fun q m => k q (by simp [m])
        refine ⟨max n m,?_⟩
        rw [show p :: L = [p] ++ L from rfl,climb_append,climb_more a (le_max_left _ _),
          climb_more b (le_max_right _ _)]
        rfl
    obtain ⟨n,e⟩ := key (u.letters T S full) fun p m => letters_less m
    exact ⟨n+1,by simpa [climb] using e⟩

/-- **Some level is empty.** No assumption on the table is needed. -/
theorem exhausts (T : Table κ) (S : List κ) (Ω : ASeq) (c : Addr) (A : Formula) (full : Bool) :
    ∃ n, Exhausted T S Ω c A full n := by
  obtain ⟨n,e⟩ := climb_ends (T:=T) (S:=S) (full:=full) (Note.seed Ω c A)
  exact ⟨n,by unfold Exhausted; rw [level_climb,e]; rfl⟩

end

end Measure

/-! ## The bound is computed -/

variable {κ : Type} [DecidableEq κ] {Ω : ASeq} {c : Addr} {A : Formula} {T : Table κ} {S : List κ}

instance (T : Table κ) (S : List κ) (Ω : ASeq) (c : Addr) (A : Formula) (full : Bool) :
    DecidablePred (Exhausted T S Ω c A full) :=
  fun n => inferInstanceAs (Decidable ((Note.level T S Ω c A full n).isEmpty = true))

/-- The first empty level. -/
def height (T : Table κ) (S : List κ) (Ω : ASeq) (c : Addr) (A : Formula) (full : Bool) : ℕ :=
  Nat.find (exhausts T S Ω c A full)

lemma height_spec (T : Table κ) (S : List κ) (Ω : ASeq) (c : Addr) (A : Formula) (full : Bool) :
    Exhausted T S Ω c A full (height T S Ω c A full) := Nat.find_spec _

/-- All complete rankings. -/
def rankings (T : Table κ) (S : List κ) (Ω : ASeq) (c : Addr) (A : Formula) (full : Bool) :
    List (Word κ) := words T S Ω c A full (height T S Ω c A full)

theorem mem_rankings {full : Bool} {w : Word κ} (all : ∀ i, i ∈ S) (h : Clear Ω c) :
    w ∈ rankings T S Ω c A full ↔ Complete T Ω c A full w :=
  mem_words all h (height_spec ..)

/-- The comparison of rankings is decidable for every finite table. -/
def decideSaturates (all : ∀ i, i ∈ S) (h : Clear Ω c) : Decidable (Saturates T Ω c A) :=
  decideSaturation all h (height_spec T S Ω c A false) (height_spec T S Ω c A true)

end PWS.LKStar.G12.Fibres
