import ProofsWithoutSyntax.LKStarG12PathDemand

/-!
# Frontiers of the tree of subformulas
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Fibres

open PWS.LKStar.Formula Hughes Hughes.Linking
open Perm (Addr ASeq)

variable {κ : Type} [DecidableEq κ] {Γ Δ Ω : ASeq} {c : Addr} {A : Formula}
  {T : Table κ} {w v : Word κ} {x y : Strand κ} {S : List κ}
  {K : Finset Addr} {d : Addr} {full : Bool}

/-- All remaining formula labels are determined by the ancestor order.
The context outside this frontier has the original values. -/
lemma Ranked.front (k : Ranked T Ω c A full w Γ K) (h : Clear Ω c) :
    (∀ z ∈ K, c <:+ z ∧ ∃ D, Γ z = some (conj D D.dual)) ∧
    ∀ z, z ∉ K → Γ z = Ω z := by
  induction k with
  | nil =>
    constructor
    · intro z m
      obtain rfl := Finset.mem_singleton.mp m
      exact ⟨List.suffix_refl _,A,Function.update_self ..⟩
    · intro z n
      exact Function.update_of_ne (fun e => n (Finset.mem_singleton.mpr e)) _ _
  | omitPath _ _ _ ih => exact ih
  | @branch v Θ J z o D E _ m e _ ih =>
    have below := (ih.1 z m).1
    constructor
    · intro u k
      simp only [Finset.mem_insert, Finset.mem_erase] at k
      rcases k with rfl|rfl|⟨n,a⟩
      · exact ⟨below.trans (List.suffix_cons _ _),D,by simp [split]⟩
      · exact ⟨below.trans (List.suffix_cons _ _),E,by simp [split]⟩
      · by_cases i : u = 0 :: z
        · subst u
          exact ⟨below.trans (List.suffix_cons _ _),D,by simp [split]⟩
        by_cases j : u = 1 :: z
        · subst u
          exact ⟨below.trans (List.suffix_cons _ _),E,by simp [split]⟩
        simpa only [split,ite_eq_right n,ite_eq_right i,ite_eq_right j] using ih.1 u a
    · intro u k
      simp only [Finset.mem_insert, Finset.mem_erase,not_or] at k
      by_cases i : u = z
      · subst u
        have eq : Ω z = none := by_contra fun n => h z n below
        simp [split,eq]
      simpa [split,i,k.1,k.2.1] using ih.2 u (fun n => k.2.2 ⟨i,n⟩)
  | @leaf v Θ J z a s b _ m e _ ih =>
    constructor
    · intro u k
      obtain ⟨n,l⟩ := Finset.mem_erase.mp k
      rw [Function.update_of_ne n]
      exact ih.1 u l
    · intro u k
      by_cases i : u = z
      · subst u
        rw [Function.update_self]
        exact (show Ω z = none from by_contra fun n => h z n (ih.1 z m).1).symm
      rw [Function.update_of_ne i]
      exact ih.2 u (fun n => k (Finset.mem_erase.mpr ⟨i,n⟩))

/-- A word annotated solely by the roots of its subformulas and
the contexts used to read the input leaf tests. -/
structure Note (κ : Type) where
  word : Word κ
  labels : ASeq
  roots : List Addr

namespace Note

def InOrder (u : Note κ) (T : Table κ) (Ω : ASeq) (c : Addr) (A : Formula) (full : Bool) : Prop :=
  Ranked T Ω c A full u.word u.labels u.roots.toFinset

def seed (Ω : ASeq) (c : Addr) (A : Formula) : Note κ :=
  ⟨[],Function.update Ω c (some (conj A A.dual)),[c]⟩

def other (u : Note κ) (z : Addr) : List Addr :=
  u.roots.filter fun y => decide (y ≠ z)

def leaf (u : Note κ) (z : Addr) (s : Bool) : Note κ :=
  ⟨.point z s :: u.word,Function.update u.labels z none,u.other z⟩

def fork (u : Note κ) (z : Addr) (o : Bool) (D E : Formula) : Note κ :=
  ⟨.fork z o :: u.word,split u.labels z (conj D D.dual) (conj E E.dual),
    (0::z) :: (1::z) :: u.other z⟩

def veto (u : Note κ) (x : Strand κ) : Note κ :=
  ⟨.veto x :: u.word,u.labels,u.roots⟩

def nodes (u : Note κ) (z : Addr) : List (Note κ) :=
  match u.labels z with
  | some (.conj (.lit _ s) _) => [u.leaf z s, u.leaf z (!s)]
  | some (.conj (.disj D E) _) => [u.fork z false D E]
  | some (.conj (.conj D E) _) => [u.fork z true D E]
  | _ => []

def letters (u : Note κ) (T : Table κ) (S : List κ) (full : Bool) : List (Note κ) :=
  let L := defects T S u.labels u.word
  L.map u.veto ++ if full && !L.isEmpty then [] else u.roots.flatMap u.nodes

omit [DecidableEq κ] in
lemma other_eq (u : Note κ) (z : Addr) :
    (u.other z).toFinset = u.roots.toFinset.erase z := by
  ext y
  simp [other,and_comm]

end Note

end PWS.LKStar.G12.Fibres
