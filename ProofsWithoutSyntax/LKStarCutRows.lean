import ProofsWithoutSyntax.LKStarCutCopies

noncomputable section
open scoped Classical

namespace PWS.LKStar.Atomic

open Image Graph
open Weak (Site target)
open Perm (Addr ASeq)
open Ports (flip)

variable {L R L' R' : Port} {Ω : ASeq}

/-! ## The output rows, occurrence by occurrence -/

variable {z : Addr} {A : Formula}

def leftRel (L R : Port) (u : Ends L R) (x : L.T) := proj L R u = .inl x
def rightRel (L R : Port) (i : L.Hit) (u : Ends L R) (x : R.T) :=
  proj L R u = .inr (i,x)

def many {ι W : Type} (s : Finset ι) (F : ι → W → Path → Prop) (u : W) (t : Path) :=
  ∃ i ∈ s, F i u t

lemma many_preserve {ι W : Type} [Finite W] {G : SimpleGraph W}
    {F : ι → W → Path → Prop} {n : ℕ} (s : Finset ι)
    (d : ∀ i j, i ≠ j → ∀ u ∈ hit (F i), ∀ v ∈ hit (F j), u ≠ v ∧ ¬ G.Adj u v)
    (h : ∀ i, Test G A (F i) ∧ localJoins G A (F i) = n) :
    Test G A (many s F) ∧ localJoins G A (many s F) = s.card * n := by
  induction s using Finset.induction_on with
  | empty =>
    have e : ∀ u, u ∉ hit (many ∅ F) := by simp [hit,many]
    exact ⟨Test.empty e,by rw [localJoins_empty e]; simp⟩
  | @insert i s k ih =>
    have eq : many (insert i s) F = combine (F i) (many s F) := by
      funext u t
      simp [many,combine,or_and_right,exists_or]
    have sep : ∀ u ∈ hit (F i), ∀ v ∈ hit (many s F), u ≠ v ∧ ¬ G.Adj u v := by
      rintro u a v ⟨t,j,b,c⟩
      exact d i j (by rintro rfl; contradiction) u a v ⟨t,c⟩
    have l := fun u m v p => (sep u m v p).2
    have f := fun u m b => (sep u m u b).1 rfl
    rw [eq,localJoins_combine l f,(h i).2,ih.2,Finset.card_insert_of_notMem k,
      Nat.add_mul,Nat.one_mul,Nat.add_comm]
    exact ⟨(h i).1.combine ih.1 l f,rfl⟩

lemma left_copies (h : Frame L R Ω) (ok : Allowed L R) (n : z ≠ L.x) :
    Copies L.g (graphOf L R) (row L.tip z) (leftRel L R) where
  single := fun _ _ _ a b => Sum.inl.inj (a.symm.trans b)
  adj := by
    intro u v x y a b
    unfold leftRel at a b
    rw [adj_def,a,b]
    rfl
  onto := fun _ m => lift_left h ok (fun a => n ((hit_row.mp m).symm.trans a))

lemma right_copies (n : z ≠ R.x) (i : L.Hit) :
    Copies R.g (graphOf L R) (row R.tip z) (rightRel L R i) where
  single := fun _ _ _ a b => congrArg Prod.snd (Sum.inr.inj (a.symm.trans b))
  adj := by
    intro u v x y a b
    unfold rightRel at a b
    rw [adj_def,a,b]
    exact and_iff_right rfl
  onto := fun x m => ⟨cp i x,proj_cp i (fun a => n ((hit_row.mp m).symm.trans a))⟩

lemma separate (L R : Port) (P : R.T → Path → Prop) (i j : L.Hit) (ne : i ≠ j) :
    ∀ u ∈ hit (pull (rightRel L R i) P), ∀ v ∈ hit (pull (rightRel L R j) P),
      u ≠ v ∧ ¬ (graphOf L R).Adj u v := by
  rintro u ⟨_,x,a,_⟩ v ⟨_,y,b,_⟩
  unfold rightRel at a b
  rw [adj_def,a,b]
  exact ⟨fun e => ne (congrArg Prod.fst (Sum.inr.inj (a.symm.trans
    ((congrArg (proj L R) e).trans b)))),fun m => ne m.1⟩

lemma Frame.left_row (h : Frame L R Ω) (n : z ≠ L.x) (m : L.Γ z ≠ none) :
    row h.tip z = pull (leftRel L R) (row L.tip z) := by
  funext u t
  apply propext
  constructor
  · intro a
    cases e : proj L R u with
    | inl x =>
      rw [row,h.left_tip e] at a
      exact ⟨x,e,a⟩
    | inr q =>
      rw [row,h.right_tip e] at a
      have eq : (R.tip q.2).z = z := a.1
      subst z
      exact (h.apart n m (proj_right e).1 (Option.ne_none_iff_exists'.mpr
        ⟨_,(R.tip _).live⟩)).elim
  · rintro ⟨x,e,a⟩
    rw [row,h.left_tip e]
    exact a

lemma Frame.right_row (h : Frame L R Ω) (n : z ≠ R.x) (m : R.Γ z ≠ none) :
    row h.tip z = many Finset.univ (fun i => pull (rightRel L R i) (row R.tip z)) := by
  funext u t
  apply propext
  constructor
  · intro a
    cases e : proj L R u with
    | inl x =>
      rw [row,h.left_tip e] at a
      have eq : (L.tip x).z = z := a.1
      subst z
      exact (h.swap.apart n m (proj_left h e) (Option.ne_none_iff_exists'.mpr
        ⟨_,(L.tip _).live⟩)).elim
    | inr q =>
      rw [row,h.right_tip e] at a
      exact ⟨q.1,Finset.mem_univ _,q.2,e,a⟩
  · rintro ⟨i,_,x,e,a⟩
    rw [row,h.right_tip e]
    exact a

def part (P : Port) (z : Addr) :=
  ((P.Γ z).map (fun A => localJoins P.g A (row P.tip z))).getD 0

lemma part_eq (m : L.Γ z = some A) :
    part L z = localJoins L.g A (row L.tip z) := by simp [part,m]

lemma part_none (m : z ≠ L.x → L.Γ z ≠ none → False) : part L z = 0 := by
  by_cases e : z = L.x
  · rw [e,part_eq L.lit]; rfl
  have a : L.Γ z = none := by by_contra n; exact m e n
  simp [part,a]

theorem frame_row (h : Frame L R Ω) (ok : Allowed L R)
    (l : JoinOK L.X) (r : JoinOK R.X) (m : Ω z = some A) :
    Test (graphOf L R) A (row h.tip z) ∧
    localJoins (graphOf L R) A (row h.tip z) = part L z + L.mult * part R z := by
  rcases h.cover (z:=z) (by simp [m]) with ⟨n,k⟩|⟨n,k⟩
  · have a := (h.left n k).symm.trans m
    rw [h.left_row n k,part_eq a,part_none (h.apart n k),Nat.mul_zero,Nat.add_zero]
    exact copies_preserve (left_copies h ok n) (L.d.rows a) (L.d.test l a)
  · have a := (h.right n k).symm.trans m
    rw [h.right_row n k,part_eq a,part_none (h.swap.apart n k),Nat.zero_add,
      Port.mult,Nat.card_eq_fintype_card,← Finset.card_univ]
    exact many_preserve _ (separate L R _) (fun i =>
      copies_preserve (right_copies n i) (R.d.rows a) (R.d.test r a))

theorem compose_joinOK (h : Frame L R Ω) (ok : Allowed L R)
    (l : JoinOK L.X) (r : JoinOK R.X) : JoinOK (compose h ok) :=
  fun _ _ m => (frame_row h ok l r m).1

end PWS.LKStar.Atomic
