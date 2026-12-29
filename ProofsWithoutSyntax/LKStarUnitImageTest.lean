import ProofsWithoutSyntax.LKStarUnitImageList

/-! G7c. The global join test and the per-witness unit test. -/

namespace PWS.LKStar.Units.Image

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Image

variable {V W ι : Type} {A B : Formula} {G : SimpleGraph V}
  {P Q : V → Path → Prop} {S : Set V}

/-- Only branching matters to the G6 join and component functions.
No change to the actual proposition, labels or vertex map is involved. -/
def shape : Formula → LKStar.Formula
  | .lit n b => .lit n b
  | .top | .bot => .lit 0 false
  | .conj A B => .conj (shape A) (shape B)
  | .disj A B => .disj (shape A) (shape B)

/-- Visit the two sides of each connected component independently.
Testing at every representative avoids having to choose representatives. -/
def UnitsOK (G : SimpleGraph V) : Formula → (V → Path → Prop) → Prop
  | .lit .., _ => True
  | .top, P => (hit P).Subsingleton
  | .bot, P => ∀ x, x ∉ hit P
  | .disj A B, P => UnitsOK G A (down P false) ∧ UnitsOK G B (down P true)
  | .conj A B, P => ∀ x ∈ hit P,
      UnitsOK G A (down (keepOn P (block G (hit P) x)) false) ∧
      UnitsOK G B (down (keepOn P (block G (hit P) x)) true)

def Check (G : SimpleGraph V) (A : Formula) (P : V → Path → Prop) :=
  Test G (shape A) P ∧ UnitsOK G A P

lemma UnitsOK.mono (h : UnitsOK G A P) (d : ∀ ⦃x s⦄, Q x s → P x s) : UnitsOK G A Q := by
  have sub : hit Q ⊆ hit P := fun _ ⟨s,m⟩ => ⟨s,d m⟩
  induction A generalizing P Q with
  | lit => trivial
  | top => rw [UnitsOK] at h ⊢; exact fun _ a _ b => h (sub a) (sub b)
  | bot => exact fun x hx => h x (sub hx)
  | disj A B i j =>
    rw [UnitsOK] at h ⊢
    exact ⟨i h.1 (fun _ _ a => d a) (fun _ ⟨s,m⟩ => ⟨s,d m⟩),
      j h.2 (fun _ _ a => d a) (fun _ ⟨s,m⟩ => ⟨s,d m⟩)⟩
  | conj A B i j =>
    rw [UnitsOK] at h ⊢
    intro x m
    have r := h x (sub m)
    have f (b) : ∀ ⦃y s⦄, down (keepOn Q (block G (hit Q) x)) b y s →
        down (keepOn P (block G (hit P) x)) b y s :=
      fun _ _ a => ⟨Together.mono a.1 sub,d a.2⟩
    exact ⟨i r.1 (f false) (fun _ ⟨s,m⟩ => ⟨s,f false m⟩),
      j r.2 (f true) (fun _ ⟨s,m⟩ => ⟨s,f true m⟩)⟩

lemma UnitsOK.empty (e : ∀ x, x ∉ hit P) : UnitsOK G A P := by
  induction A generalizing P with
  | lit => trivial
  | top => exact fun _ h => (e _ h).elim
  | bot => exact e
  | conj => exact fun _ h => (e _ h).elim
  | disj A B i j =>
    rw [UnitsOK]
    exact ⟨i (fun x m => e x (hit_down m)),j (fun x m => e x (hit_down m))⟩

lemma Check.keep (t : Check G A P) (c : ClosedIn G (hit P) S) : Check G A (keepOn P S) :=
  ⟨t.1.keep c,t.2.mono (fun _ _ m => m.2)⟩

lemma UnitsOK.map {H : SimpleGraph W} {F : W → Path → Prop}
    (e : V ≃ W) (a : ∀ x y, G.Adj x y ↔ H.Adj (e x) (e y))
    (p : ∀ x s, P x s ↔ F (e x) s) (t : UnitsOK G A P) : UnitsOK H A F := by
  induction A generalizing P F with
  | lit => trivial
  | top =>
    rw [UnitsOK] at t ⊢
    intro x m y n
    obtain ⟨x,rfl⟩ := e.surjective x
    obtain ⟨y,rfl⟩ := e.surjective y
    exact congrArg e (t ((hit_map e p x).mpr m) ((hit_map e p y).mpr n))
  | bot =>
    rw [UnitsOK] at t ⊢
    intro x m
    obtain ⟨x,rfl⟩ := e.surjective x
    exact t _ ((hit_map e p x).mpr m)
  | disj A B i j =>
    rw [UnitsOK] at t ⊢
    exact ⟨i (fun x s => p x (false :: s)) t.1,j (fun x s => p x (true :: s)) t.2⟩
  | conj A B i j =>
    rw [UnitsOK] at t ⊢
    intro x m
    obtain ⟨x,rfl⟩ := e.surjective x
    have r := t x ((hit_map e p x).mpr m)
    have eq (y) : y ∈ block G (hit P) x ↔ e y ∈ block H (hit F) (e x) := by
      refine ⟨?_,fun h => Together.back e a p h⟩
      intro h S c z
      exact h (e ⁻¹' S) (fun u v m n b =>
        c ((hit_map e p u).mp m) ((hit_map e p v).mp n) ((a _ _).mp b)) z
    exact ⟨i (fun y s => and_congr (eq y) (p y (false :: s))) r.1,
      j (fun y s => and_congr (eq y) (p y (true :: s))) r.2⟩

/-- The entire component of x is still available after restricting
to an ancestor component. -/
lemma together_keep {x y : V} (h : Together G (hit P) x y)
    (c : ClosedIn G (hit P) S) (m : x ∈ S) : Together G (hit (keepOn P S)) x y :=
  (h.restrict m c).mono (fun _ k => hit_keep.mpr ⟨k.2,k.1⟩)

lemma UnitsOK.part {R : V → Path → Prop} {x : V}
    (t : UnitsOK G (conj A B) P) (m : x ∈ hit P)
    (c : ClosedIn G (hit R) (hit P)) (d : ∀ ⦃u s⦄, u ∈ hit P → R u s → P u s) :
    UnitsOK G A (down (keepOn R (block G (hit R) x)) false) ∧
    UnitsOK G B (down (keepOn R (block G (hit R) x)) true) := by
  have k : ∀ ⦃y s⦄, keepOn R (block G (hit R) x) y s →
      keepOn P (block G (hit P) x) y s := by
    rintro y s ⟨(h : Together G (hit R) x y),a⟩
    exact ⟨(h.restrict m c).mono Set.inter_subset_right,d (h _ c m) a⟩
  rw [UnitsOK] at t
  exact ⟨(t _ m).1.mono (fun _ _ a => k a),(t _ m).2.mono (fun _ _ a => k a)⟩

lemma UnitsOK.merge (a : UnitsOK G (conj A B) P) (b : UnitsOK G (conj A B) Q)
    (d : ∀ u ∈ hit P, ∀ v ∈ hit Q, ¬ G.Adj u v) (n : ∀ u ∈ hit P, u ∉ hit Q) :
    UnitsOK G (conj A B) (combine P Q) := by
  rw [UnitsOK]
  intro x m
  rcases hit_combine.mp m with h|h
  · apply a.part h
    · exact fun u v _ k e p => (hit_combine.mp k).resolve_right (fun q => d u p v q e)
    · exact fun u s p r => Or.resolve_right r (fun q => n u p ⟨s,q⟩)
  · apply b.part h
    · exact fun u v _ k e q => (hit_combine.mp k).resolve_left (fun p => d v p u q e.symm)
    · exact fun u s q r => Or.resolve_left r (fun p => n u ⟨s,p⟩ q)

end PWS.LKStar.Units.Image
