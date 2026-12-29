import ProofsWithoutSyntax.LKStarG6Triangle

namespace PWS.LKStar.Image

open PWS.LKStar.Formula Graph
open Perm (Addr ASeq)
open Weak (Site FG)

namespace Examples

variable {A : Formula} (t : Triangle A)

abbrev target (A : Formula) := listTarget (A :: negs)
noncomputable abbrev given (t : Triangle A) := address (proof t)

lemma roots {z : Addr} (m : target A z ≠ none) :
    z = [0] ∨ z = [1] ∨ z = [2] ∨ z = [3] := by
  have r := ((slots_enum (Δ := A :: negs) (Perm.roots_length _)
    (Perm.nice_roots _).nodup).2 z).mpr m
  change z ∈ ([[0],[1],[2],[3]] : List Addr) at r
  simpa only [List.mem_cons,List.not_mem_nil,or_false] using r

lemma finite (A : Formula) : (rootsOf (target A)).Finite :=
  (List.finite_toSet (Perm.roots (A :: negs).length)).subset
    (fun z m => ((slots_enum (Δ := A :: negs) (Perm.roots_length _)
      (Perm.nice_roots _).nodup).2 z).mpr m)

lemma covers : Covers (given t) := by
  intro z m
  rcases roots m with rfl|rfl|rfl|rfl
  · exact ⟨(none,false),rfl⟩
  · exact ⟨(some (false,false),true),rfl⟩
  · exact ⟨(some (true,false),true),rfl⟩
  · exact ⟨(none,true),rfl⟩

def paths (x : U) (s : Path) : Prop :=
  x.2 = false ∧ fmPath A (t.key (letter x.1)) = s

lemma row_zero : row (given t).h [0] = paths t := by
  funext u s
  change U at u
  rcases u with ⟨x,_|_⟩
  · exact propext ⟨fun h => ⟨rfl,h.2⟩,fun h => ⟨rfl,h.2⟩⟩
  · apply propext
    refine iff_of_false (fun h => ?_) (fun h => Bool.noConfusion h.1)
    rcases x with _|⟨(_|_),i⟩
    · have a : ([3] : Addr) = [0] := h.1
      contradiction
    · have a : ([1] : Addr) = [0] := h.1
      contradiction
    · have a : ([2] : Addr) = [0] := h.1
      contradiction

lemma test_iff : JoinOK (given t) ↔ Test C A (paths t) := by
  constructor
  · intro j
    rw [← row_zero]
    exact j [0] A rfl
  · intro h z B m
    rcases roots (show target A z ≠ none from by simp [m]) with rfl|rfl|rfl|rfl
    · have eq : some A = some B := m
      obtain rfl := Option.some.inj eq
      rw [row_zero]
      exact h
    · have eq : some (lit 0 true) = some B := m
      obtain rfl := Option.some.inj eq
      trivial
    · have eq : some (lit 1 true) = some B := m
      obtain rfl := Option.some.inj eq
      trivial
    · have eq : some (lit 2 true) = some B := m
      obtain rfl := Option.some.inj eq
      trivial

abbrev endPQ (a i : Bool) : U := (some (a,i),false)
abbrev center : U := (none,false)

lemma in_pq {x : U} :
    x ∈ hit (down (paths lhs) false) ↔ ∃ a i, x = endPQ a i := by
  rcases x with ⟨_|⟨(_|_),i⟩,s⟩
  · change (∃ p, s = false ∧ [true] = false :: p) ↔ _
    simp [endPQ]
  · change (∃ p, s = false ∧ [false,false] = false :: p) ↔ _
    simp [endPQ]
  · change (∃ p, s = false ∧ [false,true] = false :: p) ↔ _
    simp [endPQ]

lemma in_r {x : U} :
    x ∈ hit (down (paths lhs) true) ↔ x = center := by
  rcases x with ⟨_|⟨(_|_),i⟩,s⟩
  · change (∃ p, s = false ∧ [true] = true :: p) ↔ _
    simp [center]
  · change (∃ p, s = false ∧ [false,false] = true :: p) ↔ _
    simp [center]
  · change (∃ p, s = false ∧ [false,true] = true :: p) ↔ _
    simp [center]

lemma in_side {x : U} {b : Bool} :
    x ∈ hit (down (down (paths lhs) false) b) ↔ ∃ i, x = endPQ b i := by
  rcases x with ⟨_|⟨(_|_),i⟩,s⟩
  · change (∃ p, s = false ∧ [true] = false :: b :: p) ↔ _
    simp [endPQ]
  · change (∃ p, s = false ∧ [false,false] = false :: b :: p) ↔ _
    simp [endPQ,and_comm]
  · change (∃ p, s = false ∧ [false,true] = false :: b :: p) ↔ _
    simp [endPQ,and_comm]

lemma outer : Join C (paths lhs) := by
  constructor
  · rintro (_|_) x hx
    · obtain ⟨a,i,rfl⟩ := in_pq.mp hx
      exact ⟨center,in_r.mpr rfl,rfl,rfl,trivial⟩
    · obtain rfl := in_r.mp hx
      exact ⟨endPQ false false,in_pq.mpr ⟨_,_,rfl⟩,rfl,rfl,trivial⟩
  · intro x hx y hy _
    obtain ⟨a,i,rfl⟩ := in_pq.mp hx
    obtain rfl := in_r.mp hy
    exact ⟨rfl,rfl,trivial⟩

lemma inner : Join C (down (paths lhs) false) := by
  constructor
  · intro a x hx
    obtain ⟨i,rfl⟩ := in_side.mp hx
    exact ⟨endPQ (!a) i,in_side.mpr ⟨i,rfl⟩,rfl,rfl,by cases a <;> decide,rfl⟩
  · intro x hx y hy m
    obtain ⟨i,rfl⟩ := in_side.mp hx
    obtain ⟨j,rfl⟩ := in_side.mp hy
    let S := {x | ∃ a, x = endPQ a i}
    have closed : ClosedIn C (hit (down (paths lhs) false)) S := by
      intro u v hu hv e q
      obtain ⟨a,rfl⟩ := q
      obtain ⟨b,k,rfl⟩ := in_pq.mp hv
      have eq : i = k := e.2.2.2
      exact ⟨b,by rw [eq]⟩
    obtain ⟨b,k⟩ := m S closed ⟨false,rfl⟩
    have eq : j = i := by simpa [endPQ] using congrArg (fun x : U =>
      (x.1.getD (false,false)).2) k
    exact ⟨rfl,rfl,by decide,eq.symm⟩

theorem left_ok : JoinOK (given lhs) :=
  (test_iff lhs).mpr ⟨outer,⟨inner,trivial,trivial⟩,trivial⟩

/-- The path p₁–r–q₂ is inside the top conjunction. The required
edge p₁–q₂ is absent. -/
theorem right_fails : ¬ JoinOK (given rhs) := by
  intro h
  have j : Join C (paths rhs) := ((test_iff rhs).mp h).1
  have p : endPQ false false ∈ hit (down (paths rhs) false) := ⟨[],rfl,rfl⟩
  have q : endPQ true true ∈ hit (down (paths rhs) true) := ⟨[false],rfl,rfl⟩
  have r : center ∈ hit (paths rhs) := ⟨[true,true],rfl,rfl⟩
  have conn : Together C (hit (paths rhs)) (endPQ false false) (endPQ true true) :=
    fun _ c m => c r (hit_down q) ⟨rfl,rfl,trivial⟩
      (c (hit_down p) r ⟨rfl,rfl,trivial⟩ m)
  exact Bool.noConfusion (j.full _ p _ q conn).2.2.2

theorem left_realized :
    ∃ p : Deriv (L :: negs), (proof lhs).toData.Iso (toCombinatorialProof p).toData :=
  (list_image_iff _).mpr ⟨covers lhs,left_ok⟩

theorem left_full :
    ∃ (p : Weak.Full.FPT) (hp : Weak.Full.FProves p (target L)) (op : p.Ordinary),
      (given lhs).toData.Iso (Weak.Full.toCombinatorialProof hp op).toData :=
  (full_image_iff (list_incomp _) (finite _) _).mpr left_ok

theorem right_rejected :
    ¬ ∃ (p : Weak.Full.FPT) (hp : Weak.Full.FProves p (target D)) (op : p.Ordinary),
      (given rhs).toData.Iso (Weak.Full.toCombinatorialProof hp op).toData :=
  fun w => right_fails ((full_image_iff (list_incomp _) (finite _) _).mp w)

theorem right_rejected_list :
    ¬ ∃ p : Deriv (D :: negs), (proof rhs).toData.Iso (toCombinatorialProof p).toData :=
  fun w => right_fails ((list_image_iff _).mp w).2

end Examples

end PWS.LKStar.Image
