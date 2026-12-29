import ProofsWithoutSyntax.LKStarG11RawSlim
import ProofsWithoutSyntax.LKStarG11UnitSlim

/-! # G13 A1: the least raw families

`Least P 𝓜 n` says that n is the least length of a part of `𝓜` with the property `P`. Lists may
repeat a member, and a list with repetitions is longer than its set of members, so the least
length is the least number of schemes.

* `raw_eight`: seven of the eight schemes `rawFamily` present with Mix, and no six do.
* `raw_ten`: the same for the ten schemes `mixlessRaw`, with and without Mix.
* `raw_twelve`: with units nine of the twelve schemes present, and no eight do. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G13

/-- `n` is the least length of a list of members of `𝓜` with the property `P`. -/
def Least {α : Type*} (P : List α → Prop) (𝓜 : List α) (n : ℕ) : Prop :=
  (∃ 𝓝 : List α, 𝓝 ⊆ 𝓜 ∧ 𝓝.length = n ∧ P 𝓝) ∧
    ∀ 𝓝 : List α, 𝓝 ⊆ 𝓜 → P 𝓝 → n ≤ 𝓝.length

theorem Least.unique {α : Type*} {P : List α → Prop} {𝓜 : List α} {m n : ℕ}
    (a : Least P 𝓜 m) (b : Least P 𝓜 n) : m = n := by
  obtain ⟨⟨𝓐,sa,rfl,pa⟩,la⟩ := a
  obtain ⟨⟨𝓑,sb,rfl,pb⟩,lb⟩ := b
  exact le_antisymm (la _ sb pb) (lb _ sa pa)

/-- A list that contains the values of an injective map on a list without repetitions is at least
as long. -/
lemma length_le {α β : Type*} [DecidableEq α] {f : α → β} {l : List α} {𝓝 : List β} (n : l.Nodup)
    (i : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) (h : ∀ a ∈ l, f a ∈ 𝓝) : l.length ≤ 𝓝.length := by
  have m : (l.map f).Nodup := List.Nodup.map_on i n
  calc l.length = (l.map f).toFinset.card := by rw [List.toFinset_card_of_nodup m,List.length_map]
    _ ≤ 𝓝.toFinset.card := Finset.card_le_card fun b k => by
      obtain ⟨a,q,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp k)
      exact List.mem_toFinset.mpr (h a q)
    _ ≤ 𝓝.length := List.toFinset_card_le _

end PWS.LKStar.G13

/-! ## Without units -/

namespace PWS.LKStar.Syn

open PWS.LKStar.Formula PWS.LKStar.Perm PWS.LKStar.Weak.Full PWS.LKStar.Weak.Full.Val

variable {𝓝 : List RawScheme} {mf : Bool}

/-- The first ordinary rule and the polarity on the right separate the exchanges and deletions. -/
def sign : OT × OT → ℕ
  | (.un _ _ (.and _ (.wk ..) _),_) => 1
  | (.un _ _ (.and _ (.and ..) _),_) => 2
  | (.and _ (.wk ..) _,.wk _ _ (.wk _ (.lit _ true) _)) => 3
  | (.and _ (.wk ..) _,.wk _ _ (.wk _ (.lit _ false) _)) => 4
  | (.and _ (.hole ..) _,.wk _ _ (.wk _ (.lit _ true) _)) => 5
  | (.and _ (.hole ..) _,.wk _ _ (.wk _ (.lit _ false) _)) => 6
  | _ => 0

def RN.num : RN → ℕ
  | .exch true => 1
  | .exch false => 2
  | .del true true => 3
  | .del true false => 4
  | .del false true => 5
  | .del false false => 6
  | _ => 0

lemma sign_num {n : RN} (h : ¬ n.Extra) (π : n.raw.Param) :
    sign (n.raw.lhs π,n.raw.rhs π) = n.num := by
  rcases n with s | ⟨s,β⟩ | s | s
  · cases s <;> rfl
  · cases s <;> cases β <;> rfl
  · exact (h trivial).elim
  · exact (h trivial).elim

lemma RN.param (n : RN) : Nonempty n.raw.Param := by
  rcases n with s | ⟨s,β⟩ | s | s
  · cases s
    · refine ⟨⟨mk [[],[0,2],[0,3]] [] [],?_⟩⟩
      intro c m
      change c ∈ [_,_] at m
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl | rfl <;> exact List.suffix_refl _
    · refine ⟨⟨mk [[],[1,2],[1,3]] [] [],?_⟩⟩
      intro c m
      change c ∈ [_,_] at m
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl | rfl <;> exact List.suffix_refl _
  · cases s <;> exact ⟨⟨mk [] [] [],fun _ k => nomatch k⟩⟩
  · cases s <;> exact ⟨⟨mk [] [] [],fun _ k => nomatch k⟩⟩
  · cases s <;> exact ⟨⟨mk [] [] [],fun _ k => nomatch k⟩⟩

/-- Different names give different schemes. -/
theorem RN.raw_injective : Function.Injective RN.raw := by
  intro a b e
  by_contra n
  by_cases ha : a.Extra
  · exact raw_ne ha n e
  by_cases hb : b.Extra
  · exact raw_ne hb (Ne.symm n) e.symm
  obtain ⟨π⟩ := a.param
  have k : ∃ π, sign (a.raw.lhs π,a.raw.rhs π) = a.num := ⟨π,sign_num ha π⟩
  rw [e] at k
  obtain ⟨π,k⟩ := k
  rw [sign_num hb] at k
  rcases a with s | ⟨s,β⟩ | s | s
  · rcases b with t | ⟨t,γ⟩ | t | t
    · cases s <;> cases t <;> simp_all [RN.num]
    · cases s <;> cases t <;> cases γ <;> simp_all [RN.num]
    · exact hb trivial
    · exact hb trivial
  · rcases b with t | ⟨t,γ⟩ | t | t
    · cases s <;> cases t <;> cases β <;> simp_all [RN.num]
    · cases s <;> cases t <;> cases β <;> cases γ <;> simp_all [RN.num]
    · exact hb trivial
    · exact hb trivial
  · exact ha trivial
  · exact ha trivial

/-- A presenting part of the ten schemes has at least seven members. -/
theorem raw_bound (sub : 𝓝 ⊆ mixlessRaw) (P : RawPresents mf 𝓝) : 7 ≤ 𝓝.length := by
  have need {n : RN} (h : ¬ n.Extra) : n.raw ∈ 𝓝 := by
    by_contra k
    exact (raw_answer mf n).2 h _ sub k P
  obtain ⟨n,x,m⟩ : ∃ n : RN, n.Extra ∧ n.raw ∈ 𝓝 := by
    by_contra k
    push Not at k
    exact raw_star_or sub (fun s => k _ trivial) (fun s => k _ trivial) mf P
  refine G13.length_le (f := RN.raw) (l := slimNames n) ?_ (fun a _ b _ e => RN.raw_injective e) ?_
  · rcases n with s | ⟨s,β⟩ | s | s
    · exact x.elim
    · exact x.elim
    · simp [slimNames]
    · simp [slimNames]
  · intro k l
    rcases List.mem_cons.mp l with rfl | l
    · exact m
    · refine need ?_
      simp only [List.mem_cons,List.not_mem_nil,or_false] at l
      rcases l with rfl | rfl | rfl | rfl | rfl | rfl <;> exact id

/-- **A1, ten schemes without units.** The least number is seven, with and without Mix. -/
theorem raw_ten (mf : Bool) : G13.Least (RawPresents mf) mixlessRaw 7 :=
  ⟨⟨_,slim_subset _,slim_length _,slim_presents mf true⟩,fun _ s P => raw_bound s P⟩

/-- **A1, eight schemes without units.** The least number is seven, with Mix. -/
theorem raw_eight : G13.Least (RawPresents false) rawFamily 7 :=
  ⟨⟨_,slim_family true,slim_length _,slim_wide true⟩,
    fun _ s P => raw_bound (fun _ m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (s m))) P⟩

end PWS.LKStar.Syn

/-! ## With units -/

namespace PWS.LKStar.Units.Structural.Syn

open PWS.LKStar PWS.LKStar.Units PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm
open PWS.LKStar.Units.Structural.Weak.Full PWS.LKStar.Units.Structural.Weak.Full.Val

variable {𝓝 : List RawScheme} {mf : Bool}

def sign : OT × OT → ℕ
  | (.un _ _ (.and _ (.wk ..) _),_) => 1
  | (.un _ _ (.and _ (.and ..) _),_) => 2
  | (.and _ (.wk ..) _,.wk _ _ (.wk _ (.lit _ true) _)) => 3
  | (.and _ (.wk ..) _,.wk _ _ (.wk _ (.lit _ false) _)) => 4
  | (.and _ (.hole ..) _,.wk _ _ (.wk _ (.lit _ true) _)) => 5
  | (.and _ (.hole ..) _,.wk _ _ (.wk _ (.lit _ false) _)) => 6
  | (.and _ (.wk ..) _,.wk _ _ .star) => 7
  | (.and _ (.hole ..) _,.wk _ _ .star) => 8
  | _ => 0

def RN.num : RN → ℕ
  | .exch true => 1
  | .exch false => 2
  | .del true true => 3
  | .del true false => 4
  | .del false true => 5
  | .del false false => 6
  | .one true => 7
  | .one false => 8
  | _ => 0

lemma sign_num {n : RN} (h : ¬ n.Extra) (π : n.raw.Param) :
    sign (n.raw.lhs π,n.raw.rhs π) = n.num := by
  rcases n with s | ⟨s,β⟩ | s | s | s
  · cases s <;> rfl
  · cases s <;> cases β <;> rfl
  · exact (h trivial).elim
  · exact (h trivial).elim
  · cases s <;> rfl

lemma RN.param (n : RN) : Nonempty n.raw.Param := by
  rcases n with s | ⟨s,β⟩ | s | s | s
  · cases s
    · refine ⟨⟨mk [[],[0,2],[0,3]] [] [],?_⟩⟩
      intro c m
      change c ∈ [_,_] at m
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl | rfl <;> exact List.suffix_refl _
    · refine ⟨⟨mk [[],[1,2],[1,3]] [] [],?_⟩⟩
      intro c m
      change c ∈ [_,_] at m
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl | rfl <;> exact List.suffix_refl _
  · cases s <;> exact ⟨⟨mk [] [] [],fun _ k => nomatch k⟩⟩
  · cases s <;> exact ⟨⟨mk [] [] [],fun _ k => nomatch k⟩⟩
  · cases s <;> exact ⟨⟨mk [] [] [],fun _ k => nomatch k⟩⟩
  · cases s <;> exact ⟨⟨mk [] [] [],fun _ k => nomatch k⟩⟩

/-- Different names give different schemes. -/
theorem RN.raw_injective : Function.Injective RN.raw := by
  intro a b e
  by_contra n
  by_cases ha : a.Extra
  · exact raw_ne ha n e
  by_cases hb : b.Extra
  · exact raw_ne hb (Ne.symm n) e.symm
  obtain ⟨π⟩ := a.param
  have k : ∃ π, sign (a.raw.lhs π,a.raw.rhs π) = a.num := ⟨π,sign_num ha π⟩
  rw [e] at k
  obtain ⟨π,k⟩ := k
  rw [sign_num hb] at k
  rcases a with s | ⟨s,β⟩ | s | s | s
  · rcases b with t | ⟨t,γ⟩ | t | t | t
    · cases s <;> cases t <;> simp_all [RN.num]
    · cases s <;> cases t <;> cases γ <;> simp_all [RN.num]
    · exact hb trivial
    · exact hb trivial
    · cases s <;> cases t <;> simp_all [RN.num]
  · rcases b with t | ⟨t,γ⟩ | t | t | t
    · cases s <;> cases t <;> cases β <;> simp_all [RN.num]
    · cases s <;> cases t <;> cases β <;> cases γ <;> simp_all [RN.num]
    · exact hb trivial
    · exact hb trivial
    · cases s <;> cases t <;> cases β <;> simp_all [RN.num]
  · exact ha trivial
  · exact ha trivial
  · rcases b with t | ⟨t,γ⟩ | t | t | t
    · cases s <;> cases t <;> simp_all [RN.num]
    · cases s <;> cases t <;> cases γ <;> simp_all [RN.num]
    · exact hb trivial
    · exact hb trivial
    · cases s <;> cases t <;> simp_all [RN.num]

/-- A presenting part of the twelve schemes has at least nine members. -/
theorem raw_bound (sub : 𝓝 ⊆ rawFamily) (P : RawPresents mf 𝓝) : 9 ≤ 𝓝.length := by
  have need {n : RN} (h : ¬ n.Extra) : n.raw ∈ 𝓝 := by
    by_contra k
    exact (raw_answer mf n).2 h _ sub k P
  obtain ⟨n,x,m⟩ : ∃ n : RN, n.Extra ∧ n.raw ∈ 𝓝 := by
    by_contra k
    push Not at k
    exact raw_star_or sub (fun s => k _ trivial) (fun s => k _ trivial) mf P
  refine G13.length_le (f := RN.raw) (l := slimNames n) ?_ (fun a _ b _ e => RN.raw_injective e) ?_
  · rcases n with s | ⟨s,β⟩ | s | s | s
    · exact x.elim
    · exact x.elim
    · simp [slimNames]
    · simp [slimNames]
    · exact x.elim
  · intro k l
    rcases List.mem_cons.mp l with rfl | l
    · exact m
    · refine need ?_
      simp only [List.mem_cons,List.not_mem_nil,or_false] at l
      rcases l with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact id

/-- **A1, twelve schemes with units.** The least number is nine, with and without Mix. -/
theorem raw_twelve (mf : Bool) : G13.Least (RawPresents mf) rawFamily 9 :=
  ⟨⟨_,slim_subset _,slim_length _,slim_presents mf true⟩,fun _ s P => raw_bound s P⟩

end PWS.LKStar.Units.Structural.Syn
