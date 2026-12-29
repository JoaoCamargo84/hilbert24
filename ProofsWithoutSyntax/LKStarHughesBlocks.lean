import ProofsWithoutSyntax.LKStarHughesDelay
import ProofsWithoutSyntax.LKStarHughesRounds

/-!
# Mix rules by evaluation

G6 counts the Mix rules of an LK* proof from the components at every conjunction.
Here the components are read off a table. In a component with a join any two
vertices have distance at most two.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Image (Annals ClosedIn Together Join Test block blocks hit down localJoins row)
open Perm (Addr ASeq)

/-! ## Components of diameter two -/

section Graphs

variable {V : Type} {G : SimpleGraph V} {D : Set V} {u v : V}

/-- Distance at most two inside D. -/
def Near (G : SimpleGraph V) (D : Set V) (u v : V) : Prop :=
  u = v ∨ G.Adj u v ∨ ∃ w ∈ D, G.Adj u w ∧ G.Adj w v

/-- Every component of D has diameter at most two. -/
def Flat (G : SimpleGraph V) (D : Set V) : Prop :=
  ∀ u ∈ D, ∀ v ∈ D, ∀ w ∈ D, Near G D u v → G.Adj v w → Near G D u w

lemma Near.together (h : Near G D u v) (hu : u ∈ D) (hv : v ∈ D) : Together G D u v := by
  rcases h with rfl|h|⟨w,m,a,b⟩
  · exact Together.refl _ _ _
  · exact fun S c k => c hu hv h k
  · exact fun S c k => c m hv b (c hu m a k)

lemma Flat.near (f : Flat G D) (hu : u ∈ D) (h : Together G D u v) : Near G D u v :=
  h {v | Near G D u v} (fun _ _ hx hy a m => f u hu _ hx _ hy m a) (.inl rfl)

/-- The components are counted by representatives. -/
lemma Flat.count (f : Flat G D) {l : List V} (m : ∀ r ∈ l, r ∈ D)
    (apart : l.Pairwise fun r s => ¬ Near G D r s) (cover : ∀ u ∈ D, ∃ r ∈ l, Near G D r u) :
    (blocks G D).ncard = l.length := by
  have same {u v : V} (hu : u ∈ D) (h : block G D u = block G D v) : Near G D u v := by
    refine f.near hu ?_
    change v ∈ block G D u
    rw [h]; exact Together.refl _ _ _
  have eq : blocks G D = ((l.map (block G D)).toFinset : Set (Set V)) := by
    ext B
    rw [List.coe_toFinset]
    constructor
    · rintro ⟨u,hu,rfl⟩
      obtain ⟨r,hr,n⟩ := cover u hu
      have t := n.together (m r hr) hu
      refine List.mem_map.mpr ⟨r,hr,?_⟩
      ext v
      exact ⟨fun h => t.symm.trans h,fun h => t.trans h⟩
    · intro h
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
      exact ⟨r,m r hr,rfl⟩
  have nd : (l.map (block G D)).Nodup := by
    refine List.pairwise_map.mpr (apart.imp_of_mem fun {r s} hr _ n e => n (same (m r hr) e))
  rw [eq,Set.ncard_coe_finset,List.toFinset_card_of_nodup nd,List.length_map]

end Graphs

/-! ## On tables -/

namespace Table

variable {κ : Type} (T : Table κ) (z : Addr)

/-- Distance at most two below z, p. -/
def Close (p : Path) (u v : Token κ) : Prop := u = v ∨ T.adj u v = true ∨
  ∃ w, Below z p (T.loc w) ∧ T.adj u w = true ∧ T.adj w v = true

/-- The conjunction at z, p. Every component is a join, and l contains one end of each. -/
def Splits (p : Path) (l : List (Token κ)) : Prop :=
  (∀ b u, Below z (p ++ [b]) (T.loc u) →
      ∃ v, Below z (p ++ [!b]) (T.loc v) ∧ T.adj u v = true) ∧
    (∀ u v, Below z (p ++ [false]) (T.loc u) → Below z (p ++ [true]) (T.loc v) →
      T.Close z p u v → T.adj u v = true) ∧
    (∀ u v w, Below z p (T.loc u) → Below z p (T.loc v) → Below z p (T.loc w) →
      T.Close z p u v → T.adj v w = true → T.Close z p u w) ∧
    (∀ r ∈ l, Below z p (T.loc r)) ∧ (l.Pairwise fun r s => ¬ T.Close z p r s) ∧
      ∀ u, Below z p (T.loc u) → ∃ r ∈ l, T.Close z p r u

instance [Fintype κ] [DecidableEq κ] (p : Path) (u v : Token κ) : Decidable (T.Close z p u v) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _))

set_option synthInstance.maxSize 1000 in
instance [Fintype κ] [DecidableEq κ] (p : Path) (l : List (Token κ)) :
    Decidable (T.Splits z p l) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

variable (reps : Path → List (Token κ))

/-- The same at every conjunction of a formula. -/
def Grouped : Formula → Path → Prop
  | .lit _ _, _ => True
  | .conj A B, p => T.Splits z p (reps p) ∧ Grouped A (p ++ [false]) ∧ Grouped B (p ++ [true])
  | .disj A B, p => Grouped A (p ++ [false]) ∧ Grouped B (p ++ [true])

instance decGrouped [Fintype κ] [DecidableEq κ] : ∀ A p, Decidable (T.Grouped z reps A p)
  | .lit _ _, _ => .isTrue trivial
  | .conj A B, _ => @instDecidableAnd _ _ inferInstance
      (@instDecidableAnd _ _ (decGrouped A _) (decGrouped B _))
  | .disj A B, _ => @instDecidableAnd _ _ (decGrouped A _) (decGrouped B _)

end Table

/-- The number of components at all conjunctions of a formula. -/
def groups {κ : Type} (reps : Path → List (Token κ)) : Formula → Path → ℕ
  | .lit _ _, _ => 0
  | .conj A B, p => (reps p).length + (groups reps A (p ++ [false]) + groups reps B (p ++ [true]))
  | .disj A B, p => groups reps A (p ++ [false]) + groups reps B (p ++ [true])

section Read

variable {V κ : Type} {G : SimpleGraph V} {T : Table κ} {z : Addr} {φ : Token κ ≃ V} {p : Path}
  {reps : Path → List (Token κ)}

/-- The vertices at z whose path extends p, with the rest of the path. -/
def under (T : Table κ) (φ : Token κ ≃ V) (z : Addr) (p : Path) (w : V) (s : Path) : Prop :=
  T.loc (φ.symm w) = (z,p ++ s)

lemma hit_under {w : V} : w ∈ hit (under T φ z p) ↔ Below z p (T.loc (φ.symm w)) := by
  constructor
  · rintro ⟨s,h⟩
    exact ⟨congrArg Prod.fst h,s,(congrArg Prod.snd h).symm⟩
  · rintro ⟨h,s,k⟩
    exact ⟨s,Prod.ext h k.symm⟩

lemma down_under (b : Bool) : down (under T φ z p) b = under T φ z (p ++ [b]) := by
  funext w s
  change (T.loc (φ.symm w) = (z,p ++ (b :: s))) = (T.loc (φ.symm w) = (z,p ++ [b] ++ s))
  rw [List.append_assoc]; rfl

lemma near_close (a : ∀ u v, G.Adj (φ u) (φ v) ↔ T.adj u v = true) {u v : Token κ} :
    Near G (hit (under T φ z p)) (φ u) (φ v) ↔ T.Close z p u v := by
  refine or_congr φ.injective.eq_iff (or_congr (a u v) ⟨?_,?_⟩)
  · rintro ⟨w,m,x,y⟩
    obtain ⟨w,rfl⟩ := φ.surjective w
    have m := hit_under.mp m
    rw [φ.symm_apply_apply] at m
    exact ⟨w,m,(a _ _).mp x,(a _ _).mp y⟩
  · rintro ⟨w,m,x,y⟩
    refine ⟨φ w,hit_under.mpr ?_,(a _ _).mpr x,(a _ _).mpr y⟩
    rwa [φ.symm_apply_apply]

lemma below_append {l : Loc} {b : Bool} (h : Below z (p ++ [b]) l) : Below z p l :=
  ⟨h.1,(List.prefix_append p [b]).trans h.2⟩

/-- The join condition of G6 and its number of components, read off a table. -/
theorem grouped_local (a : ∀ u v, G.Adj (φ u) (φ v) ↔ T.adj u v = true) (A : Formula)
    (h : T.Grouped z reps A p) :
    Test G A (under T φ z p) ∧ localJoins G A (under T φ z p) = groups reps A p := by
  induction A generalizing p with
  | lit x s => exact ⟨trivial,rfl⟩
  | disj A B i j =>
    obtain ⟨h,k⟩ := h
    obtain ⟨i,i'⟩ := i h
    obtain ⟨j,j'⟩ := j k
    rw [Test,localJoins,down_under,down_under]
    exact ⟨⟨i,j⟩,congrArg₂ (· + ·) i' j'⟩
  | conj A B i j =>
    obtain ⟨⟨cross,full,flat,mem,apart,cover⟩,h,k⟩ := h
    obtain ⟨i,i'⟩ := i h
    obtain ⟨j,j'⟩ := j k
    have at_ {u : Token κ} {q : Path} : φ u ∈ hit (under T φ z q) ↔ Below z q (T.loc u) := by
      rw [hit_under,φ.symm_apply_apply]
    have f : Flat G (hit (under T φ z p)) := by
      intro u hu v hv w hw n e
      obtain ⟨u,rfl⟩ := φ.surjective u
      obtain ⟨v,rfl⟩ := φ.surjective v
      obtain ⟨w,rfl⟩ := φ.surjective w
      exact (near_close a).mpr (flat u v w (at_.mp hu) (at_.mp hv) (at_.mp hw)
        ((near_close a).mp n) ((a _ _).mp e))
    have join : Join G (under T φ z p) := by
      constructor
      · intro b u hu
        obtain ⟨u,rfl⟩ := φ.surjective u
        rw [down_under] at hu
        obtain ⟨v,m,e⟩ := cross b u (at_.mp hu)
        exact ⟨φ v,by rw [down_under]; exact at_.mpr m,(a _ _).mpr e⟩
      · intro u hu v hv t
        obtain ⟨u,rfl⟩ := φ.surjective u
        obtain ⟨v,rfl⟩ := φ.surjective v
        rw [down_under] at hu hv
        have hu := at_.mp hu
        exact (a _ _).mpr (full u v hu (at_.mp hv)
          ((near_close a).mp (f.near (at_.mpr (below_append hu)) t)))
    have count : (blocks G (hit (under T φ z p))).ncard = (reps p).length := by
      rw [← List.length_map (f:=φ) (as:=reps p)]
      refine f.count ?_ ?_ ?_
      · intro r m
        obtain ⟨r,n,rfl⟩ := List.mem_map.mp m
        exact at_.mpr (mem r n)
      · exact List.pairwise_map.mpr (apart.imp fun n => mt (near_close a).mp n)
      · intro u hu
        obtain ⟨u,rfl⟩ := φ.surjective u
        obtain ⟨r,m,n⟩ := cover u (at_.mp hu)
        exact ⟨φ r,List.mem_map_of_mem m,(near_close a).mpr n⟩
    rw [Test,localJoins,down_under,down_under,count,i',j']
    exact ⟨⟨join,i,j⟩,rfl⟩

end Read

section Count

open Atomic (StrongAt)
open Linking

variable {Γ : ASeq} {κ : Type} [Fintype κ] {P : Annals Γ} {T : Table κ}

/-- The number of Mix rules of a proof with the table T. -/
theorem Linking.Shows.strong (h : (ofAnnals P).Shows T) (inc : Perm.Incomp Γ) {F : Addr → Formula}
    (zs : Finset Addr) (live : ∀ z, Γ z ≠ none → z ∈ zs) (form : ∀ z ∈ zs, Γ z = some (F z))
    (reps : Addr → Path → List (Token κ))
    (good : ∀ z ∈ zs, T.Grouped z (reps z) (F z) [] ∧ ∃ u, (T.loc u).1 = z) (k : ℕ) :
    StrongAt P k ↔ Fintype.card κ = 1 + (∑ z ∈ zs, groups (reps z) (F z) []) + k := by
  have size := h.card
  obtain ⟨e,adj,loc⟩ := h
  obtain ⟨ψ,adj',_,over⟩ := ofAnnals_data P
  let φ : Token κ ≃ P.W := (e.prodCongr (Equiv.refl Bool)).trans ψ
  have a (u v : Token κ) : P.C.Adj (φ u) (φ v) ↔ T.adj u v = true :=
    (adj' _ _).symm.trans (adj u v)
  have at_ (u : Token κ) (z : Addr) (s : Path) : row P.h z (φ u) s ↔ T.loc u = (z,s) := by
    have k : P.h (φ u) = (ofAnnals P).site (e u.1,u.2) := over (e u.1,u.2)
    rw [← loc u,← (ofAnnals P).site_loc]
    change (P.h (φ u)).z = z ∧ (P.h (φ u)).path = s ↔ _
    rw [k]
    exact Prod.mk_inj.symm
  have rows (z : Addr) : row P.h z = under T φ z [] := by
    funext w s
    obtain ⟨u,rfl⟩ := φ.surjective w
    refine propext ((at_ u z s).trans ?_)
    change _ ↔ T.loc (φ.symm (φ u)) = (z,s)
    rw [φ.symm_apply_apply]
  have here {z : Addr} (m : z ∈ zs) := grouped_local (z:=z) (p:=[]) a (F z) (good z m).1
  have j : Image.joins P = ∑ z ∈ zs, groups (reps z) (F z) [] := by
    refine (finsum_eq_sum_of_support_subset _ fun z m => ?_).trans
      (Finset.sum_congr rfl fun z m => ?_)
    · refine live z fun n => m ?_
      change ((Γ z).map _).getD 0 = 0
      rw [n]; rfl
    · rw [form z m,rows]
      exact (here m).2
  rw [Examples.strong_links inc,j,size]
  refine ⟨fun h => h.2.2,fun h => ⟨fun z n => ?_,fun z A n => ?_,h⟩⟩
  · obtain ⟨u,g⟩ := (good z (live z n)).2
    exact ⟨φ u,((at_ u z (T.loc u).2).mpr (Prod.ext g rfl)).1⟩
  · have m := live z (by rw [n]; simp)
    obtain rfl := Option.some.inj ((form z m).symm.trans n)
    rw [rows]
    exact (here m).1

end Count

end PWS.LKStar.Hughes
