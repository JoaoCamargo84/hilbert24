import ProofsWithoutSyntax.LKStarNBoundary
import ProofsWithoutSyntax.LKStarNOrigin
noncomputable section
open scoped Classical
namespace PWS.LKStar.Weak.Full
open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Graph

variable {ι κ : Type} {t p q : FPT} {Γ : ASeq} {x y z : Addr} {A B F : Formula} {r : URule}


/-! ## A diagnostic instance of §3 at s = 4

This concerns only the symmetric closure of *one-sided* replacements.
The target of the expansion is a closed frame, too large to be a
size-four scheme. The ordinary scheme theorem is a separate question.
-/


/-- The invariant of §3, parametrized by the chosen pure conjunction. -/
def CarriesClique (t : FPT) (F : Formula) : Prop :=
  ∃ (C : Context) (p : FPT) (x : Addr) (g : Graph p.Wire) (K : Set (Token p.Wire)),
    t = C.plug p ∧ p.concl x = some F ∧ Ilax p x = some g ∧ FullClique g F [] K

lemma FullClique.singleton (i : ι) (a : ℕ) (b : Bool) :
    FullClique (Graph.point i b) (.lit a b) [] {(i,b)} := by
  constructor
  · intro l hl
    cases l
    · exact ⟨(i,b),rfl,Multiset.mem_singleton_self _⟩
    · exact False.elim hl
  constructor
  · rintro u (rfl : u = (i,b))
    exact ⟨[],trivial,Multiset.mem_singleton_self _⟩
  · simp

lemma FullClique.pair {g h : Graph ι} {K J : Set (Token ι)}
    (kl : FullClique g A [] K) (kr : FullClique h B [] J) :
    FullClique (Graph.fork true g h) (.conj A B) [] (K ∪ J) := by
  constructor
  · rintro (_|⟨bit,l⟩) hl
    · exact False.elim hl
    cases bit
    · obtain ⟨u,b,m⟩ := kl.1 l hl
      exact ⟨u,Or.inl b,left_record.mpr m⟩
    · obtain ⟨u,b,m⟩ := kr.1 l hl
      exact ⟨u,Or.inr b,right_record.mpr m⟩
  constructor
  · rintro u (h|h)
    · obtain ⟨l,b,m⟩ := kl.2.1 u h
      exact ⟨false :: l,b,left_record.mpr m⟩
    · obtain ⟨l,b,m⟩ := kr.2.1 u h
      exact ⟨true :: l,b,right_record.mpr m⟩
  · have left (u) (m : u ∈ K) : u ∈ g.support := by
      obtain ⟨_,_,e⟩ := kl.2.1 u m
      exact mem_support.mpr ⟨_,e⟩
    have right (u) (m : u ∈ J) : u ∈ h.support := by
      obtain ⟨_,_,e⟩ := kr.2.1 u m
      exact mem_support.mpr ⟨_,e⟩
    rintro u (hu|hu) v (hv|hv) n
    · exact linked_fork.mpr (.inl (kl.2.2 u hu v hv n))
    · exact .inl (across (left u hu) (right v hv))
    · exact .inr (across (left v hv) (right u hu))
    · exact linked_fork.mpr (.inr (.inl (kr.2.2 u hu v hv n)))

/-- Padding an atomic axiom with weakenings cannot supply a conjunction
inference anywhere in its proof. -/
private def thin : FPT → Prop
  | .ax .. => True
  | .wk _ _ p => thin p
  | _ => False

private lemma thin_sub (C : Context) (b : thin (C.plug p)) : thin p := by
  induction C with
  | hole => exact b
  | wk _ _ _ ih => exact ih b
  | un | andL | andR | mixL | mixR | mark => exact False.elim b

private lemma thin_atomic (b : thin t) : t.Atomic := by
  induction t with
  | ax => trivial
  | wk _ _ _ ih => exact ih b
  | un | and | ident | star | mix | mark => exact False.elim b

theorem no_clique_restore_ax (Γ : ASeq) (xs : List Addr) (n : ℕ) (pureF : F.PureConj)
    (h : FGood (restore Γ xs (.ax x y n))) :
    ¬ CarriesClique (restore Γ xs (.ax x y n)) F := by
  have pad (p : FPT) (b : thin p) : thin (restore Γ xs p) := by
    clear h
    induction xs generalizing p with
    | nil => exact b
    | cons w _ ih => exact ih (put Γ w p) b
  have b := pad (.ax x y n) trivial
  rintro ⟨C,p,z,g,K,e,m,d,k⟩
  rw [e] at h b
  have r := thin_sub C b
  have sub : F.sub [] = some F := by cases F <;> rfl
  obtain ⟨D,w,u,v,eq,_⟩ := lemmaO_subproof (Context.good h) (thin_atomic r) m d sub pureF k
  rw [eq] at r
  exact thin_sub D r

namespace TowerFour

/-- Roots 0, 1, 2 and 3 through 6 carry the tower, d, its dual,
and the four negative y literals. Atoms 2 through 5 are the c's. -/
def Y : Formula := .conj (.lit 6 false) (.conj (.lit 7 false)
  (.conj (.lit 8 false) (.lit 9 false)))

def a : Addr := [1,1,1,1,1,0]

def κ₁ : FPT :=
  .and a (.ax (0::a) [3] 6)
    (.and (1::a) (.ax (0::1::a) [4] 7)
      (.and (1::1::a) (.ax (0::1::1::a) [5] 8) (.ax (1::1::1::a) [6] 9)))

def ρ : FPT :=
  .un (.or₁ (.lit 2 false)) [1,0]
    (.un (.or₁ (.lit 3 false)) [1,1,0]
      (.un (.or₁ (.lit 4 false)) [1,1,1,0]
        (.un (.or₁ (.lit 5 false)) [1,1,1,1,0] κ₁)))

def π : FPT := .and [0] (.wk [0,0] (.lit 1 false) (.ax [1] [2] 0)) ρ

lemma ordinary : π.Ordinary := by
  simp [π,ρ,κ₁,FPT.Ordinary]

private lemma separate {p q : FPT} (d : Disjoint (candidates p) (candidates q)) :
    Disj p.concl q.concl := by
  intro z
  by_cases e : p.concl z = none
  · exact .inl e
  exact .inr (by by_contra n; exact Finset.disjoint_left.mp d (covered e) (covered n))

set_option maxHeartbeats 1000000 in
lemma good : FGood π := by
  constructor
  · simp only [π,ρ,κ₁,FPT.WF]
    repeat' first | apply And.intro | apply separate | decide
  · have root (z : Addr) (m : π.concl z ≠ none) : z.length = 1 := by
      have test : ∀ u ∈ candidates π, π.concl u ≠ none → u.length = 1 := by decide
      exact test _ (covered m) m
    intro u v hu hv d
    exact d.eq_of_length ((root u hu).trans (root v hv).symm)

set_option maxHeartbeats 1000000 in
lemma core : excCore π = .ax [1] [2] 0 := by
  simp [excCore, ε, excise, π, ρ, κ₁, a, prune, pull, force, Inputs, URule.digits,
    Part.rebuild,Part.proof,Part.concl,Part.join,FPT.concl,axOp]

lemma width : (excCore π).width + 1 ≤ 4 := by
  rw [core]
  decide

lemma padding : (dead π).length ≤ 4 + 1 := by
  rw [dead,List.length_mergeSort,Finset.length_toList,deadSet,core]
  decide

theorem reverse : StrongStep 4 (gc π) π := StrongStep.from_gc good ordinary width padding

theorem chain : StrongChain 4 π.concl π (gc π) := StrongChain.to_gc good ordinary width padding


theorem clique : CarriesClique π Y := by
  let C : Context := .andR [0] (.wk [0,0] (.lit 1 false) (.ax [1] [2] 0))
    (.un (.or₁ (.lit 2 false)) [1,0]
      (.un (.or₁ (.lit 3 false)) [1,1,0]
        (.un (.or₁ (.lit 4 false)) [1,1,1,0]
          (.un (.or₁ (.lit 5 false)) [1,1,1,1,0] .hole))))
  let i : κ₁.Wire := .inl ()
  let j : κ₁.Wire := .inr (.inl ())
  let k : κ₁.Wire := .inr (.inr (.inl ()))
  let l : κ₁.Wire := .inr (.inr (.inr ()))
  have full := (FullClique.singleton i 6 false).pair
    ((FullClique.singleton j 7 false).pair
      ((FullClique.singleton k 8 false).pair (FullClique.singleton l 9 false)))
  exact ⟨C,κ₁,a,_,_,rfl,rfl,rfl,full⟩

theorem collected : ¬ CarriesClique (gc π) Y := by
  have h := (gc_proves good ordinary).good
  unfold gc at h ⊢
  rw [core] at h ⊢
  exact no_clique_restore_ax _ _ _ ⟨⟨_,_,rfl⟩,by simp [Y,Conjs]⟩ h

/-- A counterexample to extending the directed preservation claim to
arbitrary reversed source-bounded replacements. Both proofs are ordinary. -/
theorem counterexample :
    FProves π π.concl ∧ FProves (gc π) π.concl ∧ π.Ordinary ∧ (gc π).Ordinary ∧
    HubIso π (gc π) ∧ CarriesClique π Y ∧ ¬ CarriesClique (gc π) Y ∧
    StrongStep 4 (gc π) π ∧ StrongChain 4 π.concl π (gc π) :=
  ⟨⟨good.1,rfl,good.2⟩,gc_proves good ordinary,ordinary,gc_ordinary ordinary,
   StrongChain.hubIso chain ordinary (gc_ordinary ordinary),clique,collected,reverse,chain⟩

end TowerFour

end PWS.LKStar.Weak.Full
