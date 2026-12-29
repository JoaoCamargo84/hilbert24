import ProofsWithoutSyntax.LKStarAgreementCensus

/-!
# Cuts that use the cut formula once

In 290 of the 308 cuts of the sample both inputs have a single copy of the cut formula. For
these cuts early collection has either exactly the result of G8b or no result in common with
it. The other 18 cuts are evaluated here, and the rest follows from the counts of G8h.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Image (Annals strongProof)
open Perm (Addr ASeq PT)

namespace Eval

variable {Γ : ASeq} {X : Linking Γ} {T : Tab} {c : ℕ} {A : Formula}

/-- The test for a single copy is exact. -/
theorem lone_iff (h : X.Shows T.table) (g : Γ (dec c) = some A) : lone c A T = true ↔ X.Lone (dec c) A := by
  refine ⟨lone_spec h,fun l => ?_⟩
  obtain ⟨e,adj,loc⟩ := h
  refine cond_true_iff.mpr ⟨(every_eq _ _).mpr fun p m => ?_,(every_eq _ _).mpr fun x m => ?_⟩
  · rw [leaves_eq] at m
    obtain ⟨a,s⟩ := mem_spots.mp m
    obtain ⟨u,k⟩ := l.all s
    have k' := (loc (e.symm u.1,u.2)).symm
    rw [show ((e (e.symm u.1),u.2) : Token X.ι) = u from Prod.ext (e.apply_symm_apply _) rfl,k] at k'
    refine (someOf_eq _ _).mpr ⟨_,mem_seats.mpr ⟨(e.symm u.1,u.2),rfl⟩,?_⟩
    exact cond_true_iff.mpr ⟨beq_iff.mpr (dec_inj.mp (congrArg Prod.fst k')),
      same_iff.mpr (congrArg Prod.snd k')⟩
  · obtain ⟨u,rfl⟩ := mem_seats.mp m
    change cond (Nat.beq (pick T[u.1] u.2).root c) _ true = true
    by_cases r : (pick T[u.1] u.2).root = c
    swap
    · rw [beq_false.mpr r]; rfl
    rw [beq_iff.mpr r,Bool.cond_true,every_eq]
    intro y m
    obtain ⟨v,rfl⟩ := mem_seats.mp m
    change cond (Nat.beq (pick T[v.1] v.2).root c) _ true = true
    by_cases r' : (pick T[v.1] v.2).root = c
    swap
    · rw [beq_false.mpr r']; rfl
    rw [beq_iff.mpr r',Bool.cond_true]
    have hu : X.loc (e u.1,u.2) = (dec c,(pick T[u.1] u.2).path) :=
      (loc u).trans (Prod.ext (congrArg dec r) rfl)
    have hv : X.loc (e v.1,v.2) = (dec c,(pick T[v.1] v.2).path) :=
      (loc v).trans (Prod.ext (congrArg dec r') rfl)
    by_cases s : (pick T[u.1] u.2).path = (pick T[v.1] v.2).path
    · rw [same_iff.mpr s,Bool.cond_true]
      have := l.one hu (s ▸ hv)
      have q : u = v := Prod.ext (e.injective (congrArg Prod.fst this)) (congrArg Prod.snd this :)
      rw [q]
      exact beq_iff.mpr rfl
    · rw [Bool.eq_false_iff.mpr fun k => s (same_iff.mp k),Bool.cond_false]
      cases k : cross A (pick T[u.1] u.2).path (pick T[v.1] v.2).path with
      | false => rfl
      | true =>
        rw [Bool.cond_true]
        have spot {w : Token X.ι} {p} (k : X.loc w = (dec c,p)) : ∃ a, Spot A p a := by
          obtain ⟨F,f,a⟩ := X.leaf w
          rw [k] at f a
          obtain rfl : A = F := Option.some.inj (g.symm.trans f)
          exact ⟨_,a⟩
        rw [cross_eq] at k
        exact (adj u v).mp (l.adj hu hv ((meet_iff (spot hu) (spot hv)).mpr k))

/-- Both inputs of the cut have a single copy of the cut formula. -/
def simply (k : Trial) : Bool :=
  cond (lone 1 k.A (table k.x)) (lone 2 k.A.dual (table k.y)) false

end Eval

/-- Both inputs of the cut have a single copy of the cut formula. -/
def Trial.Once (k : Trial) : Prop := ∃ c : k.Cut,
  (ofAnnals (strongProof c.left)).Lone [0] k.A ∧
    (ofAnnals (strongProof c.right)).Lone [1] k.A.dual

namespace Sample

open Eval

lemma simply_iff : ∀ k ∈ sample, simply k = true ↔ k.Once := by
  intro k m
  have c := sample_counts.2.1 k m
  rw [sample_eq] at m
  obtain ⟨g,mg,m⟩ := List.mem_flatMap.mp m
  obtain ⟨_,mx,my,_⟩ := mem_cuts.mp m
  obtain ⟨gx,gy,_⟩ := group_spec mg
  have d₁ : dec 1 = [0] := dec_code [0]
  have d₂ : dec 2 = [1] := dec_code [1]
  have a := lone_iff (c:=1) (A:=k.A) (strong_shows c.left (good_basic (gx _ mx)))
    (by rw [d₁]; exact c.frame.first)
  have b := lone_iff (c:=2) (A:=k.A.dual) (strong_shows c.right (good_basic (gy _ my)))
    (by rw [d₂]; exact c.frame.second)
  rw [d₁] at a
  rw [d₂] at b
  exact cond_true_iff.trans ((and_congr a b).trans ⟨fun h => ⟨c,h⟩,fun ⟨_,h⟩ => h⟩)

/-- The cuts of the sample in which some leaf of the cut formula is used twice. -/
def twofold : List Trial := sift (fun k => cond (simply k) false true) sample

lemma twofold_length : twofold.length = 18 := by decide +kernel

lemma twofold_tally : Tally twofold 6 12 0 := tally_spec (by decide +kernel)

lemma countP_split (p q : Trial → Prop) (L : List Trial) :
    L.countP (fun k => p k) = L.countP (fun k => q k ∧ p k) +
      (L.filter fun k => ¬ q k).countP fun k => p k := by
  induction L with
  | nil => rfl
  | cons k L ih =>
    by_cases a : p k <;> by_cases b : q k <;> simp [a,b,ih] <;> omega

lemma twofold_eq : twofold = sample.filter fun k => ¬ k.Once := by
  unfold twofold
  rw [sift_eq]
  refine List.filter_congr fun k m => ?_
  have := simply_iff k m
  cases s : simply k <;> simp [← this,s]

/-- In 290 cuts of the sample both inputs have a single copy of the cut formula. In 258 of them
early collection has exactly the result of G8b, and in the other 32 no result of G8b. -/
theorem once_counts : sample.countP (fun k => k.Once) = 290 ∧
    sample.countP (fun k => k.Once ∧ k.Agree) = 258 ∧
    sample.countP (fun k => k.Once ∧ k.Partly) = 0 ∧
      sample.countP (fun k => k.Once ∧ k.Apart) = 32 := by
  have t := twofold_tally
  obtain ⟨n,_,a,b,c⟩ := sample_counts
  have u := countP_split (fun k => k.Agree) (fun k => k.Once) sample
  have v := countP_split (fun k => k.Partly) (fun k => k.Once) sample
  have w := countP_split (fun k => k.Apart) (fun k => k.Once) sample
  have z := countP_split (fun _ => True) (fun k => k.Once) sample
  rw [← twofold_eq] at u v w z
  rw [t.agree] at u
  rw [t.partly] at v
  rw [t.apart] at w
  simp only [and_true,decide_true,List.countP_true,twofold_length,n] at z
  exact ⟨by omega,by omega,by omega,by omega⟩

end Sample

end PWS.LKStar.Hughes
