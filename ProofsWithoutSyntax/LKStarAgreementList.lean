import ProofsWithoutSyntax.LKStarAgreementProofs7
import ProofsWithoutSyntax.LKStarAgreementProofs8

/-!
# There are 1,923 small Mix-free proofs

`proofs` is a list of all Mix-free LK* proofs over one atom that use every leaf, have at most
three links, and whose formulas have at most two nested connectives. It is complete up to
isomorphism and the names of the roots, and no two entries agree.
-/

noncomputable section

namespace PWS.LKStar.Hughes.Census

open Image (Annals strongProof)
open Perm (Addr ASeq PT)
open Eval

/-- The groups with three links. -/
def threes : List Bunch :=
  [part0,part1,part2,part3,part4,part5,part6,part7,part8,part9,part10,part11,part12,part13,
    part14,part15,part16,part17,part18,part19,part20,part21,part22,part23,part24,part25,part26,
    part27,part28,part29,part30,part31,part32].flatten

lemma glue {n a b : ℕ} {Fs : List (List Formula)} {D E : List Bunch}
    (h : Walked n ((Fs.drop a).take 200) D) (k : Walked n (Fs.drop b) E) (e : a + 200 = b) :
    Walked n (Fs.drop a) (D ++ E) := by
  subst e
  have := h.append k
  rwa [← List.drop_drop,List.take_append_drop] at this

theorem walked_three : Walked 3 (pools 3) threes := by
  have h := glue walked0 (glue walked1 (glue walked2 (glue walked3 (glue walked4 (glue walked5
    (glue walked6 (glue walked7 (glue walked8 (glue walked9 (glue walked10 (glue walked11
    (glue walked12 (glue walked13 (glue walked14 (glue walked15 (glue walked16 (glue walked17
    (glue walked18 (glue walked19 (glue walked20 (glue walked21 (glue walked22 (glue walked23
    (glue walked24 (glue walked25 (glue walked26 (glue walked27 (glue walked28 (glue walked29
    (glue walked30 (glue walked31 walked32 rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl)
    rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl)
    rfl) rfl) rfl) rfl
  rw [List.drop_zero] at h
  unfold threes
  simpa only [List.flatten_cons,List.flatten_nil,List.append_nil] using h

/-- The derivations with a given number of links. -/
def level (D : List Bunch) : List PT := D.flatMap Prod.snd

/-- All small Mix-free proofs. -/
def proofs : List PT := level ones ++ (level twos ++ level threes)

lemma good {D : List Bunch} {n : ℕ} (h : Walked n (pools n) D) (l : n ≤ 3) {x : PT}
    (m : x ∈ level D) : Perm.Proves x x.concl ∧ ∀ p : Perm.Proves x x.concl,
      Modest (strongProof p) ∧ Fintype.card (ofAnnals (strongProof p)).ι = n := by
  obtain ⟨g,m,k⟩ := List.mem_flatMap.mp m
  obtain ⟨p,q⟩ := h.good l m k
  exact ⟨p,fun p => ⟨(q p).1,(q p).2.2⟩⟩

/-- Every entry is a small Mix-free proof. -/
theorem proofs_sound : ∀ x ∈ proofs, Perm.Proves x x.concl ∧
    ∀ p : Perm.Proves x x.concl, Modest (strongProof p) := by
  intro x m
  have weak {D : List Bunch} {n : ℕ} (h : Walked n (pools n) D) (l : n ≤ 3) (m : x ∈ level D) :=
    good h l m
  rcases List.mem_append.mp m with m|m
  · exact ⟨(weak walked_one (by decide) m).1,fun p => ((weak walked_one (by decide) m).2 p).1⟩
  rcases List.mem_append.mp m with m|m
  · exact ⟨(weak walked_two (by decide) m).1,fun p => ((weak walked_two (by decide) m).2 p).1⟩
  · exact ⟨(weak walked_three le_rfl m).1,fun p => ((weak walked_three le_rfl m).2 p).1⟩

/-- Every small Mix-free proof is in the list, up to isomorphism and the names of the roots. -/
theorem proofs_complete {Γ : ASeq} {X : Annals Γ} (t : Modest X) :
    ∃ x ∈ proofs, ∀ p : Perm.Proves x x.concl, Renamed X (strongProof p) := by
  have at_ {D : List Bunch} {n : ℕ} (h : Walked n (pools n) D) (l : n ≤ 3)
      (e : Fintype.card (ofAnnals X).ι = n) :
      ∃ x ∈ level D, ∀ p : Perm.Proves x x.concl, Renamed X (strongProof p) := by
    obtain ⟨g,m,x,k,r⟩ := h.complete l t e
    exact ⟨x,List.mem_flatMap.mpr ⟨g,m,k⟩,r⟩
  have some_ : Fintype.card (ofAnnals X).ι ≠ 0 := by
    obtain ⟨_,_,n⟩ := (Examples.strong_links t.target.inc X 0).mp t.free
    omega
  have := t.links
  obtain e|e|e : Fintype.card (ofAnnals X).ι = 1 ∨ Fintype.card (ofAnnals X).ι = 2 ∨
    Fintype.card (ofAnnals X).ι = 3 := by omega
  · obtain ⟨x,m,r⟩ := at_ walked_one (by decide) e
    exact ⟨x,List.mem_append_left _ m,r⟩
  · obtain ⟨x,m,r⟩ := at_ walked_two (by decide) e
    exact ⟨x,List.mem_append_right _ (List.mem_append_left _ m),r⟩
  · obtain ⟨x,m,r⟩ := at_ walked_three le_rfl e
    exact ⟨x,List.mem_append_right _ (List.mem_append_right _ m),r⟩

/-- No two entries agree. -/
theorem proofs_apart : proofs.Pairwise fun x y =>
    ∀ (p : Perm.Proves x x.concl) (q : Perm.Proves y y.concl),
      ¬ Renamed (strongProof p) (strongProof q) := by
  have far {D E : List Bunch} {n m : ℕ} (h : Walked n (pools n) D) (k : Walked m (pools m) E)
      (l : n ≤ 3) (l' : m ≤ 3) (ne : n ≠ m) {x y : PT} (a : x ∈ level D) (b : y ∈ level E)
      (p : Perm.Proves x x.concl) (q : Perm.Proves y y.concl) :
      ¬ Renamed (strongProof p) (strongProof q) := by
    rintro ⟨_,_,r,_⟩
    exact ne (((good h l a).2 p).2.symm.trans ((Fintype.card_congr r.e).trans
      ((good k l' b).2 q).2))
  refine List.pairwise_append.mpr ⟨walked_one.apart (by decide),List.pairwise_append.mpr
    ⟨walked_two.apart (by decide),walked_three.apart le_rfl,fun x a y b =>
      far walked_two walked_three (by decide) le_rfl (by decide) a b⟩,fun x a y b => ?_⟩
  rcases List.mem_append.mp b with b|b
  · exact far walked_one walked_two (by decide) (by decide) (by decide) a b
  · exact far walked_one walked_three (by decide) le_rfl (by decide) a b

/-- Their number. -/
theorem proofs_length : proofs.length = 1923 ∧ (level ones).length = 3 ∧
    (level twos).length = 62 ∧ (level threes).length = 1858 := by decide +kernel

end PWS.LKStar.Hughes.Census
