import ProofsWithoutSyntax.LKStarHughesProject
import ProofsWithoutSyntax.LKStarHughesTable

/-!
# A link that crosses no conjunction

A nonempty coupling that lifts has a link whose ends are not joined in the target. Project
every conjunction to one half and open every disjunction. A link that is left has its two ends
in formulas that are never separated by a conjunction.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Image (Annals)
open Perm (Addr ASeq)
open Linking

variable {Γ : ASeq} {z : Addr} {A B : Formula}

/-- The number of connectives of a root. -/
def bulk (o : Option Formula) : ℕ := o.elim 0 size

lemma incomp_update {F : Formula} (inc : Perm.Incomp Γ) (n : Γ z ≠ none) :
    Perm.Incomp (Function.update Γ z (some F)) := by
  have live {y} (h : Function.update Γ z (some F) y ≠ none) : Γ y ≠ none := by
    by_cases e : y = z
    · exact e ▸ n
    · rwa [Function.update_of_ne e] at h
  exact fun x y a b s => inc x y (live a) (live b) s

lemma incomp_fresh (inc : Perm.Incomp Γ) (n : Γ z ≠ none) : Fresh Γ z := by
  constructor <;> by_contra h
  · have := inc z _ n h (List.suffix_cons _ _); simp at this
  · have := inc z _ n h (List.suffix_cons _ _); simp at this

lemma incomp_split {F G : Formula} (inc : Perm.Incomp Γ) (n : Γ z ≠ none) :
    Perm.Incomp (split Γ z F G) := by
  have fr := incomp_fresh inc n
  have down {y} (a : y ≠ z) (b : Γ y ≠ none) (d : ℕ) (h : (d :: z) <:+ y) : False :=
    a (inc z y n b ((List.suffix_cons _ _).trans h)).symm
  have up {y} (a : y ≠ z) (b : Γ y ≠ none) (d : ℕ) (h : y <:+ (d :: z)) : y = d :: z := by
    rcases List.suffix_cons_iff.mp h with h | h
    · exact h
    · exact (a (inc y z b n h)).elim
  intro x y a b s
  rcases split_live a with rfl|rfl|⟨a,a'⟩ <;> rcases split_live b with rfl|rfl|⟨b,b'⟩
  · rfl
  · exact s.eq_of_length rfl
  · exact (down b b' _ s).elim
  · exact s.eq_of_length rfl
  · rfl
  · exact (down b b' _ s).elim
  · exact up a a' _ s
  · exact up a a' _ s
  · exact inc x y a' b' s

theorem apart_link : ∀ (n : ℕ) (Γ : ASeq) (X : Linking Γ) (R : Finset Addr), Perm.Incomp Γ →
    (∀ z ∈ R, Γ z ≠ none) → (∀ u, (X.loc u).1 ∈ R) → X.Lax → ∑ z ∈ R, bulk (Γ z) = n →
      ∃ k, ¬ (raw Γ).Adj (X.loc (k,false)) (X.loc (k,true)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Γ X R inc live in_ lax sum
  by_cases lits : ∀ z ∈ R, ∃ x s, Γ z = some (lit x s)
  · obtain ⟨k,_⟩ := lax
    refine ⟨k,fun ⟨_,A,e,c⟩ => ?_⟩
    obtain ⟨x,s,e'⟩ := lits _ (in_ (k,false))
    cases Option.some.inj (e.symm.trans e')
    exact c.elim
  push Not at lits
  obtain ⟨z,mz,nz⟩ := lits
  have total : bulk (Γ z) + ∑ y ∈ R.erase z, bulk (Γ y) = n := by
    exact (Finset.add_sum_erase R (fun y => bulk (Γ y)) mz).trans sum
  obtain ⟨F,e⟩ := Option.ne_none_iff_exists'.mp (live z mz)
  cases F with
  | lit x s => exact (nz x s e).elim
  | conj A B =>
    -- project to the first half
    let Y := X.project e false
    have less : ∑ y ∈ R, bulk (Function.update Γ z (some (cond false B A)) y) < n := by
      rw [← Finset.add_sum_erase _ _ mz,← total,Function.update_self,e]
      have : ∑ y ∈ R.erase z, bulk (Function.update Γ z (some (cond false B A)) y) =
          ∑ y ∈ R.erase z, bulk (Γ y) := Finset.sum_congr rfl fun y m => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase m)]
      rw [this]
      simp only [bulk,Option.elim,Bool.cond_false,size]
      omega
    obtain ⟨k,h⟩ := ih _ less _ Y R (incomp_update inc (live z mz)) (fun y m => by
        by_cases f : y = z
        · subst f; simp
        · rw [Function.update_of_ne f]; exact live y m)
      (fun u => by
        change (strip z (X.loc (u.1.val,u.2))).1 ∈ R
        rw [strip_root]; exact in_ _) (project_lax lax e false) rfl
    refine ⟨k.val,fun r => h ?_⟩
    exact ((project_carry e false).adj (k.property false) (k.property true) (X.leaf _)
      (X.leaf _)).mpr r
  | disj A B =>
    have fr := incomp_fresh inc (live z mz)
    have car : Carry Γ (split Γ z A B) Set.univ (unpar z) :=
      unpar_carry e split_low split_high fun n k => ⟨split_off n (fr.off k),fr.off k⟩
    let Y := X.carry Set.univ car fun _ _ => trivial
    have n0 : 0 :: z ∉ R := fun m => live _ m fr.low
    have n1 : 1 :: z ∉ R := fun m => live _ m fr.high
    have less : ∑ y ∈ insert (0 :: z) (insert (1 :: z) (R.erase z)), bulk (split Γ z A B y) < n := by
      rw [Finset.sum_insert (by simp [n0]),Finset.sum_insert (by simp [n1]),split_low,split_high,
        ← total,e]
      have : ∑ y ∈ R.erase z, bulk (split Γ z A B y) = ∑ y ∈ R.erase z, bulk (Γ y) :=
        Finset.sum_congr rfl fun y m => by
          rw [split_off (Finset.ne_of_mem_erase m) (fr.off (live y (Finset.mem_of_mem_erase m)))]
      rw [this]
      simp only [bulk,Option.elim,size]
      omega
    obtain ⟨k,h⟩ := ih _ less _ Y _ (incomp_split inc (live z mz)) (fun y m => by
        rcases Finset.mem_insert.mp m with rfl|m
        · rw [split_low]; simp
        rcases Finset.mem_insert.mp m with rfl|m
        · rw [split_high]; simp
        have l := live y (Finset.mem_of_mem_erase m)
        rw [split_off (Finset.ne_of_mem_erase m) (fr.off l)]; exact l)
      (fun u => by
        change (unpar z (X.loc (u.1.val,u.2))).1 ∈ _
        by_cases f : (X.loc (u.1.val,u.2)).1 = z
        · obtain ⟨b,p,l,_⟩ := (X.leaf (u.1.val,u.2)).at_disj e f
          rw [l,unpar_at]
          cases b <;> simp
        · rw [unpar_off f]
          simp [f,in_]) (carry_hub.mpr lax) rfl
    exact ⟨k.val,fun r => h ((car.adj trivial trivial (X.leaf _) (X.leaf _)).mpr r)⟩

/-- A proof that uses the root i has a link with an end there whose ends are not joined. -/
theorem meets_link {X : Linking Γ} {i : Addr} (inc : Perm.Incomp Γ) (l : X.Lifts Set.univ)
    (r : X.Reaches Set.univ i) : ∃ u : Token X.ι, (X.loc u).1 = i ∧
      ¬ (raw Γ).Adj (X.loc u) (X.loc (u.1,!u.2)) := by
  by_contra no
  push Not at no
  -- then all links at i have both ends there
  let K : Set X.ι := {k | (X.loc (k,false)).1 = i}
  have both (u : Token X.ι) (h : (X.loc u).1 = i) : ∀ b, (X.loc (u.1,b)).1 = i := by
    intro b
    obtain ⟨k,a⟩ := u
    have := (no (k,a) h).1
    cases a <;> cases b <;> first | exact h | exact this.symm.trans h
  have lK : X.Lifts K := by
    intro u m y a
    obtain ⟨v,_,e,n⟩ := l (Set.mem_univ u.1) a
    have hu : (X.loc u).1 = i := both (u.1,false) m u.2
    exact ⟨v,both v ((X.hom e).1.symm.trans hu) false,e,n⟩
  obtain ⟨u,_,hu⟩ := r
  have ne : (X.keep K).hub.Nonempty := by
    rw [hub_univ.mpr (keep_lifts.mpr lK)]
    exact ⟨⟨u.1,both u hu false⟩,trivial⟩
  obtain ⟨k,h⟩ := apart_link _ Γ (X.keep K) {i} inc (fun z m => by
      rw [Finset.mem_singleton] at m; subst m; rw [← hu]; exact (X.leaf u).live)
    (fun v => Finset.mem_singleton.mpr (both (v.1.val,false) v.1.property v.2)) ne rfl
  exact h (no (k.val,false) k.property)

end PWS.LKStar.Hughes
