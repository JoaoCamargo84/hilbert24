import ProofsWithoutSyntax.LKStarHughesListed
import ProofsWithoutSyntax.LKStarHughesTwice

/-!
# All results of the named examples

The first example is the cut between the identities of p ∧ q. If garbage is collected before
every step, the only result is the identity, as in G8b. If it is collected at the end, there
are three results. Each of them needs one Mix rule.

For the examples `context` and `twice` the lists of all results are complete too.
-/

noncomputable section

namespace PWS.LKStar.Hughes.Examples

open PWS.LKStar.Formula
open Perm (PT)
open Image (strongProof)
open Atomic (StrongAt)
open Linking Eval

/-! ## The identities of p ∧ q -/

/-- The identity of p ∧ q, with p ∧ q at the root a and its dual at the root b. -/
def identity₈ (a b : ℕ) : PT :=
  .un .or₂ [b] (.and [a] (.ax [0,a] [0,b] 0) (.ax [1,a] [1,b] 1))

/-- The cut between two identities of p ∧ q. -/
def identities : Trial := ⟨conj (lit 0 false) (lit 1 false),identity₈ 0 2,identity₈ 3 1⟩

lemma identities_setting : setting identities =
    some ([(4,disj (lit 0 true) (lit 1 true)),(1,conj (lit 0 false) (lit 1 false))],
      [(2,disj (lit 0 true) (lit 1 true)),(8,conj (lit 0 false) (lit 1 false))]) := by
  decide +kernel

/-- What is left is the conclusion of an identity again. -/
lemma identity_proves : Perm.Proves (identity₈ 3 2) identities.rest := by
  obtain ⟨_,s,_⟩ := setting_spec identities_setting
  obtain ⟨w,_,e⟩ := check_spec (t:=identity₈ 3 2)
    (G:=[(4,disj (lit 0 true) (lit 1 true)),(8,conj (lit 0 false) (lit 1 false))])
    (by decide +kernel)
  exact ⟨w,e.trans s.rest.symm,s.incomp⟩

/-- The cut between the identities of p ∧ q. With garbage collection before every step the
only result is the identity, and it is the only result of G8b. With garbage collection at
the end there are three results, which all need one Mix rule. -/
theorem identity_cut : ∃ c : identities.Cut,
    (∀ Z, Trial.Early c Z ↔ Z.toData.Iso (strongProof identity_proves).toData) ∧
    (∀ Z, Trial.Large c Z ↔ Z.toData.Iso (strongProof identity_proves).toData) ∧
    Lists (Trial.Late c) [(3,1),(4,1),(3,1)] ∧ ¬ Trial.Late c (strongProof identity_proves) := by
  obtain ⟨c,early⟩ := Trial.early_lists (k:=identities) (l:=[(2,0)]) (by decide +kernel)
  obtain ⟨_,late⟩ := Trial.late_lists (k:=identities) (l:=[(3,1),(4,1),(3,1)]) (by decide +kernel)
  obtain ⟨_,same⟩ := Trial.agree (k:=identities) (by decide +kernel)
  obtain ⟨_,s,bx,by_⟩ := setting_spec identities_setting
  have basic : Basic (identity₈ 3 2) := (check_spec (t:=identity₈ 3 2)
    (G:=[(4,disj (lit 0 true) (lit 1 true)),(8,conj (lit 0 false) (lit 1 false))])
    (by decide +kernel)).2.1
  have mem : Trial.Early c (strongProof identity_proves) :=
    s.early_mem (strong_shows c.left bx) (strong_shows c.right by_)
      (strong_shows identity_proves basic) (by decide +kernel)
  refine ⟨c,early.only mem,fun Z => (same Z).symm.trans (early.only mem Z),late,fun h => ?_⟩
  obtain ⟨n,m,_,k⟩ := late.entry h
  have := (k 0).mp (strong_free identity_proves basic)
  revert m
  rw [← Prod.eta n,← this]
  simp

/-! ## `context` and `twice` -/

/-- The axiom of p ∨ ¬p. -/
def axiom₅ : PT := .un .or₂ [0] (.ax [0,0] [1,0] 0)

def context₆ : PT :=
  .and [2] (.un .or₂ [0,2] (.and [1] (.ax [1,0,2] [0,1] 0) (.ax [1,1] [0,0,2] 0))) (.ax [1,2] [3] 0)

def twice₇ : PT :=
  .and [1] (.un .ctr [0,1] (.and [2] (.ax [0,2] [2,0,1] 0) (.ax [1,2] [3,0,1] 0))) (.ax [1,1] [3] 0)

lemma same_of {κ : Type} {U : Table κ} {T : Tab} (g : Fin T.length → κ)
    (h : Function.Bijective g) (adj : ∀ u v, U.adj (g u.1,u.2) (g v.1,v.2) = T.table.adj u v)
    (loc : ∀ u : Token (Fin T.length), code (U.loc (g u.1,u.2)).1 = (pick T[u.1] u.2).root ∧
      (U.loc (g u.1,u.2)).2 = (pick T[u.1] u.2).path) : Same U T.table :=
  Same.symm ⟨Equiv.ofBijective g h,fun u v => (adj u v).symm,fun u =>
    Prod.ext ((congrArg dec (loc u).1.symm).trans (dec_code _)) (loc u).2.symm⟩

/-- The links of T₆ and T₇ in the order of the derivations. -/
def third (n : ℕ) : Option Bool := if n = 0 then some false else if n = 1 then some true else none

lemma axiom₅_shows : (ofAnnals P₅).Shows (table axiom₅).table :=
  P₅_shows.like (same_of (fun _ => ()) (by decide +kernel) (by decide +kernel) (by decide +kernel))

lemma context₆_shows : (ofAnnals Q₆).Shows (table context₆).table :=
  Q₆_shows.like (same_of (fun k => third k) (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

lemma twice₇_shows : (ofAnnals Q₇).Shows (table twice₇).table :=
  Q₇_shows.like (same_of (fun k => third k) (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

lemma middle_seq : middle = seqOf [(1,disj (lit 0 false) (lit 0 true))] := by
  funext z
  change (if z = [0] then _ else _) = find (code z) _
  rw [find_cons]
  exact if_congr (by rw [← code_iff,eq_comm]; rfl) rfl rfl

section Conclusions

variable {A : Formula} {G : Ctx}

lemma user_seq (a : find 2 G = some (conj (lit 0 true) (lit 0 false))) (b : find 4 G = some A)
    (c : find 8 G = some (lit 0 true)) (d : ∀ r ∈ G, r.1 = 2 ∨ r.1 = 4 ∨ r.1 = 8) :
    user A = seqOf G := by
  funext z
  by_cases h : z = [1] ∨ z = [2] ∨ z = [3]
  · rcases h with rfl|rfl|rfl
    exacts [a.symm,b.symm,c.symm]
  · refine (ite_eq_right h).trans (Eq.symm (by_contra fun n => h ?_))
    obtain ⟨r,m,e⟩ := find_mem (c:=code z) n
    exact (d r m).imp (fun k => code_iff.mp (e.symm.trans k))
      (Or.imp (fun k => code_iff.mp (e.symm.trans k)) fun k => code_iff.mp (e.symm.trans k))

lemma joined_seq (b : find 4 G = some A) (c : find 8 G = some (lit 0 true))
    (d : ∀ r ∈ G, r.1 = 4 ∨ r.1 = 8) : joined A = seqOf G := by
  funext z
  by_cases h : z = [2] ∨ z = [3]
  · rcases h with rfl|rfl
    exacts [b.symm,c.symm]
  · refine (ite_eq_right h).trans (Eq.symm (by_contra fun n => h ?_))
    obtain ⟨r,m,e⟩ := find_mem (c:=code z) n
    exact (d r m).imp (fun k => code_iff.mp (e.symm.trans k)) fun k => code_iff.mp (e.symm.trans k)

end Conclusions

lemma context₆_scene : Scene [(1,disj (lit 0 false) (lit 0 true))]
    [(4,A₆),(2,conj (lit 0 true) (lit 0 false)),(8,lit 0 true)] (cut₆ A₆) where
  first := middle_seq
  second := user_seq rfl rfl rfl (by simp)
  rest := joined_seq rfl rfl (by simp [remain,drop,sift,app])
  ports := ⟨(dec_code [0]).symm,(dec_code [1]).symm⟩
  ready := by decide +kernel

lemma twice₇_scene : Scene [(1,disj (lit 0 false) (lit 0 true))]
    [(2,conj (lit 0 true) (lit 0 false)),(4,A₇),(8,lit 0 true)] (cut₆ A₇) where
  first := middle_seq
  second := user_seq rfl rfl rfl (by simp)
  rest := joined_seq rfl rfl (by simp [remain,drop,sift,app])
  ports := ⟨(dec_code [0]).symm,(dec_code [1]).symm⟩
  ready := by decide +kernel

/-- All results of `context`. Early collection has one, late collection three and G8b one. -/
theorem context_lists : Lists (EliminateEarly (cut₆ A₆) P₅ Q₆) [(3,0)] ∧
    Lists (EliminateLate (cut₆ A₆) P₅ Q₆) [(5,1),(5,1),(6,1)] ∧
      Lists (Compound.Reduce (cut₆ A₆) P₅ Q₆) [(2,0)] :=
  ⟨context₆_scene.early_lists axiom₅_shows context₆_shows (by decide +kernel),
    context₆_scene.late_lists axiom₅_shows context₆_shows (by decide +kernel),
    context₆_scene.large_lists axiom₅_shows context₆_shows P₅_free Q₆_free (by decide +kernel)⟩

/-- All results of `twice`. Early collection has three. The only result of G8b is one of
them, and it is the only one without Mix. -/
theorem twice_lists : Lists (EliminateEarly (cut₆ A₇) P₅ Q₇) [(2,0),(4,1),(4,2)] ∧
    Lists (EliminateLate (cut₆ A₇) P₅ Q₇) [(4,1),(4,2),(6,2),(6,4)] ∧
      Lists (Compound.Reduce (cut₆ A₇) P₅ Q₇) [(2,0)] ∧
        ∀ Z, Compound.Reduce (cut₆ A₇) P₅ Q₇ Z ↔ EliminateEarly (cut₆ A₇) P₅ Q₇ Z ∧
          StrongAt Z 0 := by
  have early : Lists (EliminateEarly (cut₆ A₇) P₅ Q₇) [(2,0),(4,1),(4,2)] :=
    (twice₇_scene.early_lists axiom₅_shows twice₇_shows (l:=[(4,2),(4,1),(2,0)])
      (by decide +kernel)).perm (by decide)
  have late : Lists (EliminateLate (cut₆ A₇) P₅ Q₇) [(4,1),(4,2),(6,2),(6,4)] :=
    (twice₇_scene.late_lists axiom₅_shows twice₇_shows (l:=[(4,2),(6,4),(6,2),(4,1)])
      (by decide +kernel)).perm (by decide)
  have large := twice₇_scene.large_lists axiom₅_shows twice₇_shows P₅_free Q₇_free (l:=[(2,0)])
    (by decide +kernel)
  obtain ⟨one,some_,_⟩ := outcome_spec (a:=true) (b:=true) twice₇_scene axiom₅_shows twice₇_shows
    P₅_free Q₇_free (by decide +kernel)
  obtain ⟨W,w,w'⟩ := some_.mp rfl
  refine ⟨early,late,large,fun Z => ⟨fun z => ⟨?_,?_⟩,fun ⟨z,free⟩ => ?_⟩⟩
  · exact (eliminateEarly_congr (Image.iso_refl _) (Image.iso_refl _) (one W Z w' z)).mp w
  · obtain ⟨n,m,_,k⟩ := large.entry z
    obtain rfl := List.mem_singleton.mp m
    exact (k 0).mpr rfl
  · obtain ⟨n,m,_,k⟩ := large.entry w'
    obtain rfl := List.mem_singleton.mp m
    exact ((large.only w') Z).mpr (early.unique (k:=0) (by decide) z w free ((k 0).mpr rfl))

end PWS.LKStar.Hughes.Examples
