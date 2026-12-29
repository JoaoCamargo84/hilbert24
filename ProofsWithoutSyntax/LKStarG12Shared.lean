import ProofsWithoutSyntax.LKStarG12Single

/-!
# a1 and a2 of G12

`Clean` and `Ordered` are necessary for Mix-free inputs that use every leaf of the cut formula
once. With `clean_agrees` and `ordered_contact` they characterize agreement and contact there.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12

open PWS.LKStar.Formula
open Image (Annals)
open Atomic (StrongAt)
open Perm (Addr ASeq)
open Hughes hiding Joined Meets
open Hughes.Linking
open Mass (Net Over away Tight)

variable {Γ Δ Ω : ASeq} {A : Formula} {c i j : Addr} {P : Annals Γ} {Q : Annals Δ}

/-- Rounds keep the target without the cuts. -/
lemma rounds_rest {S t : State} (o : S.Ok) (run : Relation.ReflTransGen Round S t) :
    t.rest = S.rest := by
  induction run using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | @head S u st _ ih =>
    obtain ⟨Y,_,c,m,r⟩ := st
    obtain ⟨ok,e⟩ := r.ok (s:=⟨S.Γ,S.cuts,Y⟩) ⟨o.cut,o.clear⟩ m
    exact (ih ok).trans e

/-- The result of G8b has as many links as the proof reached in place. -/
theorem reduce_count (f : Compound.Frame Γ Δ Ω i j A) (h : Clear Ω c) (I : Input f)
    (N : NoMix P Q) (o : OnceEach P Q i j A) {Z : Annals Ω} (r : Compound.Reduce f P Q Z) :
    Fintype.card (ofAnnals Z).ι = 1 + away ((ofAnnals P).encode (ofAnnals Q) f h) {c} := by
  have n := Mass.start_net f h I.first I.second N.1 N.2 o
  obtain ⟨Z₁,e⟩ := early_total n.ok (start_lax (f:=f) h P Q) (start_rest h)
  obtain ⟨t,run,tc,tz⟩ := e.rounds
  obtain ⟨Z₀,ν,g,φ',th,_,ca,_⟩ := Mass.run_over run tc tz (core_self n.lift) n (Over.refl _) n.some_
  have big : Compound.Large Compound.graphs i j P Q Z := by
    cases A with
    | lit x s => exact (I.big x s rfl).elim
    | conj | disj => exact r
  obtain ⟨ν',g',J'⟩ := large_joined f h (single_of_lone f.first o.1) (single_of_lone f.second o.2)
    big
  have rest := (State.rest_empty tc).symm.trans ((rounds_rest n.ok run).trans (start_rest h))
  obtain ⟨Γt,ct,Xt⟩ := t
  have rest : Γt = Ω := rest
  subst rest
  have J := joined_of th
  exact ((J'.unique (encode_lone f h o) cut_at J).card).trans ca

/-- a1: if early collection agrees with G8b, then no order of the steps shares a link. -/
theorem a1 : Qa1 := by
  intro Γ Δ Ω i j A f X Y I N o ag
  obtain ⟨c,h⟩ := exists_clear (f.finite I.first I.second)
  refine (criteria_at f h).1.mpr fun w => Mass.tight_clean w
    (Mass.start_net f h I.first I.second N.1 N.2 o) ?_ c (Finset.mem_singleton_self c)
  intro Ω' e Z z
  obtain rfl : Ω = Ω' := (start_rest h).symm.trans e
  exact reduce_count f h I N o ((ag Z).mp ⟨c,h,z⟩)

/-- a2: if early collection reaches the result of G8b, then some order shares no link. -/
theorem a2 : Qa2 := by
  intro Γ Δ Ω i j A f X Y I N o ⟨Z,⟨c,h,e⟩,r⟩
  have n := Mass.start_net f h I.first I.second N.1 N.2 o
  obtain ⟨t,run,tc,tz⟩ := e.rounds
  obtain ⟨Z₀,ν,g,φ',_,su,ca,ba⟩ := Mass.run_over run tc tz (core_self n.lift) n (Over.refl _)
    n.some_
  have inj := ((Fintype.bijective_iff_surjective_and_card φ').mpr
    ⟨su,(reduce_count f h I N o r).trans ca.symm⟩).injective
  exact ⟨c,h,(ba inj).2⟩

end PWS.LKStar.G12
