import ProofsWithoutSyntax.LKStarHughesCross

/-!
# Agreement with G8a when both proofs use the cut literal

Hughes's reduction and G8a have the same results iff neither input has a
subproof that avoids the cut literal. Otherwise no result is shared, except
in one crossed case.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Perm (Addr ASeq)
open Ports (flip)
open Atomic (Port Allowed compose)
open Image (Annals rootsOf)
open Linking

variable {Γ Δ Ω : ASeq} {i j c : Addr} {x : ℕ} {s : Bool}
variable {f : Compound.Frame Γ Δ Ω i j (lit x s)} {P : Annals Γ} {Q : Annals Δ} {Z : Annals Ω}

/-! ## The conditions on the inputs -/

/-- P has a subproof that avoids the root i. -/
def Spare (P : Annals Γ) (i : Addr) : Prop := (ofAnnals P).Residual i

lemma Linking.Iso.reaches {X Y : Linking Γ} (h : X.Iso Y) :
    X.Reaches Set.univ i ↔ Y.Reaches Set.univ i := by
  obtain ⟨e,_,b⟩ := h
  constructor
  · rintro ⟨u,_,r⟩; exact ⟨(e u.1,u.2),trivial,by rw [b]; exact r⟩
  · rintro ⟨u,_,r⟩
    refine ⟨(e.symm u.1,u.2),trivial,?_⟩
    rw [← b]
    change (Y.loc (e (e.symm u.1),u.2)).1 = i
    rwa [e.apply_symm_apply]

/-- A spare part is a set of links of P that is an Annals proof over the same
target and has no vertex at i. -/
theorem spare_iff : Spare P i ↔ ∃ (K : Set (ofAnnals P).ι) (U : Annals Γ),
    (ofAnnals U).Iso ((ofAnnals P).keep K) ∧ ¬ Meets U i := by
  have reach (K : Set (ofAnnals P).ι) :
      ((ofAnnals P).keep K).Reaches Set.univ i ↔ (ofAnnals P).Reaches K i :=
    ⟨fun ⟨u,_,r⟩ => ⟨(u.1.val,u.2),u.1.property,r⟩,
      fun ⟨u,m,r⟩ => ⟨(⟨u.1,m⟩,u.2),trivial,r⟩⟩
  constructor
  · rintro ⟨K,n,h,r⟩
    have e := ofAnnals_proof ((ofAnnals P).keep K) n.to_subtype (keep_lifts.mpr h)
    refine ⟨K,_,e,?_⟩
    rw [← ofAnnals_reaches,e.reaches,reach]
    exact r
  · rintro ⟨K,U,e,r⟩
    rw [← ofAnnals_reaches,e.reaches,reach] at r
    refine ⟨K,?_,keep_lifts.mp (e.lifts.mp (ofAnnals_lifts U)),r⟩
    obtain ⟨φ,_,_⟩ := e
    obtain ⟨k⟩ := ofAnnals_live U
    exact ⟨(φ k).val,(φ k).property⟩

lemma through_mult (P : Annals Γ) (h : Γ i = some (lit x s)) :
    (ofAnnals P).through i s = (Port.of P h).mult := by
  rw [← hits_card P h,Nat.card_eq_fintype_card]; rfl

lemma through_pos (h : Γ i = some (lit x s)) (m : Meets P i) : 0 < (ofAnnals P).through i s :=
  Fintype.card_pos_iff.mpr ((hits_meets P h).mpr m).to_subtype

/-! ## The two results -/

/-- The two results of Hughes's reduction, at any time of collection. -/
theorem both_hit (hP : Meets P i) (hQ : Meets Q j) (h : Clear Ω c) : Eliminate f P Q Z ↔
    (first (ofAnnals P) (ofAnnals Q) (frame_facing f)).Iso (ofAnnals Z) ∨
      (first (ofAnnals Q) (ofAnnals P) (frame_facing f).swap).Iso (ofAnnals Z) := by
  have one := reduct_proof (frame_facing f) (ofAnnals_lifts P) (ofAnnals_lifts Q)
    fun _ => (ofAnnals_reaches Q j).mpr hQ
  have two := reduct_proof (frame_facing f).swap (ofAnnals_lifts Q) (ofAnnals_lifts P)
    fun _ => (ofAnnals_reaches P i).mpr hP
  rw [eliminate_two (iff_of_true hP hQ) c h]
  exact or_congr ⟨one.symm.trans,one.trans⟩ ⟨two.symm.trans,two.trans⟩

/-- f1[f2] as an Annals proof. -/
theorem first_proof (hP : Meets P i) (hQ : Meets Q j) :
    ∃ Z : Annals Ω, (first (ofAnnals P) (ofAnnals Q) (frame_facing f)).Iso (ofAnnals Z) := by
  have one := reduct_proof (frame_facing f) (ofAnnals_lifts P) (ofAnnals_lifts Q)
    fun _ => (ofAnnals_reaches Q j).mpr hQ
  have l := (one.lifts).mp (core_lifts _)
  have n : Nonempty (first (ofAnnals P) (ofAnnals Q) (frame_facing f)).ι := by
    obtain ⟨k,m⟩ := (hits_meets P f.first).mpr hP
    obtain ⟨v⟩ := ofAnnals_live Q
    exact ⟨.inl (.inr (⟨k,m⟩,v))⟩
  exact ⟨_,(ofAnnals_proof _ n l).symm⟩

theorem second_proof (hP : Meets P i) (hQ : Meets Q j) :
    ∃ Z : Annals Ω, (first (ofAnnals Q) (ofAnnals P) (frame_facing f).swap).Iso (ofAnnals Z) := by
  have two := reduct_proof (frame_facing f).swap (ofAnnals_lifts Q) (ofAnnals_lifts P)
    fun _ => (ofAnnals_reaches P i).mpr hP
  have l := (two.lifts).mp (core_lifts _)
  have n : Nonempty (first (ofAnnals Q) (ofAnnals P) (frame_facing f).swap).ι := by
    obtain ⟨k,m⟩ := (hits_meets Q f.second).mpr hQ
    obtain ⟨v⟩ := ofAnnals_live P
    exact ⟨.inl (.inr (⟨k,m⟩,v))⟩
  exact ⟨_,(ofAnnals_proof _ n l).symm⟩

/-- P has a link that avoids the cut literal, Q uses the cut literal once
more than P, the links of P at the cut literal have no edges, no subproof of
Q avoids the cut literal, and either P uses the cut literal once or all links
of Q use it and Q has no edges. -/
abbrev Exceptional (P : Annals Γ) (Q : Annals Δ) (i j : Addr) (s : Bool) : Prop :=
  Crossed (ofAnnals P) (ofAnnals Q) i j s

/-- When the hub of f1[f2] is a result of G8a. -/
theorem first_shared (hP : Meets P i) (hQ : Meets Q j) :
    (∃ Z, (first (ofAnnals P) (ofAnnals Q) (frame_facing f)).Iso (ofAnnals Z) ∧
      Compound.Reduce f P Q Z) ↔ (¬ Spare P i ∧ ¬ Spare Q j) ∨ Exceptional P Q i j s := by
  refine .trans ?_ (first_agrees (frame_facing f) f.apart (ofAnnals_lifts P)
    (through_pos f.first hP) (through_pos f.second hQ))
  constructor
  · rintro ⟨Z,e,r⟩
    exact ((g8a_iff hP hQ).mp r).imp (fun r => e.trans r.symm) (fun r => e.trans r.symm)
  · intro r
    obtain ⟨Z,e⟩ := first_proof (f:=f) hP hQ
    exact ⟨Z,e,(g8a_iff hP hQ).mpr (r.imp (fun r => r.symm.trans e) (fun r => r.symm.trans e))⟩

/-- When the hub of f2[f1] is a result of G8a. -/
theorem second_shared (hP : Meets P i) (hQ : Meets Q j) :
    (∃ Z, (first (ofAnnals Q) (ofAnnals P) (frame_facing f).swap).Iso (ofAnnals Z) ∧
      Compound.Reduce f P Q Z) ↔ (¬ Spare P i ∧ ¬ Spare Q j) ∨ Exceptional Q P j i (!s) := by
  have hP' : 0 < (ofAnnals P).through i (!(!s)) := by
    rw [Bool.not_not]; exact through_pos f.first hP
  have flip : ((ofAnnals P).insert (ofAnnals Q) (frame_facing f).swap.swap).Iso
      ((ofAnnals P).insert (ofAnnals Q) (frame_facing f)) := by
    cases s <;> exact Iso.refl _
  refine .trans ?_ ((first_agrees (frame_facing f).swap f.swap.apart (ofAnnals_lifts Q)
    (through_pos f.second hQ) hP').trans (or_congr_left and_comm))
  constructor
  · rintro ⟨Z,e,r⟩
    exact ((g8a_iff hP hQ).mp r).symm.imp (fun r => e.trans r.symm)
      (fun r => e.trans (flip.trans r).symm)
  · intro r
    obtain ⟨Z,e⟩ := second_proof (f:=f) hP hQ
    exact ⟨Z,e,(g8a_iff hP hQ).mpr (r.symm.imp (fun r => (r.trans flip).symm.trans e)
      (fun r => r.symm.trans e))⟩

lemma Exceptional.spare (h : Exceptional P Q i j s) (e : Γ i = some (lit x s))
    (w : Within Γ Ω i) : Spare P i := Crossed.residual h e w (ofAnnals_lifts P)

/-- Exactly when some result is shared. -/
theorem shared_iff (hP : Meets P i) (hQ : Meets Q j) (h : Clear Ω c) :
    (∃ Z, Eliminate f P Q Z ∧ Compound.Reduce f P Q Z) ↔
      (¬ Spare P i ∧ ¬ Spare Q j) ∨ Exceptional P Q i j s ∨ Exceptional Q P j i (!s) := by
  constructor
  · rintro ⟨Z,e,r⟩
    rcases (both_hit hP hQ h).mp e with e|e
    · exact ((first_shared hP hQ).mp ⟨Z,e,r⟩).imp_right .inl
    · exact ((second_shared hP hQ).mp ⟨Z,e,r⟩).imp_right .inr
  · rintro (k|k|k)
    · obtain ⟨Z,e,r⟩ := (first_shared (f:=f) hP hQ).mpr (.inl k)
      exact ⟨Z,(both_hit hP hQ h).mpr (.inl e),r⟩
    · obtain ⟨Z,e,r⟩ := (first_shared (f:=f) hP hQ).mpr (.inr k)
      exact ⟨Z,(both_hit hP hQ h).mpr (.inl e),r⟩
    · obtain ⟨Z,e,r⟩ := (second_shared (f:=f) hP hQ).mpr (.inr k)
      exact ⟨Z,(both_hit hP hQ h).mpr (.inr e),r⟩

/-- Hughes's reduction and G8a have the same results iff neither input has a
subproof that avoids the cut literal. -/
theorem agree_iff (hP : Meets P i) (hQ : Meets Q j) (h : Clear Ω c) :
    (∀ Z, Eliminate f P Q Z ↔ Compound.Reduce f P Q Z) ↔ ¬ Spare P i ∧ ¬ Spare Q j := by
  constructor
  · intro same
    obtain ⟨Z,e⟩ := first_proof (f:=f) hP hQ
    obtain ⟨Z',e'⟩ := second_proof (f:=f) hP hQ
    have a := (first_shared hP hQ).mp ⟨Z,e,(same Z).mp ((both_hit hP hQ h).mpr (.inl e))⟩
    have b := (second_shared hP hQ).mp ⟨Z',e',(same Z').mp ((both_hit hP hQ h).mpr (.inr e'))⟩
    rcases a with a|a
    · exact a
    rcases b with b|b
    · exact b
    exact (b.clean (a.spare f.first (frame_facing f).left)).elim
  · rintro ⟨a,b⟩ Z
    rw [both_hit hP hQ h,g8a_iff hP hQ]
    have one := first_plain (frame_facing f) a b
    have two := first_plain (frame_facing f).swap b a
    exact or_congr ⟨one.symm.trans,one.trans⟩ ⟨two.symm.trans,two.trans⟩

/-- The two orientations of G8a have isomorphic results iff each proof uses
the cut literal once or the other has only cut links and no edges. -/
theorem orientations_iff (ok : Allowed (Port.of P f.first) (Port.of Q (a:=x) (s:=!s) f.second))
    (ok' : Allowed (Port.of Q (a:=x) (s:=!s) f.second) (Port.of P f.first))
    (hP : Meets P i) (hQ : Meets Q j) :
    (compose (f.atom P Q) ok).toData.Iso (compose (f.atom P Q).swap ok').toData ↔
      ((Port.of P f.first).mult = 1 ∨ (ofAnnals Q).Plain j (!s)) ∧
        ((Port.of Q (a:=x) (s:=!s) f.second).mult = 1 ∨ (ofAnnals P).Plain i s) := by
  have key := orient_iff (frame_facing f) f.apart (through_pos f.first hP)
    (through_pos f.second hQ)
  rw [through_mult P f.first,through_mult Q (x:=x) (s:=!s) f.second] at key
  have one := separated_compose f P Q ok
  have two := separated_compose_swap f P Q ok'
  rw [← ofAnnals_iso]
  exact ⟨fun e => key.mp (one.trans (e.trans two.symm)),
    fun k => one.symm.trans ((key.mpr k).trans two)⟩

end PWS.LKStar.Hughes
