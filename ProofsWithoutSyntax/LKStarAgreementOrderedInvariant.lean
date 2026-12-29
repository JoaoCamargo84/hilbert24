import ProofsWithoutSyntax.LKStarAgreementInvariant
import ProofsWithoutSyntax.LKStarAgreementOrdered

/-!
# The order of the connectives and renaming

Whether the connectives have an order without shared links depends only on the isomorphism
classes of the inputs, and not on the roots or on the order of the inputs.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Compound (Frame)
open Image (Annals)
open Perm (Addr ASeq)

variable {S S' : State} {c c' : Addr} {r : Bool}

namespace Same

variable (e : Same S S' c c' r)

include e

lemma tied (k : S.cuts = {c}) (k' : S'.cuts = {c'}) {R R' : Reduced} (h : R' c' = R c) {w x y}
    (t : Relation.EqvGen (Tied S R c w) x y) :
    Relation.EqvGen (Tied S' R' c' w) (e.m.e x) (e.m.e y) := by
  induction t with
  | rel x y t =>
    refine .rel _ _ ?_
    cases t with
    | @edge u v a n =>
      exact .edge (u:=e.m.tok u) (v:=e.m.tok v) ((e.m.adj u v).mp a) (mt (e.out u).mp n)
    | @port u v d s t p q m a b i n =>
      obtain rfl : d = c := by rw [k] at m; exact Finset.mem_singleton.mp m
      refine .port (u:=e.m.tok u) (v:=e.m.tok v) (by rw [k']; exact Finset.mem_singleton_self _)
        ((e.at_ u s p).mpr a) ((e.at_ v t q).mpr b) (by rw [h]; exact i) ?_
      rw [h]
      exact fun x => n ⟨rfl,x.2⟩
  | refl => exact .refl _
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h k => exact h.trans _ _ _ k

lemma apart (k : S.cuts = {c}) (k' : S'.cuts = {c'}) {R R' : Reduced} (h : R' c' = R c) {w}
    (a : Apart S' R' c' w) : Apart S R c w := by
  intro u v s t p q x y z
  obtain ⟨i,j⟩ := a ((e.at_ u s _).mpr x) ((e.at_ v t _).mpr y) (e.tied k k' h z)
  exact ⟨by simpa using i,fun a b p' q' f g => (j f g).imp id fun n l => n ((e.raw u v).mpr l)⟩

theorem schedule (k : S.cuts = {c}) (k' : S'.cuts = {c'}) {R : Reduced} (p : Schedule S R) :
    ∀ {R' : Reduced}, R' c' = R c → Schedule S' R' := by
  have one {d} (m : d ∈ S.cuts) : d = c := by rw [k] at m; exact Finset.mem_singleton.mp m
  induction p with
  | done h =>
    intro R' j
    refine .done fun u d s p q m x => ?_
    obtain rfl : d = c' := by rw [k'] at m; exact Finset.mem_singleton.mp m
    rw [← e.back u] at x
    rw [j]
    refine h (e.m.e.symm u.1,u.2) c (r ^^ s) p q (by rw [k]; exact Finset.mem_singleton_self _)
      ((e.at_ _ _ _).mp ?_)
    rw [twist]; exact x
  | @step R d w u s p m x up n a _ ih =>
    intro R' j
    obtain rfl := one m
    refine .step (d:=c') (w:=w) (u:=e.m.tok u) (by rw [k']; exact Finset.mem_singleton_self _)
      ((e.at_ u s _).mpr x) (by rw [j]; exact up) (by rw [j]; exact n)
      (e.symm.apart k' k j.symm a) (ih ?_)
    funext v
    simp only [more,j,true_and]

theorem schedule_iff (k : S.cuts = {c}) (k' : S'.cuts = {c'}) :
    Schedule S untouched ↔ Schedule S' untouched :=
  ⟨fun p => e.schedule k k' p rfl,fun p => e.symm.schedule k' k p rfl⟩

end Same

variable {Γ Δ Ω Γ' Δ' Ω' : ASeq} {i j i' j' : Addr} {A : Formula} {ρ₁ ρ₂ : Equiv.Perm Addr}
  {X : Annals Γ} {Y : Annals Δ} {X' : Annals Γ'} {Y' : Annals Δ'}

/-- One fresh root decides whether there is an order. -/
theorem ordered_at (f : Frame Γ Δ Ω i j A) (h : Clear Ω c) :
    Ordered f X Y ↔ Schedule (start f h (ofAnnals X) (ofAnnals Y)) untouched := by
  refine ⟨fun ⟨d,g,p⟩ => ?_,fun p => ⟨c,h,p⟩⟩
  obtain ⟨e⟩ := start_same (ρ₁:=1) (ρ₂:=1) (X:=X) (Y:=Y) (X':=X) (Y':=Y)
    ⟨rfl,rfl,fun _ => rfl,fun _ => rfl⟩ f f g h (Linking.renames_id.mpr (.refl _))
    (Linking.renames_id.mpr (.refl _))
  exact (e.schedule_iff rfl rfl).mp p

theorem ordered_turned (t : Turned Γ Δ Γ' Δ' i j i' j' ρ₁ ρ₂) (f : Frame Γ Δ Ω i j A)
    (f' : Frame Γ' Δ' Ω' i' j' A) (n : (Image.rootsOf Ω).Finite) (n' : (Image.rootsOf Ω').Finite)
    (x : (ofAnnals X).Renames ρ₁ (ofAnnals X')) (y : (ofAnnals Y).Renames ρ₂ (ofAnnals Y')) :
    Ordered f X Y ↔ Ordered f' X' Y' := by
  obtain ⟨c,h⟩ := exists_clear n
  obtain ⟨c',h'⟩ := exists_clear n'
  obtain ⟨e⟩ := start_same t f f' h h' x y
  exact (ordered_at f h).trans ((e.schedule_iff rfl rfl).trans (ordered_at f' h').symm)

theorem ordered_iso (f : Frame Γ Δ Ω i j A) (n : (Image.rootsOf Ω).Finite) {X' : Annals Γ}
    {Y' : Annals Δ} (x : X.toData.Iso X'.toData) (y : Y.toData.Iso Y'.toData) :
    Ordered f X Y ↔ Ordered f X' Y' :=
  ordered_turned (ρ₁:=1) (ρ₂:=1) ⟨rfl,rfl,fun _ => rfl,fun _ => rfl⟩ f f n n
    (Linking.renames_id.mpr (ofAnnals_iso.mpr x)) (Linking.renames_id.mpr (ofAnnals_iso.mpr y))

theorem ordered_exchange (f : Frame Γ Δ Ω i j A) (n : (Image.rootsOf Ω).Finite) :
    Ordered f.swap Y X ↔ Ordered f X Y := by
  obtain ⟨c,h⟩ := exists_clear n
  obtain ⟨e⟩ := (start_mirror f h (ofAnnals X) (ofAnnals Y)).same (Finset.mem_singleton_self c)
  exact (ordered_at f.swap h).trans ((e.schedule_iff rfl rfl).symm.trans (ordered_at f h).symm)

end PWS.LKStar.Hughes
