import ProofsWithoutSyntax.LKStarHughesLiteral
import ProofsWithoutSyntax.LKStarCompoundReduce

/-!
# The separated variant is G8a

Inserting Y into X without encoding and projecting gives exactly
`Atomic.compose` in the orientation that copies Y. When both cut fibres are
nonempty, the results of Hughes add the residual couples that lift alone.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Image (Annals iso_symm iso_trans)
open Perm (Addr ASeq)
open Atomic (Port Allowed compose signOut proj graphOf adj_def rel)
open Linking

variable {Γ Δ Ω : ASeq} {i j : Addr} {x : ℕ} {s : Bool} {ι : Type}

/-! ## Signed proofs -/

/-- An Annals proof on the wires of a signing. -/
def signed {X : Annals Γ} [Fintype ι] (d : Image.Signing X ι) : Linking Γ where
  ι := ι
  C := d.C
  loc := fun u => loc (d.tips u)
  name := d.name
  leaf := fun u => d.label u ▸ loc_leaf _
  hom := fun e => (loc_adj _ _).mpr (d.hom e)
  p4 := (isCograph_iff.mp d.nice.1).2
  col := fun _ _ h => d.nice.2.1 h
  nice := d.nice.2.2

theorem signed_iso {X : Annals Γ} [Fintype ι] (d : Image.Signing X ι) :
    (ofAnnals X).Iso (signed d) := by
  refine coupling_iso.mp (iso_trans (ofAnnals_data X) (iso_symm
    ⟨d.e,fun _ _ => Iff.rfl,fun u v => (d.colour u v).symm,fun u => ?_⟩))
  exact loc_injective ((signed d).site_loc u).symm

lemma port_facing {L R : Port} (g : Atomic.Frame L R Ω) :
    Facing L.Γ R.Γ Ω L.x R.x L.a L.s :=
  ⟨L.lit,by rw [R.lit,g.atom,g.sign],g.left,g.right⟩

/-- Insertion on ports is the composite graph of G8a. -/
theorem separated_ports {L R : Port} (g : Atomic.Frame L R Ω) (ok : Allowed L R) :
    ((signed L.d).insert (signed R.d) (port_facing g)).Iso (signed (signOut g ok)) := by
  have key (w : Atomic.Ends L R) :
      origin (signed R.d) ((signed L.d).hits L.x L.s) R.x w = proj L R w := by
    rcases w with ⟨k|⟨k,v⟩,b⟩
    · rfl
    · by_cases q : R.atRoot (v,b)
      · exact (origin_moved (X:=signed L.d) (Y:=signed R.d) (S:=(signed L.d).hits L.x L.s)
          (v:=(v,b)) k q).trans (Atomic.proj_hit (R:=R) k (v:=(v,b)) q).symm
      · exact (origin_kept (X:=signed L.d) (Y:=signed R.d) (S:=(signed L.d).hits L.x L.s)
          (v:=(v,b)) k q).trans (Atomic.proj_cp (R:=R) k (v:=(v,b)) q).symm
  refine ⟨Equiv.refl _,?_,?_⟩
  · intro (u : Atomic.Ends L R) (v : Atomic.Ends L R)
    change (sheet (signed L.d) (signed R.d) ((signed L.d).hits L.x L.s)).Adj
      (origin (signed R.d) ((signed L.d).hits L.x L.s) R.x u)
      (origin (signed R.d) ((signed L.d).hits L.x L.s) R.x v) ↔ (graphOf L R).Adj u v
    rw [key,key,adj_def]
    rcases proj L R u with a|⟨k,a⟩ <;> rcases proj L R v with b|⟨l,b⟩ <;> exact Iff.rfl
  · intro (u : Atomic.Ends L R)
    change loc (g.tip u) = Sum.elim (signed L.d).loc (fun q => (signed R.d).loc q.2)
      (origin (signed R.d) ((signed L.d).hits L.x L.s) R.x u)
    rw [key]
    cases e : proj L R u with
    | inl a => rw [g.left_tip e]; rfl
    | inr a => rw [g.right_tip e]; rfl

/-- The separated variant at a literal cut is `Atomic.compose`. -/
theorem separated_compose (f : Compound.Frame Γ Δ Ω i j (lit x s)) (P : Annals Γ) (Q : Annals Δ)
    (ok : Allowed (Port.of P f.first) (Port.of Q (a:=x) (s:=!s) f.second)) :
    ((ofAnnals P).insert (ofAnnals Q) (frame_facing f)).Iso
      (ofAnnals (compose (f.atom P Q) ok)) :=
  (insert_congr (signed_iso (Port.of P f.first).d)
    (signed_iso (Port.of Q (a:=x) (s:=!s) f.second).d) (frame_facing f)).trans
    ((separated_ports (f.atom P Q) ok).trans (Iso.symm (signed_iso _)))

theorem separated_compose_swap (f : Compound.Frame Γ Δ Ω i j (lit x s)) (P : Annals Γ)
    (Q : Annals Δ) (ok : Allowed (Port.of Q (a:=x) (s:=!s) f.second) (Port.of P f.first)) :
    ((ofAnnals Q).insert (ofAnnals P) (frame_facing f).swap).Iso
      (ofAnnals (compose (f.atom P Q).swap ok)) :=
  (insert_congr (signed_iso (Port.of Q (a:=x) (s:=!s) f.second).d)
    (signed_iso (Port.of P f.first).d) (frame_facing f).swap).trans
    ((separated_ports (f.atom P Q).swap ok).trans (Iso.symm (signed_iso _)))

/-! ## Hits -/

lemma hits_meets (P : Annals Γ) (h : Γ i = some (lit x s)) :
    ((ofAnnals P).hits i s).Nonempty ↔ Meets P i := by
  rw [← ofAnnals_reaches]
  constructor
  · rintro ⟨k,m⟩; exact ⟨(k,s),trivial,m⟩
  · rintro ⟨u,_,e⟩; exact ⟨u.1,(ofAnnals P).hits_complete h u e⟩

lemma port_meets (P : Annals Γ) (h : Γ i = some (lit x s)) :
    Nonempty (Port.of P h).Hit ↔ Meets P i :=
  ⟨fun ⟨k⟩ => ⟨_,((Port.of P h).fibre k).property⟩,fun ⟨v,e⟩ => ⟨(Port.of P h).fibre.symm ⟨v,e⟩⟩⟩

/-- The number of couples through the cut literal is that of G8a. -/
lemma hits_card (P : Annals Γ) (h : Γ i = some (lit x s)) :
    Nat.card ((ofAnnals P).hits i s) = (Port.of P h).mult := by
  obtain ⟨m,d⟩ := renames_id.mpr (signed_iso (Port.of P h).d)
  refine Nat.card_congr (m.e.subtypeEquiv fun k => ?_)
  change _ ↔ ((signed (Port.of P h).d).loc (m.tok (k,s))).1 = i
  rw [d]; rfl

/-! ## Agreement when both fibres are nonempty -/

variable {f : Compound.Frame Γ Δ Ω i j (lit x s)} {P : Annals Γ} {Q : Annals Δ} {Z : Annals Ω}

/-- G8a in terms of the separated variant. -/
theorem g8a_iff (hP : Meets P i) (hQ : Meets Q j) : Compound.Reduce f P Q Z ↔
    ((ofAnnals P).insert (ofAnnals Q) (frame_facing f)).Iso (ofAnnals Z) ∨
      ((ofAnnals Q).insert (ofAnnals P) (frame_facing f).swap).Iso (ofAnnals Z) := by
  have one : Allowed (Port.of P f.first) (Port.of Q (a:=x) (s:=!s) f.second) :=
    fun _ => (port_meets Q f.second).mpr hQ
  have two : Allowed (Port.of Q (a:=x) (s:=!s) f.second) (Port.of P f.first) :=
    fun _ => (port_meets P f.first).mpr hP
  refine (Compound.atomic_agreement f).trans (or_congr ⟨?_,?_⟩ ⟨?_,?_⟩)
  · exact fun ⟨k,e⟩ => (separated_compose f P Q k).trans (ofAnnals_iso.mpr e)
  · exact fun e => ⟨one,ofAnnals_iso.mp ((Iso.symm (separated_compose f P Q one)).trans e)⟩
  · exact fun ⟨k,e⟩ => (separated_compose_swap f P Q k).trans (ofAnnals_iso.mpr e)
  · exact fun e => ⟨two,ofAnnals_iso.mp ((Iso.symm (separated_compose_swap f P Q two)).trans e)⟩

/-- The couples of X that avoid the cut literal and lift without the others. -/
abbrev extras (X : Linking Γ) (i : Addr) (h : Within Γ Ω i) : Linking Ω := (X.rest i h).core

/-- The hub of f1[f2] read on the inputs. Both inputs lift everywhere. -/
theorem reduct_proof {X : Linking Γ} {Y : Linking Δ} (g : Facing Γ Δ Ω i j x s)
    (a : X.Lifts Set.univ) (b : Y.Lifts Set.univ)
    (live : (X.hits i s).Nonempty → Y.Reaches Set.univ j) : (X.reduct Y g).core.Iso
      ((X.insert Y g).mix ((copies (X.hits i s) (extras X i g.left)).mix (extras Y j g.right))) :=
  (reduct_core g).trans (mix_congr (core_self (insert_lifts g a b live)) (.refl _))

lemma kept_total {X : Linking Γ} (l : X.Lifts Set.univ) {K : Set X.ι} (h : Kept X K) :
    K = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun k => ?_
  exact collects_keep h (hub_univ.mpr l ▸ Set.mem_univ k)

/-- If both cut fibres are empty or both are not, garbage collection before
the reduction does nothing, and there are exactly two results. -/
theorem eliminate_two (e : Meets P i ↔ Meets Q j) (c : Addr) (h : Clear Ω c) :
    Eliminate f P Q Z ↔
      ((ofAnnals P).reduct (ofAnnals Q) (frame_facing f)).core.Iso (ofAnnals Z) ∨
        ((ofAnnals Q).reduct (ofAnnals P) (frame_facing f).swap).core.Iso (ofAnnals Z) := by
  have l : ((ofAnnals P).encode (ofAnnals Q) f h).Lifts Set.univ := by
    have := encode_lifts (X:=ofAnnals P) (Y:=ofAnnals Q) (f:=f) (h:=h) (K:=Set.univ) (J:=Set.univ)
    rw [both_univ] at this
    refine this.mpr ⟨ofAnnals_lifts P,ofAnnals_lifts Q,?_⟩
    rw [ofAnnals_reaches,ofAnnals_reaches]
    exact e
  have one := (reduct_congr (keep_univ (ofAnnals P)) (keep_univ (ofAnnals Q))
    (frame_facing f)).core
  have two := (reduct_congr (keep_univ (ofAnnals Q)) (keep_univ (ofAnnals P))
    (frame_facing f).swap).core
  rw [eliminate_literal f h]
  constructor
  · rintro ⟨K,k,r⟩
    obtain rfl := kept_total l k
    exact r.imp (fun r => (Iso.symm one).trans r) (fun r => (Iso.symm two).trans r)
  · intro r
    exact ⟨Set.univ,.refl,r.imp (fun r => one.trans r) (fun r => two.trans r)⟩

end PWS.LKStar.Hughes
