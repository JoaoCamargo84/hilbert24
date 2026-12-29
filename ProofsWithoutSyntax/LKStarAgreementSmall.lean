import ProofsWithoutSyntax.LKStarAgreementCounts

/-!
# Late collection at every small cut

The results of late collection are renamed with the roots of the inputs. So the counts for the
sample give a statement about all small cuts: no late result is a result of G8b.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula Compound
open Image (Annals strongProof)
open Perm (Addr ASeq)
open Atomic (StrongAt)

variable {Γ Δ Ω Γ' Δ' Ω' : ASeq} {X : Annals Γ} {Y : Annals Δ} {Z : Annals Ω}
  {X' : Annals Γ'} {Y' : Annals Δ'} {i j i' j' : Addr} {A : Formula} {ρ₁ ρ₂ : Equiv.Perm Addr}
  {ρ : Addr → Addr} {S S' : State}

lemma collects_core {s t : State} (h : Relation.ReflTransGen Collects s t) :
    s.X.core.Iso t.X.core := by
  induction h with
  | refl => exact .refl _
  | tail _ h ih => exact ih.trans h.core

/-- Results with late collection are renamed. -/
theorem late_renames (a : Alike ρ S S') (o : S.Ok) (o' : S'.Ok) (e' : S'.rest = Ω')
    (h : Late S Z) : ∃ Z' : Annals Ω', Late S' Z' ∧ (ofAnnals Z).Renames ρ (ofAnnals Z') := by
  obtain ⟨t,r,n,i⟩ := h
  have lift {t t' : State} (b : Alike ρ t t') (l : t.X.Lifts Set.univ) : t'.X.Lifts Set.univ := by
    obtain ⟨m,d⟩ := b.iso
    have := (Linking.lifts_renames m d b.root _).mp l
    rwa [Set.image_univ,m.e.surjective.range_eq] at this
  have go : ∃ t', Relation.ReflTransGen Reduce S' t' ∧ Alike ρ t t' ∧ t.Ok ∧ t'.Ok ∧
      t'.rest = S'.rest := by
    clear n i
    induction r with
    | refl => exact ⟨S',.refl,a,o,o',rfl⟩
    | tail _ h ih =>
      obtain ⟨u,r,b,p,p',e⟩ := ih
      obtain ⟨v,k,d⟩ := b.reduce p p' h
      exact ⟨v,r.tail k,d,(Step.ok (.inl h) p).1,(Step.ok (.inl k) p').1,
        (Step.ok (.inl k) p').2.trans e⟩
  obtain ⟨t',r',b,p,p',e⟩ := go
  obtain ⟨u,c,out,cuts,l,j⟩ := collect_run t
  have go : ∃ u', Relation.ReflTransGen Collects t' u' ∧ Alike ρ u u' ∧ u.Ok ∧ u'.Ok ∧
      u'.rest = t'.rest := by
    clear out cuts l j
    induction c with
    | refl => exact ⟨t',.refl,b,p,p',rfl⟩
    | tail _ h ih =>
      obtain ⟨u,r,b,p,p',e⟩ := ih
      obtain ⟨v,k,d⟩ := b.collect h
      exact ⟨v,r.tail k,d,(Step.ok (.inr h) p).1,(Step.ok (.inr k) p').1,
        (Step.ok (.inr k) p').2.trans e⟩
  obtain ⟨u',c',b',_,_,f⟩ := go
  have n' := b'.no_cuts (cuts.trans n)
  have l' := lift b' l
  obtain rfl : u'.Γ = Ω' := (State.rest_empty n').symm.trans (f.trans (e.trans e'))
  have some_ : Nonempty u'.X.ι := by
    obtain ⟨m,_⟩ := b'.iso
    obtain ⟨g,_⟩ := j.symm.trans i
    exact (ofAnnals_live Z).map fun u => m.e (g.symm u)
  have final := (ofAnnals_proof u'.X some_ l').symm
  exact ⟨_,⟨t',r',b.no_cuts n,(collects_core c').trans ((Linking.core_self l').trans final)⟩,
    (Linking.Renames.iso_left (i.symm.trans j) b'.iso).iso_right final⟩

theorem late_turned (t : Turned Γ Δ Γ' Δ' i j i' j' ρ₁ ρ₂) (f : Frame Γ Δ Ω i j A)
    (f' : Frame Γ' Δ' Ω' i' j' A) (fin : (Image.rootsOf Ω').Finite)
    (x : (ofAnnals X).Renames ρ₁ (ofAnnals X')) (y : (ofAnnals Y).Renames ρ₂ (ofAnnals Y'))
    (r : EliminateLate f X Y Z) : ∃ Z' : Annals Ω', EliminateLate f' X' Y' Z' ∧
      (ofAnnals Z).Renames (glue Γ i ρ₁ ρ₂) (ofAnnals Z') := by
  obtain ⟨c,h,r⟩ := r
  obtain ⟨c',h'⟩ := exists_clear fin
  obtain ⟨Z',r',k⟩ := late_renames (start_turned t f f' h h' x y) (start_ok h) (start_ok h')
    (start_rest h') r
  exact ⟨Z',⟨c',h',r'⟩,k.congr fun z n => turn_off (h z n)⟩

namespace Sample

/-- At a small cut no result of late collection is a result of G8b. -/
theorem small_late (h : Small X Y i j A) (f : Frame Γ Δ Ω i j A) (o : Perm.Incomp Ω)
    (Z : Annals Ω) (z : EliminateLate f X Y Z) : ¬ Compound.Reduce f X Y Z := by
  intro l
  obtain ⟨k,m,e,s⟩ := sample_complete h
  have c := sample_counts.2.1 k m
  subst e
  have small := sample_small k m c
  obtain ⟨⟨ρ₁,a,e,x⟩,⟨ρ₂,b,d,y⟩⟩ := s c
  have compound : ∀ a s, k.A ≠ lit a s := by
    obtain ⟨B,C,q⟩ := h.disj
    intro a s e
    rw [q] at e; cases e
  have t : Turned Γ Δ k.x.concl k.y.concl i j [0] [1] ρ₁ ρ₂ := ⟨a,b,e,d⟩
  have r := results_turned t compound f c.frame h.left.target h.right.target o small.left.target
    small.right.target (rest_incomp m c) x y
  obtain ⟨Z',z',q⟩ := late_turned t f c.frame (c.frame.finite small.left.target small.right.target)
    x y z
  exact (late_apart k m c Z' z').2 ((r.large q).mp l)

end Sample

end PWS.LKStar.Hughes
