import ProofsWithoutSyntax.LKStarUnitImageDecode

/-! G7c. The fixed-target relation on an addressed drawing uses all
records and all edges, without a derivation or a net in the definition. -/

namespace PWS.LKStar.Units.Image

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Perm (Addr ASeq NetAt Val PT)
open PWS.LKStar.Image (hit hit_recs recs Represents Legal localJoins Piece)
open Weak (Edge Record)

variable {ι : Type} {Γ : ASeq} {X Y : Annals Γ} {z : Addr} {A : Formula}
  {N : NetAt ι} {a : Val ι} {u v : Token ι} {s : Path}


/-- The signed coordinates are a bijection from the vertices of X onto
the live endpoints. Compare the entire leaf map and adjacency. -/
structure Matches (d : Signing X ι) (D : Weak.Drawing ι) : Prop where
  records : ∀ u z s, Record D u z s ↔ d.rows z u s
  edges : ∀ u v, Edge D u v ↔ d.C.Adj u v

theorem Decodes.matches {d : Signing X ι} (r : Decodes d N) : Matches d (Perm.E N) :=
  ⟨fun _ _ _ => r.record,fun _ _ => r.edge⟩

lemma Matches.decodes {d : Signing X ι} {S : Set ι}
    (r : Matches d (Perm.E N)) (e : targetOf N = Γ)
    (n : Perm.Distinct N S) : Decodes d N := by
  refine ⟨e,?_⟩
  intro z a m
  have k : Perm.E N z = some (graph a) := by rw [Perm.E,m]; rfl
  constructor
  · funext u s
    rw [← propext (r.records u z s)]
    apply propext
    constructor
    · exact fun h => ⟨_,k,h⟩
    · rintro ⟨g,w,b⟩
      obtain rfl := Option.some.inj (w.symm.trans k)
      exact b
  · constructor
    · have nd := n.nodup z
      rw [Perm.toksAt_of_some m] at nd
      exact nd
    · intro u v hu _
      rw [← r.edges]
      constructor
      · exact fun h => ⟨_,_,k,h⟩
      · rintro ⟨y,g,b,l⟩
        have eq : z = y := by
          by_contra ne
          obtain ⟨w,g,rfl⟩ := Option.map_eq_some_iff.mp b
          have h := n.disj z y ne
          rw [Perm.toksAt_of_some m,Perm.toksAt_of_some g] at h
          exact Multiset.disjoint_left.mp h hu (link_mem (v := w) l).1
        subst y
        obtain rfl := Option.some.inj (b.symm.trans k)
        exact l

/-- A realization is a proof with the specified sequent, a bijective
naming of its axioms and an exact comparison of its direct translation.
The endpoint labels, including singleton truth, constrain the signing. -/
def Realizes (t : PT) (X : Annals Γ) : Prop :=
  ∃ (ι : Type) (d : Signing X ι) (f : t.Wire ≃ ι), Matches d (Perm.direct t f)

theorem realizes_iff {t : PT} (ht : Perm.Proves t Γ) :
    Realizes t X ↔ ∃ (ι : Type) (d : Signing X ι) (f : t.Wire ≃ ι),
      Decodes d (Perm.annotate t f) := by
  constructor
  · rintro ⟨ι,d,f,r⟩
    rw [Perm.direct_eq_E ht.1] at r
    exact ⟨ι,d,f,r.decodes ((funext (Perm.fst_annotate t f)).trans ht.2.1)
      (Perm.distinct_annotate ht.1 f.injective)⟩
  · rintro ⟨ι,d,f,r⟩
    refine ⟨ι,d,f,?_⟩
    rw [Perm.direct_eq_E ht.1]
    exact r.matches

theorem reconstruction (X : Annals Γ) (hi : Perm.Incomp Γ) :
    Covers X ∧ JoinOK X ∧ UnitOK X ↔
    ∃ (d : Signing X (Quotient X.colouring)) (N : NetAt (Quotient X.colouring)),
      Ready d.name N ∧ Decodes d N ∧ (∀ u, Used N u ↔ hasEnd (d.name u.1) u.2) ∧
      Matches d (Perm.E N) := by
  constructor
  · rintro ⟨c,j,u⟩
    obtain ⟨d⟩ := signing X
    obtain ⟨N,r⟩ := decode d c j u
    exact ⟨d,N,r.ready hi,r,r.used,r.matches⟩
  · rintro ⟨_,_,_,r,_⟩
    exact ⟨r.covers,fun _ _ m => (r.check m).1,fun _ _ m => (r.check m).2⟩

theorem strong_image_iff (hi : Perm.Incomp Γ) (X : Annals Γ) :
    (∃ t, Perm.Proves t Γ ∧ Realizes t X) ↔ Covers X ∧ JoinOK X ∧ UnitOK X := by
  constructor
  · rintro ⟨t,ht,r⟩
    obtain ⟨_,_,_,d⟩ := (realizes_iff ht).mp r
    exact ⟨d.covers,fun _ _ m => (d.check m).1,fun _ _ m => (d.check m).2⟩
  · intro a
    obtain ⟨d,N,h,r,all,_⟩ := (reconstruction X hi).mp a
    obtain ⟨t,f,p,e⟩ := sequentialize_all h (fun i => (all _).mpr (by simp [hasEnd]))
    rw [r.target] at p
    exact ⟨t,p,(realizes_iff p).mpr ⟨_,d,f,by rw [e]; exact r⟩⟩

end PWS.LKStar.Units.Image
