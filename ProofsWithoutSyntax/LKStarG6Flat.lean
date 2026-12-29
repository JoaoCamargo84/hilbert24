import ProofsWithoutSyntax.LKStarG6Slots

namespace PWS.LKStar.Image

open PWS.LKStar.Formula Graph
open Perm (Addr ASeq NetAt Val PT)
open Weak (Site FG Edge Record)

variable {V W ι : Type} {Γ : ASeq} {A : Formula} {z : Addr}
  {G : SimpleGraph (Token ι)} {N : NetAt ι} {name : ι → ℕ} {a : Val ι}
  {h : Token ι → Site Γ} {u v : Token ι} {s : Path}

variable {Δ : Seq} {zs : List Addr}

def drawingAt (zs : List Addr) (g : CP ι Δ) : Weak.Drawing ι :=
  Perm.forestAt (fun _ g => g) Δ zs g

lemma drawing_cons (g : CP ι (A :: Δ)) (z w : Addr) :
    drawingAt (z :: zs) g w = if w = z then some g.1 else drawingAt zs g.2 w := rfl

lemma flat_edge (l : zs.length = Δ.length) (d : zs.Nodup) (g : CP ι Δ) :
    (flatten g).Linked u v ↔ Edge (drawingAt zs g) u v := by
  induction Δ generalizing zs with
  | nil => simp [flatten,Linked,Graph.empty,Edge,drawingAt,Perm.forestAt]
  | cons A Δ ih =>
    obtain _ | ⟨z,zs⟩ := zs
    · simp at l
    obtain ⟨n,d⟩ := List.nodup_cons.mp d
    have len : zs.length = Δ.length := by simpa using l
    have split : (flatten g).Linked u v ↔ g.1.Linked u v ∨ (flatten g.2).Linked u v := by
      simp only [flatten,Linked,fork,Bool.false_eq_true,↓reduceIte,add_zero,Multiset.mem_add]
      tauto
    rw [split,ih len d]
    constructor
    · rintro (e|⟨w,b,r,k⟩)
      · exact ⟨z,_,by simp [drawing_cons],e⟩
      · have ne : w ≠ z := by
          rintro rfl
          have a : drawingAt zs g.2 w = none := Perm.forestAt_none _ len _ n
          simp [a] at r
        exact ⟨w,b,by rw [drawing_cons,ite_eq_right ne]; exact r,k⟩
    · rintro ⟨w,b,m,k⟩
      rw [drawing_cons] at m
      split at m
      · obtain rfl := Option.some.inj m
        exact .inl k
      · exact .inr ⟨_,_,m,k⟩

lemma flat_record (l : zs.length = Δ.length) (d : zs.Nodup) (g : CP ι Δ)
    (x : (seqGraph Δ).V) (r : (u,seqPath Δ x) ∈ (flatten g).vertices) :
    Record (drawingAt zs g) u (locate Δ zs x).z (locate Δ zs x).path := by
  induction Δ generalizing zs with
  | nil => exact Empty.elim x
  | cons A Δ ih =>
    obtain _ | ⟨z,zs⟩ := zs
    · simp at l
    obtain ⟨n,d⟩ := List.nodup_cons.mp d
    have len : zs.length = Δ.length := by simpa using l
    rcases x with a|x
    · refine ⟨g.1,?_,Graph.left_record.mp r⟩
      change drawingAt (z :: zs) g z = _
      simp [drawing_cons]
    · obtain ⟨b,h,k⟩ := ih len d g.2 x (Graph.right_record.mp r)
      have ne : (locate Δ zs x).z ≠ z := fun e => n (e ▸ locate_mem len x)
      refine ⟨b,?_,k⟩
      change drawingAt (z :: zs) g (locate Δ zs x).z = _
      rw [drawing_cons,ite_eq_right ne]
      exact h

lemma erase_proves (p : Deriv Δ) : Perm.Proves (Perm.erase p) (listTarget Δ) := by
  have h := Perm.proves_erase p
  rw [slot_forest] at h
  exact h

lemma erase_direct (p : Deriv Δ) :
    Perm.direct (Perm.erase p) (Perm.toPTWire p (Perm.roots Δ.length)) =
      drawingAt (Perm.roots Δ.length) (I p) := by
  erw [Perm.direct_eq_E (erase_proves p).1]
  have k := Perm.annotate_toPT p (Perm.roots_length _) (Perm.nice_roots _) id
  change Perm.annotate (Perm.erase p) (Perm.toPTWire p _) = _ at k
  erw [k,I,direct_eq_extract]
  funext z
  simp only [drawingAt,Perm.E,Perm.forestAt_map,E,Perm.forestAt_forestMap]

/-- The list translation and its erasure agree over the actual bijection
of target leaves. -/
theorem erase_data (p : Deriv Δ) :
    (address (toCombinatorialProof p)).toData.Iso (strongProof (erase_proves p)).toData := by
  obtain ⟨e,a,c,m⟩ := trace_core (strong_proves (erase_proves p))
    (core_strong (erase_proves p).1) (Perm.toPTWire p (Perm.roots Δ.length))
  erw [erase_direct p] at a m
  have l := Perm.roots_length Δ.length
  have d := (Perm.nice_roots Δ.length).nodup
  refine ⟨e,fun _ _ => (flat_edge l d (I p)).trans (a _ _),c,?_⟩
  intro u
  have k := (m _ _ _).mp (flat_record l d (I p) (leaf p u) (leaf_record p u))
  exact Site.unique k.1 k.2

end PWS.LKStar.Image
