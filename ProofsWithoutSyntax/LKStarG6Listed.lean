import ProofsWithoutSyntax.LKStarG6Flat

namespace PWS.LKStar.Image

open PWS.LKStar.Formula Graph
open Perm (Addr ASeq NetAt Val PT)
open Weak (Site FG Edge Record)

variable {V W ι : Type} {Γ : ASeq} {A : Formula} {z : Addr}
  {G : SimpleGraph (Token ι)} {N : NetAt ι} {name : ι → ℕ} {a : Val ι}
  {h : Token ι → Site Γ} {u v : Token ι} {s : Path}

variable {Δ : Seq} {zs : List Addr}

lemma tys_filter (zs : List Addr) (N : NetAt ι) :
    tys (zs.filterMap N) = zs.filterMap (targetOf N) := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    cases m : N z <;> simp [tys,m,targetOf] at ih ⊢ <;> exact ih

/-- Build a list derivation in exactly the requested order and realize
the entire labelled forest on erasing it. -/
theorem list_realize (a : Ready name N) (all : ∀ u, Used N u) (t : targetOf N = listTarget Δ) :
    ∃ (p : Deriv Δ) (f : (Perm.erase p).Wire ≃ ι), Perm.annotate (Perm.erase p) f = N := by
  let zs := Perm.roots Δ.length
  have d := (Perm.nice_roots Δ.length).nodup
  have l := Perm.roots_length Δ.length
  have e : Enumerates N zs := by
    refine ⟨d,fun z => ?_⟩
    rw [(slots_enum (Δ := Δ) l d).2 z]
    change listTarget Δ z ≠ none ↔ _
    rw [← t,targetOf,ne_eq,Option.map_eq_none_iff]
  have eq : tys (zs.filterMap N) = Δ := by
    rw [tys_filter,t]
    exact slots_list l d
  have ne : zs.filterMap N ≠ [] := by
    obtain ⟨z,hz⟩ := a.ne
    obtain ⟨v,hv⟩ := Option.ne_none_iff_exists'.mp hz
    exact List.ne_nil_of_mem (List.mem_filterMap.mpr ⟨z,(e.2 z).mpr hz,hv⟩)
  obtain ⟨p,f,m⟩ := expansion_of_raw (pack (zs.filterMap N))
    (by rw [vals_pack]; exact a.raw e) (by rw [vals_pack]; exact ne)
    (by rw [vals_pack]; exact fun u => e.bag.mpr (all u))
  have r : ∃ (p : Deriv (tys (zs.filterMap N))) (f : (Perm.erase p).Wire ≃ ι),
      Perm.annotate (Perm.erase p) f = N := by
    have rz : Perm.roots (tys (zs.filterMap N)).length = zs := by rw [eq]
    refine ⟨p,(Perm.toPTWire p (Perm.roots _)).trans f,?_⟩
    apply (Perm.annotate_toPT p (Perm.roots_length _) (Perm.nice_roots _) f).trans
    rw [m,rz]
    exact e.pack_eq.2
  rw [eq] at r
  exact r

/-- Original list version on Hughes's graph, including repeated roots. -/
theorem list_image_iff (X : Listed Δ) :
    (∃ p : Deriv Δ, X.toData.Iso (toCombinatorialProof p).toData) ↔
    ListCovers X ∧ ListJoinOK X := by
  constructor
  · rintro ⟨p,i⟩
    exact (strong_image_iff (list_incomp Δ) (address X)).mp
      ⟨_,erase_proves p,iso_trans ((address_iso_iff _ _).mpr i) (erase_data p)⟩
  · rintro ⟨cover,test⟩
    obtain ⟨d,N,a,r,used,_⟩ := (reconstruction (address X) (list_incomp Δ)).mp test
    obtain ⟨p,f,m⟩ := list_realize a used (d.target_eq r cover)
    have i := iso_of_core (strong_proves (erase_proves p)) (core_strong (erase_proves p).1)
      d f (m.symm ▸ r)
    exact ⟨p,(address_iso_iff _ _).mp (iso_trans i (iso_symm (erase_data p)))⟩

end PWS.LKStar.Image
