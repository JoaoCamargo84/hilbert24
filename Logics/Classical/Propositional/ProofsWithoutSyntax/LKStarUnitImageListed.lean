import ProofsWithoutSyntax.LKStarUnitImageBalance
import ProofsWithoutSyntax.LKStarUnitImageErase

namespace PWS.LKStar.Units.Image

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Perm (Addr ASeq NetAt Val PT)


variable {V W ι : Type} {Γ : ASeq} {A : Formula} {z : Addr}
  {G : SimpleGraph (Token ι)} {N : NetAt ι} {name : ι → Option ℕ} {a : Val ι}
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
theorem list_realize (a : Ready name N) (all : ∀ i, Used N (i,false)) (t : targetOf N = listTarget Δ) :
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
    (by rw [vals_pack]; exact fun i => e.bag.mpr (all i))
  have r : ∃ (p : Deriv (tys (zs.filterMap N))) (f : (Perm.erase p).Wire ≃ ι),
      Perm.annotate (Perm.erase p) f = N := by
    have rz : Perm.roots (tys (zs.filterMap N)).length = zs := by rw [eq]
    refine ⟨p,(Perm.toPTWire p (Perm.roots _)).trans f,?_⟩
    apply (Perm.annotate_toPT p (Perm.roots_length _) (Perm.nice_roots _) f).trans
    rw [m,rz]
    exact e.pack_eq.2
  rw [eq] at r
  exact r

/-- The image over the original sequent graph, with no proof or forest
supplied as part of the test. -/
theorem list_image_iff (X : Listed Δ) :
    (∃ p : Deriv Δ, X.toData.Iso (toCombinatorialProof p).toData) ↔
    ListCovers X ∧ ListJoinOK X ∧ ListUnitOK X := by
  constructor
  · rintro ⟨p,i⟩
    exact (strong_image_iff (list_incomp Δ) (address X)).mp
      ⟨_,erase_proves p,realizes_of_iso i⟩
  · intro h
    obtain ⟨d,N,a,r,u,_⟩ := (reconstruction (address X) (list_incomp Δ)).mp h
    obtain ⟨p,f,m⟩ := list_realize a (fun _ => (u _).mpr (by simp [hasEnd])) r.target
    refine ⟨p,(erase_iff p X).mp ((realizes_iff (erase_proves p)).mpr ⟨_,d,f,?_⟩)⟩
    rw [m]
    exact r

theorem list_balance {X : Listed Δ} {p : Deriv Δ}
    (i : X.toData.Iso (toCombinatorialProof p).toData) :
    pairs (address X) + singles (address X) =
      1 + joins (address X) + Perm.derivMixes p := by
  rw [← Perm.mixes_erase]
  exact strong_balance (erase_proves p) (realizes_of_iso i)

theorem list_image_mixes_iff (X : Listed Δ) (k : ℕ) :
    (∃ p : Deriv Δ, Perm.derivMixes p = k ∧ X.toData.Iso (toCombinatorialProof p).toData) ↔
    ListCovers X ∧ ListJoinOK X ∧ ListUnitOK X ∧
      pairs (address X) + singles (address X) = 1 + joins (address X) + k := by
  constructor
  · rintro ⟨p,rfl,i⟩
    obtain ⟨c,j,u⟩ := (list_image_iff X).mp ⟨p,i⟩
    exact ⟨c,j,u,list_balance i⟩
  · rintro ⟨c,j,u,e⟩
    obtain ⟨p,r⟩ := (list_image_iff X).mpr ⟨c,j,u⟩
    have b := list_balance r
    exact ⟨p,by omega,r⟩

theorem list_image_mixfree_iff (X : Listed Δ) :
    (∃ p : Deriv Δ, Perm.derivMixes p = 0 ∧ X.toData.Iso (toCombinatorialProof p).toData) ↔
    ListCovers X ∧ ListJoinOK X ∧ ListUnitOK X ∧
      pairs (address X) + singles (address X) = 1 + joins (address X) :=
  list_image_mixes_iff X 0

theorem list_mixes_unique {X : Listed Δ} {p q : Deriv Δ}
    (a : X.toData.Iso (toCombinatorialProof p).toData)
    (b : X.toData.Iso (toCombinatorialProof q).toData) :
    Perm.derivMixes p = Perm.derivMixes q :=
  Nat.add_left_cancel ((list_balance a).symm.trans (list_balance b))

/-- The test at k can be realized on either presentation of this target. -/
theorem presentation_iff (X : Listed Δ) (k : ℕ) :
    (∃ p : Deriv Δ, Perm.derivMixes p = k ∧ X.toData.Iso (toCombinatorialProof p).toData) ↔
    (∃ t, Perm.Proves t (listTarget Δ) ∧ Perm.mixes t = k ∧ Realizes t (address X)) :=
  (list_image_mixes_iff X k).trans (strong_image_mixes_iff (list_incomp Δ) _ _).symm

end PWS.LKStar.Units.Image
