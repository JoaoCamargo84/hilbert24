import ProofsWithoutSyntax.LKStarCompoundPicture

noncomputable section
open scoped Classical

namespace PWS.LKStar.Compound

open PWS.LKStar.Formula Graph
open Image hiding hit blanks
open Perm (Addr ASeq Val NetAt)

/-! ## Both directions of the fixed-address interface -/

open Weak (Site Edge Record WPT WProves)

variable {Γ : ASeq} {X Y : Annals Γ} {N : NetAt ℕ} {zs : List Addr} {l : Rows}

lemma finite_of_enum (e : Enumerates Γ zs) : (rootsOf Γ).Finite := by
  exact (List.finite_toSet zs).subset fun z m => (e.2 z).mpr m

/-- Existence is proved separately. The specification of a picture compares
the actual vertices, sites, adjacency and colour relation. -/
theorem realize (hi : Perm.Incomp Γ) (e : Enumerates Γ zs) (t : FitsAt Γ zs l)
    (s : Sound l) : ∃ X : Annals Γ, View X zs l ∧ JoinOK X := by
  obtain ⟨N,d⟩ := Layout.exists e.1 t.length
  obtain ⟨name,r⟩ := d.ready e.1 (d.incomp t hi) s
  obtain ⟨u,f,h,i,a,_⟩ := sequentialize_at r
  have sub (z) : u.concl z = none ∨ u.concl z = Γ z := by
    rw [h.2.1,targetOf]
    cases n : N z with
    | none => exact .inl rfl
    | some v => exact .inr (d.sub t n).symm
  obtain ⟨p,hp,k⟩ := restore_core hi (finite_of_enum e) h.1 sub
  exact ⟨_,⟨t,N,d,a ▸ picture_core hp k i⟩,weak_test hp⟩

theorem View.join (v : View X zs l) (hi : Perm.Incomp Γ)
    (e : Enumerates Γ zs) (s : Sound l) : JoinOK X := by
  obtain ⟨_,w,k⟩ := realize hi e v.1 s
  exact joinOK_of_iso (w.iso v) k

theorem present (hi : Perm.Incomp Γ) (e : Enumerates Γ zs) (h : JoinOK X) :
    ∃ l, View X zs l ∧ Sound l := by
  obtain ⟨p,hp,iso⟩ := (weak_image_iff hi (finite_of_enum e) X).mpr h
  let t := Weak.core p
  let f : t.Wire → ℕ := fun i => (Fintype.equivFin _ ((Weak.gcWire p).symm i)).val
  have inj : Function.Injective f := Fin.val_injective.comp
    ((Fintype.equivFin _).injective.comp (Weak.gcWire p).symm.injective)
  have u := Weak.core_proves hp.good
  obtain ⟨name,r⟩ := ready_of_good (t:=t) ⟨u.1,u.2.2⟩ inj
  have sub : Sub (Perm.annotate t f) Γ := by
    intro z v a
    have c := Perm.fst_annotate t f z
    rw [a,Option.map_some] at c
    rcases Weak.core_sub hp.good z with k|k
    · cases c.trans k
    exact (c.trans (k.trans (congrFun hp.2.1 z))).symm
  obtain ⟨l,g,d⟩ := layout_of_sub e sub
  exact ⟨l,⟨g,_,d,(picture_core hp rfl inj).map (iso_symm iso)⟩,d.sound e.1 r⟩

/-- Reconstruction is exact even at the specified order of repeated formulas. -/
theorem join_iff_view (hi : Perm.Incomp Γ) (e : Enumerates Γ zs) :
    JoinOK X ↔ ∃ l, View X zs l ∧ Sound l :=
  ⟨present hi e,fun ⟨_,v,s⟩ => v.join hi e s⟩

end PWS.LKStar.Compound
