import ProofsWithoutSyntax.LKStarGentzenFresh

/-! The permanent root names of a diagram act on sites by tagSite. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Gentzen

open PWS.LKStar.Formula Graph
open Image hiding hit blanks ends
open Perm (Addr ASeq Val)
open Compound Cell

open Weak.Full (FPT FProves FGood)


namespace Fresh

open Weak.Full (transport transport_concl transport_concl_image transport_good transport_lax
  transport_ilax transport_lax_none stem lax Ilax DIso renameD)
open Weak (Drawing Hub)
open CutTree (tagged tagProof tagged_at tagged_live)
variable {Γ : ASeq} {p q : Paper Γ} {V ι κ α : Type} [Fintype V]
  {v : V} {z : Addr} {zs : List Addr} {l : Rows}

open Graft (Flat flat_view flat_exists serial serial_inj)
variable {X : Annals Γ} {N : Perm.NetAt ι}

lemma shift_enum {n : Addr → Option α} (e : Enumerates n zs) (v : V) :
    Enumerates (shift v n) (zs.map (CutTree.tag v)) := by
  refine ⟨e.1.map (fun _ _ h => (CutTree.tag_eq.mp h).2),fun z => ?_⟩
  rw [List.mem_map]
  constructor
  · rintro ⟨x,m,rfl⟩; rw [shift_tag]; exact (e.2 _).mp m
  intro h
  by_cases b : ∃ x, CutTree.tag v x = z
  · obtain ⟨x,rfl⟩ := b
    exact ⟨x,(e.2 x).mpr (by simpa using h),rfl⟩
  exact (h (shift_off n b)).elim

lemma shift_list (n : Addr → Option α) (v : V) :
    (zs.map (CutTree.tag v)).map (shift v n) = zs.map n := by
  rw [List.map_map]; exact List.map_congr_left fun x _ => shift_tag v n x

lemma shift_table {l : List α} (v : V) (d : zs.Nodup) (e : zs.length = l.length) :
    shift v (table zs l) = table (zs.map (CutTree.tag v)) l :=
  (table_eq (shift_enum (table_enum d e) v)
    ((shift_list _ v).trans (table_list d e))).symm

def sign (v : V) (a : Signing X ι) : Signing (tagProof v X) ι :=
  ⟨a.name,a.e,a.label,a.colour⟩

lemma shift_decodes (v : V) {a : Signing X ι} (h : Decodes a.C a.tips N) :
    Decodes (sign v a).C (sign v a).tips (shift v N) := by
  constructor
  · intro z
    change shift v N z ≠ none ↔ ∃ u, CutTree.tag v (a.tips u).z = z
    by_cases b : ∃ x, CutTree.tag v x = z
    · obtain ⟨x,rfl⟩ := b
      simp [h.live]
    exact iff_of_false (not_not.mpr (shift_off N b)) (fun ⟨_,g⟩ => b ⟨_,g⟩)
  · intro z t m
    obtain ⟨x,rfl⟩ : ∃ x, CutTree.tag v x = z := by
      by_contra k
      rw [shift_off N k] at m
      cases m
    rw [shift_tag] at m
    rw [tagged_at,h.type m]
  · intro z t m
    obtain ⟨x,rfl⟩ : ∃ x, CutTree.tag v x = z := by
      by_contra k
      rw [shift_off N k] at m
      cases m
    rw [shift_tag] at m
    have g : row (sign v a).tips (CutTree.tag v x) = row a.tips x := by
      funext u s
      change (CutTree.tag v (a.tips u).z = CutTree.tag v x ∧ (a.tips u).path = s) = _
      simp [row]
    rw [g]
    exact h.exactAt m

lemma shift_flat {l : Row ι} (v : V) (h : Flat Γ zs N l) :
    Flat (tagged v Γ) (zs.map (CutTree.tag v)) (shift v N) l :=
  ⟨shift_enum h.enum v,(shift_list Γ v).trans h.types,(shift_list N v).trans h.slots⟩

lemma shift_reference (v : V) (o : Boundary Γ zs (ctx l)) (g : Draws p.tree zs l) :
    Draws (tagPaper v p).tree (zs.map (CutTree.tag v)) l := by
  obtain ⟨f,i,j⟩ := g
  refine ⟨f ∘ wire v p,i.comp (wire v p).injective,?_⟩
  rw [tag_lax,j,ink,ink]
  exact shift_table v o.enum.1 (by simpa using o.len)

theorem tag_cp (v : V) (u : Target Γ) (p : Paper Γ) :
    (tagPaper v p).cp.toData.Iso (tagProof v p.cp).toData := by
  obtain ⟨a⟩ := signing p.cp
  obtain ⟨N,d⟩ := a.decode p.joins
  obtain ⟨xs,e⟩ := enumerate u.fin
  obtain ⟨l,h⟩ := flat_exists d e
  let := Fintype.ofInjective (fun i => a.e (i,false))
    (fun _ _ g => congrArg Prod.fst (a.e.injective g))
  obtain ⟨t,s⟩ := flat_view d h u.inc serial_inj
  have i := (CutTree.tagged_target v u).inc
  obtain ⟨w,_⟩ := flat_view (shift_decodes v d) (shift_flat v h) i serial_inj
  have o := boundary_of_fit u.inc e t.1
  have r := boundary_of_fit i (shift_enum e v) w.1
  obtain ⟨q,g,b⟩ := reference o s
  have k := tag_related v (related_iff.mpr (t.iso b))
  have j := shift_reference (p:=q) v o g
  exact iso_trans (related_iff.mp k)
    ((Shows.view (p:=tagPaper v q) r s (Draws.shows r s j)).iso w)

theorem freshening (v : V) (u : Target Γ) (p : Paper Γ) (a : p.cp.toData.Iso X.toData) :
    (tagPaper v p).cp.toData.Iso (tagProof v X).toData :=
  iso_trans (tag_cp v u p) (CutTree.tagProof_iso v a)

end Fresh

end PWS.LKStar.Gentzen
