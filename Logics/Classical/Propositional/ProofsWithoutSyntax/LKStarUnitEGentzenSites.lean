import ProofsWithoutSyntax.LKStarUnitEGentzenFresh

/-! The permanent root names of a diagram act on sites by tagSite. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Gentzen

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val)
open PWS.LKStar.Units.Structural.Compound Cell
open PWS.LKStar.Units.Structural.Weak.Full (FPT FProves FGood)
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK Signing)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open PWS.LKStar.Gentzen (Shuffle)

namespace Fresh

open PWS.LKStar.Units.Structural.Weak.Full (transport transport_concl transport_concl_image transport_good transport_lax
  transport_ilax transport_lax_none stem lax Ilax DIso renameD)
open PWS.LKStar.Units.Structural.Weak (Drawing Hub)
open PWS.LKStar.Units.Structural.CutTree (tagged tagProof tagged_at tagged_live)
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
  ⟨a.name,a.e,a.live,a.label,a.colour⟩

lemma sign_rows (v : V) (a : Signing X ι) (x : Addr) :
    (sign v a).rows (CutTree.tag v x) = a.rows x := by
  funext u s
  exact congrArg (fun r : X.W → Path → Prop => ∃ y, a.e y = u ∧ r y s)
    (CutTree.tag_row v X x)

lemma sign_off (v : V) (a : Signing X ι) (h : ¬ ∃ x, CutTree.tag v x = z) :
    ¬ (PWS.LKStar.Image.hit ((sign v a).rows z)).Nonempty := by
  rintro ⟨u,s,x,_,m,_⟩
  exact h ⟨_,m⟩

lemma shift_decodes (v : V) {a : Signing X ι} (h : Atomic.Decodes Γ a.C a.rows N) :
    Atomic.Decodes (tagged v Γ) (sign v a).C (sign v a).rows (shift v N) := by
  constructor
  · intro z
    by_cases b : ∃ x, CutTree.tag v x = z
    · obtain ⟨x,rfl⟩ := b
      rw [shift_tag,sign_rows]; exact h.live x
    · exact iff_of_false (not_not.mpr (shift_off N b)) (sign_off v a b)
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
    rw [sign_rows]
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
  obtain ⟨a⟩ := PWS.LKStar.Units.Image.signing p.cp
  obtain ⟨N,d⟩ := Atomic.decode a p.joins
  obtain ⟨xs,e⟩ := enumerate u.fin
  obtain ⟨l,h⟩ := flat_exists d e
  have fin : Finite _ := Finite.of_injective (fun i => (a.representative i).choose) (by
    intro i j h
    have x := (a.representative i).choose_spec
    have y := (a.representative j).choose_spec
    rw [show (a.representative i).choose = _ from h] at x
    exact congrArg Prod.fst (x.symm.trans y))
  let := Fintype.ofFinite (Quotient p.cp.colouring)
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

end PWS.LKStar.Units.Structural.Gentzen
