import ProofsWithoutSyntax.LKStarUnitEGentzenPhase

/-! Reading ordinary proofs directly at a given signing, including the
wire names used by Atomic.compose. -/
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

namespace Graft

open PWS.LKStar.Units.Structural.Perm (NetAt)
variable {Γ Δ Ω : ASeq} {ι κ : Type} {X : Annals Γ} {N : NetAt ι}
  {l m : Row ι} {zs : List Addr} {p : Code} {U : Seq} {u : Paper Γ}

open PWS.LKStar.Units.Structural.Atomic (Decodes)

/-- The two lists agree at every address, even at unhit roots. -/
structure Flat (Γ : ASeq) (zs : List Addr) (N : NetAt ι) (l : Row ι) : Prop where
  enum : Enumerates Γ zs
  types : zs.map Γ = (ctx l).map some
  slots : zs.map N = l.map Cell.val

lemma flat_exists {a : Signing X ι} (d : Decodes Γ a.C a.rows N)
    (e : Enumerates Γ zs) : ∃ l, Flat Γ zs N l := by
  let atZ (z : Addr) : Cell ι := match N z with
    | none => gap ((Γ z).getD (.lit 0 false))
    | some v => hit v
  refine ⟨zs.map atZ,e,?_,?_⟩
  · simp only [ctx,List.map_map]
    apply List.map_congr_left
    intro z m
    obtain ⟨A,g⟩ := Option.ne_none_iff_exists'.mp ((e.2 _).mp m)
    cases b : N z with
    | none => simp [atZ,b,g,Cell.ty]
    | some v => simpa [atZ,b,Cell.ty] using d.type b
  · rw [List.map_map]
    apply List.map_congr_left
    intro z _
    cases b : N z <;> simp [atZ,b,Cell.val]

lemma flat_view {a : Signing X ι} (d : Decodes Γ a.C a.rows N)
    (h : Flat Γ zs N l) (hi : Perm.Incomp Γ) {f : ι → ℕ} (i : Function.Injective f) :
    View X zs (tag f l) ∧ Sound (tag f l) := by
  obtain ⟨t,g,p,hp,b,c,k,iso⟩ := d.realize hi (finite_of_enum h.enum)
  have j := i.comp g.injective
  have eq (z) : Perm.annotate t (f ∘ g) z = (N z).map (Perm.Val.rename f) := by
    rw [Perm.annotate_comp,c]
  have lay : Layout zs (tag f l) (Perm.annotate t (f ∘ g)) := by
    constructor
    · calc
        _ = (zs.map N).map (Option.map (Perm.Val.rename f)) := by
          rw [List.map_map]; exact List.map_congr_left fun z _ => eq z
        _ = _ := by
          rw [h.slots,List.map_map,tag,List.map_map]
          apply List.map_congr_left
          intro x _
          cases x <;> rfl
    · intro z r
      rw [eq,Option.map_eq_none_iff]
      by_contra m
      obtain ⟨v,e⟩ := Option.ne_none_iff_exists'.mp m
      exact r ((h.enum.2 z).mpr (by rw [d.type e]; simp))
  obtain ⟨_,r⟩ := ready_of_good (t:=t) ⟨b.1,by rw [b.2.1]; exact b.2.2⟩ j
  exact ⟨⟨by rw [FitsAt,ctx_tag]; exact h.types,_,lay,
    (picture_core hp k j).map (iso_symm iso)⟩,lay.sound h.enum.1 r⟩

lemma cancel_exp {f : ι → κ} {g : κ → ι} (k : Function.LeftInverse g f) (s : Expansion ι) :
    Expansion.map g (Expansion.map f s) = s := by
  have e : g ∘ f = id := funext k
  simp only [Expansion.map,Multiset.map_map,e,Multiset.map_id]

lemma cancel_tree {f : ι → κ} {g : κ → ι} (k : Function.LeftInverse g f)
    (A : Formula) (s : Tree ι A) :
    Tree.rename g A (Tree.rename f A s) = s := by
  induction A with
  | top | lit => exact cancel_exp k _
  | bot => exact nomatch s
  | conj A B i j =>
    simp only [Tree.rename]
    apply cancel_exp
    rintro ⟨a,b⟩
    exact Prod.ext (i a) (j b)
  | disj A B i j =>
    cases s <;> simp [Tree.rename,i,j] <;> rfl

lemma cancel_tag {f : ι → κ} {g : κ → ι} (k : Function.LeftInverse g f) (l : Row ι) :
    tag g (tag f l) = l := by
  unfold tag
  rw [List.map_map]
  refine Eq.trans (List.map_congr_left ?_) (List.map_id l)
  rintro (A|⟨A,t⟩) _
  · rfl
  · simp only [Function.comp_apply,Cell.rename,Perm.Val.rename,cancel_tree k,id_eq]

def serial [Fintype ι] (i : ι) : ℕ := (Fintype.equivFin ι i).val
theorem serial_inj [Fintype ι] : Function.Injective (serial (ι:=ι)) :=
  Fin.val_injective.comp (Fintype.equivFin ι).injective

lemma flat_read [Fintype ι] {a : Signing X ι} (d : Decodes Γ a.C a.rows N)
    (h : Flat Γ zs N l) (o : Boundary Γ zs U)
    (c : Clean p U) (v : X.toData.Iso (o.print c.free).cp.toData) : Paint p l := by
  obtain ⟨t,s⟩ := flat_view d h o.inc serial_inj
  have e := (boundary_of_fit o.inc h.enum t.1).unique o
  subst U
  obtain ⟨x⟩ := X.isCograph.1
  let : Nonempty ι := ⟨(a.e x).1⟩
  have k := Function.leftInverse_invFun (serial_inj (ι:=ι))
  simpa only [cancel_tag k] using (c.read o s (t.map v)).rename (Function.invFun (serial (ι:=ι)))

lemma flat_write [Fintype ι] {a : Signing X ι} (d : Decodes Γ a.C a.rows N)
    (h : Flat Γ zs N l) (o : Boundary Γ zs U)
    (c : Free p U) (v : Paint p l) : (o.print c).cp.toData.Iso X.toData := by
  obtain ⟨t,s⟩ := flat_view d h o.inc serial_inj
  have e := (boundary_of_fit o.inc h.enum t.1).unique o
  exact (write_paper o c e ((v.rename serial).rep s)).iso t

end Graft

end PWS.LKStar.Units.Structural.Gentzen
