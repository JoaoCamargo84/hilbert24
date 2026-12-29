import ProofsWithoutSyntax.LKStarUnitImageRecover
import ProofsWithoutSyntax.LKStarUnitImageAddress
import ProofsWithoutSyntax.LKStarUnitImageLegal

/-! G7c. Decode each occurrence, retaining actual sites and complete adjacency. -/

namespace PWS.LKStar.Units.Image

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Perm (Addr ASeq NetAt Val PT)
open PWS.LKStar.Image (hit hit_recs recs Represents Legal localJoins Piece)
open Weak (Edge Record)

variable {ι : Type} {Γ : ASeq} {X Y : Annals Γ} {z : Addr} {A : Formula}
  {N : NetAt ι} {a : Val ι} {u v : Token ι} {s : Path}


namespace Signing
variable (d : Signing X ι)

lemma table (m : Γ z = some A) : Rows d.name d.C (d.rows z) A := by
  constructor
  · rintro u s t ⟨x,rfl,_,a⟩ b
    exact a.symm.trans ((d.row_iff _).mp b).2
  · rintro u s ⟨x,rfl,b,c⟩
    have eq : (X.h x).A = A := Option.some.inj
      ((X.h x).live.symm.trans (by rw [b,m]))
    subst A
    exact ⟨(X.h x).v,c,d.label x,(d.live _).mp ⟨x,rfl⟩⟩
  · rintro u v a b ⟨x,rfl,p⟩ ⟨y,rfl,q⟩ e
    have l : X.h x = ⟨z,A,m,a⟩ := Site.unique p.1 p.2
    have r : X.h y = ⟨z,A,m,b⟩ := Site.unique q.1 q.2
    have k := X.isSkewFibration.1 ((d.adj _ _).mp e)
    rw [l,r] at k
    exact target_here.mp k

end Signing

structure Decodes (d : Signing X ι) (N : NetAt ι) : Prop where
  target : targetOf N = Γ
  exactAt : ∀ ⦃z a⦄, N z = some a → Represents d.C (d.rows z) (graph a)

variable {d : Signing X ι}
namespace Decodes
variable (r : Decodes d N)
include r

lemma type (m : N z = some a) : Γ z = some a.1 := by rw [← r.target,targetOf,m]; rfl

lemma root (m : Γ z = some A) : ∃ t : Tree ι A, N z = some ⟨A,t⟩ := by
  rw [← r.target,targetOf] at m
  obtain ⟨⟨B,t⟩,e,rfl⟩ := Option.map_eq_some_iff.mp m
  exact ⟨t,e⟩

lemma check (m : Γ z = some A) : Check X.C A (row X.h z) := by
  obtain ⟨t,e⟩ := r.root m
  apply ((d.transfer z).check A).mpr
  rw [← (r.exactAt e).eq]
  exact check_extract (r.exactAt e).piece

lemma record : Record (Perm.E N) u z s ↔ d.rows z u s := by
  constructor
  · rintro ⟨g,m,k⟩
    obtain ⟨v,e,rfl⟩ := Option.map_eq_some_iff.mp m
    rw [← (r.exactAt e).eq]
    exact k
  · intro k
    obtain ⟨x,_,b,_⟩ := id k
    obtain ⟨t,e⟩ := r.root (z := z) (A := (X.h x).A) (by rw [← b]; exact (X.h x).live)
    refine ⟨_,by rw [Perm.E,e]; rfl,?_⟩
    rw [← (r.exactAt e).eq] at k
    exact k

lemma toks : u ∈ Perm.toksAt N z ↔ ∃ x, d.e x = u ∧ (X.h x).z = z := by
  constructor
  · intro h
    obtain ⟨v,m⟩ := Option.ne_none_iff_exists'.mp
      (show N z ≠ none from fun n => by rw [Perm.toksAt_of_none n] at h; simp at h)
    rw [Perm.toksAt_of_some m] at h
    obtain ⟨_,x,a,b,_⟩ := (r.exactAt m).mem.mp h
    exact ⟨x,a,b⟩
  · rintro ⟨x,rfl,h⟩
    obtain ⟨t,e⟩ := r.root (z := z) (A := (X.h x).A) (by rw [← h]; exact (X.h x).live)
    rw [Perm.toksAt_of_some e]
    exact (r.exactAt e).mem.mpr ⟨_,x,rfl,h,rfl⟩

lemma used (u : Token ι) : Used N u ↔ hasEnd (d.name u.1) u.2 := by
  rw [← d.live]
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨x,k,_⟩ := r.toks.mp h
    exact ⟨x,k⟩
  · rintro ⟨x,rfl⟩
    exact ⟨_,r.toks.mpr ⟨x,rfl,rfl⟩⟩

lemma edge : Edge (Perm.E N) u v ↔ d.C.Adj u v := by
  constructor
  · rintro ⟨z,g,n,k⟩
    obtain ⟨a,m,rfl⟩ := Option.map_eq_some_iff.mp n
    have sub := link_mem (v := a) k
    exact ((r.exactAt m).piece.adj sub.1 sub.2).mp k
  · intro b
    obtain ⟨x,y,h,rfl,rfl⟩ := d.edge_iff.mp b
    have e : (X.h x).z = (X.h y).z := by
      have eq {a b : Site Γ} (w : (Image.target Γ).Adj a b) : a.z = b.z := by cases w; rfl
      exact eq (X.isSkewFibration.1 h)
    obtain ⟨t,m⟩ := r.root (X.h x).live
    have k := r.exactAt m
    exact ⟨_,_,by rw [Perm.E,m]; rfl,
      (k.piece.adj (k.mem.mpr ⟨_,x,rfl,rfl,rfl⟩) (k.mem.mpr ⟨_,y,rfl,e.symm,rfl⟩)).mpr b⟩

lemma covers : Covers X := by
  intro z m
  obtain ⟨A,h⟩ := Option.ne_none_iff_exists'.mp m
  obtain ⟨t,e⟩ := r.root h
  obtain ⟨u,k⟩ := extract_nonempty A t
  obtain ⟨_,x,_,a,_⟩ := (r.exactAt e).mem.mp k
  exact ⟨x,a⟩

lemma distinct : Perm.Distinct N Set.univ := by
  constructor
  · intro z
    cases m : N z with
    | none => simp [Perm.toksAt_of_none m]
    | some a => rw [Perm.toksAt_of_some m]; exact (r.exactAt m).piece.nd
  · intro z w ne
    apply Multiset.disjoint_left.mpr
    intro u a b
    obtain ⟨x,rfl,e⟩ := r.toks.mp a
    obtain ⟨y,k,g⟩ := r.toks.mp b
    obtain rfl := d.e.injective k
    exact ne (e.symm.trans g)
  · exact fun _ _ _ => trivial

theorem ready (hi : Perm.Incomp Γ) : Ready d.name N := by
  have h (z) : N z ≠ none ↔ Γ z ≠ none := by simp only [← r.target,targetOf,ne_eq,Option.map_eq_none_iff]
  refine ⟨?_,?_,fun y z m n => hi y z ((h _).mp m) ((h _).mp n),r.distinct,?_,?_,?_⟩
  · apply (Finset.univ.image (fun x => (X.h x).z)).finite_toSet.subset
    intro z hz
    obtain ⟨x,e⟩ := r.covers z ((h _).mp hz)
    exact Finset.mem_image.mpr ⟨x,Finset.mem_univ _,e⟩
  · obtain ⟨x⟩ := X.isCograph.1
    exact ⟨_,(h _).mpr (by rw [(X.h x).live]; simp)⟩
  · intro z a m u v k
    change recs (graph a) u (fmPath a.1 v) at k
    rw [(r.exactAt m).eq] at k
    obtain ⟨x,rfl,p⟩ := k
    have b : X.h x = ⟨z,a.1,r.type m,v⟩ := Site.unique p.1 p.2
    exact (congrArg Site.label b).symm.trans (d.label x)
  · intro u _ live
    apply (r.used _).mpr
    simp [hasEnd,Ports.flip,live]
  · have e : Edge (Perm.E N) = d.C.Adj := funext fun _ => funext fun _ => propext r.edge
    rw [e]
    exact d.legal

end Decodes

theorem decode [Finite ι] (d : Signing X ι) (c : Covers X) (j : JoinOK X) (k : UnitOK X) :
    ∃ N, Decodes d N := by
  classical
  have per (z : Addr) : ∃ w : Option (Val ι), w.map Sigma.fst = Γ z ∧
      ∀ a, w = some a → Represents d.C (d.rows z) (graph a) := by
    cases m : Γ z with
    | none => exact ⟨none,rfl,by simp⟩
    | some A =>
      obtain ⟨x,h⟩ := c z (by simp [m])
      have check := ((d.transfer z).check A).mp ⟨j _ _ m,k _ _ m⟩
      obtain ⟨a,r⟩ := recover (d.table m) check ⟨d.e x,_,x,rfl,h,rfl⟩
      refine ⟨some ⟨A,a⟩,rfl,?_⟩
      rintro v e
      obtain rfl := Option.some.inj e
      exact r
  choose N ty out using per
  exact ⟨N,funext ty,fun z a e => out z a e⟩

end PWS.LKStar.Units.Image
