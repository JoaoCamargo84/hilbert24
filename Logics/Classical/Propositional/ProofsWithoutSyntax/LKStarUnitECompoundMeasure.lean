import ProofsWithoutSyntax.LKStarUnitECompoundWeak

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Compound

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val NetAt)

/-! ## Numeric and coverage checks directly on slots -/

open PWS.LKStar.Units.Image (Site Annals Signing Matches JoinOK Covers joins pairs singles
  row joins_iso shape)
open PWS.LKStar.Units.Structural.Atomic (Decodes)
open PWS.LKStar.Image (hit localJoins localJoins_empty Represents)

variable {Γ : ASeq} {X : Annals Γ} {N : NetAt ℕ} {zs : List Addr} {l : Rows}
  {ι : Type} {K : NetAt ι}

def weight (l : Rows) := ((l.map Cell.val).map mass).sum
def AllLive (l : Rows) := ∀ x ∈ l, x.val ≠ none

/-- The converse of G7d matching. A drawing with the records and edges of a
signed proof decodes every root, including the blank ones. -/
theorem decodes_of_matches {d : Signing X ι} (m : Matches d (Perm.E K))
    (dis : Perm.Distinct K Set.univ) (type : ∀ z a, K z = some a → Γ z = some a.1) :
    Decodes Γ d.C d.rows K := by
  have look {z a} (e : K z = some a) (u : Token ι) (s : Path) :
      (u,s) ∈ (graph a).vertices ↔ d.rows z u s := by
    rw [← m.records]
    constructor
    · exact fun h => ⟨_,by rw [Perm.E,e]; rfl,h⟩
    · rintro ⟨g,n,h⟩
      rw [Perm.E,e] at n
      cases n
      exact h
  refine ⟨?_,fun z a => type z a,?_⟩
  · intro z
    constructor
    · intro n
      obtain ⟨a,e⟩ := Option.ne_none_iff_exists'.mp n
      obtain ⟨u,h⟩ := extract_nonempty a.1 a.2
      obtain ⟨s,h⟩ := mem_support.mp h
      exact ⟨u,s,(look e u s).mp h⟩
    · rintro ⟨u,s,h⟩ n
      obtain ⟨g,e,_⟩ := (m.records u z s).mpr h
      simp [Perm.E,n] at e
  · intro z a e
    refine ⟨funext fun u => funext fun s => propext (look e u s),?_,?_⟩
    · have h := dis.nodup z
      rwa [Perm.toksAt_of_some e] at h
    · intro u v hu hv
      rw [← m.edges]
      constructor
      · exact fun h => ⟨z,_,by rw [Perm.E,e]; rfl,h⟩
      · rintro ⟨w,g,n,h⟩
        obtain ⟨b,f,rfl⟩ := Option.map_eq_some_iff.mp n
        by_cases k : z = w
        · subst w
          obtain rfl := Option.some.inj (e.symm.trans f)
          exact h
        · have q := (Wide.link_mem (v:=b) h).1
          have x : u ∈ Perm.toksAt K z := by rw [Perm.toksAt_of_some e]; exact hu
          have y : u ∈ Perm.toksAt K w := by rw [Perm.toksAt_of_some f]; exact q
          exact (Multiset.disjoint_left.mp (dis.disj z w k) x y).elim

/-- The component sum is the number of tensors in any decoded forest. -/
theorem decoded_joins [Finite ι] {d : Signing X ι} (r : Decodes Γ d.C d.rows K) :
    joins X = Wide.total K := by
  apply finsum_congr
  intro z
  cases e : K z with
  | none =>
    have off : ∀ u, u ∉ hit (row X.h z) := by
      rintro x ⟨s,h⟩
      exact (r.live z).mpr ⟨d.e x,s,(d.row_iff x).mpr h⟩ e
    cases Γ z with
    | none => rfl
    | some A => exact localJoins_empty off
  | some a =>
    rw [r.type e]
    change localJoins X.C (shape a.1) (row X.h z) = _
    rw [(d.transfer z).count,← (r.exactAt e).eq]
    exact count_extract (r.exactAt e).piece

lemma Layout.vertices (d : Layout zs l N) (n : zs.Nodup) (u : Token ℕ) :
    Used N u ↔ u ∈ ends l := by
  rw [← (d.active_enum n).bag,d.active_live]; rfl

theorem View.card (v : View X zs l) (n : zs.Nodup) (s : Sound l) :
    Nat.card X.W = (ends l).card := by
  obtain ⟨_,N,d,e,_⟩ := v
  let j : Vertices N ≃ ↥(ends l).toFinset :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun u => by simpa using d.vertices n u)
  rw [← Nat.card_congr e,Nat.card_congr j,Nat.card_eq_fintype_card,Fintype.card_coe,
    Multiset.toFinset_card_of_nodup s.nd]

/-- The colours named in the slots. -/
def wires (l : Rows) : Finset ℕ := (ends l).toFinset.image Prod.fst

theorem View.colours (v : View X zs l) (n : zs.Nodup) :
    pairs X + singles X = (wires l).card := by
  obtain ⟨_,N,d,e,_,c,_⟩ := v
  obtain ⟨s⟩ := Units.Image.signing X
  have name (x : X.W) : (e.symm x).val.1 ∈ wires l :=
    Finset.mem_image.mpr ⟨_,Multiset.mem_toFinset.mpr
      ((d.vertices n _).mp (e.symm x).property),rfl⟩
  have same (x y : X.W) : (e.symm x).val.1 = (e.symm y).val.1 ↔ (s.e x).1 = (s.e y).1 := by
    rw [c,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    exact s.colour x y
  rw [s.card,← Fintype.card_coe,← Nat.card_eq_fintype_card]
  refine Nat.card_congr (Equiv.ofBijective
    (fun i => ⟨_,name (s.representative i).choose⟩) ⟨?_,?_⟩)
  · intro i j h
    have k := (same _ _).mp (congrArg Subtype.val h)
    rwa [(s.representative i).choose_spec,(s.representative j).choose_spec] at k
  · rintro ⟨m,h⟩
    obtain ⟨u,k,rfl⟩ := Finset.mem_image.mp h
    let x := e ⟨u,(d.vertices n u).mpr (Multiset.mem_toFinset.mp k)⟩
    refine ⟨(s.e x).1,Subtype.ext ?_⟩
    change (e.symm _).val.1 = u.1
    have t := (same (s.representative (s.e x).1).choose x).mpr (by
      rw [(s.representative (s.e x).1).choose_spec])
    rw [t]
    simp [x]

lemma Layout.total (d : Layout zs l N) (n : zs.Nodup) : Wide.total N = weight l := by
  unfold Wide.total weight
  rw [← d.slots,List.map_map,← List.sum_toFinset _ n]
  apply finsum_eq_sum_of_support_subset
  intro z h
  by_contra g
  apply h
  change mass (N z) = 0
  rw [d.off z (by simpa using g)]; rfl

theorem View.joins (v : View X zs l) (a : Perm.Incomp Γ) (e : Enumerates Γ zs) (s : Sound l) :
    joins X = weight l := by
  obtain ⟨t,N,d,pic⟩ := v
  obtain ⟨_,r⟩ := d.ready e.1 (d.incomp t a) s
  obtain ⟨u,f,h,i,b,_⟩ := sequentialize_at r
  have sub (z) : u.concl z = none ∨ u.concl z = Γ z := by
    rw [h.2.1,targetOf]
    cases m : N z with
    | none => exact .inl rfl
    | some v => exact .inr (d.sub t m).symm
  obtain ⟨p,hp,k⟩ := Structural.Image.restore_core a (finite_of_enum e) h.1 sub
  have eq := pic.iso (b ▸ picture_core hp k i)
  have := wires_finite u
  subst u
  obtain ⟨g,m⟩ := Structural.Image.core_matching hp (Equiv.refl _)
  rw [Perm.direct_eq_E h.1] at m
  have q := Perm.distinct_annotate h.1 (Equiv.refl (Weak.core p).Wire).injective
  have w := decoded_joins (decodes_of_matches m ⟨q.nodup,q.disj,fun _ _ _ => trivial⟩ (by
    intro z v n
    have c := Perm.fst_annotate (Weak.core p) (Equiv.refl _) z
    rw [n,Option.map_some] at c
    rcases sub z with x|x
    · cases c.trans x
    · exact (c.trans x).symm))
  have x := wire_balance h.1 f
  have y := wire_balance h.1 (Equiv.refl _)
  rw [joins_iso eq,w,← d.total e.1,← b]
  omega

lemma Picture.hit {N : NetAt ι} (v : Picture X N) (z : Addr) :
    (∃ x, (X.h x).z = z) ↔ N z ≠ none := by
  obtain ⟨e,_,_,k⟩ := v
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨u,rfl⟩ := e.surjective x
    obtain ⟨g,a,_⟩ := (k u _ _).mpr ⟨rfl,rfl⟩
    intro n
    simp [Perm.E,n] at a
  · intro h
    obtain ⟨v,b⟩ := Option.ne_none_iff_exists'.mp h
    obtain ⟨u,h⟩ := extract_nonempty v.1 v.2
    obtain ⟨s,g⟩ := mem_support.mp h
    let w : Vertices N := ⟨u,used_iff.mpr ⟨z,v,b,h⟩⟩
    exact ⟨e w,((k w z s).mp ⟨graph v,by rw [Perm.E,b]; rfl,g⟩).1⟩

theorem View.covered (v : View X zs l) (e : Enumerates Γ zs) : Covers X ↔ AllLive l := by
  obtain ⟨_,N,d,h⟩ := v
  have a : Covers X ↔ none ∉ zs.map N := by
    simp only [Covers,h.hit,← e.2,List.mem_map,not_exists,not_and]
  rw [a,d.slots]
  simp [AllLive]

end PWS.LKStar.Units.Structural.Compound
