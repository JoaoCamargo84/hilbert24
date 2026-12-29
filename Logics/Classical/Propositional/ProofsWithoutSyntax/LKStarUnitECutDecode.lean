import ProofsWithoutSyntax.LKStarUnitECutImage

/-! G7e. Forests over a fixed target in which some roots may be blank.

G7d decodes proofs that hit every root. Cuts leave blank roots behind, so
the relation below compares a forest with the records at each address and
leaves the untouched roots of the target alone. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Atomic

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Image (Site Annals Signing Matches row JoinOK Covers shape)
open PWS.LKStar.Units.Structural.Perm (Addr ASeq NetAt Val PT)
open PWS.LKStar.Units.Structural.Weak (WPT WProves)
open PWS.LKStar.Units.Structural.Image (FiniteRoots)
open Wide (graph Used targetOf Ready)
open PWS.LKStar.Image (hit Represents Test recs)
open PWS.LKStar.Weak (Edge Record)

variable {ι : Type} {Γ : ASeq} {X Y : Annals Γ} {z : Addr} {A : Formula}
  {G : SimpleGraph (Token ι)} {P : Addr → Token ι → Path → Prop}
  {N : NetAt ι} {a : Val ι} {u v : Token ι} {s : Path}

/-- Rootwise exactness on a fixed target. A root with no record is blank
in the forest, and a blank root of the forest has no record. -/
structure Decodes (Γ : ASeq) (G : SimpleGraph (Token ι))
    (P : Addr → Token ι → Path → Prop) (N : NetAt ι) : Prop where
  live : ∀ z, N z ≠ none ↔ (hit (P z)).Nonempty
  type : ∀ ⦃z a⦄, N z = some a → Γ z = some a.1
  exactAt : ∀ ⦃z a⦄, N z = some a → Represents G (P z) (graph a)

namespace Decodes

lemma mem (d : Decodes Γ G P N) (m : N z = some a) : u ∈ a.toks ↔ u ∈ hit (P z) :=
  (d.exactAt m).mem

lemma toks (d : Decodes Γ G P N) : u ∈ Perm.toksAt N z ↔ u ∈ hit (P z) := by
  cases e : N z with
  | none =>
    rw [Perm.toksAt_of_none e]
    exact iff_of_false (Multiset.notMem_zero _) (fun g => (d.live _).mpr ⟨u,g⟩ e)
  | some a => rw [Perm.toksAt_of_some e]; exact d.mem e

lemma used (d : Decodes Γ G P N) (u : Token ι) : Used N u ↔ ∃ z, u ∈ hit (P z) :=
  exists_congr fun _ => d.toks

lemma record (d : Decodes Γ G P N) : Record (Perm.E N) u z s ↔ P z u s := by
  constructor
  · rintro ⟨g,n,k⟩
    obtain ⟨v,m,rfl⟩ := Option.map_eq_some_iff.mp n
    rw [← (d.exactAt m).eq]
    exact k
  · intro r
    obtain ⟨v,m⟩ := Option.ne_none_iff_exists'.mp ((d.live z).mpr ⟨u,s,r⟩)
    refine ⟨graph v,by simp only [Perm.E,m,Option.map]; rfl,?_⟩
    rw [← (d.exactAt m).eq] at r
    exact r

lemma edge (d : Decodes Γ G P N)
    (near : ∀ ⦃x y⦄, G.Adj x y → ∃ z, x ∈ hit (P z) ∧ y ∈ hit (P z)) :
    Edge (Perm.E N) u v ↔ G.Adj u v := by
  constructor
  · rintro ⟨z,g,n,k⟩
    obtain ⟨a,m,rfl⟩ := Option.map_eq_some_iff.mp n
    have sub := Wide.link_mem (v := a) k
    exact ((d.exactAt m).piece.adj sub.1 sub.2).mp k
  · intro r
    obtain ⟨z,x,y⟩ := near r
    obtain ⟨a,m⟩ := Option.ne_none_iff_exists'.mp ((d.live _).mpr ⟨u,x⟩)
    exact ⟨_,graph a,by rw [Perm.E,m]; rfl,
      ((d.exactAt m).piece.adj ((d.mem m).mpr x) ((d.mem m).mpr y)).mpr r⟩

lemma test (d : Decodes Γ G P N) (m : Γ z = some A) : Test G (shape A) (P z) := by
  cases k : N z with
  | none => exact Test.empty (fun u r => (d.live _).mpr ⟨u,r⟩ k)
  | some a =>
    have eq := Option.some.inj (m.symm.trans (d.type k))
    rw [eq,← (d.exactAt k).eq]
    exact Wide.check_extract (d.exactAt k).piece

lemma distinct (d : Decodes Γ G P N)
    (one : ∀ ⦃u z w⦄, u ∈ hit (P z) → u ∈ hit (P w) → z = w) :
    Perm.Distinct N Set.univ := by
  constructor
  · intro z
    cases m : N z with
    | none => simp [Perm.toksAt_of_none m]
    | some a => rw [Perm.toksAt_of_some m]; exact (d.exactAt m).piece.nd
  · intro z w ne
    exact Multiset.disjoint_left.mpr (fun p q => ne (one (d.toks.mp p) (d.toks.mp q)))
  · exact fun _ _ _ => trivial

/-- One uniform way to establish exactness, including blank roots. -/
def readRoot (w : Option (Val ι)) : Graph ι := (w.map graph).getD Graph.empty

lemma of_read (p : ∀ z, (∀ a, N z = some a → Γ z = some a.1) ∧
      Represents G (P z) (readRoot (N z))) : Decodes Γ G P N := by
  refine ⟨?_,fun z a e => (p z).1 a e,?_⟩
  · intro z
    have r := (p z).2
    cases n : N z with
    | none =>
      rw [n] at r
      refine iff_of_false (by simp) ?_
      rintro ⟨u,e⟩
      exact Multiset.notMem_zero _ (r.mem.mpr e)
    | some a =>
      rw [n] at r
      obtain ⟨u,e⟩ := extract_nonempty a.1 a.2
      exact iff_of_true (by simp) ⟨u,r.mem.mp e⟩
  · intro z a e
    have r := (p z).2
    rw [e] at r
    exact r

end Decodes

open Decodes (readRoot)

section Signed
variable (d : Signing X ι)

lemma signed_one ⦃u : Token ι⦄ ⦃z w : Addr⦄ (a : u ∈ hit (d.rows z)) (b : u ∈ hit (d.rows w)) :
    z = w := by
  obtain ⟨_,x,rfl,p,_⟩ := a
  obtain ⟨_,y,e,q,_⟩ := b
  obtain rfl := d.e.injective e
  exact p.symm.trans q

lemma signed_near ⦃x y : Token ι⦄ (e : d.C.Adj x y) :
    ∃ z, x ∈ hit (d.rows z) ∧ y ∈ hit (d.rows z) := by
  obtain ⟨a,b,h,rfl,rfl⟩ := d.edge_iff.mp e
  have eq {a b : Site Γ} (w : (Units.Image.target Γ).Adj a b) : a.z = b.z := by cases w; rfl
  exact ⟨_,⟨_,a,rfl,rfl,rfl⟩,⟨_,b,rfl,(eq (X.isSkewFibration.1 h)).symm,rfl⟩⟩

variable {d}

theorem Decodes.matches (r : Decodes Γ d.C d.rows N) : Matches d (Perm.E N) :=
  ⟨fun _ _ _ => r.record,fun _ _ => r.edge (signed_near d)⟩

theorem Decodes.join (r : Decodes Γ d.C d.rows N) : JoinOK X :=
  d.joinOK_iff.mpr fun _ _ m => r.test m

lemma Decodes.live_iff (r : Decodes Γ d.C d.rows N) (u : Token ι) : Used N u ↔ d.Live u := by
  rw [r.used,d.live_rows]
  exact Iff.rfl

theorem Decodes.covers_iff (r : Decodes Γ d.C d.rows N) : Covers X ↔ targetOf N = Γ := by
  rw [covers_rows d]
  constructor
  · intro c
    funext z
    unfold targetOf
    cases m : N z with
    | none =>
      by_contra n
      obtain ⟨u,s,h⟩ := c z (fun e => n e.symm)
      exact (r.live z).mpr ⟨u,s,h⟩ m
    | some a => exact (r.type m).symm
  · intro e z m
    have g : N z ≠ none := fun a => m (by rw [← e,targetOf,a]; rfl)
    obtain ⟨u,s,h⟩ := (r.live z).mp g
    exact ⟨u,s,h⟩

/-- Every proof passing the join test has a forest at every address. -/
theorem decode [Finite ι] (d : Signing X ι) (j : JoinOK X) :
    ∃ N, Decodes Γ d.C d.rows N := by
  have per (z : Addr) : ∃ w : Option (Val ι), (w ≠ none ↔ (hit (d.rows z)).Nonempty) ∧
      ∀ a, w = some a → Γ z = some a.1 ∧ Represents d.C (d.rows z) (graph a) := by
    by_cases p : (hit (d.rows z)).Nonempty
    · obtain ⟨u,_,x,rfl,e,_⟩ := id p
      have k : Γ z = some (X.h x).A := e ▸ (X.h x).live
      obtain ⟨a,r⟩ := Wide.recover (d.table k) (d.joinOK_iff.mp j _ _ k) p
      refine ⟨some ⟨_,a⟩,iff_of_true (by simp) p,?_⟩
      rintro v e
      obtain rfl := Option.some.inj e
      exact ⟨k,r⟩
    · exact ⟨none,iff_of_false (by simp) p,by simp⟩
  choose N live out using per
  exact ⟨N,live,fun z a e => (out z a e).1,fun z a e => (out z a e).2⟩

theorem Decodes.ready (hi : Perm.Incomp Γ) (r : Decodes Γ d.C d.rows N) : Ready d.name N := by
  have sub {z} (m : N z ≠ none) : Γ z ≠ none := by
    obtain ⟨v,e⟩ := Option.ne_none_iff_exists'.mp m
    simp [r.type e]
  refine ⟨?_,?_,fun y z m n => hi y z (sub m) (sub n),r.distinct (signed_one d),?_,?_,?_⟩
  · apply (Finset.univ.image (fun x => (X.h x).z)).finite_toSet.subset
    intro z hz
    obtain ⟨u,_,x,_,e,_⟩ := (r.live _).mp hz
    exact Finset.mem_image.mpr ⟨x,Finset.mem_univ _,e⟩
  · obtain ⟨x⟩ := X.isCograph.1
    exact ⟨_,(r.live _).mpr ⟨d.e x,_,x,rfl,rfl,rfl⟩⟩
  · intro z a m u v k
    change recs (graph a) u (fmPath a.1 v) at k
    rw [(r.exactAt m).eq] at k
    obtain ⟨x,rfl,p⟩ := k
    have b : X.h x = ⟨z,a.1,r.type m,v⟩ := Site.unique p.1 p.2
    exact (congrArg Site.label b).symm.trans (d.label x)
  · intro u _ live
    apply (r.live_iff _).mpr
    change hasEnd (d.name u.1) _ = true
    simp [hasEnd,live]
  · have e : Edge (Perm.E N) = d.C.Adj := funext fun _ => funext fun _ =>
      propext (r.edge (signed_near d))
    rw [e]
    exact d.legal

theorem joinOK_iff_decode [Finite ι] (d : Signing X ι) :
    JoinOK X ↔ ∃ N, Decodes Γ d.C d.rows N :=
  ⟨decode d,fun ⟨_,r⟩ => r.join⟩

/-- Sequentialize this very forest and pad the blank roots of Γ. The
excised core of the resulting proof is exactly the given forest. -/
theorem Decodes.realize (hi : Perm.Incomp Γ) (hf : FiniteRoots Γ)
    (r : Decodes Γ d.C d.rows N) :
    ∃ (t : PT) (f : t.Wire ≃ ι) (p : WPT) (hp : WProves p Γ),
      Perm.Proves t (targetOf N) ∧ Perm.annotate t f = N ∧ Weak.core p = t ∧
      X.toData.Iso (Weak.toCombinatorialProof hp).toData := by
  obtain ⟨t,f,a,b⟩ := Wide.sequentialize_all (r.ready hi)
    (fun i => (r.live_iff _).mpr (by change hasEnd (d.name i) false = true; rfl))
  have sub (z) : t.concl z = none ∨ t.concl z = Γ z := by
    rw [a.2.1,targetOf]
    cases e : N z with
    | none => exact .inl rfl
    | some v => exact .inr (r.type e).symm
  obtain ⟨p,hp,k⟩ := Structural.Image.restore_core hi hf a.1 sub
  refine ⟨t,f,p,hp,a,b,k,(Structural.Image.core_iso_iff hp X).mpr ⟨ι,d,?_⟩⟩
  subst k
  refine ⟨f,?_⟩
  rw [Perm.direct_eq_E a.1,b]
  exact r.matches

end Signed

end PWS.LKStar.Units.Structural.Atomic
