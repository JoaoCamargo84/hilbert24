import ProofsWithoutSyntax.LKStarG6Sign

namespace PWS.LKStar.Image

open PWS.LKStar.Formula Graph
open Perm (Addr ASeq NetAt Val PT)
open Weak (Site FG Edge Record)

variable {V W ι : Type} {Γ : ASeq} {A : Formula} {z : Addr}
  {G : SimpleGraph (Token ι)} {N : NetAt ι} {name : ι → ℕ} {a : Val ι}
  {h : Token ι → Site Γ} {u v : Token ι} {s : Path}

variable {X : Annals Γ}

/-- Rootwise exactness, including the support of the map. -/
structure Decodes (G : SimpleGraph (Token ι)) (h : Token ι → Site Γ) (N : NetAt ι) : Prop where
  live : ∀ z, N z ≠ none ↔ ∃ u, (h u).z = z
  type : ∀ ⦃z a⦄, N z = some a → Γ z = some a.1
  exactAt : ∀ ⦃z a⦄, N z = some a → Represents G (row h z) (graph a)

namespace Decodes

lemma mem (d : Decodes G h N) (m : N z = some a) :
    u ∈ a.toks ↔ (h u).z = z := (d.exactAt m).mem.trans hit_row

lemma toks (d : Decodes G h N) :
    u ∈ Perm.toksAt N z ↔ (h u).z = z := by
  cases e : N z with
  | none =>
    rw [Perm.toksAt_of_none e]
    exact iff_of_false (Multiset.notMem_zero _) (fun g => (d.live _).mpr ⟨u,g⟩ e)
  | some a => rw [Perm.toksAt_of_some e]; exact d.mem e

lemma used (d : Decodes G h N) (x : Token ι) : Used N x := ⟨_,d.toks.mpr rfl⟩

lemma record (d : Decodes G h N) :
    Record (Perm.E N) u z s ↔ row h z u s := by
  constructor
  · rintro ⟨g,n,k⟩
    obtain ⟨v,m,rfl⟩ := Option.map_eq_some_iff.mp n
    rw [← (d.exactAt m).eq]
    exact k
  · intro r
    obtain ⟨v,m⟩ := Option.ne_none_iff_exists'.mp ((d.live z).mpr ⟨u,r.1⟩)
    refine ⟨graph v,by simp only [Perm.E,m,Option.map]; rfl,?_⟩
    rw [← (d.exactAt m).eq] at r
    exact r

lemma edge (d : Decodes G h N) (hom : ∀ ⦃x y⦄, G.Adj x y → (Weak.target Γ).Adj (h x) (h y)) :
    Edge (Perm.E N) u v ↔ G.Adj u v := by
  constructor
  · rintro ⟨z,g,n,k⟩
    obtain ⟨a,m,rfl⟩ := Option.map_eq_some_iff.mp n
    have sub := link_mem (v := a) k
    exact ((d.exactAt m).piece.adj sub.1 sub.2).mp k
  · intro r
    have e : (h u).z = (h v).z := by
      have eq {a b : Site Γ} (w : (Weak.target Γ).Adj a b) : a.z = b.z := by
        cases w
        rfl
      exact eq (hom r)
    obtain ⟨a,m⟩ := Option.ne_none_iff_exists'.mp ((d.live _).mpr ⟨u,rfl⟩)
    exact ⟨_,graph a,by rw [Perm.E,m]; rfl,
      ((d.exactAt m).piece.adj ((d.mem m).mpr rfl) ((d.mem m).mpr e.symm)).mpr r⟩

lemma test (d : Decodes G h N) (m : Γ z = some A) : Test G A (row h z) := by
  cases k : N z with
  | none => exact Test.empty (fun _ r => (d.live _).mpr ⟨_,hit_row.mp r⟩ k)
  | some a =>
    have eq := Option.some.inj (m.symm.trans (d.type k))
    rw [eq,← (d.exactAt k).eq]
    exact test_extract (d.exactAt k).piece

lemma distinct (d : Decodes G h N) : Perm.Distinct N Set.univ := by
  constructor
  · intro z
    cases m : N z with
    | none => simp [Perm.toksAt_of_none m]
    | some a => rw [Perm.toksAt_of_some m]; exact (d.exactAt m).piece.nd
  · intro z w ne
    exact Multiset.disjoint_left.mpr (fun p q => ne ((d.toks.mp p).symm.trans (d.toks.mp q)))
  · exact fun _ _ _ => trivial

lemma target (d : Decodes G h N) (all : ∀ z, Γ z ≠ none → ∃ u, (h u).z = z) :
    targetOf N = Γ := by
  funext z
  unfold targetOf
  cases m : N z with
  | none => exact (not_not.mp (fun r => (d.live _).mpr (all z r) m)).symm
  | some a => exact (d.type m).symm

end Decodes

namespace Signing
variable (d : Signing X ι)

lemma join_of_decode (r : Decodes d.C d.tips N) : JoinOK X :=
  fun _ _ m => (r.test m).map d.e (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)

lemma covers (r : Decodes d.C d.tips N) (all : targetOf N = Γ) : Covers X := by
  intro z m
  have g : N z ≠ none := fun a => m (by rw [← all,targetOf,a]; rfl)
  obtain ⟨u,k⟩ := (r.live z).mp g
  exact ⟨d.e u,k⟩

lemma target_eq (r : Decodes d.C d.tips N) (all : Covers X) : targetOf N = Γ := by
  apply r.target
  intro z m
  obtain ⟨x,hx⟩ := all z m
  exact ⟨d.e.symm x,by simpa [tips] using hx⟩

theorem decode [Finite ι] (t : JoinOK X) : ∃ N, Decodes d.C d.tips N := by
  classical
  have per (z : Addr) : ∃ w : Option (Val ι),
      (w ≠ none ↔ ∃ u, (d.tips u).z = z) ∧
      ∀ a, w = some a → Γ z = some a.1 ∧ Represents d.C (row d.tips z) (graph a) := by
    by_cases p : ∃ u, (d.tips u).z = z
    · obtain ⟨u,m⟩ := p
      have k : Γ z = some (d.tips u).A := m ▸ (d.tips u).live
      obtain ⟨a,r⟩ := recover (d.rows k) (d.test t k) ⟨u,hit_row.mpr m⟩
      refine ⟨some ⟨_,a⟩,iff_of_true (by simp) ⟨u,m⟩,?_⟩
      rintro v e
      obtain rfl := Option.some.inj e
      exact ⟨k,r⟩
    · exact ⟨none,iff_of_false (by simp) p,by simp⟩
  choose N live out using per
  exact ⟨N,live,fun z a e => (out z a e).1,fun z a e => (out z a e).2⟩

theorem ready (hi : Perm.Incomp Γ) (r : Decodes d.C d.tips N) : Ready d.name N := by
  have sub {z} (m : N z ≠ none) : Γ z ≠ none := by
    obtain ⟨v,e⟩ := Option.ne_none_iff_exists'.mp m
    simp [r.type e]
  have edge (x y) : d.C.Adj x y ↔ Edge (Perm.E N) x y := (r.edge (fun _ _ => d.hom)).symm
  refine ⟨?_,?_,fun y z m n => hi y z (sub m) (sub n),r.distinct,?_,
    fun u _ => r.used _,legal_of_nice d.nice edge⟩
  · apply (Finset.univ.image (fun x => (X.h x).z)).finite_toSet.subset
    intro z hz
    obtain ⟨u,e⟩ := (r.live _).mp hz
    exact Finset.mem_image.mpr ⟨d.e u,Finset.mem_univ _,e⟩
  · obtain ⟨x⟩ := X.isCograph.1
    exact ⟨_,(r.live _).mpr ⟨d.e.symm x,rfl⟩⟩
  · intro z a m u v k
    change recs (graph a) u (fmPath a.1 v) at k
    rw [(r.exactAt m).eq] at k
    have b : d.tips u = ⟨z,a.1,r.type m,v⟩ := Site.unique k.1 k.2
    exact (congrArg Site.label b).symm.trans (d.label u)

theorem test_iff_decode [Finite ι] : JoinOK X ↔ ∃ N, Decodes d.C d.tips N :=
  ⟨d.decode,fun ⟨_,r⟩ => d.join_of_decode r⟩

end Signing

/-- Exact reconstruction over the fixed target. Every signed token is
used, and the edge comparison is for arbitrary vertices of the input. -/
theorem reconstruction (X : Annals Γ) (hi : Perm.Incomp Γ) :
    JoinOK X ↔ ∃ (d : Signing X (Quotient X.colouring)) (N : NetAt (Quotient X.colouring)),
      Ready d.name N ∧ Decodes d.C d.tips N ∧
      (∀ u, Used N u) ∧
      (∀ u z s, Record (Perm.E N) u z s ↔ row d.tips z u s) ∧
      (∀ u v, Edge (Perm.E N) u v ↔ X.C.Adj (d.e u) (d.e v)) := by
  constructor
  · intro t
    obtain ⟨d⟩ := signing X
    obtain ⟨N,r⟩ := d.decode t
    exact ⟨d,N,d.ready hi r,r,r.used,fun _ _ _ => r.record,fun _ _ => r.edge (fun _ _ => d.hom)⟩
  · rintro ⟨d,N,_,r,_⟩
    exact d.join_of_decode r

end PWS.LKStar.Image
