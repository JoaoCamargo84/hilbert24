import ProofsWithoutSyntax.LKStarHughesHub

/-!
# The hub of a drawing

`Weak.Hub` and `Weak.Allowed` act on drawings, which list for every root the
tokens with their paths and the edges. With no forced root they agree with
Hughes's hub and with the sets of couples that lift. Every coupling has a
drawing, and every LK*W derivation draws the coupling it stands for before
garbage collection.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open Perm (Addr ASeq)
open Graph (keep_record keep_link litLabel)
open Weak (Drawing WPT WProves Ilax tip source)

namespace Linking

variable {Γ : ASeq} {X : Linking Γ} {N : Drawing X.ι} {K : Set X.ι} {t : WPT}

/-- N lists every token at its leaf and the edges of X. -/
structure Draws (X : Linking Γ) (N : Drawing X.ι) : Prop where
  live : ∀ z, Γ z ≠ none → N z ≠ none
  record : ∀ {z g}, N z = some g → ∀ u s, (u,s) ∈ g.vertices ↔ X.loc u = (z,s)
  link : ∀ {z g}, N z = some g → ∀ u v, (X.loc u).1 = z → (g.Linked u v ↔ X.C.Adj u v)

/-- `Weak.Allowed` without forced roots is skew lifting. -/
theorem allowed_iff (d : X.Draws N) : Weak.Allowed Γ N ∅ K ↔ X.Lifts K := by
  constructor
  · intro h u m y r
    obtain ⟨A,e,_⟩ := X.leaf u
    obtain ⟨g,n⟩ := Option.ne_none_iff_exists'.mp (d.live _ (by rw [e]; simp))
    obtain ⟨same,cross⟩ := (raw_at e).mp r
    obtain ⟨⟨_,a⟩,_,b⟩ := cross_spots cross
    obtain ⟨v,ev,_⟩ := spot_vertex a
    obtain ⟨w,ew,_⟩ := spot_vertex b
    have here : (u,fmPath A v) ∈ (Graph.keep K g).vertices :=
      keep_record.mpr ⟨(d.record n u _).mpr (Prod.ext rfl ev.symm),m⟩
    have adj : (Weak.FG A).G.Adj v w := (cross_path A v w).mp (by rw [ev,ew]; exact cross)
    obtain ⟨u',c,k,l,no⟩ := (h ⟨e,n⟩).1 here w adj
    obtain ⟨k,m'⟩ := keep_record.mp k
    refine ⟨u',m',(d.link n u u' rfl).mp (keep_link.mp l).1,fun r' => no ?_⟩
    rw [(d.record n u' _).mp k] at r'
    have q := ((raw_at (l:=((X.loc u).1,fmPath A c)) e).mp r').2
    rw [← ew] at q
    exact (cross_path A c w).mp q
  · intro h z A g ⟨e,n⟩
    refine ⟨?_,fun _ => Set.notMem_empty z⟩
    intro u a k b adj
    obtain ⟨k,m⟩ := keep_record.mp k
    have eu := (d.record n u _).mp k
    have r : (raw Γ).Adj (X.loc u) (z,fmPath A b) := by
      rw [eu]
      exact (raw_at (l:=(z,fmPath A a)) e).mpr ⟨rfl,(cross_path A a b).mpr adj⟩
    obtain ⟨v,m',c,no⟩ := h m r
    have same : (X.loc v).1 = z := (X.hom c).1.symm.trans (congrArg Prod.fst eu)
    obtain ⟨B,e',l⟩ := X.leaf v
    rw [same] at e'
    obtain rfl := Option.some.inj (e.symm.trans e')
    obtain ⟨w,ew,_⟩ := spot_vertex l
    have ev : X.loc v = (z,fmPath A w) := Prod.ext same ew.symm
    refine ⟨v,w,keep_record.mpr ⟨(d.record n v _).mpr ev,m'⟩,
      keep_link.mpr ⟨(d.link n u v (congrArg Prod.fst eu)).mpr c,m,m'⟩,fun q => no ?_⟩
    rw [ev]
    exact (raw_at (l:=(z,fmPath A w)) e).mpr ⟨rfl,(cross_path A w b).mpr q⟩

/-- `Weak.Hub` is Hughes's hub. -/
theorem weak_hub (d : X.Draws N) : Weak.Hub Γ N ∅ = X.hub := by
  ext i
  exact exists_congr fun K => and_congr_left' (allowed_iff d)

/-- `Weak.hub_greatest` for the coupling. -/
theorem weak_greatest (d : X.Draws N) : IsGreatest {K | X.Lifts K} (Weak.Hub Γ N ∅) := by
  rw [weak_hub d]
  exact X.hub_greatest

/-! ## Every coupling has a drawing -/

def draw (X : Linking Γ) : Drawing X.ι := fun z => if Γ z = none then none else some
  { vertices := (Finset.univ.filter fun u : Token X.ι => (X.loc u).1 = z).val.map
      fun u => (u,(X.loc u).2)
    edges := (Finset.univ.filter fun e : Token X.ι × Token X.ι =>
      (X.loc e.1).1 = z ∧ X.C.Adj e.1 e.2).val }

theorem draw_draws (X : Linking Γ) : X.Draws X.draw := by
  have at_ {z g} (n : X.draw z = some g) :
      g.vertices = ((Finset.univ.filter fun u : Token X.ι => (X.loc u).1 = z).val.map
        fun u => (u,(X.loc u).2)) ∧ g.edges = (Finset.univ.filter
          fun e : Token X.ι × Token X.ι => (X.loc e.1).1 = z ∧ X.C.Adj e.1 e.2).val := by
    unfold draw at n
    split_ifs at n
    cases Option.some.inj n
    exact ⟨rfl,rfl⟩
  refine ⟨fun z k => by simp [draw,k],fun {z g} n u s => ?_,fun {z g} n u v e => ?_⟩
  · rw [(at_ n).1]
    simp only [Multiset.mem_map,Finset.mem_val,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨v,a,b⟩
      cases b
      exact Prod.ext a rfl
    · intro a
      exact ⟨u,congrArg Prod.fst a,by rw [a]⟩
  · unfold Graph.Linked
    rw [(at_ n).2]
    simp only [Finset.mem_val,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun k => k.elim (fun k => k.2) fun k => k.2.symm,fun k => .inl ⟨e,k⟩⟩

theorem draw_hub (X : Linking Γ) : Weak.Hub Γ X.draw ∅ = X.hub := weak_hub X.draw_draws

/-! ## Derivations with weakening -/

/-- The coupling drawn by an LK*W derivation, before garbage collection. -/
def derivation (h : WProves t Γ) : Linking Γ where
  ι := t.Wire
  C := source h.good
  loc := fun u => Hughes.loc (tip h u)
  name := t.atom
  leaf := fun u => Weak.tip_label h u ▸ loc_leaf _
  hom := by
    intro u v e
    obtain ⟨z,g,n,m|m⟩ := (Weak.source_adj h.good u v).mp e
    · exact (loc_adj _ _).mpr (Weak.arc h n m).2.2
    · exact (loc_adj _ _).mpr (Weak.arc h n m).2.2.symm
  p4 := (isCograph_iff.mp (Weak.source_nice h.good).1).2
  col := (Weak.source_nice h.good).2.1
  nice := (Weak.source_nice h.good).2.2

theorem derivation_draws (h : WProves t Γ) : (derivation h).Draws (Ilax t) := by
  refine ⟨fun z k n => k ?_,fun {z g} n u s => ?_,fun {z g} n u v e => ?_⟩
  · rw [← h.2.1]
    exact (Weak.lax_none h.1).mp n
  · refine (Weak.record_iff_tip h n u s).trans ?_
    exact ⟨fun k => Prod.ext k.1 k.2,fun k => ⟨congrArg Prod.fst k,congrArg Prod.snd k⟩⟩
  · refine Iff.trans ?_ (Weak.source_adj h.good u v).symm
    refine ⟨fun k => ⟨z,g,n,k⟩,?_⟩
    rintro ⟨y,k,d,m⟩
    have here : (tip h u).z = y := by
      rcases m with m|m
      · exact (Weak.arc h d m).1
      · exact ((loc_adj _ _).mpr (Weak.arc h d m).2.2).1.symm.trans (Weak.arc h d m).1
    obtain rfl : y = z := here.symm.trans e
    obtain rfl := Option.some.inj (n.symm.trans d)
    exact m

/-- The hub used for LK*W derivations is Hughes's hub of their coupling. -/
theorem derivation_hub (h : WProves t Γ) : Weak.Hub Γ (Ilax t) ∅ = (derivation h).hub :=
  weak_hub (derivation_draws h)

end Linking

end PWS.LKStar.Hughes
