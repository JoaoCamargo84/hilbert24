import ProofsWithoutSyntax.LKStarTreeFibre
import ProofsWithoutSyntax.LKStarCompoundMeasure

noncomputable section
open scoped Classical

namespace PWS.LKStar.CutTree

open Image Graph
open Perm (Addr ASeq NetAt)
open Compound (View Layout Picture Vertices Rows Slot Cell FitsAt)

/-! # Reading off the current fibre of a calculated G8b slot -/

variable {Γ : ASeq} {X : Annals Γ} {zs : List Addr} {l : Rows}
  {N : NetAt ℕ} {z : Addr} {x : Slot} {V : Type} [Fintype V]

lemma record_at_cell (a : N z = x.val) (u : Token ℕ) :
    u ∈ x.draw.support ↔ ∃ p, Weak.Record (Perm.E N) u z p := by
  cases x with
  | gap => simp [Cell.draw,Graph.empty,Graph.support,Weak.Record,Perm.E,a,Cell.val]
  | hit v =>
    rw [mem_support]
    simp only [Weak.Record,Perm.E,a,Cell.val,Option.map_some,Option.some.injEq]
    constructor
    · exact fun ⟨p,m⟩ => ⟨p,_,rfl,m⟩
    · rintro ⟨p,_,rfl,m⟩
      exact ⟨p,m⟩

theorem picture_hits (b : Picture X N) (a : N z = x.val) :
    hits X z = x.draw.support.toFinset.card := by
  obtain ⟨e,_,_,r⟩ := b
  have k (u : Vertices N) : (X.h (e u)).z = z ↔ u.val ∈ x.draw.support.toFinset := by
    rw [Multiset.mem_toFinset,record_at_cell a]
    simp only [r,row]
    exact ⟨fun p => ⟨_,p,rfl⟩,fun ⟨_,p,_⟩ => p⟩
  have used (u : ↥x.draw.support.toFinset) : Used N u.val := by
    have m := Multiset.mem_toFinset.mp u.property
    cases x with
    | gap => simp [Cell.draw,Graph.empty,Graph.support] at m
    | hit v => exact used_iff.mpr ⟨z,v,a,m⟩
  let f : ↥x.draw.support.toFinset → {u // (X.h u).z = z} :=
    fun u => ⟨e ⟨_,used u⟩,(k _).mpr u.property⟩
  have bij : Function.Bijective f := by
    constructor
    · intro u v p
      have t : e ⟨_,used u⟩ = e ⟨_,used v⟩ := congrArg Subtype.val p
      have eq := congrArg Subtype.val (e.injective t)
      exact Subtype.ext eq
    · rintro ⟨v,m⟩
      obtain ⟨u,rfl⟩ := e.surjective v
      exact ⟨⟨_,(k u).mp m⟩,rfl⟩
  unfold hits
  rw [← Nat.card_congr (Equiv.ofBijective f bij),Nat.card_eq_fintype_card,Fintype.card_coe]

/-- Slot k determines the entire fibre, including the empty case. -/
theorem view_hits (b : View X zs l) (k : ℕ) (u : zs[k]? = some z) (w : l[k]? = some x) :
    hits X z = x.draw.support.toFinset.card := by
  obtain ⟨_,N,d,p⟩ := b
  apply picture_hits p
  simpa only [List.getElem?_map,u,w,Option.map_some,Option.some.injEq] using
    congrArg (fun xs => xs[k]?) d.slots

lemma tag_enum (v : V) (a : Enumerates Γ zs) : Enumerates (tagged v Γ) (zs.map (tag v)) := by
  refine ⟨a.1.map (fun _ _ e => (tag_eq.mp e).2),?_⟩
  intro z
  rw [List.mem_map]
  constructor
  · rintro ⟨w,m,rfl⟩
    rw [tagged_at]
    exact (a.2 w).mp m
  · intro m
    obtain ⟨x,rfl,k⟩ := tagged_live m
    exact ⟨x,(a.2 x).mpr k,rfl⟩

/-- The same slot list can be used after freshening, with every leaf
record pushed to its tagged address. -/
theorem tag_view (v : V) (a : Enumerates Γ zs) (h : View X zs l) :
    View (tagProof v X) (zs.map (tag v)) l := by
  obtain ⟨t,N,d,p⟩ := h
  have ty : FitsAt (tagged v Γ) (zs.map (tag v)) l := by
    simpa [FitsAt,List.map_map,Function.comp_def] using t
  have nd := (tag_enum v a).1
  obtain ⟨M,g⟩ := Layout.exists nd ty.length
  have atTag (x : Addr) : M (tag v x) = N x := by
    by_cases m : x ∈ zs
    · have r := g.slots.trans d.slots.symm
      rw [List.map_map] at r
      exact List.map_inj_left.mp r _ m
    · rw [g.off _ (by simp [m]),d.off _ m]
  have live {y : Addr} (k : M y ≠ none) : ∃ x, tag v x = y := by
    have m : y ∈ zs.map (tag v) := by by_contra n; exact k (g.off _ n)
    obtain ⟨x,_,b⟩ := List.mem_map.mp m
    exact ⟨x,b⟩
  let j : Vertices M ≃ Vertices N := (Equiv.refl _).subtypeEquiv fun u =>
    (g.vertices nd u).trans (d.vertices a.1 u).symm
  obtain ⟨e,adj,col,rec⟩ := p
  refine ⟨ty,M,g,j.trans e,?_,fun u w => col (j u) (j w),?_⟩
  · intro u w
    refine Iff.trans ?_ (adj (j u) (j w))
    constructor
    · rintro ⟨y,q,b,c⟩
      obtain ⟨x,rfl⟩ := live (y:=y) (fun m => by simp [Perm.E,m] at b)
      exact ⟨x,q,by simpa only [Perm.E,atTag] using b,c⟩
    · rintro ⟨x,q,b,c⟩
      exact ⟨tag v x,q,by simpa only [Perm.E,atTag] using b,c⟩
  · intro u y s
    by_cases m : ∃ x, tag v x = y
    · obtain ⟨x,rfl⟩ := m
      rw [tag_row]
      simpa only [Weak.Record,Perm.E,atTag] using! rec (j u) x s
    · constructor
      · rintro ⟨q,b,_⟩
        exact (m (live (fun t => by simp [Perm.E,t] at b))).elim
      · exact fun b => (m ⟨_,b.1⟩).elim

end PWS.LKStar.CutTree
