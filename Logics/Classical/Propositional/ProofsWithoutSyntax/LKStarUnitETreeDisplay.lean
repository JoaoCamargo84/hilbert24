import ProofsWithoutSyntax.LKStarUnitETreeWeak
import ProofsWithoutSyntax.LKStarUnitECompoundCertificate
import ProofsWithoutSyntax.LKStarUnitECompoundBlank

/-! G7e. Reading fibres of attached cuts from a specified calculation.

A displayed node lists its rows explicitly. The number of vertices at any
root, blank or not, is read from its slot. A specified calculation at a
connective is one step of the tree in the full calculus, and in the weak
one when its output has no twins. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.CutTree

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Image (Site Annals JoinOK UnitOK row joinOK_of_iso)
open PWS.LKStar.Units.Structural.Wide (Used used_iff Enumerates)
open PWS.LKStar.Units.Structural.Compound (Target Frame Calculation Lawful Reduce WeakReduce
  Images View Layout Picture Vertices Rows Slot Cell FitsAt Calculate forest graphs graph_forest
  Blank Keeps Large)
open PWS.LKStar.Units.Structural.Perm (Addr ASeq NetAt)
open PWS.LKStar.Weak (Record)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open PWS.LKStar.CutTree (tag tag_eq Touch)

/-- The number of vertices at a root of the target. -/
def hits {Γ : ASeq} (X : Annals Γ) (z : Addr) := Nat.card {u // (X.h u).z = z}

section
variable {Γ Δ : ASeq} {X Y : Annals Γ} {zs : List Addr} {l : Rows}
  {N : NetAt ℕ} {z : Addr} {x : Slot} {V : Type} [Fintype V]

theorem iso_hits (h : X.toData.Iso Y.toData) (z : Addr) : hits X z = hits Y z := by
  obtain ⟨e,_,_,p⟩ := h
  apply Nat.card_congr (e.subtypeEquiv ?_)
  intro x
  have k : Y.h (e x) = X.h x := p x
  rw [k]

theorem keeps_hits {Z : Annals Δ} (h : Keeps X Z) (z : Addr) : hits Z z = hits X z := by
  obtain ⟨e,_,_,p⟩ := h
  symm
  apply Nat.card_congr (e.subtypeEquiv ?_)
  intro x
  rw [(p x).1]

lemma blank_hits : Blank X z ↔ hits X z = 0 := by
  unfold hits
  rw [Nat.card_eq_zero]
  constructor
  · exact fun h => .inl ⟨fun u => h u.1 u.2⟩
  · rintro (h|h)
    · exact fun u m => h.elim ⟨u,m⟩
    · exact (not_finite {u // (X.h u).z = z}).elim

lemma record_at_cell (a : N z = x.val) (u : Token ℕ) :
    u ∈ x.draw.support ↔ ∃ p, Record (Perm.E N) u z p := by
  cases x with
  | gap => simp [Cell.draw,Graph.empty,Graph.support,Record,Perm.E,a,Cell.val]
  | hit v =>
    rw [mem_support]
    simp only [Record,Perm.E,a,Cell.val,Option.map_some,Option.some.injEq]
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
      simpa only [Record,Perm.E,atTag] using! rec (j u) x s
    · constructor
      · rintro ⟨q,b,_⟩
        exact (m (live (fun t => by simp [Perm.E,t] at b))).elim
      · exact fun b => (m ⟨_,b.1⟩).elim

end

/-! ## Displayed nodes -/

def Node.mass (n : Node) (z : Addr) : ℕ := hits n.X z

structure Display (n : Node) (zs : List Addr) (l : Rows) : Prop where
  enum : Enumerates n.Γ zs
  view : View n.X zs l
  sound : Compound.Sound l

variable {n : Node} {zs ws : List Addr} {l m p q : Rows} {x y : Slot} {z : Addr}

lemma Display.size (h : Display n zs l) : Nat.card n.X.W = (Compound.ends l).card :=
  h.view.card h.enum.1 h.sound

lemma Display.mass (h : Display n zs l) (i : ℕ) (a : zs[i]? = some z) (b : l[i]? = some x) :
    n.mass z = x.draw.support.toFinset.card :=
  view_hits h.view i a b

variable {V E : Type} [Fintype V] {D : Diagram V E}
  {s t : State D} {e : E} {A B : Formula}

/-- A fixed row of the original proof is still exactly that row in the
fresh presentation. In particular its blank slots have not disappeared. -/
theorem display_start [Fintype E] {r : D.Input} (v : V)
    (a : Enumerates (D.Γ v) zs) (b : View (r.X v) zs l) (c : Compound.Sound l) :
    Display ((start r).node v) (zs.map (tag v)) l :=
  ⟨tag_enum v a,tag_view v a b,c⟩

/-- Both calculi admit every full calculation whose output has no twins. -/
def Admits (C : Calculation) : Prop :=
  ∀ {Γ Δ Ω : ASeq} {i j : Addr} {F : Formula} (f : Frame Γ Δ Ω i j F)
    {X : Annals Γ} {Y : Annals Δ} {Z : Annals Ω}, Reduce f X Y Z → UnitOK Z → JoinOK Z → C f X Y Z

omit [Fintype V] in
theorem full_admits : Admits @Reduce := by
  intro _ _ _ _ _ _ f _ _ _ h _ _; exact h

omit [Fintype V] in
theorem weak_admits : Admits @WeakReduce := by
  intro _ _ _ _ _ _ f _ _ Z h u j
  exact ⟨Z,h,(PWS.LKStar.Units.Image.collapse_self
    ((PWS.LKStar.Units.Image.unitOK_plain j).mp u)).mpr (iso_refl _)⟩

/-- Realize an already specified computation at a conjunction, retaining
its output list to inspect the fibres of pending edges. -/
theorem calculated_step {C : Calculation} (K : Lawful C)
    (I : Admits C)
    (a : e ∈ s.todo) (ty : D.A e = conj A B)
    (u : Display (s.side e false) (D.port e false :: zs) (x :: l))
    (v : Display (s.side e true) (D.port e true :: ws) (y :: m))
    (k : Calculate forest x l y m p q)
    (plain : ∀ {Γ : ASeq} {Z : Annals Γ}, Enumerates Γ (zs ++ ws) →
      View Z (zs ++ ws) (p ++ q) → JoinOK Z → UnitOK Z) :
    ∃ t, Move C s e t ∧ Display (t.side e false) (zs ++ ws) (p ++ q) := by
  have f := s.frame a
  obtain ⟨ha,hl⟩ := f.tail u.enum u.view.1
  obtain ⟨hb,hm⟩ := f.swap.tail v.enum v.view.1
  have d : y.ty = x.ty.dual := by rw [ha,hb]
  obtain ⟨hp,hq,r⟩ := Compound.calculate_safe k d u.sound v.sound
  have w := f.enumerates u.enum v.enum
  obtain ⟨Z,b,o⟩ := Compound.realize (s.merged_target a).inc w
    ((hl.replace hp).app (hm.replace hq)) r
  rw [← graph_forest] at k
  have large : Large graphs (D.port e false) (D.port e true)
      (s.side e false).X (s.side e true).X Z :=
    ⟨_,_,_,_,_,_,_,_,u.enum,v.enum,u.view,u.sound,v.view,v.sound,k,b⟩
  have red : Reduce f (s.side e false).X (s.side e true).X Z := by
    have lift {Γ Δ Ω : ASeq} {i j : Addr} {C : Formula}
        {X : Annals Γ} {Y : Annals Δ} {U : Annals Ω}
        (g : Frame Γ Δ Ω i j C) (h : C = conj A B)
        (r : Large graphs i j X Y U) : Reduce g X Y U := by
      subst C
      exact r
    exact lift f ty large
  obtain ⟨t,h,_,_,eq⟩ := (step_iff K a Z).mpr (I f red (plain w b o) o)
  refine ⟨t,h,?_⟩
  rw [eq]
  exact ⟨w,b,r⟩

end PWS.LKStar.Units.Structural.CutTree
