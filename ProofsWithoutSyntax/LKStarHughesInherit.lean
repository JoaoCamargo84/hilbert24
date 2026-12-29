import ProofsWithoutSyntax.LKStarHughesTable
import ProofsWithoutSyntax.LKStarHughesSingle

/-!
# Roots outside the cut

At a root that is not cut, a step of Hughes's procedure only copies and deletes links.
It adds no edge there. In G8b a cut between two single copies keeps single copies at
the other roots.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Perm (Addr ASeq)
open Image (Annals)

variable {Γ Δ Ω Θ : ASeq} {c v i j : Addr} {A F : Formula}

/-! ## Steps of the procedure -/

namespace Linking

variable {X : Linking Γ} {Y : Linking Δ} {Z : Linking Θ}

/-- The tokens of Y at the root v stand for tokens of X at the same leaves. Every edge
between them comes from X. -/
def Inherits (v : Addr) (X : Linking Γ) (Y : Linking Δ) : Prop :=
  ∃ g : Token Y.ι → Token X.ι, (∀ u, (Y.loc u).1 = v → X.loc (g u) = Y.loc u) ∧
    ∀ u w, (Y.loc u).1 = v → (Y.loc w).1 = v → Y.C.Adj u w → X.C.Adj (g u) (g w)

lemma Inherits.refl (v : Addr) (X : Linking Γ) : Inherits v X X :=
  ⟨id,fun _ _ => rfl,fun _ _ _ _ e => e⟩

lemma Inherits.trans (h : Inherits v X Y) (k : Inherits v Y Z) : Inherits v X Z := by
  obtain ⟨f,a,b⟩ := h
  obtain ⟨g,p,q⟩ := k
  have at_ {u} (e : (Z.loc u).1 = v) : (Y.loc (g u)).1 = v := by rw [p u e]; exact e
  exact ⟨f ∘ g,fun u e => (a _ (at_ e)).trans (p u e),
    fun u w e e' r => b _ _ (at_ e) (at_ e') (q u w e e' r)⟩

lemma Inherits.of_iso (h : X.Iso Y) : Inherits v X Y := by
  obtain ⟨f,a,b⟩ := h.symm
  exact ⟨fun u => (f u.1,u.2),fun u _ => b u,fun u w _ _ r => (a u w).mp r⟩

lemma Inherits.keep (X : Linking Γ) (K : Set X.ι) : Inherits v X (X.keep K) :=
  ⟨fun u => (u.1.val,u.2),fun _ _ => rfl,fun _ _ _ _ r => r⟩

/-- The table of a coupling, numbered by its own links. -/
def table (X : Linking Γ) : Table X.ι := ⟨X.loc,fun u w => decide (X.C.Adj u w)⟩

lemma table_shows (X : Linking Γ) : X.Shows X.table :=
  ⟨Equiv.refl _,fun _ _ => (decide_eq_true_iff).symm,fun _ => rfl⟩

lemma move_keep {l : Loc} (h : (move c l).1 = v) (a : v ≠ c) (b : ∀ s, v ≠ child c s) :
    move c l = l := by
  by_cases e : l.1 = c
  · obtain ⟨z,p⟩ := l
    subst e
    rcases p with _|⟨s,_|⟨r,p⟩⟩
    · simp [move]
    · simp [move]
    · rw [move_at] at h
      exact (b r h.symm).elim
  · exact move_off e

/-- The links of a compound step, read at a root outside the cut. -/
lemma compound_source {μ : Type} {ψ : μ → X.ι × Option Bool}
    (h : Y.Shows ((X.table.compound c).pick ψ)) (a : v ≠ c) (b : ∀ s, v ≠ child c s) :
    ∃ e : Y.ι → μ, (∀ u, (Y.loc u).1 = v → X.loc ((ψ (e u.1)).1,u.2) = Y.loc u) ∧
      ∀ u w, (Y.loc u).1 = v → Y.C.Adj u w → (ψ (e u.1)).2 = (ψ (e w.1)).2 ∧
        X.C.Adj ((ψ (e u.1)).1,u.2) ((ψ (e w.1)).1,w.2) := by
  obtain ⟨e,adj,loc⟩ := h
  have place (u : Token Y.ι) : Y.loc u = move c (X.loc ((ψ (e.symm u.1)).1,u.2)) := by
    have := loc (e.symm u.1,u.2)
    simp only [Equiv.apply_symm_apply] at this
    exact this
  refine ⟨e.symm,fun u h => ?_,fun u w h r => ?_⟩
  · rw [place]
    exact (move_keep (by rw [← place]; exact h) a b).symm
  · have k := (adj (e.symm u.1,u.2) (e.symm w.1,w.2)).mp (by
      simp only [Equiv.apply_symm_apply]; exact r)
    change (if (ψ (e.symm u.1)).2 = (ψ (e.symm w.1)).2 then _ else decide _) = true at k
    split at k
    · next same => exact ⟨same,of_decide_eq_true k⟩
    · obtain ⟨-,k⟩ := of_decide_eq_true k
      refine (?_ : False).elim
      change (move c (X.loc ((ψ (e.symm u.1)).1,u.2))).1 = 0 :: c ∨
        (move c (X.loc ((ψ (e.symm u.1)).1,u.2))).1 = 1 :: c at k
      rw [← place,h] at k
      exact k.elim (b false) (b true)

lemma Inherits.compound {μ : Type} {ψ : μ → X.ι × Option Bool}
    (h : Y.Shows ((X.table.compound c).pick ψ)) (a : v ≠ c) (b : ∀ s, v ≠ child c s) :
    Inherits v X Y := by
  obtain ⟨e,loc,adj⟩ := compound_source h a b
  exact ⟨fun u => ((ψ (e u.1)).1,u.2),loc,fun u w k _ r => (adj u w k r).2⟩

/-- The old end of a link of a literal step. -/
def old {κ : Type} : Token κ ⊕ κ × Token κ → Token κ := Sum.elim id Prod.snd

lemma sheet_old {κ : Type} [DecidableEq κ] {T : Table κ} {p q : Token κ ⊕ κ × Token κ}
    (h : T.sheet p q = true) : T.adj (old p) (old q) = true := by
  rcases p with p|⟨a,p⟩ <;> rcases q with q|⟨b,q⟩
  · exact h
  · cases h
  · cases h
  · exact ((Bool.and_eq_true _ _).mp h).2

lemma Inherits.literal {μ : Type} {ψ : μ → X.ι ⊕ X.ι × X.ι}
    (h : Y.Shows ((X.table.literal c).pick ψ)) : Inherits v X Y := by
  obtain ⟨e,adj,loc⟩ := h
  have place (w : Token X.ι ⊕ X.ι × Token X.ι) :
      Sum.elim X.table.loc (fun q => X.table.loc q.2) w = X.loc (old w) := by
    rcases w with w|w <;> rfl
  refine ⟨fun u => old (X.table.source c (ψ (e.symm u.1),u.2)),fun u _ => ?_,fun u w _ _ r => ?_⟩
  · have := loc (e.symm u.1,u.2)
    simp only [Equiv.apply_symm_apply] at this
    exact ((this.trans (place _))).symm
  · have k := (adj (e.symm u.1,u.2) (e.symm w.1,w.2)).mp (by
      simp only [Equiv.apply_symm_apply]; exact r)
    exact of_decide_eq_true (sheet_old k)

end Linking

open Linking

lemma outside {S : State} (o : S.Ok) (m : c ∈ S.cuts) (n : S.rest v ≠ none) :
    v ≠ c ∧ ∀ s, v ≠ child c s := by
  have k : v ∉ S.cuts ∧ S.Γ v ≠ none := by
    unfold State.rest at n
    split at n
    · exact (n rfl).elim
    · next h => exact ⟨h,n⟩
  refine ⟨fun e => k.1 (e ▸ m),fun s e => ?_⟩
  have f := (o.fresh m).off k.2
  cases s
  · exact f.1 e
  · exact f.2 e

theorem Cut.inherits {S S' : State} (r : Cut S c S') (o : S.Ok) (m : c ∈ S.cuts)
    (n : S.rest v ≠ none) : Inherits v S.X S'.X := by
  obtain ⟨a,b⟩ := outside o m n
  obtain ⟨A,k⟩ := o.cut c m
  cases A with
  | lit x s =>
    obtain ⟨-,-,side,h⟩ := r.shows_literal S.X.table_shows k
    exact .literal (h (ψ:=Subtype.val) Subtype.val_injective
      fun q => ⟨fun p => ⟨⟨q,p⟩,rfl⟩,fun ⟨w,e⟩ => e ▸ w.property⟩)
  | disj A B =>
    exact .compound (r.shows_or S.X.table_shows k (ψ:=Subtype.val) Subtype.val_injective
      fun q => ⟨fun p => ⟨⟨q,p⟩,rfl⟩,fun ⟨w,e⟩ => e ▸ w.property⟩).2.2 a b
  | conj A B =>
    exact .compound (r.shows_and S.X.table_shows k (ψ:=Subtype.val) Subtype.val_injective
      fun q => ⟨fun p => ⟨⟨q,p⟩,rfl⟩,fun ⟨w,e⟩ => e ▸ w.property⟩).2.2 a b

lemma Collects.inherits {S S' : State} (r : Collects S S') : Inherits v S.X S'.X := by
  obtain ⟨Θ,K,Y⟩ := S'
  obtain ⟨out,_,i,_,iso⟩ := r
  cases out
  exact (Inherits.keep _ _).trans (.of_iso iso)

theorem Step.inherits {S S' : State} (r : Step S S') (o : S.Ok) (n : S.rest v ≠ none) :
    Inherits v S.X S'.X :=
  r.elim (fun ⟨_,m,r⟩ => r.inherits o m n) fun r => r.inherits

/-- At a root outside the cut every result consists of copies of the input. -/
theorem Run.inherits {S S' : State} (r : Run S S') (o : S.Ok) (n : S.rest v ≠ none) :
    Inherits v S.X S'.X := by
  have go : S'.Ok ∧ S'.rest = S.rest ∧ Inherits v S.X S'.X := by
    induction r with
    | refl => exact ⟨o,rfl,.refl v _⟩
    | tail _ r ih =>
      obtain ⟨o,e,h⟩ := ih
      exact ⟨(r.ok o).1,(r.ok o).2.trans e,h.trans (r.inherits o (by rwa [e]))⟩
  exact go.2.2

/-! ## Linear cuts in G8b -/

section Linear

open Compound Compound.Cell
open Image hiding hit blanks

variable {X : Annals Γ} {Y : Annals Δ} {Z : Annals Ω} {zs : List Addr} {l m : Rows}
  {x : Slot} {z : Addr}

lemma zip_map {α β γ : Type} {f : α → γ} {g : β → γ} {l : List α} {m : List β}
    (h : l.map f = m.map g) {a : α} {b : β} (k : (a,b) ∈ l.zip m) : f a = g b := by
  induction l generalizing m with
  | nil => cases k
  | cons a' l ih =>
    cases m with
    | nil => cases k
    | cons b' m =>
      obtain ⟨p,q⟩ := List.cons.inj h
      rcases List.mem_cons.mp k with e|k
      · cases e; exact p
      · exact ih q k

lemma zip_mem {α β : Type} {l : List α} {m : List β} (e : l.length = m.length) {a : α}
    (h : a ∈ l) : ∃ b, (a,b) ∈ l.zip m := by
  induction l generalizing m with
  | nil => cases h
  | cons a' l ih =>
    cases m with
    | nil => cases e
    | cons b' m =>
      rcases List.mem_cons.mp h with rfl|h
      · exact ⟨b',List.mem_cons_self ..⟩
      · obtain ⟨b,k⟩ := ih (Nat.succ.inj e) h
        exact ⟨b,List.mem_cons_of_mem _ k⟩

lemma zip_shape (h : shape l = shape m) (k : (z,x) ∈ zs.zip l) :
    ∃ y, (z,y) ∈ zs.zip m ∧ bare y = bare x := by
  induction zs generalizing l m with
  | nil => cases k
  | cons z' zs ih =>
    cases l with
    | nil => cases k
    | cons x' l =>
      cases m with
      | nil => cases h
      | cons y m =>
        obtain ⟨p,q⟩ := List.cons.inj h
        rcases List.mem_cons.mp k with e|k
        · cases e; exact ⟨y,List.mem_cons_self ..,p.symm⟩
        · obtain ⟨w,a,b⟩ := ih q k
          exact ⟨w,List.mem_cons_of_mem _ a,b⟩

lemma slot_nodup (s : Compound.Sound l) (m : x ∈ l) : x.draw.support.Nodup := by
  obtain ⟨p,q,rfl⟩ := List.append_of_mem m
  have := s.nd
  rw [ends_app,ends_cons] at this
  exact (Multiset.nodup_add.mp (Multiset.nodup_add.mp this).2.1).1

/-- `view_lone` at any place of the view. -/
lemma view_lone_at (w : View X zs l) (s : Compound.Sound l) (k : (z,x) ∈ zs.zip l)
    (h : Γ z = some F) : Whole x ↔ (ofAnnals X).Lone z F := by
  obtain ⟨f,N,d,g⟩ := w
  obtain ⟨e,g⟩ := picture_drawn g
  have t : Γ z = some x.ty := by
    have f : zs.map Γ = l.map fun x => some x.ty := by
      rw [show l.map (fun x => some x.ty) = (ctx l).map some by simp [ctx]]; exact f
    exact zip_map f k
  exact drawn_lone g (zip_map d.slots k) (slot_nodup s (List.of_mem_zip k).2)
    (Option.some.inj (t.symm.trans h))

/-- A linear cut keeps the single copies in the context of both inputs. -/
theorem large_lone (f : Compound.Frame Γ Δ Ω i j A) (hX : Single X i) (hY : Single Y j)
    (h : Large graphs i j X Y Z) :
    (∀ v F, v ≠ i → Γ v = some F → (ofAnnals X).Lone v F → (ofAnnals Z).Lone v F) ∧
      ∀ v F, v ≠ j → Δ v = some F → (ofAnnals Y).Lone v F → (ofAnnals Z).Lone v F := by
  obtain ⟨zs,ws,x,l,y,m,p,q,e,d,u,s,v,t,k,w⟩ := h
  have tx := (f.tail e u.1).1
  have ty := (f.swap.tail d v.1).1
  have r := (graph_safe k (by rw [tx,ty]) s t).2.2
  rw [graph_forest] at k
  obtain ⟨a,b⟩ := linear_shapes k (by rw [tx,ty]) (hX u e.1 s) (hY v d.1 t)
  have lx : zs.length = l.length := Nat.succ.inj u.1.length
  have ly : ws.length = m.length := Nat.succ.inj v.1.length
  have lp : zs.length = p.length := by
    have := congrArg List.length a; simp only [shape,List.length_map] at this; omega
  have zip : (zs ++ ws).zip (p ++ q) = zs.zip p ++ ws.zip q := List.zip_append lp
  constructor
  · intro z F n g c
    have mz : z ∈ zs := by
      have := (e.2 z).mpr (by rw [g]; simp)
      exact (List.mem_cons.mp this).resolve_left n
    obtain ⟨x',k'⟩ := zip_mem lx mz
    obtain ⟨y',k'',e'⟩ := zip_shape a.symm k'
    have o := (view_lone_at u s (List.mem_cons_of_mem _ k') g).mpr c
    refine (view_lone_at w r ?_ ((f.left n (by rw [g]; simp)).trans g)).mp (o.of e')
    rw [zip]; exact List.mem_append_left _ k''
  · intro z F n g c
    have mz : z ∈ ws := by
      have := (d.2 z).mpr (by rw [g]; simp)
      exact (List.mem_cons.mp this).resolve_left n
    obtain ⟨x',k'⟩ := zip_mem ly mz
    obtain ⟨y',k'',e'⟩ := zip_shape b.symm k'
    have o := (view_lone_at v t (List.mem_cons_of_mem _ k') g).mpr c
    refine (view_lone_at w r ?_ ((f.right n (by rw [g]; simp)).trans g)).mp (o.of e')
    rw [zip]; exact List.mem_append_right _ k''

end Linear

end PWS.LKStar.Hughes
