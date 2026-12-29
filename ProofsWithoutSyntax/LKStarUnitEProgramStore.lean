import ProofsWithoutSyntax.LKStarUnitECollapseFirst
import ProofsWithoutSyntax.LKStarUnitEProgramTwins

/-! G7e. Stored proofs and combinatorial proofs.

A sheet stores a proof if its vertices, edges, colours and leaves are those
of the proof. It stores at most one proof up to isomorphism. One vertex of
every class of twins gives a sheet of the collapse, whichever vertices are
kept. In particular `Sheet.collapse` gives the proof of LK\*W. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Program

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar (Path Token)
open PWS.LKStar.Units (Formula)
open PWS.LKStar.Units.Structural.Perm (Addr ASeq NetAt)
open PWS.LKStar.Units.Structural.Wide (Used)
open PWS.LKStar.Units.Image (Annals Site Alike Twin Plain Thins Collapse colour_labels
  colour_single dual_not_one)
open PWS.LKStar.Units.Structural.Compound (Cell Rows Slot View Picture Layout Vertices ctx)
open PWS.LKStar.Weak (Edge Record)

variable {Γ : ASeq} {X Y Z : Annals Γ} {g : Sheet} {zs : List Addr} {l : Rows}

/-- The sheet g stores X. Root k of g is the address at position k of zs. -/
def Stores (g : Sheet) (zs : List Addr) (X : Annals Γ) : Prop :=
  zs.map Γ = g.seq.map some ∧
  (∀ u ∈ g.vs, ∀ v, g.mate u = some v → v ∈ g.vs ∧ v ≠ u) ∧
  ∃ e : {u // u ∈ g.vs} ≃ X.W,
    (∀ u v, g.adj u.val v.val = true ↔ X.C.Adj (e u) (e v)) ∧
    (∀ u v, (u.val = v.val ∨ g.mate u.val = some v.val) ↔ X.colouring.r (e u) (e v)) ∧
    ∀ u, zs[(g.site u.val).1]? = some (X.h (e u)).z ∧ (g.site u.val).2 = (X.h (e u)).path

/-- A sheet stores at most one proof. -/
theorem Stores.iso (a : Stores g zs X) (b : Stores g zs Y) : X.toData.Iso Y.toData := by
  obtain ⟨_,_,i,r,s,h⟩ := a
  obtain ⟨_,_,j,t,u,k⟩ := b
  exact PWS.LKStar.Image.iso_index i j (fun x y => (r x y).symm.trans (t x y))
    (fun x y => (s x y).symm.trans (u x y)) fun x =>
      Site.unique (Option.some.inj ((k x).1.symm.trans (h x).1)) ((k x).2.symm.trans (h x).2)

theorem Stores.map (a : Stores g zs X) (h : X.toData.Iso Y.toData) : Stores g zs Y := by
  obtain ⟨t,m,i,r,s,k⟩ := a
  obtain ⟨f,b,c,o⟩ := h
  let q : X.W ≃ Y.W := f
  have eq (x : X.W) : Y.h (q x) = X.h x := o x
  exact ⟨t,m,i.trans q,fun u v => (r u v).trans (b _ _),fun u v => (s u v).trans (c _ _),
    fun u => by rw [Equiv.trans_apply,eq]; exact k u⟩

/-! ## Twins -/

/-- vs has one vertex of every class of twins. -/
structure Picks (g : Sheet) (vs : List Name) : Prop where
  sub : ∀ u ∈ vs, u ∈ g.vs
  some : ∀ u ∈ g.vs, ∃ v ∈ vs, u = v ∨ g.twin u v = true
  one : ∀ u ∈ vs, ∀ v ∈ vs, g.twin u v = true → u = v

section
variable {e : {u // u ∈ g.vs} ≃ X.W}
  (m : ∀ u ∈ g.vs, ∀ v, g.mate u = some v → v ∈ g.vs ∧ v ≠ u)
  (r : ∀ u v, g.adj u.val v.val = true ↔ X.C.Adj (e u) (e v))
  (s : ∀ u v, (u.val = v.val ∨ g.mate u.val = some v.val) ↔ X.colouring.r (e u) (e v))
  (h : ∀ u, zs[(g.site u.val).1]? = some (X.h (e u)).z ∧ (g.site u.val).2 = (X.h (e u)).path)
include m s

/-- The vertices without a mate are the singletons. -/
lemma mate_none (u : {u // u ∈ g.vs}) : g.mate u.val = none ↔ (X.h (e u)).label = .one := by
  constructor
  · intro n
    have alone (x : X.W) (c : X.colouring.r (e u) x) : x = e u := by
      obtain ⟨v,rfl⟩ := e.surjective x
      rcases (s u v).mpr c with a|a
      · exact congrArg e (Subtype.ext a.symm)
      · rw [n] at a; cases a
    have self : e u ∈ PWS.colourClass X.colouring (e u) := X.colouring.refl _
    rcases X.axiomatic (e u) with ⟨v,c,o⟩|⟨v,w,d,c,_⟩
    · rw [c] at self
      obtain rfl : e u = v := self
      exact o
    · have a : v ∈ PWS.colourClass X.colouring (e u) := by rw [c]; simp
      have b : w ∈ PWS.colourClass X.colouring (e u) := by rw [c]; simp
      exact (d ((alone v a).trans (alone w b).symm)).elim
  · intro o
    cases k : g.mate u.val with
    | none => rfl
    | some v =>
      obtain ⟨i,n⟩ := m _ u.property v k
      have c := colour_single X o ((s u ⟨v,i⟩).mp (.inr k))
      exact (n (congrArg Subtype.val (e.injective c)).symm).elim

include r h

lemma twin_iff (n : zs.Nodup) (u v : {u // u ∈ g.vs}) :
    g.twin u.val v.val = true ↔ Twin X (e u) (e v) := by
  rw [Sheet.twin_iff_stored,mate_none m s u,mate_none m s v]
  constructor
  · rintro ⟨a,_,b,c⟩
    refine ⟨a,Site.unique ?_ ?_,fun x => ?_⟩
    · exact Option.some.inj ((h u).1.symm.trans (b ▸ (h v).1))
    · exact (h u).2.symm.trans (b ▸ (h v).2)
    · obtain ⟨w,rfl⟩ := e.surjective x
      rw [← r,← r,(c w.val w.property).1]
  · rintro ⟨a,b,c⟩
    refine ⟨a,b ▸ a,Prod.ext ?_ ?_,fun x i => ⟨?_,?_⟩⟩
    · have p := (h u).1.trans ((congrArg (fun t => some (Site.z t)) b).trans (h v).1.symm)
      exact (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp (h u).1).1 n).mp p
    · exact (h u).2.trans ((congrArg Site.path b).trans (h v).2.symm)
    · exact Bool.eq_iff_iff.mpr ((r u ⟨x,i⟩).trans ((c _).trans (r v ⟨x,i⟩).symm))
    · exact Bool.eq_iff_iff.mpr ((r ⟨x,i⟩ u).trans ((X.C.adj_comm _ _).trans ((c _).trans
        ((X.C.adj_comm _ _).trans (r ⟨x,i⟩ v).symm))))

end

/-- Keep one vertex of every class of twins. The sheet then stores the
collapse of the proof, whichever vertices are kept. -/
theorem Stores.picks (a : Stores g zs X) (n : zs.Nodup) {vs : List Name} (p : Picks g vs)
    (c : Collapse X Z) : Stores { g with vs := vs } zs Z := by
  obtain ⟨t,m,e,r,s,h⟩ := a
  obtain ⟨⟨i,q⟩,plain⟩ := c
  let up (u : {u // u ∈ vs}) : {u // u ∈ g.vs} := ⟨u.val,p.sub _ u.property⟩
  have near (u v : {u // u ∈ g.vs}) :
      (u = v ∨ g.twin u.val v.val = true) ↔ Alike X (e u) (e v) :=
    or_congr e.injective.eq_iff.symm (twin_iff m r s h n u v)
  have low {x y : Z.W} (k : Alike X (i x) (i y)) : x = y :=
    ((q.alike x y).mpr k).elim id (plain _ _)
  have one {u v : {u // u ∈ vs}} (k : Alike X (e (up u)) (e (up v))) : u = v := by
    rcases (near _ _).mpr k with k|k
    · exact Subtype.ext (congrArg (fun w : {u // u ∈ g.vs} => w.val) k)
    · exact Subtype.ext (p.one _ u.property _ v.property k)
  choose f hf using fun u => q.reps (e (up u))
  have inj : Function.Injective f := by
    intro u v k
    have b := hf v
    rw [← k] at b
    exact one ((hf u).trans b.symm)
  have surj : Function.Surjective f := by
    intro x
    obtain ⟨u,hu⟩ := e.surjective (i x)
    obtain ⟨v,hv,k⟩ := p.some u.val u.property
    have k : Alike X (e u) (e (up ⟨v,hv⟩)) := (near _ _).mp (k.imp (fun k => Subtype.ext k) id)
    rw [hu] at k
    exact ⟨⟨v,hv⟩,low ((hf ⟨v,hv⟩).symm.trans k.symm)⟩
  refine ⟨t,?_,Equiv.ofBijective f ⟨inj,surj⟩,?_,?_,?_⟩
  · intro u hu v hv
    obtain ⟨k,ne⟩ := m u (p.sub _ hu) v hv
    obtain ⟨w,hw,o⟩ := p.some v k
    rcases o with rfl|o
    · exact ⟨hw,ne⟩
    · have c := (s ⟨u,p.sub _ hu⟩ ⟨v,k⟩).mp (.inr hv)
      rcases (s ⟨v,k⟩ ⟨u,p.sub _ hu⟩).mpr (X.colouring.symm c) with b|b
      · exact (ne b).elim
      · rw [(Sheet.twin_iff_stored.mp o).1] at b; cases b
  · intro u v
    exact (r (up u) (up v)).trans (((hf u).adj₂ (hf v)).trans (q.adj _ _).symm)
  · intro u v
    exact (s (up u) (up v)).trans (((hf u).colour (hf v) (fun k => congrArg (e ∘ up) (one k))
      (fun k => congrArg i (low k))).trans (q.colour _ _).symm)
  · intro u
    have k := h (up u)
    rw [(hf u).site,← q.site] at k
    exact k

lemma firsts_spec {t : Name → Name → Bool} (sym : ∀ u v, t u v = true → t v u = true)
    (s l : List Name) :
    (∀ u ∈ firsts t s l, u ∈ l ∧ ∀ v ∈ s, t v u = false) ∧
    (∀ u ∈ l, (∃ v ∈ s, t v u = true) ∨ ∃ v ∈ firsts t s l, u = v ∨ t v u = true) ∧
    ∀ u ∈ firsts t s l, ∀ v ∈ firsts t s l, t u v = true → u = v := by
  induction l generalizing s with
  | nil => simp [firsts]
  | cons x l ih =>
    unfold firsts
    cases e : s.any fun v => t v x
    · have none (v) (h : v ∈ s) : t v x = false := by
        simpa using List.any_eq_false.mp e v h
      obtain ⟨a,b,c⟩ := ih (x :: s)
      refine ⟨fun u h => ?_,fun u h => ?_,fun u h v k d => ?_⟩
      · rcases List.mem_cons.mp h with rfl|h
        · exact ⟨List.mem_cons_self ..,none⟩
        · exact ⟨List.mem_cons_of_mem _ (a u h).1,
            fun v k => (a u h).2 v (List.mem_cons_of_mem _ k)⟩
      · rcases List.mem_cons.mp h with rfl|h
        · exact .inr ⟨u,List.mem_cons_self ..,.inl rfl⟩
        · rcases b u h with ⟨v,k,d⟩|⟨v,k,d⟩
          · rcases List.mem_cons.mp k with rfl|k
            · exact .inr ⟨v,List.mem_cons_self ..,.inr d⟩
            · exact .inl ⟨v,k,d⟩
          · exact .inr ⟨v,List.mem_cons_of_mem _ k,d⟩
      · rcases List.mem_cons.mp h with rfl|h <;> rcases List.mem_cons.mp k with rfl|k
        · rfl
        · rw [(a v k).2 u (List.mem_cons_self ..)] at d; cases d
        · have := sym _ _ d
          rw [(a u h).2 v (List.mem_cons_self ..)] at this; cases this
        · exact c u h v k d
    · obtain ⟨y,k,d⟩ := List.any_eq_true.mp e
      obtain ⟨a,b,c⟩ := ih s
      refine ⟨fun u h => ⟨List.mem_cons_of_mem _ (a u h).1,(a u h).2⟩,fun u h => ?_,c⟩
      rcases List.mem_cons.mp h with rfl|h
      · exact .inl ⟨y,k,d⟩
      · exact b u h

/-- The program keeps one vertex of every class of twins. -/
theorem picks_collapse (g : Sheet) : Picks g g.collapse.vs := by
  obtain ⟨a,b,c⟩ := firsts_spec (fun _ _ => Sheet.twin_symm (g:=g)) [] g.vs
  refine ⟨fun u h => (a u h).1,fun u h => ?_,c⟩
  rcases b u h with ⟨v,k,_⟩|⟨v,k,d⟩
  · cases k
  · exact ⟨v,k,d.imp id Sheet.twin_symm⟩

/-- `Sheet.collapse` computes the proof of LK\*W. -/
theorem Stores.collapse (a : Stores g zs X) (n : zs.Nodup) (c : Collapse X Z) :
    Stores g.collapse zs Z :=
  a.picks n (picks_collapse g) c

/-! ## Reading a sheet off a forest -/

instance {G : PWS.LKStar.Graph ℕ} {u v : Token ℕ} : Decidable (G.Linked u v) :=
  inferInstanceAs (Decidable ((u,v) ∈ G.edges ∨ (v,u) ∈ G.edges))

/-- The rows l describe g if every vertex u is the end t u of a wire. -/
structure Reads (g : Sheet) (l : Rows) (t : Name → Token ℕ) : Prop where
  seq : ctx l = g.seq
  inj : ∀ u ∈ g.vs, ∀ v ∈ g.vs, t u = t v → u = v
  low : ∀ u ∈ g.vs, (g.site u).1 < l.length
  leaves : ∀ k ∈ List.range l.length, (l[k]?.map fun x : Slot => x.draw.vertices) =
    some ↑((g.vs.filter fun u => (g.site u).1 == k).map fun u => (t u,(g.site u).2))
  edges : ∀ u ∈ g.vs, ∀ v ∈ g.vs, (g.adj u v = true ↔ ∃ x ∈ l, x.draw.Linked (t u) (t v))
  mates : ∀ u ∈ g.vs, ∀ v ∈ g.vs, ((u = v ∨ g.mate u = some v) ↔ (t u).1 = (t v).1)
  closed : ∀ u ∈ g.vs, ∀ v ∈ (g.mate u).toList, v ∈ g.vs ∧ v ≠ u

/-- For given rows this is a finite test. -/
instance {t : Name → Token ℕ} : Decidable (Reads g l t) := decidable_of_iff
  (ctx l = g.seq ∧ (∀ u ∈ g.vs, ∀ v ∈ g.vs, t u = t v → u = v) ∧
    (∀ u ∈ g.vs, (g.site u).1 < l.length) ∧
    (∀ k ∈ List.range l.length, (l[k]?.map fun x : Slot => x.draw.vertices) =
      some ↑((g.vs.filter fun u => (g.site u).1 == k).map fun u => (t u,(g.site u).2))) ∧
    (∀ u ∈ g.vs, ∀ v ∈ g.vs, (g.adj u v = true ↔ ∃ x ∈ l, x.draw.Linked (t u) (t v))) ∧
    (∀ u ∈ g.vs, ∀ v ∈ g.vs, ((u = v ∨ g.mate u = some v) ↔ (t u).1 = (t v).1)) ∧
    ∀ u ∈ g.vs, ∀ v ∈ (g.mate u).toList, v ∈ g.vs ∧ v ≠ u)
  ⟨fun ⟨a,b,c,d,e,f,h⟩ => ⟨a,b,c,d,e,f,h⟩,fun ⟨a,b,c,d,e,f,h⟩ => ⟨a,b,c,d,e,f,h⟩⟩

section
variable {N : NetAt ℕ} {t : Name → Token ℕ} {w v : Token ℕ} {z : Addr} {s : Path}

lemma layout_at (d : Layout zs l N) {k : ℕ} (h : zs[k]? = some z) :
    ∃ x, l[k]? = some x ∧ N z = x.val := by
  have e := congrArg (·[k]?) d.slots
  simp only [List.getElem?_map,h,Option.map_some] at e
  obtain ⟨x,a,b⟩ := Option.map_eq_some_iff.mp e.symm
  exact ⟨x,a,b.symm⟩

lemma layout_draw (d : Layout zs l N) {G : PWS.LKStar.Graph ℕ} (h : Perm.E N z = some G) :
    ∃ (k : ℕ) (x : Slot), zs[k]? = some z ∧ l[k]? = some x ∧ x.draw = G := by
  obtain ⟨a,c,rfl⟩ := Option.map_eq_some_iff.mp h
  have i : z ∈ zs := by
    by_contra i
    rw [d.off z i] at c; cases c
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp i
  obtain ⟨x,hx,q⟩ := layout_at d hk
  rw [c] at q
  cases x with
  | gap => cases q
  | hit b => cases q; exact ⟨k,_,hk,hx,rfl⟩

lemma layout_record (d : Layout zs l N) : Record (Perm.E N) w z s ↔
    ∃ (k : ℕ) (x : Slot), zs[k]? = some z ∧ l[k]? = some x ∧ (w,s) ∈ x.draw.vertices := by
  constructor
  · rintro ⟨G,a,b⟩
    obtain ⟨k,x,i,j,rfl⟩ := layout_draw d a
    exact ⟨k,x,i,j,b⟩
  · rintro ⟨k,x,i,j,b⟩
    obtain ⟨y,c,q⟩ := layout_at d i
    obtain rfl := Option.some.inj (j.symm.trans c)
    cases x with
    | gap => exact (Multiset.notMem_zero _ b).elim
    | hit a => exact ⟨_,by unfold Perm.E; rw [q]; rfl,b⟩

lemma layout_edge (d : Layout zs l N) (e : zs.length = l.length) :
    Edge (Perm.E N) w v ↔ ∃ x ∈ l, x.draw.Linked w v := by
  constructor
  · rintro ⟨z,G,a,b⟩
    obtain ⟨k,x,_,j,rfl⟩ := layout_draw d a
    exact ⟨x,List.mem_of_getElem? j,b⟩
  · rintro ⟨x,a,b⟩
    obtain ⟨k,j⟩ := List.mem_iff_getElem?.mp a
    have i : k < zs.length := e ▸ (List.getElem?_eq_some_iff.mp j).1
    obtain ⟨y,c,q⟩ := layout_at d (List.getElem?_eq_getElem i)
    obtain rfl := Option.some.inj (j.symm.trans c)
    cases x with
    | gap => exact (b.elim (Multiset.notMem_zero _) (Multiset.notMem_zero _)).elim
    | hit a => exact ⟨_,_,by unfold Perm.E; rw [q]; rfl,b⟩

lemma used_record : Used N w ↔ ∃ z s, Record (Perm.E N) w z s := by
  constructor
  · rintro ⟨z,m⟩
    cases e : N z with
    | none => rw [Perm.toksAt_of_none e] at m; exact (Multiset.notMem_zero _ m).elim
    | some a =>
      rw [Perm.toksAt_of_some e] at m
      obtain ⟨s,k⟩ := PWS.LKStar.Graph.mem_support.mp m
      exact ⟨z,s,_,by unfold Perm.E; rw [e]; rfl,k⟩
  · rintro ⟨z,s,G,a,b⟩
    obtain ⟨c,e,rfl⟩ := Option.map_eq_some_iff.mp a
    exact ⟨z,by rw [Perm.toksAt_of_some e]; exact PWS.LKStar.Graph.mem_support.mpr ⟨s,b⟩⟩

lemma Reads.leaf (r : Reads g l t) {k : ℕ} {x : Slot} (h : l[k]? = some x) :
    (w,s) ∈ x.draw.vertices ↔ ∃ u ∈ g.vs, t u = w ∧ g.site u = (k,s) := by
  have e := r.leaves k (List.mem_range.mpr (List.getElem?_eq_some_iff.mp h).1)
  rw [h] at e
  have e : x.draw.vertices = _ := Option.some.inj e
  rw [e]
  simp only [Multiset.mem_coe,List.mem_map,List.mem_filter,beq_iff_eq,Prod.mk.injEq]
  constructor
  · rintro ⟨u,⟨a,b⟩,c,d⟩
    exact ⟨u,a,c,Prod.ext b d⟩
  · rintro ⟨u,a,c,d⟩
    exact ⟨u,⟨a,congrArg Prod.fst d⟩,c,congrArg Prod.snd d⟩

/-- The rows of a proof and a sheet read off them describe the same proof. -/
theorem Reads.stores (r : Reads g l t) (v : View X zs l) : Stores g zs X := by
  obtain ⟨fits,N,d,e,a,c,h⟩ := v
  have len := fits.length
  have here (u : Name) (m : u ∈ g.vs) : ∃ z, zs[(g.site u).1]? = some z ∧
      Record (Perm.E N) (t u) z (g.site u).2 := by
    have i := r.low u m
    have j : (g.site u).1 < zs.length := len ▸ i
    exact ⟨_,List.getElem?_eq_getElem j,(layout_record d).mpr ⟨_,_,List.getElem?_eq_getElem j,
      List.getElem?_eq_getElem i,(r.leaf (List.getElem?_eq_getElem i)).mpr ⟨u,m,rfl,rfl⟩⟩⟩
  have used (w : Token ℕ) : Used N w ↔ ∃ u ∈ g.vs, t u = w := by
    rw [used_record]
    constructor
    · rintro ⟨z,s,k⟩
      obtain ⟨k,x,_,j,b⟩ := (layout_record d).mp k
      obtain ⟨u,m,q,_⟩ := (r.leaf j).mp b
      exact ⟨u,m,q⟩
    · rintro ⟨u,m,rfl⟩
      obtain ⟨z,_,k⟩ := here u m
      exact ⟨z,_,k⟩
  let i : {u // u ∈ g.vs} ≃ Vertices N :=
    Equiv.ofBijective (fun u => ⟨t u.val,(used _).mpr ⟨_,u.property,rfl⟩⟩) ⟨
      fun u v k => Subtype.ext (r.inj _ u.property _ v.property (congrArg Subtype.val k)),
      fun ⟨w,k⟩ => by
        obtain ⟨u,m,q⟩ := (used w).mp k
        exact ⟨⟨u,m⟩,Subtype.ext q⟩⟩
  refine ⟨r.seq ▸ fits,fun u m v k => r.closed u m v (by simp [k]),i.trans e,?_,?_,?_⟩
  · intro u v
    exact (r.edges _ u.property _ v.property).trans
      ((layout_edge d len).symm.trans (a (i u) (i v)))
  · intro u v
    exact (r.mates _ u.property _ v.property).trans (c (i u) (i v))
  · intro u
    obtain ⟨z,j,k⟩ := here u.val u.property
    have q := (h (i u) _ _).mp k
    exact ⟨j.trans (congrArg some q.1.symm),q.2.symm⟩

end

/-! ## The result of a strategy -/

section
variable {α β : Type} {a b : Option α} {f f' : α → Option β}

/-- If a has a value then b has the same value. -/
def Below (a b : Option α) : Prop := ∀ z, a = some z → b = some z

lemma Below.refl (a : Option α) : Below a a := fun _ h => h

lemma Below.map (h : Below a b) (k : α → β) : Below (a.map k) (b.map k) := by
  intro z e
  obtain ⟨x,m,rfl⟩ := Option.map_eq_some_iff.mp e
  rw [h x m]; rfl

lemma Below.bind (h : Below a b) (k : ∀ x, Below (f x) (f' x)) :
    Below (a.bind f) (b.bind f') := by
  intro z e
  obtain ⟨x,m,n⟩ := Option.bind_eq_some_iff.mp e
  rw [h x m]; exact k x z n

lemma settle_step (n : ℕ) (g : Sheet) : Below (Sheet.settle n g) (Sheet.settle (n+1) g) := by
  induction n generalizing g with
  | zero => intro z e; cases e
  | succ n ih =>
    unfold Sheet.settle
    cases g.vs.any g.gone
    · exact .refl _
    · exact ih _

variable {σ : Strategy} {go go' : Job → Option Sheet}

lemma cutStep_below (h : ∀ a, Below (go a) (go' a)) (l : Sheet) (i : ℕ) (r : Sheet) (j : ℕ) :
    Below (cutStep σ go l i r j) (cutStep σ go' l i r j) := by
  unfold cutStep
  cases l.seq[i]? with
  | none => exact .refl _
  | some A =>
    cases A with
    | lit a s => exact .refl _
    | top | bot => exact .refl _
    | conj A B =>
      dsimp only
      cases !l.hit i || !r.hit j
      · exact h _
      · exact .refl _
    | disj A B =>
      dsimp only
      cases !l.hit i || !r.hit j
      · exact (h _).map _
      · exact .refl _

lemma fire_below (h : ∀ a, Below (go a) (go' a)) (s : List Formula) (K : List ℕ) (r : Sheet)
    (j i : ℕ) (l : Sheet) (U : List ℕ) (t : Sheet) (V : List ℕ) :
    Below (fire go s K r j i l U t V) (fire go' s K r j i l U t V) :=
  (h _).bind fun _ => (h _).map _

lemma sweepStep_below (h : ∀ a, Below (go a) (go' a)) (n : ℕ) (p : Sheet) (w : List ℕ)
    (r : Sheet) (j : ℕ) : Below (sweepStep σ n go p w r j) (sweepStep σ (n+1) go' p w r j) := by
  unfold sweepStep
  cases w.isEmpty
  swap
  · exact .refl _
  cases p.opening with
  | some q => exact (h _).map _
  | none =>
    cases σ.step p w with
    | none => exact .refl _
    | some c =>
      cases c with
      | tensor z a =>
        dsimp only
        cases splits p z a
        · exact .refl _
        · refine (h _).bind fun l => (h _).bind fun t => ?_
          cases w.contains z
          · exact settle_step n _
          · cases σ.reverse p w r j z <;> exact fire_below h _ _ _ _ _ _ _ _ _
      | mix a =>
        dsimp only
        cases p.closed a && p.vs.any (fun u => a.contains (p.root u)) &&
            p.vs.any (fun u => !a.contains (p.root u))
        · exact .refl _
        · exact (h _).bind fun l => (h _).map _

lemma run_step (n : ℕ) (a : Job) : Below (run σ n a) (run σ (n+1) a) := by
  induction n generalizing a with
  | zero => intro z e; cases e
  | succ n ih =>
    cases a with
    | cut l i r j => exact cutStep_below ih l i r j
    | sweep p w r j => exact sweepStep_below ih n p w r j

/-- A larger bound on the depth does not change the result. -/
theorem run_below {n m : ℕ} (h : n ≤ m) (a : Job) : Below (run σ n a) (run σ m a) := by
  induction h with
  | refl => exact .refl _
  | step _ ih => exact fun z e => run_step _ a z (ih z e)

end

/-- The strategy cuts the root i of x against the root j of y, and Z is its
result in LK\*W. -/
def Result (σ : Strategy) (x : Sheet) (i : ℕ) (y : Sheet) (j : ℕ) (zs : List Addr)
    (Z : Annals Γ) : Prop :=
  ∃ n z, run σ n (.cut x i y j) = some z ∧ Stores z.collapse zs Z

section
variable {σ : Strategy} {x x' y y' : Sheet} {i j : ℕ}

/-- A strategy has at most one result. -/
theorem Result.iso (h : Result σ x i y j zs Y) (k : Result σ x i y j zs Z) :
    Y.toData.Iso Z.toData := by
  obtain ⟨n,z,a,b⟩ := h
  obtain ⟨m,w,c,d⟩ := k
  have e := run_below (le_max_left n m) _ z a
  rw [run_below (le_max_right n m) _ w c] at e
  cases e
  exact b.iso d

/-- Drop any later duplicates from the premises. The strategy has the same
result in LK\*W. -/
theorem result_drops (b : σ.Blind) (h : Drops x x') (k : Drops y y') :
    Result σ x' i y' j zs Z ↔ Result σ x i y j zs Z := by
  have e (n) := weak_drops b h k n i j
  constructor
  · rintro ⟨n,z,a,c⟩
    have q := e n
    rw [a] at q
    obtain ⟨w,d,f⟩ := Option.map_eq_some_iff.mp q.symm
    exact ⟨n,w,d,f ▸ c⟩
  · rintro ⟨n,z,a,c⟩
    have q := e n
    rw [a] at q
    obtain ⟨w,d,f⟩ := Option.map_eq_some_iff.mp q
    exact ⟨n,w,d,f ▸ c⟩

/-- Every single strategy of the program has the same result in LK\*W with
and without the duplicates which the program removes. -/
theorem standard_result (copy reverse : Bool) (h : x.Proper) (k : y.Proper) :
    Result (standard copy reverse) x.collapse i y.collapse j zs Z ↔
      Result (standard copy reverse) x i y j zs Z :=
  result_drops (standard_blind copy reverse) h.collapse k.collapse

end

end PWS.LKStar.Units.Structural.Program
