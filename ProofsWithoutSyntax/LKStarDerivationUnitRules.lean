import ProofsWithoutSyntax.LKStarDerivationUnitTrace

/-! # The rules on listed drawings and on figures, with units -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Derivation

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open PWS.LKStar.Units.Structural.Compound Cell
open PWS.LKStar.Units.Structural.Gentzen
open PWS.LKStar.Gentzen (Shuffle)
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)

variable {A B : Figure ℕ} {g h : Graph ℕ} {gs hs ks : List (Graph ℕ)}
  {u v w : Token ℕ} {L M : Seq} {l m : Rows}

theorem drawn_link (i : ℕ) : Drawn Figure.link [point i false,point i true] := by
  refine ⟨fun b => (i,b),fun a b h => (Prod.mk.inj h).2,fun u => ?_,fun a b => ?_,
    fun a b => iff_of_true trivial rfl,?_⟩
  · rcases u with ⟨j,b⟩
    have k : inks [point i false,point i true] (j,b) ↔ j = i := by
      cases b <;> simp [inks,support,point,eq_comm]
    rw [k]
    constructor
    · rintro rfl; exact ⟨b,rfl⟩
    · rintro ⟨a,h⟩; exact (Prod.mk.inj h).1.symm
  · refine iff_of_false id ?_
    simp [links,Linked,point]
  · rintro b ⟨n,s⟩ ⟨g,a,c⟩
    match n with
    | 0 =>
      obtain rfl := Option.some.inj a
      simp only [point,Multiset.mem_singleton,Prod.mk.injEq] at c
      obtain ⟨⟨_,rfl⟩,rfl⟩ := c
      rfl
    | 1 =>
      obtain rfl := Option.some.inj a
      simp only [point,Multiset.mem_singleton,Prod.mk.injEq] at c
      obtain ⟨⟨_,rfl⟩,rfl⟩ := c
      rfl
    | n+2 => simp at a

theorem drawn_dot (i : ℕ) : Drawn Figure.dot [point i false] := by
  refine ⟨fun _ => (i,false),fun _ _ _ => rfl,fun u => ?_,fun a b => ?_,
    fun a b => iff_of_true trivial rfl,?_⟩
  · have k : inks [point i false] u ↔ u = (i,false) := by simp [inks,support,point]
    rw [k]
    constructor
    · rintro rfl; exact ⟨(),rfl⟩
    · rintro ⟨_,rfl⟩; rfl
  · refine iff_of_false id ?_
    simp [links,Linked,point]
  · rintro b ⟨n,s⟩ ⟨g,a,c⟩
    match n with
    | 0 =>
      obtain rfl := Option.some.inj a
      simp only [point,Multiset.mem_singleton,Prod.mk.injEq] at c
      obtain ⟨_,rfl⟩ := c
      rfl
    | n+1 => simp at a

lemma act_get {α : Type} (s : Shuffle) (l : List α) {k : ℕ} {a : α}
    (h : (s.act l)[k]? = some a) :
    ∃ j, l[j]? = some a ∧ (s.rev.act (List.range l.length)).getD j 0 = k := by
  let P := (List.range l.length).zip (s.act l)
  have m : (k,a) ∈ P := by
    refine List.mem_iff_getElem?.mpr ⟨k,?_⟩
    rw [List.getElem?_zip_eq_some]
    obtain ⟨b,_⟩ := List.getElem?_eq_some_iff.mp h
    exact ⟨by rw [Shuffle.length] at b; simp [b],h⟩
  have m' : (k,a) ∈ s.rev.act P := (s.rev.perm P).mem_iff.mp m
  obtain ⟨j,e⟩ := List.mem_iff_getElem?.mp m'
  have x := congrArg (Option.map Prod.snd) e
  have y := congrArg (Option.map Prod.fst) e
  rw [← List.getElem?_map,Shuffle.map,List.map_snd_zip (by simp),Shuffle.rev_act] at x
  rw [← List.getElem?_map,Shuffle.map,List.map_fst_zip (by simp)] at y
  exact ⟨j,x,by rw [List.getD_eq_getElem?_getD,y]; rfl⟩

theorem Drawn.ex (d : Drawn A gs) (s : Shuffle) :
    Drawn (A.move (moved s gs.length)) (s.act gs) := by
  have m (g : Graph ℕ) : g ∈ gs ↔ g ∈ s.act gs := (s.perm gs).mem_iff
  refine d.change _ (fun u => ?_) (fun u v => ?_) ?_
  · exact exists_congr fun g => and_congr_left fun _ => m g
  · exact exists_congr fun g => and_congr_left fun _ => m g
  · rintro u ⟨k,t⟩ ⟨g,a,b⟩
    obtain ⟨j,x,y⟩ := act_get s gs a
    exact ⟨(j,t),⟨g,x,b⟩,Prod.ext y rfl⟩

theorem Drawn.wk (d : Drawn A gs) : Drawn (A.move (shift 1)) (Graph.empty::gs) := by
  refine d.change _ (fun u => ?_) (fun u v => ?_) ?_
  · simp
  · simp [Linked,Graph.empty]
  · rintro u ⟨_|k,t⟩ r
    · simp [Graph.empty] at r
    · exact ⟨(k,t),recs_succ.mp r,Prod.ext (Nat.add_comm 1 k) rfl⟩

lemma fork_record {b : Bool} {u : Token ℕ} {s : Path} (m : (u,s) ∈ (fork b g h).vertices) :
    (∃ t, s = false::t ∧ (u,t) ∈ g.vertices) ∨ ∃ t, s = true::t ∧ (u,t) ∈ h.vertices := by
  rcases Multiset.mem_add.mp m with m|m <;> obtain ⟨⟨v,t⟩,n,e⟩ := Multiset.mem_map.mp m <;>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  · exact .inl ⟨t,rfl,n⟩
  · exact .inr ⟨t,rfl,n⟩

theorem Drawn.par (d : Drawn A (g::h::gs)) : Drawn (A.move pair) (fork false g h::gs) := by
  refine d.change _ (fun u => ?_) (fun u v => ?_) ?_
  · simp [or_assoc]
  · simp [linked_fork,or_assoc]
  · rintro u ⟨_|k,t⟩ r
    · rcases fork_record (recs_zero.mp r) with ⟨t,rfl,m⟩|⟨t,rfl,m⟩
      · exact ⟨(0,t),recs_zero.mpr m,rfl⟩
      · exact ⟨(1,t),recs_succ.mpr (recs_zero.mpr m),rfl⟩
    · exact ⟨(k+2,t),recs_succ.mpr (recs_succ.mpr (recs_succ.mp r)),rfl⟩

theorem Drawn.ctr (d : Drawn A (g::h::gs)) : Drawn (A.move fold) (merge g h::gs) := by
  refine d.change _ (fun u => ?_) (fun u v => ?_) ?_
  · simp [or_assoc]
  · simp [linked_merge,or_assoc]
  · rintro u ⟨_|k,t⟩ r
    · rcases Multiset.mem_add.mp (recs_zero.mp r) with m|m
      · exact ⟨(0,t),recs_zero.mpr m,rfl⟩
      · exact ⟨(1,t),recs_succ.mpr (recs_zero.mpr m),rfl⟩
    · exact ⟨(k+2,t),recs_succ.mpr (recs_succ.mpr (recs_succ.mp r)),rfl⟩

/-! ## Two premises -/

def up (f : ℕ → ℕ) (u : Token ℕ) : Token ℕ := (f u.1,u.2)

lemma up_inj {f : ℕ → ℕ} (i : Function.Injective f) : Function.Injective (up f) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  obtain ⟨x,y⟩ := Prod.mk.inj h
  exact Prod.ext (i x) y

lemma up_apart (u v : Token ℕ) : up even u ≠ up odd v := fun h => by
  have := congrArg Prod.fst h
  unfold up even odd at this
  simp only at this
  omega

lemma rename_support (f : ℕ → ℕ) (g : Graph ℕ) :
    u ∈ (g.rename f).support ↔ ∃ v ∈ g.support, up f v = u := by
  have e : (g.rename f).support = g.support.map (up f) := by
    simp only [support,Graph.rename,Multiset.map_map]; rfl
  rw [e,Multiset.mem_map]

lemma rename_linked (f : ℕ → ℕ) (g : Graph ℕ) :
    (g.rename f).Linked u v ↔ ∃ a b, g.Linked a b ∧ up f a = u ∧ up f b = v := by
  have m (u v : Token ℕ) : (u,v) ∈ (g.rename f).edges ↔
      ∃ a b, (a,b) ∈ g.edges ∧ up f a = u ∧ up f b = v := by
    change (u,v) ∈ g.edges.map (Prod.map (up f) (up f)) ↔ _
    rw [Multiset.mem_map]
    constructor
    · rintro ⟨⟨a,b⟩,m,e⟩; exact ⟨a,b,m,Prod.mk.inj e⟩
    · rintro ⟨a,b,m,rfl,rfl⟩; exact ⟨(a,b),m,rfl⟩
  unfold Linked
  rw [m,m]
  constructor
  · rintro (⟨a,b,m,x,y⟩|⟨a,b,m,x,y⟩)
    · exact ⟨a,b,.inl m,x,y⟩
    · exact ⟨b,a,.inr m,y,x⟩
  · rintro ⟨a,b,m|m,x,y⟩
    · exact .inl ⟨a,b,m,x,y⟩
    · exact .inr ⟨b,a,m,y,x⟩

lemma rename_vertices (f : ℕ → ℕ) (g : Graph ℕ) {s : Path} :
    (u,s) ∈ (g.rename f).vertices ↔ ∃ v, (v,s) ∈ g.vertices ∧ up f v = u := by
  change (u,s) ∈ g.vertices.map (Prod.map (up f) id) ↔ _
  rw [Multiset.mem_map]
  constructor
  · rintro ⟨⟨a,t⟩,m,e⟩
    obtain ⟨x,y⟩ := Prod.mk.inj e
    obtain rfl : t = s := y
    exact ⟨a,m,x⟩
  · rintro ⟨a,m,rfl⟩
    exact ⟨(a,s),m,rfl⟩

def tagged (f : ℕ → ℕ) (gs : List (Graph ℕ)) := gs.map (Graph.rename f)

lemma tagged_draw (f : ℕ → ℕ) (l : Rows) :
    (tag f l).map Cell.draw = tagged f (l.map Cell.draw) := by
  rw [tag,tagged,List.map_map,List.map_map]
  exact List.map_congr_left fun x _ => rename_draw x f

@[simp] lemma tagged_cons (f : ℕ → ℕ) : tagged f (g::gs) = g.rename f :: tagged f gs := rfl
@[simp] lemma tagged_length (f : ℕ → ℕ) : (tagged f gs).length = gs.length := List.length_map _

lemma tagged_inks (f : ℕ → ℕ) : inks (tagged f gs) u ↔ ∃ v, inks gs v ∧ up f v = u := by
  constructor
  · rintro ⟨_,m,k⟩
    obtain ⟨g,n,rfl⟩ := List.mem_map.mp m
    obtain ⟨v,a,b⟩ := (rename_support f g).mp k
    exact ⟨v,⟨g,n,a⟩,b⟩
  · rintro ⟨v,⟨g,m,a⟩,b⟩
    exact ⟨_,List.mem_map_of_mem m,(rename_support f g).mpr ⟨v,a,b⟩⟩

lemma tagged_links (f : ℕ → ℕ) :
    links (tagged f gs) u v ↔ ∃ a b, links gs a b ∧ up f a = u ∧ up f b = v := by
  constructor
  · rintro ⟨_,m,k⟩
    obtain ⟨g,n,rfl⟩ := List.mem_map.mp m
    obtain ⟨a,b,k,x,y⟩ := (rename_linked f g).mp k
    exact ⟨a,b,⟨g,n,k⟩,x,y⟩
  · rintro ⟨a,b,⟨g,m,k⟩,x,y⟩
    exact ⟨_,List.mem_map_of_mem m,(rename_linked f g).mpr ⟨a,b,k,x,y⟩⟩

lemma tagged_recs (f : ℕ → ℕ) {s : ℕ × Path} :
    recs (tagged f gs) u s ↔ ∃ v, recs gs v s ∧ up f v = u := by
  constructor
  · rintro ⟨_,m,k⟩
    obtain ⟨g,n,rfl⟩ := Option.map_eq_some_iff.mp ((List.getElem?_map ..).symm.trans m)
    obtain ⟨v,a,b⟩ := (rename_vertices f g).mp k
    exact ⟨v,⟨g,n,a⟩,b⟩
  · rintro ⟨v,⟨g,m,a⟩,b⟩
    exact ⟨_,by rw [tagged,List.getElem?_map,m]; rfl,(rename_vertices f g).mpr ⟨v,a,b⟩⟩

/-- One lemma for the two rules with two premises. -/
theorem Drawn.glue (d : Drawn A gs) (d' : Drawn B hs) (P : ℕ → Prop) (k j : ℕ × Path → ℕ × Path)
    (i : ∀ u, inks ks u ↔ (∃ v, inks gs v ∧ up even v = u) ∨ ∃ v, inks hs v ∧ up odd v = u)
    (ll : ∀ u v, links ks (up even u) (up even v) ↔ links gs u v)
    (rr : ∀ u v, links ks (up odd u) (up odd v) ↔ links hs u v)
    (lr : ∀ u v s t, recs gs u s → recs hs v t →
      (links ks (up even u) (up odd v) ↔ P (k s).1 ∧ P (j t).1))
    (rl : ∀ u v s t, recs gs u s → recs hs v t →
      (links ks (up odd v) (up even u) ↔ P (k s).1 ∧ P (j t).1))
    (r : ∀ u s, recs ks (up even u) s → ∃ t, recs gs u t ∧ k t = s)
    (r' : ∀ u s, recs ks (up odd u) s → ∃ t, recs hs u t ∧ j t = s) :
    Drawn ((A.move k).glue P (B.move j)) ks := by
  obtain ⟨F,d⟩ := d
  obtain ⟨G,d'⟩ := d'
  refine ⟨Sum.elim (fun a => up even (F a)) (fun a => up odd (G a)),?_,?_,?_,?_,?_⟩
  · rintro (u|u) (v|v) h
    · exact congrArg Sum.inl (d.inj (up_inj inj_even h))
    · exact (up_apart _ _ h).elim
    · exact (up_apart _ _ (Eq.symm h)).elim
    · exact congrArg Sum.inr (d'.inj (up_inj inj_odd h))
  · intro u
    rw [i]
    constructor
    · rintro (⟨v,m,rfl⟩|⟨v,m,rfl⟩)
      · obtain ⟨a,rfl⟩ := (d.range v).mp m; exact ⟨.inl a,rfl⟩
      · obtain ⟨a,rfl⟩ := (d'.range v).mp m; exact ⟨.inr a,rfl⟩
    · rintro ⟨a|a,rfl⟩
      · exact .inl ⟨_,(d.range _).mpr ⟨a,rfl⟩,rfl⟩
      · exact .inr ⟨_,(d'.range _).mpr ⟨a,rfl⟩,rfl⟩
  · rintro (u|u) (v|v)
    · exact (d.adj u v).trans (ll _ _).symm
    · exact (lr _ _ _ _ (d.here u) (d'.here v)).symm
    · exact (rl _ _ _ _ (d.here v) (d'.here u)).symm
    · exact (d'.adj u v).trans (rr _ _).symm
  · rintro (u|u) (v|v)
    · exact (d.same u v).trans inj_even.eq_iff.symm
    · refine iff_of_false id fun h => ?_
      have h : even (F u).1 = odd (G v).1 := h
      unfold even odd at h; omega
    · refine iff_of_false id fun h => ?_
      have h : odd (G u).1 = even (F v).1 := h
      unfold even odd at h; omega
    · exact (d'.same u v).trans inj_odd.eq_iff.symm
  · rintro (u|u) s m
    · obtain ⟨t,n,x⟩ := r _ _ m
      exact (congrArg k (d.spot u t n)).trans x
    · obtain ⟨t,n,x⟩ := r' _ _ m
      exact (congrArg j (d'.spot u t n)).trans x

lemma recs_app {s : ℕ × Path} : recs (gs ++ hs) u s ↔
    recs gs u s ∨ ∃ k, s.1 = gs.length + k ∧ recs hs u (k,s.2) := by
  constructor
  · rintro ⟨g,m,k⟩
    rcases Nat.lt_or_ge s.1 gs.length with l|l
    · rw [List.getElem?_append_left l] at m
      exact .inl ⟨g,m,k⟩
    · rw [List.getElem?_append_right l] at m
      exact .inr ⟨s.1 - gs.length,by omega,g,m,k⟩
  · rintro (⟨g,m,k⟩|⟨j,e,g,m,k⟩)
    · obtain ⟨l,_⟩ := List.getElem?_eq_some_iff.mp m
      exact ⟨g,by rw [List.getElem?_append_left l]; exact m,k⟩
    · refine ⟨g,?_,k⟩
      rw [e,List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left]
      exact m

lemma other_links : ¬ links (tagged odd hs) (up even u) v ∧ ¬ links (tagged odd hs) v (up even u) ∧
    ¬ links (tagged even hs) (up odd u) v ∧ ¬ links (tagged even hs) v (up odd u) := by
  simp only [tagged_links,not_exists,not_and]
  exact ⟨fun _ _ _ h => ((up_apart _ _) h.symm).elim,fun _ _ _ _ h => (up_apart _ _) h.symm,
    fun _ _ _ h => ((up_apart _ _) h).elim,fun _ _ _ _ h => (up_apart _ _) h⟩

lemma same_links {f : ℕ → ℕ} (i : Function.Injective f) :
    links (tagged f gs) (up f u) (up f v) ↔ links gs u v := by
  rw [tagged_links]
  constructor
  · rintro ⟨a,b,m,x,y⟩; rwa [← up_inj i x,← up_inj i y]
  · intro m; exact ⟨u,v,m,rfl,rfl⟩

lemma same_recs {f : ℕ → ℕ} (i : Function.Injective f) {s : ℕ × Path} :
    recs (tagged f gs) (up f u) s ↔ recs gs u s := by
  rw [tagged_recs]
  constructor
  · rintro ⟨a,m,x⟩; rwa [← up_inj i x]
  · intro m; exact ⟨u,m,rfl⟩

lemma other_recs {s : ℕ × Path} : ¬ recs (tagged odd hs) (up even u) s ∧
    ¬ recs (tagged even hs) (up odd u) s := by
  simp only [tagged_recs,not_exists,not_and]
  exact ⟨fun _ _ h => (up_apart _ _) h.symm,fun _ _ h => (up_apart _ _) h⟩

theorem Drawn.mix (d : Drawn A gs) (d' : Drawn B hs) :
    Drawn (A.mix gs.length B) (tagged even gs ++ tagged odd hs) := by
  refine d.glue d' _ id _ (fun u => ?_) (fun u v => ?_) (fun u v => ?_) (fun u v s t _ _ => ?_)
    (fun u v s t _ _ => ?_) (fun u s m => ?_) (fun u s m => ?_)
  · rw [inks_app,tagged_inks,tagged_inks]
  · rw [links_app,same_links inj_even]
    exact or_iff_left other_links.1
  · rw [links_app,same_links inj_odd]
    exact or_iff_right other_links.2.2.1
  · rw [links_app]
    exact iff_of_false (fun h => h.elim other_links.2.2.2 other_links.1) fun h => h.1
  · rw [links_app]
    exact iff_of_false (fun h => h.elim other_links.2.2.1 other_links.2.1) fun h => h.1
  · rcases recs_app.mp m with m|⟨_,_,m⟩
    · exact ⟨s,(same_recs inj_even).mp m,rfl⟩
    · exact (other_recs.1 m).elim
  · rcases recs_app.mp m with m|⟨k,e,m⟩
    · exact (other_recs.2 m).elim
    · refine ⟨(k,s.2),(same_recs inj_odd).mp m,Prod.ext ?_ rfl⟩
      rw [e,tagged_length]; rfl

/-- The fused drawing before any deletion. -/
def fused (g h : Graph ℕ) (gs hs : List (Graph ℕ)) : List (Graph ℕ) :=
  fork true (g.rename even) (h.rename odd) :: (tagged even gs ++ tagged odd hs)

lemma tagged_one (f : ℕ → ℕ) : tagged f [g] = [g.rename f] := rfl

lemma fused_links : links (fused g h gs hs) u v ↔
    links (tagged even (g::gs)) u v ∨ links (tagged odd (h::hs)) u v ∨
    (u ∈ (g.rename even).support ∧ v ∈ (h.rename odd).support) ∨
    (v ∈ (g.rename even).support ∧ u ∈ (h.rename odd).support) := by
  rw [fused,links_cons,links_app,linked_fork,tagged_cons,tagged_cons,links_cons,links_cons]
  simp only [true_and]
  tauto

lemma port_iff {s : ℕ × Path} (one : ∀ s t, recs (g::gs) u s → recs (g::gs) u t → s = t)
    (m : recs (g::gs) u s) : u ∈ g.support ↔ s.1 = 0 := by
  constructor
  · intro h
    obtain ⟨t,h⟩ := mem_support.mp h
    rw [← one (0,t) s (recs_zero.mpr h) m]
  · intro h
    obtain ⟨n,t⟩ := s
    obtain rfl : n = 0 := h
    exact mem_support.mpr ⟨t,recs_zero.mp m⟩

lemma enter_zero (b : Bool) (n : ℕ) (s : ℕ × Path) : (enter b n s).1 = 0 ↔ s.1 = 0 := by
  obtain ⟨_|k,t⟩ := s
  · simp [enter]
  · simp [enter]

theorem Drawn.fuse (d : Drawn A (g::gs)) (d' : Drawn B (h::hs)) :
    Drawn (A.fuse gs.length B) (fused g h gs hs) := by
  have one {A : Figure ℕ} {gs : List (Graph ℕ)} (d : Drawn A gs) (u : Token ℕ) (s t : ℕ × Path)
      (m : recs gs u s) (n : recs gs u t) : s = t := by
    obtain ⟨F,d⟩ := d
    obtain ⟨a,rfl⟩ := (d.range u).mp (recs_ink.mpr ⟨s,m⟩)
    exact (d.spot a s m).symm.trans (d.spot a t n)
  have even_in (u : Token ℕ) (g : Graph ℕ) : up even u ∈ (g.rename even).support ↔ u ∈ g.support := by
    rw [rename_support]
    exact ⟨fun ⟨_,m,e⟩ => up_inj inj_even e ▸ m,fun m => ⟨u,m,rfl⟩⟩
  have odd_in (u : Token ℕ) (g : Graph ℕ) : up odd u ∈ (g.rename odd).support ↔ u ∈ g.support := by
    rw [rename_support]
    exact ⟨fun ⟨_,m,e⟩ => up_inj inj_odd e ▸ m,fun m => ⟨u,m,rfl⟩⟩
  have not_even (u : Token ℕ) (g : Graph ℕ) : ¬ up odd u ∈ (g.rename even).support := by
    rw [rename_support]; exact fun ⟨_,_,e⟩ => up_apart _ _ e
  have not_odd (u : Token ℕ) (g : Graph ℕ) : ¬ up even u ∈ (g.rename odd).support := by
    rw [rename_support]; exact fun ⟨_,_,e⟩ => up_apart _ _ e.symm
  refine d.glue d' _ _ _ (fun u => ?_) (fun u v => ?_) (fun u v => ?_) (fun u v s t m n => ?_)
    (fun u v s t m n => ?_) (fun u s m => ?_) (fun u s m => ?_)
  · rw [← tagged_inks,← tagged_inks,fused,inks_cons,inks_app,support_fork,Multiset.mem_add,
      tagged_cons,tagged_cons,inks_cons,inks_cons]
    tauto
  · rw [fused_links,same_links inj_even]
    simp only [other_links.1,not_odd,and_false,or_false]
  · rw [fused_links,same_links inj_odd]
    simp only [other_links.2.2.1,not_even,false_and,or_false,false_or]
  · rw [fused_links,even_in,odd_in,enter_zero,enter_zero,port_iff (one d u) m,
      port_iff (one d' v) n]
    simp only [other_links.1,other_links.2.2.2,not_odd,and_false,or_false,false_or]
  · rw [fused_links,even_in,odd_in,enter_zero,enter_zero,port_iff (one d u) m,
      port_iff (one d' v) n]
    simp only [other_links.2.2.1,other_links.2.1,not_even,false_and,false_or]
  · obtain ⟨_|k,t⟩ := s
    · rcases fork_record (recs_zero.mp m) with ⟨t,rfl,o⟩|⟨t,rfl,o⟩
      · obtain ⟨v,o',e⟩ := (rename_vertices _ _).mp o
        obtain rfl := up_inj inj_even e
        exact ⟨(0,t),recs_zero.mpr o',rfl⟩
      · obtain ⟨v,_,e⟩ := (rename_vertices _ _).mp o
        exact (up_apart _ _ e.symm).elim
    · rcases recs_app.mp (recs_succ.mp m) with m|⟨_,_,m⟩
      · exact ⟨(k+1,t),recs_succ.mpr ((same_recs inj_even).mp m),Prod.ext (by
          change 0 + k + 1 = k + 1; omega) rfl⟩
      · exact (other_recs.1 m).elim
  · obtain ⟨_|k,t⟩ := s
    · rcases fork_record (recs_zero.mp m) with ⟨t,rfl,o⟩|⟨t,rfl,o⟩
      · obtain ⟨v,_,e⟩ := (rename_vertices _ _).mp o
        exact (up_apart _ _ e).elim
      · obtain ⟨v,o',e⟩ := (rename_vertices _ _).mp o
        obtain rfl := up_inj inj_odd e
        exact ⟨(0,t),recs_zero.mpr o',rfl⟩
    · rcases recs_app.mp (recs_succ.mp m) with m|⟨j,e,m⟩
      · exact (other_recs.2 m).elim
      · refine ⟨(j+1,t),recs_succ.mpr ((same_recs inj_odd).mp m),Prod.ext ?_ rfl⟩
        change k = (tagged even gs).length + j at e
        rw [tagged_length] at e
        change gs.length + j + 1 = k + 1
        rw [e]

end PWS.LKStar.Units.Structural.Derivation
