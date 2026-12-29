import ProofsWithoutSyntax.LKStarG13NetState

/-!
# G13 I4: McKinley's criterion with ⊤

A switching chooses a successor of every expansion and every disjunction. In the graph of a switching
the two ends of a link are joined. The wire of a ⊤ is a leaf without a partner. A net is AC-correct if
every such graph is acyclic.

`correct_iff`: this is the correctness of the nets of `State.Good`.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.G13.Net

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units PWS.LKStar.Units.Formula
open PWS.LKStar.Units.Structural.Perm (Val)
open PWS.LKStar.Units.Structural.Wide (bag Paired NoMatching)
open PWS.LKStar.McKinley (Node Arc IsLeaf Occurs Switching switchGraph ACCorrect Place)

variable {ι : Type} {name : ι → Option ℕ} {l : List (Val ι)}

/-- **McKinley's criterion for nets with constants.** The trees are read with ⊤ as a literal, so the
wire of a ⊤ is a leaf, and no edge joins it to another leaf. -/
def Correct (l : List (Val ι)) : Prop := ACCorrect (l.map wearV)

/-! ## The spare root in the graph of a switching -/

section Spare
variable {L : List (LKStar.Perm.Val ι)} {E : Multiset ι} {m n : Node ι} {u : Token ι}

/-- The list with the spare root. -/
def more (L : List (LKStar.Perm.Val ι)) (E : Multiset ι) : List (LKStar.Perm.Val ι) :=
  L ++ LKStar.Compound.live [spare E]

def hub (E : Multiset ι) : Node ι := ⟨[],false,E.map (·,true)⟩
def tip (x : ι) : Node ι := ⟨[],true,{(x,true)}⟩

lemma spare_mem {v : LKStar.Perm.Val ι} (h : v ∈ LKStar.Compound.live [spare E]) :
    ∃ e : E ≠ 0, v = ⟨.lit 0 true,(⟨E,e⟩ : Expansion ι)⟩ := by
  unfold spare at h
  split_ifs at h with e
  · exact ⟨e,List.mem_singleton.mp h⟩
  · cases h

lemma occurs_more {x : Place ι} (h : Occurs (more L E) x) : Occurs L x ∨
    ∃ e : E ≠ 0, x = ⟨.lit 0 true,[],(⟨E,e⟩ : Expansion ι)⟩ := by
  induction h with
  | root h =>
    rcases List.mem_append.mp h with h|h
    · exact .inl (.root h)
    · obtain ⟨e,rfl⟩ := spare_mem h
      exact .inr ⟨e,rfl⟩
  | under _ q ih =>
    rcases ih with ih|⟨e,rfl⟩
    · exact .inl (.under ih q)
    · exact (q.step.2.2.2.2.2 _ _ rfl).elim

lemma occurs_less {x : Place ι} (h : Occurs L x) : Occurs (more L E) x := by
  induction h with
  | root h => exact .root (List.mem_append_left _ h)
  | under _ q ih => exact .under ih q

lemma arc_less (h : Arc L m n) : Arc (more L E) m n := by
  cases h with
  | witness h w => exact .witness (occurs_less h) w
  | under h q => exact .under (occurs_less h) q

lemma arc_more (h : Arc (more L E) m n) : Arc L m n ∨ m = hub E ∧ ∃ x ∈ E, n = tip x := by
  cases h with
  | witness h w =>
    rcases occurs_more h with h|⟨e,rfl⟩
    · exact .inl (.witness h w)
    · cases w with
      | wire h =>
        refine .inr ⟨?_,_,h,rfl⟩
        exact congrArg (Node.mk [] false) (McKinley.supp_lit (a:=0) (s:=true) (⟨E,e⟩ : Expansion ι))
  | under h q =>
    rcases occurs_more h with h|⟨e,rfl⟩
    · exact .inl (.under h q)
    · exact (q.step.2.2.2.2.2 _ _ rfl).elim

lemma leaf_less (h : IsLeaf L u n) : IsLeaf (more L E) u n := by
  obtain ⟨a,s,p,t,h,r⟩ := h
  exact ⟨a,s,p,t,occurs_less h,r⟩

lemma leaf_more (h : IsLeaf (more L E) u n) : IsLeaf L u n ∨ ∃ x ∈ E, u = (x,true) ∧ n = tip x := by
  obtain ⟨a,s,p,t,h,m,rfl,rfl⟩ := h
  rcases occurs_more h with h|⟨e,h⟩
  · exact .inl ⟨a,_,p,t,h,m,rfl,rfl⟩
  · obtain ⟨x,b⟩ := u
    cases h
    exact .inr ⟨x,m,rfl,rfl⟩

lemma hub_arc {x : ι} (h : x ∈ E) : Arc (more L E) (hub E) (tip x) := by
  have e : E ≠ 0 := fun z => by rw [z] at h; exact Multiset.notMem_zero _ h
  have o : Occurs (more L E) ⟨.lit 0 true,[],(⟨E,e⟩ : Expansion ι)⟩ := by
    refine .root (v:=⟨.lit 0 true,(⟨E,e⟩ : Expansion ι)⟩) (List.mem_append_right _ ?_)
    unfold spare
    rw [dite_eq_left e]
    exact List.mem_singleton_self _
  have w := Arc.witness o (.wire (x:=x) h)
  have : Place.node ⟨.lit 0 true,[],(⟨E,e⟩ : Expansion ι)⟩ = hub E :=
    congrArg (Node.mk [] false) (McKinley.supp_lit (a:=0) (s:=true) (⟨E,e⟩ : Expansion ι))
  rw [this] at w
  exact w

lemma bag_more : LKStar.Image.bag (more L E) = LKStar.Image.bag L + E.map (·,true) := by
  rw [more,LKStar.Image.bag_append,bag_spare]

variable (d : (LKStar.Image.bag (more L E)).Nodup)
include d

lemma apart_spare {x : ι} (h : x ∈ E) : (x,true) ∉ LKStar.Image.bag L := by
  rw [bag_more] at d
  exact fun k => Multiset.disjoint_left.mp (Multiset.nodup_add.mp d).2.2 k (Multiset.mem_map_of_mem _ h)

lemma hub_off (h : Arc L m n) : m ≠ hub E ∧ ∀ x ∈ E, m ≠ tip x ∧ n ≠ tip x := by
  obtain ⟨a,b,u,hu⟩ := h.le
  refine ⟨?_,fun x hx => ⟨?_,?_⟩⟩
  · rintro rfl
    obtain ⟨x,k,rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_le a hu)
    exact apart_spare d k (Multiset.mem_of_le b (Multiset.mem_of_le a hu))
  · rintro rfl
    exact apart_spare d hx (Multiset.mem_of_le b (Multiset.mem_singleton_self _))
  · rintro rfl
    exact apart_spare d hx (Multiset.mem_of_le (a.trans b) (Multiset.mem_singleton_self _))

lemma leaf_off (h : IsLeaf L u n) : ∀ x ∈ E, n ≠ tip x := by
  rintro x hx rfl
  have := h.toks
  obtain rfl : (x,true) = u := Multiset.singleton_inj.mp this
  exact apart_spare d hx h.mem

lemma tip_leaf {x : ι} (h : x ∈ E) (k : IsLeaf (more L E) u (tip x)) : u = (x,true) := by
  rcases leaf_more k with k|⟨y,-,rfl,e⟩
  · exact (leaf_off d k x h rfl).elim
  · have := congrArg Node.toks e
    exact (Multiset.singleton_inj.mp this).symm

variable {σ : Node ι → Node ι}

omit d in
/-- The hub has at most one neighbour. -/
lemma hub_near (h : (switchGraph (more L E) σ).Adj (hub E) n) : n = σ (hub E) := by
  rcases h with ⟨-,h⟩|⟨h,-⟩|⟨u,h,-⟩
  · exact h.resolve_left (by simp [hub])
  · have := h.deep
    simp [Node.depth,hub] at this
  · obtain ⟨_,_,_,_,_,_,_,e⟩ := h
    cases congrArg Node.wit e

/-- A tip has at most one neighbour apart from the hub. -/
lemma tip_near {x : ι} (hx : x ∈ E) (h : (switchGraph (more L E) σ).Adj (tip x) n) :
    n = hub E ∨ IsLeaf (more L E) (x,false) n := by
  rcases h with ⟨h,-⟩|⟨h,-⟩|⟨u,h,k⟩
  · rcases arc_more h with h|⟨e,-⟩
    · exact (((hub_off d h).2 x hx).1 rfl).elim
    · cases congrArg Node.wit e
  · rcases arc_more h with h|⟨e,-⟩
    · exact (((hub_off d h).2 x hx).2 rfl).elim
    · exact .inl e
  · obtain rfl := tip_leaf d hx h
    exact .inr k

/-- A cycle does not meet the spare root. -/
lemma closed_less {T : Set (Node ι)} (c : McKinley.Shape.Closed (switchGraph (more L E) σ) T) :
    McKinley.Shape.Closed (switchGraph L σ) T := by
  have h₁ : hub E ∉ T := by
    intro m
    obtain ⟨a,-,b,-,ne,p,q⟩ := c _ m
    exact ne ((hub_near p).trans (hub_near q).symm)
  have h₂ : ∀ x ∈ E, tip x ∉ T := by
    intro x hx m
    obtain ⟨a,ha,b,hb,ne,p,q⟩ := c _ m
    have p := (tip_near d hx p).resolve_left fun e => h₁ (e ▸ ha)
    have q := (tip_near d hx q).resolve_left fun e => h₁ (e ▸ hb)
    exact ne (p.unique d q)
  have old {m n} (hm : m ∈ T) (hn : n ∈ T) (h : (switchGraph (more L E) σ).Adj m n) :
      (switchGraph L σ).Adj m n := by
    have arc {m n} (hm : m ∈ T) (h : Arc (more L E) m n) : Arc L m n :=
      (arc_more h).resolve_right fun ⟨e,_⟩ => h₁ (e ▸ hm)
    have leaf {u n} (hn : n ∈ T) (h : IsLeaf (more L E) u n) : IsLeaf L u n :=
      (leaf_more h).resolve_right fun ⟨x,hx,_,e⟩ => h₂ x hx (e ▸ hn)
    rcases h with ⟨h,k⟩|⟨h,k⟩|⟨u,h,k⟩
    · exact .inl ⟨arc hm h,k⟩
    · exact .inr (.inl ⟨arc hn h,k⟩)
    · exact .inr (.inr ⟨u,leaf hm h,leaf hn k⟩)
  intro n m
  obtain ⟨a,ha,b,hb,ne,p,q⟩ := c n m
  exact ⟨a,ha,b,hb,ne,old m ha p,old m hb q⟩

/-- The spare root does not change the criterion. -/
theorem correct_more : ACCorrect L ↔ ACCorrect (more L E) := by
  constructor
  · intro h σ s
    have s' : Switching L σ := by
      intro m n w a
      have k := s w (arc_less a)
      exact (arc_more k).resolve_right fun ⟨e,_⟩ => (hub_off d a).1 e
    intro v p c
    refine McKinley.Shape.cyclic (List.finite_toSet p.support) ⟨v,p.start_mem_support⟩ ?_ (h σ s')
    exact closed_less d (McKinley.Shape.closed_of_cycle c)
  · intro h σ s
    by_cases e : E = 0
    · have : more L E = L := by
        rw [more,spare,dite_eq_right (not_not.mpr e)]
        exact List.append_nil L
      rw [this] at h
      exact h σ s
    obtain ⟨x,hx⟩ := Multiset.exists_mem_of_ne_zero e
    let τ : Node ι → Node ι := fun m => if m = hub E then tip x else σ m
    have t : Switching (more L E) τ := by
      intro m n w a
      by_cases q : m = hub E
      · subst q
        have : τ (hub E) = tip x := ite_eq_left rfl
        rw [this]
        exact hub_arc hx
      · have : τ m = σ m := ite_eq_right q
        rw [this]
        exact arc_less (s w ((arc_more a).resolve_right fun k => q k.1))
    refine (h τ t).anti fun m n a => ?_
    have same {m n} (a : Arc L m n) : τ m = σ m := ite_eq_right (hub_off d a).1
    rcases a with ⟨a,k⟩|⟨a,k⟩|⟨u,a,k⟩
    · exact .inl ⟨arc_less a,by rwa [same a]⟩
    · exact .inr (.inl ⟨arc_less a,by rwa [same a]⟩)
    · exact .inr (.inr ⟨u,leaf_less a,leaf_less k⟩)

end Spare

/-! ## The criterion and the condition on links -/

/-- The two ends of the ⊤-wires make the list without constants paired and free of repetitions. -/
lemma full_lists (d : (bag l).Nodup) (h : ∀ v ∈ l, Named name v.1 v.2) (p : Paired name l) :
    (LKStar.Image.bag (full l)).Nodup ∧ LKStar.Image.Paired (full l) := by
  constructor
  · rw [bag_full]
    refine Multiset.nodup_add.mpr ⟨d,?_,?_⟩
    · have := filter_crown h ▸ d.filter _
      have := (Multiset.nodup_map_iff_of_injective (fun a b h => (Prod.mk.inj h).1)).mp this
      exact (Multiset.nodup_map_iff_of_injective (fun a b h => (Prod.mk.inj h).1)).mpr this
    · refine Multiset.disjoint_left.mpr fun {u} m k => ?_
      obtain ⟨x,q,rfl⟩ := Multiset.mem_map.mp k
      cases (none_crown h m (crown_none h q)).1
  · intro u m
    rw [bag_full] at m ⊢
    rcases Multiset.mem_add.mp m with m|m
    · cases e : name u.1 with
      | none =>
        obtain ⟨a,b⟩ := none_crown h m e
        refine Multiset.mem_add.mpr (.inr (Multiset.mem_map.mpr ⟨u.1,b,?_⟩))
        exact Prod.ext rfl (by simp [Ports.flip,a])
      | some a => exact Multiset.mem_add.mpr (.inl (p u m (by rw [e]; rfl)))
    · obtain ⟨x,k,rfl⟩ := Multiset.mem_map.mp m
      exact Multiset.mem_add.mpr (.inl (crown_mem k))

/-- **McKinley's criterion is the correctness used here**, also with ⊤. -/
theorem correct_iff (d : (bag l).Nodup) (h : ∀ v ∈ l, Named name v.1 v.2) (p : Paired name l) :
    Correct l ↔ NoMatching l := by
  obtain ⟨d',p'⟩ := full_lists d h p
  refine (correct_more (E:=crown l) d').trans ((McKinley.correct_iff_nice d' p').trans ?_)
  unfold LKStar.Image.NoMatching
  have (u v : Token ι) : LKStar.Image.Link (more (l.map wearV) (crown l)) u v ↔ Wide.Link l u v :=
    link_full
  refine forall₃_congr fun U _ _ => not_congr (forall₂_congr fun u _ => ?_)
  exact existsUnique_congr fun v => and_congr_right fun _ => this u v

/-- A net is good exactly if its cuts fit, its wires are named and paired, and it is AC-correct. -/
theorem good_iff {N : State ι} : N.Good ↔ (∀ c ∈ N.cuts, c.Fits) ∧ N.vals ≠ [] ∧ (bag N.vals).Nodup ∧
    (∃ name, (∀ v ∈ N.vals, Named name v.1 v.2) ∧ Paired name N.vals) ∧ Correct N.vals := by
  constructor
  · rintro ⟨a,⟨name,r⟩,b⟩
    have nm : ∀ v ∈ N.vals, Named name v.1 v.2 := fun v m => (labelled_iff v.1 v.2).mp (r.labels v m)
    exact ⟨a,b,r.distinct,⟨name,nm,r.paired⟩,(correct_iff r.distinct nm r.paired).mpr r.nice⟩
  · rintro ⟨a,b,d,⟨name,nm,p⟩,c⟩
    refine State.good_dress.mp ⟨fun c m => ?_,⟨code name,?_⟩,?_⟩
    · obtain ⟨c,k,rfl⟩ := List.mem_map.mp m
      exact c.wear_fits.mpr (a c k)
    · obtain ⟨d',p'⟩ := full_lists d nm p
      rw [State.dress_vals]
      refine McKinley.raw_of d' (named_full nm) p' ?_
      have := (correct_iff d nm p).mp c
      unfold LKStar.Image.NoMatching
      simp only [link_full]
      exact this
    · rw [State.dress_vals]
      exact fun e => b (full_nil.mp e)

end PWS.LKStar.Units.Structural.G13.Net
