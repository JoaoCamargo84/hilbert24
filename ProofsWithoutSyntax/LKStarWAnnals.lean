import ProofsWithoutSyntax.LKStarWCanon

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm

variable {ι κ : Type}

open PWS.LKStar.Graph

variable {Γ Δ : ASeq} {N M : Drawing ι} {S : Set Addr} {K J : Set ι}
  {t p q : WPT} {x y z : Addr} {A B : Formula} {r : URule} {f : t.Wire → ι}
  {g k : Graph ι} {name : ι → ℕ}

/-! Hughes's Definition 4.1 over the original addressed sequent.

By Corollary A″ we may name the hub wires by the wires of gc. These
are finite, and its entire drawing satisfies the lifting condition. -/

private lemma map_mem {α β : Type} {f : α → β} (hf : Function.Injective f)
    (s : Multiset α) (a : α) : f a ∈ s.map f ↔ a ∈ s := by
  rw [Multiset.mem_map]
  exact ⟨fun ⟨_, h, e⟩ => hf e ▸ h, fun h => ⟨a, h, rfl⟩⟩

private lemma map_ext {α β : Type} (e : α ≃ β) {s : Multiset α} {t : Multiset β}
    (ns : s.Nodup) (nt : t.Nodup) (h : ∀ a, a ∈ s ↔ e a ∈ t) :
    s.map e = t := by
  apply (Multiset.Nodup.ext (ns.map e.injective) nt).mpr
  intro y
  obtain ⟨x, rfl⟩ := e.surjective y
  exact (map_mem e.injective s x).trans (h x)


lemma skew_of_rename {j : ι → κ} (hj : Function.Injective j)
    (h : Skew A (g.rename j)) : Skew A g := by
  let φ := Prod.map j (id : Bool → Bool)
  have inj := hj.prodMap (Function.injective_id (α:=Bool))
  have record (u : Token ι) (s : Path) :
      (φ u,s) ∈ (g.rename j).vertices ↔ (u,s) ∈ g.vertices :=
    map_mem (inj.prodMap Function.injective_id) g.vertices (u,s)
  have edge (u v : Token ι) :
      (φ u,φ v) ∈ (g.rename j).edges ↔ (u,v) ∈ g.edges :=
    map_mem (inj.prodMap inj) g.edges (u,v)
  intro u a m b e
  obtain ⟨v,c,n,l,k⟩ := h ((record _ _).mpr m) b e
  obtain ⟨⟨w,s⟩,_,d⟩ := Multiset.mem_map.mp n
  have eq : φ w = v := (Prod.mk.inj d).1
  subst v
  exact ⟨w,c,(record _ _).mp n,(or_congr (edge u w) (edge w u)).mp l,k⟩

abbrev ClosedTrace (p : WPT) := Each p.concl (Ilax p) (fun _ => Skew)

theorem closed_gc (h : WGood t) : ClosedTrace (gc t) := by
  obtain ⟨j,_,e⟩ := corollaryA'' h
  intro z A g d
  apply skew_of_rename (j:=j) j.injective
  have l : CP t z = some (g.rename j) := by
    rw [e]
    exact (lax_comp (gc t) id j z).trans (by rw [show lax (gc t) id z = some g from d.2]; rfl)
  obtain ⟨k,b,c⟩ := Option.map_eq_some_iff.mp l
  have s : Slot t.concl (Ilax t) z A k := ⟨by rw [← (gc_proves h).2.1]; exact d.1,b⟩
  rw [← c]
  exact (hub_allowed t.concl (Ilax t) ∅ s).1

def source (h : WGood t) : SimpleGraph (Token t.Wire) :=
  Classical.choose (coloured_lax h)

lemma source_adj (h : WGood t) (u v : Token t.Wire) :
    (source h).Adj u v ↔ Edge (Ilax t) u v :=
  (Classical.choose_spec (coloured_lax h)).1 u v

lemma source_nice (h : WGood t) : NiceGraph (source h) (wireColour t.Wire) :=
  (Classical.choose_spec (coloured_lax h)).2

def Record (N : Drawing ι) (u : Token ι) (z : Addr) (s : Path) :=
  ∃ g, N z = some g ∧ (u,s) ∈ g.vertices

lemma Record.unique {u : Token t.Wire} {s r : Path} (h : WGood t)
    (a : Record (Ilax t) u z s) (b : Record (Ilax t) u y r) : z = y ∧ s = r := by
  obtain ⟨g,m,c⟩ := a
  obtain ⟨k,n,d⟩ := b
  have u₁ : u ∈ endsAt (Ilax t) z := by rw [endsAt_of_some m]; exact mem_support.mpr ⟨_,c⟩
  have u₂ : u ∈ endsAt (Ilax t) y := by rw [endsAt_of_some n]; exact mem_support.mpr ⟨_,d⟩
  have a := distinct_lax h.1 Function.injective_id
  have eq : z = y := by
    by_contra ne; exact (Multiset.disjoint_left.mp (a.disj _ _ ne)) u₁ u₂
  subst y
  obtain rfl := Option.some.inj (m.symm.trans n)
  have nd : g.support.Nodup := by rw [← endsAt_of_some m]; exact a.nodup _
  have nv := Multiset.Nodup.of_map Prod.fst nd
  exact ⟨rfl,congrArg Prod.snd ((Multiset.nodup_map_iff_inj_on nv).mp nd _ c _ d rfl)⟩

lemma at_graph (h : WGood t) {g : Graph t.Wire} (n : Ilax t z = some g) :
    ∃ A, At t id z A g := by
  have b : t.concl z ≠ none := by
    intro e
    have m : some g = none := n.symm.trans ((lax_none h.1).mpr e)
    contradiction
  obtain ⟨A,_,a⟩ := slot_of h.1 id b
  exact ⟨A,a.1,n⟩

lemma has_site (h : WProves t Γ) (u : Token t.Wire) :
    ∃ a : Site Γ, Record (Ilax t) u a.z a.path := by
  obtain ⟨z,m⟩ := end_exists h.1 id u.1 u.2
  change u ∈ endsAt (Ilax t) z at m
  cases n : Ilax t z with
  | none => rw [endsAt_of_none n] at m; exact (Multiset.notMem_zero _ m).elim
  | some g =>
    rw [endsAt_of_some n] at m
    obtain ⟨A,d⟩ := at_graph h.good n
    obtain ⟨s,k⟩ := mem_support.mp m
    obtain ⟨a,rfl,_⟩ := (typed_I h.good d).typed k
    exact ⟨⟨z,A,by rw [← h.2.1]; exact d.1,a⟩,g,n,k⟩

def tip (h : WProves t Γ) (u : Token t.Wire) : Site Γ := Classical.choose (has_site h u)

lemma tip_record (h : WProves t Γ) (u : Token t.Wire) :
    Record (Ilax t) u (tip h u).z (tip h u).path := Classical.choose_spec (has_site h u)

lemma tip_eq (h : WProves t Γ) {u : Token t.Wire} {a : Site Γ}
    (m : Record (Ilax t) u a.z a.path) : tip h u = a := by
  have e := Record.unique h.good (tip_record h u) m
  exact Site.unique e.1 e.2

lemma tip_label (h : WProves t Γ) (u : Token t.Wire) :
    (tip h u).label = litLabel t.atom u := by
  obtain ⟨g,n,m⟩ := tip_record h u
  obtain ⟨A,d⟩ := at_graph h.good n
  obtain ⟨a,e,c⟩ := (typed_I h.good d).typed m
  let v : Site Γ := ⟨_,A,by rw [← h.2.1]; exact d.1,a⟩
  have b : tip h u = v := Site.unique rfl e.symm
  rw [b]; exact c

variable {u v : Token t.Wire} {b : Graph t.Wire}

lemma tip_at (h : WProves t Γ) (e : At t id z A b) {a : (FG A).V}
    (m : (u,fmPath A a) ∈ b.vertices) :
    tip h u = ⟨z,A,by rw [← h.2.1]; exact e.1,a⟩ :=
  tip_eq h ⟨b,e.2,m⟩

lemma arc (h : WProves t Γ) (n : Ilax t z = some b) (e : (u,v) ∈ b.edges) :
    (tip h u).z = z ∧ Before (tip h u).path (tip h v).path ∧
      (target Γ).Adj (tip h u) (tip h v) := by
  obtain ⟨_,a⟩ := at_graph h.good n
  obtain ⟨x,y,d,w,l,m⟩ := (typed_I h.good a).edge e
  rw [tip_at h a d,tip_at h a w]
  exact ⟨rfl,l,target_here.mpr m⟩

lemma record_iff_tip (h : WProves t Γ) (n : Ilax t z = some b) (u : Token t.Wire) (s : Path) :
    (u,s) ∈ b.vertices ↔ (tip h u).z = z ∧ (tip h u).path = s := by
  refine ⟨fun m => Record.unique h.good (tip_record h u) ⟨b,n,m⟩,?_⟩
  rintro ⟨rfl,rfl⟩
  obtain ⟨g,m,w⟩ := tip_record h u
  obtain rfl := Option.some.inj (n.symm.trans m)
  exact w

lemma edge_iff_tip (h : WProves t Γ) (n : Ilax t z = some b) (u v : Token t.Wire) :
    (u,v) ∈ b.edges ↔ (source h.good).Adj u v ∧ (tip h u).z = z ∧
      Before (tip h u).path (tip h v).path := by
  rw [source_adj]
  refine ⟨fun m => ⟨⟨_,_,n,.inl m⟩,(arc h n m).1,(arc h n m).2.1⟩,?_⟩
  rintro ⟨⟨y,g,d,(m|m)⟩,a,c⟩
  · have e := (arc h d m).1.symm.trans a
    subst y
    obtain rfl := Option.some.inj (n.symm.trans d)
    exact m
  exact (c.asymm (arc h d m).2.1).elim

theorem source_skew (h : WProves t Γ) (l : ClosedTrace t) :
    IsSkewFibration (source h.good) (target Γ) (tip h) := by
  constructor
  · intro u v e
    obtain ⟨_,_,n,m|m⟩ := (source_adj h.good u v).mp e
    · exact (arc h n m).2.2
    exact (arc h n m).2.2.symm
  intro u w e
  generalize ht : tip h u = t₀ at e
  obtain ⟨z,A,c,a⟩ := t₀
  cases e with
  | @here _ _ _ _ b d =>
    obtain ⟨g,n,m⟩ := tip_record h u
    rw [ht] at n m
    have s : At t id z A g := ⟨by rw [h.2.1]; exact c,n⟩
    obtain ⟨v,y,k,j,f⟩ := l s m b d
    refine ⟨v,(source_adj _ _ _).mpr ⟨_,_,n,j⟩,?_⟩
    rw [tip_at h s k]
    exact fun a => f (target_here.mp a)

lemma source_axiom (h : WProves t Γ) (u : Token t.Wire) :
    IsAxiomatic Site.label (tip h) (colourClass (wireColour t.Wire) u) := by
  refine Or.inr ⟨(u.1,false),(u.1,true),by simp,wire_class u,?_⟩
  rw [tip_label,tip_label]
  exact ⟨t.atom u.1,.inl ⟨rfl,rfl⟩⟩

def traceProof (h : WProves t Γ) (l : ClosedTrace t) :
    PWS.CombinatorialProof (target Γ) Site.label where
  W := Token t.Wire
  C := source h.good
  colouring := wireColour t.Wire
  h := tip h
  isCograph := (source_nice h.good).1
  isColouring := (source_nice h.good).2.1
  isNice := (source_nice h.good).2.2
  isSkewFibration := source_skew h l
  axiomatic := source_axiom h

lemma WProves.gc (h : WProves t Γ) : WProves (Weak.gc t) Γ :=
  ⟨(gc_proves h.good).1,(gc_proves h.good).2.1.trans h.2.1,h.2.2⟩

/-- The combinatorial proof associated to an LK*W derivation. The vertex
map lands in the disjoint union at Γ, including its dead occurrences. -/
def toCombinatorialProof (h : WProves t Γ) :
    PWS.CombinatorialProof (target Γ) Site.label := traceProof h.gc (closed_gc h.good)

/-! Recover wire isomorphism from an arbitrary vertex isomorphism. -/


private def isNeg : Atom ℕ → Bool
  | .neg _ => true
  | _ => false

lemma tip_sign (h : WProves t Γ) (u : Token t.Wire) :
    isNeg (tip h u).label = u.2 := by
  rw [tip_label]; rcases u with ⟨_,_|_⟩ <;> rfl

/-- Fibres of the colouring give a bijection on wires. The equation over the
proposition fixes which end of each wire is which. -/
theorem wires_of_iso (hp : WProves p Γ) (hq : WProves q Γ) (φ : Token p.Wire ≃ Token q.Wire)
    (col : ∀ u v, u.1 = v.1 ↔ (φ u).1 = (φ v).1)
    (over : ∀ u, tip hq (φ u) = tip hp u) :
    ∃ e : p.Wire ≃ q.Wire, ∀ u, φ u = Prod.map e id u := by
  let f (x : p.Wire) := (φ (x, false)).1
  have repr (u : Token p.Wire) : φ u = (f u.1, u.2) := by
    refine Prod.ext ((col u (u.1, false)).mp rfl) ?_
    exact (tip_sign hq (φ u)).symm.trans
      ((congrArg (isNeg ∘ Site.label) (over u)).trans (tip_sign hp u))
  have inj : Function.Injective f := fun x y e => (col (x, false) (y, false)).mpr e
  have surj : Function.Surjective f := by
    intro y
    obtain ⟨u, h⟩ := φ.surjective (y, false)
    rw [repr] at h
    exact ⟨u.1, congrArg Prod.fst h⟩
  exact ⟨Equiv.ofBijective f ⟨inj, surj⟩, repr⟩

lemma trace_of_bijection (hp : WProves p Γ) (hq : WProves q Γ) (e : p.Wire ≃ q.Wire)
    (over : ∀ u, tip hq (Prod.map e id u) = tip hp u)
    (adj : ∀ u v, (source hp.good).Adj u v ↔
      (source hq.good).Adj (Prod.map e id u) (Prod.map e id v)) :
    Perm.CPIso (Ilax p) (Ilax q) := by
  let φ := Equiv.prodCongr e (Equiv.refl Bool)
  refine ⟨e,fun z => ?_⟩
  by_cases m : Γ z = none
  · have d : p.concl z = none := by rw [hp.2.1,m]
    have k : q.concl z = none := by rw [hq.2.1,m]
    simp [Ilax,(lax_none hp.1).mpr d,(lax_none hq.1).mpr k]
  obtain ⟨_,g,a⟩ := slot_of hp.1 id (x:=z) (by rw [hp.2.1]; exact m)
  obtain ⟨_,k,b⟩ := slot_of hq.1 id (x:=z) (by rw [hq.2.1]; exact m)
  have d : Ilax p z = some g := a.2
  have f : Ilax q z = some k := b.2
  rw [d,f,Option.map_some]
  refine congrArg some (congrArg₂ Graph.mk ?_ ?_)
  · refine map_ext (Equiv.prodCongr φ (Equiv.refl Path))
      (Multiset.Nodup.of_map Prod.fst (a.nodup hp.1 Function.injective_id))
      (Multiset.Nodup.of_map Prod.fst (b.nodup hq.1 Function.injective_id)) ?_
    rintro ⟨u,s⟩
    change (u,s) ∈ g.vertices ↔ (Prod.map e id u,s) ∈ k.vertices
    rw [record_iff_tip hp d,record_iff_tip hq f,over]
  · refine map_ext (Equiv.prodCongr φ φ) (typed_I hp.good a).simple (typed_I hq.good b).simple ?_
    rintro ⟨u,v⟩
    change (u,v) ∈ g.edges ↔ (Prod.map e id u,Prod.map e id v) ∈ k.edges
    rw [edge_iff_tip hp d,edge_iff_tip hq f,adj,over,over]

lemma bijection_of_trace (hp : WProves p Γ) (hq : WProves q Γ) (e : p.Wire ≃ q.Wire)
    (w : ∀ z, (Ilax p z).map (Graph.rename e) = Ilax q z) :
    (∀ u, tip hq (Prod.map e id u) = tip hp u) ∧
    (∀ u v, (source hp.good).Adj u v ↔
      (source hq.good).Adj (Prod.map e id u) (Prod.map e id v)) := by
  let φ := Equiv.prodCongr e (Equiv.refl Bool)
  constructor
  · intro u
    obtain ⟨g,n,m⟩ := tip_record hp u
    apply tip_eq
    refine ⟨g.rename e,by rw [← w,n]; rfl,?_⟩
    exact (map_mem (φ.injective.prodMap (Function.injective_id (α:=Path)))
      g.vertices (u,(tip hp u).path)).mpr m
  intro u v
  rw [source_adj,source_adj]
  have eq (g : Graph p.Wire) (a b : Token p.Wire) :
      g.Linked a b ↔ (g.rename e).Linked (Prod.map e id a) (Prod.map e id b) :=
    or_congr (map_mem (φ.injective.prodMap φ.injective) g.edges (a,b)).symm
      (map_mem (φ.injective.prodMap φ.injective) g.edges (b,a)).symm
  constructor
  · rintro ⟨z,g,n,m⟩
    exact ⟨z,_,(w z).symm.trans (congrArg (Option.map (Graph.rename e)) n),(eq _ _ _).mp m⟩
  rintro ⟨z,g,n,m⟩
  obtain ⟨k,b,rfl⟩ := Option.map_eq_some_iff.mp ((w z).trans n)
  exact ⟨_,_,b,(eq _ _ _).mpr m⟩

theorem traceProof_iso_iff (hp : WProves p Γ) (hq : WProves q Γ)
    (l : ClosedTrace p) (r : ClosedTrace q) :
    (traceProof hp l).toData.Iso (traceProof hq r).toData ↔
      Perm.CPIso (Ilax p) (Ilax q) := by
  constructor
  · rintro ⟨φ,adj,col,over⟩
    obtain ⟨e,m⟩ := wires_of_iso hp hq φ col over
    exact trace_of_bijection hp hq e (fun u => by rw [← m]; exact over u)
      (fun u v => by rw [← m,← m]; exact adj u v)
  rintro ⟨e,w⟩
  obtain ⟨over,adj⟩ := bijection_of_trace hp hq e w
  refine ⟨Equiv.prodCongr e (Equiv.refl Bool),adj,?_,over⟩
  exact fun _ _ => e.injective.eq_iff.symm

theorem annalsIso_iff_hubIso (hp : WProves p Γ) (hq : WProves q Γ) :
    (toCombinatorialProof hp).toData.Iso (toCombinatorialProof hq).toData ↔ HubIso p q :=
  (traceProof_iso_iff hp.gc hq.gc _ _).trans (hubIso_iff_gc hp.good hq.good).symm

/-- Local canonicity over the fixed graph of the entire conclusion. -/
theorem annalsIso_iff_excEq (hp : WProves p Γ) (hq : WProves q Γ) :
    (toCombinatorialProof hp).toData.Iso (toCombinatorialProof hq).toData ↔ ExcEq p q :=
  (annalsIso_iff_hubIso hp hq).trans (theoremB hp hq)

/-! The fixed target is a proposition in the sense required by Annals soundness. -/

lemma target_finite (h : WProves t Γ) : Finite (Site Γ) := by
  let root (a : Site Γ) : ↥(candidates t) :=
    ⟨a.z,covered (by rw [h.2.1,a.live]; simp)⟩
  let F (i : ↥(candidates t)) := (Γ i.val).getD (.lit 0 false)
  have eq (a : Site Γ) : a.A = F (root a) := by simp [F,root,a.live]
  let D := Σ i : ↥(candidates t), (FG (F i)).V
  let code (a : Site Γ) : D := ⟨root a,(eq a) ▸ a.v⟩
  let read (d : D) := fmPath (F d.1) d.2
  have read_code (a : Site Γ) : read (code a) = a.path := by
    have k (A B : Formula) (e : A = B) (v : (FG A).V) : fmPath B (e ▸ v) = fmPath A v := by
      subst B; rfl
    exact k _ _ (eq a) a.v
  have inj : Function.Injective code := by
    intro a b e
    exact Site.unique (congrArg (fun d : D => d.1.val) e)
      ((read_code a).symm.trans ((congrArg read e).trans (read_code b)))
  exact Finite.of_injective code inj

lemma target_cograph (h : WProves t Γ) : IsCograph (target Γ) := by
  refine isCograph_iff.mpr ⟨⟨tip h (firstWire t,false)⟩,?_⟩
  rintro a b c d ⟨e,f,g,n,o,k⟩
  cases e with
  | @here z A l u v w =>
    cases f with
    | @here _ _ _ _ s j =>
      cases g with
      | @here _ _ _ _ r i =>
        exact (toFm A).p4Free_toGraph u v s r
          ⟨w,j,i,fun m => n (target_here.mpr m),fun m => o (target_here.mpr m),
            fun m => k (target_here.mpr m)⟩

theorem sequent_valid (h : WProves t Γ) : GraphTrue (target Γ) Site.label := by
  let : Finite (Site Γ) := target_finite h
  exact combinatorial_soundness (target_cograph h) (toCombinatorialProof h)

end PWS.LKStar.Weak
