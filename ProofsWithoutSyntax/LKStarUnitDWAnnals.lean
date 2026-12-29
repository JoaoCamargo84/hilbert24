import ProofsWithoutSyntax.LKStarUnitDWCanon
import ProofsWithoutSyntax.LKStarUnitImageStrong
import ProofsWithoutSyntax.LKStarUnitAnnals

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Weak

-- Contraction of constants is a local choice of calculus.
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [pol : Policy]

open PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm

variable {ι κ : Type}

open PWS.LKStar.Graph

variable {Γ Δ : ASeq} {N M : Drawing ι} {S : Set Addr} {K J : Set ι}
  {t p q : WPT} {x y z : Addr} {A B : Formula} {r : URule} {f : t.Wire → ι}
  {g k : Graph ι} {name : ι → Option ℕ}

/-! Hughes's Definition 4.1 over the original addressed sequent.

By Corollary A″ we may name the hub wires by the wires of gc. These
are finite, and its entire drawing satisfies the lifting condition. -/


open PWS.LKStar.Units.Image (Site target target_here)
abbrev Vertex (p : WPT) := Units.Ends p.atom

def Live (name : ι → Option ℕ) (g : Graph ι) :=
  ∀ ⦃u⦄, u ∈ g.support → hasEnd (name u.1) u.2 = true
lemma live_empty : Live name empty := by simp [Live]
lemma live_point (name : ι → Option ℕ) (i : ι) (b : Bool) (e : hasEnd (name i) b) :
    Live name (point i b) := by
  intro u m
  have a : u = (i,b) := by simpa [support,point] using m
  subst u; exact e
lemma live_merge (a : Live name g) (b : Live name k) : Live name (merge g k) := by
  intro u h
  rw [support_merge] at h
  exact (Multiset.mem_add.mp h).elim (fun d => a d) (fun d => b d)
lemma live_fork (i : Bool) (a : Live name g) (b : Live name k) : Live name (fork i g k) := by
  intro u h
  rw [support_fork] at h
  exact (Multiset.mem_add.mp h).elim (fun d => a d) (fun d => b d)

theorem live_lax (h : WGood t) (hn : ∀ w, name (f w) = t.atom w) :
    Each t.concl (lax t f) (fun _ _ => Live name) := by
  induction t with
  | one p =>
    intro z A g e
    simp only [Slot,lax,WPT.concl,oneOp] at e
    split_ifs at e <;> simp at e
    obtain ⟨rfl,rfl⟩ := e
    exact live_point name _ false (by simp [hasEnd])
  | ax p q a =>
    intro z A g e
    simp only [Slot,lax,WPT.concl,axOp] at e
    split_ifs at e <;> try simp only [Option.some.injEq] at e
    · obtain ⟨rfl,rfl⟩ := e; exact live_point name _ _ (by rw [hn ()]; simp [WPT.atom,hasEnd])
    · obtain ⟨rfl,rfl⟩ := e; exact live_point name _ _ (by rw [hn ()]; simp [WPT.atom,hasEnd])
    · simp at e
  | wk x A t ih =>
    intro z B g e
    rcases (wk_slot h).mp e with ⟨_,rfl,rfl⟩ | e
    · exact live_empty
    exact ih h.wk hn e
  | mix p q ip iq =>
    intro z A g e
    rcases (mix_slot h).mp e with a | b
    · exact ip h.mix.1 (fun w => hn (.inl w)) a
    · exact iq h.mix.2 (fun w => hn (.inr w)) b
  | and x p q ip iq =>
    intro z A g e
    have l := ip h.and.1 (fun w => hn (.inl w))
    have r := iq h.and.2 (fun w => hn (.inr w))
    by_cases n : z = x
    · subst z
      obtain ⟨_,_,a⟩ := slot_of h.and.1.1 (f ∘ Sum.inl) h.1.2.2.1
      obtain ⟨_,_,b⟩ := slot_of h.and.2.1 (f ∘ Sum.inr) h.1.2.2.2.1
      obtain ⟨rfl,rfl⟩ := e.unique (and_main (i := f) a b)
      exact live_fork _ (l a) (r b)
    exact ((and_side h n).mp e).elim (fun a => l a.1) (fun a => r a.1)
  | un r x t ih =>
    intro z A g e
    change t.Wire → ι at f
    have l := ih h.un hn
    by_cases n : z = x
    · subst z
      cases r with
      | or₀ B =>
        obtain ⟨_,_,a⟩ := input_slot h f 0 (by simp [URule.digits])
        obtain ⟨rfl,rfl⟩ := e.unique (or0_slot B a)
        exact live_fork _ (l a) live_empty
      | or₁ A =>
        obtain ⟨_,_,a⟩ := input_slot h f 1 (by simp [URule.digits])
        obtain ⟨rfl,rfl⟩ := e.unique (or1_slot A a)
        exact live_fork _ live_empty (l a)
      | or₂ =>
        obtain ⟨_,_,a⟩ := input_slot h f 0 (by simp [URule.digits])
        obtain ⟨_,_,b⟩ := input_slot h f 1 (by simp [URule.digits])
        obtain ⟨rfl,rfl⟩ := e.unique (or2_slot a b)
        exact live_fork _ (l a) (l b)
      | ctr =>
        obtain ⟨_,_,_,a,b,c⟩ := split_ctr h f
        obtain ⟨rfl,rfl⟩ := e.unique (ctr_slot a b c)
        exact live_merge (l a) (l b)
    exact l ((un_side n).mp e).1

lemma live_I (h : WGood t) : Each t.concl (Ilax t) (fun _ _ => Live t.atom) :=
  live_lax h (fun _ => rfl)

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


def ambient (h : WGood t) : SimpleGraph (Token t.Wire) :=
  Classical.choose (coloured_lax h)

def source (h : WGood t) : SimpleGraph (Vertex t) where
  Adj u v := (ambient h).Adj u.val v.val
  symm := ⟨fun _ _ e => e.symm⟩
  loopless := ⟨fun _ e => (ambient h).irrefl e⟩

lemma source_adj (h : WGood t) (u v : Vertex t) :
    (source h).Adj u v ↔ Edge (Ilax t) u.val v.val :=
  (Classical.choose_spec (coloured_lax h)).1 _ _

/-- Deleting unused sign coordinates preserves niceness. Every class of
size two downstairs was already a full class of the ambient graph. -/
lemma source_nice (h : WGood t) : NiceGraph (source h) (Units.wireColour t.atom) := by
  have a : NiceGraph (ambient h) (PWS.LKStar.wireColour t.Wire) :=
    (Classical.choose_spec (coloured_lax h)).2
  refine ⟨isCograph_iff.mpr ⟨⟨first _ (firstWire t)⟩,?_⟩,?_,?_,?_⟩
  · intro u v w x
    exact (isCograph_iff.mp a.1).2 u.val v.val w.val x.val
  · intro u v e
    exact a.2.1 (v:=u.val) (w:=v.val) e
  · intro u
    cases e : t.atom u.val.1 with
    | none => simp [singleton_class u e]
    | some i =>
      rw [pair_class u e]
      have n : first t.atom u.val.1 ≠ second u.val.1 e :=
        fun d => Bool.false_ne_true (congrArg (fun t : Vertex t => t.val.2) d)
      rw [Set.ncard_pair n]
  rintro U hu ⟨⟨x,hx⟩,hm⟩
  apply a.2.2.2 (Subtype.val '' U)
  · rintro _ ⟨u,mu,rfl⟩
    obtain ⟨sz,sub⟩ := hu u mu
    have e : (t.atom u.val.1).isSome := by
      cases b : t.atom u.val.1 with
      | none => simp [singleton_class u b] at sz
      | some _ => rfl
    refine ⟨by rw [wire_class,Set.ncard_pair (by simp)],?_⟩
    intro v b
    change u.val.1 = v.1 at b
    have m : hasEnd (t.atom v.1) v.2 := by simp [hasEnd,← b,e]
    exact ⟨⟨v,m⟩,sub b,rfl⟩
  refine ⟨⟨_,x,hx,rfl⟩,?_⟩
  rintro _ ⟨u,mu,rfl⟩
  obtain ⟨v,⟨mv,d⟩,un⟩ := hm u mu
  refine ⟨v.val,⟨⟨v,mv,rfl⟩,d⟩,?_⟩
  rintro _ ⟨⟨w,mw,rfl⟩,e⟩
  exact congrArg Subtype.val (un w ⟨mw,e⟩)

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

lemma has_site (h : WProves t Γ) (u : Vertex t) :
    ∃ a : Site Γ, Record (Ilax t) u.val a.z a.path := by
  obtain ⟨z,m⟩ := end_exists h.1 id u.val.1 u.val.2 u.property
  change u.val ∈ endsAt (Ilax t) z at m
  cases n : Ilax t z with
  | none => rw [endsAt_of_none n] at m; exact (Multiset.notMem_zero _ m).elim
  | some g =>
    rw [endsAt_of_some n] at m
    obtain ⟨A,d⟩ := at_graph h.good n
    obtain ⟨s,k⟩ := mem_support.mp m
    obtain ⟨a,rfl,_⟩ := (typed_I h.good d).typed k
    exact ⟨⟨z,A,by rw [← h.2.1]; exact d.1,a⟩,g,n,k⟩

def tip (h : WProves t Γ) (u : Vertex t) : Site Γ := Classical.choose (has_site h u)

lemma tip_record (h : WProves t Γ) (u : Vertex t) :
    Record (Ilax t) u.val (tip h u).z (tip h u).path := Classical.choose_spec (has_site h u)

lemma tip_eq (h : WProves t Γ) {u : Vertex t} {a : Site Γ}
    (m : Record (Ilax t) u.val a.z a.path) : tip h u = a := by
  have e := Record.unique h.good (tip_record h u) m
  exact Site.unique e.1 e.2

lemma tip_label (h : WProves t Γ) (u : Vertex t) :
    (tip h u).label = unitLabel t.atom u.val := by
  obtain ⟨g,n,m⟩ := tip_record h u
  obtain ⟨A,d⟩ := at_graph h.good n
  obtain ⟨a,e,c⟩ := (typed_I h.good d).typed m
  let v : Site Γ := ⟨_,A,by rw [← h.2.1]; exact d.1,a⟩
  have b : tip h u = v := Site.unique rfl e.symm
  rw [b]; exact c

variable {u v : Vertex t} {b : Graph t.Wire}

lemma tip_at (h : WProves t Γ) (e : At t id z A b) {a : (FG A).V}
    (m : (u.val,fmPath A a) ∈ b.vertices) :
    tip h u = ⟨z,A,by rw [← h.2.1]; exact e.1,a⟩ :=
  tip_eq h ⟨b,e.2,m⟩

lemma arc (h : WProves t Γ) (n : Ilax t z = some b) (e : (u.val,v.val) ∈ b.edges) :
    (tip h u).z = z ∧ Before (tip h u).path (tip h v).path ∧
      (target Γ).Adj (tip h u) (tip h v) := by
  obtain ⟨_,a⟩ := at_graph h.good n
  obtain ⟨x,y,d,w,l,m⟩ := (typed_I h.good a).edge e
  rw [tip_at (u:=u) h a d,tip_at (u:=v) h a w]
  exact ⟨rfl,l,target_here.mpr m⟩

lemma record_iff_tip (h : WProves t Γ) (n : Ilax t z = some b) (u : Vertex t) (s : Path) :
    (u.val,s) ∈ b.vertices ↔ (tip h u).z = z ∧ (tip h u).path = s := by
  refine ⟨fun m => Record.unique h.good (tip_record h u) ⟨b,n,m⟩,?_⟩
  rintro ⟨rfl,rfl⟩
  obtain ⟨g,m,w⟩ := tip_record h u
  obtain rfl := Option.some.inj (n.symm.trans m)
  exact w

lemma edge_iff_tip (h : WProves t Γ) (n : Ilax t z = some b) (u v : Vertex t) :
    (u.val,v.val) ∈ b.edges ↔ (source h.good).Adj u v ∧ (tip h u).z = z ∧
      Before (tip h u).path (tip h v).path := by
  rw [source_adj]
  refine ⟨fun m => ⟨⟨_,_,n,.inl m⟩,(arc (u:=u) (v:=v) h n m).1,(arc (u:=u) (v:=v) h n m).2.1⟩,?_⟩
  rintro ⟨⟨y,g,d,(m|m)⟩,a,c⟩
  · have e := (arc (u:=u) (v:=v) h d m).1.symm.trans a
    subst y
    obtain rfl := Option.some.inj (n.symm.trans d)
    exact m
  exact (c.asymm (arc (u:=v) (v:=u) h d m).2.1).elim

theorem source_skew (h : WProves t Γ) (l : ClosedTrace t) :
    IsSkewFibration (source h.good) (target Γ) (tip h) := by
  constructor
  · intro u v e
    obtain ⟨_,_,n,m|m⟩ := (source_adj h.good u v).mp e
    · exact (arc (u:=u) (v:=v) h n m).2.2
    exact (arc (u:=v) (v:=u) h n m).2.2.symm
  intro u w e
  generalize ht : tip h u = t₀ at e
  obtain ⟨z,A,c,a⟩ := t₀
  cases e with
  | @here _ _ _ _ b d =>
    obtain ⟨g,n,m⟩ := tip_record h u
    rw [ht] at n m
    have s : At t id z A g := ⟨by rw [h.2.1]; exact c,n⟩
    obtain ⟨v,y,k,j,f⟩ := l s m b d
    let v' : Vertex t := ⟨v,live_I h.good s (mem_support.mpr ⟨_,k⟩)⟩
    refine ⟨v',(source_adj _ _ _).mpr ⟨_,_,n,j⟩,?_⟩
    rw [tip_at (u:=v') h s k]
    exact fun a => f (target_here.mp a)

lemma source_axiom (h : WProves t Γ) (u : Vertex t) :
    IsAxiomatic Site.label (tip h) (colourClass (Units.wireColour t.atom) u) := by
  cases eq : t.atom u.val.1 with
  | none =>
    refine Or.inl ⟨_, singleton_class u eq, ?_⟩
    rw [tip_label]
    simp [unitLabel, first, eq]
  | some a =>
    refine Or.inr ⟨_, _, ?_, pair_class u eq, ?_⟩
    · exact fun e => Bool.false_ne_true (congrArg (fun t : Vertex t => t.val.2) e)
    · rw [tip_label,tip_label]
      exact ⟨a,Or.inl (by simp [unitLabel,first,second,eq])⟩

def traceProof (h : WProves t Γ) (l : ClosedTrace t) :
    PWS.CombinatorialProof (target Γ) Site.label where
  W := Vertex t
  C := source h.good
  colouring := Units.wireColour t.atom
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

lemma tip_sign (hp : WProves p Γ) (u : Vertex p) :
    isNeg (Site.label (tip hp u)) = u.val.2 := by
  rw [tip_label]
  rcases u with ⟨⟨x,s⟩, h⟩
  change hasEnd (p.atom x) s = true at h
  change isNeg (unitLabel p.atom (x,s)) = s
  cases hv : p.atom x <;> cases s <;> simp [unitLabel, hv, isNeg, hasEnd] at h ⊢

/-- Representatives exist even if there are no literal wires. The equation over
the proposition fixes the sign. Colours identify the other end when it exists. -/
theorem wires_of_iso (hp : WProves p Γ) (hq : WProves q Γ) (φ : Vertex p ≃ Vertex q)
    (col : ∀ u v, u.val.1 = v.val.1 ↔ (φ u).val.1 = (φ v).val.1)
    (over : ∀ u, tip hq (φ u) = tip hp u) :
    ∃ e : p.Wire ≃ q.Wire, ∀ u, (φ u).val = Prod.map e id u.val := by
  let f (x : p.Wire) := (φ (first p.atom x)).val.1
  have repr (u : Vertex p) : (φ u).val = (f u.val.1, u.val.2) := by
    refine Prod.ext ((col u (first p.atom u.val.1)).mp rfl) ?_
    exact (tip_sign hq (φ u)).symm.trans
      ((congrArg (isNeg ∘ Site.label) (over u)).trans (tip_sign hp u))
  have inj : Function.Injective f := fun x y e =>
    (col (first p.atom x) (first p.atom y)).mpr e
  have surj : Function.Surjective f := by
    intro y
    obtain ⟨u, h⟩ := φ.surjective (first q.atom y)
    exact ⟨u.val.1, (congrArg Prod.fst (repr u).symm).trans
      (congrArg (fun t => t.val.1) h)⟩
  exact ⟨Equiv.ofBijective f ⟨inj, surj⟩, repr⟩

private lemma map_ext {α β : Type} (e : α ≃ β) {s : Multiset α} {t : Multiset β}
    (ns : s.Nodup) (nt : t.Nodup) (f : ∀ a ∈ s, e a ∈ t)
    (g : ∀ b ∈ t, e.symm b ∈ s) : s.map e = t := by
  apply (Multiset.Nodup.ext (ns.map e.injective) nt).mpr
  intro y
  rw [Multiset.mem_map]
  exact ⟨fun ⟨_,h,eq⟩ => eq ▸ f _ h, fun h => ⟨_,g y h,e.apply_symm_apply y⟩⟩


private lemma preserves (hp : WProves p Γ) (hq : WProves q Γ) (φ : Vertex p ≃ Vertex q)
    (adj : ∀ u v, (source hp.good).Adj u v ↔ (source hq.good).Adj (φ u) (φ v))
    (over : ∀ u, tip hq (φ u) = tip hp u)
    (e : p.Wire ≃ q.Wire) (he : ∀ u, (φ u).val = Prod.map e id u.val)
    {g : Graph p.Wire} {k : Graph q.Wire}
    (d : Ilax p z = some g) (f : Ilax q z = some k) :
    (∀ a ∈ g.vertices, Prod.map (Prod.map e id) id a ∈ k.vertices) ∧
    (∀ a ∈ g.edges, Prod.map (Prod.map e id) (Prod.map e id) a ∈ k.edges) := by
  obtain ⟨A,m⟩ := at_graph hp.good d
  constructor
  · rintro ⟨u,s⟩ h
    let x : Vertex p := ⟨u,live_I hp.good m (mem_support.mpr ⟨_,h⟩)⟩
    change (Prod.map e id x.val,s) ∈ _
    rw [← he, record_iff_tip hq f, over]
    exact (record_iff_tip hp d x s).mp h
  · rintro ⟨u,v⟩ h
    obtain ⟨hu,hv⟩ := (typed_I hp.good m).closed h
    let x : Vertex p := ⟨u,live_I hp.good m hu⟩
    let y : Vertex p := ⟨v,live_I hp.good m hv⟩
    change (Prod.map e id x.val, Prod.map e id y.val) ∈ _
    rw [← he, ← he, edge_iff_tip hq f, over, over, ← adj]
    exact (edge_iff_tip hp d x y).mp h

theorem live_support (h : WGood t) (u : Token t.Wire) :
    hasEnd (t.atom u.1) u.2 = true ↔ ∃ z, u ∈ endsAt (Ilax t) z := by
  refine ⟨end_exists h.1 id u.1 u.2,?_⟩
  rintro ⟨z,m⟩
  cases e : Ilax t z with
  | none => rw [endsAt_of_none e] at m; exact (Multiset.notMem_zero _ m).elim
  | some g =>
    obtain ⟨_,d⟩ := at_graph h e
    rw [endsAt_of_some e] at m
    exact live_I h d m

theorem traceProof_iso_iff (hp : WProves p Γ) (hq : WProves q Γ)
    (l : ClosedTrace p) (r : ClosedTrace q) :
    (traceProof hp l).toData.Iso (traceProof hq r).toData ↔
      Perm.CPIso (Ilax p) (Ilax q) := by
  constructor
  · rintro ⟨φ,adj,col,over⟩
    change Vertex p ≃ Vertex q at φ
    change ∀ u v, (source hp.good).Adj u v ↔ (source hq.good).Adj (φ u) (φ v) at adj
    change ∀ u, tip hq (φ u) = tip hp u at over
    obtain ⟨e,he⟩ := wires_of_iso hp hq φ col over
    let ψ := Equiv.prodCongr e (Equiv.refl Bool)
    refine ⟨e,fun z => ?_⟩
    by_cases m : Γ z = none
    · have d : p.concl z = none := by rw [hp.2.1,m]
      have k : q.concl z = none := by rw [hq.2.1,m]
      simp [Ilax,(lax_none hp.1).mpr d,(lax_none hq.1).mpr k]
    obtain ⟨_,g,a⟩ := slot_of hp.1 id (x:=z) (by rw [hp.2.1]; exact m)
    obtain ⟨_,k,b⟩ := slot_of hq.1 id (x:=z) (by rw [hq.2.1]; exact m)
    have d : Ilax p z = some g := a.2
    have f : Ilax q z = some k := b.2
    obtain ⟨fv,fe⟩ := preserves hp hq φ adj over e he d f
    obtain ⟨gv,ge⟩ := preserves hq hp φ.symm
      (fun u v => by simpa using (adj (φ.symm u) (φ.symm v)).symm)
      (fun u => by simpa using (over (φ.symm u)).symm) e.symm (by
        intro u
        obtain ⟨x,rfl⟩ := φ.surjective u
        simp [he, Prod.map]) f d
    rw [d,f,Option.map_some]
    refine congrArg some (congrArg₂ Graph.mk ?_ ?_)
    · exact map_ext (Equiv.prodCongr ψ (Equiv.refl Path))
        (Multiset.Nodup.of_map Prod.fst (a.nodup hp.1 Function.injective_id))
        (Multiset.Nodup.of_map Prod.fst (b.nodup hq.1 Function.injective_id)) fv gv
    · exact map_ext (Equiv.prodCongr ψ ψ) (typed_I hp.good a).simple (typed_I hq.good b).simple fe ge
  rintro ⟨e,w⟩
  let ψ := Equiv.prodCongr e (Equiv.refl Bool)
  have active (u : Token p.Wire) :
      hasEnd (p.atom u.1) u.2 = true ↔ hasEnd (q.atom (ψ u).1) (ψ u).2 = true := by
    rw [live_support hp.good, live_support hq.good]
    apply exists_congr
    intro z
    rw [endsAt,endsAt,← w z]
    cases Ilax p z with
    | none => simp
    | some b =>
      change _ ↔ ψ u ∈ (b.rename e).support
      exact (map_mem ψ.injective b.support u).symm.trans (by simp only [support,Graph.rename,Multiset.map_map]; rfl)
  let φ : Vertex p ≃ Vertex q := ψ.subtypeEquiv active
  refine ⟨φ,?_,fun _ _ => e.injective.eq_iff.symm,?_⟩
  · intro u v
    change Vertex p at u v
    change (source hp.good).Adj u v ↔ (source hq.good).Adj (φ u) (φ v)
    rw [source_adj,source_adj]
    have eq (g : Graph p.Wire) (a b : Token p.Wire) :
        g.Linked a b ↔ (g.rename e).Linked (Prod.map e id a) (Prod.map e id b) :=
      or_congr (map_mem (ψ.injective.prodMap ψ.injective) g.edges (a,b)).symm
        (map_mem (ψ.injective.prodMap ψ.injective) g.edges (b,a)).symm
    constructor
    · rintro ⟨z,g,n,m⟩
      exact ⟨z,_,(w z).symm.trans (congrArg (Option.map (Graph.rename e)) n),(eq _ _ _).mp m⟩
    rintro ⟨z,g,n,m⟩
    obtain ⟨k,b,rfl⟩ := Option.map_eq_some_iff.mp ((w z).trans n)
    exact ⟨_,_,b,(eq _ _ _).mpr m⟩
  intro u
  change tip hq (φ u) = tip hp u
  obtain ⟨g,n,m⟩ := tip_record hp u
  apply tip_eq
  refine ⟨g.rename e,by rw [← w,n]; rfl,?_⟩
  exact (map_mem (ψ.injective.prodMap (Function.injective_id (α:=Path)))
    g.vertices (u.val,(tip hp u).path)).mpr m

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
  refine isCograph_iff.mpr ⟨⟨tip h (first _ (firstWire t))⟩,?_⟩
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

end PWS.LKStar.Units.Structural.Weak
