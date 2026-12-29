import ProofsWithoutSyntax.LKStarUnitECompoundPanel
import ProofsWithoutSyntax.LKStarUnitECompoundWeak

/-! G7e. The collapse of twins on expansion forests.

Dropping twins from an Annals proof is the same as choosing one wire over
each truth leaf of each tensor copy of its decoded forest and slicing the
forest by the chosen wires. The two operations are defined separately, on
graphs and on trees. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Compound

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val NetAt)
open PWS.LKStar.Units.Image (Site Annals JoinOK UnitOK Collapse Plain Thin Thins Twin Alike row
  collapse_exists colour_single)
open PWS.LKStar.Units.Structural.Image (FiniteRoots)
open PWS.LKStar.Weak (Edge Record)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open Cell

variable {ι : Type} {Γ : ASeq} {X Z : Annals Γ} {N M : NetAt ι} {K : Set ι}
  {u v : Token ι} {z : Addr} {s : Path}

/-! ## The drawing at one address -/

def drawAt (N : NetAt ι) (z : Addr) : Graph ι := ((N z).map graph).getD Graph.empty

lemma drawAt_some {a : Val ι} (h : N z = some a) : drawAt N z = graph a := by simp [drawAt,h]

lemma record_at : Record (Perm.E N) u z s ↔ (u,s) ∈ (drawAt N z).vertices := by
  cases h : N z with
  | none => simp [Record,Perm.E,drawAt,h,Graph.empty]
  | some a => simp [Record,Perm.E,drawAt,h,graph]

lemma edge_at : Edge (Perm.E N) u v ↔ ∃ z, (drawAt N z).Linked u v := by
  refine exists_congr fun z => ?_
  cases h : N z with
  | none => simp [Perm.E,drawAt,h,Graph.empty,Linked]
  | some a => simp [Perm.E,drawAt,h,graph]

lemma toks_at (z : Addr) : Perm.toksAt N z = (drawAt N z).support := by
  cases h : N z with
  | none => simp [Perm.toksAt_of_none h,drawAt,h]
  | some a => rw [Perm.toksAt_of_some h,drawAt_some h]; rfl

lemma closed_at (z : Addr) : (drawAt N z).Closed := by
  cases h : N z with
  | none => simpa [drawAt,h] using closed_empty
  | some a => rw [drawAt_some h]; exact graph_closed a

/-- Links from an end used at z are found at z. -/
lemma edge_here (d : Perm.Distinct N Set.univ) (h : u ∈ (drawAt N z).support) :
    Edge (Perm.E N) u v ↔ (drawAt N z).Linked u v := by
  rw [edge_at]
  refine ⟨fun ⟨y,l⟩ => ?_,fun l => ⟨z,l⟩⟩
  have m := (PWS.LKStar.Image.closed_link (closed_at y) l).1
  by_contra n
  exact Multiset.disjoint_left.mp (d.disj z y fun e => n (e ▸ l)) (by rwa [toks_at])
    (by rwa [toks_at])

/-! ## Pictures with explicit vertex names -/

structure Drawn (X : Annals Γ) (N : NetAt ι) (t : X.W → Token ι) : Prop where
  inj : Function.Injective t
  used : ∀ u, Used N u ↔ ∃ x, t x = u
  adj : ∀ x y, X.C.Adj x y ↔ Edge (Perm.E N) (t x) (t y)
  colour : ∀ x y, X.colouring.r x y ↔ (t x).1 = (t y).1
  place : ∀ x z s, row X.h z x s ↔ (t x,s) ∈ (drawAt N z).vertices

lemma Picture.drawn (p : Picture X N) : ∃ t, Drawn X N t := by
  obtain ⟨e,a,c,r⟩ := p
  refine ⟨fun x => (e.symm x).val,fun x y h => e.symm.injective (Subtype.ext h),fun u => ?_,
    fun x y => ?_,fun x y => ?_,fun x z s => ?_⟩
  · refine ⟨fun h => ⟨e ⟨u,h⟩,by simp⟩,?_⟩
    rintro ⟨x,rfl⟩
    exact (e.symm x).property
  · rw [a,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  · rw [c,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  · rw [← record_at,r,Equiv.apply_symm_apply]

variable {t : X.W → Token ι} {r : Z.W → Token ι}

lemma Drawn.label (d : Drawn X N t) (sub : ∀ z a, N z = some a → Γ z = some a.1) {a : Val ι}
    (h : N z = some a) {x : X.W} {w : (FG a.1).V} (m : (t x,fmPath a.1 w) ∈ (graph a).vertices) :
    (X.h x).label = (FG a.1).label w := by
  have k : (X.h x).z = z ∧ (X.h x).path = fmPath a.1 w :=
    (d.place x z (fmPath a.1 w)).mpr (by rw [drawAt_some h]; exact m)
  have g := sub z a h
  revert k
  rcases X.h x with ⟨y,A,l,v⟩
  rintro ⟨e,p⟩
  change y = z at e
  subst y
  obtain rfl : A = a.1 := Option.some.inj (l.symm.trans g)
  obtain rfl : v = w := fmPath_injective _ p
  rfl

/-- Twins of a proof are the wires of one family. -/
theorem Drawn.twin (d : Drawn X N t) (dis : Perm.Distinct N Set.univ)
    (sub : ∀ z a, N z = some a → Γ z = some a.1) {a : Val ι} (h : N z = some a)
    {p : Multiset ι} (mp : p ∈ panels a.1 a.2) {x : X.W} (mx : (t x).1 ∈ p) (sx : (t x).2 = false)
    (y : X.W) : Twin X x y ↔ (t y).2 = false ∧ (t y).1 ∈ p := by
  have nd : (extract a.1 a.2).support.Nodup := by
    have := dis.nodup z; rwa [Perm.toksAt_of_some h] at this
  obtain ⟨w,l,m,f⟩ := family_of_panel nd mp mx
  have tx : ((t x).1,false) = t x := Prod.ext rfl sx.symm
  rw [tx] at m f
  have ux : t x ∈ (drawAt N z).support := by rw [drawAt_some h]; exact record_token m
  rw [← f (t y)]
  have here := (d.place x z (fmPath a.1 w)).mpr (by rw [drawAt_some h]; exact m)
  constructor
  · rintro ⟨_,e,k⟩
    have r : (t y,fmPath a.1 w) ∈ (graph a).vertices := by
      rw [← drawAt_some h]
      exact (d.place y z _).mp ⟨e ▸ here.1,e ▸ here.2⟩
    refine ⟨r,fun q => ?_⟩
    have uy : t y ∈ (drawAt N z).support := by rw [drawAt_some h]; exact record_token r
    have ex := edge_here (v:=q) dis ux
    have ey := edge_here (v:=q) dis uy
    rw [drawAt_some h] at ex ey
    refine ex.symm.trans (Iff.trans ?_ ey)
    constructor
    · intro o
      obtain ⟨c,rfl⟩ := (d.used q).mp ⟨z,by
        rw [toks_at,drawAt_some h]
        exact (PWS.LKStar.Image.closed_link (graph_closed a) (ex.mp o)).2⟩
      exact (d.adj _ _).mp ((k c).mp ((d.adj _ _).mpr o))
    · intro o
      obtain ⟨c,rfl⟩ := (d.used q).mp ⟨z,by
        rw [toks_at,drawAt_some h]
        exact (PWS.LKStar.Image.closed_link (graph_closed a) (ey.mp o)).2⟩
      exact (d.adj _ _).mp ((k c).mpr ((d.adj _ _).mpr o))
  · rintro ⟨r,k⟩
    have uy : t y ∈ (drawAt N z).support := by rw [drawAt_some h]; exact record_token r
    have hy := (d.place y z (fmPath a.1 w)).mpr (by rw [drawAt_some h]; exact r)
    refine ⟨(d.label sub h m).trans l,Site.unique (here.1.trans hy.1.symm)
      (here.2.trans hy.2.symm),fun c => ?_⟩
    rw [d.adj,d.adj,edge_here dis ux,edge_here dis uy,drawAt_some h]
    exact k _

/-! ## Both directions -/

lemma family_or (d : Drawn X N t) (sub : ∀ z a, N z = some a → Γ z = some a.1) (x : X.W) :
    ∃ z a, N z = some a ∧ t x ∈ (drawAt N z).support ∧
      (((X.h x).label ≠ .one ∧ (t x).1 ∈ literals a.1 a.2) ∨
        (X.h x).label = .one ∧ (t x).2 = false ∧ ∃ p ∈ panels a.1 a.2, (t x).1 ∈ p) := by
  obtain ⟨z,m⟩ := (d.used _).mpr ⟨x,rfl⟩
  rw [toks_at] at m
  cases h : N z with
  | none => simp [drawAt,h] at m
  | some a =>
    obtain ⟨p,k⟩ := mem_support.mp m
    rw [drawAt_some h] at k
    obtain ⟨w,rfl,c⟩ := sorted k
    have l := d.label sub h k
    exact ⟨z,a,h,m,by rw [l]; exact c⟩

/-- K contains every literal wire and meets every family of twins. -/
def Meets (K : Set ι) {A : Formula} (t : Tree ι A) : Prop :=
  (∀ i ∈ literals A t, i ∈ K) ∧ ∀ p ∈ panels A t, ∃ i, i ∈ p ∧ i ∈ K

lemma Picks.meets {A : Formula} {t : Tree ι A} (h : Picks K t) : Meets K t :=
  ⟨h.1,fun p m => (h.2 p m).exists⟩

/-- Keeping the wires of K keeps the vertices over K, and every other vertex
has a twin among them. -/
theorem thins_of_cover (d : Drawn X N t) (k : Drawn Z M r) (dis : Perm.Distinct N Set.univ)
    (sub : ∀ z a, N z = some a → Γ z = some a.1) (cut : ∀ z, drawAt M z = keep K (drawAt N z))
    (c : ∀ z a, N z = some a → Meets K a.2) :
    ∃ e, Thins X Z e ∧ (∀ u, t (e u) = r u) ∧ ∀ x, (∃ u, e u = x) ↔ (t x).1 ∈ K := by
  have used (u) : Used M u ↔ Used N u ∧ u.1 ∈ K := by
    simp only [Used,toks_at,cut,keep_token,exists_and_right]
  have here (u : Z.W) : ∃ x, t x = r u := (d.used _).mp ((used _).mp ((k.used _).mpr ⟨u,rfl⟩)).1
  have inK (u : Z.W) : (r u).1 ∈ K := ((used _).mp ((k.used _).mpr ⟨u,rfl⟩)).2
  choose e he using here
  have back {x : X.W} (h : (t x).1 ∈ K) : ∃ u, e u = x := by
    obtain ⟨u,m⟩ := (k.used (t x)).mp ((used _).mpr ⟨(d.used _).mpr ⟨x,rfl⟩,h⟩)
    exact ⟨u,d.inj ((he u).trans m)⟩
  refine ⟨e,⟨fun a b h => k.inj ((he a).symm.trans ((congrArg t h).trans (he b))),fun u => ?_,
      fun u v => ?_,fun u v => ?_,fun x => ?_⟩,he,fun x => ⟨?_,back⟩⟩
  · have m := (k.place u _ _).mp ⟨rfl,rfl⟩
    rw [cut,keep_record] at m
    have q := (d.place (e u) _ _).mpr (by rw [he]; exact m.1)
    exact Site.unique q.1.symm q.2.symm
  · rw [k.adj,d.adj,he,he,edge_at,edge_at]
    refine exists_congr fun z => ?_
    rw [cut,keep_link]
    exact and_iff_left ⟨inK u,inK v⟩
  · rw [k.colour,d.colour,he,he]
  · obtain ⟨z,a,h,_,⟨_,l⟩|⟨_,sx,p,mp,mx⟩⟩ := family_or d sub x
    · obtain ⟨u,rfl⟩ := back ((c z a h).1 _ l)
      exact ⟨u,.inl rfl⟩
    · obtain ⟨i,mi,ki⟩ := (c z a h).2 p mp
      obtain ⟨y,hy⟩ := (d.used (i,false)).mp ⟨z,by
        rw [Perm.toksAt_of_some h]; exact panel_token mp mi⟩
      obtain ⟨u,rfl⟩ := back (x:=y) (by rw [hy]; exact ki)
      exact ⟨u,.inr ((d.twin dis sub h mp mx sx _).mpr ⟨by rw [hy],by rw [hy]; exact mi⟩)⟩
  · rintro ⟨u,rfl⟩
    rw [he]; exact inK u

theorem collapse_of_choice (d : Drawn X N t) (k : Drawn Z M r) (dis : Perm.Distinct N Set.univ)
    (sub : ∀ z a, N z = some a → Γ z = some a.1) (cut : ∀ z, drawAt M z = keep K (drawAt N z))
    (c : ∀ z a, N z = some a → Picks K a.2) : Collapse X Z := by
  obtain ⟨e,th,_,rng⟩ := thins_of_cover d k dis sub cut fun z a h => (c z a h).meets
  have inK (u : Z.W) : (t (e u)).1 ∈ K := (rng _).mp ⟨u,rfl⟩
  refine ⟨⟨e,th⟩,fun u v h => ?_⟩
  have h := (th.twin u v).mp h
  obtain ⟨z,a,o,_,⟨l,_⟩|⟨_,sx,p,mp,mx⟩⟩ := family_or d sub (e u)
  · exact (l h.1).elim
  · obtain ⟨sy,my⟩ := (d.twin dis sub o mp mx sx _).mp h
    obtain ⟨i,_,un⟩ := (c z a o).2 p mp
    have a₁ := un _ ⟨mx,inK u⟩
    have a₂ := un _ ⟨my,inK v⟩
    exact th.inj (d.inj (Prod.ext (a₁.trans a₂.symm) (sx.trans sy.symm)))

theorem choice_of_collapse (d : Drawn X N t) (dis : Perm.Distinct N Set.univ)
    (sub : ∀ z a, N z = some a → Γ z = some a.1) (k : Collapse X Z) :
    ∃ K : Set ι, ∀ z a, N z = some a → Picks K a.2 := by
  obtain ⟨⟨e,th⟩,pl⟩ := k
  refine ⟨{i | ∃ u, (t (e u)).1 = i},fun z a h => ⟨fun i m => ?_,fun p mp => ?_⟩⟩
  · obtain ⟨b,w,l,m⟩ := literal_vertex m
    obtain ⟨x,hx⟩ := (d.used (i,b)).mp ⟨z,by rw [Perm.toksAt_of_some h]; exact record_token m⟩
    have lx := d.label sub h (x:=x) (by rw [hx]; exact m)
    obtain ⟨u,q⟩ := th.reps x
    have := q.eq (by rw [lx]; exact l)
    exact ⟨u,by rw [← this,hx]⟩
  · have vertex {i} (m : i ∈ p) : ∃ x, t x = (i,false) :=
      (d.used (i,false)).mp ⟨z,by rw [Perm.toksAt_of_some h]; exact panel_token mp m⟩
    have twin {x : X.W} (mx : (t x).1 ∈ p) (sx : (t x).2 = false) := d.twin dis sub h mp mx sx
    have sign {x : X.W} (m : (t x).1 ∈ p) : (t x).2 = false := by
      obtain ⟨y,hy⟩ := vertex m
      have o : (X.h y).label = .one :=
        ((twin (x:=y) (by rw [hy]; exact m) (by rw [hy]) y).mpr ⟨by rw [hy],by rw [hy]; exact m⟩).1
      rw [← colour_single X o ((d.colour y x).mpr (by rw [hy])),hy]
    obtain ⟨i,mi⟩ := panel_nonempty mp
    obtain ⟨x,hx⟩ := vertex mi
    have mx : (t x).1 ∈ p := by rw [hx]; exact mi
    obtain ⟨u,q⟩ := th.reps x
    have mu : (t (e u)).1 ∈ p := by
      rcases q with q|q
      · rw [← q]; exact mx
      · exact ((twin mx (sign mx) _).mp q).2
    refine ⟨_,⟨mu,u,rfl⟩,?_⟩
    rintro _ ⟨m,v,rfl⟩
    have q := (twin mu (sign mu) (e v)).mpr ⟨sign m,m⟩
    rw [pl _ _ ((th.twin u v).mpr q)]

/-! ## On listed forests -/

variable {zs : List Addr} {l m : Rows} {J : Set ℕ}

lemma cuts_at {N M : NetAt ℕ} (s : List.Forall₂ (fun x y => y.draw = keep J x.draw) l m)
    (a : Layout zs l N) (b : Layout zs m M) (z : Addr) : drawAt M z = keep J (drawAt N z) := by
  by_cases h : z ∈ zs
  · replace a := a.slots
    replace b := b.slots
    induction s generalizing zs with
    | nil => simp only [List.map_nil,List.map_eq_nil_iff] at a; subst zs; cases h
    | @cons x y l m g _ ih =>
      cases zs with
      | nil => cases h
      | cons y' zs =>
        obtain ⟨a₁,a₂⟩ := List.cons.inj a
        obtain ⟨b₁,b₂⟩ := List.cons.inj b
        rcases List.mem_cons.mp h with rfl|h
        · have e₁ : drawAt N z = x.draw := by
            cases x <;> simp only [drawAt,a₁,Cell.val,Cell.draw] <;> rfl
          have e₂ : drawAt M z = y.draw := by
            cases y <;> simp only [drawAt,b₁,Cell.val,Cell.draw] <;> rfl
          rw [e₁,e₂,g]
        · exact ih h a₂ b₂
  · simp [drawAt,a.off z h,b.off z h]

lemma slices_at {N M : NetAt ℕ} (s : Slices J l m) (a : Layout zs l N) (b : Layout zs m M)
    (z : Addr) : drawAt M z = keep J (drawAt N z) :=
  cuts_at (List.Forall₂.imp (fun _ _ g => g.spec.2) s) a b z

lemma Layout.choice {N : NetAt ℕ} (a : Layout zs l N) :
    Chooses J l ↔ ∀ z v, N z = some v → Picks J v.2 := by
  constructor
  · intro h z v e
    refine h v ?_
    have m : z ∈ zs := by
      by_contra n
      rw [a.off z n] at e; cases e
    rw [← a.active_live]
    exact List.mem_filterMap.mpr ⟨z,List.mem_filter.mpr ⟨m,by simp [e]⟩,e⟩
  · intro h v m
    rw [← a.active_live] at m
    obtain ⟨z,_,e⟩ := List.mem_filterMap.mp m
    exact h z v e

/-- Slicing by any set of whole wires keeps the local data. -/
theorem Slices.raw (s : Slices J l m) (h : Sound l) : ∃ name, Raw name (live m) := by
  obtain ⟨n,r⟩ := h.raw
  have mem (u : Token ℕ) : u ∈ ends m ↔ u ∈ ends l ∧ u.1 ∈ J := by
    rw [s.ends_eq,Multiset.mem_filter]
  refine ⟨n,r.sub ?_ (s.labels r.labels) ?_ ?_⟩
  · change (ends m).Nodup
    rw [s.ends_eq]; exact h.nd.filter _
  · intro u t live
    obtain ⟨a,b⟩ := (mem u).mp t
    exact (mem _).mpr ⟨r.paired u a live,b⟩
  · intro u a v b
    exact s.links u v ((mem _).mp a).2 ((mem _).mp b).2

theorem Chooses.sound (h : Chooses J l) (s : Slices J l m) (a : Sound l) : Sound m := by
  refine ⟨s.raw a,fun e => ?_⟩
  obtain ⟨v,mv⟩ := List.exists_mem_of_ne_nil _ a.ne
  obtain ⟨u,mu⟩ := (h v mv).touch
  obtain ⟨mu,k⟩ := keep_token.mp mu
  have : u ∈ ends m := by
    rw [s.ends_eq,Multiset.mem_filter]
    exact ⟨bag_mem.mpr ⟨v,mv,mu⟩,k⟩
  rw [show ends m = 0 by unfold ends; rw [e]; rfl] at this
  exact Multiset.notMem_zero _ this

/-- Collapse on graphs is choice and slicing on forests, at the same
addresses. -/
theorem collapse_forest (hi : Perm.Incomp Γ) (e : Enumerates Γ zs) (v : View X zs l) (s : Sound l) :
    Collapse X Z ↔ ∃ K m, Chooses K l ∧ Slices K l m ∧ View Z zs m := by
  obtain ⟨t,N,d,p⟩ := v
  obtain ⟨x,dx⟩ := p.drawn
  obtain ⟨name,r⟩ := d.ready e.1 (d.incomp t hi) s
  have back {Z : Annals Γ} {K m} (c : Chooses K l) (g : Slices K l m) (w : View Z zs m) :
      Collapse X Z := by
    obtain ⟨_,M,b,q⟩ := w
    obtain ⟨y,dy⟩ := q.drawn
    exact collapse_of_choice dx dy r.distinct (fun z a h => d.sub t h) (slices_at g d b)
      (d.choice.mp c)
  constructor
  · intro k
    obtain ⟨K,c⟩ := choice_of_collapse dx r.distinct (fun z a h => d.sub t h) k
    have c := d.choice.mpr c
    obtain ⟨m,g⟩ := c.slices
    obtain ⟨W,w,_⟩ := realize hi e (t.replace g.types) (c.sound g s)
    exact ⟨K,m,c,g,w.map ((back c g w).unique k)⟩
  · rintro ⟨K,m,c,g,w⟩
    exact back c g w

/-- The same operation without a chosen listing. -/
def ForestCollapse (X Z : Annals Γ) : Prop :=
  ∃ zs l m K, Enumerates Γ zs ∧ View X zs l ∧ Sound l ∧ Chooses K l ∧ Slices K l m ∧ View Z zs m

theorem collapse_iff (hi : Perm.Incomp Γ) (fin : FiniteRoots Γ) (h : JoinOK X) :
    Collapse X Z ↔ ForestCollapse X Z := by
  constructor
  · intro k
    obtain ⟨zs,e⟩ := enumerate fin
    obtain ⟨l,v,s⟩ := present hi e h
    obtain ⟨K,m,c,g,w⟩ := (collapse_forest hi e v s).mp k
    exact ⟨zs,l,m,K,e,v,s,c,g,w⟩
  · rintro ⟨zs,l,m,K,e,v,s,c,g,w⟩
    exact (collapse_forest hi e v s).mpr ⟨K,m,c,g,w⟩

/-! ## The weak calculation on forests -/

/-- Calculate on forests as in full LK, then choose and slice. -/
def WeakForest {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula} (f : Frame Γ Δ Ω i j A) (X : Annals Γ)
    (Y : Annals Δ) (Z : Annals Ω) : Prop :=
  ∃ U, ForestReduce f X Y U ∧ ForestCollapse U Z

theorem weak_forest {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula} (f : Frame Γ Δ Ω i j A)
    {X : Annals Γ} {Y : Annals Δ} {Z : Annals Ω} (a : Target Γ) (b : Target Δ)
    (c : Perm.Incomp Ω) (hx : JoinOK X) (hy : JoinOK Y) :
    WeakReduce f X Y Z ↔ WeakForest f X Y Z := by
  refine exists_congr fun U => ?_
  rw [forest_compatibility hx hy]
  refine and_congr_right fun h => collapse_iff c (f.finite a b) ?_
  exact ((forest_compatibility hx hy).mpr h).sound c hx hy

end PWS.LKStar.Units.Structural.Compound
