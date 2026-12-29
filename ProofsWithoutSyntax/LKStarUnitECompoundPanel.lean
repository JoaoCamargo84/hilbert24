import ProofsWithoutSyntax.LKStarUnitECompoundMeasure
import Mathlib.Data.Multiset.Pairwise

/-! G7e. The wires over one truth leaf of one tensor copy.

Twins of an Annals proof are the wires of one such family in its decoded
forest. The families are read off from the raw tree. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Compound

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val NetAt)
open Cell

variable {ι α : Type} {A B : Formula} {g k : Graph ι} {u v w : Token ι} {i j : ι} {K : Set ι}

/-! ## Equal links inside sums and forks -/

def Same (g : Graph ι) (u v : Token ι) : Prop := ∀ w, g.Linked u w ↔ g.Linked v w

lemma linked_collect {s : Multiset α} {f : α → Graph ι} :
    (collect s f).Linked u v ↔ ∃ a ∈ s, (f a).Linked u v := by
  simp only [Linked,collect,Multiset.mem_bind]
  constructor
  · rintro (⟨a,m,h⟩|⟨a,m,h⟩)
    · exact ⟨a,m,.inl h⟩
    · exact ⟨a,m,.inr h⟩
  · rintro ⟨a,m,h|h⟩
    · exact .inl ⟨a,m,h⟩
    · exact .inr ⟨a,m,h⟩

lemma record_collect {s : Multiset α} {f : α → Graph ι} {p : Path} :
    (u,p) ∈ (collect s f).vertices ↔ ∃ a ∈ s, (u,p) ∈ (f a).vertices := by
  simp only [collect,Multiset.mem_bind]

lemma record_token {p : Path} (h : (u,p) ∈ g.vertices) : u ∈ g.support := mem_support.mpr ⟨p,h⟩

/-- A wire end is used by one summand only. -/
lemma owner {s : Multiset α} {f : α → Graph ι} (nd : (collect s f).support.Nodup) {a b : α}
    (ha : a ∈ s) (hb : b ∈ s) (hu : u ∈ (f a).support) (hv : u ∈ (f b).support) : a = b := by
  by_contra n
  have e : (collect s f).support = s.bind (fun a => (f a).support) := by
    simp only [support,collect,Multiset.map_bind]
  rw [e] at nd
  have t := (Multiset.nodup_bind.mp nd).2
  have sym : Std.Symm (Function.onFun Disjoint fun a => (f a).support) :=
    ⟨fun _ _ h => Disjoint.symm h⟩
  exact Multiset.disjoint_left.mp (Multiset.Pairwise.forall t ha hb n) hu hv

lemma summand_nodup {s : Multiset α} {f : α → Graph ι} (nd : (collect s f).support.Nodup) {a : α}
    (ha : a ∈ s) : (f a).support.Nodup := by
  have e : (collect s f).support = s.bind (fun a => (f a).support) := by
    simp only [support,collect,Multiset.map_bind]
  rw [e] at nd
  exact (Multiset.nodup_bind.mp nd).1 a ha

lemma linked_owner {s : Multiset α} {f : α → Graph ι} (c : ∀ a, (f a).Closed)
    (nd : (collect s f).support.Nodup) {a : α} (ha : a ∈ s) (hu : u ∈ (f a).support) :
    (collect s f).Linked u w ↔ (f a).Linked u w := by
  rw [linked_collect]
  refine ⟨fun ⟨b,hb,l⟩ => ?_,fun l => ⟨a,ha,l⟩⟩
  rw [owner nd ha hb hu (PWS.LKStar.Image.closed_link (c b) l).1]
  exact l

lemma linked_left {b : Bool} (ck : k.Closed) (d : Disjoint g.support k.support)
    (hu : u ∈ g.support) :
    (fork b g k).Linked u w ↔ g.Linked u w ∨ b = true ∧ w ∈ k.support := by
  have n : u ∉ k.support := Multiset.disjoint_left.mp d hu
  have l : ¬ k.Linked u w := fun l => n (PWS.LKStar.Image.closed_link ck l).1
  rw [linked_fork]
  simp only [hu,n,l]
  tauto

lemma linked_right {b : Bool} (cg : g.Closed) (d : Disjoint g.support k.support)
    (hu : u ∈ k.support) :
    (fork b g k).Linked u w ↔ k.Linked u w ∨ b = true ∧ w ∈ g.support := by
  have n : u ∉ g.support := Multiset.disjoint_right.mp d hu
  have l : ¬ g.Linked u w := fun l => n (PWS.LKStar.Image.closed_link cg l).1
  rw [linked_fork]
  simp only [hu,n,l]
  tauto

lemma same_left {b : Bool} (cg : g.Closed) (ck : k.Closed) (d : Disjoint g.support k.support)
    (hu : u ∈ g.support) (hv : v ∈ g.support) : Same (fork b g k) u v ↔ Same g u v := by
  constructor
  · intro h w
    have h := h w
    rw [linked_left ck d hu,linked_left ck d hv] at h
    constructor
    · intro l
      have n := Multiset.disjoint_left.mp d (PWS.LKStar.Image.closed_link cg l).2
      exact (h.mp (.inl l)).resolve_right (fun k => n k.2)
    · intro l
      have n := Multiset.disjoint_left.mp d (PWS.LKStar.Image.closed_link cg l).2
      exact (h.mpr (.inl l)).resolve_right (fun k => n k.2)
  · intro h w
    rw [linked_left ck d hu,linked_left ck d hv,h w]

lemma same_right {b : Bool} (cg : g.Closed) (ck : k.Closed) (d : Disjoint g.support k.support)
    (hu : u ∈ k.support) (hv : v ∈ k.support) : Same (fork b g k) u v ↔ Same k u v := by
  constructor
  · intro h w
    have h := h w
    rw [linked_right cg d hu,linked_right cg d hv] at h
    constructor
    · intro l
      have n := Multiset.disjoint_right.mp d (PWS.LKStar.Image.closed_link ck l).2
      exact (h.mp (.inl l)).resolve_right (fun k => n k.2)
    · intro l
      have n := Multiset.disjoint_right.mp d (PWS.LKStar.Image.closed_link ck l).2
      exact (h.mpr (.inl l)).resolve_right (fun k => n k.2)
  · intro h w
    rw [linked_right cg d hu,linked_right cg d hv,h w]

lemma record_left {b : Bool} {p : Path} :
    (u,false :: p) ∈ (fork b g k).vertices ↔ (u,p) ∈ g.vertices := by
  simp [fork]

lemma record_right {b : Bool} {p : Path} :
    (u,true :: p) ∈ (fork b g k).vertices ↔ (u,p) ∈ k.vertices := by
  simp [fork]

/-! ## Families of wires -/

/-- The wire families lying over one truth leaf of one tensor copy. -/
def panels : (A : Formula) → Tree ι A → Set (Multiset ι)
  | .lit ..,_ => ∅
  | .top,s => {Expansion.terms (α:=ι) s}
  | .bot,s => nomatch s
  | .conj A B,s => {p | ∃ t ∈ s.terms, p ∈ panels A t.1 ∨ p ∈ panels B t.2}
  | .disj A _,.left a => panels A a
  | .disj _ B,.right b => panels B b
  | .disj A B,.both a b => panels A a ∪ panels B b

/-- The wires with an end over a literal leaf. -/
def literals : (A : Formula) → Tree ι A → Set ι
  | .lit ..,s => {i | i ∈ Expansion.terms (α:=ι) s}
  | .top,_ => ∅
  | .bot,s => nomatch s
  | .conj A B,s => {i | ∃ t ∈ s.terms, i ∈ literals A t.1 ∨ i ∈ literals B t.2}
  | .disj A _,.left a => literals A a
  | .disj _ B,.right b => literals B b
  | .disj A B,.both a b => literals A a ∪ literals B b

/-- What a family of twins looks like in the drawing: same leaf, no sign,
and the same links. -/
def Family (A : Formula) (g : Graph ι) (p : Multiset ι) (i : ι) : Prop :=
  ∃ w : (FG A).V, (FG A).label w = .one ∧ ((i,false),fmPath A w) ∈ g.vertices ∧
    ∀ u : Token ι, (u,fmPath A w) ∈ g.vertices ∧ Same g (i,false) u ↔ u.2 = false ∧ u.1 ∈ p

lemma Family.left {b : Bool} {p : Multiset ι} (h : Family A g p i) (cg : g.Closed) (ck : k.Closed)
    (d : Disjoint g.support k.support) :
    ∃ w : (FG A).V, (FG A).label w = .one ∧ ((i,false),false :: fmPath A w) ∈ (fork b g k).vertices ∧
      ∀ u : Token ι, (u,false :: fmPath A w) ∈ (fork b g k).vertices ∧
        Same (fork b g k) (i,false) u ↔ u.2 = false ∧ u.1 ∈ p := by
  obtain ⟨w,l,m,h⟩ := h
  refine ⟨w,l,record_left.mpr m,fun u => ?_⟩
  rw [← h u,record_left]
  exact and_congr_right fun n => same_left cg ck d (record_token m) (record_token n)

lemma Family.right {b : Bool} {p : Multiset ι} (h : Family B k p i) (cg : g.Closed) (ck : k.Closed)
    (d : Disjoint g.support k.support) :
    ∃ w : (FG B).V, (FG B).label w = .one ∧ ((i,false),true :: fmPath B w) ∈ (fork b g k).vertices ∧
      ∀ u : Token ι, (u,true :: fmPath B w) ∈ (fork b g k).vertices ∧
        Same (fork b g k) (i,false) u ↔ u.2 = false ∧ u.1 ∈ p := by
  obtain ⟨w,l,m,h⟩ := h
  refine ⟨w,l,record_right.mpr m,fun u => ?_⟩
  rw [← h u,record_right]
  exact and_congr_right fun n => same_right cg ck d (record_token m) (record_token n)

/-- The families are exactly the classes of vertices at one truth leaf with
the same links. -/
theorem family_of_panel {t : Tree ι A} (nd : (extract A t).support.Nodup) {p : Multiset ι}
    (h : p ∈ panels A t) (m : i ∈ p) : Family A (extract A t) p i := by
  induction A with
  | lit => exact h.elim
  | bot => exact Empty.elim t
  | top =>
    obtain rfl : p = _ := h
    have r (u : Token ι) : (u,([] : Path)) ∈ (extract .top t).vertices ↔
        u.2 = false ∧ u.1 ∈ Expansion.terms (α:=ι) t := by
      change (u,([] : Path)) ∈ (collect _ _).vertices ↔ _
      rw [record_collect]
      constructor
      · rintro ⟨a,m,h⟩
        obtain rfl : u = (a,false) := by simpa [point] using h
        exact ⟨rfl,m⟩
      · rintro ⟨h,m⟩
        exact ⟨_,m,by rw [← h]; simp [point]⟩
    have l (u w : Token ι) : ¬ (extract .top t).Linked u w := by
      change ¬ (collect _ _).Linked u w
      rw [linked_collect]
      rintro ⟨a,_,h⟩
      simp [Linked,point] at h
    refine ⟨(),rfl,(r _).mpr ⟨rfl,m⟩,fun u => ?_⟩
    refine (and_iff_left ?_).trans (r u)
    exact fun w => iff_of_false (l _ _) (l _ _)
  | disj A B ha hb =>
    cases t with
    | left a =>
      have nd : (extract A a).support.Nodup := by
        have := nd; change (fork false _ Graph.empty).support.Nodup at this
        simpa using this
      obtain ⟨w,l,m,h⟩ := (ha nd h).left (b:=false) (k:=Graph.empty) (extract_closed _ _) closed_empty
        (Multiset.disjoint_left.mpr fun _ m => Multiset.notMem_zero _ m)
      exact ⟨.inl w,l,m,h⟩
    | right b =>
      have nd : (extract B b).support.Nodup := by
        have := nd; change (fork false Graph.empty _).support.Nodup at this
        simpa using this
      obtain ⟨w,l,m,h⟩ := (hb nd h).right (b:=false) (g:=Graph.empty) closed_empty (extract_closed _ _)
        (Multiset.disjoint_left.mpr fun m _ => (Multiset.notMem_zero _ m).elim)
      exact ⟨.inr w,l,m,h⟩
    | both a b =>
      have nd : ((extract A a).support + (extract B b).support).Nodup := by
        have := nd; change (fork false _ _).support.Nodup at this
        simpa using this
      obtain ⟨n₁,n₂,d⟩ := Multiset.nodup_add.mp nd
      rcases h with h|h
      · obtain ⟨w,l,m,h⟩ := (ha n₁ h).left (b:=false) (extract_closed _ _) (extract_closed _ _) d
        exact ⟨.inl w,l,m,h⟩
      · obtain ⟨w,l,m,h⟩ := (hb n₂ h).right (b:=false) (extract_closed _ _) (extract_closed _ _) d
        exact ⟨.inr w,l,m,h⟩
  | conj A B ha hb =>
    obtain ⟨t',mt,h⟩ := h
    let f : Tree ι A × Tree ι B → Graph ι := fun w => fork true (extract A w.1) (extract B w.2)
    have cl (a) : (f a).Closed := (extract_closed _ _).fork (extract_closed _ _) true
    change (collect (Expansion.terms (α:=Tree ι A × Tree ι B) t) f).support.Nodup at nd
    have nf := summand_nodup nd mt
    rw [show (f t').support = _ from support_fork ..] at nf
    obtain ⟨n₁,n₂,d⟩ := Multiset.nodup_add.mp nf
    -- the class in the summand is the class in the sum
    have lift {s : Path} {p : Multiset ι} (q : Token ι) (mq : q ∈ (f t').support)
        (o : ∃ w ∈ (f t').support, (f t').Linked q w)
        (h : ∀ u : Token ι, (u,s) ∈ (f t').vertices ∧ Same (f t') q u ↔ u.2 = false ∧ u.1 ∈ p)
        (u : Token ι) :
        (u,s) ∈ (extract (.conj A B) t).vertices ∧ Same (extract (.conj A B) t) q u ↔
          u.2 = false ∧ u.1 ∈ p := by
      change (u,s) ∈ (collect _ f).vertices ∧ Same (collect _ f) q u ↔ _
      rw [← h u,record_collect]
      constructor
      · rintro ⟨⟨t'',m'',r⟩,sm⟩
        obtain ⟨w,mw,l⟩ := o
        have k := (sm w).mp ((linked_owner cl nd mt mq).mpr l)
        rw [linked_owner cl nd m'' (record_token r)] at k
        obtain rfl := owner nd m'' mt (PWS.LKStar.Image.closed_link (cl _) k).2 mw
        refine ⟨r,fun w => ?_⟩
        rw [← linked_owner cl nd mt mq,← linked_owner cl nd mt (record_token r)]
        exact sm w
      · rintro ⟨r,sm⟩
        refine ⟨⟨t',mt,r⟩,fun w => ?_⟩
        rw [linked_owner cl nd mt mq,linked_owner cl nd mt (record_token r)]
        exact sm w
    rcases h with h|h
    · obtain ⟨w,l,m,h⟩ := (ha n₁ h).left (b:=true) (extract_closed _ _) (extract_closed _ _) d
      refine ⟨.inl w,l,record_collect.mpr ⟨t',mt,m⟩,lift _ (record_token m) ?_ h⟩
      obtain ⟨x,mx⟩ := extract_nonempty B t'.2
      have ml : (i,false) ∈ (extract A t'.1).support := record_token (record_left.mp m)
      exact ⟨x,by rw [show (f t').support = _ from support_fork ..]; exact Multiset.mem_add.mpr (.inr mx),
        linked_fork.mpr (.inr (.inr ⟨rfl,.inl ⟨ml,mx⟩⟩))⟩
    · obtain ⟨w,l,m,h⟩ := (hb n₂ h).right (b:=true) (extract_closed _ _) (extract_closed _ _) d
      refine ⟨.inr w,l,record_collect.mpr ⟨t',mt,m⟩,lift _ (record_token m) ?_ h⟩
      obtain ⟨x,mx⟩ := extract_nonempty A t'.1
      have ml : (i,false) ∈ (extract B t'.2).support := record_token (record_right.mp m)
      exact ⟨x,by rw [show (f t').support = _ from support_fork ..]; exact Multiset.mem_add.mpr (.inl mx),
        linked_fork.mpr (.inr (.inr ⟨rfl,.inr ⟨mx,ml⟩⟩))⟩

lemma lit_vertex (a : ℕ) (b : Bool) :
    ∃ w : (FG (.lit a b)).V, (FG (.lit a b)).label w ≠ .one ∧ fmPath (.lit a b) w = [] := by
  cases b
  · exact ⟨(),(by simp : Atom.pos a ≠ .one),rfl⟩
  · exact ⟨(),(by simp : Atom.neg a ≠ .one),rfl⟩

/-- Every vertex is over a literal leaf or in some family. -/
theorem sorted {t : Tree ι A} {p : Path} (h : (u,p) ∈ (extract A t).vertices) :
    ∃ w : (FG A).V, fmPath A w = p ∧
      (((FG A).label w ≠ .one ∧ u.1 ∈ literals A t) ∨
        (FG A).label w = .one ∧ u.2 = false ∧ ∃ s ∈ panels A t, u.1 ∈ s) := by
  induction A generalizing p with
  | bot => exact Empty.elim t
  | lit a b =>
    change (u,p) ∈ (collect _ _).vertices at h
    obtain ⟨i,m,h⟩ := record_collect.mp h
    obtain ⟨rfl,rfl⟩ : u = (i,b) ∧ p = [] := by simpa [point] using h
    obtain ⟨w,l,e⟩ := lit_vertex a b
    exact ⟨w,e,.inl ⟨l,m⟩⟩
  | top =>
    change (u,p) ∈ (collect _ _).vertices at h
    obtain ⟨i,m,h⟩ := record_collect.mp h
    obtain ⟨rfl,rfl⟩ : u = (i,false) ∧ p = [] := by simpa [point] using h
    exact ⟨(),rfl,.inr ⟨rfl,rfl,_,rfl,m⟩⟩
  | disj A B ha hb =>
    have split {g k : Graph ι} (h : (u,p) ∈ (fork false g k).vertices) :
        (∃ q, p = false :: q ∧ (u,q) ∈ g.vertices) ∨ ∃ q, p = true :: q ∧ (u,q) ∈ k.vertices := by
      simp only [fork,Multiset.mem_add,Multiset.mem_map,Prod.mk.injEq] at h
      rcases h with ⟨⟨x,q⟩,m,rfl,rfl⟩|⟨⟨x,q⟩,m,rfl,rfl⟩
      · exact .inl ⟨q,rfl,m⟩
      · exact .inr ⟨q,rfl,m⟩
    cases t with
    | left a =>
      rcases split h with ⟨q,rfl,m⟩|⟨q,rfl,m⟩
      · obtain ⟨w,rfl,c⟩ := ha m
        exact ⟨.inl w,rfl,c⟩
      · simp [Graph.empty] at m
    | right b =>
      rcases split h with ⟨q,rfl,m⟩|⟨q,rfl,m⟩
      · simp [Graph.empty] at m
      · obtain ⟨w,rfl,c⟩ := hb m
        exact ⟨.inr w,rfl,c⟩
    | both a b =>
      rcases split h with ⟨q,rfl,m⟩|⟨q,rfl,m⟩
      · obtain ⟨w,rfl,c⟩ := ha m
        exact ⟨.inl w,rfl,c.imp (.imp_right .inl)
          (.imp_right (.imp_right fun ⟨s,m,h⟩ => ⟨s,.inl m,h⟩))⟩
      · obtain ⟨w,rfl,c⟩ := hb m
        exact ⟨.inr w,rfl,c.imp (.imp_right .inr)
          (.imp_right (.imp_right fun ⟨s,m,h⟩ => ⟨s,.inr m,h⟩))⟩
  | conj A B ha hb =>
    change (u,p) ∈ (collect _ _).vertices at h
    obtain ⟨t',mt,h⟩ := record_collect.mp h
    simp only [fork,Multiset.mem_add,Multiset.mem_map,Prod.mk.injEq] at h
    rcases h with ⟨⟨x,q⟩,m,rfl,rfl⟩|⟨⟨x,q⟩,m,rfl,rfl⟩
    · obtain ⟨w,rfl,c⟩ := ha m
      exact ⟨.inl w,rfl,c.imp (.imp_right fun h => ⟨t',mt,.inl h⟩)
        (.imp_right (.imp_right fun ⟨s,m,h⟩ => ⟨s,⟨t',mt,.inl m⟩,h⟩))⟩
    · obtain ⟨w,rfl,c⟩ := hb m
      exact ⟨.inr w,rfl,c.imp (.imp_right fun h => ⟨t',mt,.inr h⟩)
        (.imp_right (.imp_right fun ⟨s,m,h⟩ => ⟨s,⟨t',mt,.inr m⟩,h⟩))⟩

/-- A literal wire has an end over a literal leaf. -/
theorem literal_vertex {t : Tree ι A} (h : i ∈ literals A t) :
    ∃ b, ∃ w : (FG A).V, (FG A).label w ≠ .one ∧ ((i,b),fmPath A w) ∈ (extract A t).vertices := by
  induction A with
  | bot => exact Empty.elim t
  | top => exact h.elim
  | lit a b =>
    obtain ⟨w,l,e⟩ := lit_vertex a b
    exact ⟨b,w,l,record_collect.mpr ⟨i,h,by rw [e]; simp [point]⟩⟩
  | disj A B ha hb =>
    cases t with
    | left a =>
      obtain ⟨b,w,l,m⟩ := ha h
      exact ⟨b,.inl w,l,record_left.mpr m⟩
    | right b =>
      obtain ⟨b,w,l,m⟩ := hb h
      exact ⟨b,.inr w,l,record_right.mpr m⟩
    | both a b =>
      rcases h with h|h
      · obtain ⟨b,w,l,m⟩ := ha h
        exact ⟨b,.inl w,l,record_left.mpr m⟩
      · obtain ⟨b,w,l,m⟩ := hb h
        exact ⟨b,.inr w,l,record_right.mpr m⟩
  | conj A B ha hb =>
    obtain ⟨t',mt,h|h⟩ := h
    · obtain ⟨b,w,l,m⟩ := ha h
      exact ⟨b,.inl w,l,record_collect.mpr ⟨t',mt,record_left.mpr m⟩⟩
    · obtain ⟨b,w,l,m⟩ := hb h
      exact ⟨b,.inr w,l,record_collect.mpr ⟨t',mt,record_right.mpr m⟩⟩

lemma panel_nonempty {t : Tree ι A} {p : Multiset ι} (h : p ∈ panels A t) : ∃ i, i ∈ p := by
  induction A with
  | bot => exact Empty.elim t
  | lit => exact h.elim
  | top =>
    obtain rfl : p = _ := h
    exact Multiset.exists_mem_of_ne_zero (Expansion.nonempty (α:=ι) t)
  | disj A B ha hb =>
    cases t with
    | left => exact ha h
    | right => exact hb h
    | both => exact h.elim ha hb
  | conj A B ha hb =>
    obtain ⟨_,_,h|h⟩ := h
    · exact ha h
    · exact hb h

lemma panel_token {t : Tree ι A} {p : Multiset ι} (h : p ∈ panels A t) (m : i ∈ p) :
    (i,false) ∈ (extract A t).support := by
  induction A with
  | bot => exact Empty.elim t
  | lit => exact h.elim
  | top =>
    obtain rfl : p = _ := h
    exact mem_support_collect.mpr ⟨i,m,by simp [support,point]⟩
  | disj A B ha hb =>
    cases t with
    | left a =>
      change _ ∈ (fork false _ Graph.empty).support
      rw [support_fork]; exact Multiset.mem_add.mpr (.inl (ha h))
    | right b =>
      change _ ∈ (fork false Graph.empty _).support
      rw [support_fork]; exact Multiset.mem_add.mpr (.inr (hb h))
    | both a b =>
      change _ ∈ (fork false _ _).support
      rw [support_fork]; exact Multiset.mem_add.mpr (h.imp ha hb)
  | conj A B ha hb =>
    obtain ⟨t',mt,h⟩ := h
    refine mem_support_collect.mpr ⟨t',mt,?_⟩
    rw [support_fork]; exact Multiset.mem_add.mpr (h.imp ha hb)

/-! ## Choosing one wire of each family -/

/-- K keeps every literal wire and exactly one wire of each family. -/
def Picks (K : Set ι) (t : Tree ι A) : Prop :=
  (∀ i ∈ literals A t, i ∈ K) ∧ ∀ p ∈ panels A t, ∃! i, i ∈ p ∧ i ∈ K

/-- No subtree is erased by such a choice. -/
lemma Picks.touch {t : Tree ι A} (h : Picks K t) : touches K (extract A t) := by
  obtain ⟨u,m⟩ := extract_nonempty A t
  obtain ⟨p,m⟩ := mem_support.mp m
  obtain ⟨w,rfl,⟨_,l⟩|⟨_,_,s,ms,l⟩⟩ := sorted m
  · exact ⟨u,keep_token.mpr ⟨record_token m,h.1 _ l⟩⟩
  · obtain ⟨i,⟨mi,k⟩,_⟩ := h.2 s ms
    exact ⟨(i,false),keep_token.mpr ⟨panel_token ms mi,k⟩⟩

lemma Picks.demand {t : Tree ι A} (h : Picks K t) {p} (m : p ∈ demands A t) :
    touches K p.1 ∧ touches K p.2 := by
  induction A with
  | bot => exact Empty.elim t
  | lit | top => exact m.elim
  | disj A B ha hb =>
    cases t with
    | left => exact ha h m
    | right => exact hb h m
    | both a b =>
      rcases m with m|m
      · exact ha ⟨fun i m => h.1 i (.inl m),fun p m => h.2 p (.inl m)⟩ m
      · exact hb ⟨fun i m => h.1 i (.inr m),fun p m => h.2 p (.inr m)⟩ m
  | conj A B ha hb =>
    obtain ⟨t',mt,m⟩ := m
    have l : Picks K t'.1 := ⟨fun i m => h.1 i ⟨t',mt,.inl m⟩,fun p m => h.2 p ⟨t',mt,.inl m⟩⟩
    have r : Picks K t'.2 := ⟨fun i m => h.1 i ⟨t',mt,.inr m⟩,fun p m => h.2 p ⟨t',mt,.inr m⟩⟩
    rcases m with rfl|m|m
    · exact ⟨l.touch,r.touch⟩
    · exact ha l m
    · exact hb r m

/-- One choice for the whole sequent. -/
def Chooses (K : Set ι) (l : Row ι) : Prop := ∀ v ∈ live l, Picks K v.2

lemma Chooses.balanced {l : Row ι} (h : Chooses K l) : ∀ x ∈ l, Balanced K x := by
  intro x m p d
  cases x with
  | gap => exact d.elim
  | hit v =>
    have k := (h v (List.mem_filterMap.mpr ⟨_,m,rfl⟩)).demand d
    exact iff_of_true k.1 k.2

theorem Chooses.slices {l : Row ι} (h : Chooses K l) : ∃ m, Slices K l m := slices_exist h.balanced

end PWS.LKStar.Units.Structural.Compound
