import ProofsWithoutSyntax.LKStarHughesLinear
import ProofsWithoutSyntax.LKStarHughesMixFree

/-!
# Single copies and couplings

The expansion tree of a port is a single copy of its formula iff the coupling has
exactly one token at every leaf of the port, and an edge between any two leaves that
cross. So this property can be read off a derivation, a coupling or a table.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula Graph Compound
open Image (Annals row strongProof strong_proves core_strong)
open Perm (Addr ASeq Val NetAt PT)
open Compound.Cell

/-! ## Drawings of single copies -/

section Drawings

variable {ι : Type} {A B : Formula} {g k : Graph ι} {u v : Token ι} {p q : Path}

/-- One vertex at every leaf, and all edges between leaves that cross. -/
structure Neat (A : Formula) (g : Graph ι) : Prop where
  all : ∀ {p a}, Spot A p a → ∃ u, (u,p) ∈ g.vertices
  one : ∀ {u v p}, (u,p) ∈ g.vertices → (v,p) ∈ g.vertices → u = v
  adj : ∀ {u v p q}, (u,p) ∈ g.vertices → (v,q) ∈ g.vertices → Cross A p q → g.Linked u v

lemma fork_low {b : Bool} : (u,false :: p) ∈ (fork b g k).vertices ↔ (u,p) ∈ g.vertices := by
  rw [fork_record]
  constructor
  · rintro (⟨q,e,m⟩|⟨q,e,m⟩) <;> cases e
    exact m
  · exact fun m => .inl ⟨p,rfl,m⟩

lemma fork_high {b : Bool} : (u,true :: p) ∈ (fork b g k).vertices ↔ (u,p) ∈ k.vertices := by
  rw [fork_record]
  constructor
  · rintro (⟨q,e,m⟩|⟨q,e,m⟩) <;> cases e
    exact m
  · exact fun m => .inr ⟨p,rfl,m⟩

lemma linked_ends (c : g.Closed) (l : g.Linked u v) : u ∈ g.support ∧ v ∈ g.support :=
  l.elim (fun e => c e) fun e => (c e).symm

lemma Neat.conj (a : Neat A g) (b : Neat B k) : Neat (conj A B) (fork true g k) where
  all := by
    intro p l h
    obtain ⟨_|_,q,rfl,h⟩ := spot_conj.mp h
    · obtain ⟨u,m⟩ := a.all h; exact ⟨u,fork_low.mpr m⟩
    · obtain ⟨u,m⟩ := b.all h; exact ⟨u,fork_high.mpr m⟩
  one := by
    intro u v p m n
    rcases fork_record.mp m with ⟨q,rfl,m'⟩|⟨q,rfl,m'⟩
    · exact a.one m' (fork_low.mp n)
    · exact b.one m' (fork_high.mp n)
  adj := by
    intro u v p q m n h
    rw [linked_fork]
    rcases fork_record.mp m with ⟨p,rfl,m'⟩|⟨p,rfl,m'⟩ <;>
      rcases fork_record.mp n with ⟨q,rfl,n'⟩|⟨q,rfl,n'⟩
    · exact .inl (a.adj m' n' h)
    · exact .inr (.inr ⟨rfl,.inl ⟨support_of m',support_of n'⟩⟩)
    · exact .inr (.inr ⟨rfl,.inr ⟨support_of n',support_of m'⟩⟩)
    · exact .inr (.inl (b.adj m' n' h))

lemma Neat.disj (a : Neat A g) (b : Neat B k) : Neat (disj A B) (fork false g k) where
  all := by
    intro p l h
    obtain ⟨_|_,q,rfl,h⟩ := spot_disj.mp h
    · obtain ⟨u,m⟩ := a.all h; exact ⟨u,fork_low.mpr m⟩
    · obtain ⟨u,m⟩ := b.all h; exact ⟨u,fork_high.mpr m⟩
  one := by
    intro u v p m n
    rcases fork_record.mp m with ⟨q,rfl,m'⟩|⟨q,rfl,m'⟩
    · exact a.one m' (fork_low.mp n)
    · exact b.one m' (fork_high.mp n)
  adj := by
    intro u v p q m n h
    rw [linked_fork]
    rcases fork_record.mp m with ⟨p,rfl,m'⟩|⟨p,rfl,m'⟩ <;>
      rcases fork_record.mp n with ⟨q,rfl,n'⟩|⟨q,rfl,n'⟩
    · exact .inl (a.adj m' n' h)
    · exact h.elim
    · exact h.elim
    · exact .inr (.inl (b.adj m' n' h))

lemma one_of_map {α β : Type} {e : Expansion α} {f : α → β} {b : β}
    (h : e.map f = Expansion.one b) : ∃ a, e = Expansion.one a ∧ f a = b := by
  obtain ⟨a,m,k⟩ := Multiset.map_eq_singleton.mp (congrArg Expansion.terms h)
  exact ⟨a,terms_ext m,k⟩

/-- The drawing of a single copy. -/
lemma whole_neat {A : Formula} {t : Tree ι A}
    (h : Tree.rename (fun _ => ()) A t = whole A) : Neat A (extract A t) := by
  induction A with
  | lit x s =>
    obtain ⟨n,rfl,_⟩ := one_of_map h
    have key {u : Token ι} {p : Path} :
        (u,p) ∈ (extract (lit x s) (Expansion.one n : Expansion ι)).vertices ↔
          u = (n,s) ∧ p = [] := by
      simp [extract,Expansion.one,Graph.point]
    refine ⟨fun {p a} h => ?_,fun m n => ?_,fun m n h => h.elim⟩
    · cases p with
      | nil => exact ⟨_,key.mpr ⟨rfl,rfl⟩⟩
      | cons => exact h.elim
    · rw [(key.mp m).1,(key.mp n).1]
  | conj A B i j =>
    obtain ⟨⟨a,b⟩,rfl,e⟩ := one_of_map h
    have : extract (conj A B) (Expansion.one (a,b) : Expansion (Tree ι A × Tree ι B)) =
        fork true (extract A a) (extract B b) := collect_one _ _
    rw [this]
    exact (i (congrArg Prod.fst e)).conj (j (congrArg Prod.snd e))
  | disj A B i j =>
    cases t with
    | left l => cases h
    | right r => cases h
    | both l r =>
      obtain ⟨a,b⟩ := OrTree.both.inj h
      exact (i a).disj (j b)

lemma singleton_of {α : Type} {m : Multiset α} (n : m ≠ 0) (h : ∀ a b r, m ≠ a ::ₘ b ::ₘ r) :
    ∃ a, m = {a} := by
  obtain ⟨a,ha⟩ := Multiset.exists_mem_of_ne_zero n
  obtain ⟨r,rfl⟩ := Multiset.exists_cons_of_mem ha
  by_cases e : r = 0
  · subst e; exact ⟨a,rfl⟩
  · obtain ⟨b,hb⟩ := Multiset.exists_mem_of_ne_zero e
    obtain ⟨r,rfl⟩ := Multiset.exists_cons_of_mem hb
    exact (h a b r rfl).elim

/-- Conversely, such a drawing comes from a single copy. -/
lemma neat_whole {A : Formula} {t : Tree ι A} (nd : (extract A t).support.Nodup)
    (h : Neat A (extract A t)) : Tree.rename (fun _ => ()) A t = whole A := by
  induction A with
  | lit x s =>
    obtain ⟨m,ne⟩ := t
    obtain ⟨n,rfl⟩ := singleton_of ne (by
      rintro a b r rfl
      have key (c : ι) (e : c ∈ a ::ₘ b ::ₘ r) :
          ((c,s),[]) ∈ (extract (lit x s) (⟨_,ne⟩ : Expansion ι)).vertices :=
        Multiset.mem_bind.mpr ⟨c,e,by simp [Graph.point]⟩
      have e := congrArg Prod.fst (h.one (key a (by simp)) (key b (by simp)))
      simp [extract,Graph.support,Graph.collect,Graph.point] at nd
      exact nd.1.1 e)
    exact terms_ext rfl
  | conj A B i j =>
    obtain ⟨m,ne⟩ := t
    obtain ⟨⟨a,b⟩,rfl⟩ := singleton_of ne (by
      rintro ⟨a,b⟩ ⟨c,d⟩ r rfl
      let F := fun w : Tree ι A × Tree ι B => fork true (extract A w.1) (extract B w.2)
      have eq : extract (conj A B) (⟨_,ne⟩ : Expansion (Tree ι A × Tree ι B)) =
          (F (a,b)).merge ((F (c,d)).merge (collect r F)) := by
        rw [← collect_cons,← collect_cons]; rfl
      rw [eq] at nd h
      rw [support_merge,support_merge] at nd
      obtain ⟨-,-,sep⟩ := Multiset.nodup_add.mp nd
      have sep {u : Token ι} (x : u ∈ (F (a,b)).support)
          (y : u ∈ (F (c,d)).support ∨ u ∈ (collect r F).support) : False :=
        Multiset.disjoint_left.mp sep x (Multiset.mem_add.mpr y)
      obtain ⟨-,sep',-⟩ := Multiset.nodup_add.mp (Multiset.nodup_add.mp nd).2.1
      obtain ⟨u,mu⟩ := extract_nonempty A a
      obtain ⟨v,mv⟩ := extract_nonempty B d
      obtain ⟨p,mu'⟩ := mem_support.mp mu
      obtain ⟨q,mv'⟩ := mem_support.mp mv
      have hu : (u,false :: p) ∈ (F (a,b)).vertices := fork_low.mpr mu'
      have hv : (v,true :: q) ∈ (F (c,d)).vertices := fork_high.mpr mv'
      have cl (w) : (F w).Closed := (extract_closed A w.1).fork (extract_closed B w.2) true
      have l := h.adj (Multiset.mem_add.mpr (.inl hu))
        (Multiset.mem_add.mpr (.inr (Multiset.mem_add.mpr (.inl hv))))
        (show Cross (conj A B) (false :: p) (true :: q) from ⟨record_spot a mu',record_spot d mv'⟩)
      rw [linked_merge,linked_merge] at l
      rcases l with l|l|l
      · exact sep (linked_ends (cl _) l).2 (.inl (support_of hv))
      · exact sep (support_of hu) (.inl (linked_ends (cl _) l).1)
      · refine sep (support_of hu) (.inr ?_)
        rcases l with l|l
        · obtain ⟨w,mw,e⟩ := Multiset.mem_bind.mp l
          exact mem_support_collect.mpr ⟨w,mw,(cl w e).1⟩
        · obtain ⟨w,mw,e⟩ := Multiset.mem_bind.mp l
          exact mem_support_collect.mpr ⟨w,mw,(cl w e).2⟩)
    have eq : extract (conj A B) (⟨{(a,b)},ne⟩ : Expansion (Tree ι A × Tree ι B)) =
        fork true (extract A a) (extract B b) := collect_one _ _
    rw [eq] at nd h
    rw [support_fork] at nd
    obtain ⟨n₁,n₂,sep⟩ := Multiset.nodup_add.mp nd
    have a₁ : Neat A (extract A a) := by
      refine ⟨fun s => ?_,fun m n => h.one (fork_low.mpr m) (fork_low.mpr n),fun m n c => ?_⟩
      · obtain ⟨u,m⟩ := h.all (p:=false :: _) (spot_conj.mpr ⟨false,_,rfl,s⟩)
        exact ⟨u,fork_low.mp m⟩
      · have l := h.adj (fork_low.mpr m) (fork_low.mpr n) (show Cross (conj A B) _ _ from c)
        rw [linked_fork] at l
        rcases l with l|l|⟨_,l|l⟩
        · exact l
        · exact (Multiset.disjoint_left.mp sep (support_of m)
            (linked_ends (extract_closed _ _) l).1).elim
        · exact (Multiset.disjoint_left.mp sep (support_of n) l.2).elim
        · exact (Multiset.disjoint_left.mp sep (support_of m) l.2).elim
    have a₂ : Neat B (extract B b) := by
      refine ⟨fun s => ?_,fun m n => h.one (fork_high.mpr m) (fork_high.mpr n),fun m n c => ?_⟩
      · obtain ⟨u,m⟩ := h.all (p:=true :: _) (spot_conj.mpr ⟨true,_,rfl,s⟩)
        exact ⟨u,fork_high.mp m⟩
      · have l := h.adj (fork_high.mpr m) (fork_high.mpr n) (show Cross (conj A B) _ _ from c)
        rw [linked_fork] at l
        rcases l with l|l|⟨_,l|l⟩
        · exact (Multiset.disjoint_left.mp sep
            (linked_ends (extract_closed _ _) l).1 (support_of m)).elim
        · exact l
        · exact (Multiset.disjoint_left.mp sep l.1 (support_of m)).elim
        · exact (Multiset.disjoint_left.mp sep l.1 (support_of n)).elim
    exact terms_ext (congrArg (fun p => ({p} : Multiset _)) (Prod.ext (i n₁ a₁) (j n₂ a₂)))
  | disj A B i j =>
    cases t with
    | left l =>
      obtain ⟨p,_,s⟩ := spot_exists B
      obtain ⟨u,m⟩ := h.all (p:=true :: p) (spot_disj.mpr ⟨true,_,rfl,s⟩)
      exact (Multiset.notMem_zero _ (fork_high.mp m)).elim
    | right r =>
      obtain ⟨p,_,s⟩ := spot_exists A
      obtain ⟨u,m⟩ := h.all (p:=false :: p) (spot_disj.mpr ⟨false,_,rfl,s⟩)
      exact (Multiset.notMem_zero _ (fork_low.mp m)).elim
    | both a b =>
      have eq : extract (disj A B) (OrTree.both a b) =
          fork false (extract A a) (extract B b) := rfl
      rw [eq] at nd h
      rw [support_fork] at nd
      obtain ⟨n₁,n₂,sep⟩ := Multiset.nodup_add.mp nd
      have a₁ : Neat A (extract A a) := by
        refine ⟨fun s => ?_,fun m n => h.one (fork_low.mpr m) (fork_low.mpr n),fun m n c => ?_⟩
        · obtain ⟨u,m⟩ := h.all (p:=false :: _) (spot_disj.mpr ⟨false,_,rfl,s⟩)
          exact ⟨u,fork_low.mp m⟩
        · have l := h.adj (fork_low.mpr m) (fork_low.mpr n) (show Cross (disj A B) _ _ from c)
          rw [linked_fork] at l
          rcases l with l|l|⟨e,_⟩
          · exact l
          · exact (Multiset.disjoint_left.mp sep (support_of m)
              (linked_ends (extract_closed _ _) l).1).elim
          · cases e
      have a₂ : Neat B (extract B b) := by
        refine ⟨fun s => ?_,fun m n => h.one (fork_high.mpr m) (fork_high.mpr n),fun m n c => ?_⟩
        · obtain ⟨u,m⟩ := h.all (p:=true :: _) (spot_disj.mpr ⟨true,_,rfl,s⟩)
          exact ⟨u,fork_high.mp m⟩
        · have l := h.adj (fork_high.mpr m) (fork_high.mpr n) (show Cross (disj A B) _ _ from c)
          rw [linked_fork] at l
          rcases l with l|l|⟨e,_⟩
          · exact (Multiset.disjoint_left.mp sep
              (linked_ends (extract_closed _ _) l).1 (support_of m)).elim
          · exact l
          · cases e
      exact congrArg₂ OrTree.both (i n₁ a₁) (j n₂ a₂)

end Drawings

/-! ## The coupling of a drawn proof -/

variable {Γ : ASeq} {X : Annals Γ} {N : NetAt ℕ} {i z : Addr} {A : Formula} {p : Path}

/-- The drawing N shown on the tokens of the coupling. -/
structure Drawn (X : Annals Γ) (N : NetAt ℕ) (e : Vertices N ≃ Token (ofAnnals X).ι) : Prop where
  adj : ∀ u v, Weak.Edge (Perm.E N) u.val v.val ↔ (ofAnnals X).C.Adj (e u) (e v)
  link : ∀ u v, u.val.1 = v.val.1 ↔ (e u).1 = (e v).1
  loc : ∀ u z p, Weak.Record (Perm.E N) u.val z p ↔ (ofAnnals X).loc (e u) = (z,p)

lemma picture_drawn (h : Picture X N) : ∃ e, Drawn X N e := by
  obtain ⟨e,adj,col,rec⟩ := h
  obtain ⟨φ,adj',col',over⟩ := ofAnnals_data X
  let ψ : X.W ≃ Token (ofAnnals X).ι := φ.symm
  have key (w : X.W) : (ofAnnals X).loc (ψ w) = Hughes.loc (X.h w) := by
    rw [← (ofAnnals X).site_loc]
    refine congrArg Hughes.loc ((over (ψ w)).symm.trans (congrArg X.h ?_))
    exact φ.apply_symm_apply w
  refine ⟨e.trans ψ,fun u v => (adj u v).trans ?_,fun u v => (col u v).trans ?_,fun u z p =>
    (rec u z p).trans ?_⟩
  · refine Iff.trans ?_ (adj' (ψ (e u)) (ψ (e v))).symm
    rw [show φ (ψ (e u)) = e u from φ.apply_symm_apply _,
      show φ (ψ (e v)) = e v from φ.apply_symm_apply _]
    exact Iff.rfl
  · refine Iff.trans ?_ (col' (ψ (e u)) (ψ (e v))).symm
    rw [show φ (ψ (e u)) = e u from φ.apply_symm_apply _,
      show φ (ψ (e v)) = e v from φ.apply_symm_apply _]
    exact Iff.rfl
  · change _ ↔ (ofAnnals X).loc (ψ (e u)) = _
    rw [key]
    exact ⟨fun h => Prod.ext h.1 h.2,fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩⟩

lemma record_at {x : Slot} (h : N z = x.val) {u : Token ℕ} :
    Weak.Record (Perm.E N) u z p ↔ (u,p) ∈ x.draw.vertices := by
  unfold Weak.Record Perm.E
  rw [h]
  cases x with
  | gap A => simp [Cell.val,Cell.draw,Graph.empty]
  | hit v => simp [Cell.val,Cell.draw]; rfl

lemma used_of {x : Slot} (h : N z = x.val) {u : Token ℕ} (m : (u,p) ∈ x.draw.vertices) :
    Image.Used N u := by
  refine ⟨z,?_⟩
  unfold Perm.toksAt
  rw [h]
  cases x with
  | gap A => exact (Multiset.notMem_zero _ m).elim
  | hit v => exact support_of m

namespace Drawn

variable {e : Vertices N ≃ Token (ofAnnals X).ι} {x : Slot}

/-- A record of the slot at z as a token, and back. -/
lemma token (d : Drawn X N e) (h : N z = x.val) {u : Token ℕ} (m : (u,p) ∈ x.draw.vertices) :
    (ofAnnals X).loc (e ⟨u,used_of h m⟩) = (z,p) := (d.loc _ _ _).mp ((record_at h).mpr m)

lemma source (d : Drawn X N e) (h : N z = x.val) {w : Token (ofAnnals X).ι}
    (l : (ofAnnals X).loc w = (z,p)) : ((e.symm w).val,p) ∈ x.draw.vertices := by
  refine (record_at h).mp ((d.loc _ _ _).mpr ?_)
  rwa [Equiv.apply_symm_apply]

/-- Two tokens at the root z have an edge iff the slot at z has one. -/
lemma linked (d : Drawn X N e) (h : N z = x.val) {u v : Token (ofAnnals X).ι}
    (a : ((ofAnnals X).loc u).1 = z) :
    (ofAnnals X).C.Adj u v ↔ x.draw.Linked (e.symm u).val (e.symm v).val := by
  have at_ {g : Graph ℕ} : Perm.E N z = some g ↔ ∃ w, x = hit w ∧ extract w.1 w.2 = g := by
    unfold Perm.E
    rw [h]
    cases x with
    | gap A => simp [Cell.val]
    | hit v => simp [Cell.val]
  have k := d.adj (e.symm u) (e.symm v)
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at k
  rw [← k]
  constructor
  · rintro ⟨z',g,m,l⟩
    obtain ⟨w,n,f⟩ := Option.map_eq_some_iff.mp m
    subst f
    obtain ⟨p,r⟩ := mem_support.mp (linked_ends (extract_closed _ _) l).1
    have t := (d.loc (e.symm u) z' p).mp ⟨_,m,r⟩
    rw [Equiv.apply_symm_apply] at t
    obtain rfl : z' = z := (congrArg Prod.fst t).symm.trans a
    obtain ⟨w',rfl,f⟩ := at_.mp m
    change (extract w'.1 w'.2).Linked _ _
    rw [f]; exact l
  · intro l
    cases x with
    | gap A => exact (l.elim (Multiset.notMem_zero _) (Multiset.notMem_zero _)).elim
    | hit w => exact ⟨z,_,at_.mpr ⟨w,rfl,rfl⟩,l⟩

end Drawn

/-! ## Single copies on couplings -/

namespace Linking

variable {Y Z : Linking Γ}

/-- The root i carries a single copy of A. -/
structure Lone (Y : Linking Γ) (i : Addr) (A : Formula) : Prop where
  all : ∀ {p a}, Spot A p a → ∃ u, Y.loc u = (i,p)
  one : ∀ {u v p}, Y.loc u = (i,p) → Y.loc v = (i,p) → u = v
  adj : ∀ {u v p q}, Y.loc u = (i,p) → Y.loc v = (i,q) → Cross A p q → Y.C.Adj u v

lemma Lone.iso (h : Y.Lone i A) (k : Y.Iso Z) : Z.Lone i A := by
  obtain ⟨f,a,l⟩ := k.symm
  have inj {u v : Token Z.ι} (e : (f u.1,u.2) = (f v.1,v.2)) : u = v :=
    Prod.ext (f.injective (congrArg Prod.fst e)) (congrArg Prod.snd e :)
  refine ⟨fun s => ?_,fun m n => ?_,fun m n c => ?_⟩
  · obtain ⟨u,e⟩ := h.all s
    refine ⟨(f.symm u.1,u.2),?_⟩
    rw [← l]
    simpa using e
  · exact inj (h.one ((l _).trans m) ((l _).trans n))
  · exact (a _ _).mpr (h.adj ((l _).trans m) ((l _).trans n) c)

end Linking

lemma drawn_lone {x : Slot} {e : Vertices N ≃ Token (ofAnnals X).ι} (d : Drawn X N e)
    (h : N i = x.val) (n : x.draw.support.Nodup) (t : x.ty = A) :
    Whole x ↔ (ofAnnals X).Lone i A := by
  subst t
  constructor
  · intro w
    cases x with
    | gap A => cases w
    | hit v =>
      have k : Neat v.1 (extract v.1 v.2) :=
        whole_neat (eq_of_heq (Sigma.mk.inj (Cell.hit.inj w)).2)
      refine ⟨fun s => ?_,fun a b => ?_,fun a b c => ?_⟩
      · obtain ⟨u,m⟩ := k.all s
        exact ⟨_,d.token (x:=hit v) h m⟩
      · exact e.symm.injective (Subtype.ext (k.one (d.source h a) (d.source h b)))
      · exact (d.linked h (congrArg Prod.fst a)).mpr (k.adj (d.source h a) (d.source h b) c)
  · intro k
    cases x with
    | gap A =>
      obtain ⟨p,a,s⟩ := spot_exists A
      obtain ⟨u,l⟩ := k.all s
      exact (Multiset.notMem_zero _ (d.source h l)).elim
    | hit v =>
      refine congrArg (fun t => hit ⟨v.1,t⟩) (neat_whole n ⟨fun s => ?_,fun a b => ?_,
        fun {u v p q} a b c => ?_⟩)
      · obtain ⟨u,l⟩ := k.all s
        exact ⟨_,d.source h l⟩
      · have := k.one (d.token (x:=hit v) h a) (d.token (x:=hit v) h b)
        exact congrArg Subtype.val (e.injective this)
      · have r := (d.linked h (congrArg Prod.fst (d.token h a))).mp
          (k.adj (d.token h a) (d.token h b) c)
        rwa [Equiv.symm_apply_apply,Equiv.symm_apply_apply] at r

lemma view_lone {zs : List Addr} {x : Slot} {l : Rows} (v : View X (i :: zs) (x :: l))
    (s : Compound.Sound (x :: l)) (h : Γ i = some A) : Whole x ↔ (ofAnnals X).Lone i A := by
  obtain ⟨f,N,d,k⟩ := v
  obtain ⟨e,k⟩ := picture_drawn k
  have nd := s.nd
  rw [ends_cons] at nd
  exact drawn_lone k (List.cons.inj d.slots).1 (Multiset.nodup_add.mp nd).1
    (Option.some.inj ((List.cons.inj f).1.symm.trans h))

/-- A port is a single copy iff the coupling shows one. -/
theorem single_of_lone (h : Γ i = some A) (k : (ofAnnals X).Lone i A) : Single X i :=
  fun _ _ _ v _ s => (view_lone v s h).mpr k

theorem single_iff (t : Compound.Target Γ) (h : Γ i = some A) (j : Image.JoinOK X) :
    Single X i ↔ (ofAnnals X).Lone i A := by
  refine ⟨fun s => ?_,single_of_lone h⟩
  obtain ⟨zs,e⟩ := enumerate_first t h
  obtain ⟨l,v,g⟩ := present t.inc e j
  cases l with
  | nil => exact absurd (congrArg List.length v.1) (by simp [ctx])
  | cons x l => exact (view_lone v g h).mp (s v e.1 g)

/-! ## Derivations -/

/-- A derivation whose annotation has a single copy at i. -/
theorem strong_lone {t : PT} (h : Perm.Proves t Γ) {f : t.Wire → ℕ} (inj : Function.Injective f)
    {v : Val ℕ} (e : Perm.annotate t f i = some v) (w : Whole (hit v)) :
    (ofAnnals (strongProof h)).Lone i v.1 := by
  obtain ⟨φ,d⟩ := picture_drawn (picture_core (strong_proves h) (core_strong h.1) inj)
  have nd : (hit v).draw.support.Nodup := by
    have := (Perm.distinct_annotate h.1 inj).nodup i
    unfold Perm.toksAt at this
    rw [e] at this
    exact this
  exact (drawn_lone (x:=hit v) d e nd rfl).mp w

end PWS.LKStar.Hughes
