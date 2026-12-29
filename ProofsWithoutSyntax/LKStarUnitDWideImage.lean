import ProofsWithoutSyntax.LKStarUnitDWideSeq

/-! G7d. Necessity on arbitrary raw trees inducing their part of the graph. -/

namespace PWS.LKStar.Units.Structural.Wide

local instance : Policy := wide
open PWS.LKStar.Units.Image (Site Annals Signing Matches Table Rows row JoinOK Covers shape signing)

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Image

variable {ι : Type} {A B : Formula} {G : SimpleGraph (Token ι)}
  {g k : Graph ι}

abbrev Check {V : Type} (G : SimpleGraph V) (A : Formula) (P : V → Path → Prop) :=
  Test G (shape A) P

lemma check_empty (A : Formula) (G : SimpleGraph (Token ι)) :
    Check G A (recs Graph.empty) := test_empty _ _

lemma check_tensor (parts : Parts G g k true) (ne : g.Active) (nk : k.Active)
    (a : Check G A (recs g)) (b : Check G B (recs k)) :
    Check G (conj A B) (recs (fork true g k)) := by
  exact test_tensor parts ne nk a b

lemma check_collect {α : Type} {f : α → Graph ι} (cf : ∀ a, (f a).Closed)
    (t : ∀ a, Piece G (f a) → Check G (conj A B) (recs (f a))) {s : Multiset α}
    (w : Piece G (collect s f)) : Check G (conj A B) (recs (collect s f)) := by
  induction s using Multiset.induction_on with
  | empty => simpa [collect,Graph.empty] using check_empty (conj A B) G
  | cons a s ih =>
    rw [collect_cons] at w ⊢
    have u := (piece_merge (cf a) (Closed.collect cf)).mp w
    have l := t a u.left
    have r := ih u.right
    exact test_merge u l r

lemma check_disj (a : Check G A (recs g)) (b : Check G B (recs k)) :
    Check G (disj A B) (recs (fork false g k)) := by
  rw [Check,shape,Test,down_left,down_right]
  exact ⟨a,b⟩

theorem check_extract {t : Tree ι A} (p : Piece G (extract A t)) :
    Check G A (recs (extract A t)) := by
  induction A with
  | lit | top => trivial
  | bot => exact Empty.elim t
  | disj A B ih ik =>
    cases t with
    | left a =>
      rw [extract] at p ⊢
      have l := (piece_fork (extract_closed A a) closed_empty).mp p
      exact check_disj (ih l.left) (check_empty B G)
    | right b =>
      rw [extract] at p ⊢
      have l := (piece_fork closed_empty (extract_closed B b)).mp p
      exact check_disj (check_empty A G) (ik l.right)
    | both a b =>
      rw [extract] at p ⊢
      have l := (piece_fork (extract_closed A a) (extract_closed B b)).mp p
      exact check_disj (ih l.left) (ik l.right)
  | conj A B ih ik =>
    rw [extract] at p ⊢
    apply check_collect (α := Tree ι A × Tree ι B)
      (fun w => (extract_closed A w.1).fork (extract_closed B w.2) true) _ p
    rintro ⟨a,b⟩ h
    have q := (piece_fork (extract_closed A a) (extract_closed B b)).mp h
    obtain ⟨x,m,y,n,_⟩ := witness_both (A := A) (B := B) (a,b)
    exact check_tensor q ⟨x,m⟩ ⟨y,n⟩ (ih q.left) (ik q.right)

end PWS.LKStar.Units.Structural.Wide

namespace PWS.LKStar.Units.Structural.Wide

local instance : Policy := wide
open PWS.LKStar.Units.Image (Site Annals Signing Matches Table Rows row JoinOK Covers shape signing)

open PWS.LKStar.Units.Formula Graph

variable {ι : Type} {A B : Formula} {name : ι → Option ℕ}
  {G : SimpleGraph (Token ι)} {P Q : Token ι → Path → Prop}
  {g k : Graph ι} {u v : Token ι} {s : Path} {b : Bool}

open PWS.LKStar.Image

def Recovers (G : SimpleGraph (Token ι)) (P : Token ι → Path → Prop) (A : Formula) :=
  ∃ t : Tree ι A, Represents G P (extract A t)

lemma recover_none (h : ¬ (hit P).Nonempty) : Represents G P Graph.empty := by
  refine ⟨?_,piece_empty _⟩
  funext u s
  have m : ¬ P u s := fun t => h ⟨u,s,t⟩
  simp [recs,Graph.empty,m]

lemma recover_contract {S : Set (Token ι)} (c : Contractible A)
    (d : ClosedIn G (hit P) S)
    (left : Recovers G (keepOn P S) A) (right : Recovers G (keepOn P Sᶜ) A) :
    Recovers G P A := by
  obtain ⟨a,r⟩ := left
  obtain ⟨b,q⟩ := right
  have j := r.join q (extract_closed A a) (extract_closed A b)
    (by simp only [hit_keep,Set.mem_compl_iff]; tauto) (by
      simp only [hit_keep,Set.mem_compl_iff]
      rintro u ⟨us,hu⟩ v ⟨vs,hv⟩ e
      exact vs (d hu hv e us))
  have eq : combine (keepOn P S) (keepOn P Sᶜ) = P := by
    funext u s
    simp only [combine,keepOn,Set.mem_compl_iff]
    apply propext
    tauto
  rw [eq] at j
  refine ⟨contract c a b,?_⟩
  change Represents G P (graph ⟨A,contract c a b⟩)
  rwa [graph_ctr]

def OnePart (G : SimpleGraph (Token ι)) (P : Token ι → Path → Prop) :=
  ∀ x ∈ hit P, ∀ y ∈ hit P, Together G (hit P) x y

/-- Recursively extract the components at a contractible formula. Restriction
to a whole component keeps every test deeper in the formula valid. -/
lemma by_components [Finite ι] (c : Contractible A)
    (step : ∀ Q, Rows name G Q A → Check G A Q → (hit Q).Nonempty → OnePart G Q →
      Recovers G Q A)
    (h : Rows name G P A) (t : Check G A P) (ne : (hit P).Nonempty) : Recovers G P A := by
  classical
  suffices ∀ n, ∀ P, (hit P).ncard = n → Rows name G P A → Check G A P →
      (hit P).Nonempty → Recovers G P A from this _ _ rfl h t ne
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Q eq j test active
    by_cases one : OnePart G Q
    · exact step Q j test active one
    unfold OnePart at one
    push Not at one
    obtain ⟨x,m,y,k,r⟩ := one
    let S := {w | Together G (hit Q) x w}
    have d : ClosedIn G (hit Q) S :=
      fun u v a b e (w : Together G (hit Q) x u) =>
        w.trans (fun _ z => z a b e)
    have sx : x ∈ S := Together.refl _ _ _
    have sy : y ∉ S := r
    have go (D : Set (Token ι)) (closed : ClosedIn G (hit Q) D)
        {u v} (a : u ∈ hit Q) (b : v ∈ hit Q) (du : u ∈ D) (dv : v ∉ D) :
        Recovers G (keepOn Q D) A := by
      have lt : hit (keepOn Q D) ⊂ hit Q :=
        ⟨fun _ k => (hit_keep.mp k).2,fun inc => dv (hit_keep.mp (inc b)).1⟩
      exact ih _ ((Set.ncard_lt_ncard lt).trans_eq eq) _ rfl (j.keep D)
        (test.keep closed) ⟨u,hit_keep.mpr ⟨du,a⟩⟩
    exact recover_contract c d (go S d m k sx sy)
      (go Sᶜ d.compl k m sy (fun g => g sx))

lemma recover_atom {a : ℕ} (h : Rows name G P (lit a b))
    (ne : (hit P).Nonempty) (one : OnePart G P) : Recovers G P (lit a b) := by
  have empty (x y) (m : x ∈ hit P) (n : y ∈ hit P) : ¬ G.Adj x y := by
    obtain ⟨s,d⟩ := m
    obtain ⟨t,e⟩ := n
    obtain ⟨u,rfl,_⟩ := h.typed d
    obtain ⟨v,rfl,_⟩ := h.typed e
    intro r
    have eq : u = v := by cases b <;> exact Subsingleton.elim (α := Unit) _ _
    subst v
    exact (FG (lit a b)).G.irrefl (h.hom d e r)
  obtain ⟨⟨i,s⟩,path,m⟩ := ne
  have only (x) (mx : x ∈ hit P) : x = (i,s) :=
    one (i,s) ⟨path,m⟩ x mx {(i,s)}
      (fun u v a b e => (empty u v a b e).elim) rfl
  obtain ⟨w,rfl,eq,_⟩ := h.typed m
  have sb : s = b := by
    cases b <;> cases s <;> first | rfl | (cases e : name i <;> simp [unitLabel,e] at eq <;> cases eq)
  subst s
  refine ⟨(Expansion.one i : Expansion ι),?_⟩
  change Represents G P (graph (atom a b i))
  rw [graph_atom]
  constructor
  · funext u t
    simp only [recs,point,Multiset.mem_singleton,Prod.mk.injEq]
    apply propext
    constructor
    · rintro ⟨rfl,rfl⟩
      exact m
    · intro e
      have a := only u ⟨t,e⟩
      subst u
      exact ⟨rfl,h.single e m⟩
  · constructor
    · simp [point,support]
    · simp only [support,point,Multiset.map_singleton,Multiset.mem_singleton]
      rintro u v rfl rfl
      simp [Linked]

lemma recover_truth (h : Rows name G P top) (one : OnePart G P)
    (ne : (hit P).Nonempty) : Recovers G P top := by
  obtain ⟨⟨i,s⟩,path,m⟩ := ne
  obtain ⟨w,rfl,eq,live⟩ := h.typed m
  have sb : s = false := by
    change Atom.one = unitLabel name (i,s) at eq
    cases s <;> cases e : name i <;> simp [unitLabel,e,hasEnd] at eq live ⊢
  subst s
  have only (x) (mx : x ∈ hit P) : x = (i,false) := by
    apply one (i,false) ⟨_,m⟩ x mx {(i,false)} _ rfl
    intro u v a b e
    obtain ⟨s,d⟩ := a
    obtain ⟨t,k⟩ := b
    obtain ⟨u,rfl,_⟩ := h.typed d
    obtain ⟨v,rfl,_⟩ := h.typed k
    have eq : u = v := @Subsingleton.elim Unit _ _ _
    subst v
    exact ((FG top).G.irrefl (h.hom d k e)).elim
  refine ⟨(Expansion.one i : Expansion ι),?_⟩
  change Represents G P (graph (truth i))
  have eq : graph (truth i) = point i false := by
    simp only [graph,truth,extract,Expansion.one,collect_one]
  rw [eq]
  constructor
  · funext u t
    simp only [recs,point,Multiset.mem_singleton,Prod.mk.injEq]
    apply propext
    constructor
    · rintro ⟨rfl,rfl⟩
      exact m
    · intro e
      have a := only u ⟨t,e⟩
      subst u
      exact ⟨rfl,h.single e m⟩
  · constructor
    · simp [point,support]
    · simp only [support,point,Multiset.map_singleton,Multiset.mem_singleton]
      rintro u v rfl rfl
      simp [Linked]

lemma recover_tensor {X Y : LGraph ℕ} {f : X.V → Path} {j : Y.V → Path}
    (h : Table name G P (connect true X Y) (splitPath f j)) (test : Join G P)
    (ne : (hit P).Nonempty) (one : OnePart G P) :
    (hit (down P false)).Nonempty ∧ (hit (down P true)).Nonempty ∧
    ∀ x ∈ hit (down P false), ∀ y ∈ hit (down P true), G.Adj x y ↔ true = true := by
  have both : (hit (down P false)).Nonempty ∧ (hit (down P true)).Nonempty := by
    rcases h.step ne with ⟨x,m⟩|⟨x,m⟩
    · obtain ⟨y,n,_⟩ := test.crosses false x m
      exact ⟨⟨x,m⟩,y,n⟩
    · obtain ⟨y,n,_⟩ := test.crosses true x m
      exact ⟨⟨y,n⟩,x,m⟩
  exact ⟨both.1,both.2,fun x m y n =>
    iff_of_true (test.full x m y n (one x (hit_down m) y (hit_down n))) rfl⟩

/-- Recover a typed expansion tree from a finite labelled graph at one hit root. -/
theorem recover [Finite ι] (h : Rows name G P A) (t : Check G A P) (ne : (hit P).Nonempty) :
    Recovers G P A := by
  induction A generalizing P with
  | top => exact by_components (.truth rfl) (fun _ h _ n k => recover_truth h k n) h t ne
  | bot =>
    obtain ⟨⟨i,b⟩,s,m⟩ := ne
    obtain ⟨_,_,e,_⟩ := h.typed m
    change Atom.zero = unitLabel name (i,b) at e
    cases a : name i <;> cases b <;> simp [unitLabel,a] at e
  | lit a b => exact by_components .atom (fun _ h _ => recover_atom h) h t ne
  | conj A B ih ik =>
    apply by_components .tensor _ h t ne
    intro Q j w active one
    rw [Check,shape,Test] at w
    obtain ⟨x,hx⟩ := active
    change Table name G Q (connect true (FG A) (FG B)) (splitPath (fmPath A) (fmPath B)) at j
    obtain ⟨na,nb,all⟩ := recover_tensor j w.1 ⟨x,hx⟩ one
    obtain ⟨a,r⟩ := ih j.left w.2.1 na
    obtain ⟨b,q⟩ := ik j.right w.2.2 nb
    refine ⟨(Expansion.one (a,b) : Expansion (Tree ι A × Tree ι B)),?_⟩
    change Represents G Q (graph (Perm.andVal ⟨A,a⟩ ⟨B,b⟩))
    rw [graph_and]
    exact r.fork q (extract_closed A a) (extract_closed B b) j.no_nil j.sep all
  | disj A B ih ik =>
    rw [Check,shape,Test] at t
    change Table name G P (connect false (FG A) (FG B)) (splitPath (fmPath A) (fmPath B)) at h
    have across : ∀ u ∈ hit (down P false), ∀ v ∈ hit (down P true), G.Adj u v ↔ false = true :=
      fun u m v n => ⟨h.across u m v n,fun e => (Bool.false_ne_true e).elim⟩
    by_cases m : (hit (down P false)).Nonempty
    · obtain ⟨a,r⟩ := ih h.left t.1 m
      by_cases n : (hit (down P true)).Nonempty
      · obtain ⟨b,q⟩ := ik h.right t.2 n
        exact ⟨OrTree.both a b,r.fork q (extract_closed A a) (extract_closed B b)
          h.no_nil h.sep across⟩
      exact ⟨OrTree.left a,r.fork (recover_none n) (extract_closed A a) closed_empty
        h.no_nil h.sep across⟩
    · obtain ⟨b,q⟩ := ik h.right t.2 ((h.step ne).resolve_left m)
      exact ⟨OrTree.right b,(recover_none m).fork q closed_empty (extract_closed B b)
        h.no_nil h.sep across⟩

theorem test_iff_recovers [Finite ι] (h : Rows name G P A) (ne : (hit P).Nonempty) :
    Check G A P ↔ Recovers G P A := by
  refine ⟨fun t => recover h t ne,?_⟩
  rintro ⟨t,d⟩
  rw [← d.eq]
  exact check_extract d.piece

end PWS.LKStar.Units.Structural.Wide

/-! G7c. Decode each occurrence, retaining actual sites and complete adjacency. -/

namespace PWS.LKStar.Units.Structural.Wide

local instance : Policy := wide
open PWS.LKStar.Units.Image (Site Annals Signing Matches Table Rows row JoinOK Covers shape signing)

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Perm (Addr ASeq NetAt Val PT)
open PWS.LKStar.Image (hit hit_recs recs Represents Legal localJoins Piece)
open PWS.LKStar.Weak (Edge Record)

variable {ι : Type} {Γ : ASeq} {X Y : Annals Γ} {z : Addr} {A : Formula}
  {N : NetAt ι} {a : Val ι} {u v : Token ι} {s : Path}



structure Decodes (d : Signing X ι) (N : NetAt ι) : Prop where
  target : targetOf N = Γ
  exactAt : ∀ ⦃z a⦄, N z = some a → Represents d.C (d.rows z) (graph a)

variable {d : Signing X ι}
namespace Decodes
variable (r : Decodes d N)
include r

lemma type (m : N z = some a) : Γ z = some a.1 := by rw [← r.target,targetOf,m]; rfl

lemma root (m : Γ z = some A) : ∃ t : Tree ι A, N z = some ⟨A,t⟩ := by
  rw [← r.target,targetOf] at m
  obtain ⟨⟨B,t⟩,e,rfl⟩ := Option.map_eq_some_iff.mp m
  exact ⟨t,e⟩

lemma check (m : Γ z = some A) : Check X.C A (row X.h z) := by
  obtain ⟨t,e⟩ := r.root m
  apply ((d.transfer z).test (shape A)).mpr
  rw [← (r.exactAt e).eq]
  exact check_extract (r.exactAt e).piece

lemma record : Record (Perm.E N) u z s ↔ d.rows z u s := by
  constructor
  · rintro ⟨g,m,k⟩
    obtain ⟨v,e,rfl⟩ := Option.map_eq_some_iff.mp m
    rw [← (r.exactAt e).eq]
    exact k
  · intro k
    obtain ⟨x,_,b,_⟩ := id k
    obtain ⟨t,e⟩ := r.root (z := z) (A := (X.h x).A) (by rw [← b]; exact (X.h x).live)
    refine ⟨_,by rw [Perm.E,e]; rfl,?_⟩
    rw [← (r.exactAt e).eq] at k
    exact k

lemma toks : u ∈ Perm.toksAt N z ↔ ∃ x, d.e x = u ∧ (X.h x).z = z := by
  constructor
  · intro h
    obtain ⟨v,m⟩ := Option.ne_none_iff_exists'.mp
      (show N z ≠ none from fun n => by rw [Perm.toksAt_of_none n] at h; simp at h)
    rw [Perm.toksAt_of_some m] at h
    obtain ⟨_,x,a,b,_⟩ := (r.exactAt m).mem.mp h
    exact ⟨x,a,b⟩
  · rintro ⟨x,rfl,h⟩
    obtain ⟨t,e⟩ := r.root (z := z) (A := (X.h x).A) (by rw [← h]; exact (X.h x).live)
    rw [Perm.toksAt_of_some e]
    exact (r.exactAt e).mem.mpr ⟨_,x,rfl,h,rfl⟩

lemma used (u : Token ι) : Used N u ↔ hasEnd (d.name u.1) u.2 := by
  rw [← d.live]
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨x,k,_⟩ := r.toks.mp h
    exact ⟨x,k⟩
  · rintro ⟨x,rfl⟩
    exact ⟨_,r.toks.mpr ⟨x,rfl,rfl⟩⟩

lemma edge : Edge (Perm.E N) u v ↔ d.C.Adj u v := by
  constructor
  · rintro ⟨z,g,n,k⟩
    obtain ⟨a,m,rfl⟩ := Option.map_eq_some_iff.mp n
    have sub := link_mem (v := a) k
    exact ((r.exactAt m).piece.adj sub.1 sub.2).mp k
  · intro b
    obtain ⟨x,y,h,rfl,rfl⟩ := d.edge_iff.mp b
    have e : (X.h x).z = (X.h y).z := by
      have eq {a b : Site Γ} (w : (Image.target Γ).Adj a b) : a.z = b.z := by cases w; rfl
      exact eq (X.isSkewFibration.1 h)
    obtain ⟨t,m⟩ := r.root (X.h x).live
    have k := r.exactAt m
    exact ⟨_,_,by rw [Perm.E,m]; rfl,
      (k.piece.adj (k.mem.mpr ⟨_,x,rfl,rfl,rfl⟩) (k.mem.mpr ⟨_,y,rfl,e.symm,rfl⟩)).mpr b⟩

lemma covers : Covers X := by
  intro z m
  obtain ⟨A,h⟩ := Option.ne_none_iff_exists'.mp m
  obtain ⟨t,e⟩ := r.root h
  obtain ⟨u,k⟩ := extract_nonempty A t
  obtain ⟨_,x,_,a,_⟩ := (r.exactAt e).mem.mp k
  exact ⟨x,a⟩

lemma distinct : Perm.Distinct N Set.univ := by
  constructor
  · intro z
    cases m : N z with
    | none => simp [Perm.toksAt_of_none m]
    | some a => rw [Perm.toksAt_of_some m]; exact (r.exactAt m).piece.nd
  · intro z w ne
    apply Multiset.disjoint_left.mpr
    intro u a b
    obtain ⟨x,rfl,e⟩ := r.toks.mp a
    obtain ⟨y,k,g⟩ := r.toks.mp b
    obtain rfl := d.e.injective k
    exact ne (e.symm.trans g)
  · exact fun _ _ _ => trivial

theorem ready (hi : Perm.Incomp Γ) : Ready d.name N := by
  have h (z) : N z ≠ none ↔ Γ z ≠ none := by simp only [← r.target,targetOf,ne_eq,Option.map_eq_none_iff]
  refine ⟨?_,?_,fun y z m n => hi y z ((h _).mp m) ((h _).mp n),r.distinct,?_,?_,?_⟩
  · apply (Finset.univ.image (fun x => (X.h x).z)).finite_toSet.subset
    intro z hz
    obtain ⟨x,e⟩ := r.covers z ((h _).mp hz)
    exact Finset.mem_image.mpr ⟨x,Finset.mem_univ _,e⟩
  · obtain ⟨x⟩ := X.isCograph.1
    exact ⟨_,(h _).mpr (by rw [(X.h x).live]; simp)⟩
  · intro z a m u v k
    change recs (graph a) u (fmPath a.1 v) at k
    rw [(r.exactAt m).eq] at k
    obtain ⟨x,rfl,p⟩ := k
    have b : X.h x = ⟨z,a.1,r.type m,v⟩ := Site.unique p.1 p.2
    exact (congrArg Site.label b).symm.trans (d.label x)
  · intro u _ live
    apply (r.used _).mpr
    simp [hasEnd,Ports.flip,live]
  · have e : Edge (Perm.E N) = d.C.Adj := funext fun _ => funext fun _ => propext r.edge
    rw [e]
    exact d.legal

end Decodes

theorem decode [Finite ι] (d : Signing X ι) (c : Covers X) (j : JoinOK X) :
    ∃ N, Decodes d N := by
  classical
  have per (z : Addr) : ∃ w : Option (Val ι), w.map Sigma.fst = Γ z ∧
      ∀ a, w = some a → Represents d.C (d.rows z) (graph a) := by
    cases m : Γ z with
    | none => exact ⟨none,rfl,by simp⟩
    | some A =>
      obtain ⟨x,h⟩ := c z (by simp [m])
      have check := ((d.transfer z).test (shape A)).mp (j _ _ m)
      obtain ⟨a,r⟩ := recover (d.table m) check ⟨d.e x,_,x,rfl,h,rfl⟩
      refine ⟨some ⟨A,a⟩,rfl,?_⟩
      rintro v e
      obtain rfl := Option.some.inj e
      exact r
  choose N ty out using per
  exact ⟨N,funext ty,fun z a e => out z a e⟩

end PWS.LKStar.Units.Structural.Wide

/-! G7c. The fixed-target relation on an addressed drawing uses all
records and all edges, without a derivation or a net in the definition. -/

namespace PWS.LKStar.Units.Structural.Wide

local instance : Policy := wide
open PWS.LKStar.Units.Image (Site Annals Signing Matches Table Rows row JoinOK Covers shape signing)

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Perm (Addr ASeq NetAt Val PT)
open PWS.LKStar.Image (hit hit_recs recs Represents Legal localJoins Piece)
open PWS.LKStar.Weak (Edge Record)

variable {ι : Type} {Γ : ASeq} {X Y : Annals Γ} {z : Addr} {A : Formula}
  {N : NetAt ι} {a : Val ι} {u v : Token ι} {s : Path}


theorem Decodes.matches {d : Signing X ι} (r : Decodes d N) : Matches d (Perm.E N) :=
  ⟨fun _ _ _ => r.record,fun _ _ => r.edge⟩

lemma Matches.decodes {d : Signing X ι} {S : Set ι}
    (r : Matches d (Perm.E N)) (e : targetOf N = Γ)
    (n : Perm.Distinct N S) : Decodes d N := by
  refine ⟨e,?_⟩
  intro z a m
  have k : Perm.E N z = some (graph a) := by rw [Perm.E,m]; rfl
  constructor
  · funext u s
    rw [← propext (r.records u z s)]
    apply propext
    constructor
    · exact fun h => ⟨_,k,h⟩
    · rintro ⟨g,w,b⟩
      obtain rfl := Option.some.inj (w.symm.trans k)
      exact b
  · constructor
    · have nd := n.nodup z
      rw [Perm.toksAt_of_some m] at nd
      exact nd
    · intro u v hu _
      rw [← r.edges]
      constructor
      · exact fun h => ⟨_,_,k,h⟩
      · rintro ⟨y,g,b,l⟩
        have eq : z = y := by
          by_contra ne
          obtain ⟨w,g,rfl⟩ := Option.map_eq_some_iff.mp b
          have h := n.disj z y ne
          rw [Perm.toksAt_of_some m,Perm.toksAt_of_some g] at h
          exact Multiset.disjoint_left.mp h hu (link_mem (v := w) l).1
        subst y
        obtain rfl := Option.some.inj (b.symm.trans k)
        exact l

/-- A realization is a proof with the specified sequent, a bijective
naming of its axioms and an exact comparison of its direct translation.
The endpoint labels, including singleton truth, constrain the signing. -/
def Realizes (t : PT) (X : Annals Γ) : Prop :=
  ∃ (ι : Type) (d : Signing X ι) (f : t.Wire ≃ ι), Matches d (Perm.direct t f)

theorem realizes_iff {t : PT} (ht : Perm.Proves t Γ) :
    Realizes t X ↔ ∃ (ι : Type) (d : Signing X ι) (f : t.Wire ≃ ι),
      Decodes d (Perm.annotate t f) := by
  constructor
  · rintro ⟨ι,d,f,r⟩
    rw [Perm.direct_eq_E ht.1] at r
    exact ⟨ι,d,f,Matches.decodes r ((funext (Perm.fst_annotate t f)).trans ht.2.1)
      (Perm.distinct_annotate ht.1 f.injective)⟩
  · rintro ⟨ι,d,f,r⟩
    refine ⟨ι,d,f,?_⟩
    rw [Perm.direct_eq_E ht.1]
    exact r.matches

theorem reconstruction (X : Annals Γ) (hi : Perm.Incomp Γ) :
    Covers X ∧ JoinOK X ↔
    ∃ (d : Signing X (Quotient X.colouring)) (N : NetAt (Quotient X.colouring)),
      Ready d.name N ∧ Decodes d N ∧ (∀ u, Used N u ↔ hasEnd (d.name u.1) u.2) ∧
      Matches d (Perm.E N) := by
  constructor
  · rintro ⟨c,j⟩
    obtain ⟨d⟩ := signing X
    obtain ⟨N,r⟩ := decode d c j
    exact ⟨d,N,r.ready hi,r,r.used,r.matches⟩
  · rintro ⟨_,_,_,r,_⟩
    exact ⟨r.covers,fun _ _ m => r.check m⟩

theorem strong_image_iff (hi : Perm.Incomp Γ) (X : Annals Γ) :
    (∃ t, Perm.Proves t Γ ∧ Realizes t X) ↔ Covers X ∧ JoinOK X := by
  constructor
  · rintro ⟨t,ht,r⟩
    obtain ⟨_,_,_,d⟩ := (realizes_iff ht).mp r
    exact ⟨d.covers,fun _ _ m => d.check m⟩
  · intro a
    obtain ⟨d,N,h,r,all,_⟩ := (reconstruction X hi).mp a
    obtain ⟨t,f,p,e⟩ := sequentialize_all h (fun i => (all _).mpr (by simp [hasEnd]))
    rw [r.target] at p
    exact ⟨t,p,(realizes_iff p).mpr ⟨_,d,f,by rw [e]; exact r⟩⟩

end PWS.LKStar.Units.Structural.Wide
