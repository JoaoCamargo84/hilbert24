import ProofsWithoutSyntax.LKStarUnitETreeLinear
import ProofsWithoutSyntax.LKStarUnitETreeOrder
import ProofsWithoutSyntax.LKStarUnitECompoundPoints

/-! G7e. A chain whose constant cut separates the two orders.

    L : ⊥, ¬p, p        M : ⊤, ⊤ ∧ p, ¬p        R : ⊥ ∨ ¬p, p

The first edge cuts ⊥ in L against ⊤ in M. The second cuts ⊤ ∧ p in M
against ⊥ ∨ ¬p in R. Local addresses overlap and the external formulas
are ¬p, p, ¬p, p. The middle proof hits its pending ⊤. Cutting the constant
first erases M and then R. Cutting the compound first can erase the hits
of the pending ⊤, because ¬⊤ is a default in R, and then the constant cut
has two blank ports. The order [e,f] attains one class and [f,e] two. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.CutTree

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Image (Site Annals JoinOK UnitOK row singles joinOK_of_iso unitOK_of_iso)
open PWS.LKStar.Units.Structural.Wide (Enumerates rank atom truth bag graph_atom toks_atom)
open PWS.LKStar.Units.Structural.Compound hiding ends
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val NetAt)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans iso_index)
open PWS.LKStar.CutTree (tag tag_eq Touch linked_initial)
open Cell

/-! ## What the two calculi share -/

/-- A calculation admitting every full output without twins. Every output
comes from a full one, keeps its blank roots, and is that output unless it
has twins. -/
structure Near (C : Calculation) : Prop where
  lawful : Lawful C
  admits : Admits C
  source : ∀ {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula} (f : Frame Γ Δ Ω i j A)
    {X : Annals Γ} {Y : Annals Δ} {Z : Annals Ω}, C f X Y Z →
    ∃ U : Annals Ω, Reduce f X Y U ∧ (∀ z, Blank U z ↔ Blank Z z) ∧
      (UnitOK U → JoinOK U → U.toData.Iso Z.toData)

theorem full_near : Near @Reduce := by
  refine ⟨full_lawful,full_admits,?_⟩
  intro _ _ _ _ _ _ f _ _ Z h
  exact ⟨Z,h,fun _ => Iff.rfl,fun _ _ => iso_refl _⟩

theorem weak_near : Near @WeakReduce := by
  refine ⟨weak_lawful,weak_admits,?_⟩
  intro _ _ _ _ _ _ f _ _ Z h
  obtain ⟨U,h,c⟩ := h
  refine ⟨U,h,?_,fun u j => (PWS.LKStar.Units.Image.collapse_self
    ((PWS.LKStar.Units.Image.unitOK_plain j).mp u)).mp c⟩
  intro z
  obtain ⟨⟨e,t⟩,_⟩ := c
  constructor
  · intro b u
    rw [t.site]; exact b _
  · intro b x m
    obtain ⟨u,a⟩ := t.reps x
    apply b u
    rw [t.site,← a.site]; exact m

variable {C : Calculation}

lemma Keeps.trans' {Γ Δ Ω : ASeq} {X : Annals Γ} {Y : Annals Δ} {Z : Annals Ω}
    (h : Keeps X Y) (k : Keeps Y Z) : Keeps X Z := by
  obtain ⟨e,a,c,r⟩ := h
  obtain ⟨g,b,d,s⟩ := k
  refine ⟨e.trans g,fun u v => (a u v).trans (b _ _),fun u v => (c u v).trans (d _ _),fun u => ?_⟩
  exact ⟨(s _).1.trans (r u).1,(s _).2.1.trans (r u).2.1,(s _).2.2.trans (r u).2.2⟩

/-- A blank port against any other keeps a premise, in either calculus. -/
theorem atCut_erase (N : Near C) {i j : Addr} {A : Formula} {l r n : Node}
    (h : AtCut C i j A l r n) (b : Blank l.X i ∨ Blank r.X j)
    (ul : UnitOK l.X) (ur : Blank r.X j → UnitOK r.X) :
    Erases i l.X n.X ∨ Erases j r.X n.X := by
  obtain ⟨f,k⟩ := h
  obtain ⟨U,k,_,c⟩ := N.source f k
  rcases (erase_only f l.target r.target l.ok r.ok b).mp k with ⟨a,k⟩|⟨a,k⟩
  · exact .inl ⟨a,k.map (iso_refl _) (c (k.unitOK.mpr ul) (k.joinOK.mpr l.ok))⟩
  · exact .inr ⟨a,k.map (iso_refl _) (c (k.unitOK.mpr (ur a)) (k.joinOK.mpr r.ok))⟩

/-- Conversely every such premise is an output. -/
theorem erase_atCut (N : Near C) {i j : Addr} {A : Formula} {l r : Node} {Ω : ASeq}
    (f : Frame l.Γ r.Γ Ω i j A) {Z : Annals Ω}
    (h : (Blank l.X i ∧ UnitOK l.X ∧ Keeps l.X Z) ∨ (Blank r.X j ∧ UnitOK r.X ∧ Keeps r.X Z)) :
    C f l.X r.X Z := by
  rcases h with ⟨a,u,k⟩|⟨a,u,k⟩
  · exact N.admits f ((erase_only f l.target r.target l.ok r.ok (.inl a)).mpr (.inl ⟨a,k⟩))
      (k.unitOK.mpr u) (k.joinOK.mpr l.ok)
  · exact N.admits f ((erase_only f l.target r.target l.ok r.ok (.inr a)).mpr (.inr ⟨a,k⟩))
      (k.unitOK.mpr u) (k.joinOK.mpr r.ok)

lemma start_foreign {V E : Type} [Fintype V] [Fintype E] {D : Diagram V E} (p : D.Input)
    {v w : V} (n : v ≠ w) (x : Addr) : Blank ((start p).node v).X (tag w x) :=
  fun u m => n (tag_eq.mp ((tagSite_spec v ((p.X v).h u)).1.symm.trans m)).1

/-! ## Proofs with one dual pair -/

section
variable {Γ Δ : ASeq} {X : Annals Γ} {Y : Annals Δ} {z w : Addr} {a : ℕ}

lemma At.keeps (h : At X z w) (k : Keeps X Y) : At Y z w := by
  refine ⟨(keeps_hits k z).trans h.neg,(keeps_hits k w).trans h.pos,fun u => ?_⟩
  obtain ⟨g,_,_,r⟩ := k
  obtain ⟨u,rfl⟩ := g.surjective u
  rw [(r u).1]; exact h.only u

lemma At.has {n : Node} (h : n.Has X) : At n.X z w ↔ At X z w := by
  obtain ⟨_,_,rfl⟩ := h; rfl

/-- A dual pair of literals has no singleton. -/
lemma At.unit (e : Γ z = some (lit a true)) (g : Γ w = some (lit a false)) (h : At X z w)
    (j : JoinOK X) : UnitOK X := by
  have s : singles X = 0 := by
    change {x | (X.h x).label = .one}.ncard = 0
    rw [Set.ncard_eq_zero (Set.toFinite _)]
    ext u
    refine iff_of_false (fun m => ?_) id
    change (X.h u).label = .one at m
    rcases h.only u with k|k
    · rw [lit_label' e k] at m; cases m
    · rw [lit_label' g k] at m; cases m
  exact (PWS.LKStar.Units.Image.unitOK_plain j).mpr (PWS.LKStar.Units.Image.plain_of_pairs s)

lemma At.of_size (s : Nat.card X.W = 2) (h : hits X z = 1) (k : hits X w = 1) (ne : z ≠ w) :
    At X z w := by
  refine ⟨h,k,fun u => ?_⟩
  obtain ⟨⟨x,hx⟩,_⟩ := Nat.card_eq_one_iff_exists.mp h
  obtain ⟨⟨y,hy⟩,_⟩ := Nat.card_eq_one_iff_exists.mp k
  by_contra n
  obtain ⟨n₁,n₂⟩ := not_or.mp n
  have c : ({x,y,u} : Finset X.W).card = 3 := by
    rw [Finset.card_eq_three]
    refine ⟨x,y,u,?_,?_,?_,rfl⟩ <;> rintro rfl <;> [exact ne (hx.symm.trans hy); exact n₁ hx; exact n₂ hy]
  have := Finset.card_le_univ ({x,y,u} : Finset X.W)
  rw [Nat.card_eq_fintype_card] at s
  omega

end

namespace Chain

open PWS.LKStar.CutTree.Example (Place L M R e f path_tree)
open Compound.Examples (board Positions Check fold_nil_both fold_nil_left plug zero_ax)

abbrev P : Formula := lit 0 false
abbrev nx (i : ℕ) : Slot := hit (atom 0 true i)
abbrev px (i : ℕ) : Slot := hit (atom 0 false i)
abbrev tt (i : ℕ) : Slot := hit (truth i)
abbrev both' : Slot := hit (Perm.andVal (truth 1) (atom 0 false 2))
abbrev weakened : Slot := par (gap bot) (nx 0)

def places : Place → List Addr
  | none => [[0],[1],[2]]
  | some false => [[1],[0],[2]]
  | some true => [[0],[1]]

def rows : Place → Rows
  | none => [gap bot,nx 0,px 0]
  | some false => [both',tt 0,nx 2]
  | some true => [weakened,px 0]

def forms : Place → Seq
  | none => [bot,lit 0 true,lit 0 false]
  | some false => [conj top P,top,lit 0 true]
  | some true => [disj bot (lit 0 true),P]

lemma rows_ctx (v : Place) : ctx (rows v) = forms v := by rcases v with _|_|_ <;> rfl

def sequent (v : Place) : ASeq := board (places v) (forms v)

lemma positions (v : Place) : Positions (places v) (rows v) := by
  rcases v with _|_|_ <;> constructor <;> simp [places,rows]

lemma sound (v : Place) : Sound (rows v) := by
  have axiom' (i) : Sound [nx i,px i] := (Sound.ax 0 i).perm (.swap ..)
  rcases v with _|_|_
  · exact (axiom' 0).gap bot
  · have a : Sound [tt 1,tt 0] := (Sound.one 1).mix (Sound.one 0)
      (by simp [Multiset.disjoint_left,Compound.ends,live,Cell.val,bag])
    exact a.tensor (l:=[tt 0]) (m:=[nx 2]) (Sound.ax 0 2)
      (by simp [Multiset.disjoint_left,Compound.ends,live,Cell.val,bag])
  · exact Sound.closePar ((axiom' 0).gap bot)

lemma target (v : Place) : Target (sequent v) := by
  unfold sequent; rw [← rows_ctx]; exact (positions v).target.1

def addr : Bool → Bool → Addr
  | true,false => [1]
  | _,_ => [0]

def diagram : Diagram Place Bool where
  d := PWS.LKStar.CutTree.Example.ends
  tree := path_tree
  Γ := sequent
  target := target
  addr := addr
  A i := if i then conj top P else bot
  first := by rintro (_|_) <;> rfl
  second := by rintro (_|_) <;> rfl
  distinct := by decide

def Inputs (p : diagram.Input) : Prop := ∀ v, Check (p.X v) (places v) (rows v)

theorem inputs : ∃ p, Inputs p := by
  have one (v : Place) : ∃ X : Annals (sequent v), Check X (places v) (rows v) := by
    obtain ⟨a,b,d⟩ := (positions v).target
    rw [rows_ctx] at a b d
    obtain ⟨X,u,k⟩ := Compound.realize a.inc b d (sound v)
    exact ⟨X,a,b,u,sound v,images a k⟩
  choose X h using one
  exact ⟨⟨X,fun v => (h v).images.graph⟩,h⟩

variable {p : diagram.Input} {s t : State diagram} {Z : Annals diagram.Ω}

lemma display (a : Inputs p) (v : Place) :
    Display ((start p).node v) ((places v).map (tag v)) (rows v) :=
  display_start v (a v).enum (a v).view (a v).sound

abbrev lNeg := tag L [1]
abbrev lPos := tag L [2]
abbrev mNeg := tag M [2]
abbrev rPos := tag R [1]
abbrev pending := tag M [0]
abbrev mPort := tag M [1]
abbrev rPort := tag R [0]

/-! ### Fibres of the three premises -/

lemma mass_of {n : Node} {zs : List Addr} {l : Rows} (h : Display n zs l) (k : ℕ) {z : Addr}
    {x : Slot} {c : ℕ} (a : zs[k]? = some z) (b : l[k]? = some x)
    (g : Multiset.card x.draw.support = c) : hits n.X z = c :=
  (hits_card h.view h.sound k a b).trans g

lemma card_atom (b : Bool) (i : ℕ) :
    Multiset.card (hit (atom 0 b i) : Slot).draw.support = 1 := by
  change Multiset.card (atom 0 b i).toks = 1
  rw [toks_atom]; rfl

lemma card_truth (i : ℕ) : Multiset.card (tt i).draw.support = 1 := by
  rw [card_support]; rfl

lemma left_neg (a : Inputs p) : hits ((start p).node L).X lNeg = 1 :=
  mass_of (display a L) 1 rfl rfl (card_atom true 0)
lemma left_pos (a : Inputs p) : hits ((start p).node L).X lPos = 1 :=
  mass_of (display a L) 2 rfl rfl (card_atom false 0)
lemma middle_port (a : Inputs p) : hits ((start p).node M).X mPort = 2 :=
  mass_of (display a M) 0 rfl rfl (by rw [card_support]; rfl)
lemma middle_pending (a : Inputs p) : hits ((start p).node M).X pending = 1 :=
  mass_of (display a M) 1 rfl rfl (card_truth 0)
lemma middle_neg (a : Inputs p) : hits ((start p).node M).X mNeg = 1 :=
  mass_of (display a M) 2 rfl rfl (card_atom true 2)
lemma right_port (a : Inputs p) : hits ((start p).node R).X rPort = 1 :=
  mass_of (display a R) 0 rfl rfl (by rw [card_support]; rfl)
lemma right_pos (a : Inputs p) : hits ((start p).node R).X rPos = 1 :=
  mass_of (display a R) 1 rfl rfl (card_atom false 0)

lemma live_of {Γ : ASeq} {X : Annals Γ} {z : Addr} {n : ℕ} (h : hits X z = n+1) : ¬ Blank X z := by
  rw [blank_hits,h]; simp

lemma left_at (a : Inputs p) : At ((start p).node L).X lNeg lPos := by
  refine .of_size ?_ (left_neg a) (left_pos a) (by simp [tag_eq])
  rw [(display a L).size]
  change Multiset.card (bag [atom 0 true 0,atom 0 false 0]) = 2
  simp [bag]

lemma root (v : Place) {x : Addr} {A : Formula} (h : sequent v x = some A) :
    ((start p).node v).Γ (tag v x) = some A := by
  change tagged v (sequent v) (tag v x) = _
  rw [tagged_at,h]

lemma left_unit (a : Inputs p) : UnitOK ((start p).node L).X :=
  (left_at a).unit (a:=0) (root L rfl) (root L rfl) ((start p).node L).ok

/-! ### The external boundary -/

lemma external {v : Place} {x : Addr} {A : Formula} (h : sequent v x = some A)
    (n : ∀ i b, (PWS.LKStar.CutTree.Example.ends i b,addr i b) ≠ (v,x)) :
    diagram.Ω (tag v x) = some A := Diagram.external_spec.mpr ⟨v,x,rfl,h,n⟩

theorem boundary : diagram.Ω lNeg = some (lit 0 true) ∧ diagram.Ω lPos = some (lit 0 false) ∧
    diagram.Ω mNeg = some (lit 0 true) ∧ diagram.Ω rPos = some (lit 0 false) :=
  ⟨external rfl (by decide),external rfl (by decide),external rfl (by decide),
    external rfl (by decide)⟩

/-- Both kinds of outcome have two vertices. Only the roots differ. -/
lemma kinds_apart (h : At Z lNeg lPos) (k : At Z mNeg rPos) : False := by
  obtain ⟨⟨x,hx⟩,_⟩ := Nat.card_eq_one_iff_exists.mp h.neg
  rcases k.only x with m|m <;> exact absurd (hx.symm.trans m) (by simp [tag_eq])

/-! ### The constant first -/

lemma e_todo : e ∈ (start p).todo := Finset.mem_univ _
lemma f_todo : f ∈ (start p).todo := Finset.mem_univ _

lemma order_ef : Order (start p).todo [e,f] :=
  order_iff.mpr ⟨by decide,by intro i; cases i <;> exact iff_of_true (by decide) (Finset.mem_univ _)⟩
lemma order_fe : Order (start p).todo [f,e] :=
  order_iff.mpr ⟨by decide,by intro i; cases i <;> exact iff_of_true (by decide) (Finset.mem_univ _)⟩

lemma two_steps {u v : Bool} (h : Steps C (start p) [u,v] s) :
    ∃ t, Move C (start p) u t ∧ Move C t v s := by
  cases h with
  | cons h k =>
    cases k with
    | cons k r =>
      cases r
      exact ⟨_,h,k⟩

theorem ef_at (N : Near C) (a : Inputs p) (h : Outcome C (start p) [e,f] Z) :
    At Z lNeg lPos := by
  obtain ⟨u,r,g⟩ := h
  obtain ⟨t,h,k⟩ := two_steps r
  have one : Keeps ((start p).node L).X (t.side e false).X := by
    rcases atCut_erase N h.result (.inl (falsehood_blank ((start p).port e_todo false) _))
      (left_unit a) (fun b => (live_of (middle_pending a) b).elim) with m|m
    · exact m.2
    · exact (live_of (middle_pending a) m.1).elim
  have at₁ := (left_at a).keeps one
  have same : t.side f false = t.side e false := h.merged (Touch.right _ _ _)
  have far : t.side f true = (start p).node R := h.off R (by
    rintro (m|m)
    · exact (show L ≠ R by decide) (linked_initial.mp m)
    · exact (show M ≠ R by decide) (linked_initial.mp m))
  have b : Blank (t.side f false).X mPort := by
    rw [same]
    intro x m
    rcases at₁.only x with n|n <;> exact absurd (m.symm.trans n) (by simp [tag_eq])
  have live : ¬ Blank (t.side f true).X rPort := by
    rw [far]; exact live_of (right_port a)
  have un : UnitOK (t.side f false).X := by
    rw [same]; exact one.unitOK.mpr (left_unit a)
  have two : Keeps (t.side f false).X (u.side f false).X := by
    rcases atCut_erase N k.result (.inl b) un (fun b => (live b).elim) with m|m
    · exact m.2
    · exact (live m.1).elim
  have at₂ : At (t.side f false).X lNeg lPos := by rw [same]; exact at₁
  exact (At.has (g.2 M)).mp (at₂.keeps two)

/-! ### The compound first -/

lemma f_far {t : State diagram} (h : Move C (start p) f t) : t.side e false = (start p).node L :=
  h.off L (by
    rintro (m|m)
    · exact (show M ≠ L by decide) (linked_initial.mp m)
    · exact (show R ≠ L by decide) (linked_initial.mp m))

lemma f_near {t : State diagram} (h : Move C (start p) f t) : t.side e true = t.side f false :=
  h.merged (Touch.left _ _ _)

/-- Every calculation of the compound cut erasing the pending ⊤ leaves the
same proof, one dual pair on ¬p in M and p in R. -/
theorem erased_at (N : Near C) (a : Inputs p) {n : Node}
    (h : AtCut C mPort rPort (conj top P) ((start p).node M) ((start p).node R) n)
    (b : Blank n.X pending) : At n.X mNeg rPos := by
  obtain ⟨g,k⟩ := h
  obtain ⟨U,k,bl,un⟩ := N.source g k
  obtain ⟨hl,hr⟩ := linear_hits g (by decide) (linear_tensor g.first (middle_port a).le)
    (linear_default g.second (right_port a).le) k
  have j := k.sound n.target.inc ((start p).node M).ok ((start p).node R).ok
  have rm := root (p:=p) M (x:=[2]) rfl
  have rr := root (p:=p) R (x:=[1]) rfl
  have nm : mNeg ≠ mPort := by simp [tag_eq]
  have nr : rPos ≠ rPort := by simp [tag_eq]
  have up : hits U mNeg ≤ 1 := (hl _ nm (by rw [rm]; simp)).trans (middle_neg a).le
  have uq : hits U rPos ≤ 1 := (hr _ nr (by rw [rr]; simp)).trans (right_pos a).le
  have lm : n.Γ mNeg = some (lit 0 true) := (g.left nm (by rw [rm]; simp)).trans rm
  have lr : n.Γ rPos = some (lit 0 false) := (g.right nr (by rw [rr]; simp)).trans rr
  have only (u) : (U.h u).z = mNeg ∨ (U.h u).z = rPos := by
    have m : n.Γ (U.h u).z ≠ none := by rw [(U.h u).live]; simp
    rcases g.cover m with ⟨o,m⟩|⟨o,m⟩
    · have m := ((display a M).enum.2 _).mpr m
      simp only [places,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with m|m|m
      · exact (o m).elim
      · exact ((bl _).mpr b u m).elim
      · exact .inl m
    · have m := ((display a R).enum.2 _).mpr m
      simp only [places,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at m
      exact .inr (m.resolve_left o)
  have pos (z : Addr) : (∃ u, (U.h u).z = z) → 0 < hits U z := fun ⟨u,m⟩ =>
    Nat.card_pos_iff.mpr ⟨⟨u,m⟩,inferInstance⟩
  have both : (∃ u, (U.h u).z = mNeg) ∧ ∃ u, (U.h u).z = rPos := by
    have pair (u) : ∃ v, PWS.DualLits (U.h u).label (U.h v).label := by
      rcases U.axiomatic u with ⟨v,c,o⟩|⟨v,w,_,c,d⟩
      · have : u ∈ PWS.colourClass U.colouring u := U.colouring.refl u
        rw [c] at this
        obtain rfl : u = v := this
        rcases only u with m|m
        · rw [lit_label' lm m] at o; cases o
        · rw [lit_label' lr m] at o; cases o
      · have : u ∈ PWS.colourClass U.colouring u := U.colouring.refl u
        rw [c] at this
        rcases this with rfl|m
        · exact ⟨w,d⟩
        · obtain rfl : u = w := m
          exact ⟨v,d.symm⟩
    obtain ⟨u⟩ := U.isCograph.1
    obtain ⟨v,d⟩ := pair u
    rcases only u with m|m <;> rcases only v with o|o
    · rw [lit_label' lm m,lit_label' lm o] at d
      obtain ⟨_,⟨x,y⟩|⟨x,y⟩⟩ := d <;> simp at x y
    · exact ⟨⟨u,m⟩,v,o⟩
    · exact ⟨⟨v,o⟩,u,m⟩
    · rw [lit_label' lr m,lit_label' lr o] at d
      obtain ⟨_,⟨x,y⟩|⟨x,y⟩⟩ := d <;> simp at x y
  have k : At U mNeg rPos :=
    ⟨by have := pos _ both.1; omega,by have := pos _ both.2; omega,only⟩
  exact k.map (un (k.unit lm lr j) j)

theorem fe_at (N : Near C) (a : Inputs p) (h : Outcome C (start p) [f,e] Z) :
    At Z lNeg lPos ∨ At Z mNeg rPos := by
  obtain ⟨u,r,g⟩ := h
  obtain ⟨t,h,k⟩ := two_steps r
  have near := f_near h
  have far := f_far h
  have m : e ∈ t.todo := h.names.mpr ⟨by decide,e_todo⟩
  have fin (z w) : At (u.side e false).X z w ↔ At Z z w := At.has (g.2 L)
  have lm : (t.side e true).Γ mNeg = some (lit 0 true) ∧
      (t.side e true).Γ rPos = some (lit 0 false) := by
    rw [near]
    obtain ⟨g,_⟩ := h.result
    exact ⟨(g.left (by simp [Diagram.port,tag_eq,diagram,addr]) (by erw [root M (x:=[2]) rfl]; simp)).trans
        (root M rfl),
      (g.right (by simp [Diagram.port,tag_eq,diagram,addr]) (by erw [root R (x:=[1]) rfl]; simp)).trans
        (root R rfl)⟩
  have at₁ (b : Blank (t.side e true).X pending) : At (t.side e true).X mNeg rPos := by
    rw [near] at b ⊢
    exact erased_at N a h.result b
  rcases atCut_erase N k.result (.inl (falsehood_blank (t.port m false) _))
    (by rw [far]; exact left_unit a)
    (fun b => (at₁ b).unit lm.1 lm.2 (t.side e true).ok) with n|n
  · refine .inl ((fin _ _).mp (At.keeps ?_ n.2))
    rw [far]; exact left_at a
  · exact .inr ((fin _ _).mp ((at₁ n.1).keeps n.2))

/-! ### A calculation erasing the pending constant -/

/-- The default ⊥ in R erases the premise of the tensor holding ⊤. Its
other vertex, over the pending ⊤, is erased with it. -/
lemma erasing_step : Calculate forest both' [tt 0,nx 2] weakened [px 0]
    [gap top,nx 0] [px 0] := by
  refine Round.left (by simp [Cell.val]) (by simp [weakened,par,Cell.val]) ⟨True.intro,?_⟩
  have first : Sweep forest (run forest 2) (conj top P) weakened [px 0]
      [(tt 1,false),(tt 0,false)] [tt 2,tt 1] [gap P] := by
    refine Sweep.mix (w:=[(tt 1,false)]) (t:=[(tt 0,false)]) (.one 1) (.one 0) ⟨rfl,?_⟩
    exact fold_nil_both [P]
  refine Sweep.fire (a:=truth 1) (b:=atom 0 false 2) (w:=[(tt 0,false)]) (t:=[(nx 2,false)])
    (l:=[tt 1]) (m:=[nx 2]) rfl first (zero_ax 0 2) ?_
  let b : Rows := [gap P]
  refine ⟨gap bot,nx 0,[gap top],[nx 0],b,b,[px 0],b,rfl,.inl ?_,rfl,rfl,rfl,
    fold_nil_both [P],fold_nil_left [px 0]⟩
  exact ⟨[gap top,gap P],nx 0,[px 0],Round.erase (.right ..),
    plug 0 2 0 1 [P] ([gap top,gap P] ++ [px 0]),rfl⟩

lemma view_plain {Γ : ASeq} {X : Annals Γ} {zs : List Addr} (n : Enumerates Γ zs)
    (v : View X zs ([gap top,nx 0] ++ [px 0])) (j : JoinOK X) : UnitOK X := by
  have s : Sound ([gap top,nx 0] ++ [px 0]) :=
    (((Sound.ax 0 0).perm (.swap ..) : Sound [nx 0,px 0])).gap top
  have c := v.card n.1 s
  have d := v.colours n.1
  have c₁ : (Compound.ends ([gap top,nx 0] ++ [px 0])).card = 2 := by
    change Multiset.card (bag [atom 0 true 0,atom 0 false 0]) = 2
    simp [bag]
  have d₁ : (wires ([gap top,nx 0] ++ [px 0])).card = 1 := by
    change ((bag [atom 0 true 0,atom 0 false 0]).toFinset.image Prod.fst).card = 1
    simp [bag]
  rw [c₁,PWS.LKStar.Units.Image.vertex_count] at c
  rw [d₁] at d
  exact (PWS.LKStar.Units.Image.unitOK_plain j).mpr
    (PWS.LKStar.Units.Image.plain_of_pairs (by omega))

theorem erase_pending (N : Near C) (a : Inputs p) :
    ∃ t, Move C (start p) f t ∧ Blank (t.side f false).X pending := by
  obtain ⟨t,h,d⟩ := calculated_step (s:=start p) (e:=f) N.lawful N.admits
    (zs:=[pending,mNeg]) (ws:=[rPos]) f_todo (show diagram.A f = conj top P from rfl)
    (display a M) (display a R) erasing_step (fun n v j => view_plain n v j)
  exact ⟨t,h,blank_hits.mpr (mass_of d 0 rfl rfl rfl)⟩

/-! ### The exact classes of both orders -/

theorem ef_exact (N : Near C) (a : Inputs p) : Attains C (start p) [e,f] Z ↔ At Z lNeg lPos := by
  constructor
  · rintro ⟨X,h,i⟩
    exact (ef_at N a h).map i
  · intro h
    obtain ⟨X,o⟩ := (outcome_iff_order N.lawful).mpr (order_ef (p:=p))
    exact ⟨X,o,(ef_at N a o).iso boundary.1 boundary.2.1 h⟩

lemma last_e {t : State diagram} (h : Move C (start p) f t) : t.todo = {e} := by
  ext i
  rw [h.names]
  cases i <;> simp [start,e,f]

lemma continue_e (N : Near C) {t : State diagram} (h : Move C (start p) f t)
    (q : (Blank (t.side e false).X (diagram.port e false) ∧ UnitOK (t.side e false).X ∧
        Keeps (t.side e false).X Z) ∨
      (Blank (t.side e true).X (diagram.port e true) ∧ UnitOK (t.side e true).X ∧
        Keeps (t.side e true).X Z)) : Outcome C (start p) [f,e] Z := by
  have last := last_e h
  obtain ⟨u,r,g⟩ := (two_node_iff N.lawful last Z).mpr (erase_atCut N (t.last_frame last) q)
  exact ⟨u,.cons h (.cons r (.nil _)),g⟩

theorem fe_exact (N : Near C) (a : Inputs p) :
    Attains C (start p) [f,e] Z ↔ At Z lNeg lPos ∨ At Z mNeg rPos := by
  constructor
  · rintro ⟨X,h,i⟩
    exact (fe_at N a h).imp (fun h => h.map i) (fun h => h.map i)
  · obtain ⟨t,h,b⟩ := erase_pending N a
    have m : e ∈ t.todo := h.names.mpr ⟨by decide,e_todo⟩
    have last := last_e h
    have fr := t.last_frame last
    have far := f_far h
    have near := f_near h
    have bl := falsehood_blank (t.port m false) (t.side e false).X
    have bm : Blank (t.side e true).X (diagram.port e true) := by rw [near]; exact b
    have al : At (t.side e false).X lNeg lPos := by rw [far]; exact left_at a
    have am : At (t.side e true).X mNeg rPos := by rw [near]; exact erased_at N a h.result b
    have ul : UnitOK (t.side e false).X := by rw [far]; exact left_unit a
    have um : UnitOK (t.side e true).X := by
      have l₁ : (t.side e true).Γ mNeg = some (lit 0 true) :=
        (fr.right (by simp [Diagram.port,tag_eq,diagram,addr]) (fun n => by
          obtain ⟨⟨u,q⟩,_⟩ := Nat.card_eq_one_iff_exists.mp am.neg
          have := ((t.side e true).X.h u).live
          rw [q,n] at this; cases this)).symm.trans boundary.2.2.1
      have l₂ : (t.side e true).Γ rPos = some (lit 0 false) :=
        (fr.right (by simp [Diagram.port,tag_eq,diagram,addr]) (fun n => by
          obtain ⟨⟨u,q⟩,_⟩ := Nat.card_eq_one_iff_exists.mp am.pos
          have := ((t.side e true).X.h u).live
          rw [q,n] at this; cases this)).symm.trans boundary.2.2.2
      exact am.unit l₁ l₂ (t.side e true).ok
    rintro (q|q)
    · obtain ⟨X,_,k⟩ := erase_total fr bl
      exact ⟨X,continue_e N h (.inl ⟨bl,ul,k⟩),
        (al.keeps k).iso boundary.1 boundary.2.1 q⟩
    · obtain ⟨X,_,k⟩ := erase_total fr.swap bm
      exact ⟨X,continue_e N h (.inr ⟨bm,um,k⟩),
        (am.keeps k).iso boundary.2.2.1 boundary.2.2.2 q⟩

/-- The constant first loses a class, for every choice of the inputs with
these rows and in both calculi. -/
theorem order_subset (N : Near C) (a : Inputs p) :
    {Z | Attains C (start p) [e,f] Z} ⊂ {Z | Attains C (start p) [f,e] Z} := by
  refine ⟨fun Z h => (fe_exact N a).mpr (.inl ((ef_exact N a).mp h)),fun h => ?_⟩
  obtain ⟨t,m,b⟩ := erase_pending N a
  have am : ∃ Z : Annals diagram.Ω, At Z mNeg rPos := by
    have last := last_e m
    have bm : Blank (t.side e true).X (diagram.port e true) := by rw [f_near m]; exact b
    obtain ⟨X,_,k⟩ := erase_total (t.last_frame last).swap bm
    have := erased_at N a m.result b
    exact ⟨X,At.keeps (by rw [f_near m]; exact this) k⟩
  obtain ⟨Z,am⟩ := am
  exact kinds_apart ((ef_exact N a).mp (h ((fe_exact N a).mpr (.inr am)))) am

/-! ### Counting -/

theorem ef_collection (N : Near C) (a : Inputs p) :
    classes C (start p) [e,f] = {{Z | At Z lNeg lPos}} := by
  obtain ⟨X,o⟩ := (outcome_iff_order N.lawful).mpr (order_ef (p:=p))
  have eq {Y : Annals diagram.Ω} (h : At Y lNeg lPos) :
      {Z | Y.toData.Iso Z.toData} = {Z | At Z lNeg lPos} :=
    Set.ext fun Z => ⟨h.map,fun k => h.iso boundary.1 boundary.2.1 k⟩
  ext S
  constructor
  · rintro ⟨Y,q,rfl⟩
    exact eq (ef_at N a q)
  · rintro rfl
    exact ⟨X,o,(eq (ef_at N a o)).symm⟩

theorem fe_collection (N : Near C) (a : Inputs p) :
    classes C (start p) [f,e] = {{Z | At Z lNeg lPos},{Z | At Z mNeg rPos}} := by
  have eq₁ {Y : Annals diagram.Ω} (h : At Y lNeg lPos) :
      {Z | Y.toData.Iso Z.toData} = {Z | At Z lNeg lPos} :=
    Set.ext fun Z => ⟨h.map,fun k => h.iso boundary.1 boundary.2.1 k⟩
  have eq₂ {Y : Annals diagram.Ω} (h : At Y mNeg rPos) :
      {Z | Y.toData.Iso Z.toData} = {Z | At Z mNeg rPos} :=
    Set.ext fun Z => ⟨h.map,fun k => h.iso boundary.2.2.1 boundary.2.2.2 k⟩
  have near : ∃ Z : Annals diagram.Ω, At Z lNeg lPos :=
    let ⟨X,o⟩ := (outcome_iff_order N.lawful).mpr (order_ef (p:=p))
    ⟨X,ef_at N a o⟩
  have other : ∃ Z : Annals diagram.Ω, At Z mNeg rPos := by
    by_contra n
    refine (order_subset N a).2 fun Z h => (ef_exact N a).mpr ?_
    exact ((fe_exact N a).mp h).resolve_right fun k => n ⟨Z,k⟩
  ext S
  constructor
  · rintro ⟨Y,q,rfl⟩
    exact (fe_at N a q).imp eq₁ eq₂
  · rintro (rfl|rfl)
    · obtain ⟨Z,h⟩ := near
      obtain ⟨X,o,i⟩ := (fe_exact N a).mpr (.inl h)
      exact ⟨X,o,(eq₁ (h.map (iso_symm i))).symm⟩
    · obtain ⟨Z,h⟩ := other
      obtain ⟨X,o,i⟩ := (fe_exact N a).mpr (.inr h)
      exact ⟨X,o,(eq₂ (h.map (iso_symm i))).symm⟩

/-- One class against two, for the same four external occurrences. -/
theorem order_counts (N : Near C) (a : Inputs p) :
    (classes C (start p) [e,f]).ncard = 1 ∧ (classes C (start p) [f,e]).ncard = 2 := by
  rw [ef_collection N a,fe_collection N a]
  refine ⟨Set.ncard_singleton _,Set.ncard_pair fun h => ?_⟩
  obtain ⟨X,o⟩ := (outcome_iff_order N.lawful).mpr (order_ef (p:=p))
  have k := ef_at N a o
  exact kinds_apart k ((Set.ext_iff.mp h X).mp k)

/-- The separation for both unit calculi, on inputs in the weak image. -/
theorem constant_order : ∃ p : diagram.Input, Inputs p ∧
    (classes @Reduce (start p) [e,f]).ncard = 1 ∧ (classes @Reduce (start p) [f,e]).ncard = 2 ∧
    (classes @WeakReduce (start p) [e,f]).ncard = 1 ∧
    (classes @WeakReduce (start p) [f,e]).ncard = 2 := by
  obtain ⟨p,a⟩ := inputs
  exact ⟨p,a,(order_counts full_near a).1,(order_counts full_near a).2,
    (order_counts weak_near a).1,(order_counts weak_near a).2⟩

end Chain

end PWS.LKStar.Units.Structural.CutTree
