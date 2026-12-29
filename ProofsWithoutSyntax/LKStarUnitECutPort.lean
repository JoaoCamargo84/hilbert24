import ProofsWithoutSyntax.LKStarUnitDImage
import ProofsWithoutSyntax.LKStarCutPort

/-! G7e. A literal port in an arbitrary unit Annals proof.

All graphs in this section live on signed coordinates. The second end of
a singleton colour is an isolated coordinate with no vertex. It is never
counted, and every site is assigned to actual vertices only. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Image

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Perm (Addr ASeq)
open PWS.LKStar.Image (Legal legal_of_nice)
open Ports (flip)

variable {ι : Type} {Γ : ASeq} {X Y : Annals Γ} {u v : Token ι} {z : Addr}
  {name : ι → Option ℕ} {G : SimpleGraph (Token ι)}

/-- Forget the coordinates with no vertex. -/
def living (name : ι → Option ℕ) (G : SimpleGraph (Token ι)) :
    SimpleGraph (Units.Ends name) where
  Adj u v := G.Adj u.val v.val
  symm := ⟨fun _ _ e => e.symm⟩
  loopless := ⟨fun _ e => G.irrefl e⟩

lemma nice_of_legal [ne : Nonempty ι] (p : P4Free G) (l : Legal G.Adj) :
    LKStar.Weak.NiceGraph G (LKStar.wireColour ι) := by
  refine ⟨isCograph_iff.mpr ⟨⟨(ne.some,false)⟩,p⟩,fun u v a b => l.proper b a,?_,?_⟩
  · intro u
    rw [LKStar.wire_class,Set.ncard_pair (by simp)]
  · intro U b k
    exact l.nice U k.1 (fun x m => (b x m).2 (show x.1 = (flip x).1 from rfl)) k.2

/-- Restricting a nice graph to its vertices keeps every pair and turns
each coordinate class with a missing end into a singleton. -/
theorem nice_living (n : Nonempty ι) (a : LKStar.Weak.NiceGraph G (LKStar.wireColour ι)) :
    LKStar.Weak.NiceGraph (living name G) (Units.wireColour name) := by
  refine ⟨isCograph_iff.mpr ⟨⟨Units.first name n.some⟩,?_⟩,?_,?_,?_⟩
  · intro u v w x
    exact (isCograph_iff.mp a.1).2 u.val v.val w.val x.val
  · intro u v e
    exact a.2.1 (v:=u.val) (w:=v.val) e
  · intro u
    cases e : name u.val.1 with
    | none => simp [singleton_class u e]
    | some i =>
      rw [pair_class u e]
      have n : first name u.val.1 ≠ second u.val.1 e :=
        fun d => Bool.false_ne_true (congrArg (fun t : Units.Ends name => t.val.2) d)
      rw [Set.ncard_pair n]
  rintro U hu ⟨⟨x,hx⟩,hm⟩
  apply a.2.2.2 (Subtype.val '' U)
  · rintro _ ⟨u,mu,rfl⟩
    obtain ⟨sz,sub⟩ := hu u mu
    have e : (name u.val.1).isSome := by
      cases b : name u.val.1 with
      | none => simp [singleton_class u b] at sz
      | some _ => rfl
    refine ⟨by rw [LKStar.wire_class,Set.ncard_pair (by simp)],?_⟩
    intro v b
    change u.val.1 = v.1 at b
    have m : hasEnd (name v.1) v.2 := by simp [hasEnd,← b,e]
    exact ⟨⟨v,m⟩,sub b,rfl⟩
  refine ⟨⟨_,x,hx,rfl⟩,?_⟩
  rintro _ ⟨u,mu,rfl⟩
  obtain ⟨v,⟨mv,d⟩,un⟩ := hm u mu
  refine ⟨v.val,⟨⟨v,mv,rfl⟩,d⟩,?_⟩
  rintro _ ⟨⟨w,mw,rfl⟩,e⟩
  exact congrArg Subtype.val (un w ⟨mw,e⟩)

namespace Signing
variable (d : Signing X ι)

abbrev Live (u : Token ι) : Prop := hasEnd (d.name u.1) u.2 = true

/-- The coordinates that are vertices. -/
def vertex : X.W ≃ Units.Ends d.name :=
  Equiv.ofBijective (fun x => ⟨d.e x,(d.live _).mp ⟨x,rfl⟩⟩) ⟨
    fun _ _ h => d.e.injective (congrArg Subtype.val h),fun u => by
      obtain ⟨x,e⟩ := (d.live u.val).mpr u.property
      exact ⟨x,Subtype.ext e⟩⟩

@[simp] lemma vertex_val (x : X.W) : (d.vertex x).val = d.e x := rfl

lemma e_symm (u : Units.Ends d.name) : d.e (d.vertex.symm u) = u.val :=
  congrArg Subtype.val (d.vertex.apply_symm_apply u)

def tip (u : Units.Ends d.name) : Site Γ := X.h (d.vertex.symm u)

@[simp] lemma tip_vertex (x : X.W) : d.tip (d.vertex x) = X.h x :=
  congrArg X.h (d.vertex.symm_apply_apply x)

lemma tip_label (u : Units.Ends d.name) : (d.tip u).label = unitLabel d.name u.val := by
  rw [tip,d.label,e_symm]

lemma adj_live (e : d.C.Adj u v) : d.Live u := by
  obtain ⟨x,_,_,rfl,_⟩ := e
  exact (d.live _).mp ⟨x,rfl⟩

lemma hom_tip {u v : Units.Ends d.name} (e : d.C.Adj u.val v.val) :
    (target Γ).Adj (d.tip u) (d.tip v) := by
  rw [← d.e_symm u,← d.e_symm v,d.adj] at e
  exact X.isSkewFibration.1 e

lemma rows_iff {s : Path} : d.rows z u s ↔
    ∃ h : d.Live u, (d.tip ⟨u,h⟩).z = z ∧ (d.tip ⟨u,h⟩).path = s := by
  constructor
  · rintro ⟨x,rfl,m⟩
    refine ⟨(d.live _).mp ⟨x,rfl⟩,?_⟩
    have e := d.tip_vertex x
    unfold vertex at e
    change (d.tip ⟨d.e x,_⟩) = _ at e
    rw [e]; exact m
  · rintro ⟨h,m⟩
    exact ⟨d.vertex.symm ⟨u,h⟩,d.e_symm ⟨u,h⟩,m⟩

/-- On signed coordinates every proof has the same graph conditions as
in the unit-free calculus. -/
theorem nice : LKStar.Weak.NiceGraph d.C (LKStar.wireColour ι) := by
  obtain ⟨x⟩ := X.isCograph.1
  let _ : Nonempty ι := ⟨(d.e x).1⟩
  apply nice_of_legal _ d.legal
  rintro a b c e ⟨m,n,k,h⟩
  obtain ⟨x,rfl⟩ := (d.live _).mpr (d.adj_live m)
  obtain ⟨y,rfl⟩ := (d.live _).mpr (d.adj_live n)
  obtain ⟨z,rfl⟩ := (d.live _).mpr (d.adj_live k)
  obtain ⟨w,rfl⟩ := (d.live _).mpr (d.adj_live k.symm)
  simp only [d.adj] at m n k h
  exact (isCograph_iff.mp X.isCograph).2 x y z w ⟨m,n,k,h⟩

end Signing
end PWS.LKStar.Units.Image

namespace PWS.LKStar.Units.Structural.Atomic

open PWS.LKStar.Units.Image Graph
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)
open Ports (flip)

/-- An arbitrary unit Annals proof, with one distinguished literal
root. Signing only chooses names for the given classes. -/
structure Port where
  Γ : ASeq
  x : Addr
  a : ℕ
  s : Bool
  lit : Γ x = some (.lit a s)
  X : Annals Γ
  ι : Type
  [fin : Fintype ι]
  d : Signing X ι

attribute [instance] Port.fin

namespace Port

def of {Γ : ASeq} (X : Annals Γ) {x : Addr} {a : ℕ} {s : Bool}
    (lit : Γ x = some (.lit a s)) : Port :=
  let d := Classical.choice (signing X)
  letI := Fintype.ofInjective (fun i => (d.representative i).choose) (by
    intro i j h
    have a := (d.representative i).choose_spec
    have b := (d.representative j).choose_spec
    rw [show (d.representative i).choose = _ from h] at a
    exact congrArg Prod.fst (a.symm.trans b))
  ⟨Γ,x,a,s,lit,X,_,d⟩

variable (P : Port)
abbrev T := Token P.ι
abbrev Live (u : P.T) : Prop := P.d.Live u
abbrev V := Units.Ends P.d.name
abbrev g := P.d.C
abbrev tip : P.V → Site P.Γ := P.d.tip
abbrev rows : Addr → P.T → Path → Prop := P.d.rows

/-- The coordinate is a vertex and lies on the distinguished root. -/
def atRoot (u : P.T) := ∃ h : P.Live u, (P.tip ⟨u,h⟩).z = P.x
def used (i : P.ι) := P.atRoot (i,P.s)
abbrev Hit := { i // P.used i }
abbrev Rest := { i // ¬ P.used i }
def mult := Nat.card P.Hit

variable {P} {u v : P.T}

lemma lit_label (a : ℕ) (b : Bool) (v : (FG (.lit a b)).V) :
    (FG (.lit a b)).label v = if b then .neg a else .pos a := by
  cases b <;> rfl

lemma lit_eq (a : ℕ) (b : Bool) (v w : (FG (.lit a b)).V) : v = w := by
  cases b <;> exact Subsingleton.elim (α:=Unit) v w

/-- A vertex on a literal root belongs to a pair of the right polarity. -/
lemma root_info (h : P.atRoot u) : P.d.name u.1 = some P.a ∧ u.2 = P.s := by
  obtain ⟨live,z⟩ := h
  have l : (P.tip ⟨u,live⟩).label = unitLabel P.d.name u := P.d.tip_label _
  generalize P.tip ⟨u,live⟩ = p at l z
  obtain ⟨y,A,m,w⟩ := p
  change y = P.x at z
  subst y
  have eq := Option.some.inj (m.symm.trans P.lit)
  subst A
  change (FG (.lit P.a P.s)).label w = _ at l
  rw [lit_label] at l
  cases n : P.d.name u.1 <;> cases e : P.s <;> cases f : u.2 <;>
    simp [unitLabel,n,e,f] at l ⊢ <;> exact l.symm

lemma used_of (h : P.atRoot u) : P.used u.1 := by
  unfold used
  rwa [← (root_info h).2,Prod.mk.eta]

lemma hit_name (i : P.Hit) : P.d.name i.val = some P.a := (root_info i.property).1

/-- Both ends of a colour meeting the cut root are vertices. -/
lemma hit_live (i : P.Hit) (b : Bool) : P.Live (i.val,b) := by
  change hasEnd (P.d.name i.val) b = true
  rw [hit_name i]; simp [hasEnd]

lemma isolated (h : P.atRoot u) : ¬ P.g.Adj u v := by
  intro e
  obtain ⟨live,z⟩ := h
  have adj := P.d.hom_tip (u:=⟨u,live⟩) (v:=⟨v,P.d.adj_live e.symm⟩) e
  change (target P.Γ).Adj (P.tip _) (P.tip _) at adj
  generalize P.tip ⟨u,live⟩ = p at z adj
  generalize P.tip ⟨v,_⟩ = q at adj
  cases adj with
  | @here y A m a b k =>
    change y = P.x at z
    subst y
    have eq := Option.some.inj (m.symm.trans P.lit)
    subst A
    have r := lit_eq P.a P.s a b
    subst b
    exact (FG _).G.irrefl k

lemma partner_out (h : P.atRoot u) : ¬ P.atRoot (flip u) := by
  intro k
  have e := (root_info k).2.trans (root_info h).2.symm
  change (!u.2) = u.2 at e
  cases f : u.2 <;> simp [f] at e

/-- The opposite end of a hit literal is a vertex, and is the only other
vertex of its colour. A singleton never meets the cut root. -/
lemma unique_partner (P : Port) (x : P.X.W) (h : (P.X.h x).z = P.x) :
    ∃! w, w ≠ x ∧ P.X.colouring.r x w := by
  have r : P.atRoot (P.d.e x) := by
    refine ⟨(P.d.live _).mp ⟨x,rfl⟩,?_⟩
    have e := P.d.tip_vertex x
    exact (congrArg Site.z e).trans h
  have live : P.Live (flip (P.d.e x)) := by
    change hasEnd (P.d.name (P.d.e x).1) _ = true
    rw [(root_info r).1]; simp [hasEnd]
  obtain ⟨y,e⟩ := (P.d.live _).mpr live
  refine ⟨y,⟨?_,(P.d.colour _ _).mpr (by rw [e]; rfl)⟩,?_⟩
  · rintro rfl
    exact Ports.flip_ne _ e.symm
  · rintro w ⟨n,m⟩
    rcases Ports.same_pair _ _ ((P.d.colour _ _).mp m) with a|a
    · exact (n (P.d.e.injective a).symm).elim
    · exact P.d.e.injective (by rw [e,a,Ports.flip_flip])

/-- Identifies the indices with exactly the preimage in the original proof. -/
def fibre (P : Port) : P.Hit ≃ {v // (P.X.h v).z = P.x} :=
  Equiv.ofBijective (fun i => ⟨P.d.vertex.symm ⟨(i.val,P.s),i.property.1⟩,i.property.2⟩) (by
    constructor
    · intro i j h
      have k : P.d.vertex.symm ⟨(i.val,P.s),i.property.1⟩ =
          P.d.vertex.symm ⟨(j.val,P.s),j.property.1⟩ := congrArg (fun t => t.val) h
      have e := congrArg (fun t => t.val.1) (P.d.vertex.symm.injective k)
      exact Subtype.ext e
    · rintro ⟨w,m⟩
      have h : P.atRoot (P.d.e w) :=
        ⟨(P.d.live _).mp ⟨w,rfl⟩,(congrArg Site.z (P.d.tip_vertex w)).trans m⟩
      refine ⟨⟨(P.d.e w).1,used_of h⟩,Subtype.ext ?_⟩
      rw [Equiv.symm_apply_eq]
      apply Subtype.ext
      change ((P.d.e w).1,P.s) = P.d.e w
      rw [← (root_info h).2,Prod.mk.eta])

lemma mult_eq (P : Port) : P.mult = Nat.card {v // (P.X.h v).z = P.x} :=
  Nat.card_congr P.fibre

end Port

/-- The two contexts survive verbatim. This definition allows a removed
address on one side to be used in the other context. -/
structure Frame (L R : Port) (Ω : ASeq) : Prop where
  atom : L.a = R.a
  sign : R.s = !L.s
  left : ∀ {z}, z ≠ L.x → L.Γ z ≠ none → Ω z = L.Γ z
  right : ∀ {z}, z ≠ R.x → R.Γ z ≠ none → Ω z = R.Γ z
  apart : ∀ {z}, z ≠ L.x → L.Γ z ≠ none → z ≠ R.x → R.Γ z ≠ none → False
  cover : ∀ {z}, Ω z ≠ none → (z ≠ L.x ∧ L.Γ z ≠ none) ∨ (z ≠ R.x ∧ R.Γ z ≠ none)

variable {L R : Port} {Ω : ASeq}

theorem Frame.swap (h : Frame L R Ω) : Frame R L Ω where
  atom := h.atom.symm
  sign := by simp [h.sign]
  left := h.right
  right := h.left
  apart := fun a b c d => h.apart c d a b
  cover := fun m => (h.cover m).symm

/-- The orientation erases the right input if the left cut root is
unused. When both are unused either orientation is available. -/
def Allowed (L R : Port) : Prop := Nonempty L.Hit → Nonempty R.Hit

lemma choose_side (L R : Port) : Allowed L R ∨ Allowed R L := by
  by_cases m : Nonempty R.Hit
  · exact Or.inl (fun _ => m)
  exact Or.inr (fun a => (m a).elim)

end PWS.LKStar.Units.Structural.Atomic
