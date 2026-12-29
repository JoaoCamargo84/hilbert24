import ProofsWithoutSyntax.LKStarG6Listed

namespace PWS.LKStar.Image

open PWS.LKStar.Formula Graph
open Perm (Addr ASeq)
open Weak (Site FG)

namespace Examples

/-!
The five wires are r and two copies each of p and q. A positive
vertex is adjacent to the other two letters in its own triangle.
The two triangles meet exactly at r. Negative vertices are isolated.
-/

abbrev Tone := Option Bool
abbrev Wire := Option (Bool × Bool)
abbrev U := Token Wire

def letter : Wire → Tone
  | none => none
  | some (a,_) => some a

def atom : Tone → ℕ
  | some false => 0
  | some true => 1
  | none => 2

def bond : Wire → Wire → Prop
  | none,none => False
  | none,some _ | some _,none => True
  | some (a,i),some (b,j) => a ≠ b ∧ i = j

lemma bond_symm {x y} (m : bond x y) : bond y x := by
  rcases x with _|⟨a,i⟩ <;> rcases y with _|⟨b,j⟩ <;> simp [bond] at *
  exact ⟨Ne.symm m.1,m.2.symm⟩

lemma bond_diff {x y} (m : bond x y) : letter x ≠ letter y := by
  rcases x with _|⟨a,i⟩ <;> rcases y with _|⟨b,j⟩ <;> simp [bond,letter] at *
  exact m.1

lemma bond_lift (x : Wire) (c : Tone) (m : letter x ≠ c) : ∃ y, bond x y ∧ letter y = c := by
  rcases x with _|⟨a,i⟩ <;> rcases c with _|b
  · exact (m rfl).elim
  · exact ⟨some (b,false),trivial,rfl⟩
  · exact ⟨none,trivial,rfl⟩
  · exact ⟨some (b,i),⟨fun e => m (congrArg some e),rfl⟩,rfl⟩

def C : SimpleGraph U where
  Adj u v := u.2 = false ∧ v.2 = false ∧ bond u.1 v.1
  symm := ⟨fun _ _ m => ⟨m.2.1,m.1,bond_symm m.2.2⟩⟩
  loopless := ⟨fun _ m => bond_diff m.2.2 rfl⟩

lemma no_path : ∀ (a b c d : Wire), bond a b → bond b c → bond c d →
    bond a c ∨ bond a d ∨ bond b d := by
  rintro (_|⟨a,i⟩) (_|⟨b,j⟩) (_|⟨c,k⟩) (_|⟨d,l⟩) <;> simp [bond]
  intro ab ij bc jk cd kl
  subst j k l
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

theorem cograph : IsCograph C := by
  refine ⟨⟨(none,false)⟩,?_⟩
  rintro a b c d _ ⟨ab,bc,cd,ac,ad,bd⟩
  rcases no_path _ _ _ _ ab.2.2 bc.2.2 cd.2.2 with h|h|h
  · exact ac ⟨ab.1,cd.1,h⟩
  · exact ad ⟨ab.1,cd.2.1,h⟩
  · exact bd ⟨bc.1,cd.2.1,h⟩

lemma colouring : IsColouring C (wireColour Wire) :=
  fun _ _ e m => bond_diff m.2.2 (congrArg letter e)

theorem nice : IsNice C (wireColour Wire) := by
  constructor
  · intro u
    rw [wire_class,Set.ncard_pair (by simp)]
  · rintro S h ⟨⟨x,m⟩,n⟩
    have k : (x.1,true) ∈ S := (h x m).2 rfl
    obtain ⟨_,⟨_,e⟩,_⟩ := n _ k
    exact Bool.noConfusion e.1

abbrev P := lit 0 false
abbrev Q := lit 1 false
abbrev R := lit 2 false
abbrev L := conj (conj P Q) R
abbrev D := conj P (conj Q R)
abbrev negs : Seq := [lit 0 true,lit 1 true,lit 2 true]

structure Triangle (A : Formula) where
  key : Tone ≃ (FG A).V
  label : ∀ a, (FG A).label (key a) = .pos (atom a)
  adj : ∀ a b, (FG A).G.Adj (key a) (key b) ↔ a ≠ b

def leftKey : Tone ≃ (FG L).V where
  toFun
    | none => Sum.inr ()
    | some false => Sum.inl (Sum.inl ())
    | some true => Sum.inl (Sum.inr ())
  invFun
    | .inr _ => none
    | .inl (.inl _) => some false
    | .inl (.inr _) => some true
  left_inv := by rintro (_|(_|_)) <;> rfl
  right_inv := by rintro ((_|_)|_) <;> rfl

def rightKey : Tone ≃ (FG D).V where
  toFun
    | none => Sum.inr (Sum.inr ())
    | some false => Sum.inl ()
    | some true => Sum.inr (Sum.inl ())
  invFun
    | .inr (.inr _) => none
    | .inl _ => some false
    | .inr (.inl _) => some true
  left_inv := by rintro (_|(_|_)) <;> rfl
  right_inv := by rintro (_|(_|_)) <;> rfl

def lhs : Triangle L where
  key := leftKey
  label := by rintro (_|(_|_)) <;> rfl
  adj := by
    rintro (_|(_|_)) (_|(_|_)) <;>
      first | exact iff_of_true trivial (by decide) | exact iff_of_false id (by decide)

def rhs : Triangle D where
  key := rightKey
  label := by rintro (_|(_|_)) <;> rfl
  adj := by
    rintro (_|(_|_)) (_|(_|_)) <;>
      first | exact iff_of_true trivial (by decide) | exact iff_of_false id (by decide)

def deny : Tone → (seqGraph negs).V
  | some false => Sum.inl ()
  | some true => Sum.inr (Sum.inl ())
  | none => Sum.inr (Sum.inr (Sum.inl ()))

lemma deny_label : ∀ c, (seqGraph negs).label (deny c) = .neg (atom c) := by
  rintro (_|(_|_)) <;> rfl

lemma silent : ∀ c y, ¬ (seqGraph negs).G.Adj (deny c) y := by
  rintro (_|(_|_)) (⟨⟩|(⟨⟩|(⟨⟩|y))) h <;>
    first | exact h | exact (seqGraph negs).G.irrefl h

variable {A : Formula} (t : Triangle A)

def send : U → (seqGraph (A :: negs)).V
  | (x,false) => Sum.inl (t.key (letter x))
  | (x,true) => Sum.inr (deny (letter x))

lemma skew : IsSkewFibration C (seqGraph (A :: negs)).G (send t) := by
  constructor
  · rintro ⟨x,a⟩ ⟨y,b⟩ ⟨ha,hb,k⟩
    change a = false at ha
    change b = false at hb
    subst a b
    exact (t.adj _ _).mpr (bond_diff k)
  · rintro ⟨x,_|_⟩ (v|v) e
    · obtain ⟨c,rfl⟩ := t.key.surjective v
      obtain ⟨y,h,m⟩ := bond_lift x c ((t.adj _ _).mp e)
      exact ⟨(y,false),⟨rfl,rfl,h⟩,fun n => (t.adj _ _).mp n m⟩
    · exact False.elim e
    · exact False.elim e
    · exact (silent _ _ e).elim

/-- A genuine Hughes proof for either formula. -/
def proof : Listed (A :: negs) where
  W := U
  C := C
  colouring := wireColour Wire
  h := send t
  isCograph := cograph
  isColouring := colouring
  isNice := nice
  isSkewFibration := skew t
  axiomatic := by
    intro u
    exact .inr ⟨(u.1,false),(u.1,true),by simp,wire_class u,atom (letter u.1),
      .inl ⟨t.label _,deny_label _⟩⟩

/-- The change of brackets induces a label-preserving graph isomorphism
of targets and carries one leaf map to the other. -/
theorem rebracket :
    ∃ e : (seqGraph (L :: negs)).V ≃ (seqGraph (D :: negs)).V,
      (∀ x y, (seqGraph (L :: negs)).G.Adj x y ↔ (seqGraph (D :: negs)).G.Adj (e x) (e y)) ∧
      (∀ x, (seqGraph (D :: negs)).label (e x) = (seqGraph (L :: negs)).label x) ∧
      ∀ u, e (send lhs u) = send rhs u := by
  let e := lhs.key.symm.trans rhs.key
  have k (c) : e (lhs.key c) = rhs.key c := by simp [e]
  refine ⟨Equiv.sumCongr e (Equiv.refl (seqGraph negs).V),?_,?_,?_⟩
  · rintro (x|x) (y|y)
    · obtain ⟨a,rfl⟩ := lhs.key.surjective x
      obtain ⟨b,rfl⟩ := lhs.key.surjective y
      change (FG L).G.Adj _ _ ↔ (FG D).G.Adj (e _) (e _)
      rw [k,k,lhs.adj,rhs.adj]
    all_goals exact Iff.rfl
  · rintro (x|x)
    · obtain ⟨a,rfl⟩ := lhs.key.surjective x
      change (FG D).label (e _) = (FG L).label _
      rw [k,lhs.label,rhs.label]
    · rfl
  · rintro ⟨x,_|_⟩
    · exact congrArg Sum.inl (k _)
    · rfl

end Examples

end PWS.LKStar.Image
