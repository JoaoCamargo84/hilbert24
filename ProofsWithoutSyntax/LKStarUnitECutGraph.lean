import ProofsWithoutSyntax.LKStarUnitECutPort

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Atomic

open PWS.LKStar.Units.Image Graph
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)
open Ports (flip)

variable {L R L' R' : Port} {Ω : ASeq}

/-! ## One copy of R per hit on L

Retain both ends of each copied colour. The old cut end on the right
now represents a clone of the corresponding left partner. -/

abbrev Wires (L R : Port) := L.Rest ⊕ L.Hit × R.ι
abbrev Ends (L R : Port) := Token (Wires L R)
abbrev Origin (L R : Port) := L.T ⊕ L.Hit × R.T

def old (i : L.Rest) (b : Bool) : Ends L R := (.inl i,b)
def cp (i : L.Hit) (v : R.T) : Ends L R := (.inr (i,v.1),v.2)

def proj (L R : Port) : Ends L R → Origin L R
  | (.inl i,b) => .inl (i.val,b)
  | (.inr (i,j),b) => if R.atRoot (j,b) then .inl (i.val,b) else .inr (i,j,b)

@[simp] lemma proj_old (i : L.Rest) (b : Bool) :
    proj L R (old i b) = .inl (i.val,b) := rfl

lemma proj_cp (i : L.Hit) {v : R.T} (h : ¬ R.atRoot v) :
    proj L R (cp i v) = .inr (i,v) := ite_eq_right h

lemma proj_hit (i : L.Hit) {v : R.T} (h : R.atRoot v) :
    proj L R (cp i v) = .inl (i.val,v.2) := ite_eq_left h

lemma cp_inj (i : L.Hit) : Function.Injective (cp (R:=R) i) := by
  rintro ⟨j,b⟩ ⟨k,c⟩ h
  simpa [cp] using h

lemma proj_left (h : Frame L R Ω) {w : Ends L R} {u : L.T}
    (e : proj L R w = .inl u) : ¬ L.atRoot u := by
  rcases w with ⟨i|⟨i,j⟩,b⟩
  · change Sum.inl (i.val,b) = _ at e
    cases e
    exact fun k => i.property (Port.used_of k)
  · simp only [proj] at e
    split at e
    next k =>
      cases e
      intro c
      have n : b = R.s := (Port.root_info k).2
      have m : b = L.s := (Port.root_info c).2
      have a := m.symm.trans (n.trans h.sign)
      cases d : L.s <;> simp [d] at a
    next => cases e

lemma proj_right {w : Ends L R} {i : L.Hit} {v : R.T}
    (e : proj L R w = .inr (i,v)) : ¬ R.atRoot v ∧ w = cp i v := by
  rcases w with ⟨a|⟨a,j⟩,b⟩ <;> simp only [proj] at e
  · cases e
  split at e <;> cases e
  exact ⟨by assumption,rfl⟩

lemma lift_left (h : Frame L R Ω) (ok : Allowed L R) {u : L.T}
    (n : ¬ L.atRoot u) : ∃ w, proj L R w = .inl u := by
  rcases u with ⟨a,b⟩
  by_cases p : L.used a
  · let i : L.Hit := ⟨a,p⟩
    obtain ⟨j⟩ := ok ⟨i⟩
    have m : b ≠ L.s := by rintro rfl; exact n p
    have e : R.s = b := by rw [h.sign]; cases b <;> cases d : L.s <;> simp_all
    exact ⟨cp i (j.val,R.s),(proj_hit (R:=R) i (v:=(j.val,R.s)) j.property).trans
      (by change Sum.inl (a,R.s) = _; rw [e])⟩
  exact ⟨old ⟨a,p⟩ b,rfl⟩

def rel (L R : Port) : Origin L R → Origin L R → Prop
  | .inl u, .inl v => L.g.Adj u v
  | .inr (i,u), .inr (j,v) => i = j ∧ R.g.Adj u v
  | _,_ => False

def graphOf (L R : Port) : SimpleGraph (Ends L R) where
  Adj u v := rel L R (proj L R u) (proj L R v)
  symm := by
    constructor
    intro x y
    cases proj L R x <;> cases proj L R y <;> simp only [rel]
    · exact fun e => e.symm
    · exact id
    · exact id
    · exact fun e => ⟨e.1.symm,e.2.symm⟩
  loopless := by
    constructor
    intro x e
    cases p : proj L R x <;> rw [p] at e
    · exact L.g.irrefl e
    · exact R.g.irrefl e.2

lemma adj_def (u v : Ends L R) :
    (graphOf L R).Adj u v ↔ rel L R (proj L R u) (proj L R v) := Iff.rfl

lemma p4free (L R : Port) : P4Free (graphOf L R) := by
  intro a b c d
  have l := (isCograph_iff.mp L.d.nice.1).2
  have r := (isCograph_iff.mp R.d.nice.1).2
  simp only [IsP4,adj_def]
  rcases proj L R a with x|⟨i,x⟩ <;> rcases proj L R b with y|⟨j,y⟩ <;>
    rcases proj L R c with z|⟨k,z⟩ <;> rcases proj L R d with t|⟨p,t⟩ <;>
    simp only [rel,false_and,and_false,not_false_eq_true]
  · exact l x y z t
  · rintro ⟨⟨rfl,m⟩,⟨rfl,n⟩,⟨rfl,e⟩,a,b,c⟩
    exact r x y z t ⟨m,n,e,fun f => a ⟨rfl,f⟩,fun f => b ⟨rfl,f⟩,fun f => c ⟨rfl,f⟩⟩

lemma nonempty_ends (L R : Port) : Nonempty (Ends L R) := by
  obtain ⟨i,b⟩ := L.d.nice.1.1.some
  by_cases m : L.used i
  · obtain ⟨j,c⟩ := R.d.nice.1.1.some
    exact ⟨cp ⟨i,m⟩ (j,c)⟩
  exact ⟨old ⟨i,m⟩ b⟩

lemma proper (L R : Port) : IsColouring (graphOf L R) (LKStar.wireColour _) := by
  rintro ⟨w,b⟩ ⟨v,c⟩ h
  change w = v at h
  subst v
  rcases w with i | ⟨i,j⟩
  · exact fun e => L.d.nice.2.1 (v:=(i.val,b)) (w:=(i.val,c)) rfl e
  rw [adj_def]
  simp only [proj]
  split_ifs <;> simp only [rel,true_and,not_false_eq_true]
  · exact L.d.nice.2.1 rfl
  · exact R.d.nice.2.1 rfl

end PWS.LKStar.Units.Structural.Atomic
