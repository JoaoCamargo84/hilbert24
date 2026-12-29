import ProofsWithoutSyntax.LKStarUnitEElementaryPreserve

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Elementary

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val)
open PWS.LKStar.Units.Structural.Compound Cell


/-! # Rank bounds and routing at every depth

The number on a principal link is a bound on the ranks of both
children. It is not a bound on the number of elementary moves.
A suspended routing link remembers an actual permutation. -/

def Link.valid : Link → Prop
  | .route w t => w.Perm t
  | .wait _ n _ _ _ _ y _ => rank y.ty ≤ n
  | _ => True

def Branch.valid : Branch → Prop
  | .fire n z _ => rank z.ty ≤ n+1
  | _ => True

def Ranked : Panel → Prop
  | .cut n x _ _ _ => rank x.ty ≤ n
  | .send n A _ _ _ => rank A ≤ n+1
  | .one o a => o.valid ∧ Ranked a
  | .two o a b => o.valid ∧ Ranked a ∧ Ranked b
  | _ => True

variable {n : ℕ} {x y z u v : Slot} {l m d e p q f k a b c g : Rows}
  {A B : Formula} {s t w : Marks} {i : ℕ} {K : Set ℕ} {r : Bool}
  {L D M E : Seq} {j h : Val ℕ}


lemma fire_budget (t : Fork (.fire n z f) (ctx (x::l)) (ctx d)
    (ctx (y::m)) (ctx e) L D) (h : rank z.ty ≤ n+1) :
    rank x.ty ≤ n ∧ rank y.ty ≤ n := by
  generalize h₁ : ctx (x::l) = X at t
  generalize h₂ : ctx (y::m) = Y at t
  generalize hd : ctx d = Z at t
  generalize he : ctx e = W at t
  cases t with
  | fire g =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj h₁
    obtain ⟨rfl,rfl⟩ := List.cons.inj h₂
    rw [g,rank_dual,rank] at h
    omega

theorem Redex.ranked {a b : Panel} (h : Redex a b) (k : Typed a L D)
    (r : Ranked a) : Ranked b := by
  cases h with
  | left => exact r
  | right =>
    cases k with
    | cut d => exact ⟨trivial,by simpa only [Ranked,d,rank_dual] using r⟩
  | route e => exact ⟨e,r⟩
  | pad | par | add => exact ⟨trivial,r⟩
  | split => exact r
  | mix | tensor => exact ⟨trivial,r,r⟩
  | fire =>
    refine ⟨?_,r,r⟩
    simpa only [Branch.valid,k.send_inv.1,rank_dual,Ranked] using r
  | firstL =>
    have i := fire_budget k.branch r.1
    exact ⟨i.2,i.1⟩
  | firstR => exact fire_budget k.branch r.1
  | second => exact ⟨trivial,r.1⟩
  | rebuild | brokenL | brokenR | «seal» | merge => exact ⟨trivial,trivial⟩
  | _ => trivial

theorem Tick.ranked {a b : Panel} (h : Tick a b) (k : Typed a L D)
    (r : Ranked a) : Ranked b := by
  induction h generalizing L D with
  | root i => exact i.ranked k r
  | one _ ih => cases k with | one i _ => exact ⟨r.1,ih i r.2⟩
  | left _ ih => cases k with | two i _ _ => exact ⟨r.1,ih i r.2.1,r.2.2⟩
  | right _ ih => cases k with | two _ i _ => exact ⟨r.1,r.2.1,ih i r.2.2⟩

end PWS.LKStar.Units.Structural.Elementary
