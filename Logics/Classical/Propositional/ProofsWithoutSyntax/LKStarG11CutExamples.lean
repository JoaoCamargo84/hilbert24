import ProofsWithoutSyntax.LKStarG11CutBoards
import ProofsWithoutSyntax.LKStarMcKinleyFine
import ProofsWithoutSyntax.LKStarMcKinleyRows
import ProofsWithoutSyntax.LKStarMcKinleyClaim

/-!
# Hughes's procedure on Examples A to C of G8b

* A: every result of either procedure leaves out the root that G8b leaves out.
* B: every result with early or late collection needs a Mix rule.
* C: early and late collection have eight results each, and none is a result of G8b.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.McKinley

open PWS.LKStar.Formula PWS.LKStar.Graph
open PWS.LKStar.Image hiding ends Rows hit blanks
open PWS.LKStar.Compound
open Perm (Val Addr)
open Compound.Cell

variable {x y : Slot} {l m p q : Rows}

/-- Every leaf of every witness has one wire. There may be many witnesses. -/
def LoneTree : (A : Formula) → Tree ℕ A → Prop
  | .lit _ _, t => (Expansion.terms t).card ≤ 1
  | .conj A B, t => ∀ w ∈ Expansion.terms t, LoneTree A w.1 ∧ LoneTree B w.2
  | .disj A _, .left s => LoneTree A s
  | .disj _ B, .right s => LoneTree B s
  | .disj A B, .both s t => LoneTree A s ∧ LoneTree B t

lemma loneTree_fit {A : Formula} {s t : Tree ℕ A} (h : FitTree A s t) (k : LoneTree A s) :
    LoneTree A t := by
  induction A with
  | lit => exact le_trans h k
  | conj A B i j =>
    intro w m
    obtain ⟨v,n,a,b⟩ := h.1 w m
    exact ⟨i a (k v n).1,j b (k v n).2⟩
  | disj A B i j =>
    cases s <;> cases t <;> try exact h.elim
    · exact i h k
    · exact j h k
    · exact i h k.1
    · exact j h k.2
    · exact ⟨i h.1 k.1,j h.2 k.2⟩

def Lone : Slot → Prop
  | gap _ => True
  | hit v => LoneTree v.1 v.2

lemma Lone.fit {x y : Slot} (k : Lone x) (h : Fit x y) : Lone y := by
  cases h with
  | off => trivial
  | on h => exact loneTree_fit h k

lemma Lone.join {v w : Val ℕ} (h : Lone (hit (Perm.andVal v w))) : Lone (hit v) ∧ Lone (hit w) :=
  h (v.2,w.2) (Multiset.mem_singleton_self _)

lemma Lone.tight {x : Slot} {a : ℕ} {s : Bool} (h : Lone x) (e : x.ty = lit a s) : Tight x := by
  cases x with
  | gap => trivial
  | hit v =>
    obtain ⟨B,t⟩ := v
    obtain rfl : B = lit a s := e
    exact h

lemma chain_side {R : Compound.Cut} (f : Fine R) {x y u v : Slot} {l m d p q e : Rows} {a b : ℕ}
    {s t : Bool} (h : Chain R x l y m u v d p q e) (i : u.ty = x.ty.dual) (j : v.ty = y.ty.dual)
    (ex : x.ty = lit a s) (ey : y.ty = lit b t) (tx : Tight x) (ty : Tight y) (tu : Tight u)
    (tv : Tight v) : Fitted l p ∧ Fitted m q := by
  obtain ⟨a',w,b',G,H,hp⟩ := h
  have L := f.second G i (by rw [i,ex]; rfl) tu
  have M := f.first G i ex tx
  cases M with | cons i' M =>
  have ew : w.ty = y.ty.dual := i'.ty.trans j
  have N := f.second H ew (by rw [ew,ey]; rfl) (tv.fit i')
  obtain ⟨K,-⟩ := parts (f.first H ew ey ty) (chain_len (σ:=fun _ => True) L.rel hp)
  exact ⟨L.trans K,N⟩

/-- A cut on a conjunction of two literals where every leaf has one wire: the roots beside
the conjunction do not grow, however many witnesses it has. -/
theorem side_bound {a b : ℕ} {s t : Bool} (h : Calculate forest x l y m p q)
    (ex : x.ty = conj (lit a s) (lit b t)) (e : y.ty = x.ty.dual) (tx : Lone x) (ty : Tight y) :
    Fitted l p := by
  have hr : run forest (rank x.ty) x l y m p q := h
  cases hk : rank x.ty with
  | zero => rw [hk] at hr; exact hr.elim
  | succ r =>
  rw [hk] at hr
  have f := fine_run r
  cases hr with
  | erase g => cases g <;> [exact fits_refl _; exact fits_blanks _]
  | right _ _ g => have := g.1; rw [e,ex] at this; exact this.elim
  | left _ _ g =>
    have k := (sweep_within (σ:=fun _ => True) (φ:=Void) g.2 g.1 False True Lone.fit Lone.join
      mild_all (.inr ⟨void_doubles,fun _ _ => trivial,void_closed⟩) (fun _ => .inr fun _ => trivial)
      e (fun b r i g _ => by rw [ex] at g; cases g) ?_ (marks_start ⟨rfl,fun _ => tx⟩) False.elim).1
    · rw [stay_true,stay_quiet] at k
      exact Rel.fitted k fun _ => trivial
    intro x' y' u v l m p q c g zz tt O
    obtain ⟨i,j⟩ := split_types g (zz ▸ e)
    obtain ⟨g₁,g₂⟩ := conj.inj (g.trans ex)
    obtain ⟨tu,tv⟩ := (zz ▸ ty : Tight (par u v)).par
    obtain ⟨t₁,t₂⟩ := tt trivial
    obtain ⟨-,-,K⟩ := f.orders_keep O i j
    rcases O with O|O
    · obtain ⟨M,N⟩ := chain_side f O i j g₁ g₂ (t₁.tight g₁) (t₂.tight g₂) tu tv
      exact ⟨M.rel,N.rel,K⟩
    · obtain ⟨M,N⟩ := chain_side f O j i g₂ g₁ (t₂.tight g₂) (t₁.tight g₁) tv tu
      exact ⟨N.rel,M.rel,K⟩

end PWS.LKStar.McKinley
