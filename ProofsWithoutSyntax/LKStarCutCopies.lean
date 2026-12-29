import ProofsWithoutSyntax.LKStarCutIdentity

noncomputable section
open scoped Classical

namespace PWS.LKStar.Atomic

open Image Graph
open Weak (Site target)
open Perm (Addr ASeq)
open Ports (flip)

variable {L R L' R' : Port} {Ω : ASeq}

/-! ## Independent copies in an occurrence -/

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {P : V → Path → Prop} {f : W → V → Prop} {x y : V} {u v : W}

def pull (f : W → V → Prop) (P : V → Path → Prop) (u : W) (s : Path) :=
  ∃ x, f u x ∧ P x s

structure Copies (G : SimpleGraph V) (H : SimpleGraph W)
    (P : V → Path → Prop) (f : W → V → Prop) : Prop where
  single : ∀ ⦃u x y⦄, f u x → f u y → x = y
  adj : ∀ ⦃u v x y⦄, f u x → f v y → (H.Adj u v ↔ G.Adj x y)
  onto : ∀ ⦃x⦄, x ∈ hit P → ∃ u, f u x

namespace Copies
variable (c : Copies G H P f)

lemma mem (m : u ∈ hit (pull f P)) : ∃ x ∈ hit P, f u x := by
  obtain ⟨s,x,a,b⟩ := m
  exact ⟨x,⟨s,b⟩,a⟩

lemma lift (a : f u x) (m : x ∈ hit P) : u ∈ hit (pull f P) := by
  obtain ⟨s,b⟩ := m
  exact ⟨s,x,a,b⟩

include c in
lemma restrict (b : Bool) : Copies G H (down P b) f :=
  ⟨c.single,c.adj,fun _ m => c.onto (hit_down m)⟩

include c in
lemma back (a : f u x) (b : f v y) (k : Together H (hit (pull f P)) u v) :
    Together G (hit P) x y := by
  intro S d m
  apply k {t | ∀ z, f t z → z ∈ S} _ (fun z hz => c.single a hz ▸ m) y b
  intro i j hi hj e p z hz
  obtain ⟨r,q,l⟩ := mem hi
  obtain ⟨s,w,o⟩ := mem hj
  cases c.single o hz
  exact d q w ((c.adj l o).mp e) (p r l)

include c in
lemma join (j : Join G P) : Join H (pull f P) := by
  constructor
  · intro b u m
    obtain ⟨x,n,a⟩ := mem (P:=down P b) m
    obtain ⟨y,k,e⟩ := j.crosses b x n
    obtain ⟨v,d⟩ := c.onto (hit_down k)
    exact ⟨v,lift d k,(c.adj a d).mpr e⟩
  · intro u m v n k
    obtain ⟨x,p,a⟩ := mem (P:=down P false) m
    obtain ⟨y,q,b⟩ := mem (P:=down P true) n
    exact (c.adj a b).mpr (j.full x p y q (c.back a b k))

include c in
lemma forth (neigh : ∀ x ∈ hit P, ∃ y ∈ hit P, G.Adj x y)
    (a : f u x) (b : f v y) (m : x ∈ hit P) (k : Together G (hit P) x y) :
    Together H (hit (pull f P)) u v := by
  intro S d p
  let T := {z | ∀ t, f t z → t ∈ S}
  have init : x ∈ T := by
    intro t e
    obtain ⟨r,n,g⟩ := neigh x m
    obtain ⟨w,l⟩ := c.onto n
    exact d (lift l n) (lift e m) ((c.adj e l).mpr g).symm
      (d (lift a m) (lift l n) ((c.adj a l).mpr g) p)
  have closed : ClosedIn G (hit P) T := by
    intro r s mr ms e h t l
    obtain ⟨w,o⟩ := c.onto mr
    exact d (lift o mr) (lift l ms) ((c.adj o l).mpr e) (h w o)
  exact k T closed init v b

include c in
lemma count (neigh : ∀ x ∈ hit P, ∃ y ∈ hit P, G.Adj x y) :
    (blocks H (hit (pull f P))).ncard = (blocks G (hit P)).ncard := by
  let pre (S : Set V) := {u | ∃ x ∈ S, f u x}
  have eq {x u} (m : x ∈ hit P) (a : f u x) :
      pre (block G (hit P) x) = block H (hit (pull f P)) u := by
    ext v
    constructor
    · rintro ⟨y,k,b⟩
      exact c.forth neigh a b m k
    · intro k
      obtain ⟨y,_,b⟩ := mem (block_mem (lift a m) k)
      exact ⟨y,c.back a b k,b⟩
  have e : pre '' blocks G (hit P) = blocks H (hit (pull f P)) := by
    ext S
    constructor
    · rintro ⟨_,⟨x,m,rfl⟩,rfl⟩
      obtain ⟨u,a⟩ := c.onto m
      exact ⟨u,lift a m,(eq m a).symm⟩
    · rintro ⟨u,n,rfl⟩
      obtain ⟨x,m,a⟩ := mem n
      exact ⟨_,⟨x,m,rfl⟩,eq m a⟩
  rw [← e]
  apply Set.InjOn.ncard_image
  have recover {S : Set V} (m : S ∈ blocks G (hit P)) :
      S = {v | ∃ u ∈ pre S, f u v} := by
    ext v
    constructor
    · intro a
      obtain ⟨x,p,rfl⟩ := m
      obtain ⟨u,b⟩ := c.onto (block_mem p a)
      exact ⟨u,⟨v,a,b⟩,b⟩
    · rintro ⟨u,⟨x,p,d⟩,b⟩
      exact c.single d b ▸ p
  intro S m T n h
  exact (recover m).trans (by rw [h]; exact (recover n).symm)

end Copies

variable {ι : Type} {A : Formula} {name : ι → ℕ} {C : SimpleGraph (Token ι)}
  {D : Token ι → Path → Prop} {p : W → Token ι → Prop}

theorem copies_preserve (c : Copies C H D p) (r : Rows name C D A) (t : Test C A D) :
    Test H A (pull p D) ∧ localJoins H A (pull p D) = localJoins C A D := by
  induction A generalizing D with
  | lit => exact ⟨trivial,rfl⟩
  | disj A B l k =>
    change Table name C D (connect false (Weak.FG A) (Weak.FG B)) (splitPath (fmPath A) (fmPath B)) at r
    obtain ⟨a,b⟩ := l (c.restrict false) r.left t.1
    obtain ⟨d,e⟩ := k (c.restrict true) r.right t.2
    exact ⟨⟨a,d⟩,congrArg₂ (· + ·) b e⟩
  | conj A B l k =>
    change Table name C D (connect true (Weak.FG A) (Weak.FG B)) (splitPath (fmPath A) (fmPath B)) at r
    obtain ⟨a,b⟩ := l (c.restrict false) r.left t.2.1
    obtain ⟨d,e⟩ := k (c.restrict true) r.right t.2.2
    refine ⟨⟨c.join t.1,a,d⟩,congrArg₂ (· + ·) (c.count ?_) (congrArg₂ (· + ·) b e)⟩
    rintro x ⟨_|⟨i,s⟩,m⟩
    · exact (r.no_nil x m).elim
    obtain ⟨y,n,h⟩ := t.1.crosses i x ⟨s,m⟩
    exact ⟨y,hit_down n,h⟩

end PWS.LKStar.Atomic
