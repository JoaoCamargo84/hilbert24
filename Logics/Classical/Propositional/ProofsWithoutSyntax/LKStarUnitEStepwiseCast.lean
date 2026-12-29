import ProofsWithoutSyntax.LKStarUnitEStepwiseStable
import ProofsWithoutSyntax.LKStarUnitEElementaryBoundary

/-! # A state against the box of a literal edge

The box of G8d stores the chosen orientation and the links that are
still pending. `Cast b o xs ys c r` compares it with a present state.
It reads the wires of the two drawings at the addresses in the order
of the body, and then uses the relation on packets. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Stepwise

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Gentzen (Shuffle)
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK Signing)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Compound Cell
open PWS.LKStar.Units.Structural.Gentzen PWS.LKStar.Units.Structural.Gentzen.Graft
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val NetAt)
open PWS.LKStar.Units.Structural.Atomic (Port Wires Allowed allocate terms substitute compose Decodes)
open PWS.LKStar.Units.Structural.Elementary (Batch)

variable {b : Batch} {xs ys : List Addr} {A B : Formula} {L M : Seq} {p q : Code} {k : Label}
  {c c' : Ctl} {r : Finset b.L.Hit} {o : Bool}

instance port_nonempty (P : Port) : Nonempty P.ι := by
  obtain ⟨x⟩ := P.X.isCograph.1
  exact ⟨(P.d.e x).1⟩

/-- The decoded wires of the two components, listed at the sockets of
the body. The first component is the one that carries the packet. -/
structure Plan (b : Batch) (xs ys : List Addr) where
  N : NetAt b.L.ι
  M : NetAt b.R.ι
  d : Decodes b.L.Γ b.L.g b.L.rows N
  e : Decodes b.R.Γ b.R.g b.R.rows M
  x : Cell b.L.ι
  l : Row b.L.ι
  y : Cell b.R.ι
  m : Row b.R.ι
  left : Flat b.L.Γ (b.L.x::xs) N (x::l)
  right : Flat b.R.Γ (b.R.x::ys) M (y::m)

namespace Plan
variable (π : Plan b xs ys)

/-- What becomes of a wire of the first component. -/
def move : b.L.ι → Expansion (Wires b.L b.R) := (allocate b.allowed π.d π.e).replace

/-- The wires at the port of the first component. -/
def hits : Multiset b.L.ι := terms (π.N b.L.x)

def kept : Row (Wires b.L b.R) := π.l.map (dye π.move)
def bank : Row (Wires b.L b.R) := clones (copy b.L b.R) π.hits π.m

def stock {v : Expansion b.R.ι} {Q : Code}
    (h : Paint Q (hit ⟨lit b.L.a (!b.L.s),v⟩ :: π.m)) : Stock b.L.ι b.R.ι (Wires b.L b.R) :=
  ⟨b.L.a,b.L.s,π.move,copy b.L b.R,v,π.m,Q,h⟩

end Plan

/-- The wires whose link is pending. -/
def pendingOf (r : Finset b.L.Hit) : Multiset b.L.ι := r.val.map Subtype.val

lemma pending_erase (r : Finset b.L.Hit) (i : b.L.Hit) :
    pendingOf (r.erase i) = (pendingOf r).erase i.val := by
  rw [pendingOf,Finset.erase_val,Multiset.map_erase _ Subtype.val_injective]
  rfl

lemma pending_zero : pendingOf r = 0 ↔ r = ∅ := by
  rw [pendingOf,Multiset.map_eq_zero,Finset.val_eq_zero]

lemma mem_pending {i : b.L.Hit} : i.val ∈ pendingOf r ↔ i ∈ r := by
  rw [pendingOf,Multiset.mem_map]
  exact ⟨fun ⟨j,m,e⟩ => Subtype.val_injective e ▸ m,fun m => ⟨i,m,rfl⟩⟩

lemma Plan.hits_univ (π : Plan b xs ys) : pendingOf (b:=b) Finset.univ = π.hits := by
  rw [Plan.hits,terms_all π.d,pendingOf,← Multiset.map_coe,Finset.coe_toList]

/-- The relation for a literal edge. The bit is the orientation that
the box has stored. In the second orientation the state has one more
frame, which exchanges the two banks at the end. -/
inductive Cast (b : Batch) : Bool → List Addr → List Addr → Ctl → Finset b.L.Hit → Prop
  | straight {xs ys : List Addr} (π : Plan b xs ys) {v : Expansion b.R.ι} {Q : Code}
      (h : Paint Q (hit ⟨lit b.L.a (!b.L.s),v⟩ :: π.m)) {c : Ctl} {r : Finset b.L.Hit} :
      Trail (π.stock h) c π.l π.hits (pendingOf r) → Cast b true xs ys c r
  | done {xs ys : List Addr} (π : Plan b xs ys) {p : Code} {r : Finset b.L.Hit} : r = ∅ →
      Paint p (π.kept ++ π.bank) → Cast b true xs ys (.done p) r
  | turned {xs ys : List Addr} (π : Plan b ys xs) {v : Expansion b.R.ι} {Q : Code}
      (h : Paint Q (hit ⟨lit b.L.a (!b.L.s),v⟩ :: π.m)) {c : Ctl} {r : Finset b.L.Hit}
      {n m : ℕ} : n = π.l.length → m = π.m.length →
      Trail (π.stock h) c π.l π.hits (pendingOf r) → Cast b false xs ys (.turn n m c) r
  | shut {xs ys : List Addr} (π : Plan b ys xs) {p : Code} {r : Finset b.L.Hit} : r = ∅ →
      Paint p (π.bank ++ π.kept) → Cast b false xs ys (.done p) r

lemma trail_value {π : Plan b xs ys} {v : Expansion b.R.ι} {Q : Code}
    {h : Paint Q (hit ⟨lit b.L.a (!b.L.s),v⟩ :: π.m)}
    (t : Trail (π.stock h) (.done p) π.l π.hits (pendingOf r)) :
    r = ∅ ∧ Paint p (π.kept ++ π.bank) := by
  cases t with | done e g => exact ⟨pending_zero.mp e,g⟩

theorem Cast.vital (h : Cast b o xs ys c r) : Vital c := by
  cases h with
  | straight _ _ t => exact t.vital
  | turned _ _ _ _ t => exact t.vital
  | done | shut => trivial

/-- Forward. A move that reaches the axiom of a hit makes the copy of
that hit in the box. Every other move leaves the box alone. -/
theorem Cast.forward (g : Go k c c') (h : Cast b o xs ys c r) (ok : Vital c') :
    (k ≠ .plug ∧ Cast b o xs ys c' r) ∨
      (k = .plug ∧ ∃ i ∈ r, Cast b o xs ys c' (r.erase i)) := by
  cases h with
  | straight π h t =>
    rcases t.forward g ok with ⟨n,t⟩|⟨e,i,m,t⟩
    · exact .inl ⟨n,.straight π h t⟩
    · obtain ⟨j,m',rfl⟩ := Multiset.mem_map.mp m
      exact .inr ⟨e,j,m',.straight π h (by rw [pending_erase]; exact t)⟩
  | done | shut => cases g
  | turned π h a a' t =>
    cases g with
    | closeTurn =>
      obtain ⟨e,w⟩ := trail_value t
      refine .inl ⟨by simp,.shut π e ?_⟩
      have w := w.swap
      rwa [Plan.kept,List.length_map,Plan.bank,clones_len,← a,← a'] at w
    | underTurn g =>
      rcases t.forward g ok with ⟨n,t⟩|⟨e,i,m,t⟩
      · exact .inl ⟨n,.turned π h a a' t⟩
      · obtain ⟨j,m',rfl⟩ := Multiset.mem_map.mp m
        exact .inr ⟨e,j,m',.turned π h a a' (by rw [pending_erase]; exact t)⟩

/-- Reflection. Any pending link can be the next one, and the state
can answer it after at most one equation. -/
theorem Cast.reach (h : Cast b o xs ys c r) {i : b.L.Hit} (m : i ∈ r) :
    ∃ u a a', Run Fair u c a ∧ .plug ∉ u ∧ u.count .silent ≤ 1 ∧ Fair .plug a a' ∧
      Cast b o xs ys a' (r.erase i) := by
  cases h with
  | straight π h t =>
    obtain ⟨u,a,a',g,n,z,e,t⟩ := t.reach (mem_pending.mpr m)
    exact ⟨u,a,a',g,n,z,e,.straight π h (by rw [pending_erase]; exact t)⟩
  | done _ e | shut _ e => subst e; cases m
  | turned π h j j' t =>
    obtain ⟨u,a,a',g,n,z,e,t⟩ := t.reach (mem_pending.mpr m)
    exact ⟨u,_,_,run_frame (Ctl.turn _ _) fair_turn g,n,z,fair_turn e,
      .turned π h j j' (by rw [pending_erase]; exact t)⟩

/-- The box is complete. The state returns without another copy. -/
theorem Cast.settle (h : Cast b o xs ys c ∅) :
    ∃ u p, .plug ∉ u ∧ Run Fair u c (.done p) ∧ Cast b o xs ys (.done p) ∅ := by
  cases h with
  | straight π h t =>
    obtain ⟨u,p,n,g,t⟩ := t.settle
    exact ⟨u,p,n,g,.straight π h t⟩
  | done π e h => exact ⟨[],_,by simp,.nil _,.done π e h⟩
  | shut π e h => exact ⟨[],_,by simp,.nil _,.shut π e h⟩
  | @turned _ _ π _ _ h _ _ i j a a' t =>
    obtain ⟨u,p,n,g,t⟩ := t.settle
    have f : Fair (.close .turn) (.turn i j (.done p)) (.done (p.roll i j)) :=
      ⟨.closeTurn,trivial⟩
    refine ⟨u ++ [_],_,by simp [n],run_last (run_frame (Ctl.turn _ _) fair_turn g) f,?_⟩
    rcases (Cast.turned (r:=∅) π h a a' t).forward f.1 f.2 with ⟨_,h⟩|⟨e,_⟩
    · exact h
    · cases e

lemma flat_rotate {Γ : ASeq} {ι : Type} {N : NetAt ι} {l m : Row ι}
    (h : Flat Γ (xs ++ ys) N (l ++ m)) (e : xs.length = l.length) :
    Flat Γ (ys ++ xs) N (m ++ l) := by
  refine ⟨⟨List.perm_append_comm.nodup_iff.mp h.enum.1,fun z => ?_⟩,?_,rotate_map h.slots e⟩
  · rw [← h.enum.2 z]; simp only [List.mem_append,or_comm]
  · have t := h.types
    simp only [ctx,List.map_map] at t ⊢
    exact rotate_map t e

/-- Exit. A state that has returned forces the box to be complete, and
its paper is the drawing that the box installs. -/
theorem Cast.value (h : Cast b o xs ys (.done p) r) : r = ∅ ∧
    ∀ {U : Seq} (w : Boundary b.Ω (xs ++ ys) U) (g : Free p U),
      (w.print g).cp.toData.Iso (compose b.frame b.allowed).toData := by
  have go {us vs : List Addr} (π : Plan b us vs) :
      Flat b.Ω (us ++ vs) (substitute (allocate b.allowed π.d π.e)) (π.kept ++ π.bank) :=
    allocated b.frame b.allowed π.d π.e π.left π.right
  have dec {us vs : List Addr} (π : Plan b us vs) :=
    Atomic.substitute_decodes' b.frame b.allowed π.d π.e
  have len {us vs : List Addr} (π : Plan b us vs) : us.length = π.kept.length := by
    have := congrArg List.length (List.cons.inj π.left.slots).2
    simpa [Plan.kept] using this
  cases h with
  | straight π _ t =>
    obtain ⟨e,h⟩ := trail_value t
    exact ⟨e,fun w g => flat_write (a:=Atomic.signOut b.frame b.allowed) (dec π) (go π) w g h⟩
  | done π e h =>
    exact ⟨e,fun w g => flat_write (a:=Atomic.signOut b.frame b.allowed) (dec π) (go π) w g h⟩
  | shut π e h =>
    exact ⟨e,fun w g => flat_write (a:=Atomic.signOut b.frame b.allowed) (dec π)
      (flat_rotate (go π) (len π)) w g h⟩

end PWS.LKStar.Units.Structural.Stepwise
