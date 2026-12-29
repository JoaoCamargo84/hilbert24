import ProofsWithoutSyntax.LKStarG12Loss

/-!
# A necessary obstruction for insensitivity

From every hypothetical insensitive Mix-free compound input extract a
matched pair at an active literal. The witness from the first two
reductions disappears there, although there is no late-only host.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Outer

open PWS.LKStar.Formula Hughes Hughes.Linking
open Perm (Addr ASeq)

variable {Γ Δ Ω : ASeq} {A B : Formula} {c i j : Addr}
  {U V : Linking Γ} {K : Finset Addr} {r s t u v w : State}

open Image (Annals)

structure Prepared (r : State) : Prop where
  ok : r.Ok
  lax : r.X.Lax
  start : r.cuts.Nonempty
  first : ∀ t, Reduce r t → t.cuts.Nonempty ∧ NextMissing t.X t.cuts

lemma prepared (f : Compound.Frame Γ Δ Ω i j A) (h : Clear Ω c)
    {X : Annals Γ} {Y : Annals Δ} (n : NoMix X Y) (a : Big A) :
    Prepared (start f h (ofAnnals X) (ofAnnals Y)) := by
  refine ⟨start_ok h,start_lax h X Y,⟨c,Finset.mem_singleton_self _⟩,fun t r =>
    ⟨?_,first_focus f h n a r⟩⟩
  obtain ⟨d,m,k⟩ := r
  obtain rfl : d = c := Finset.mem_singleton.mp m
  cases k with
  | literal x s _ f' =>
    have e := (show some (conj A A.dual) = _ from
      (cut_at (Ω:=Ω) (c:=d) (A:=A)).symm.trans f')
    exact (a x s (Formula.conj.inj (Option.some.inj e)).1).elim
  | orAnd A B _ _ _ cuts | andOr A B _ _ _ cuts =>
    rw [cuts]; exact Finset.insert_nonempty _ _

/-- Before the witness is established, the late run has taken at most
one step. In the one-step case the next reduction forces a witness. -/
def Progress (r s t : State) : Prop :=
  t = r ∨ (Reduce r t ∧ ¬ Missing t.X t.cuts) ∨ Ahead (fixed r) s.X.core t.X

lemma Progress.collect (a : Progress r s t) (k : Collects s u) : Progress r u t := by
  rcases a with h|h|h
  · exact .inl h
  · exact .inr (.inl h)
  · obtain ⟨Γ,K,X⟩ := s
    obtain ⟨Δ,J,Y⟩ := u
    have e := k.1
    cases e
    exact .inr (.inr (h.pre k.core.symm))

lemma Progress.next (h : Prepared r) (a : Progress r s t) (g : Matched r s t)
    (f : s.X.Lifts Set.univ) (k : Together s t u v) (z : Relation.ReflTransGen Eager u w)
    (end_ : Final w) (pos : 0 < count w.X) (hi : Ceiling r (count w.X)) :
    Progress r u v ∨ Loss r := by
  have p := g.next f k
  obtain ⟨_,ctx,_⟩ := p.sound h.ok h.lax
  by_cases m : Missing v.X v.cuts
  · exact .inl (.inr (.inr (missing_core p.embeds ctx m)))
  rcases a with e|⟨one,none⟩|b
  · exact .inl (.inr (.inl ⟨e ▸ k.late,m⟩))
  · obtain ⟨d,j,b⟩ := k.late
    exact (m ((h.first _ one).2 none j b)).elim
  exact (carry_or_loss h.ok h.lax g b f k z end_ pos hi).imp_left fun h => .inr (.inr h)

lemma Progress.final (h : Prepared r) (a : Progress r s t) (g : Matched r s t)
    (f : Final s) (hi : Ceiling r (count s.X)) : False := by
  have n : t.cuts = ∅ := g.embeds.2.1.symm.trans f.1
  rcases a with e|⟨one,_⟩|b
  · exact h.start.ne_empty (e ▸ n)
  · exact (h.first _ one).1.ne_empty n
  obtain ⟨_,ctx,_⟩ := g.sound h.ok h.lax
  have all (z) (k : t.Γ z ≠ none) : fixed r z :=
    (fixed_iff ctx k).mpr (by rw [n]; exact Finset.notMem_empty _)
  have bound := (hi.reduce g.late).core n
  obtain ⟨Γ,J,X⟩ := s
  obtain ⟨Δ,K,Y⟩ := t
  have eq : Γ = Δ := g.embeds.1
  subst Δ
  exact (not_lt.mpr bound) ((b.pre (core_self f.2).symm).finish all f.2)

theorem force_loss (h : Prepared r) (path : Relation.ReflTransGen Eager s w)
    (end_ : Final w) (pos : 0 < count w.X) (hi : Ceiling r (count w.X))
    (g : Matched r s t) (a : Progress r s t) : Loss r := by
  induction path using Relation.ReflTransGen.head_induction_on generalizing t with
  | refl => exact (a.final h g end_ hi).elim
  | head k z ih =>
    rcases k with m|⟨f,k⟩
    · exact ih (g.collect m) (a.collect m)
    obtain ⟨v,b⟩ := together g.embeds k
    rcases a.next h g f b z end_ pos hi with j|j
    · exact ih (g.next f b) j
    exact j

/-- An insensitive Mix-free compound input forces a literal loss at any
clear address. -/
theorem insensitive_loss {f : Compound.Frame Γ Δ Ω i j A} {X : Annals Γ} {Y : Annals Δ}
    (h : Clear Ω c) (n : NoMix X Y) (a : Big A) (e : Insensitive f X Y) :
    Loss (start f h (ofAnnals X) (ofAnnals Y)) := by
  have k := prepared f h n a
  obtain ⟨u,z,p,q,hi,_⟩ := maximal h e
  have l := ((eager_run p).sound k.ok k.lax).2.2
  obtain ⟨i,_⟩ := l
  have : Nonempty u.X.ι := ⟨i⟩
  exact force_loss k p q Fintype.card_pos hi .start (.inl rfl)

end PWS.LKStar.G12.Outer
