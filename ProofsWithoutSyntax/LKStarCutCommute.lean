import ProofsWithoutSyntax.LKStarCutCombine

noncomputable section
open scoped Classical

namespace PWS.LKStar.Atomic

open Image Graph
open Weak (Site target)
open Perm (Addr ASeq)
open Ports (flip)

variable {L R L' R' : Port} {Ω : ASeq}

/-! ## The calculated forest on the full residual target -/

open Perm (Val NetAt)

variable {N : NetAt L.ι} {M : NetAt R.ι} {z : Addr}

lemma off_context (d : Decodes L.g L.tip N) (n : z ≠ L.x → L.Γ z ≠ none → False) :
    (if z = L.x then none else N z) = none := by
  split
  · rfl
  next e =>
    cases v : N z with
    | none => rfl
    | some a => exact (n e (by rw [d.type v]; simp)).elim

/-- Exact root records, multiplicities and induced edges of the forest
computed by substitution. This includes either orientation of erasure. -/
theorem substitute_decodes (h : Frame L R Ω) (ok : Allowed L R)
    (l : Decodes L.g L.tip N) (r : Decodes R.g R.tip M) :
    Decodes (graphOf L R) h.tip (substitute (allocate ok l r)) := by
  apply decodes_of_read
  intro z
  by_cases m : Ω z ≠ none
  · rcases h.cover m with ⟨n,k⟩|⟨n,k⟩
    · simp only [substitute,ite_eq_right n,off_context r (h.apart n k),Option.bind_none,Option.or_none]
      refine ⟨?_,by rw [h.left_row n k]; exact left_rep h ok l r n⟩
      intro a e
      obtain ⟨v,p,rfl⟩ := Option.map_eq_some_iff.mp e
      exact (h.left n k).trans (l.type p)
    · simp only [substitute,ite_eq_right n,off_context l (h.swap.apart n k),Option.map_none,Option.none_or]
      refine ⟨?_,by rw [h.right_row n k]; exact right_rep L r n⟩
      intro a e
      obtain ⟨v,p,q⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨t,_,rfl⟩ := Option.map_eq_some_iff.mp q
      exact (h.right n k).trans (r.type p)
  · have a := off_context (z:=z) l (fun n k => m ((h.left n k).symm ▸ k))
    have b := off_context (z:=z) r (fun n k => m ((h.right n k).symm ▸ k))
    simp only [substitute,a,b,Option.map_none,Option.bind_none,Option.none_or]
    refine ⟨by simp,recover_none ?_⟩
    rintro ⟨u,t,c,_⟩
    subst z
    exact m (by rw [(h.tip u).live]; simp)

/-- Global extraction equation including every path and both directions of
undirected adjacency. Colour is equality of wire names on both sides. -/
theorem substitute_extract (h : Frame L R Ω) (ok : Allowed L R)
    (l : Decodes L.g L.tip N) (r : Decodes R.g R.tip M) :
    let Z := Perm.E (substitute (allocate ok l r))
    (∀ u z s, Weak.Record Z u z s ↔ row h.tip z u s) ∧
    (∀ u v, Weak.Edge Z u v ↔ (graphOf L R).Adj u v) ∧
    (∀ u v : Ends L R, (compose h ok).colouring.r u v ↔ u.1 = v.1) := by
  have d := substitute_decodes h ok l r
  exact ⟨fun _ _ _ => d.record,fun _ _ => d.edge h.hom,fun _ _ => Iff.rfl⟩

/-- Sequentialize this very forest. The padding may add unhit roots,
including the whole opposite residual context in the erasing case. -/
theorem substitute_iso (h : Frame L R Ω) (ok : Allowed L R)
    (hi : Perm.Incomp Ω) (hf : (rootsOf Ω).Finite)
    (l : Decodes L.g L.tip N) (r : Decodes R.g R.tip M) :
    ∃ (t : Perm.PT) (f : t.Wire ≃ Wires L R) (p : Weak.WPT) (hp : Weak.WProves p Ω),
      Perm.Proves t (targetOf (substitute (allocate ok l r))) ∧
      Perm.annotate t f = substitute (allocate ok l r) ∧ Weak.core p = t ∧
      (compose h ok).toData.Iso (Weak.toCombinatorialProof hp).toData := by
  let Z := substitute (allocate ok l r)
  have d : Decodes (signOut h ok).C (signOut h ok).tips Z := substitute_decodes h ok l r
  obtain ⟨t,f,a,b⟩ := sequentialize_all ((signOut h ok).ready hi d) d.used
  have sub (z) : t.concl z = none ∨ t.concl z = Ω z := by
    rw [a.2.1,targetOf]
    cases e : Z z with
    | none => exact .inl rfl
    | some v => exact .inr (d.type e).symm
  obtain ⟨p,hp,k⟩ := restore_core hi hf a.1 sub
  exact ⟨t,f,p,hp,a,b,k,iso_of_core hp k (signOut h ok) f (b.symm ▸ d)⟩

section Raw

variable {ι κ μ : Type} {D : ι → Prop} {U : NetAt ι} {V : NetAt κ} {x y : Addr}

/-- Eliminate the auxiliary support predicate, even when the index types
are only propositionally equal. -/
theorem substitute_raw [Fintype ι] [inst : Fintype {i // D i}]
    (a : Allocation D U x V y) :
    HEq (substitute a) (substituteRaw U x V y a.allowed) := by
  have q : D = (fun i => i ∈ terms (U x)) := funext (fun i => propext (a.exactHit i))
  subst D
  unfold substituteRaw
  congr 1
  exact Subsingleton.elim _ _

theorem grow_rename (f : ι → μ) (A : Formula) (t : Tree ι A) :
    grow (fun i => Expansion.one (f i)) A t = Tree.rename f A t := by
  induction A with
  | lit =>
    simp [grow,expand,Tree.rename,Expansion.one,Expansion.map,Multiset.bind_singleton]
    rfl
  | conj A B l r =>
    simp only [grow,Tree.rename,l,r]
    rfl
  | disj A B l r =>
    cases t <;> simp [grow,Tree.rename,l,r] <;> rfl

def keep (κ : Type) (d : ∀ i, ¬ D i) (i : ι) : Out D κ := .inl ⟨i,d i⟩

/-- An unhit left cut gives the original forest with the selected address
removed and all retained wires renamed. No copy of V survives. -/
theorem substitute_erases [Fintype {i // D i}] (a : Allocation D U x V y)
    (d : ∀ i, ¬ D i) (z : Addr) :
    substitute a z = (if z = x then none else U z).map (Val.rename (keep κ d)) := by
  have nil : (Finset.univ : Finset {i // D i}) = ∅ := by
    ext i
    exact (d _ i.property).elim
  have none (w : Option (Val κ)) : w.bind (copied (D:=D)) = none := by
    cases w <;> simp [copied,nil,combineTrees]
  have eq : a.replace = fun i => Expansion.one (keep κ d i) := by
    funext i
    simp [Allocation.replace,keep,mt (a.exactHit i).mpr (d i)]
  simp only [substitute,none,Option.or_none,eq,grow_rename]
  rfl

end Raw

end PWS.LKStar.Atomic
