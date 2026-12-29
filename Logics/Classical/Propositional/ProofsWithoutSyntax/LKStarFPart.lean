import ProofsWithoutSyntax.LKStarFDrop

/-! # Labelled cores of full proofs (G5e, Theorem A_F)

The output of syntactic excision on a full proof is either nothing or a full
proof without weakening, together with the original names of its wires. A
contraction with one surviving copy readdresses that copy (`rise`), for any
contracted formula. Compare `Weak.Part`, whose cores are LK* proofs.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Full

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm

variable {ι κ : Type}

open PWS.LKStar.Graph

variable {Γ Δ : ASeq} {N M : Drawing ι} {S : Set Addr} {K J : Set ι}
  {t p q : FPT} {x y z : Addr} {A B : Formula} {r : URule} {f : t.Wire → ι}
  {g k : Graph ι} {name : ι → ℕ}

/-- The labelled output contains only the surviving identities. -/
inductive Part (ι : Type) where
  | zero
  | tree (u : FPT) (j : u.Wire → ι)

namespace Part

variable {a b : Part ι}

def proof : Part ι → Option FPT
  | .zero => none
  | .tree u _ => some u

def concl : Part ι → ASeq
  | .zero => fun _ => none
  | .tree u _ => u.concl

def draw : Part ι → Drawing ι
  | .zero => fun _ => none
  | .tree u j => lax u j

def wires : Part ι → Set ι
  | .zero => ∅
  | .tree _ j => Set.range j

def OK : Part ι → Prop
  | .zero => True
  | .tree u j => u.WF ∧ Function.Injective j

def join : Part ι → Part ι → Part ι
  | .zero, a => a
  | a, .zero => a
  | .tree u j, .tree v l => .tree (.mix u v) (Sum.elim j l)

def pair (x : Addr) : Part ι → Part ι → Part ι
  | .tree u j, .tree v l => .tree (.and x u v) (Sum.elim j l)
  | _, _ => .zero

def unary (r : URule) (x : Addr) : Part ι → Part ι
  | .zero => .zero
  | .tree u j => .tree (.un r x u) j

def rise (x : Addr) (c : ℕ) : Part ι → Part ι
  | .zero => .zero
  | .tree u j => .tree (u.readdress (promote u x c)) (j ∘ FPT.readdressWire (promote u x c) u)

lemma rise_spec {c : ℕ} (h : a.OK) (inc : Incomp a.concl) (s : Sole a.concl x c) :
    (a.rise x c).OK ∧ (a.rise x c).wires = a.wires ∧
    (a.rise x c).concl x = a.concl (c::x) ∧ (a.rise x c).draw x = a.draw (c::x) ∧
    ∀ z, z ≠ x → (a.rise x c).concl z = (if z = c::x then none else a.concl z) ∧
      (a.rise x c).draw z = (if z = c::x then none else a.draw z) := by
  cases a with
  | zero => exact (s.main rfl).elim
  | tree u j =>
    let σ := promote u x c
    have hs := promote_children (u:=u) ⟨h.1,inc⟩ s
    have m : σ.symm x = c::x := (σ.symm_apply_eq).mpr (promote_main u x c).symm
    have dr (z : Addr) : lax (u.readdress σ) (j ∘ FPT.readdressWire σ u) z = lax u j (σ.symm z) := by
      rw [lax_readdress σ u h.1 hs]
      congr 1
      funext w
      simp
    refine ⟨⟨(wf_readdress σ u hs).mpr h.1,h.2.comp (FPT.readdressWire σ u).injective⟩,?_,
      (concl_readdress σ u hs x).trans (congrArg u.concl m),
      (dr x).trans (congrArg (lax u j) m),?_⟩
    · change Set.range (j ∘ FPT.readdressWire σ u) = Set.range j
      rw [Set.range_comp,Equiv.range_eq_univ,Set.image_univ]
    intro z n
    simp only [rise,concl,draw,concl_readdress _ _ hs]
    rw [dr]
    by_cases l : x <:+ z
    · have d : u.concl (σ.symm z) = none := by
        by_contra e
        have q := s.only _ e (stemEquiv_symm_cone _ l)
        exact n ((σ.symm.injective) (q.trans m.symm))
      have k : lax u j (σ.symm z) = none := (lax_none h.1).mpr d
      by_cases b : z = c::x
      · simp only [ite_eq_left b]; exact ⟨d,k⟩
      have e : u.concl z = none := by by_contra f; exact b (s.only _ f l)
      have w : lax u j z = none := (lax_none h.1).mpr e
      simp only [ite_eq_right b]
      exact ⟨d.trans e.symm,k.trans w.symm⟩
    have b : z ≠ c::x := by rintro rfl; exact l (List.suffix_cons _ _)
    have e : (promote u x c).symm z = z := stemEquiv_symm_of_not _ l
    simp [σ, b, e]

lemma OK.none (ha : a.OK) : a.draw z = none ↔ a.concl z = none := by
  cases a with
  | zero => simp [draw,concl]
  | tree u j => exact lax_none ha.1

end Part

lemma valid_force {D E : Prop} (a : At t f z A g)
    (v : Valid t f (force S z D) K)
    (w : (keep K g).Active → ¬ E) : Valid t f (force S z E) K := by
  intro y B k b
  by_cases n : y = z
  · subst y
    obtain ⟨rfl,rfl⟩ := b.unique a
    exact ⟨(v a).1,by simpa [force] using w⟩
  simpa [force,n] using v b

lemma valid_erase (a : At t f z A g) (v : Valid t f (force S z True) K) :
    ¬(keep K g).Active := fun m => (v a).2 m (by simp [force])

end PWS.LKStar.Weak.Full
