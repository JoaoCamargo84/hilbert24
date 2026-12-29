import ProofsWithoutSyntax.LKStarNMoves
noncomputable section
open scoped Classical
namespace PWS.LKStar.Weak.Full
open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Graph

variable {ι κ : Type} {t p q : FPT} {Γ : ASeq} {x y z : Addr} {A B F : Formula} {r : URule}


/-!
## The direction of the size bound matters

S1 and S2 are conditions on a source. They do not automatically hold
after reversing a concrete replacement. In particular, an unbounded
right frame can be any closed tree when the source holes are small.
-/

variable {s : ℕ}

theorem StrongStep.discard (L : OT) (θ : ℕ → FPT) (left : p = L.fill θ)
    (ip : L.InPlace) (size : L.rules ≤ s) (small : ∀ i ∈ L.idx, (θ i).width ≤ s)
    (m : p.MarkFree) (n : q.MarkFree) (hp : FGood p) (hq : FGood q)
    (e : p.concl = q.concl) (j : HubIso p q) : StrongStep s p q := by
  subst p
  refine ⟨.hole,L,OT.ofFPT q,θ,θ,rfl,(OT.fill_ofFPT θ n).symm,m,n,ip,size,
    fun i a => .inr (small i a),by simp,hp,?_⟩
  rw [OT.fill_ofFPT θ n]
  exact ⟨hq,e,j⟩

lemma width_put_le (Γ : ASeq) (z : Addr) (p : FPT) :
    (put Γ z p).width ≤ p.width + 1 := by
  let r := (candidates p).filter (fun w => p.concl w ≠ none)
  have sub : (candidates (put Γ z p)).filter (fun w => (put Γ z p).concl w ≠ none)
      ⊆ insert z r := by
    intro w m
    by_cases e : w = z
    · exact Finset.mem_insert.mpr (.inl e)
    have b : p.concl w ≠ none := by
      simpa [put,FPT.concl,addRoot,e] using (Finset.mem_filter.mp m).2
    exact Finset.mem_insert.mpr (.inr (Finset.mem_filter.mpr ⟨covered b,b⟩))
  exact (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)

lemma restore_frame (Γ : ASeq) (xs : List Addr) (p : FPT) :
    ∃ L : OT, L.fill (fun _ => p) = restore Γ xs p ∧
      L.holes = [(0,none)] ∧ L.rules = xs.length := by
  suffices ∀ (u : OT), ∃ L : OT, L.fill (fun _ => p) = restore Γ xs (u.fill (fun _ => p)) ∧
      L.holes = u.holes ∧ L.rules = u.rules + xs.length by
    simpa [OT.fill,OT.holes,OT.rules] using this (.hole 0 none)
  induction xs with
  | nil => exact fun u => ⟨u,rfl,rfl,rfl⟩
  | cons x xs ih =>
    intro u
    obtain ⟨L,a,b,c⟩ := ih (.wk x ((Γ x).getD (.lit 0 false)) u)
    exact ⟨L,a,b,by rw [c,OT.rules,List.length_cons]; omega⟩

lemma StrongStep.restore_small (xs : List Addr) (w : p.width ≤ s) (b : xs.length ≤ s)
    (m : (restore Γ xs p).MarkFree) (n : q.MarkFree)
    (hp : FGood (restore Γ xs p)) (hq : FGood q) (e : (restore Γ xs p).concl = q.concl)
    (j : HubIso (restore Γ xs p) q) : StrongStep s (restore Γ xs p) q := by
  obtain ⟨L,a,d,c⟩ := restore_frame Γ xs p
  exact StrongStep.discard L (fun _ => p) a.symm (by simp [OT.InPlace,OT.idx,d])
    (c ▸ b) (fun _ _ => w) m n hp hq e j

/-- A collected proof with at most `s+1` dead roots and core of width
at most `s-1` can be replaced by the original proof in one strong step.
The first restored weakening may be included in the discarded hole. -/
theorem StrongStep.from_gc (h : FGood t) (o : t.Ordinary) (w : (excCore t).width + 1 ≤ s)
    (b : (dead t).length ≤ s + 1) : StrongStep s (gc t) t := by
  have a := gc_proves h o
  have v : FProves t t.concl := ⟨h.1,rfl,h.2⟩
  have m := (gc_ordinary o).markFree
  have j := (hubIso_iff_iso a v (gc_ordinary o) o).mpr (iso_gc h o).symm
  have good := a.good
  have e := a.2.1
  unfold gc at m j good e ⊢
  cases d : dead t with
  | nil =>
    rw [d] at m j good e
    exact StrongStep.restore_small [] (Nat.le_of_succ_le w) (Nat.zero_le _) m o.markFree good h e j
  | cons z zs =>
    rw [d] at m j good e b
    exact StrongStep.restore_small zs ((width_put_le t.concl z _).trans w)
      (Nat.le_of_succ_le_succ b) m o.markFree good h e j

/-- This obstruction to using symmetric closure applies even with
both endpoints ordinary and the target sequent fixed. -/
theorem StrongChain.to_gc (h : FGood t) (o : t.Ordinary) (w : (excCore t).width + 1 ≤ s)
    (b : (dead t).length ≤ s + 1) : StrongChain s t.concl t (gc t) :=
  MixFree.PathIn.symm ((StrongStep.from_gc h o w b).chain (gc_proves h o))

end PWS.LKStar.Weak.Full
