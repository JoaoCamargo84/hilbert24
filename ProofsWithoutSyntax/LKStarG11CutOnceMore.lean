import ProofsWithoutSyntax.LKStarG11CutKind
import ProofsWithoutSyntax.LKStarMcKinleyFine

/-!
# A cut with one request

If the port of a conjunction has one witness, the calculation meets it once. The two premises
of its tensor are then sound rows of the original net. A root that has no link in one premise
cannot be copied there.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.McKinley

open PWS.LKStar.Formula PWS.LKStar.Graph
open PWS.LKStar.Image hiding ends Rows hit blanks
open PWS.LKStar.Compound
open PWS.LKStar.Hughes (asked asked_app asked_true asked_quiet)
open Perm (Val Addr)
open Compound.Cell

variable {A B : Formula} {x y z u v : Slot} {l m p q d e f k : Rows} {w t : Marks}
  {R : Compound.Cut} {σ ν : Slot → Prop}

lemma mild_rel (hν : Mild ν) (h : Fitted l m) (n : ∀ x ∈ l, ν x) : ∀ x ∈ m, ν x := by
  induction h with
  | nil => exact fun _ m => nomatch m
  | cons a _ ih =>
    obtain ⟨b,c⟩ := List.forall_mem_cons.mp n
    exact List.forall_mem_cons.mpr ⟨hν.closed _ _ b a,ih c⟩

lemma mild_blanks (hν : Mild ν) (Δ : Seq) : ∀ x ∈ blanks (ι:=ℕ) Δ, ν x := by
  intro x m
  obtain ⟨A,-,rfl⟩ := List.mem_map.mp m
  exact hν.gap A

/-- The bound σ on the roots that stay, when the port is met at most once. -/
theorem sweep_once (h : Sweep forest R A z f w l d) (s : Safe R) (j : Sound (z :: f))
    (zt : z.ty = A.dual) (o : Positive A) (hσ : Mild σ) (hν : Mild ν) (na : ∀ a s, A ≠ lit a s)
    (main : ∀ {x y u v l m p q c}, conj x.ty y.ty = A → z = par u v → Tight x → Tight y →
      (∀ c ∈ l, ν c) → (∀ c ∈ m, ν c) → Sound (x :: l) → Sound (y :: m) →
      Orders R x l y m u v f p q c → Rel σ l p ∧ Rel σ m q)
    (n : ∀ x ∈ asked w, x.ty = A ∧ Tight x) (N : ∀ x ∈ stay w, ν x) (cnt : load w ≤ 1) :
    Rel σ (stay w) l := by
  induction h with
  | ax a i => exact .refl _
  | plugL i e | plugR i e => exact (na _ _ e.symm).elim
  | perm r _ ih =>
    have p := route_marks r
    refine route_rel r (ih (fun x m => n x (p.mem_iff.mp m)) ?_ ?_)
    · obtain ⟨a,b,q,f,rfl,rfl,rfl,rfl⟩ := r
      intro x m
      exact N x ((((q.map Prod.fst).filterMap _).mem_iff).mp m)
    · unfold load at cnt ⊢
      rwa [(p.map girth).sum_eq]
  | gap B _ ih => exact .cons ⟨rfl,fun _ => .refl _⟩ (ih n (List.forall_mem_cons.mp N).2 cnt)
  | @par x y a b w l d _ ih =>
    obtain ⟨n₀,N⟩ := List.forall_mem_cons.mp N
    have L := ih n (List.forall_mem_cons.mpr ⟨(hν.par n₀).1,List.forall_mem_cons.mpr ⟨(hν.par n₀).2,N⟩⟩) cnt
    cases L with | cons i L =>
    cases L with | cons j L =>
    refine .cons ⟨?_,fun s => (i.2 (hσ.par s).1).par (j.2 (hσ.par s).2)⟩ L
    change (par a b).ty = (par x y).ty
    rw [par_ty,par_ty,i.1,j.1]
  | @sum x y u a b c w l d g g' _ ih =>
    obtain ⟨n₀,N⟩ := List.forall_mem_cons.mp N
    have L := ih n (List.forall_mem_cons.mpr ⟨(hν.add g n₀).1,List.forall_mem_cons.mpr ⟨(hν.add g n₀).2,N⟩⟩) cnt
    cases L with | cons i L =>
    cases L with | cons j L =>
    exact .cons ⟨g'.types.2.trans (i.1.trans g.types.2.symm),fun s =>
      (i.2 (hσ.add g s).1).add (j.2 (hσ.add g s).2) g g'⟩ L
  | @split x y u w l d g _ ih =>
    obtain ⟨n₀,n⟩ := List.forall_mem_cons.mp n
    refine ih ?_ N ?_
    · refine List.forall_mem_cons.mpr ⟨⟨g.types.2.symm.trans n₀.1,n₀.2.fit (add_fits g).1⟩,
        List.forall_mem_cons.mpr ⟨⟨(g.types.1.symm.trans g.types.2.symm).trans n₀.1,
          n₀.2.fit (add_fits g).2⟩,n⟩⟩
    · have W := girth_add (n₀.1 ▸ o) g
      simp only [load,asked_true,List.map_cons,List.sum_cons] at cnt ⊢
      omega
  | @mix w t l m d e p k _ _ g i j =>
    rw [asked_app] at n
    rw [load_app] at cnt
    rw [stay_app] at N ⊢
    have L := i (fun v m => n v (List.mem_append_left _ m)) (fun v m => N v (List.mem_append_left _ m)) (by omega)
    have L' := j (fun v m => n v (List.mem_append_right _ m)) (fun v m => N v (List.mem_append_right _ m)) (by omega)
    obtain ⟨rfl,-⟩ := g
    exact List.rel_append (Rel.tagged even L) (Rel.tagged odd L')
  | @tensor b c x y u w t l m d e p k _ _ g i j =>
    change ∀ v ∈ asked (w ++ t), _ at n
    change load (w ++ t) ≤ 1 at cnt
    change ∀ x ∈ Cell.hit (Perm.andVal b c) :: stay (w ++ t), ν x at N
    obtain ⟨n₀,N⟩ := List.forall_mem_cons.mp N
    rw [stay_app] at N
    rw [asked_app] at n
    rw [load_app] at cnt
    have L := i (fun v m => n v (List.mem_append_left _ m))
      (List.forall_mem_cons.mpr ⟨(hν.join n₀).1,fun v m => N v (List.mem_append_left _ m)⟩)
      (by change load w ≤ 1; omega)
    have L' := j (fun v m => n v (List.mem_append_right _ m))
      (List.forall_mem_cons.mpr ⟨(hν.join n₀).2,fun v m => N v (List.mem_append_right _ m)⟩)
      (by change load t ≤ 1; omega)
    cases L with | cons a L =>
    cases L' with | cons a' L' =>
    obtain ⟨_,_,_,_,rfl,-,r₁,-,r₃,-,ty,J⟩ := rejoin_fit g
    refine .cons ⟨ty.trans (congrArg₂ conj a.1 a'.1),fun s => ?_⟩ ?_
    · exact J _ _ (a.2 (hσ.join s).1) (a'.2 (hσ.join s).2)
    · change Rel σ (stay (w ++ t)) _
      rw [stay_app]
      exact List.rel_append (Rel.trans hσ.closed L r₁.rel) (Rel.trans hσ.closed L' r₃.rel)
  | @fire b c x y w t l m d e p k eq h h' g i' j' =>
    change ∀ v ∈ hit (Perm.andVal b c) :: asked (w ++ t), _ at n
    obtain ⟨n₀,n⟩ := List.forall_mem_cons.mp n
    change load ((hit (Perm.andVal b c),true) :: (w ++ t)) ≤ 1 at cnt
    change ∀ x ∈ stay (w ++ t), ν x at N
    have cnt' : load w = 0 ∧ load t = 0 := by
      have W := girth_pos (Perm.andVal b c)
      simp only [load,asked_true,asked_app,List.map_cons,List.sum_cons,List.map_append,
        List.sum_append] at cnt ⊢
      omega
    rw [stay_app] at N
    obtain ⟨tb,tc⟩ := n₀.2.join
    obtain ⟨r,rfl⟩ := sweep_none h cnt'.1
    obtain ⟨r',rfl⟩ := sweep_none h' cnt'.2
    have S₁ := (h.safe s zt j).2.2
    have S₂ := (h'.safe s zt j).2.2
    cases r with | cons a L =>
    cases r' with | cons a' L' =>
    obtain ⟨u,v,p,q,r,s',r',g',rfl,O,hp,hq,rfl,-,-⟩ := g
    have L := Fitted.rel (σ:=σ) L
    have L' := Fitted.rel (σ:=σ) L'
    have N₁ := mild_rel hν (by assumption : Fitted (stay w) l) fun v m => N v (List.mem_append_left _ m)
    have N₂ := mild_rel hν (by assumption : Fitted (stay t) m) fun v m => N v (List.mem_append_right _ m)
    have both {l : Rows} (n : ∀ x ∈ l, ν x) : ∀ x ∈ l ++ blanks (Compound.ctx f), ν x := fun x m =>
      (List.mem_append.mp m).elim (n x) (mild_blanks hν _ x)
    obtain ⟨K,K'⟩ := main ((congrArg₂ conj a.ty a'.ty).trans eq) rfl (tb.fit a) (tc.fit a')
      (both N₁) (both N₂) S₁ S₂ O
    obtain ⟨K₁,-⟩ := parts K (len_eq hp)
    obtain ⟨K₂,-⟩ := parts K' (len_eq hq)
    change Rel σ (stay (w ++ t)) _
    rw [stay_app]
    exact List.rel_append (Rel.trans hσ.closed L K₁) (Rel.trans hσ.closed L' K₂)

end PWS.LKStar.McKinley
