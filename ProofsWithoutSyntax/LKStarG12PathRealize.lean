import ProofsWithoutSyntax.LKStarG12PathRank

/-!
# Realizing every ranking, including partial exclusions
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Fibres

open PWS.LKStar.Formula Hughes Hughes.Linking
open Perm (Addr ASeq)

variable {κ : Type} [DecidableEq κ] {Γ Δ Ω : ASeq} {c : Addr} {A B : Formula}
  {T : Table κ} {w v : Word κ} {X : Linking Γ} {Y : Linking Δ}
  {z : Addr} {D E : Formula} {r s t : State} {full : Bool} {K : Finset Addr}

lemma forget_moves (k : Relation.ReflTransGen (Moves full) r s) : Run r s :=
  Relation.ReflTransGen.mono (p:=Step) (fun _ _ => Moves.step) _ _ k

theorem path_of_order (X : Linking (cutTarget Ω c A)) (h : X.Shows T)
    (o : Clear Ω c) (l : X.Lax) (k : Ranked T Ω c A full w Γ K) :
    ∃ U : Linking Γ, Relation.ReflTransGen (Moves full) ⟨_,{c},X⟩ ⟨Γ,K,U⟩ ∧ Reads U T w := by
  have ok : (State.mk _ {c} X).Ok := by
    refine ⟨fun d m => ?_,fun d m z n e => ?_⟩
    · obtain rfl := Finset.mem_singleton.mp m
      exact ⟨A,cut_at⟩
    · obtain rfl := Finset.mem_singleton.mp m
      by_contra a
      exact o z (by rwa [← cut_off (Ω:=Ω) (A:=A) a]) e
  induction k with
  | nil => exact ⟨X,.refl,.nil h⟩
  | @omitPath v Θ J x _ m d ih =>
    obtain ⟨U,r,a⟩ := ih
    let i : Language T v := ⟨x,m⟩
    exact ⟨U.keep {a.choose i}ᶜ,r.tail (.inl ⟨rfl,rfl,a.choose i,(a.defect i).mp d,.refl _⟩),a.delete i⟩
  | @branch v Θ J z o D E _ m e g ih =>
    obtain ⟨U,r,a⟩ := ih
    have fresh := ((forget_moves r).sound ok l).1.fresh m
    have all := fun h => a.covered.mp (g h)
    cases o
    · exact ⟨_,r.tail (.inr ⟨all,z,m,.orAnd D E fresh e rfl rfl (.refl _)⟩),a.reduceOr fresh e⟩
    · exact ⟨_,r.tail (.inr ⟨all,z,m,.andOr D E fresh e rfl rfl (.refl _)⟩),a.reduceAnd fresh e⟩
  | @leaf v Θ J z x d b _ m e g ih =>
    obtain ⟨U,r,a⟩ := ih
    exact ⟨_,r.tail (.inr ⟨fun h => a.covered.mp (g h),z,m,.literal x d b e rfl rfl (.refl _)⟩),
      a.literal e b⟩

end PWS.LKStar.G12.Fibres
