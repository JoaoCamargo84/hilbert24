import ProofsWithoutSyntax.LKStarMcKinleyBound

/-!
# The trees of a proof are unique

Two correct rows that present one Annals proof at the same addresses differ only by the names
of their wires.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.McKinley

open PWS.LKStar.Formula PWS.LKStar.Graph
open PWS.LKStar.Image hiding ends Rows hit blanks
open PWS.LKStar.Compound
open Perm (Val Addr ASeq NetAt)
open Cell

variable {Γ : ASeq} {zs : List Addr}

lemma amalgam {α : Type} {f g : α → ℕ} (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ h k : ℕ → ℕ, Function.Injective h ∧ Function.Injective k ∧ h ∘ f = k ∘ g := by
  refine ⟨fun n => if w : ∃ a, f a = n then 2 * g w.choose else 2 * n + 1,fun n => 2 * n,
    ?_,?_,?_⟩
  · intro n m e
    dsimp only at e
    split at e <;> split at e
    · rename_i p q
      have := hg (show g p.choose = g q.choose by omega)
      rw [← p.choose_spec,this,q.choose_spec]
    all_goals omega
  · intro n m e
    dsimp only at e; omega
  · funext a
    have w : ∃ b, f b = f a := ⟨a,rfl⟩
    simp only [Function.comp_apply]
    rw [dite_eq_left w,hf w.choose_spec]

/-- Two sound rows showing one proof at the same addresses differ by the
names of their wires only. -/
theorem view_names {X : Annals Γ} {l l' : Rows} (v : View X zs l) (v' : View X zs l')
    (a : Perm.Incomp Γ) (e : Enumerates Γ zs) (s : Sound l) (s' : Sound l') :
    ∃ φ ψ : ℕ → ℕ, Function.Injective φ ∧ Function.Injective ψ ∧ tag φ l = tag ψ l' := by
  obtain ⟨N,t,d,_,_,_,p,hp,g,ig,ag,q⟩ := v.decoded a e s
  obtain ⟨N',t',d',_,_,_,p',hp',g',ig',ag',q'⟩ := v'.decoded a e s'
  have hub := (Weak.annalsIso_iff_hubIso hp hp').mp (iso_trans (iso_symm q) q')
  have perm := hub.core_perm hp.good hp'.good (hp'.2.1.trans hp.2.1.symm)
  obtain ⟨w,h⟩ := Perm.permEq_netIso perm
  obtain ⟨φ,ψ,hφ,hψ,k⟩ := amalgam ig (ig'.comp w.injective)
  refine ⟨φ,ψ,hφ,hψ,?_⟩
  have at₁ (z : Addr) : N z = (Perm.EN (Weak.core p) z).map (Val.rename g) := by
    rw [← ag]; exact Perm.annotate_comp (Weak.core p) id g z
  have at₂ (z : Addr) : N' z = (Perm.EN (Weak.core p) z).map (Val.rename g' ∘ Val.rename w) := by
    rw [← ag']
    refine (Perm.annotate_comp (Weak.core p') id g' z).trans ?_
    change (Perm.EN (Weak.core p') z).map _ = _
    rw [← h z,Option.map_map]
  have one {x x' : Slot} {z : Addr} (hx : x.val = N z) (hx' : x'.val = N' z)
      (ty : x.ty = x'.ty) : x.rename φ = x'.rename ψ := by
    rw [at₁] at hx
    rw [at₂] at hx'
    cases o : Perm.EN (Weak.core p) z with
    | none =>
      rw [o] at hx hx'
      cases x with
      | hit => cases hx
      | gap A => cases x' with
        | hit => cases hx'
        | gap B => exact congrArg gap ty
    | some y =>
      rw [o] at hx hx'
      cases x with
      | gap => cases hx
      | hit x => cases x' with
        | gap => cases hx'
        | hit x' =>
          cases Option.some.inj hx
          cases Option.some.inj hx'
          change ((hit y).rename g).rename φ = (((hit y).rename w).rename g').rename ψ
          rw [rename_twice,rename_twice,rename_twice,k]; rfl
  have go : ∀ (zs : List Addr) (l l' : Rows), zs.map N = l.map Cell.val →
      zs.map N' = l'.map Cell.val → ctx l = ctx l' → tag φ l = tag ψ l' := by
    intro zs
    induction zs with
    | nil =>
      intro l l' a b _
      cases l with
      | cons => cases a
      | nil => cases l' with
        | cons => cases b
        | nil => rfl
    | cons z zs ih =>
      intro l l' a b c
      cases l with
      | nil => cases a
      | cons x l => cases l' with
        | nil => cases b
        | cons x' l' =>
          obtain ⟨a₁,a₂⟩ := List.cons.inj a
          obtain ⟨b₁,b₂⟩ := List.cons.inj b
          obtain ⟨c₁,c₂⟩ := List.cons.inj c
          exact congrArg₂ List.cons (one a₁.symm b₁.symm c₁) (ih l l' a₂ b₂ c₂)
  refine go zs l l' d.slots d'.slots ?_
  exact List.map_injective_iff.mpr (Option.some_injective _) (t.symm.trans t')

end PWS.LKStar.McKinley
