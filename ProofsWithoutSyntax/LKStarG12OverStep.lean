import ProofsWithoutSyntax.LKStarG12OverLiteral

/-!
# One round over a state without Mix

A round of early collection above, the step in place below.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Mass

open PWS.LKStar.Formula
open Image (Annals)
open Perm (Addr ASeq)
open Hughes hiding Joined
open Hughes.Linking

variable {T : State} {c : Addr}

/-- The same cut can be reduced in every proof of the same target. -/
lemma cut_too {S' : State} {X : Linking T.Γ} (r : Cut ⟨T.Γ,T.cuts,X⟩ c S') :
    ∃ X₂ : Linking S'.Γ, Cut T c ⟨S'.Γ,S'.cuts,X₂⟩ := by
  obtain ⟨Γ',cuts',X'⟩ := S'
  cases r with
  | orAnd A B f h out cuts _ =>
    cases out; exact ⟨T.X.reduceOr f h,.orAnd A B f h rfl cuts (Linking.Iso.refl _)⟩
  | andOr A B f h out cuts _ =>
    cases out; exact ⟨T.X.reduceAnd f h,.andOr A B f h rfl cuts (Linking.Iso.refl _)⟩
  | literal x b side h out cuts _ =>
    cases out; exact ⟨T.X.literal h side,.literal x b side h rfl cuts (Linking.Iso.refl _)⟩

/-- Ends that stay at one root keep the relation of their places. -/
lemma turn_fwd {S' : State} {Y : Linking S'.Γ} {D : Token T.X.ι → Prop} {θ : T.X.ι → Y.ι}
    {g : Token T.X.ι → Token Y.ι} (ok : T.Ok) (m : c ∈ T.cuts) (r : Cut T c S')
    (t : Turn T ⟨S'.Γ,S'.cuts,Y⟩ c D θ g) {u v : Token T.X.ι} (a : ¬ D u) (b : ¬ D v)
    (e : (Y.loc (g u)).1 = (Y.loc (g v)).1) (h : (raw T.Γ).Adj (T.X.loc u) (T.X.loc v)) :
    (raw S'.Γ).Adj (Y.loc (g u)) (Y.loc (g v)) := by
  by_cases n : ∃ x s, T.Γ c = some (conj (lit x s) (lit x (!s)))
  · obtain ⟨x,s,k⟩ := n
    obtain ⟨out,_⟩ := r.shows_literal (table_shows T.X) k
    have flat {w : Token T.X.ι} {s b p} (l : T.X.loc w = (c,s :: b :: p)) : False := by
      obtain ⟨q,l',w'⟩ := (T.X.leaf w).at_root k (by rw [l])
      obtain ⟨b',q,rfl,w'⟩ := spot_conj.mp w'
      rw [l] at l'
      obtain ⟨rfl,rfl⟩ := List.cons.inj (congrArg Prod.snd l')
      cases s <;> exact w'.elim
    rcases t.shape a with ⟨x₁,_,z₁⟩|⟨_,_,_,l,_⟩
    · rcases t.shape b with ⟨x₂,_,z₂⟩|⟨_,_,_,l,_⟩
      · change Y.loc (g u) = _ at z₁
        change Y.loc (g v) = _ at z₂
        rw [z₁,z₂,out]
        exact (raw_update x₁).mpr h
      · exact (flat l).elim
    · exact (flat l).elim
  · push Not at n
    obtain ⟨o,op,_,_⟩ := cut_halves ok m r n
    rcases t.shape a with ⟨x₁,y₁,z₁⟩|⟨s₁,b₁,p₁,l₁,z₁,_⟩ <;>
      rcases t.shape b with ⟨x₂,y₂,z₂⟩|⟨s₂,b₂,p₂,l₂,z₂,_⟩ <;>
      change Y.loc (g u) = _ at z₁ <;> change Y.loc (g v) = _ at z₂ <;> rw [z₁,z₂] at e ⊢
    · exact (op.away x₁ y₁).mpr h
    · exact (y₁ b₂ e).elim
    · exact (y₂ b₁ e.symm).elim
    · obtain rfl := child_inj e
      rw [l₁,l₂] at h
      exact op.same.mpr h

/-- A round above the step in place. If the new links lie one above the other, so did the old
ones, and the step below shares no link. -/
theorem step_over (n : Net T) {X : Linking T.Γ} {φ : X.ι → T.X.ι} (ov : Over X T.X φ)
    (li : X.Lifts Set.univ) (ne : Nonempty X.ι) (m : c ∈ T.cuts) {S' : State}
    (r : Cut ⟨T.Γ,T.cuts,X⟩ c S') {Y : Linking S'.Γ} (iso : S'.X.core.Iso Y) :
    Nonempty Y.ι ∧ ∃ (Z : Linking S'.Γ) (X₂ : Linking S'.Γ) (D : Token T.X.ι → Prop)
      (θ : T.X.ι → Z.ι) (g : Token T.X.ι → Token Z.ι) (φ₁ : Y.ι → Z.ι),
        Cut T c ⟨S'.Γ,S'.cuts,X₂⟩ ∧ Turn T ⟨S'.Γ,S'.cuts,Z⟩ c D θ g ∧
        Net ⟨S'.Γ,S'.cuts,Z⟩ ∧ Over Y Z φ₁ ∧
        (Function.Injective φ₁ → Function.Injective φ ∧ CleanAt T c []) := by
  have neY : Nonempty Y.ι := by
    have lax : (⟨T.Γ,T.cuts,X⟩ : State).X.Lax := by
      change X.hub.Nonempty
      rw [hub_univ.mpr li]; exact ⟨ne.some,trivial⟩
    obtain ⟨k,hk⟩ := r.lax lax
    obtain ⟨e,_⟩ := iso
    exact ⟨e ⟨k,hk⟩⟩
  refine ⟨neY,?_⟩
  obtain ⟨X₂,r₂⟩ := cut_too r
  have okX : State.Ok ⟨T.Γ,T.cuts,X⟩ := ⟨n.ok.cut,n.ok.clear⟩
  by_cases lt : ∃ x s, T.Γ c = some (conj (lit x s) (lit x (!s)))
  · obtain ⟨x,s,k⟩ := lt
    obtain ⟨a,b,side,sh⟩ := r.shows_literal (table_shows X) k
    obtain ⟨h₀,l₀,M⟩ := two n.ok m n.lone k (cond side (!s) s)
    have sh := sh (ψ:=(Subtype.val : {q // X.table.Slot c (cond side (!s) s) q} → _))
      Subtype.val_injective fun q => ⟨fun h => ⟨⟨q,h⟩,rfl⟩,fun ⟨m,e⟩ => e ▸ m.property⟩
    obtain ⟨Γ',cuts',X'⟩ := S'
    change Γ' = _ at a
    change cuts' = _ at b
    subst a; subst b
    have tn := merged_turn M n.ok m
    have n₁ : Net (merged M) := n.step m r₂ tn (merged_lifts M n.lift) (merged_lone M n.lone)
    obtain ⟨φ₁,ov₁,back⟩ := over_merged n m M ov li sh iso neY n₁.firm.whole
    exact ⟨_,X₂,_,_,_,φ₁,r₂,tn,n₁,ov₁,back⟩
  · push Not at lt
    obtain ⟨o,op,b,sh⟩ := cut_halves okX m r lt
    obtain ⟨Γ',cuts',X'⟩ := S'
    change cuts' = _ at b
    subst b
    have op : Opening T.Γ Γ' c o := op
    have tn := halfway_turn n.ok m n.lone op
    have n₁ : Net (halfway n.ok m n.lone op) := n.step m r₂ tn
      (halfway_lifts n.ok m n.lone op n.lift) (halfway_lone n.ok m n.lone op)
    obtain ⟨φ₁,ov₁,back⟩ := over_halves n m op ov li sh iso neY n₁.firm.whole
    exact ⟨(halfway n.ok m n.lone op).X,X₂,fun _ => False,fun k => k,fun u => u,φ₁,r₂,tn,n₁,
      ov₁,back⟩

end PWS.LKStar.G12.Mass
