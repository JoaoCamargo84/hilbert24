import ProofsWithoutSyntax.LKStarG12Transfer

/-!
# The sibling at a literal cut

The reserve can travel through the base, or through any one copy. At a
moved token only its mate on the host side is relevant to lifting at
unchanged roots.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Outer

open PWS.LKStar.Formula Hughes Hughes.Linking
open Perm (Addr ASeq)

variable {Γ Δ Ω : ASeq} {P : Addr → Prop} {c i j d : Addr} {s : Bool} {x : ℕ}

lemma transfer_guest (X : Linking Γ) (Y : Linking Δ) (f : Facing Γ Δ Ω i j x s)
    (e : ¬ P j) (ctx : ∀ z, P z → Ω z = Δ z) (k : X.hits i s) :
    Transfer P Y (X.insert Y f) (fun v w => w = .inr (k,v)) := by
  have at_ (v : Y.ι) (b : Bool) (p : P (Y.loc (v,b)).1) :
      origin Y (X.hits i s) j (.inr (k,v),b) = .inr (k,(v,b)) :=
    origin_kept (v:=(v,b)) k (fun t => e (t ▸ p))
  refine ⟨ctx,fun v _ => ⟨_,rfl⟩,?_,?_,?_⟩
  · rintro v _ rfl b p
    change Sum.elim X.loc (fun a : X.hits i s × Token Y.ι => Y.loc a.2)
      (origin Y (X.hits i s) j (.inr (k,v),b)) = _
    rw [at_ v b p]
    rfl
  · rintro v _ w _ rfl rfl b a p g
    change (sheet X Y (X.hits i s)).Adj (origin Y (X.hits i s) j (.inr (k,v),b))
      (origin Y (X.hits i s) j (.inr (k,w),a))
    rw [at_ v b p,at_ w a ((Y.hom g).1 ▸ p)]
    exact ⟨rfl,g⟩
  · rintro v _ rfl b p ⟨w|⟨m,u⟩,a⟩ g
    · change (sheet X Y (X.hits i s)).Adj (origin Y (X.hits i s) j (.inr (k,v),b))
        (.inl (w.val,a)) at g
      rw [at_ v b p] at g
      exact False.elim g
    · change (sheet X Y (X.hits i s)).Adj (origin Y (X.hits i s) j (.inr (k,v),b))
        (origin Y (X.hits i s) j (.inr (m,u),a)) at g
      rw [at_ v b p,origin] at g
      split at g
      · exact False.elim g
      · have t : k = m := g.1
        subst m
        exact ⟨u,rfl,g.2⟩

lemma transfer_host (X : Linking Γ) (Y : Linking Δ) (f : Facing Γ Δ Ω i j x s)
    (e : ¬ P i) (ctx : ∀ z, P z → Ω z = Γ z) :
    Transfer P X (X.insert Y f) (fun v w => ∀ b, P (X.loc (v,b)).1 →
      origin Y (X.hits i s) j (w,b) = .inl (v,b)) := by
  refine ⟨ctx,?_,?_,?_,?_⟩
  · intro v a
    have n : v ∉ X.hits i s := fun h => e ((show (X.loc (v,s)).1 = i from h) ▸ a s)
    exact ⟨.inl ⟨v,n⟩,fun _ _ => rfl⟩
  · intro v w r b p
    change Sum.elim X.loc (fun a : X.hits i s × Token Y.ι => Y.loc a.2)
      (origin Y (X.hits i s) j (w,b)) = _
    rw [r b p]
    rfl
  · intro v w u t a z b l p g
    change (sheet X Y (X.hits i s)).Adj (origin Y (X.hits i s) j (w,b))
      (origin Y (X.hits i s) j (t,l))
    rw [a b p,z l ((X.hom g).1 ▸ p)]
    exact g
  · rintro v w r b p ⟨u|⟨m,u⟩,a⟩ g
    · change (sheet X Y (X.hits i s)).Adj (origin Y (X.hits i s) j (w,b)) (.inl (u.val,a)) at g
      rw [r b p] at g
      exact ⟨u.val,fun _ _ => rfl,g⟩
    · change (sheet X Y (X.hits i s)).Adj (origin Y (X.hits i s) j (w,b))
        (origin Y (X.hits i s) j (.inr (m,u),a)) at g
      rw [r b p,origin] at g
      split at g
      next o =>
        refine ⟨m.val,?_,g⟩
        intro t z
        have na : a ≠ s := by
          have eq : a = !s := (Y.over_literal f.second o).2
          rw [eq]
          simp
        have nt : t ≠ s := by
          intro h
          subst t
          exact e ((show (X.loc (m.val,s)).1 = i from m.property) ▸ z)
        have eq : t = a := by cases s <;> cases a <;> cases t <;> simp_all
        subst t
        exact origin_moved (v:=(u,a)) m o
      next => exact False.elim g

def Elsewhere (c : Addr) (z : Addr) := z ≠ c ∧ z ≠ 0::c ∧ z ≠ 1::c

lemma elsewhere_self (c : Addr) : ¬ Elsewhere c c := fun h => h.1 rfl
lemma elsewhere_low (c : Addr) : ¬ Elsewhere c (0::c) := fun h => h.2.1 rfl
lemma elsewhere_high (c : Addr) : ¬ Elsewhere c (1::c) := fun h => h.2.2 rfl

lemma update_ctx {F : Option Formula} {G : Option Formula} :
    ∀ z, Elsewhere c z → Function.update Γ c F z = Function.update Γ c G z := by
  intro z e
  rw [Function.update_of_ne e.1,Function.update_of_ne e.1]

theorem reserve_literal (X : Linking Γ)
    (h : Γ c = some (conj (lit x s) (lit x (!s)))) (q b : Bool)
    (a : Reserve (Elsewhere c) (X.project h b) d)
    (k : ∃ u, ((X.project h q).loc u).1 = c) :
    Reserve (Elsewhere c) (X.literal h q) d := by
  obtain ⟨v,p⟩ := k
  cases q <;> cases b
  · exact a.transfer (transfer_host _ _ facing_first (elsewhere_self c) update_ctx)
  · exact a.transfer (transfer_guest _ _ facing_first (elsewhere_self c) update_ctx
      ⟨v.1,(X.project h false).hits_complete facing_first.first v p⟩)
  · exact a.transfer (transfer_guest _ _ facing_second (elsewhere_self c) update_ctx
      ⟨v.1,(X.project h true).hits_complete facing_second.first v p⟩)
  · exact a.transfer (transfer_host _ _ facing_second (elsewhere_self c) update_ctx)

end PWS.LKStar.G12.Outer
