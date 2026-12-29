import ProofsWithoutSyntax.LKStarG12Escape

/-!
# A supported port survives projection to either conjunct
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Outer

open PWS.LKStar.Formula Hughes Hughes.Linking
open Perm (Addr ASeq)

variable {Γ : ASeq} {X : Linking Γ} {A B : Formula} {c : Addr}

/-- No rigidity or absence of Mix is required. -/
theorem active_projection (l : X.Lifts Set.univ) (hit : X.Reaches Set.univ c)
    (h : Γ c = some (conj A B)) (b : Bool) : Supplies (X.project h b) c := by
  by_contra no
  let H : Set X.ι := Subtype.val '' (X.project h b).hub
  have away (u : Token X.ι) (m : u.1 ∈ H) : (X.loc u).1 ≠ c := by
    obtain ⟨i,r⟩ := u
    obtain ⟨j,m,rfl⟩ := m
    intro e
    exact no ⟨_,(X.project h b).lifts_hub,(j,r),m,(strip_root _ _).trans e⟩
  obtain ⟨w,_,pw⟩ := hit
  have proper : Hᶜ.Nonempty := ⟨w.1,fun m => away w m pw⟩
  let part (b : Bool) : Set Loc := {l | Under c b l ∧ ∃ a, Leaf Γ l a}
  have two (x : Loc) (e : x.1 = c) (k : ∃ a, Leaf Γ x a) : x ∈ part b ∪ part (!b) := by
    obtain ⟨a,k⟩ := k
    exact (side_or h k e b).imp (fun u => ⟨u,_,k⟩) (fun u => ⟨u,_,k⟩)
  obtain ⟨K,ne,off,g⟩ := escape_beyond l (H:=H) (P:=part b) (D:=part (!b)) (by
      obtain ⟨p,a,t⟩ := spot_exists (cond b B A)
      exact ⟨(c,b :: p),⟨rfl,p,rfl⟩,a,_,h,spot_conj.mpr ⟨b,p,rfl,t⟩⟩)
    (by
      rintro ⟨_,_⟩ ⟨⟨rfl,p,e⟩,a,F,x,t⟩ ⟨_,_⟩ ⟨⟨rfl,q,f⟩,a',F',x',t'⟩
      cases Option.some.inj (h.symm.trans x)
      cases Option.some.inj (h.symm.trans x')
      dsimp only at e f t t'
      subst e f
      exact (raw_at (l:=(_,b :: p)) h).mpr ⟨rfl,cross_between
        (by cases b <;> exact t) (by cases b <;> exact t')⟩)
    (by
      rintro x m y r
      have e : x.1 = c := m.elim (fun m => m.1.1) (fun m => m.1.1)
      exact two y (r.1.symm.trans e) (raw_leaf r).2)
    proper (by
      have f : X.LiftsIn {l | ¬ Under c (!b) l} H :=
        carry_lifts.mp (X.project h b).lifts_hub
      intro u m y a g
      exact f m (fun v => a ⟨v,(raw_leaf g).2⟩) g)
    (by
      intro u m a
      exact away u m (a.elim (fun t => t.1.1) (fun t => t.1.1)))
  have sub : K ⊆ X.avoids c (!b) := fun i m s u => off (i,s) m ⟨u,_,X.leaf _⟩
  let L : Set (X.project h b).ι := {i | i.val ∈ K}
  have eq : Subtype.val '' L = K :=
    Set.ext fun i => ⟨fun ⟨j,m,e⟩ => e ▸ (show j.val ∈ K from m),fun m => ⟨⟨i,sub m⟩,m,rfl⟩⟩
  have lifts : (X.project h b).Lifts L := by
    apply carry_lifts.mpr
    rw [eq]
    exact fun _ m _ z r => g m (fun k => z k.1) r
  obtain ⟨i,t,n⟩ := ne
  exact n ⟨⟨i,sub t⟩,lifts.sub_hub (show (⟨i,sub t⟩ : (X.project h b).ι) ∈ L from t),rfl⟩

end PWS.LKStar.G12.Outer
