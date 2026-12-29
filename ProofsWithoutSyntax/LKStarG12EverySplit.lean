import ProofsWithoutSyntax.LKStarG12Every

/-!
# Propagation of coverage through all three layers of a split
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Outer

open PWS.LKStar.Formula Hughes Hughes.Linking
open Perm (Addr ASeq)

variable {Γ Δ Θ Ω : ASeq} {P : Addr → Prop} {X : Linking Γ} {Y : Linking Δ}
  {p : X.ι → Bool} {q : Y.ι → Bool} {S T : Set Loc} {c i j : Addr} {A B D E : Formula}
  {b : Bool}

lemma Everywhere.opened (a : Everywhere P X p) (f : Fresh Γ c)
    (h : Γ c = some (conj A B)) (b : Bool) (k : cond b B A = disj D E)
    (n : ¬ P c) (lo : ¬ P (0::c)) (hi : ¬ P (1::c)) :
    Everywhere P (X.opened f h b k) (fun j => p j.val.val) := by
  intro S t
  let T := unpar c ⁻¹' S
  have g : Allows P (Function.update Γ c (some (cond b B A))) T := by
    constructor
    · intro z m r
      change unpar c (z,r) ∈ S
      rw [unpar_off (show (z,r).1 ≠ c from fun j => n (j ▸ m))]
      exact t.1 z m r
    intro z F e
    by_cases r : z = c
    · subst z
      rw [update_self_eq,k] at e
      cases Option.some.inj e
      simp only [Room,T,Set.mem_preimage,unpar_at]
      exact ⟨t.2 _ _ split_low,t.2 _ _ split_high⟩
    rw [Function.update_of_ne r] at e
    have u (v : Path) : (z,v) ∈ T ↔ (z,v) ∈ S := by
      change unpar c (z,v) ∈ S ↔ _
      rw [unpar_off (show (z,v).1 ≠ c from r)]
    simp only [u]
    exact t.2 z F ((split_off r (f.off (by rw [e]; simp))).trans e)
  refine (a.project h b n T g).transfer (transfer_open X f h b k n lo hi)
    (fun i _ => ⟨⟨i,trivial⟩,rfl⟩) ?_ ?_ ?_
  · rintro i j rfl s
    let u := (X.project h b).loc (j.val,s)
    change P (unpar c u).1 → P u.1
    by_cases e : u.1 = c
    · obtain ⟨d,r,t,_⟩ := ((X.project h b).leaf (j.val,s)).at_disj
        ((update_self_eq _).trans (congrArg some k)) e
      change u = _ at t
      rw [t,unpar_at]
      cases d
      · exact fun m => (lo m).elim
      · exact fun m => (hi m).elim
    rw [unpar_off e]; exact id
  · rintro i j rfl s v; exact v
  · rintro i j rfl; rfl

lemma Allows.plant (a : Allows P Θ S) (f : Plant Γ Θ i c b A B) (n : ¬ P i)
    (k : Room (cond b B A) (fun v => (c,b::v) ∈ S)) :
    Allows P Γ (Hughes.plant i c b ⁻¹' S) := by
  constructor
  · intro z u v
    change Hughes.plant i c b (z,v) ∈ S
    rw [plant_off (show (z,v).1 ≠ i from fun e => n (e ▸ u))]
    exact a.1 z u v
  intro z F e
  by_cases u : z = i
  · subst z
    cases Option.some.inj (e.symm.trans f.root)
    simpa only [Set.mem_preimage,plant_at] using k
  have v (r : Path) : Hughes.plant i c b (z,r) = (z,r) := plant_off u
  simp only [Set.mem_preimage,v]
  exact a.2 z F ((f.ctx u (by rw [e]; simp)).trans e)

lemma Everywhere.conjoin (a : Everywhere P X p) (d : Everywhere P Y q)
    (f : Plant Γ Θ i c false A B) (g : Plant Δ Θ j c true A B)
    (n : ¬ P i) (m : ¬ P j) (z : ¬ P c)
    (ctx : ∀ v, P v → Θ v = Γ v) (cty : ∀ v, P v → Θ v = Δ v) :
    Everywhere P (X.conjoin Y f g) (Sum.elim p q) := by
  intro S t
  have k := t.2 _ _ f.out
  rw [Room] at k
  rcases k with k|k
  · refine (a _ (t.plant f n k)).transfer (transfer_left X Y f g n ctx)
      (fun _ _ => ⟨_,rfl⟩) ?_ ?_ ?_
    · rintro i _ rfl s; exact plant_context (i:=_) (b:=false) z (X.loc (i,s))
    · rintro i _ rfl s v; exact v
    · rintro i _ rfl; rfl
  · refine (d _ (t.plant g m k)).transfer (transfer_right X Y f g m cty)
      (fun _ _ => ⟨_,rfl⟩) ?_ ?_ ?_
    · rintro i _ rfl s; exact plant_context (i:=_) (b:=true) z (Y.loc (i,s))
    · rintro i _ rfl s v; exact v
    · rintro i _ rfl; rfl

end PWS.LKStar.G12.Outer
