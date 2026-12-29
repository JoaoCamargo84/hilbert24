import ProofsWithoutSyntax.LKStarUnitEDrop

/-! Adding one twin. A proof with one more twin than Z is determined by Z
and by the vertex which was doubled. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Image

open PWS.LKStar.Image (iso_symm)
variable {Γ : PWS.LKStar.Units.Perm.ASeq} {X X' Y Z : Annals Γ}

lemma Thins.comp {e : Y.W → X.W} {f : Z.W → Y.W} (a : Thins X Y e) (b : Thins Y Z f) :
    Thins X Z (e ∘ f) := by
  refine ⟨a.inj.comp b.inj,fun u => (b.site u).trans (a.site _),
    fun u v => (b.adj u v).trans (a.adj _ _),fun u v => (b.colour u v).trans (a.colour _ _),
    fun x => ?_⟩
  obtain ⟨u,p⟩ := a.reps x
  obtain ⟨v,q⟩ := b.reps u
  exact ⟨v,p.trans ((a.alike _ _).mp q)⟩

lemma Drop.source (h : Drop X Z) (i : X.toData.Iso X'.toData) : Drop X' Z := by
  obtain ⟨g,x,y,t,n,k,r⟩ := h
  obtain ⟨f₀,a,c,m⟩ := iso_symm i
  let f : X'.W ≃ X.W := f₀
  have q : Thins X' X f.symm := thins_of_iso (X:=X') (Z:=X) f a c m
  refine ⟨f.symm ∘ g,f.symm x,f.symm y,q.comp t,fun h => n (f.symm.injective h),
    (q.twin x y).mp k,fun w => ⟨?_,fun h => ?_⟩⟩
  · rintro ⟨u,rfl⟩ h
    exact (r _).mp ⟨u,rfl⟩ (f.symm.injective h)
  · obtain ⟨u,k⟩ := (r (f w)).mpr fun e => h (by rw [← e]; exact (f.symm_apply_apply w).symm)
    refine ⟨u,?_⟩
    change f.symm (g u) = w
    rw [k]; exact f.symm_apply_apply w

/-- X is Z with one more vertex, a twin of u. -/
def Copy (X Z : Annals Γ) (u : Z.W) : Prop :=
  ∃ (e : Z.W → X.W) (x : X.W), Thins X Z e ∧ Twin X x (e u) ∧ ∀ w, (∃ v, e v = w) ↔ w ≠ x

theorem drop_copy : Drop X Z ↔ ∃ u, Copy X Z u := by
  constructor
  · rintro ⟨e,x,y,t,n,k,r⟩
    obtain ⟨u,rfl⟩ := (r y).mpr (Ne.symm n)
    exact ⟨u,e,x,t,k,r⟩
  · rintro ⟨u,e,x,t,k,r⟩
    exact ⟨e,x,e u,t,Ne.symm ((r _).mp ⟨u,rfl⟩),k,r⟩

/-- The doubled vertex determines the larger proof. -/
theorem Copy.unique {u : Z.W} (h : Copy X Z u) (k : Copy X' Z u) : X.toData.Iso X'.toData := by
  obtain ⟨e,x,a,p,r⟩ := h
  obtain ⟨f,y,b,q,s⟩ := k
  -- name the vertices of either proof by those of Z and one more
  have name {Y : Annals Γ} {g : Z.W → Y.W} {z : Y.W} (t : Thins Y Z g)
      (r : ∀ w, (∃ v, g v = w) ↔ w ≠ z) : Function.Bijective (fun o : Option Z.W => o.elim z g) := by
    constructor
    · rintro (_|v) (_|w) h
      · rfl
      · exact ((r _).mp ⟨w,rfl⟩ h.symm).elim
      · exact ((r _).mp ⟨v,rfl⟩ h).elim
      · exact congrArg some (t.inj h)
    · intro w
      by_cases h : w = z
      · exact ⟨none,h.symm⟩
      · obtain ⟨v,k⟩ := (r w).mpr h
        exact ⟨some v,k⟩
  let i := Equiv.ofBijective _ (name a r)
  let j := Equiv.ofBijective _ (name b s)
  -- the new vertex is read at the doubled one
  let back (o : Option Z.W) : Z.W := o.getD u
  have near {Y : Annals Γ} {g : Z.W → Y.W} {z : Y.W} (t : Twin Y z (g u)) (o : Option Z.W) :
      Alike Y (o.elim z g) (g (back o)) := by
    cases o with
    | none => exact .inr t
    | some v => exact .inl rfl
  have one {Y : Annals Γ} {g : Z.W → Y.W} {z : Y.W} (t : Twin Y z (g u)) {v : Y.W}
      (c : Y.colouring.r z v) : z = v := colour_single Y t.1 c
  refine PWS.LKStar.Image.iso_index i j (fun o o' => ?_) (fun o o' => ?_) (fun o => ?_)
  · exact ((near p o).adj₂ (near p o')).trans
      ((a.adj _ _).symm.trans ((b.adj _ _).trans ((near q o).adj₂ (near q o')).symm))
  · change X.colouring.r (o.elim x e) (o'.elim x e) ↔ X'.colouring.r (o.elim y f) (o'.elim y f)
    rcases o with _|v <;> rcases o' with _|w
    · exact iff_of_true (X.colouring.refl _) (X'.colouring.refl _)
    · exact iff_of_false (fun c => (r _).mp ⟨w,rfl⟩ (one p c).symm)
        (fun c => (s _).mp ⟨w,rfl⟩ (one q c).symm)
    · exact iff_of_false (fun c => (r _).mp ⟨v,rfl⟩ (one p (X.colouring.symm c)).symm)
        (fun c => (s _).mp ⟨v,rfl⟩ (one q (X'.colouring.symm c)).symm)
    · exact (a.colour _ _).symm.trans (b.colour _ _)
  · exact (near q o).site.trans ((b.site _).symm.trans ((a.site _).trans (near p o).site.symm))

end PWS.LKStar.Units.Image
