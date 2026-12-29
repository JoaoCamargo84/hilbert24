import ProofsWithoutSyntax.LKStarG11CutIsland

/-!
# Rebuilding a root next to an island

`Mend.invert` keeps an island that avoids the root it rebuilds, and at a conjunction it copies
the island twice. On an island that contains all links at the root it acts as on the island
alone.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Mend

open PWS.LKStar.Formula Hughes Hughes.Linking
open Perm (Addr ASeq)
open Image (Annals JoinOK iso_refl)

variable {Γ Δ Λ : ASeq} {A B : Formula} {c z : Addr} {T : Linking Λ} {X : Linking Γ} {b : Bool}

/-! ## Roots -/

lemma par_root (l : Loc) : (par c l).1 = if l.1 = 0 :: c ∨ l.1 = 1 :: c then c else l.1 := by
  unfold par
  by_cases a : l.1 = 0 :: c
  · simp [a]
  · by_cases b : l.1 = 1 :: c <;> simp [a,b]

/-- Every link of the rebuilt coupling has its ends at the roots of an old link. -/
theorem invert_roots (h : Γ c = some A) (r : Room Γ c) :
    ∃ o : (invert A c h r X).ι → X.ι, ∀ u : Token (invert A c h r X).ι,
      ((invert A c h r X).loc u).1 = (X.loc (o u.1,u.2)).1 := by
  induction A generalizing Γ c with
  | lit => exact ⟨id,fun _ => rfl⟩
  | disj A B i j =>
    let X₀ := X.carry Set.univ (opening h r) (fun _ _ => trivial)
    obtain ⟨o,p⟩ := i (X:=X₀) split_low (room_child (A:=A) (B:=B) r)
    obtain ⟨o',p'⟩ := j (X:=invert A (0 :: c) split_low (room_child r) X₀) split_high
      (room_child (A:=A) (B:=B) r)
    refine ⟨fun k => (o (o' k.val)).val,fun u => ?_⟩
    change (par c ((invert B (1 :: c) split_high (room_child r) _).loc (u.1.val,u.2))).1 = _
    rw [par_root,p' (u.1.val,u.2),p (o' u.1.val,u.2)]
    change (if (unpar c (X.loc ((o (o' u.1.val)).val,u.2))).1 = 0 :: c ∨
      (unpar c (X.loc ((o (o' u.1.val)).val,u.2))).1 = 1 :: c then c else
        (unpar c (X.loc ((o (o' u.1.val)).val,u.2))).1) = _
    have k := X.leaf ((o (o' u.1.val)).val,u.2)
    generalize X.loc ((o (o' u.1.val)).val,u.2) = l at k ⊢
    by_cases e : l.1 = c
    · obtain ⟨b,q,rfl,_⟩ := k.at_disj h e
      rw [unpar_at]
      cases b <;> simp
    · have f := r.fresh.off k.live
      rw [unpar_off e]
      simp [f]
  | conj A B i j =>
    obtain ⟨o,p⟩ := i (X:=X.project h false) (update_self_eq A) (r.update A)
    obtain ⟨o',p'⟩ := j (X:=X.project h true) (update_self_eq B) (r.update B)
    have root (b : Bool) (l : Loc) : (plant c c b l).1 = l.1 := plant_same c b l
    refine ⟨Sum.elim (fun k => (o k).val) fun k => (o' k).val,?_⟩
    rintro ⟨k|k,s⟩
    · refine (root false _).trans ((p (k,s)).trans ?_)
      exact strip_root c _
    · refine (root true _).trans ((p' (k,s)).trans ?_)
      exact strip_root c _

/-! ## Islands away from the root -/

/-- An island under a map of the leaves. -/
lemma island_carry {f : T.ι → X.ι} (h : Island T X f) {S : Set Loc} {φ : Loc → Loc}
    {K : Set X.ι} {g : Carry Γ Δ S φ} {k : ∀ u, u.1 ∈ K → X.loc u ∈ S} (m : ∀ k, f k ∈ K)
    (e : ∀ u, φ (T.loc u) = T.loc u) (form : ∀ u, Δ (T.loc u).1 = Λ (T.loc u).1) :
    Island T (X.carry K g k) fun k => ⟨f k,m k⟩ := by
  refine ⟨fun _ _ e => h.inj (congrArg Subtype.val e),fun u => ?_,h.adj,fun u v a => ?_,form⟩
  · change φ (X.loc (f u.1,u.2)) = _
    rw [h.loc,e]
  · obtain ⟨l,q⟩ := h.out u (v.1.val,v.2) a
    exact ⟨l,Subtype.ext q⟩

lemma island_project {f : T.ι → X.ι} (h : Island T X f) (e : Γ c = some (conj A B)) (b : Bool)
    (n : ∀ u, (T.loc u).1 ≠ c) : ∃ g, Island T (X.project e b) g := by
  refine ⟨_,island_carry h (fun k s a => ?_) (fun u => ?_) fun u => ?_⟩
  · have := a.1
    rw [h.loc (k,s)] at this
    exact n _ this
  · rw [strip,ite_eq_right (n u)]
  · rw [Function.update_of_ne (n u)]
    exact h.form u

lemma island_live {f : T.ι → X.ι} (h : Island T X f) (u : Token T.ι) : Γ (T.loc u).1 ≠ none :=
  h.loc u ▸ (X.leaf (f u.1,u.2)).live

theorem island_avoids {f : T.ι → X.ι} (h : Island T X f) (e : Γ c = some A) (r : Room Γ c)
    (n : ∀ u, (T.loc u).1 ≠ c) : ∃ g, Island T (invert A c e r X) g := by
  induction A generalizing Γ c with
  | lit => exact ⟨f,h⟩
  | disj A B i j =>
    have off (u) := r.fresh.off (island_live h u)
    have h₀ := island_carry h (K:=Set.univ) (g:=opening e r) (k:=fun _ _ => trivial)
      (fun _ => trivial) (fun u => unpar_off (n u))
      (fun u => (split_off (n u) (off u)).trans (h.form u))
    obtain ⟨g,h₁⟩ := i h₀ split_low (room_child r) fun u => (off u).1
    obtain ⟨g,h₂⟩ := j h₁ split_high (room_child r) fun u => (off u).2
    exact ⟨_,island_carry h₂ (K:=Set.univ) (g:=par_carry e) (k:=fun _ _ => trivial)
      (fun _ => trivial) (fun u => par_off (off u)) h.form⟩
  | conj A B i j =>
    obtain ⟨g,k⟩ := island_project h e false n
    obtain ⟨g,k⟩ := i k (update_self_eq A) (r.update A) n
    exact ⟨_,k.conjoinL (plant_back e false) (plant_back e true) n⟩

/-- At a conjunction there are two copies, and no edge joins them. -/
theorem island_twice {f : T.ι → X.ι} (h : Island T X f) (e : Γ c = some (conj A B))
    (r : Room Γ c) (n : ∀ u, (T.loc u).1 ≠ c) : ∃ g g', Island T (invert (conj A B) c e r X) g ∧
      Island T (invert (conj A B) c e r X) g' ∧ (∀ k l, g k ≠ g' l) ∧
        ∀ u v : Token T.ι, ¬ (invert (conj A B) c e r X).C.Adj (g u.1,u.2) (g' v.1,v.2) := by
  obtain ⟨g,k⟩ := island_project h e false n
  obtain ⟨g,k⟩ := island_avoids k (update_self_eq A) (r.update A) n
  obtain ⟨g',k'⟩ := island_project h e true n
  obtain ⟨g',k'⟩ := island_avoids k' (update_self_eq B) (r.update B) n
  refine ⟨_,_,k.conjoinL (plant_back e false) (plant_back e true) n,
    k'.conjoinR (plant_back e false) (plant_back e true) n,fun _ _ q => Sum.inl_ne_inr q,fun u v a => ?_⟩
  have m : ((invert A c (update_self_eq A) (r.update A) (X.project e false)).loc
    (g u.1,u.2)).1 = c := a.1
  rw [k.loc] at m
  exact n u m

/-! ## Islands that contain the root -/

/-- All links at the root z belong to the island. -/
def Owns (X : Linking Γ) (f : T.ι → X.ι) (z : Addr) : Prop :=
  ∀ v : Token X.ι, (X.loc v).1 = z → ∃ l, v.1 = f l

section Same

variable {T : Linking Γ}

lemma own_carry {f : T.ι → X.ι} (h : Island T X f) {S : Set Loc} {φ : Loc → Loc} {K : Set X.ι}
    {J : Set T.ι} {g : Carry Γ Δ S φ} {k : ∀ u, u.1 ∈ K → X.loc u ∈ S}
    {k' : ∀ u, u.1 ∈ J → T.loc u ∈ S} (m : ∀ k, k ∈ J ↔ f k ∈ K) :
    Island (T.carry J g k') (X.carry K g k) fun k => ⟨f k.val,(m _).mp k.property⟩ := by
  refine ⟨fun _ _ e => Subtype.ext (h.inj (congrArg Subtype.val e)),fun u => ?_,
    fun u v => h.adj (u.1.val,u.2) (v.1.val,v.2),fun u v a => ?_,fun _ => rfl⟩
  · exact congrArg φ (h.loc (u.1.val,u.2))
  · obtain ⟨l,q⟩ := h.out (u.1.val,u.2) (v.1.val,v.2) a
    exact ⟨⟨l,(m _).mpr (q ▸ v.1.property)⟩,Subtype.ext q⟩

/-- `invert` acts on an island with all links at the root as on the island alone. -/
theorem island_owns {f : T.ι → X.ι} (h : Island T X f) (e : Γ c = some A) (r : Room Γ c)
    (o : Owns X f c) : ∃ g, Island (invert A c e r T) (invert A c e r X) g ∧
      ∀ z, Owns X f z → Owns (invert A c e r X) g z := by
  induction A generalizing Γ c with
  | lit => exact ⟨f,h,fun _ h => h⟩
  | disj A B i j =>
    have h₀ := own_carry h (J:=Set.univ) (K:=Set.univ) (g:=opening e r) (k:=fun _ _ => trivial)
      (k':=fun _ _ => trivial) fun _ => iff_of_true trivial trivial
    have own₀ (d : Bool) : Owns (X.carry Set.univ (opening e r) fun _ _ => trivial)
        (fun k : (T.carry Set.univ (opening e r) fun _ _ => trivial).ι =>
          (⟨f k.val,trivial⟩ : (Set.univ : Set X.ι))) ((if d then 1 else 0) :: c) := by
      intro v q
      have q : (unpar c (X.loc (v.1.val,v.2))).1 = (if d then 1 else 0) :: c := q
      have at_ : (X.loc (v.1.val,v.2)).1 = c := by
        by_contra n
        rw [unpar_off n] at q
        have := r.fresh.off (X.leaf (v.1.val,v.2)).live
        cases d
        · exact this.1 q
        · exact this.2 q
      obtain ⟨l,q⟩ := o _ at_
      exact ⟨⟨l,trivial⟩,Subtype.ext q⟩
    obtain ⟨g,h₁,o₁⟩ := i h₀ split_low (room_child r) (own₀ false)
    obtain ⟨g',h₂,o₂⟩ := j h₁ split_high (room_child r) (o₁ _ (own₀ true))
    refine ⟨_,own_carry h₂ (J:=Set.univ) (K:=Set.univ) (g:=par_carry e)
      (k:=fun _ _ => trivial) (k':=fun _ _ => trivial) (fun _ => iff_of_true trivial trivial),
      fun z oz v q => ?_⟩
    have q : (par c ((invert B (1 :: c) split_high (room_child r) (invert A (0 :: c) split_low
      (room_child r) (X.carry Set.univ (opening e r) fun _ _ => trivial))).loc
        (v.1.val,v.2))).1 = z := q
    have done (z') (own : Owns (X.carry Set.univ (opening e r) fun _ _ => trivial)
        (fun k : (T.carry Set.univ (opening e r) fun _ _ => trivial).ι =>
          (⟨f k.val,trivial⟩ : (Set.univ : Set X.ι))) z')
        (at_ : ((invert B (1 :: c) split_high (room_child r) (invert A (0 :: c) split_low
          (room_child r) (X.carry Set.univ (opening e r) fun _ _ => trivial))).loc
            (v.1.val,v.2)).1 = z') : ∃ l : (Set.univ : Set _), v.1 = ⟨g' l.val,trivial⟩ := by
      obtain ⟨l,p⟩ := o₂ z' (o₁ z' own) (v.1.val,v.2) at_
      exact ⟨⟨l,trivial⟩,Subtype.ext p⟩
    rw [par_root] at q
    split at q
    · next s =>
      rcases s with s|s
      · exact done _ (own₀ false) s
      · exact done _ (own₀ true) s
    · next s =>
      refine done z (fun v p => ?_) q
      have p : (unpar c (X.loc (v.1.val,v.2))).1 = z := p
      by_cases w : (X.loc (v.1.val,v.2)).1 = c
      · obtain ⟨d,q',a,_⟩ := (X.leaf (v.1.val,v.2)).at_disj e w
        rw [a,unpar_at] at p
        rw [← q] at p
        exact (s (by cases d <;> simp_all)).elim
      · rw [unpar_off w] at p
        obtain ⟨l,a⟩ := oz _ p
        exact ⟨⟨l,trivial⟩,Subtype.ext a⟩
  | conj A B i j =>
    have avoid (b : Bool) (k : T.ι) : k ∈ T.avoids c (!b) ↔ f k ∈ X.avoids c (!b) :=
      forall_congr' fun s => by rw [h.loc (k,s)]
    have h' (b : Bool) := own_carry h (K:=X.avoids c (!b)) (J:=T.avoids c (!b))
      (g:=project_carry e b) (k:=fun u m => m u.2) (k':=fun u m => m u.2) (avoid b)
    have own (b : Bool) {z} (oz : Owns X f z) : Owns (X.project e b)
        (fun k : (T.project e b).ι => (⟨f k.val,(avoid b _).mp k.property⟩ : (X.project e b).ι))
          z := by
      intro v q
      have q : (strip c (X.loc (v.1.val,v.2))).1 = z := q
      rw [strip_root] at q
      obtain ⟨l,a⟩ := oz _ q
      exact ⟨⟨l,(avoid b _).mpr (a ▸ v.1.property)⟩,Subtype.ext a⟩
    obtain ⟨g,k,p⟩ := i (h' false) (update_self_eq A) (r.update A) (own false o)
    obtain ⟨g',k',p'⟩ := j (h' true) (update_self_eq B) (r.update B) (own true o)
    have here := p _ (own false o)
    have here' := p' _ (own true o)
    refine ⟨Sum.map g g',⟨k.inj.sumMap k'.inj,?_,?_,?_,fun _ => rfl⟩,?_⟩
    · rintro ⟨u|u,s⟩
      · exact congrArg (plant c c false) (k.loc (u,s))
      · exact congrArg (plant c c true) (k'.loc (u,s))
    · rintro ⟨u|u,s⟩ ⟨v|v,t⟩
      · exact k.adj (u,s) (v,t)
      · exact and_congr (iff_of_eq (congrArg (fun l : Loc => l.1 = c) (k.loc (u,s))))
          (iff_of_eq (congrArg (fun l : Loc => l.1 = c) (k'.loc (v,t))))
      · exact and_congr (iff_of_eq (congrArg (fun l : Loc => l.1 = c) (k.loc (v,t))))
          (iff_of_eq (congrArg (fun l : Loc => l.1 = c) (k'.loc (u,s))))
      · exact k'.adj (u,s) (v,t)
    · rintro ⟨u|u,s⟩ ⟨v|v,t⟩ a
      · obtain ⟨l,q⟩ := k.out (u,s) (v,t) a
        exact ⟨.inl l,congrArg Sum.inl q⟩
      · obtain ⟨l,q⟩ := here' (v,t) a.2
        exact ⟨.inr l,congrArg Sum.inr q⟩
      · obtain ⟨l,q⟩ := here (v,t) a.1
        exact ⟨.inl l,congrArg Sum.inl q⟩
      · obtain ⟨l,q⟩ := k'.out (u,s) (v,t) a
        exact ⟨.inr l,congrArg Sum.inr q⟩
    · rintro z oz ⟨v|v,t⟩ q
      · obtain ⟨l,a⟩ := p z (own false oz) (v,t) ((plant_same c false _).symm.trans q)
        exact ⟨.inl l,congrArg Sum.inl a⟩
      · obtain ⟨l,a⟩ := p' z (own true oz) (v,t) ((plant_same c true _).symm.trans q)
        exact ⟨.inr l,congrArg Sum.inr a⟩

end Same

/-- The hub of an island is an island of the hub. -/
lemma island_core {f : T.ι → X.ι} (h : Island T X f) : ∃ g, Island T.core X.core g := by
  have key (K : Set X.ι) (l : X.Lifts K) : T.Lifts (f ⁻¹' K) := by
    rintro ⟨k,s⟩ m y a
    have e : X.loc (f k,s) = T.loc (k,s) := h.loc (k,s)
    obtain ⟨⟨v,t⟩,n,b,c⟩ := l (u:=(f k,s)) m
      (y:=y) (by rw [e]; exact (raw_congr (h.form (k,s))).mpr a)
    obtain ⟨w,rfl⟩ := h.out (k,s) (v,t) b
    refine ⟨(w,t),n,(h.adj (k,s) (w,t)).mp b,fun r => c ?_⟩
    have e : X.loc (f w,t) = T.loc (w,t) := h.loc (w,t)
    change (raw Γ).Adj (X.loc (f w,t)) y
    rw [e]
    exact (raw_congr (h.form (w,t))).mpr r
  have up (k : T.ι) (m : k ∈ T.hub) : f k ∈ X.hub := by
    refine Lifts.sub_hub (K:=f '' T.hub) ?_ ⟨k,m,rfl⟩
    rintro ⟨_,s⟩ ⟨k,m,rfl⟩ y a
    have e : X.loc (f k,s) = T.loc (k,s) := h.loc (k,s)
    rw [e] at a
    obtain ⟨v,n,b,c⟩ := T.lifts_hub (u:=(k,s)) m ((raw_congr (h.form (k,s))).mp a)
    refine ⟨(f v.1,v.2),⟨v.1,n,rfl⟩,(h.adj (k,s) v).mpr b,fun r => c ?_⟩
    rw [h.loc] at r
    exact (raw_congr (h.form v)).mp r
  refine ⟨fun k => ⟨f k.val,up _ k.property⟩,
    fun _ _ e => Subtype.ext (h.inj (congrArg Subtype.val e)),fun u => h.loc (u.1.val,u.2),
    fun u v => h.adj (u.1.val,u.2) (v.1.val,v.2),fun u v a => ?_,
    fun u => h.form (u.1.val,u.2)⟩
  obtain ⟨l,q⟩ := h.out (u.1.val,u.2) (v.1.val,v.2) a
  exact ⟨⟨l,(key _ X.lifts_hub).sub_hub (show f l ∈ X.hub from q ▸ v.1.property)⟩,Subtype.ext q⟩

end PWS.LKStar.Mend
