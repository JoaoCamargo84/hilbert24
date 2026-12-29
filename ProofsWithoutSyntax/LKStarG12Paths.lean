import ProofsWithoutSyntax.LKStarG12Balance

/-!
# Alternating paths and parts that lift

`two_ends` follows links and matching edges from an end without a partner to the only other one.
`Parted.closed` uses it for a proof without Mix whose links fall into parts: if every part lifts
outside the cut c, and ends of different parts are joined at c, then no other edge joins two
parts.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Mass

open PWS.LKStar.Formula
open Image (Annals ClosedIn Together Join Test block blocks hit down localJoins row JoinOK Covers
  joins hit_down)
open Perm (Addr ASeq)
open Hughes hiding Joined
open Hughes.Linking

/-- An end without a partner leads along links τ and partners ρ to exactly one other. -/
lemma two_ends {α : Type} (τ : α → α) (n : ℕ) : ∀ (U : Finset α) (ρ : α → α), U.card = n →
    (∀ x ∈ U, τ x ∈ U ∧ τ (τ x) = x ∧ τ x ≠ x) → (∀ x ∈ U, ρ x ∈ U ∧ ρ (ρ x) = x) →
    ∀ x ∈ U, ρ x = x → ∃ (y : α) (C : Finset α), y ≠ x ∧ ρ y = y ∧ x ∈ C ∧ y ∈ C ∧ C ⊆ U ∧
      (∀ z ∈ C, τ z ∈ C) ∧ (∀ z ∈ C, ρ z ∈ C) ∧ ∀ z ∈ C, ρ z = z → z = x ∨ z = y := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro U ρ card hτ hρ x hx fx
  obtain ⟨hy,tt,ne⟩ := hτ x hx
  by_cases fy : ρ (τ x) = τ x
  · refine ⟨τ x,{x,τ x},ne,fy,by simp,by simp,?_,?_,?_,?_⟩
    · intro z m
      rcases Finset.mem_insert.mp m with rfl|m
      · exact hx
      · rw [Finset.mem_singleton.mp m]; exact hy
    · intro z m
      rcases Finset.mem_insert.mp m with rfl|m
      · simp
      · rw [Finset.mem_singleton.mp m,tt]; simp
    · intro z m
      rcases Finset.mem_insert.mp m with rfl|m
      · rw [fx]; simp
      · rw [Finset.mem_singleton.mp m,fy]; simp
    · intro z m _
      simpa using m
  -- the partner z of the other end of the link takes the place of x
  obtain ⟨hz,back⟩ := hρ _ hy
  set z := ρ (τ x) with ez
  have zx : z ≠ x := by
    intro e
    rw [e,fx] at back
    exact ne back.symm
  let V := (U.erase x).erase (τ x)
  have inV {w} : w ∈ V ↔ w ≠ τ x ∧ w ≠ x ∧ w ∈ U := by simp [V]
  have zV : z ∈ V := inV.mpr ⟨fy,zx,hz⟩
  have less : V.card < n := by
    rw [← card]
    exact Finset.card_lt_card ⟨fun w m => (inV.mp m).2.2,fun h => (inV.mp (h hx)).2.1 rfl⟩
  let σ : α → α := Function.update ρ z z
  have σz : σ z = z := Function.update_self ..
  have σo {w} (n : w ≠ z) : σ w = ρ w := Function.update_of_ne n ..
  obtain ⟨y,C,yz,fy',zC,yC,sub,cτ,cρ,only⟩ := ih _ less V σ rfl (by
    intro w m
    obtain ⟨a,b,m⟩ := inV.mp m
    obtain ⟨p,q,r⟩ := hτ w m
    refine ⟨inV.mpr ⟨fun e => b ?_,fun e => a ?_,p⟩,q,r⟩
    · rw [← q,e,tt]
    · rw [← q,e]) (by
    intro w m
    by_cases e : w = z
    · rw [e,σz,σz]; exact ⟨zV,rfl⟩
    · obtain ⟨a,b,m⟩ := inV.mp m
      obtain ⟨p,q⟩ := hρ w m
      have ρz : ρ w ≠ z := fun f => a (by rw [← q,f,back])
      rw [σo e,σo ρz]
      refine ⟨inV.mpr ⟨fun f => e (by rw [← q,f]),fun f => b (by rw [← q,f,fx]),p⟩,q⟩) z zV σz
  have ry : ρ y = y := by rw [← σo yz]; exact fy'
  obtain ⟨y1,y2,y3⟩ := inV.mp (sub yC)
  refine ⟨y,insert x (insert (τ x) C),y2,ry,by simp,by simp [yC],?_,?_,?_,?_⟩
  · intro w m
    rcases Finset.mem_insert.mp m with rfl|m
    · exact hx
    rcases Finset.mem_insert.mp m with rfl|m
    · exact hy
    · exact (inV.mp (sub m)).2.2
  · intro w m
    rcases Finset.mem_insert.mp m with rfl|m
    · simp
    rcases Finset.mem_insert.mp m with rfl|m
    · rw [tt]; simp
    · simp [cτ w m]
  · intro w m
    rcases Finset.mem_insert.mp m with rfl|m
    · rw [fx]; simp
    rcases Finset.mem_insert.mp m with rfl|m
    · rw [← ez]; simp [zC]
    · by_cases e : w = z
      · rw [e,back]; simp
      · rw [← σo e]; simp [cρ w m]
  · intro w m f
    rcases Finset.mem_insert.mp m with rfl|m
    · exact .inl rfl
    rcases Finset.mem_insert.mp m with rfl|m
    · exact (fy f).elim
    · have e : w ≠ z := by
        rintro rfl
        exact (inV.mp (sub m)).1 (f.symm.trans back)
      rcases only w m ((σo e).trans f) with h|h
      · exact (e h).elim
      · exact .inr h

variable {ι : Type} {C : SimpleGraph (Token ι)}

/-- No nonempty set of links has a perfect matching of its ends that is induced. -/
lemma nice_iff : IsNice C (wireColour ι) ↔ ∀ U : Set (Token ι), U.Nonempty →
    (∀ u ∈ U, Ports.flip u ∈ U) → ¬ ∀ u ∈ U, ∃! v, v ∈ U ∧ C.Adj u v := by
  have size (u : Token ι) : (colourClass (wireColour ι) u).ncard = 2 := by
    rw [wire_class,Set.ncard_pair (by simp)]
  constructor
  · intro h U n f m
    refine h.2 U (fun u a => ⟨size u,fun v e => ?_⟩) ⟨n,m⟩
    have e : u.1 = v.1 := e
    by_cases d : u.2 = v.2
    · rwa [← show u = v from Prod.ext e d]
    · have : Ports.flip u = v := Prod.ext e (by cases a : u.2 <;> cases b : v.2 <;> simp_all [Ports.flip])
      exact this ▸ f u a
  · intro h
    exact ⟨fun u => (size u).le,fun U a m => h U m.1 (fun u b => (a u b).2 (show u.1 = u.1 from rfl)) m.2⟩

/-! ## Parts of the links -/

variable {Γ : ASeq} {X : Linking Γ} {c : Addr} {π : Type} {κ : X.ι → π}

/-- The parts κ lift outside the cut c, and ends of different parts are joined at c. -/
structure Parted (X : Linking Γ) (c : Addr) (κ : X.ι → π) : Prop where
  lift : ∀ u y, (X.loc u).1 ≠ c → (raw Γ).Adj (X.loc u) y →
    ∃ v, κ v.1 = κ u.1 ∧ X.C.Adj u v ∧ ¬ (raw Γ).Adj (X.loc v) y
  join : ∀ u v, (X.loc u).1 = c → (X.loc v).1 = c → κ u.1 ≠ κ v.1 → X.C.Adj u v

namespace Parted

variable (h : Parted X c κ)

/-- The edges inside the parts and at c. -/
def graph (X : Linking Γ) (c : Addr) (κ : X.ι → π) : SimpleGraph (Token X.ι) where
  Adj u v := X.C.Adj u v ∧ (κ u.1 = κ v.1 ∨ (X.loc u).1 = c)
  symm := ⟨fun _ _ ⟨a,b⟩ => ⟨a.symm,b.imp Eq.symm fun e => (X.hom a).1.symm.trans e⟩⟩
  loopless := ⟨fun _ a => X.C.irrefl a.1⟩

include h in
lemma nice : IsNice (graph X c κ) (wireColour X.ι) := by
  rw [nice_iff]
  intro U ne fl m
  have old := nice_iff.mp X.nice
  choose! p hp using fun u (hu : u ∈ U) => (m u hu).exists
  have uniq {u v} (hu : u ∈ U) (hv : v ∈ U) (e : (graph X c κ).Adj u v) : v = p u :=
    (m u hu).unique ⟨hv,e⟩ (hp u hu)
  by_cases x : ∃ u ∈ U, κ u.1 ≠ κ (p u).1
  · obtain ⟨u,hu,d⟩ := x
    obtain ⟨pu,e⟩ := hp u hu
    have uc : (X.loc u).1 = c := e.2.resolve_left d
    have vc : (X.loc (p u)).1 = c := (X.hom e.1).1.symm.trans uc
    let V : Finset (Token X.ι) := Finset.univ.filter fun v => v ∈ U ∧ κ v.1 = κ u.1
    have inV {v} : v ∈ V ↔ v ∈ U ∧ κ v.1 = κ u.1 := by simp [V]
    let ρ (v : Token X.ι) := if (X.loc v).1 = c then v else p v
    obtain ⟨y,D,yu,fy,_,yD,sub,_⟩ := two_ends Ports.flip _ V ρ rfl (by
      intro v a
      obtain ⟨a,b⟩ := inV.mp a
      exact ⟨inV.mpr ⟨fl v a,b⟩,Ports.flip_flip v,Ports.flip_ne v⟩) (by
      intro v a
      by_cases w : (X.loc v).1 = c
      · have : ρ v = v := ite_eq_left w
        rw [this,this]; exact ⟨a,rfl⟩
      · have s : ρ v = p v := ite_eq_right w
        obtain ⟨a,b⟩ := inV.mp a
        obtain ⟨pv,f⟩ := hp v a
        have w' : (X.loc (p v)).1 ≠ c := (X.hom f.1).1 ▸ w
        have s' : ρ (p v) = p (p v) := ite_eq_right w'
        rw [s,s']
        exact ⟨inV.mpr ⟨pv,(f.2.resolve_right w).symm.trans b⟩,(uniq pv a f.symm).symm⟩)
      u (inV.mpr ⟨hu,rfl⟩) (ite_eq_left uc)
    obtain ⟨a,b⟩ := inV.mp (sub yD)
    have yc : (X.loc y).1 = c := by
      by_contra w
      have s : ρ y = p y := ite_eq_right w
      have := (hp y a).2.1.ne
      rw [← s,fy] at this
      exact this rfl
    -- both u and y are partners of p u
    have k := h.join (p u) y vc yc (fun f => d ((f.trans b).symm))
    have e₁ := uniq pu a ⟨k,.inr vc⟩
    have e₂ := uniq pu hu e.symm
    exact yu (e₁.trans e₂.symm)
  · push Not at x
    obtain ⟨u,hu⟩ := ne
    refine old {v | v ∈ U ∧ κ v.1 = κ u.1} ⟨u,hu,rfl⟩ (fun v a => ⟨fl v a.1,a.2⟩) ?_
    rintro v ⟨a,b⟩
    obtain ⟨pv,e⟩ := hp v a
    refine ⟨p v,⟨⟨pv,(x v a).symm.trans b⟩,e.1⟩,?_⟩
    rintro w ⟨⟨q,r⟩,f⟩
    exact uniq a q ⟨f,.inl (b.trans r.symm)⟩

/-- X with the edges between different parts deleted, except at c. -/
def cut (h : Parted X c κ) : Linking Γ where
  ι := X.ι
  C := graph X c κ
  loc := X.loc
  name := X.name
  leaf := X.leaf
  hom := fun e => X.hom e.1
  p4 := by
    rintro a b d e ⟨⟨h₁,k₁⟩,⟨h₂,k₂⟩,⟨h₃,k₃⟩,n₁,n₂,n₃⟩
    have r₁ := (X.hom h₁).1
    have r₂ := (X.hom h₂).1
    refine X.p4 a b d e ⟨h₁,h₂,h₃,fun k => n₁ ⟨k,?_⟩,fun k => n₂ ⟨k,?_⟩,fun k => n₃ ⟨k,?_⟩⟩
    all_goals
      by_cases w : (X.loc a).1 = c
      · first | exact .inr w | exact .inr (r₁.symm.trans w)
      · have w₂ : (X.loc b).1 ≠ c := r₁ ▸ w
        have w₃ : (X.loc d).1 ≠ c := r₂ ▸ w₂
        have k₁ := k₁.resolve_right w
        have k₂ := k₂.resolve_right w₂
        have k₃ := k₃.resolve_right w₃
        first
        | exact .inl (k₁.trans k₂)
        | exact .inl (k₂.trans k₃)
        | exact .inl (k₁.trans (k₂.trans k₃))
  col := fun _ _ e k => X.col e k.1
  nice := h.nice

lemma cut_lifts (l : X.Lifts Set.univ) : h.cut.Lifts Set.univ := by
  intro u _ y r
  by_cases w : (X.loc u).1 = c
  · obtain ⟨v,_,e,n⟩ := l (Set.mem_univ u.1) r
    exact ⟨v,Set.mem_univ _,⟨e,.inr w⟩,n⟩
  · obtain ⟨v,k,e,n⟩ := h.lift u y w r
    exact ⟨v,Set.mem_univ _,⟨e,.inl k.symm⟩,n⟩

/-- Outside c the components stay in one part. -/
lemma inside {z : Addr} (n : z ≠ c) {u v : Token X.ι}
    (t : Together (graph X c κ) (hit (ends X z)) u v) : κ u.1 = κ v.1 := by
  refine t {w | κ u.1 = κ w.1} (fun x y hx _ e k => ?_) rfl
  exact k.trans (e.2.resolve_right (by rw [hit_ends.mp hx]; exact n))

lemma cut_fits (l : X.Lifts Set.univ) (t : Fits X) : Fits h.cut := by
  intro z A r
  have cross {l m : Loc} (e : l.1 = z) : (raw Γ).Adj l m ↔ l.1 = m.1 ∧ Cross A l.2 m.2 :=
    raw_at (e ▸ r)
  refine test_sub (G:=X.C) (H:=graph X c κ) (P:=ends X z) (fun e => e.1) (fun {u p} m => ?_)
    (fun {u v p q} e m n => ?_) (fun {u v} m s e => ?_) (fun {u p q} m k => ?_) (t z A r)
  · obtain ⟨q,e,s⟩ := (X.leaf u).at_root r (congrArg Prod.fst m)
    cases m.symm.trans e
    exact ⟨_,s⟩
  · have := (cross (congrArg Prod.fst m)).mp (X.hom e.1)
    rw [show X.loc u = (z,p) from m,show X.loc v = (z,q) from n] at this
    exact this.2
  · by_cases w : z = c
    · exact ⟨e,.inr ((hit_ends.mp m).trans w)⟩
    · exact ⟨e,.inl (inside w s)⟩
  · have m : X.loc u = (z,p) := m
    obtain ⟨v,_,e,n⟩ := h.cut_lifts l (Set.mem_univ u.1) (y:=(z,q)) (by
      change (raw Γ).Adj (X.loc u) _
      rw [m]; exact (cross (l:=(z,p)) rfl).mpr ⟨rfl,k⟩)
    have rt : (X.loc v).1 = z := (X.hom e.1).1.symm.trans (congrArg Prod.fst m)
    exact ⟨v,(X.loc v).2,Prod.ext rt rfl,e,fun k => n ((cross rt).mpr ⟨rt,k⟩)⟩

include h in
/-- In a proof without Mix no edge outside c joins two parts. -/
theorem closed (n : Nonempty X.ι) (l : X.Lifts Set.univ) (t : Fits X) (cov : Meets X)
    {s : Finset Addr} (hs : ∀ v, (X.loc v).1 ∈ s)
    (size : Fintype.card X.ι = 1 + ∑ z ∈ s, part X z) {u v : Token X.ι} (e : X.C.Adj u v)
    (w : (X.loc u).1 ≠ c) : κ u.1 = κ v.1 := by
  obtain ⟨k,b,_⟩ := balance (X:=h.cut) n (h.cut_lifts l) (h.cut_fits l t) cov hs
  have b : Fintype.card X.ι = 1 + ∑ z ∈ s, part h.cut z + k := b
  have key (z : Addr) : part X z ≤ part h.cut z ∧ (part X z = part h.cut z →
      ∀ {u v}, (X.loc u).1 = z → X.C.Adj u v → Together (graph X c κ) (hit (ends X z)) u v) := by
    cases r : Γ z with
    | none =>
      refine ⟨by rw [part_none r]; exact Nat.zero_le _,fun _ u v m _ => ?_⟩
      exact ((X.leaf u).live (m ▸ r)).elim
    | some A =>
      rw [part_some r,part_some r]
      obtain ⟨a,a'⟩ := mass_le (G:=X.C) (H:=graph X c κ) (A:=A) (P:=ends X z) fun e => e.1
      refine ⟨a,fun eq u v m e => ?_⟩
      have m' : (X.loc v).1 = z := (X.hom e).1.symm.trans m
      exact a' eq (Prod.ext m rfl : X.loc u = (z,(X.loc u).2))
        (Prod.ext m' rfl : X.loc v = (z,(X.loc v).2)) ((raw_at (m ▸ r)).mp (X.hom e)).2 e
  have le : ∑ z ∈ s, part X z ≤ ∑ z ∈ s, part h.cut z := Finset.sum_le_sum fun z _ => (key z).1
  have eq : ∑ z ∈ s, part X z = ∑ z ∈ s, part h.cut z := by omega
  have same := (Finset.sum_eq_sum_iff_of_le fun z _ => (key z).1).mp eq _ (hs u)
  exact inside w ((key _).2 same rfl e)

end Parted

end PWS.LKStar.G12.Mass
