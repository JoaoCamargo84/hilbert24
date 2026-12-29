import ProofsWithoutSyntax.LKStarG11CutClean

/-!
# Taking the hub before every step

For a clean cut every end of the hub stands for its own end of the first coupling, and edges
of the first coupling between ends of the hub are edges. This holds until no cut is left.
Then the links cover the first coupling, so there is only one result.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Perm (Addr ASeq)
open Image (Annals)
open Ports (flip)
open Linking

variable {Γ Δ Θ Ω : ASeq} {c d : Addr} {p q r : Path} {s t o : Bool} {A B : Formula}
  {S S' : State} {E : Linking Θ} {D : Set E.ι} {g : Token S.X.ι → Token E.ι}
  {seg : S.X.ι → Set E.ι}

/-- No link of E in the part M is a link in the part N or adjacent to one outside c. -/
def Severed (E : Linking Θ) (c : Addr) (seg : S.X.ι → Set E.ι) (M N : Set S.X.ι) : Prop :=
  ∀ k ∈ M, ∀ l ∈ N, ∀ x ∈ seg k, ∀ y ∈ seg l, x ≠ y ∧ ¬ Hangs E c x y

lemma Severed.symm {M N : Set S.X.ι} (h : Severed E c seg M N) : Severed E c seg N M :=
  fun k hk l hl x hx y hy => ⟨(h l hl k hk y hy x hx).1.symm,
    fun n => (h l hl k hk y hy x hx).2 (near_symm n)⟩

/-- Two parts of which one has no end below a part of the conjunction and the other has all
its ends there. -/
lemma zones_apart (C : Tidy E c A s D) (T : E.Trace c S.X S.cuts g seg) (G : Ground Θ S)
    (ok : S.Ok) (H : Shape c A S) (m : place c q ∈ S.cuts) {M N : Set S.X.ι}
    (hM : S.X.Aside (place c q) M) (hN : S.X.Aside (place c q) N)
    (no : ∀ u : Token S.X.ι, u.1 ∈ M → ∀ p', S.X.loc u ≠ (place c q,(!s) :: p'))
    (sep : ∀ u v : Token S.X.ι, u.1 ∈ M → v.1 ∈ N → ∀ p', S.X.loc u = (place c q,s :: p') →
      S.X.loc v ≠ (place c q,s :: p')) : Severed E c seg M N := by
  intro k hk l hl x hx y hy
  obtain ⟨p',h,u,hu,e⟩ := zone_inside C T G ok H m hM no k hk x hx
  have := zone_avoids C T G ok m hN (fun v hv => sep u v hu hv p' e) l hl y hy
  exact ⟨fun e => this (e ▸ h),fun n => this (h.near n)⟩

/-- What every state before a step satisfies. -/
def Charted (E : Linking Θ) (c : Addr) (S : State) : Prop := ∃ g seg,
  E.Trace c S.X S.cuts g seg ∧
    (∀ u v : Token S.X.ι, u.1 ∈ S.X.hub → v.1 ∈ S.X.hub → g u = g v → u = v) ∧
    ∀ u v : Token S.X.ι, u.1 ∈ S.X.hub → v.1 ∈ S.X.hub → (S.X.loc u).1 ∉ S.cuts →
      E.C.Adj (g u) (g v) → S.X.C.Adj u v

lemma Ground.step (G : Ground Θ S) (H : Shape c A S) (ok : S.Ok) (r : Step S S') :
    Ground Θ S' := by
  rcases r with ⟨d,m,r⟩|⟨a,b,_⟩
  · obtain ⟨q,B,hq,k,-⟩ := H d m
    have fr := ok.fresh m
    rcases r.kinds ok m k with ⟨o,h,-,-,e,B₀,B₁,g,-⟩|⟨t,h,-,-,e,g⟩
    · intro z n live
      have a : z ≠ d := by rintro rfl; exact live (by rw [g]; exact split_self)
      have b : z ≠ 0 :: d ∧ z ≠ 1 :: d :=
        ⟨fun i => n (by rw [e,i]; simp),fun i => n (by rw [e,i]; simp)⟩
      rw [g,split_off a b] at live ⊢
      exact G z (fun i => n (by rw [e]; simp [a,i])) live
    · intro z n live
      have a : z ≠ d := by rintro rfl; exact live (by rw [g]; simp)
      rw [g,Function.update_of_ne a] at live ⊢
      exact G z (fun i => n (by rw [e]; simp [a,i])) live
  · intro z n live
    rw [a] at live ⊢
    exact G z (by rwa [b] at n) live

/-! ## The compound step -/

section Compound

variable {h : S'.X.ι → S.X.ι × Option Bool}

/-- The links of the hub in one projection. -/
def Tract (S S' : State) (h : S'.X.ι → S.X.ι × Option Bool) (τ : Option Bool) : Set S.X.ι :=
  {k | ∃ l ∈ S'.X.hub, h l = (k,τ)}

lemma tract_aside (ok : S.Ok) (m : d ∈ S.cuts) (O : S.X.Opens S'.X d o h) {F G : Formula}
    (e : S'.Γ = split S.Γ d F G) (τ : Option Bool) : S.X.Aside d (Tract S S' h τ) := by
  rintro ⟨k,r⟩ ⟨l,hl,i⟩ n y a
  have at_ : ((h l).1,r) = (k,r) := by rw [i]
  have loc : S'.X.loc (l,r) = S.X.loc (k,r) := by
    rw [O.place_off (u:=(l,r)) (by change (S.X.loc ((h l).1,r)).1 ≠ d; rw [at_]; exact n)]
    exact congrArg S.X.loc at_
  have same (w : Token S.X.ι) (n : (S.X.loc w).1 ≠ d) :
      (raw S'.Γ).Adj (S.X.loc w) y ↔ (raw S.Γ).Adj (S.X.loc w) y :=
    raw_congr (by rw [e,split_off n ((ok.fresh m).off (S.X.leaf w).live)])
  obtain ⟨v,hv,b,f⟩ := S'.X.lifts_hub (u:=(l,r)) hl (y:=y) (by rw [loc]; exact (same _ n).mpr a)
  have off (b) : (S'.X.loc (l,r)).1 ≠ child d b := by
    rw [loc]
    have := (ok.fresh m).off (S.X.leaf (k,r)).live
    cases b
    · exact this.1
    · exact this.2
  obtain ⟨t,b'⟩ := (O.edge off).mp b
  have t : (h l).2 = (h v.1).2 := t
  rw [i] at t
  have b' : S.X.C.Adj ((h l).1,r) ((h v.1).1,v.2) := b'
  rw [at_] at b'
  have n' : (S.X.loc ((h v.1).1,v.2)).1 ≠ d := by rw [← (S.X.hom b').1]; exact n
  refine ⟨((h v.1).1,v.2),⟨v.1,hv,Prod.ext rfl t.symm⟩,b',?_⟩
  rw [O.place_off n',same _ n'] at f
  exact f

theorem Charted.opens (C : Tidy E c A s D) (G : Ground Θ S) (ok : S.Ok) (H : Shape c A S)
    (m : place c q ∈ S.cuts) (all : S.X.hub = Set.univ) (g₀ : Charted E c S)
    (O : S.X.Opens S'.X (place c q) (!s) h) {F F' : Formula}
    (e : S'.Γ = split S.Γ (place c q) F F') (cuts : S'.cuts =
      insert (0 :: place c q) (insert (1 :: place c q) (S.cuts.erase (place c q)))) :
    Charted E c S' := by
  obtain ⟨g,seg,T,inj,refl⟩ := g₀
  obtain ⟨T',K⟩ := T.opens O m ⟨q,rfl⟩ cuts
  have full (k) : k ∈ S.X.hub := all ▸ Set.mem_univ k
  have side := fun τ => tract_aside ok m O e τ
  have part {k τ} (i : k ∈ Tract S S' h τ) : S.X.table.Part (place c q) (!s) (k,τ) := by
    obtain ⟨l,_,i⟩ := i; rw [← i]; exact O.part l
  have some_ {b k r p'} (i : k ∈ Tract S S' h (some b))
      (a : S.X.loc (k,r) = (place c q,s :: p')) : ∃ x, p' = b :: x := by
    rcases O.deep (k,r) with n|⟨a',b',x,j⟩
    · exact (n.1 (congrArg Prod.fst a)).elim
    rw [a] at j
    obtain ⟨rfl,rfl⟩ := List.cons.inj (Prod.mk.inj j).2
    have := (part i r).2
    rw [Bool.not_not] at this
    by_cases k : b' = b
    · exact ⟨x,by rw [k]⟩
    · obtain rfl : b' = !b := by cases b' <;> cases b <;> simp_all
      exact (this (by change Below _ _ (S.X.loc (_,r)); rw [a]; exact ⟨rfl,x,rfl⟩)).elim
  have pure {b} : ∀ u : Token S.X.ι, u.1 ∈ Tract S S' h (some b) → ∀ p',
      S.X.loc u ≠ (place c q,(!s) :: p') := by
    intro u i p' a
    exact (part i u.2).1 (by change Below _ _ (S.X.loc u); rw [a]; exact ⟨rfl,p',rfl⟩)
  have apart {τ τ'} (n : τ ≠ τ') : Severed E c seg (Tract S S' h τ) (Tract S S' h τ') := by
    have key {b τ'} (n : some b ≠ τ') :
        Severed E c seg (Tract S S' h (some b)) (Tract S S' h τ') := by
      refine zones_apart C T G ok H m (side _) (side _) pure fun u v hu hv p' a a' => ?_
      obtain ⟨x,rfl⟩ := some_ (r:=u.2) hu a
      cases τ' with
      | none =>
        have := part hv v.2
        rw [Bool.not_not] at this
        exact this (by change Below _ _ (S.X.loc v); rw [a']; exact ⟨rfl,_,rfl⟩)
      | some b' =>
        obtain ⟨x',i⟩ := some_ (r:=v.2) hv a'
        exact n (congrArg some (List.cons.inj i).1)
    cases τ with
    | some b => exact key n
    | none =>
      cases τ' with
      | none => exact (n rfl).elim
      | some b => exact (key n.symm).symm
  have mem (u : Token S'.X.ι) (i : u.1 ∈ S'.X.hub) : (h u.1).1 ∈ Tract S S' h (h u.1).2 :=
    ⟨u.1,i,rfl⟩
  refine ⟨_,_,T',fun u v hu hv i => ?_,fun u v hu hv n a => ?_⟩
  · by_cases t : (h u.1).2 = (h v.1).2
    · have j := inj _ _ (full _) (full _) i
      obtain ⟨j,j'⟩ := Prod.mk.inj j
      exact Prod.ext (O.inj (Prod.ext j t)) j'
    · exact ((apart t _ (mem u hu) _ (mem v hv) _ (T.own ((h u.1).1,u.2)) _
        (T.own ((h v.1).1,v.2))).1
        (congrArg Prod.fst i)).elim
  · by_cases t : (h u.1).2 = (h v.1).2
    · refine (O.edge fun b k => n ?_).mpr ⟨t,refl _ _ (full _) (full _) (K.ctx u n).1 a⟩
      rw [k,cuts]; cases b <;> simp
    · exact ((apart t _ (mem u hu) _ (mem v hv) _ (T.own ((h u.1).1,u.2)) _
        (T.own ((h v.1).1,v.2))).2
        ⟨_,_,(T'.ctx u n).1,a⟩).elim

end Compound

/-! ## The literal step -/

section Literal

variable {h : S'.X.ι → S.X.ι ⊕ S.X.ι × S.X.ι}

/-- The old links on the sheet of the hosts and on the sheets of the copies. -/
def Layer (S S' : State) (d : Addr) (h : S'.X.ι → S.X.ι ⊕ S.X.ι × S.X.ι) (b : Bool) :
    Set S.X.ι :=
  {k | ∃ u : Token S'.X.ι, u.1 ∈ S'.X.hub ∧ (S.X.former d (h u.1) u.2).1 = k ∧
    (S.X.table.source d (h u.1,u.2)).isRight = b}

lemma sheet_same {κ : Type} [DecidableEq κ] {T : Table κ} {p q : Token κ ⊕ κ × Token κ}
    (h : T.sheet p q = true) : p.isRight = q.isRight := by
  rcases p with p|⟨a,p⟩ <;> rcases q with q|⟨b,q⟩ <;> first | rfl | cases h

lemma sheet_host {X : Linking Γ} {p q : Token X.ι ⊕ X.ι × Token X.ι} (i : p.isRight = false)
    (j : q.isRight = false) (a : X.C.Adj (old p) (old q)) : X.table.sheet p q = true := by
  rcases p with p|p
  · rcases q with q|q
    · exact decide_eq_true (p:=X.C.Adj p q) a
    · cases j
  · cases i

/-- On its sheet a new link has both old ends of the old link, except those at the cut. -/
lemma sheet_token (F : S.X.Fuses S'.X d t h) {k : S.X.ι} {b r : Bool}
    (i : k ∈ Layer S S' d h b) (n : (S.X.loc (k,r)).1 ≠ d) :
    ∃ u : Token S'.X.ι, u.1 ∈ S'.X.hub ∧ S.X.former d (h u.1) u.2 = (k,r) ∧
      (S.X.table.source d (h u.1,u.2)).isRight = b := by
  obtain ⟨⟨l,x⟩,hl,e,a⟩ := i
  have s := F.slot l
  revert s
  change (S.X.former d (h l) x).1 = k at e
  change (S.X.table.source d (h l,x)).isRight = b at a
  by_cases y : r = x
  · subst y
    exact fun _ => ⟨(l,r),hl,Prod.ext e (by
      change (S.X.former d (h l) r).2 = r
      generalize h l = w
      rcases w with k|⟨k,l⟩
      · rfl
      · by_cases e : (S.X.loc (l,r)).1 = d
        · unfold former; rw [former_at e]; rfl
        · unfold former; rw [former_off e]; rfl),a⟩
  generalize hw : h l = w at e a
  rcases w with k'|⟨k',l'⟩
  · obtain rfl : k' = k := e
    exact fun _ => ⟨(l,r),hl,by change S.X.former d (h l) r = _; rw [hw]; rfl,
      by change (S.X.table.source d (h l,r)).isRight = b; rw [hw]; exact a⟩
  · rintro ⟨a₀,a₁,a₂⟩
    by_cases z : (S.X.loc (l',x)).1 = d
    · unfold former at e
      rw [former_at z] at e a
      obtain rfl : k' = k := e
      obtain rfl : x = !t := (bool_split t x).resolve_left fun q => a₂ (q ▸ z)
      obtain rfl : r = t := by cases r <;> cases t <;> simp_all
      exact (n a₀).elim
    · unfold former at e
      rw [former_off z] at e a
      obtain rfl : l' = k := e
      refine ⟨(l,r),hl,?_,?_⟩
      · change S.X.former d (h l) r = _
        rw [hw]; unfold former; rw [former_off n]; rfl
      · change (S.X.table.source d (h l,r)).isRight = b
        rw [hw,former_off n]; exact a

lemma sheet_aside (F : S.X.Fuses S'.X d t h) (e : S'.Γ = Function.update S.Γ d none)
    (b : Bool) : S.X.Aside d (Layer S S' d h b) := by
  rintro ⟨k,r⟩ i n y a
  obtain ⟨u,hu,f,a₁⟩ := sheet_token F i n
  have loc : S'.X.loc u = S.X.loc (k,r) := by rw [F.loc,f]
  have same (w : Token S.X.ι) (n : (S.X.loc w).1 ≠ d) :
      (raw S'.Γ).Adj (S.X.loc w) y ↔ (raw S.Γ).Adj (S.X.loc w) y :=
    raw_congr (by rw [e,Function.update_of_ne n])
  obtain ⟨v,hv,b',z⟩ := S'.X.lifts_hub hu (y:=y) (by rw [loc]; exact (same _ n).mpr a)
  have b' := (F.adj u v).mp b'
  have old_ : S.X.C.Adj (S.X.former d (h u.1) u.2) (S.X.former d (h v.1) v.2) :=
    of_decide_eq_true (sheet_old b')
  rw [f] at old_
  refine ⟨_,⟨v,hv,rfl,(sheet_same b').symm.trans a₁⟩,old_,?_⟩
  rw [F.loc,same _ (F.off v.1 v.2)] at z
  exact z

theorem Charted.fuses (C : Tidy E c A s D) (G : Ground Θ S) (ok : S.Ok) (H : Shape c A S)
    (m : place c q ∈ S.cuts) (all : S.X.hub = Set.univ) (g₀ : Charted E c S)
    (F : S.X.Fuses S'.X (place c q) t h)
    (e : S'.Γ = Function.update S.Γ (place c q) none)
    (cuts : S'.cuts = S.cuts.erase (place c q)) : Charted E c S' := by
  obtain ⟨g,seg,T,inj,refl⟩ := g₀
  have full (k) : k ∈ S.X.hub := all ▸ Set.mem_univ k
  have inj (u v) : g u = g v → u = v := inj u v (full _) (full _)
  obtain ⟨T',K⟩ := T.fuses F m (ok_clear ok m)
  rw [← cuts] at T' K
  -- the ends at the cut
  have at_ {u : Token S.X.ι} {b} (i : S.X.loc u = (place c q,[b])) : E.loc (g u) = (c,b :: q) := by
    obtain ⟨q',s',p',i',j⟩ := T.cut u (by rw [i]; exact m)
    rw [i] at i'
    obtain ⟨x,y⟩ := Prod.mk.inj i'
    obtain ⟨rfl,rfl⟩ := List.cons.inj y
    obtain rfl := place_inj x
    simpa using j
  have single {u v : Token S.X.ι} (hu : (S.X.loc u).1 = place c q)
      (hv : (S.X.loc v).1 = place c q) (x : u.2 = v.2) : u = v := by
    obtain ⟨b,i,j⟩ := F.tone u v hu hv x
    exact inj _ _ (C.one rfl (at_ i) (at_ j))
  -- links on the copies
  have copies {l : Token S'.X.ι} (i : (S.X.table.source (place c q) (h l.1,l.2)).isRight = true) :
      ∃ k l', h l.1 = .inr (k,l') ∧ (S.X.loc (l',l.2)).1 ≠ place c q ∧
        S.X.former (place c q) (h l.1) l.2 = (l',l.2) := by
    revert i
    generalize h l.1 = w
    rcases w with k|⟨k,l'⟩
    · intro i; cases i
    · by_cases z : (S.X.loc (l',l.2)).1 = place c q
      · rw [former_at z]; intro i; cases i
      · intro _
        exact ⟨k,l',rfl,z,by unfold former; rw [former_off z]; rfl⟩
  have hosts {l : Token S'.X.ι} (i : (S.X.table.source (place c q) (h l.1,l.2)).isRight = false) :
      h l.1 = .inl (S.X.former (place c q) (h l.1) l.2).1 ∨ ∃ k l', h l.1 = .inr (k,l') ∧
        l.2 = !t ∧ (S.X.loc (l',!t)).1 = place c q ∧ (S.X.loc (k,t)).1 = place c q ∧
          S.X.former (place c q) (h l.1) l.2 = (k,!t) := by
    have s := F.slot l.1
    revert i s
    generalize h l.1 = w
    generalize l.2 = b
    rcases w with k|⟨k,l'⟩
    · exact fun _ _ => .inl rfl
    · by_cases z : (S.X.loc (l',b)).1 = place c q
      · rintro - ⟨a,-,a₂⟩
        obtain rfl : b = !t := (bool_split t b).resolve_left fun q => a₂ (q ▸ z)
        exact .inr ⟨k,l',rfl,rfl,z,a,by unfold former; rw [former_at z]; rfl⟩
      · rw [former_off z]; intro i; cases i
  -- the links on the host sheet have only host ends at the cut, those on the copies only
  -- guest ends
  have host_end {k r} (i : k ∈ Layer S S' (place c q) h false)
      (a : (S.X.loc (k,r)).1 = place c q) : r = t := by
    obtain ⟨u,_,f,j⟩ := i
    rcases hosts j with b|⟨k',l',b,_,_,b',f'⟩
    · have s := F.slot u.1
      rw [b,f] at s
      rcases bool_split t r with rfl|rfl
      · rfl
      · exact (s.2 a).elim
    · have s := F.slot u.1
      rw [b] at s
      rw [f'] at f
      obtain rfl : k' = k := f
      rcases bool_split t r with rfl|rfl
      · rfl
      · exact (s.2.1 a).elim
  have copy_end {k r} (i : k ∈ Layer S S' (place c q) h true)
      (a : (S.X.loc (k,r)).1 = place c q) : r = !t := by
    obtain ⟨u,_,f,j⟩ := i
    obtain ⟨k',l',b,_,f'⟩ := copies j
    have s := F.slot u.1
    rw [b] at s
    rw [f'] at f
    obtain rfl : l' = k := f
    exact (bool_split t r).resolve_left fun x => s.2.2 (x ▸ a)
  have apart : Severed E c seg (Layer S S' (place c q) h false) (Layer S S' (place c q) h true) := by
    have sf := sheet_aside (S:=S) F e false
    have st := sheet_aside (S:=S) F e true
    have meet {u v : Token S.X.ι} (hu : u.1 ∈ Layer S S' (place c q) h false)
        (hv : v.1 ∈ Layer S S' (place c q) h true) {p' p₁ : Path} {b b' : Bool}
        (i : S.X.loc u = (place c q,b :: p')) (j : S.X.loc v = (place c q,b' :: p₁)) :
        b' = !b := by
      have x := host_end (r:=u.2) hu (congrArg Prod.fst i)
      have y := copy_end (r:=v.2) hv (congrArg Prod.fst j)
      obtain ⟨z,k,l⟩ := F.side u v (congrArg Prod.fst i) (congrArg Prod.fst j)
        (by rw [x,y]; simp)
      rw [i] at k; rw [j] at l
      rw [(List.cons.inj (Prod.mk.inj k).2).1,(List.cons.inj (Prod.mk.inj l).2).1]
    -- one of the two sheets has no end on the other side
    by_cases w : ∀ u : Token S.X.ι, u.1 ∈ Layer S S' (place c q) h false → ∀ p',
        S.X.loc u ≠ (place c q,(!s) :: p')
    · refine zones_apart C T G ok H m sf st w fun u v hu hv p' i j => ?_
      have := meet hu hv i j
      cases s <;> cases this
    · push Not at w
      obtain ⟨u,hu,p',i⟩ := w
      refine (zones_apart C T G ok H m st sf (fun v hv p₁ j => ?_)
        fun u v hu hv p' i j => ?_).symm
      · have := meet hu hv i j
        cases s <;> cases this
      · have := meet hv hu j i
        cases s <;> cases this
  have mem {u : Token S'.X.ι} (i : u.1 ∈ S'.X.hub) {b}
      (a : (S.X.table.source (place c q) (h u.1,u.2)).isRight = b) :
      (S.X.former (place c q) (h u.1) u.2).1 ∈ Layer S S' (place c q) h b := ⟨u,i,rfl,a⟩
  -- two copies have the same host
  have same_host {u v : Token S'.X.ι} {k l k' l'} (i : h u.1 = .inr (k,l))
      (j : h v.1 = .inr (k',l')) : k = k' := by
    have a := F.slot u.1
    have b := F.slot v.1
    rw [i] at a; rw [j] at b
    exact congrArg Prod.fst (single (u:=(k,t)) (v:=(k',t)) a.1 b.1 rfl)
  have parts {u v : Token S'.X.ι} (hu : u.1 ∈ S'.X.hub) (hv : v.1 ∈ S'.X.hub)
      {x y : E.ι} (hx : (g (S.X.former (place c q) (h u.1) u.2)).1 = x)
      (hy : (g (S.X.former (place c q) (h v.1) v.2)).1 = y) (n : x = y ∨ Hangs E c x y) :
      (S.X.table.source (place c q) (h u.1,u.2)).isRight =
        (S.X.table.source (place c q) (h v.1,v.2)).isRight := by
    subst hx hy
    by_contra k
    cases i : (S.X.table.source (place c q) (h u.1,u.2)).isRight <;>
      cases j : (S.X.table.source (place c q) (h v.1,v.2)).isRight <;> rw [i,j] at k
    · exact k rfl
    · have := apart _ (mem hu i) _ (mem hv j) _ (T.own _) _ (T.own _)
      exact n.elim this.1 this.2
    · have := apart.symm _ (mem hu i) _ (mem hv j) _ (T.own _) _ (T.own _)
      exact n.elim this.1 this.2
    · exact k rfl
  refine ⟨_,_,T',fun u v hu hv i => ?_,fun u v hu hv n a => ?_⟩
  · have f := inj _ _ i
    have two : u.2 = v.2 := by
      have sign (w : Token S'.X.ι) : (S.X.former (place c q) (h w.1) w.2).2 = w.2 := by
        cases j : (S.X.table.source (place c q) (h w.1,w.2)).isRight
        · rcases hosts j with b|⟨k,l,_,x,_,_,b⟩
          · rw [b]; rfl
          · rw [b,x]
        · obtain ⟨_,_,_,_,b⟩ := copies j
          rw [b]
      rw [← sign u,← sign v,f]
    refine Prod.ext (F.inj ?_) two
    have eq := parts hu hv rfl rfl (.inl (congrArg Prod.fst i))
    cases j : (S.X.table.source (place c q) (h u.1,u.2)).isRight
    · rw [j] at eq
      have su := F.slot u.1
      have sv := F.slot v.1
      rcases hosts j with b|⟨k,l,b,_,z,z',b'⟩ <;>
        rcases hosts eq.symm with e|⟨k',l',e,_,y,y',e'⟩
      · rw [b,e,f]
      · rw [f,e'] at b
        rw [b] at su
        exact (su.1 y').elim
      · rw [← f,b'] at e
        rw [e] at sv
        exact (sv.1 z').elim
      · rw [b,e,same_host b e]
        exact congrArg (fun w => Sum.inr (k',w))
          (congrArg Prod.fst (single (u:=(l,!t)) (v:=(l',!t)) z y rfl))
    · rw [j] at eq
      obtain ⟨k,l,b,_,b'⟩ := copies j
      obtain ⟨k',l',e,_,e'⟩ := copies eq.symm
      rw [b',e'] at f
      rw [b,e,same_host b e,show l = l' from congrArg Prod.fst f]
  · have near : Hangs E c _ _ := ⟨_,_,(T'.ctx u n).1,a⟩
    have eq := parts hu hv rfl rfl (.inr near)
    have old_ := refl _ _ (full _) (full _) (K.ctx u n).1 a
    rw [F.adj]
    cases j : (S.X.table.source (place c q) (h u.1,u.2)).isRight
    · rw [j] at eq
      exact sheet_host j eq.symm old_
    · rw [j] at eq
      obtain ⟨k,l,b,z,b'⟩ := copies j
      obtain ⟨k',l',e,z',e'⟩ := copies eq.symm
      rw [b',e'] at old_
      rw [b,e,former_off z,former_off z',same_host b e]
      change (decide (k' = k') && decide _) = true
      rw [decide_eq_true rfl,Bool.true_and]
      exact decide_eq_true old_

end Literal

/-! ## The whole run -/

lemma Charted.collects (g₀ : Charted E c S) (r : Collects S S') : Charted E c S' := by
  obtain ⟨g,seg,T,inj,refl⟩ := g₀
  obtain ⟨e,f,fi,loc,adj⟩ := r.pulled
  have hub {k} (m : k ∈ S'.X.hub) : f k ∈ S.X.hub := by
    refine Lifts.sub_hub (K:=f '' S'.X.hub) ?_ ⟨k,m,rfl⟩
    rintro ⟨_,b⟩ ⟨k,m,rfl⟩ y a
    obtain ⟨v,hv,a',n⟩ := S'.X.lifts_hub (u:=(k,b)) m (y:=y)
      ((raw_congr (congrFun r.1 _)).mpr (by rw [loc]; exact a))
    refine ⟨(f v.1,v.2),⟨_,hv,rfl⟩,(adj _ _).mp a',?_⟩
    rw [raw_congr (congrFun r.1 _),loc] at n; exact n
  rw [Charted,e]
  refine ⟨_,_,(T.pull f loc fun u v => (adj u v).mp).1,fun u v hu hv i => ?_,
    fun u v hu hv n a => (adj u v).mpr (refl _ _ (hub hu) (hub hv) (by rwa [loc] at n) a)⟩
  obtain ⟨x,y⟩ := Prod.mk.inj (inj _ _ (hub hu) (hub hv) i)
  exact Prod.ext (fi x) y

theorem Charted.eager (C : Tidy E c A s D) (G : Ground Θ S) (ok : S.Ok) (H : Shape c A S)
    (g₀ : Charted E c S) (r : Eager S S') : Charted E c S' := by
  rcases r with r|⟨l,d,m,r⟩
  · exact g₀.collects r
  have all : S.X.hub = Set.univ := Set.eq_univ_iff_forall.mpr fun k => l.sub_hub (Set.mem_univ k)
  obtain ⟨q,B,rfl,k,hc,hs⟩ := H _ m
  rcases r.kinds ok m k with ⟨o,h,side,O,e,B₀,B₁,g,-⟩|⟨t,h,-,F,e,g⟩
  · have : o = !s := by
      -- the conjunction of the cut is on the side s
      obtain ⟨p,a,x⟩ := spot_exists B₀
      by_contra n
      cases side with
      | or B B' =>
        obtain rfl : s = false := by cases s <;> simp_all
        obtain ⟨p,a,x⟩ := spot_exists B.dual
        obtain ⟨r,b,y⟩ := spot_exists B'.dual
        exact C.free ((hc _ (false :: p) (true :: r)).mpr ⟨⟨_,x⟩,_,y⟩)
      | and B B' =>
        obtain rfl : s = true := by cases s <;> simp_all
        obtain ⟨p,a,x⟩ := spot_exists B
        obtain ⟨r,b,y⟩ := spot_exists B'
        exact C.free ((hc _ (false :: p) (true :: r)).mpr ⟨⟨_,x⟩,_,y⟩)
    subst this
    exact g₀.opens C G ok H m all O g e
  · exact g₀.fuses C G ok H m all F g e

lemma label_sign {ι κ : Type} {f : ι → ℕ} {f' : κ → ℕ} {u : Token ι} {v : Token κ}
    (h : Graph.litLabel f u = Graph.litLabel f' v) : u.2 = v.2 := by
  unfold Graph.litLabel at h
  revert h
  cases u.2 <;> cases v.2 <;> simp

lemma dual_spot {A : Formula} : ∀ {p : Path}, (∃ a, Spot A p a) → ∃ a, Spot A.dual p a := by
  induction A with
  | lit x s => rintro (_|⟨b,p⟩) ⟨a,h⟩ <;> first | exact ⟨_,rfl⟩ | exact h.elim
  | conj A B i j =>
    rintro (_|⟨_|_,p⟩) ⟨a,h⟩
    · exact h.elim
    · exact i ⟨a,h⟩
    · exact j ⟨a,h⟩
  | disj A B i j =>
    rintro (_|⟨_|_,p⟩) ⟨a,h⟩
    · exact h.elim
    · exact i ⟨a,h⟩
    · exact j ⟨a,h⟩

lemma spot_turn {a : Atom ℕ} (h : Spot (conj A A.dual) (s :: p) a) :
    ∃ a, Spot (conj A A.dual) ((!s) :: p) a := by
  cases s
  · exact dual_spot ⟨a,h⟩
  · have : ∃ a, Spot A.dual.dual p a := dual_spot (A:=A.dual) ⟨a,h⟩
    rwa [dual_dual] at this

/-- When no cut is left, the coupling is the followed one. -/
theorem Charted.final (C : Tidy E c A s D) (G : Ground Θ S) (g₀ : Charted E c S)
    (fin : S.cuts = ∅) (l : S.X.Lifts Set.univ) (n : Nonempty S.X.ι) {Z : Linking Ω}
    {ν : E.ι → ℕ} {j : Token E.ι → Token Z.ι} (J : Joined E c Z ν j)
    (same : ∀ z, S.Γ z ≠ none → Ω z = S.Γ z) : S.X.Iso Z := by
  obtain ⟨g,seg,T,inj,refl⟩ := g₀
  have all (k) : k ∈ S.X.hub := l.sub_hub (Set.mem_univ k)
  have no (z) : z ∉ S.cuts := by rw [fin]; exact Finset.notMem_empty z
  have inj : Function.Injective g := fun u v => inj u v (all _) (all _)
  let R : Set E.ι := {x | ∃ k, x ∈ seg k}
  have partner {x b s' p} (h : x ∈ R) (e : E.loc (x,b) = (c,s' :: p)) :
      ∃ y, E.loc y = (c,(!s') :: p) ∧ y.1 ∈ R := by
    obtain ⟨k,hx⟩ := h
    rcases T.ends k x hx b with ⟨r,i⟩|⟨s₁,p₁,i,-,y,f,hy⟩
    · exact ((T.ctx (k,r) (no _)).1 (by rw [i,e])).elim
    · rw [e] at i
      obtain ⟨rfl,rfl⟩ := List.cons.inj (Prod.mk.inj i).2
      exact ⟨y,f,k,hy⟩
  have aside {P : E.ι → Prop} (near : ∀ {k l}, Hangs E c k l → P k → P l) :
      E.Aside c {x | P x ∧ x ∈ R} := by
    have := zone_aside (M:=Set.univ) (P:=P) T G (fun u hu _ y a => l (u:=u) hu a) near
    intro u hu o y a
    obtain ⟨v,⟨hv,k,_,hk⟩,b⟩ := this u ⟨hu.1,hu.2.imp fun k h => ⟨trivial,h⟩⟩ o y a
    exact ⟨v,⟨hv,k,hk⟩,b⟩
  -- some link of the other input occurs
  have other : ∃ x, x ∉ D ∧ x ∈ R := by
    obtain ⟨k⟩ := n
    have own : (g (k,false)).1 ∈ R := ⟨k,T.own (k,false)⟩
    by_cases i : (g (k,false)).1 ∈ D
    · obtain ⟨p,h⟩ := C.hits i
      by_contra none
      push Not at none
      refine C.no_part (T:={x | Hits E c s p x ∧ x ∈ R}) (fun x h => C.hits_side h.1) ⟨_,h,own⟩
        (aside fun n h => h.near n) ?_
      rintro u p₁ e ⟨-,h⟩
      obtain ⟨y,f,hy⟩ := partner (b:=u.2) h e
      exact none _ (C.outside f) hy
    · exact ⟨_,i,own⟩
  have second : Dᶜ ⊆ R := fun x h => (C.high {x | x ∉ D ∧ x ∈ R} (fun x h => h.1) other
    (aside fun n h i => h ((C.side n).mpr i)) h).2
  have ports (u p) (e : E.loc u = (c,s :: p)) : u.1 ∈ R := by
    obtain ⟨x,h,a⟩ := (E.leaf u).at_root C.root (congrArg Prod.fst e)
    rw [e] at h
    obtain rfl := (Prod.mk.inj h).2
    obtain ⟨a',b⟩ := spot_turn a
    obtain ⟨y,f⟩ := C.all b
    obtain ⟨z,i,hz⟩ := partner (b:=y.2) (second (C.outside f)) f
    rw [Bool.not_not] at i
    rwa [C.one rfl e i]
  have first : D ⊆ R := by
    by_contra n
    obtain ⟨u,p,e⟩ := C.exists_port s
    exact n fun x h => (C.low {x | x ∈ D ∧ x ∈ R} (fun x h => h.1)
      ⟨u.1,C.inside e,ports u p e⟩ (aside fun n => (C.side n).mp)
        (.inl fun u p e => ⟨C.inside e,ports u p e⟩) h).2
  have every (x) : x ∈ R := by
    by_cases h : x ∈ D
    · exact first h
    · exact second h
  have lift (x : Token E.ι) (o : (E.loc x).1 ≠ c) : ∃ w, g w = x := by
    obtain ⟨k,h⟩ := every x.1
    rcases T.ends k x.1 h x.2 with ⟨r,e⟩|⟨_,_,e,_⟩
    · exact ⟨(k,r),e⟩
    · exact (o (congrArg Prod.fst e)).elim
  have out (w) : (E.loc (g w)).1 ≠ c := (T.ctx w (no _)).1
  have locj (w) : Z.loc (j (g w)) = S.X.loc w := by rw [J.loc _ (out w),(T.ctx w (no _)).2]
  let f (k : S.X.ι) := (j (g (k,false))).1
  have form (w : Token S.X.ι) : j (g w) = (f w.1,w.2) := by
    refine Prod.ext ?_ ?_
    · exact (J.link _ _ (out w) (out (w.1,false))).mpr
        (T.same ν (fun _ _ _ _ a b => J.meet a b) w.1 _ (T.own w) _ (T.own (w.1,false)))
    · change (j (g w)).2 = w.2
      have a := Z.leaf (j (g w))
      rw [locj] at a
      have b : Leaf Ω (S.X.loc w) (Graph.litLabel S.X.name w) := by
        obtain ⟨F,i,t⟩ := S.X.leaf w
        exact ⟨F,by rw [same _ (by rw [i]; simp),i],t⟩
      exact label_sign (leaf_unique a b)
  have bij : Function.Bijective f := by
    constructor
    · intro k l e
      have : j (g (k,false)) = j (g (l,false)) := by rw [form,form]; exact Prod.ext e rfl
      exact congrArg Prod.fst (inj (J.inj _ _ (out _) (out _) this))
    · intro z
      obtain ⟨u,o,e⟩ := J.all (z,false)
      obtain ⟨w,rfl⟩ := lift u o
      rw [form] at e
      exact ⟨w.1,congrArg Prod.fst e⟩
  refine ⟨Equiv.ofBijective f bij,fun u v => ?_,fun u => ?_⟩
  · change _ ↔ Z.C.Adj (f u.1,u.2) (f v.1,v.2)
    rw [← form,← form,J.adj _ _ (out u) (out v)]
    exact ⟨T.adj u v (no _),refl u v (all _) (all _) (no _)⟩
  · change Z.loc (f u.1,u.2) = _
    rw [← form]; exact locj u

end PWS.LKStar.Hughes
