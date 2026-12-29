import ProofsWithoutSyntax.LKStarG11CutTrace
import ProofsWithoutSyntax.LKStarHughesEvery

/-!
# A condition that every common result needs

A port has a loop if two adjacent ends at the port belong to links that hang together by
edges outside the port. If a result of Hughes's procedure is the result of G8b for single
copies, then no port has a loop, whenever garbage is collected. The compound step puts the
two ends in different projections, and no later step joins them again.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Perm (Addr ASeq)
open Image (Annals)
open Ports (flip)
open Graph (litLabel)
open Linking

variable {Γ Δ Θ Ω : ASeq} {c d : Addr} {p q r : Path} {s t o : Bool} {A B : Formula}
  {S S' : State} {E : Linking Θ}

/-! ## The formulas at the pending cuts -/

/-- Every pending cut belongs to a part of the cut formula. -/
def Shape (c : Addr) (A : Formula) (S : State) : Prop := ∀ d ∈ S.cuts, ∃ q B, d = place c q ∧
  S.Γ d = some (conj B B.dual) ∧ (∀ s p r, Cross (conj A A.dual) (s :: (q ++ p))
    (s :: (q ++ r)) ↔ Cross (conj B B.dual) (s :: p) (s :: r)) ∧
      ∀ s p a, Spot (conj A A.dual) (s :: (q ++ p)) a ↔ Spot (conj B B.dual) (s :: p) a

/-- The two kinds of cuts and what a step does to them. -/
theorem Cut.kinds (r : Cut S d S') (ok : S.Ok) (m : d ∈ S.cuts)
    (k : S.Γ d = some (conj B B.dual)) :
    (∃ o h, Side B o ∧ S.X.Opens S'.X d o h ∧
      S'.cuts = insert (0 :: d) (insert (1 :: d) (S.cuts.erase d)) ∧ ∃ B₀ B₁,
        S'.Γ = split S.Γ d (conj B₀ B₀.dual) (conj B₁ B₁.dual) ∧
          (∀ b s p r, Cross (conj B B.dual) (s :: b :: p) (s :: b :: r) ↔
            Cross (conj (cond b B₁ B₀) (cond b B₁ B₀).dual) (s :: p) (s :: r)) ∧
          ∀ b s p a, Spot (conj B B.dual) (s :: b :: p) a ↔
            Spot (conj (cond b B₁ B₀) (cond b B₁ B₀).dual) (s :: p) a) ∨
    ∃ t h, (∃ x s, B = lit x s) ∧ S.X.Fuses S'.X d t h ∧ S'.cuts = S.cuts.erase d ∧
      S'.Γ = Function.update S.Γ d none := by
  have deep (two : ∀ p a, Spot (conj B B.dual) p a → ∃ u v r, p = u :: v :: r) (u) :
      Deep d (S.X.loc u) := deep_leaf (ok.fresh m) k two (S.X.leaf u)
  cases B with
  | lit x s =>
    obtain ⟨a,b,side,h⟩ := r.shows_literal S.X.table_shows k
    obtain ⟨h,F⟩ := fuses_of k (h (ψ:=Subtype.val) Subtype.val_injective
      fun q => ⟨fun p => ⟨⟨q,p⟩,rfl⟩,fun ⟨w,e⟩ => e ▸ w.property⟩)
    exact .inr ⟨_,h,⟨x,s,rfl⟩,F,b,a⟩
  | disj B C =>
    obtain ⟨a,b,h⟩ := r.shows_or S.X.table_shows k (ψ:=Subtype.val) Subtype.val_injective
      fun q => ⟨fun p => ⟨⟨q,p⟩,rfl⟩,fun ⟨w,e⟩ => e ▸ w.property⟩
    obtain ⟨h,O⟩ := opens_of h (deep fun p a t => by
      obtain ⟨u,q,rfl,t⟩ := spot_conj.mp t
      cases u
      · obtain ⟨v,r,rfl,_⟩ := (spot_disj (A:=B) (B:=C)).mp t; exact ⟨_,_,_,rfl⟩
      · obtain ⟨v,r,rfl,_⟩ := (spot_conj (A:=B.dual) (B:=C.dual)).mp t; exact ⟨_,_,_,rfl⟩)
    exact .inl ⟨_,h,.or B C,O,b,B,C,a,fun b s p r => by cases b <;> cases s <;> exact Iff.rfl,
      fun b s p r => by cases b <;> cases s <;> exact Iff.rfl⟩
  | conj B C =>
    obtain ⟨a,b,h⟩ := r.shows_and S.X.table_shows k (ψ:=Subtype.val) Subtype.val_injective
      fun q => ⟨fun p => ⟨⟨q,p⟩,rfl⟩,fun ⟨w,e⟩ => e ▸ w.property⟩
    obtain ⟨h,O⟩ := opens_of h (deep fun p a t => by
      obtain ⟨u,q,rfl,t⟩ := spot_conj.mp t
      cases u
      · obtain ⟨v,r,rfl,_⟩ := (spot_conj (A:=B) (B:=C)).mp t; exact ⟨_,_,_,rfl⟩
      · obtain ⟨v,r,rfl,_⟩ := (spot_disj (A:=B.dual) (B:=C.dual)).mp t; exact ⟨_,_,_,rfl⟩)
    exact .inl ⟨_,h,.and B C,O,b,B,C,a,fun b s p r => by cases b <;> cases s <;> exact Iff.rfl,
      fun b s p r => by cases b <;> cases s <;> exact Iff.rfl⟩

lemma ok_clear (ok : S.Ok) (m : d ∈ S.cuts) : ∀ z ∈ S.cuts, z <:+ d → d = z :=
  fun z n e => ok.clear z n d (ok.live m) e

theorem Shape.cut (H : Shape c A S) (ok : S.Ok) (r : Cut S d S') (m : d ∈ S.cuts) :
    Shape c A S' := by
  obtain ⟨q,B,hq,k,hc,hs⟩ := H d m
  have fr := ok.fresh m
  rcases r.kinds ok m k with ⟨o,h,-,-,e,B₀,B₁,g,hb,ht⟩|⟨t,h,-,-,e,g⟩
  · intro z n
    rw [e,Finset.mem_insert,Finset.mem_insert] at n
    have new (b : Bool) : ∃ q' B', child d b = place c q' ∧ S'.Γ (child d b) =
        some (conj B' B'.dual) ∧ (∀ s p r, Cross (conj A A.dual) (s :: (q' ++ p))
          (s :: (q' ++ r)) ↔ Cross (conj B' B'.dual) (s :: p) (s :: r)) ∧
          ∀ s p a, Spot (conj A A.dual) (s :: (q' ++ p)) a ↔
            Spot (conj B' B'.dual) (s :: p) a := by
      refine ⟨q ++ [b],cond b B₁ B₀,by rw [place_snoc,hq],?_,fun s p r => ?_,fun s p a => ?_⟩
      · rw [g]; cases b
        · exact split_low
        · exact split_high
      · rw [← hb,← hc]; simp
      · rw [← ht,← hs]; simp
    rcases n with rfl|rfl|n
    · exact new false
    · exact new true
    · obtain ⟨a,n⟩ := Finset.mem_erase.mp n
      obtain ⟨q',B',i,j,l⟩ := H z n
      exact ⟨q',B',i,by rw [g,split_off a (fr.off (ok.live n))]; exact j,l⟩
  · intro z n
    rw [e] at n
    obtain ⟨a,n⟩ := Finset.mem_erase.mp n
    obtain ⟨q',B',i,j,l⟩ := H z n
    exact ⟨q',B',i,by rw [g,Function.update_of_ne a]; exact j,l⟩

theorem Shape.step (H : Shape c A S) (ok : S.Ok) (r : Step S S') : Shape c A S' := by
  rcases r with ⟨d,m,r⟩|⟨a,b,_⟩
  · exact H.cut ok r m
  · intro d m
    rw [b] at m
    rw [a]; exact H d m

/-! ## Records along a run -/

lemma Collects.pulled (r : Collects S S') : S'.cuts = S.cuts ∧ ∃ f : S'.X.ι → S.X.ι,
    Function.Injective f ∧ (∀ u, S'.X.loc u = S.X.loc (f u.1,u.2)) ∧
      ∀ u v, S'.X.C.Adj u v ↔ S.X.C.Adj (f u.1,u.2) (f v.1,v.2) := by
  obtain ⟨_,b,i,_,e⟩ := r
  obtain ⟨f,adj,loc⟩ := e.symm
  exact ⟨b,fun k => (f k).val,fun a b k => f.injective (Subtype.ext k),
    fun u => (loc u).symm,fun u v => adj u v⟩

theorem Step.trace_loop (r : Step S S') (ok : S.Ok) (H : Shape c A S) {g seg}
    (T : E.Trace c S.X S.cuts g seg) : ∃ old seg',
      E.Trace c S'.X S'.cuts (fun u => g (old u)) seg' ∧ S.X.Carry S.cuts S'.X S'.cuts old := by
  rcases r with ⟨d,m,r⟩|r
  · obtain ⟨q,B,hq,k,-⟩ := H d m
    rcases r.kinds ok m k with ⟨o,h,-,O,e,-⟩|⟨t,h,-,F,e,-⟩
    · have := T.opens O m ⟨q,hq⟩ e
      exact ⟨_,_,this⟩
    · rw [e]
      exact ⟨_,_,T.fuses F m (ok_clear ok m)⟩
  · obtain ⟨e,f,-,loc,adj⟩ := r.pulled
    rw [e]
    exact ⟨_,_,T.pull f loc fun u v => (adj u v).mp⟩

/-! ## Marks of the two projections -/

/-- Marks that tell the two projections at the part q of the side s apart. -/
structure Tagged (E : Linking Θ) (c : Addr) (X : Linking Γ) (cuts : Finset Addr)
    (g : Token X.ι → Token E.ι) (s : Bool) (q : Path) (tag : Token X.ι → Option Bool) : Prop where
  adj : ∀ u v, (X.loc u).1 ∉ cuts → X.C.Adj u v → tag u = tag v
  turn : ∀ u, (X.loc u).1 ∉ cuts → (X.loc (flip u)).1 ∉ cuts → g (flip u) = flip (g u) →
    tag (flip u) = tag u
  half : ∀ u x p, (X.loc u).1 ∉ cuts → E.loc (flip (g u)) = (c,s :: (q ++ x :: p)) →
    tag u = some x

lemma Tagged.carry {X : Linking Γ} {Y : Linking Δ} {cuts cuts' : Finset Addr}
    {g : Token X.ι → Token E.ι} {seg seg'} {tag : Token X.ι → Option Bool}
    {old : Token Y.ι → Token X.ι} (h : Tagged E c X cuts g s q tag)
    (T : E.Trace c X cuts g seg) (T' : E.Trace c Y cuts' (fun u => g (old u)) seg')
    (C : X.Carry cuts Y cuts' old) :
    Tagged E c Y cuts' (fun u => g (old u)) s q fun u => tag (old u) where
  adj := fun u v n a => h.adj _ _ (C.ctx u n).1 (C.adj u v n a)
  turn := fun u n n' e => by
    have a := (C.ctx u n).1
    have b := (C.ctx _ n').1
    rcases C.flip u with f|f
    · rw [f] at b e ⊢
      exact h.turn _ a b e
    · refine (?_ : False).elim
      have out : (E.loc (flip (g (old u)))).1 ≠ c := by
        have := (T'.ctx _ n').1
        change (E.loc (g (old (Ports.flip u)))).1 ≠ c at this
        rwa [show g (old (Ports.flip u)) = Ports.flip (g (old u)) from e] at this
      have := T.at_cut f
      rw [T.flips_ctx out] at this
      exact out this
  half := fun u x p n e => h.half _ x p (C.ctx u n).1 e

lemma prefix_pending (ok : S.Ok) {q₁ q₂ : Path} (a : place c q₁ ∈ S.cuts)
    (b : place c q₂ ∈ S.cuts) (h : q₁ <+: p) (k : q₂ <+: p) : q₁ = q₂ := by
  rcases List.prefix_or_prefix_of_prefix h k with i|i
  · exact (place_inj (ok_clear ok b _ a (place_prefix i))).symm
  · exact place_inj (ok_clear ok a _ b (place_prefix i))

/-- The compound step at the part q marks the two halves of the conjunction there. -/
theorem tag_open {X' : Linking Δ} {cuts' : Finset Addr} {g seg h} (ok : S.Ok)
    (T : E.Trace c S.X S.cuts g seg)
    (O : S.X.Opens X' (place c q) (!s) h) (m : place c q ∈ S.cuts)
    (C : S.X.Carry S.cuts X' cuts' fun u => ((h u.1).1,u.2))
    (new : ∀ b, child (place c q) b ∈ cuts') :
    Tagged E c X' cuts' (fun u => g ((h u.1).1,u.2)) s q fun u => (h u.1).2 where
  adj := fun u v n a => ((O.edge fun b k => n (k ▸ new b)).mp a).1
  turn := fun _ _ _ _ => rfl
  half := fun u x p n e => by
    set w : Token S.X.ι := ((h u.1).1,u.2) with hw
    have f : g (flip w) = flip (g w) := T.flips fun s' p' i no => by
      rw [e] at i
      obtain ⟨-,i⟩ := Prod.mk.inj i
      obtain ⟨-,rfl⟩ := List.cons.inj i
      exact no q (List.prefix_append _ _) m
    have at_ : (S.X.loc (flip w)).1 ∈ S.cuts := by
      by_contra k
      exact (T.ctx _ k).1 (by rw [f,e])
    obtain ⟨q',s',p',i,j⟩ := T.cut _ at_
    rw [f,e] at j
    obtain ⟨-,j₁⟩ := Prod.mk.inj j
    obtain ⟨rfl,j₂⟩ := List.cons.inj j₁
    rw [i] at at_
    obtain rfl := prefix_pending ok m at_ (List.prefix_append q (x :: p))
      (j₂ ▸ List.prefix_append _ _)
    obtain rfl := List.append_cancel_left j₂
    have part := O.part u.1
    have b : Below (place c q) [s,x] (S.X.loc (flip w)) := by rw [i]; exact ⟨rfl,p,rfl⟩
    have b' : Below (place c q) [s] (S.X.loc (flip w)) := below_head b
    revert part
    change S.X.table.Part (place c q) (!s) (w.1,(h u.1).2) → _
    rcases (h u.1).2 with _|y
    · intro part
      exact (part (!w.2) (by rw [Bool.not_not]; exact b')).elim
    · intro part
      have := (part (!w.2)).2
      rw [Bool.not_not] at this
      by_contra n
      refine this ?_
      obtain rfl : x = !y := by cases x <;> cases y <;> simp_all
      exact b

/-- Until the cut above q is reduced it is pending. Afterwards there are marks. -/
def Marked (E : Linking Θ) (c : Addr) (S : State) (s : Bool) (q : Path) : Prop :=
  ∃ g seg, E.Trace c S.X S.cuts g seg ∧
    ((∃ q', q' <+: q ∧ place c q' ∈ S.cuts) ∨ ∃ tag, Tagged E c S.X S.cuts g s q tag)

theorem Marked.step (h : Marked E c S s q) (ok : S.Ok) (H : Shape c A S) (r : Step S S')
    (x : ∃ p r, Cross (conj A A.dual) (s :: (q ++ false :: p)) (s :: (q ++ true :: r))) :
    Marked E c S' s q := by
  obtain ⟨g,seg,T,⟨q',pre,m⟩|⟨tag,h⟩⟩ := h
  · by_cases k : place c q' ∈ S'.cuts
    · obtain ⟨old,seg',T',-⟩ := r.trace_loop ok H T
      exact ⟨_,_,T',.inl ⟨q',pre,k⟩⟩
    rcases r with ⟨d,md,r⟩|r
    · obtain ⟨q₁,B,hq,hB,hx,-⟩ := H d md
      subst hq
      have gone : place c q' = place c q₁ := by
        by_contra n
        rcases r.kinds ok md hB with ⟨o,h,-,-,e,-⟩|⟨t,h,-,-,e,-⟩
        · exact k (by rw [e]; simp [n,m])
        · exact k (by rw [e]; simp [n,m])
      obtain rfl := place_inj gone
      obtain ⟨p,l,x⟩ := x
      obtain ⟨z,rfl⟩ := pre
      rw [List.append_assoc,List.append_assoc,hx] at x
      rcases r.kinds ok md hB with ⟨o,h,side,O,e,-⟩|⟨t,h,⟨n,b,rfl⟩,-,-,-⟩
      · obtain ⟨T',C⟩ := T.opens O md ⟨_,rfl⟩ e
        have new (b : Bool) : child (place c q') b ∈ S'.cuts := by rw [e]; cases b <;> simp
        refine ⟨_,_,T',?_⟩
        cases z with
        | nil =>
          right
          have : o = !s := by
            cases side <;> cases s <;> first | rfl | exact x.elim
          subst this
          rw [List.append_nil]
          exact ⟨_,tag_open ok T O md C new⟩
        | cons b z =>
          exact .inl ⟨q' ++ [b],⟨z,by simp⟩,by rw [place_snoc]; exact new b⟩
      · cases z <;> cases s <;> exact x.elim
    · exact (k (by rw [r.pulled.1]; exact m)).elim
  · obtain ⟨old,seg',T',C⟩ := r.trace_loop ok H T
    exact ⟨_,_,T',.inr ⟨_,h.carry T T' C⟩⟩

/-! ## Loops -/

/-- The links k and l have adjacent ends outside the root c. -/
def Hangs (E : Linking Θ) (c : Addr) (k l : E.ι) : Prop :=
  ∃ a b, (E.loc (k,a)).1 ≠ c ∧ E.C.Adj (k,a) (l,b)

/-- Two adjacent ends at the root c, on the side s of the cut, whose links hang together
outside c. -/
def Loop (E : Linking Θ) (c : Addr) : Prop := ∃ u v s p r, E.loc u = (c,s :: p) ∧
  E.loc v = (c,s :: r) ∧ E.C.Adj u v ∧ Relation.ReflTransGen (Hangs E c) u.1 v.1

lemma cross_fork {A : Formula} : ∀ {p r : Path}, Cross A p r →
    ∃ q b p' r', p = q ++ b :: p' ∧ r = q ++ (!b) :: r' := by
  induction A with
  | lit => intro p r h; cases p <;> cases r <;> exact h.elim
  | conj A B i j =>
    intro p r h
    match p, r, h with
    | false :: p, false :: r, h =>
      obtain ⟨q,b,p',r',rfl,rfl⟩ := i h; exact ⟨false :: q,b,p',r',rfl,rfl⟩
    | true :: p, true :: r, h =>
      obtain ⟨q,b,p',r',rfl,rfl⟩ := j h; exact ⟨true :: q,b,p',r',rfl,rfl⟩
    | false :: p, true :: r, _ => exact ⟨[],false,p,r,rfl,rfl⟩
    | true :: p, false :: r, _ => exact ⟨[],true,p,r,rfl,rfl⟩
  | disj A B i j =>
    intro p r h
    match p, r, h with
    | false :: p, false :: r, h =>
      obtain ⟨q,b,p',r',rfl,rfl⟩ := i h; exact ⟨false :: q,b,p',r',rfl,rfl⟩
    | true :: p, true :: r, h =>
      obtain ⟨q,b,p',r',rfl,rfl⟩ := j h; exact ⟨true :: q,b,p',r',rfl,rfl⟩

lemma sign_of_loc {Y : Linking Ω} {u v : Token Y.ι} (h : Y.loc u = Y.loc v) : u.2 = v.2 := by
  have a := Y.leaf u
  rw [h] at a
  have := leaf_unique a (Y.leaf v)
  unfold litLabel at this
  revert this
  cases u.2 <;> cases v.2 <;> simp

/-- An injective map of a finite graph to itself that keeps edges also reflects them. -/
lemma reflects {V : Type} [Finite V] {G : SimpleGraph V} {f : V → V} (i : Function.Injective f)
    (h : ∀ u v, G.Adj u v → G.Adj (f u) (f v)) {u v : V} (a : G.Adj (f u) (f v)) : G.Adj u v := by
  let F : {e : V × V // G.Adj e.1 e.2} → {e : V × V // G.Adj e.1 e.2} :=
    fun e => ⟨(f e.1.1,f e.1.2),h _ _ e.2⟩
  have inj : Function.Injective F := by
    rintro ⟨⟨a,b⟩,_⟩ ⟨⟨a',b'⟩,_⟩ e
    have e := congrArg Subtype.val e
    obtain ⟨x,y⟩ := Prod.mk.inj e
    exact Subtype.ext (Prod.ext (i x) (i y))
  obtain ⟨⟨⟨a',b'⟩,k⟩,e⟩ := Finite.surjective_of_injective inj ⟨(f u,f v),a⟩
  obtain ⟨x,y⟩ := Prod.mk.inj (congrArg Subtype.val e)
  rw [← i x,← i y]; exact k

/-- A coupling in which every link lifts and that has no smaller part with this property is
the followed coupling as soon as its ends come from E. -/
theorem no_loop {Z : Linking Ω} {ν : E.ι → ℕ} {j : Token E.ι → Token Z.ι} (J : Joined E c Z ν j)
    (some_ : Nonempty Z.ι) (lifts : Z.Lifts Set.univ)
    (whole : ∀ K : Set Z.ι, Z.Lifts K → K.Nonempty → K = Set.univ) {g seg tag}
    (T : E.Trace c Z ∅ g seg) (M : Tagged E c Z ∅ g s q tag) {u v : Token E.ι} {b : Bool}
    (hu : E.loc u = (c,s :: (q ++ b :: p))) (hv : E.loc v = (c,s :: (q ++ (!b) :: r)))
    (a : E.C.Adj u v) (path : Relation.ReflTransGen (Hangs E c) u.1 v.1) : False := by
  have out (w) : (E.loc (g w)).1 ≠ c := (T.ctx w (Finset.notMem_empty _)).1
  have loc (w) : Z.loc w = E.loc (g w) := (T.ctx w (Finset.notMem_empty _)).2
  let φ (w : Token Z.ι) := j (g w)
  have locφ (w) : Z.loc (φ w) = Z.loc w := by rw [loc w]; exact J.loc _ (out w)
  let f (k : Z.ι) := (φ (k,false)).1
  have form (w) : φ w = (f w.1,w.2) := by
    refine Prod.ext ?_ (show (φ w).2 = w.2 from sign_of_loc (locφ w))
    exact (J.link _ _ (out w) (out (w.1,false))).mpr
      (T.same ν (fun _ _ _ _ a b => J.meet a b) w.1 _ (T.own w) _ (T.own (w.1,false)))
  have hom (u v) (e : Z.C.Adj u v) : Z.C.Adj (φ u) (φ v) :=
    (J.adj _ _ (out u) (out v)).mpr (T.adj u v (Finset.notMem_empty _) e)
  have all : Set.range f = Set.univ := by
    refine whole _ ?_ (Set.range_nonempty f)
    rintro ⟨_,b⟩ ⟨k,rfl⟩ y e
    have h : Z.loc (f k,b) = Z.loc (k,b) := by rw [← locφ (k,b),form]
    rw [h] at e
    obtain ⟨v,-,e',n⟩ := lifts (u:=(k,b)) trivial e
    refine ⟨φ v,?_,?_,by rwa [locφ]⟩
    · rw [form]; exact ⟨_,rfl⟩
    · have := hom _ _ e'
      rwa [form (k,b)] at this
  have inj : Function.Injective f :=
    Finite.injective_iff_surjective.mpr (Set.range_eq_univ.mp all)
  have injφ : Function.Injective φ := by
    intro x y e
    rw [form,form] at e
    obtain ⟨a,b⟩ := Prod.mk.inj e
    exact Prod.ext (inj a) b
  have lift (x : Token E.ι) (n : (E.loc x).1 ≠ c) : ∃ w, g w = x := by
    obtain ⟨k,e⟩ := Set.range_eq_univ.mp all (j x).1
    refine ⟨(k,(j x).2),J.inj _ _ (out _) n ?_⟩
    change φ _ = _
    rw [form]; exact Prod.ext e rfl
  have unique {x y} (e : g x = g y) : x = y := injφ (congrArg j e)
  -- all ends outside the cut that hang together with u have the mark b
  have key {l} (h : Relation.ReflTransGen (Hangs E c) u.1 l) :
      ∀ w, (g w).1 = l → tag w = some b := by
    induction h with
    | refl =>
      intro w e
      have : flip (g w) = u := by
        refine Prod.ext e ?_
        change (!(g w).2) = u.2
        have : (g w).2 ≠ u.2 := fun k => out w (by
          rw [show g w = u from Prod.ext e k,hu])
        revert this
        cases (g w).2 <;> cases u.2 <;> simp
      exact M.half w b p (Finset.notMem_empty _) (this ▸ hu)
    | @tail k l _ n ih =>
      obtain ⟨x,y,m,e⟩ := n
      intro w i
      have m' : (E.loc (l,y)).1 ≠ c := by rw [← (E.hom e).1]; exact m
      obtain ⟨w₁,h₁⟩ := lift _ m
      obtain ⟨w₂,h₂⟩ := lift _ m'
      have e' : Z.C.Adj w₁ w₂ := by
        refine reflects injφ hom ?_
        change Z.C.Adj (j (g w₁)) (j (g w₂))
        rw [h₁,h₂]
        exact (J.adj _ _ m m').mpr e
      have t₂ : tag w₂ = some b :=
        (M.adj _ _ (Finset.notMem_empty _) e').symm.trans (ih _ (by rw [h₁]))
      by_cases k' : (g w).2 = y
      · rw [unique (show g w = g w₂ from h₂ ▸ Prod.ext i k')]; exact t₂
      · have k' : g w = flip (g w₂) := by
          rw [h₂]
          refine Prod.ext i ?_
          change _ = !y
          revert k'
          cases (g w).2 <;> cases y <;> simp
        have h := T.flips_ctx (w:=w₂) (k' ▸ out w)
        rw [unique (k'.trans h.symm)]
        exact (M.turn w₂ (Finset.notMem_empty _) (Finset.notMem_empty _) h).trans t₂
  rcases Relation.ReflTransGen.cases_tail path with e|⟨k,_,x,y,m,e⟩
  · exact E.col e.symm a
  · have m' : (E.loc (v.1,y)).1 ≠ c := by rw [← (E.hom e).1]; exact m
    obtain ⟨w,h⟩ := lift _ m'
    have : flip (g w) = v := by
      rw [h]
      refine Prod.ext rfl ?_
      change (!y) = v.2
      have : y ≠ v.2 := by rintro rfl; exact m' (by rw [hv])
      revert this
      cases y <;> cases v.2 <;> simp
    have one := key path w (by rw [h])
    have two := M.half w (!b) r (Finset.notMem_empty _) (this ▸ hv)
    rw [one] at two
    cases b <;> cases two

/-- If a maximal run, with garbage collected at any time, ends in the followed coupling,
then the cut has no loop. -/
theorem outcome_no_loop {Z : Annals Ω} {ν : S.X.ι → ℕ} {j : Token S.X.ι → Token (ofAnnals Z).ι}
    (ok : S.Ok) (one : S.cuts = {c}) (k : S.Γ c = some (conj A A.dual))
    (J : Joined S.X c (ofAnnals Z) ν j) (free : Atomic.StrongAt Z 0) (h : Outcome S Z) :
    ¬ Loop S.X c := by
  rintro ⟨u,v,s,p,r,hu,hv,a,path⟩
  have x := (raw_at (by rw [hu]; exact k)).mp (S.X.hom a)
  rw [hu,hv] at x
  have x := x.2
  obtain ⟨q₀,b,p',r',e,e'⟩ := cross_fork x
  cases q₀ with
  | nil => cases (List.cons.inj e).1; exact absurd (List.cons.inj e').1 (by cases s <;> simp)
  | cons s' q =>
  obtain ⟨rfl,rfl⟩ := List.cons.inj e
  obtain ⟨-,rfl⟩ := List.cons.inj e'
  have x' : ∃ p r, Cross (conj A A.dual) (s :: (q ++ false :: p)) (s :: (q ++ true :: r)) := by
    cases b
    · exact ⟨_,_,x⟩
    · exact ⟨_,_,cross_symm x⟩
  have shape : Shape c A S := by
    intro d m
    rw [one] at m
    obtain rfl := Finset.mem_singleton.mp m
    exact ⟨[],A,rfl,k,fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩
  have first : Marked S.X c S s q := by
    refine ⟨id,fun k => {k},?_,.inl ⟨[],List.nil_prefix,by rw [one]; simp⟩⟩
    rw [one]; exact Trace.start k
  obtain ⟨t,run,stop,iso⟩ := h
  have all : t.Ok ∧ Shape c A t ∧ Marked S.X c t s q := by
    clear stop iso
    induction run with
    | refl => exact ⟨ok,shape,first⟩
    | tail _ r ih =>
      obtain ⟨o,h,m⟩ := ih
      exact ⟨(r.ok o).1,h.step o r,m.step o h r x'⟩
  obtain ⟨-,-,g,seg,T,m⟩ := all
  rw [stop.1] at T m
  rcases m with ⟨_,_,m⟩|⟨tag,M⟩
  · exact Finset.notMem_empty _ m
  obtain ⟨f,adj,loc⟩ := iso.symm
  obtain ⟨T',C⟩ := T.pull (fun k => f k) (fun u => (loc u).symm) fun u v => (adj u v).mp
  obtain ⟨n,-⟩ := ofAnnals_lax Z
  exact no_loop J ⟨n⟩ (ofAnnals_lifts Z) (fun K l n => mixfree_whole free l n) T'
    (M.carry T T' C) hu hv a path

end PWS.LKStar.Hughes
