import ProofsWithoutSyntax.LKStarG11CutEager

/-!
# Agreement for cut formulas with one connective

Let the cut formula be a disjunction of literals on one side, so a conjunction of literals on
the other. Let both inputs be Mix-free and use it as a single copy. Then taking the hub
before every step gives exactly the result of G8b iff no two literals of the conjunction hang
together outside the port. Otherwise no result of Hughes's procedure is the result of G8b.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Perm (Addr ASeq)
open Image (Annals)
open Atomic (StrongAt)
open Ports (flip)
open Linking

variable {Γ Γ' Δ Θ Ω : ASeq} {i j c d : Addr} {p q r : Path} {s b : Bool} {A B F G : Formula}
  {E : Linking Θ}

/-- A conjunction of literals. -/
def AllAnd : Formula → Prop
  | .lit _ _ => True
  | .conj A B => AllAnd A ∧ AllAnd B
  | .disj _ _ => False

lemma AllAnd.cross {A : Formula} (h : AllAnd A) : ∀ {p r a a'}, Spot A p a → Spot A r a' → p ≠ r →
    Cross A p r := by
  induction A with
  | lit x s =>
    rintro (_|⟨b,p⟩) (_|⟨b',r⟩) a a' h k n <;> first | exact (n rfl).elim | exact h.elim | exact k.elim
  | conj A B i j =>
    rintro (_|⟨_|_,p⟩) (_|⟨_|_,r⟩) a a' u v n <;> first | exact u.elim | exact v.elim | skip
    · exact i h.1 u v fun e => n (by rw [e])
    · exact ⟨⟨_,u⟩,_,v⟩
    · exact ⟨⟨_,u⟩,_,v⟩
    · exact j h.2 u v fun e => n (by rw [e])
  | disj A B i j => exact h.elim

lemma AllAnd.free {A : Formula} (h : AllAnd A) : ∀ {p r}, ¬ Cross A.dual p r := by
  induction A with
  | lit x s => rintro (_|⟨b,p⟩) (_|⟨b',r⟩) <;> exact fun h => h
  | conj A B i j =>
    rintro (_|⟨_|_,p⟩) (_|⟨_|_,r⟩) <;> first | exact fun h => h | exact i h.1 | exact j h.2
  | disj A B i j => exact h.elim

/-! ## One input inside the coupling with the cut -/

/-- X is the part e of E, with its root i as the side b of the cut c. -/
structure Half (X : Linking Γ) (E : Linking Θ) (i c : Addr) (b : Bool) (F : Formula)
    (e : X.ι → E.ι) : Prop where
  root : Γ i = some F
  inj : Function.Injective e
  at_ : ∀ {u p}, X.loc u = (i,p) → E.loc (e u.1,u.2) = (c,b :: p)
  off : ∀ {u}, (X.loc u).1 ≠ i → E.loc (e u.1,u.2) = X.loc u ∧ (X.loc u).1 ≠ c ∧
    Θ (X.loc u).1 = Γ (X.loc u).1
  adj : ∀ u v, E.C.Adj (e u.1,u.2) (e v.1,v.2) ↔ X.C.Adj u v
  near : ∀ {k l}, Hangs E c k l → k ∈ Set.range e → l ∈ Set.range e

namespace Half

variable {X : Linking Γ} {e : X.ι → E.ι}

lemma toward (H : Half X E i c b F e) {u : Token X.ι} (h : (E.loc (e u.1,u.2)).1 = c) :
    ∃ p, X.loc u = (i,p) ∧ E.loc (e u.1,u.2) = (c,b :: p) := by
  by_cases k : (X.loc u).1 = i
  · exact ⟨(X.loc u).2,Prod.ext k rfl,H.at_ (Prod.ext k rfl)⟩
  · obtain ⟨a,b,-⟩ := H.off k
    exact (b (by rw [← a]; exact h)).elim

lemma toward_off (H : Half X E i c b F e) {u : Token X.ι} (h : (E.loc (e u.1,u.2)).1 ≠ c) :
    (X.loc u).1 ≠ i :=
  fun k => h (congrArg Prod.fst (H.at_ (u:=u) (p:=(X.loc u).2) (Prod.ext k rfl)))

/-- A part of X that lifts outside the port lifts outside the cut. -/
lemma aside (H : Half X E i c b F e) (l : X.Lifts Set.univ) : E.Aside c (Set.range e) := by
  rintro ⟨_,r⟩ ⟨k,rfl⟩ o y a
  obtain ⟨f,-,g⟩ := H.off (H.toward_off (u:=(k,r)) o)
  have f : E.loc (e k,r) = X.loc (k,r) := f
  rw [f] at a
  obtain ⟨v,-,a',n⟩ := l (u:=(k,r)) trivial ((raw_congr g).mp a)
  have o' : (X.loc v).1 ≠ i := by rw [← (X.hom a').1]; exact H.toward_off (u:=(k,r)) o
  obtain ⟨f',-,g'⟩ := H.off o'
  exact ⟨(e v.1,v.2),⟨_,rfl⟩,(H.adj (k,r) v).mpr a',by rw [f',raw_congr g']; exact n⟩

/-- A part of E inside X that lifts outside the cut is all of X, if X is Mix-free and the
part lifts at the port. -/
lemma whole (H : Half X E i c b F e) (mf : ∀ K : Set X.ι, X.Lifts K → K.Nonempty → K = Set.univ)
    {T : Set E.ι} (sub : T ⊆ Set.range e) (n : T.Nonempty) (l : E.Aside c T)
    (port : ∀ u : Token X.ι, e u.1 ∈ T → (X.loc u).1 = i → ∀ y, (raw Γ).Adj (X.loc u) y →
      ∃ v, e v.1 ∈ T ∧ X.C.Adj u v ∧ ¬ (raw Γ).Adj (X.loc v) y) : Set.range e ⊆ T := by
  have := mf (e ⁻¹' T) ?_ ?_
  · rintro _ ⟨k,rfl⟩
    exact (this ▸ Set.mem_univ k : k ∈ e ⁻¹' T)
  · intro u h y a
    by_cases k : (X.loc u).1 = i
    · exact port u h k y a
    obtain ⟨f,o,g⟩ := H.off k
    obtain ⟨⟨v,r⟩,hv,a',m⟩ := l (e u.1,u.2) h (by rw [f]; exact o) y
      (by rw [f]; exact (raw_congr g).mpr a)
    obtain ⟨v,rfl⟩ := sub hv
    have a' := (H.adj u (v,r)).mp a'
    have k' : (X.loc (v,r)).1 ≠ i := by rw [← (X.hom a').1]; exact k
    obtain ⟨f',-,g'⟩ := H.off k'
    refine ⟨(v,r),hv,a',?_⟩
    have f' : E.loc (e v,r) = X.loc (v,r) := f'
    rw [f',raw_congr g'] at m
    exact m
  · obtain ⟨x,h⟩ := n
    obtain ⟨k,rfl⟩ := sub h
    exact ⟨k,h⟩

lemma path (H : Half X E i c b F e) {k : X.ι} {m : E.ι}
    (h : Relation.ReflTransGen (Hangs E c) (e k) m) :
    ∃ l, m = e l ∧ Relation.ReflTransGen (Hangs X i) k l := by
  induction h with
  | refl => exact ⟨k,rfl,.refl⟩
  | @tail a b _ n ih =>
    obtain ⟨l,rfl,r⟩ := ih
    obtain ⟨l',rfl⟩ := H.near n ⟨l,rfl⟩
    obtain ⟨x,y,o,a⟩ := n
    exact ⟨l',rfl,r.tail ⟨x,y,H.toward_off (u:=(l,x)) o,(H.adj (l,x) (l',y)).mp a⟩⟩

end Half

/-- Both inputs are Mix-free, use the cut formula once, and the port with the conjunction
has no loop. -/
theorem clean_of {X : Linking Γ} {Y : Linking Γ'} {e : X.ι → E.ι} {e' : Y.ι → E.ι}
    (H : Half X E i c s F e) (H' : Half Y E j c (!s) F.dual e') (hF : AllAnd F)
    (hA : cond s A.dual A = F) (root : Θ c = some (conj A A.dual))
    (split : ∀ k, k ∈ Set.range e ↔ k ∉ Set.range e') (one : X.Lone i F) (two : Y.Lone j F.dual)
    (lx : X.Lifts Set.univ) (ly : Y.Lifts Set.univ)
    (mx : ∀ K : Set X.ι, X.Lifts K → K.Nonempty → K = Set.univ)
    (my : ∀ K : Set Y.ι, Y.Lifts K → K.Nonempty → K = Set.univ) (loop : ¬ X.Returns i) :
    Tidy E c A s (Set.range e) := by
  have hA' : cond (!s) A.dual A = F.dual := by
    subst hA; cases s
    · rfl
    · exact (dual_dual A).symm
  have comp : (Set.range e)ᶜ = Set.range e' := by
    ext k; exact ⟨fun h => by_contra fun n => h ((split k).mpr n),fun h n => (split k).mp n h⟩
  have cases_ (u : Token E.ι) : (∃ v : Token X.ι, u = (e v.1,v.2)) ∨
      ∃ v : Token Y.ι, u = (e' v.1,v.2) := by
    by_cases h : u.1 ∈ Set.range e
    · obtain ⟨k,h⟩ := h; exact .inl ⟨(k,u.2),Prod.ext h.symm rfl⟩
    · obtain ⟨k,h⟩ : u.1 ∈ Set.range e' := by rw [← comp]; exact h
      exact .inr ⟨(k,u.2),Prod.ext h.symm rfl⟩
  have first {u b p} (h : E.loc u = (c,b :: p)) : (b = s ∧ ∃ v : Token X.ι, u = (e v.1,v.2) ∧
      X.loc v = (i,p)) ∨ (b = !s ∧ ∃ v : Token Y.ι, u = (e' v.1,v.2) ∧ Y.loc v = (j,p)) := by
    rcases cases_ u with ⟨v,rfl⟩|⟨v,rfl⟩
    · obtain ⟨r,a,f⟩ := H.toward (congrArg Prod.fst h)
      rw [h] at f
      obtain ⟨rfl,rfl⟩ := List.cons.inj (Prod.mk.inj f).2
      exact .inl ⟨rfl,v,rfl,a⟩
    · obtain ⟨r,a,f⟩ := H'.toward (congrArg Prod.fst h)
      rw [h] at f
      obtain ⟨rfl,rfl⟩ := List.cons.inj (Prod.mk.inj f).2
      exact .inr ⟨rfl,v,rfl,a⟩
  have not_ {b : Bool} : ¬ b = !b := by cases b <;> simp
  have inside {u p} (h : E.loc u = (c,s :: p)) : ∃ v : Token X.ι, u = (e v.1,v.2) ∧
      X.loc v = (i,p) := (first h).elim And.right fun h => (not_ h.1).elim
  have outside {u p} (h : E.loc u = (c,(!s) :: p)) : ∃ v : Token Y.ι, u = (e' v.1,v.2) ∧
      Y.loc v = (j,p) := (first h).elim (fun h => (not_ h.1.symm).elim) And.right
  have spot {b p a} : Spot (conj A A.dual) (b :: p) a ↔ Spot (cond b A.dual A) p a := by
    cases b <;> exact Iff.rfl
  have cross {b p r} : Cross (conj A A.dual) (b :: p) (b :: r) ↔ Cross (cond b A.dual A) p r := by
    cases b <;> exact Iff.rfl
  exact {
    root := root
    side := fun n => ⟨H.near n,H.near (near_symm n)⟩
    inside := fun h => by obtain ⟨v,rfl,_⟩ := inside h; exact ⟨_,rfl⟩
    outside := fun h => by obtain ⟨v,rfl,_⟩ := outside h; exact fun k => (split _).mp k ⟨_,rfl⟩
    free := fun h => by rw [cross,hA'] at h; exact hF.free h
    full := fun {u v p r} h k n => by
      obtain ⟨x,rfl,a⟩ := inside h
      obtain ⟨y,rfl,b⟩ := inside k
      refine (H.adj x y).mpr (one.adj a b ?_)
      obtain ⟨_,l,t⟩ := (X.leaf x).at_root H.root (congrArg Prod.fst a)
      obtain ⟨_,l',t'⟩ := (X.leaf y).at_root H.root (congrArg Prod.fst b)
      rw [a] at l; rw [b] at l'
      obtain rfl := (Prod.mk.inj l).2
      obtain rfl := (Prod.mk.inj l').2
      refine hF.cross t t' ?_
      rintro rfl
      exact n (by rw [one.one a b])
    all := fun {b p a} h => by
      rw [spot] at h
      by_cases k : b = s
      · subst k; rw [hA] at h
        obtain ⟨u,f⟩ := one.all h
        exact ⟨_,H.at_ f⟩
      · obtain rfl : b = !s := by cases b <;> cases s <;> simp_all
        rw [hA'] at h
        obtain ⟨u,f⟩ := two.all h
        exact ⟨_,H'.at_ f⟩
    one := fun {u v l} h f g => by
      obtain ⟨z,l⟩ := l
      obtain rfl : z = c := h
      obtain ⟨x,h,t⟩ := (E.leaf u).at_root root (congrArg Prod.fst f)
      rw [f] at h
      obtain rfl := (Prod.mk.inj h).2
      obtain ⟨b,r,rfl,-⟩ := spot_conj.mp t
      rcases first f with ⟨rfl,x,rfl,a⟩|⟨rfl,x,rfl,a⟩
      · obtain ⟨y,rfl,b⟩ := inside g
        rw [one.one a b]
      · obtain ⟨y,rfl,b⟩ := outside g
        rw [two.one a b]
    lifts := H.aside lx
    low := fun T sub n l h => by
      refine H.whole mx sub n l fun u hu k y a => ?_
      have g := H.at_ (u:=u) (p:=(X.loc u).2) (Prod.ext k rfl)
      rcases h with h|h
      · obtain ⟨_,_,t⟩ := raw_leaf a
        have ty : Γ y.1 = some F := by rw [← a.1,k]; exact H.root
        obtain ⟨F',f',t⟩ := t
        obtain rfl := Option.some.inj (ty.symm.trans f')
        obtain ⟨v,f⟩ := one.all t
        have f : X.loc v = y := f.trans (Prod.ext (k.symm.trans a.1) rfl)
        refine ⟨v,?_,one.adj (p:=(X.loc u).2) (q:=y.2) (Prod.ext k rfl)
          (f.trans (Prod.ext (a.1.symm.trans k) rfl)) ?_,by rw [f]; exact (raw Γ).irrefl⟩
        · exact h (e v.1,v.2) y.2 (H.at_ (f.trans (Prod.ext (a.1.symm.trans k) rfl)))
        · exact ((raw_at (by rw [k]; exact H.root)).mp a).2
      · exact (h _ _ g hu).elim
    high := fun T sub n l => by
      rw [comp] at sub ⊢
      refine H'.whole my sub n l fun u hu k y a => ?_
      exact (hF.free ((raw_at (by rw [k]; exact H'.root)).mp a).2).elim
    loop := by
      rintro ⟨u,v,s',p,r,hu,hv,a,path⟩
      rcases first hu with ⟨rfl,x,rfl,f⟩|⟨rfl,x,rfl,f⟩
      · obtain ⟨y,rfl,g⟩ := inside hv
        obtain ⟨l,h,path⟩ := H.path path
        obtain rfl := H.inj h
        exact loop ⟨x,y,by rw [f],by rw [g],(H.adj x y).mp a,path⟩
      · obtain ⟨y,rfl,g⟩ := outside hv
        have := (raw_at (by rw [f]; exact H'.root)).mp (Y.hom ((H'.adj x y).mp a))
        exact hF.free this.2 }

/-! ## The two inputs of a cut -/

variable {P : Annals Γ} {Q : Annals Δ} {Z : Annals Ω}

lemma half_left {X : Linking Γ} {Y : Linking Δ} (f : Compound.Frame Γ Δ Ω i j A)
    (h : Clear Ω c) : Half X (X.encode Y f h) i c false A Sum.inl where
  root := f.first
  inj := Sum.inl_injective
  at_ := fun {u p} k => by change plant i c false (X.loc u) = _; rw [k,plant_at]
  off := fun {u} n => by
    have live := (X.leaf u).live
    have g := f.left n live
    have o := h.ne (by rwa [g])
    exact ⟨plant_off n,o,(cut_off o).trans g⟩
  adj := fun _ _ => Iff.rfl
  near := by
    rintro _ l ⟨x,y,o,a⟩ ⟨k,rfl⟩
    rcases l with l|l
    · exact ⟨l,rfl⟩
    · refine (o ?_).elim
      have a : (X.loc (k,x)).1 = i := a.1
      change (plant i c false (X.loc (k,x))).1 = c
      rw [show X.loc (k,x) = (i,(X.loc (k,x)).2) from Prod.ext a rfl,plant_at]

lemma half_right {X : Linking Γ} {Y : Linking Δ} (f : Compound.Frame Γ Δ Ω i j A)
    (h : Clear Ω c) : Half Y (X.encode Y f h) j c true A.dual Sum.inr where
  root := f.second
  inj := Sum.inr_injective
  at_ := fun {u p} k => by change plant j c true (Y.loc u) = _; rw [k,plant_at]
  off := fun {u} n => by
    have live := (Y.leaf u).live
    have g := f.right n live
    have o := h.ne (by rwa [g])
    exact ⟨plant_off n,o,(cut_off o).trans g⟩
  adj := fun _ _ => Iff.rfl
  near := by
    rintro _ l ⟨x,y,o,a⟩ ⟨k,rfl⟩
    rcases l with l|l
    · refine (o ?_).elim
      have a : (Y.loc (k,x)).1 = j := a.2
      change (plant j c true (Y.loc (k,x))).1 = c
      rw [show Y.loc (k,x) = (j,(Y.loc (k,x)).2) from Prod.ext a rfl,plant_at]
    · exact ⟨l,rfl⟩

/-- For a clean cut every result with the hub taken before each step is the result of G8b. -/
theorem early_clean {S : State} {s : Bool} {D : Set S.X.ι} (C : Tidy S.X c A s D) (ok : S.Ok)
    (one : S.cuts = {c}) (rest : S.rest = Ω) {ν : S.X.ι → ℕ} {j : Token S.X.ι → Token (ofAnnals Z).ι}
    (J : Joined S.X c (ofAnnals Z) ν j) {Z' : Annals Ω} (h : Early S Z') :
    Z'.toData.Iso Z.toData := by
  obtain ⟨t,run,⟨fin,l⟩,iso⟩ := h
  have start : S.Ok ∧ Shape c A S ∧ Ground S.Γ S ∧ Charted S.X c S := by
    refine ⟨ok,?_,fun _ _ _ => rfl,?_⟩
    · intro d m
      rw [one] at m
      obtain rfl := Finset.mem_singleton.mp m
      exact ⟨[],A,rfl,C.root,fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩
    · refine ⟨id,fun k => {k},?_,fun u v _ _ e => e,fun u v _ _ _ a => a⟩
      rw [one]; exact Trace.start C.root
  have all : t.rest = S.rest ∧ t.Ok ∧ Shape c A t ∧ Ground S.Γ t ∧ Charted S.X c t := by
    clear fin l iso
    induction run with
    | refl => exact ⟨rfl,start⟩
    | tail _ r ih =>
      obtain ⟨e,o,h,g,m⟩ := ih
      exact ⟨(r.step.ok o).2.trans e,(r.step.ok o).1,h.step o r.step,g.step h o r.step,
        m.eager C g o h r⟩
  obtain ⟨e,o,h,g,m⟩ := all
  obtain ⟨n,-⟩ := ofAnnals_lax Z'
  obtain ⟨φ,-,-⟩ := id iso
  have same : t.Γ = Ω := (State.rest_empty fin).symm.trans (e.trans rest)
  have := m.final C g fin l ⟨φ.symm n⟩ J fun z _ => (congrFun same z).symm
  exact ofAnnals_iso.mp (iso.symm.trans this)

/-- One of the two sides of the cut is a conjunction of literals. -/
def Pure (A : Formula) : Prop := AllAnd A ∨ AllAnd A.dual

/-- **Without a loop** every result with the hub taken before each step is the result of G8b. -/
theorem early_no_loop (f : Compound.Frame Γ Δ Ω i j A) (a : Compound.Target Γ)
    (b : Compound.Target Δ) (pure : Pure A) (hP : StrongAt P 0) (hQ : StrongAt Q 0)
    (one : Single P i) (two : Single Q j) (np : ¬ (ofAnnals P).Returns i)
    (nq : ¬ (ofAnnals Q).Returns j) (r : Compound.Large Compound.graphs i j P Q Z)
    {Z' : Annals Ω} (h : EliminateEarly f P Q Z') : Z'.toData.Iso Z.toData := by
  obtain ⟨c,k⟩ := exists_clear (f.finite a b)
  obtain ⟨ν,g,J⟩ := large_joined f k one two r
  have lp := (single_iff a f.first hP.data.2.1).mp one
  have lq := (single_iff b f.second hQ.data.2.1).mp two
  have h := (eliminateEarly_iff k).mp h
  have mp := fun K l n => mixfree_whole (K:=K) hP l n
  have mq := fun K l n => mixfree_whole (K:=K) hQ l n
  have hl := half_left (X:=ofAnnals P) (Y:=ofAnnals Q) f k
  have hr := half_right (X:=ofAnnals P) (Y:=ofAnnals Q) f k
  have split (x : (ofAnnals P).ι ⊕ (ofAnnals Q).ι) :
      x ∈ Set.range (Sum.inl : _ → (ofAnnals P).ι ⊕ (ofAnnals Q).ι) ↔
        x ∉ Set.range (Sum.inr : _ → (ofAnnals P).ι ⊕ (ofAnnals Q).ι) := by
    rcases x with x|x <;> simp
  rcases pure with m|m
  · exact early_clean (S:=start f k (ofAnnals P) (ofAnnals Q)) (clean_of (s:=false) hl hr m rfl
      cut_at split lp lq (ofAnnals_lifts P) (ofAnnals_lifts Q) mp mq np) (start_ok k) rfl
        (start_rest k) J h
  · have hl : Half (ofAnnals P) ((ofAnnals P).encode (ofAnnals Q) f k) i c (!true) A.dual.dual
        Sum.inl := by rw [dual_dual]; exact hl
    exact early_clean (S:=start f k (ofAnnals P) (ofAnnals Q)) (clean_of (s:=true) hr hl m rfl
      cut_at (fun x => (not_iff_comm.mp (split x).symm).symm) lq (by rw [dual_dual]; exact lp) (ofAnnals_lifts Q)
        (ofAnnals_lifts P) mq mp nq) (start_ok k) rfl (start_rest k) J h

lemma reduce_large {n : ∀ x s, A ≠ lit x s} {f : Compound.Frame Γ Δ Ω i j A} :
    Compound.Reduce f P Q Z ↔ Compound.Large Compound.graphs i j P Q Z := by
  cases A with
  | lit x s => exact (n x s rfl).elim
  | disj => exact Iff.rfl
  | conj => exact Iff.rfl

lemma EliminateEarly.whenever {f : Compound.Frame Γ Δ Ω i j A} (h : EliminateEarly f P Q Z) :
    Eliminate f P Q Z :=
  let ⟨c,k,h⟩ := h
  ⟨c,k,h.outcome⟩

section Criterion

variable (f : Compound.Frame Γ Δ Ω i j A) (a : Compound.Target Γ) (t : Compound.Target Δ)
  (o : Perm.Incomp Ω) (n : ∀ x s, A ≠ lit x s) (pure : Pure A) (hP : StrongAt P 0)
  (hQ : StrongAt Q 0) (one : Single P i) (two : Single Q j)

include a t o n pure hP hQ one two

/-- **The criterion for single copies of a formula with one connective.** Two Mix-free
proofs have the same results in Hughes's procedure, with the hub taken before each step, and
in G8b iff no port has a loop. -/
theorem agreement_iff : (∀ Z, EliminateEarly f P Q Z ↔ Compound.Reduce f P Q Z) ↔
    ¬ (ofAnnals P).Returns i ∧ ¬ (ofAnnals Q).Returns j := by
  constructor
  · intro h
    obtain ⟨Z,r⟩ := Compound.reduce_total f a t o hP.data.2.1 hQ.data.2.1
    exact contact_no_loop f a t o hP hQ one two ((h Z).mpr r).whenever r
  · rintro ⟨np,nq⟩ Z
    constructor
    · intro h
      obtain ⟨Z₀,r⟩ := Compound.reduce_total f a t o hP.data.2.1 hQ.data.2.1
      have := early_no_loop f a t pure hP hQ one two np nq ((reduce_large (n:=n)).mp r) h
      exact (Compound.reduce_congr (Image.iso_refl _) (Image.iso_refl _) this).mpr r
    · intro r
      obtain ⟨Z₁,h⟩ := eliminateEarly_total f (f.finite a t) P Q
      have := early_no_loop f a t pure hP hQ one two np nq ((reduce_large (n:=n)).mp r) h
      exact (eliminateEarly_congr (Image.iso_refl _) (Image.iso_refl _) this).mp h

/-- The two procedures have a common result, with garbage collected at any time, iff no port
has a loop. -/
theorem contact_iff : (∃ Z, Eliminate f P Q Z ∧ Compound.Reduce f P Q Z) ↔
    ¬ (ofAnnals P).Returns i ∧ ¬ (ofAnnals Q).Returns j := by
  refine ⟨fun ⟨Z,h,r⟩ => contact_no_loop f a t o hP hQ one two h r,fun h => ?_⟩
  obtain ⟨Z,r⟩ := Compound.reduce_total f a t o hP.data.2.1 hQ.data.2.1
  exact ⟨Z,(((agreement_iff f a t o n pure hP hQ one two).mpr h Z).mpr r).whenever,r⟩

/-- Without a common result with the hub taken early there is none at any time. -/
theorem agreement_or_apart : (∀ Z, EliminateEarly f P Q Z ↔ Compound.Reduce f P Q Z) ∨
    ∀ Z, Eliminate f P Q Z → ¬ Compound.Reduce f P Q Z := by
  rw [agreement_iff f a t o n pure hP hQ one two,← contact_iff f a t o n pure hP hQ one two]
  exact or_iff_not_imp_left.mpr fun h Z x y => h ⟨Z,x,y⟩

end Criterion

end PWS.LKStar.Hughes
