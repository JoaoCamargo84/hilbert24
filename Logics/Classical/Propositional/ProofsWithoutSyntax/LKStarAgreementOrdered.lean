import ProofsWithoutSyntax.LKStarAgreementCriterion

/-!
# An order of the connectives without shared links

`Clean` asks that no link is shared in any order of the steps. For a common result with G8b one
order suffices. `Schedule S R` lists the remaining connectives of the cuts, if those in R are
reduced. Before each connective w, links that hang together lie on one side of the cut at w and in
one half of the conjunction there. All this is read off the inputs.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Image (Annals)
open Atomic (StrongAt)
open Perm (Addr ASeq)
open Linking

/-- The connectives that are reduced, for every cut. -/
abbrev Reduced := Addr → Path → Prop

/-- The connective above the leaf p that is reduced next, if those in R are gone. -/
def pending : (Path → Prop) → Path → Path
  | _, [] => []
  | R, b :: p => if R [] then b :: pending (fun w => R (b :: w)) p else []

/-- An edge outside the cuts, or two ends at one pending connective other than w of c. -/
inductive Tied (S : State) (R : Reduced) (c : Addr) (w : Path) : S.X.ι → S.X.ι → Prop
  | edge {u v} (h : S.X.C.Adj u v) (n : (S.X.loc u).1 ∉ S.cuts) : Tied S R c w u.1 v.1
  | port {u v d s t p q} (m : d ∈ S.cuts) (h : S.X.loc u = (d,s :: p)) (k : S.X.loc v = (d,t :: q))
      (e : pending (R d) p = pending (R d) q) (n : ¬ (d = c ∧ pending (R d) p = w)) :
      Tied S R c w u.1 v.1

/-- No link is shared by the step at w. -/
def Apart (S : State) (R : Reduced) (c : Addr) (w : Path) : Prop :=
  ∀ ⦃u v s t p q⦄, S.X.loc u = (c,s :: (w ++ p)) → S.X.loc v = (c,t :: (w ++ q)) →
    Relation.EqvGen (Tied S R c w) u.1 v.1 → s = t ∧ ∀ ⦃a b p' q'⦄, p = a :: p' → q = b :: q' →
      a = b ∨ ¬ (raw S.Γ).Adj (S.X.loc u) (S.X.loc v)

def more (R : Reduced) (c : Addr) (w : Path) : Reduced := fun d v => R d v ∨ d = c ∧ v = w

/-- The connectives outside R can be reduced in some order without a shared link. The steps at
leaves of the cut formula are included. -/
inductive Schedule (S : State) : Reduced → Prop
  | done {R} (h : ∀ u d s p q, d ∈ S.cuts → S.X.loc u = (d,s :: (p ++ q)) → R d p) : Schedule S R
  | step {R d w u s p} (m : d ∈ S.cuts) (h : S.X.loc u = (d,s :: (w ++ p)))
      (up : ∀ v b q, w = v ++ b :: q → R d v) (n : ¬ R d w) (a : Apart S R d w)
      (k : Schedule S (more R d w)) : Schedule S R

/-- Nothing is reduced yet. -/
def untouched : Reduced := fun _ _ => False

lemma pending_untouched {c : Addr} (p : Path) : pending (untouched c) p = [] := by cases p <;> simp [pending,untouched]

/-! ## After one step -/

variable {S T : State} {c d : Addr} {D : Token S.X.ι → Prop} {θ : S.X.ι → T.X.ι}
  {g : Token S.X.ι → Token T.X.ι} {R R' : Reduced} {w w₀ : Path} {d₀ : Addr}

open Turn (Origin)

/-- R' is R for the names after the step at c. -/
def Carried (T : State) (c : Addr) (R R' : Reduced) : Prop :=
  ∀ {d w d₀ w₀}, d ∈ T.cuts → Origin c d w d₀ w₀ → (R' d w ↔ R d₀ w₀)

lemma origin_of (t : Turn S T c D θ g) (m : d ∈ T.cuts) (w : Path) :
    ∃ d₀ w₀, Origin c d w d₀ w₀ ∧ d₀ ∈ S.cuts := by
  by_cases k : ∃ b, d = child c b
  · obtain ⟨b,rfl⟩ := k; exact ⟨c,b :: w,.inr ⟨b,rfl,rfl,rfl⟩,t.here⟩
  · push Not at k
    obtain ⟨m,n⟩ := (t.cuts k).mp m
    exact ⟨d,w,.inl ⟨n,k,rfl,rfl⟩,m⟩

/-- The names of connectives before and after the step determine each other. -/
lemma origin_iff {e e₀ : Addr} {v v₀ : Path} (o : Origin c e v e₀ v₀) (o' : Origin c d w d₀ w₀) :
    e = d ∧ v = w ↔ e₀ = d₀ ∧ v₀ = w₀ := by
  rcases o with ⟨a,b,rfl,rfl⟩|⟨i,rfl,rfl,rfl⟩ <;> rcases o' with ⟨a',b',rfl,rfl⟩|⟨j,rfl,rfl,rfl⟩
  · exact Iff.rfl
  · exact ⟨fun h => (b j h.1).elim,fun h => (a h.1).elim⟩
  · exact ⟨fun h => (b' i h.1.symm).elim,fun h => (a' h.1.symm).elim⟩
  · constructor
    · rintro ⟨h,rfl⟩; exact ⟨rfl,by rw [child_inj h]⟩
    · rintro ⟨_,h⟩
      obtain ⟨rfl,rfl⟩ := List.cons.inj h
      exact ⟨rfl,rfl⟩

lemma Carried.more (h : Carried T c R R') (o : Origin c d w d₀ w₀) :
    Carried T c (Hughes.more R d₀ w₀) (Hughes.more R' d w) := fun m o' =>
  or_congr (h m o') (origin_iff o' o)

/-- An end at a pending cut of T comes from an end at the connective with the old name. -/
lemma place_append (t : Turn S T c D θ g) (o : Origin c d w d₀ w₀) {u : Token S.X.ι} (a : ¬ D u)
    {s : Bool} {p : Path} (h : T.X.loc (g u) = (d,s :: (w ++ p))) :
    S.X.loc u = (d₀,s :: (w₀ ++ p)) := by
  obtain ⟨q,e,⟨_,rfl,rfl⟩|⟨b,rfl,rfl⟩⟩ := t.place o a h
  · exact e
  · exact e

/-- The pending connective above an end, with its old name. -/
lemma pending_origin (t : Turn S T c D θ g) (top : R c []) (car : Carried T c R R') (m : d ∈ T.cuts)
    {u : Token S.X.ι} (a : ¬ D u) {s : Bool} {p : Path} (h : T.X.loc (g u) = (d,s :: p)) :
    ∃ e₀ p₀, e₀ ∈ S.cuts ∧ S.X.loc u = (e₀,s :: p₀) ∧
      Origin c d (pending (R' d) p) e₀ (pending (R e₀) p₀) := by
  by_cases k : ∃ b, d = child c b
  · obtain ⟨b,rfl⟩ := k
    refine ⟨c,b :: p,t.here,place_append t (w:=[]) (w₀:=[b]) (.inr ⟨b,rfl,rfl,rfl⟩) a h,
      .inr ⟨b,rfl,rfl,?_⟩⟩
    have e : R' (child c b) = fun w => R c (b :: w) :=
      funext fun w => propext (car m (.inr ⟨b,rfl,rfl,rfl⟩))
    rw [pending,ite_eq_left top,e]
  · push Not at k
    obtain ⟨m',n⟩ := (t.cuts k).mp m
    have e : R' d = R d := funext fun w => propext (car m (.inl ⟨n,k,rfl,rfl⟩))
    exact ⟨d,p,m',place_append t (w:=[]) (w₀:=[]) (.inl ⟨n,k,rfl,rfl⟩) a h,
      .inl ⟨n,k,rfl,by rw [e]⟩⟩

lemma origin_old {e₀ : Addr} {v v₀ v' : Path} (o : Origin c d v e₀ v₀) (o' : Origin c d v' d₀ w₀) :
    e₀ = d₀ := by
  rcases o with ⟨a,b,rfl,rfl⟩|⟨i,rfl,rfl,rfl⟩ <;> rcases o' with ⟨a',b',rfl,rfl⟩|⟨j,h,rfl,rfl⟩
  · rfl
  · exact (b j h).elim
  · exact (b' i rfl).elim
  · rfl

/-- Links with the same name hang together. -/
lemma tied_same (t : Turn S T c D θ g) (o : Origin c d w d₀ w₀) {k l} (h : θ k = θ l) :
    Relation.EqvGen (Tied S R d₀ w₀) k l := by
  rcases t.same h with rfl|⟨u,v,rfl,rfl,a,b⟩
  · exact .refl _
  · obtain ⟨s,hu⟩ := t.flat a
    obtain ⟨s',hv⟩ := t.flat b
    refine .rel _ _ (.port t.here hu hv rfl ?_)
    rintro ⟨rfl,h⟩
    rcases o with ⟨n,_,e,_⟩|⟨b,_,_,rfl⟩
    · exact n e.symm
    · cases h

lemma tied_back (t : Turn S T c D θ g) (top : R c []) (car : Carried T c R R')
    (o : Origin c d w d₀ w₀) {x y} (h : Tied T R' d w x y) :
    ∃ k l, θ k = x ∧ θ l = y ∧ Relation.EqvGen (Tied S R d₀ w₀) k l := by
  cases h with
  | @edge x y h n =>
    obtain ⟨u,a,rfl⟩ := t.sur x
    obtain ⟨v,b,rfl⟩ := t.sur y
    refine ⟨u.1,v.1,(t.link a).symm,(t.link b).symm,?_⟩
    rcases t.shape a with ⟨p,q,e⟩|⟨_,_,_,_,f,r⟩
    · rw [e,t.cuts q] at n
      have n : (S.X.loc u).1 ∉ S.cuts := fun h => n ⟨h,p⟩
      exact .rel _ _ (.edge ((t.adj a b n).mp h) n)
    · rw [f] at n; exact (n r).elim
  | @port x y e s s' p q m h k j n =>
    obtain ⟨u,a,rfl⟩ := t.sur x
    obtain ⟨v,b,rfl⟩ := t.sur y
    refine ⟨u.1,v.1,(t.link a).symm,(t.link b).symm,.rel _ _ ?_⟩
    obtain ⟨e₀,p₀,m₀,hu,o₁⟩ := pending_origin t top car m a h
    obtain ⟨e₁,q₀,_,hv,o₂⟩ := pending_origin t top car m b k
    obtain rfl := origin_old o₁ o₂
    refine .port m₀ hu hv ((origin_iff o₁ o₂).mp ⟨rfl,j⟩).2 fun x => ?_
    exact n ((origin_iff o₁ o).mpr x)

lemma conn_back (t : Turn S T c D θ g) (top : R c []) (car : Carried T c R R')
    (o : Origin c d w d₀ w₀) {x y} (h : Relation.EqvGen (Tied T R' d w) x y) :
    ∀ k l, θ k = x → θ l = y → Relation.EqvGen (Tied S R d₀ w₀) k l := by
  induction h with
  | rel x y h =>
    rintro k l rfl rfl
    obtain ⟨k',l',e,e',h⟩ := tied_back t top car o h
    exact .trans _ _ _ (tied_same t o e.symm) (.trans _ _ _ h (tied_same t o e'))
  | refl x => rintro k l rfl h; exact tied_same t o h.symm
  | symm x y _ ih => exact fun k l e e' => .symm _ _ (ih l k e' e)
  | trans x y z _ _ i j =>
    intro k l e e'
    obtain ⟨u,a,h⟩ := t.sur (y,false)
    have h : θ u.1 = y := (t.link a).symm.trans (congrArg Prod.fst h)
    exact .trans _ _ _ (i k u.1 e h) (j u.1 l h e')

lemma apart_next (t : Turn S T c D θ g) (top : R c []) (car : Carried T c R R')
    (o : Origin c d w d₀ w₀) (h : Apart S R d₀ w₀) : Apart T R' d w := by
  intro x y s s' p q hx hy r
  obtain ⟨u,a,rfl⟩ := t.sur x
  obtain ⟨v,b,rfl⟩ := t.sur y
  obtain ⟨z,h⟩ := h (place_append t o a hx) (place_append t o b hy)
    (conn_back t top car o r u.1 v.1 (t.link a).symm (t.link b).symm)
  exact ⟨z,fun i j p' q' hp hq => (h hp hq).imp id fun n k => n (t.back a b k)⟩

/-- The plan for the inputs is a plan for the next state. -/
theorem Schedule.next (t : Turn S T c D θ g) (p : Schedule S R) : ∀ {R'}, R c [] → Carried T c R R' →
    Schedule T R' := by
  induction p with
  | done h =>
    intro R' top car
    refine .done fun x d s p q m hx => ?_
    obtain ⟨u,a,rfl⟩ := t.sur x
    obtain ⟨d₀,p₀,o,m₀⟩ := origin_of t m p
    exact (car m o).mpr (h u d₀ s p₀ q m₀ (place_append t o a hx))
  | @step R d w u s p m h up n a _ ih =>
    intro R' top car
    have alive : ¬ D u := by
      intro x
      have e : d = c := (congrArg Prod.fst h).symm.trans ((t.dead x).mpr x)
      obtain ⟨s',f⟩ := t.flat x
      have := (List.cons.inj (congrArg Prod.snd (h.symm.trans f))).2
      obtain ⟨rfl,_⟩ := List.append_eq_nil_iff.mp this
      exact n (e ▸ top)
    rcases t.shape alive with ⟨x,y,e⟩|⟨s',b,p',e,f,k⟩
    · rw [h] at x y e
      have md : d ∈ T.cuts := (t.cuts y).mpr ⟨m,x⟩
      have o (v : Path) : Origin c d v d v := .inl ⟨x,y,rfl,rfl⟩
      exact .step md e (fun v b q j => (car md (o v)).mpr (up v b q j)) (mt (car md (o w)).mp n)
        (apart_next t top car (o w) a) (ih (.inl top) (car.more (o w)))
    · obtain ⟨rfl,j⟩ := Prod.mk.inj (h.symm.trans e)
      have j := (List.cons.inj j).2
      cases w with
      | nil => exact (n top).elim
      | cons b' w =>
        have j₂ : w ++ p = p' := (List.cons.inj j).2
        obtain rfl : b' = b := (List.cons.inj j).1
        rw [← j₂] at f
        have o (v : Path) : Origin d (child d b') v d (b' :: v) := .inr ⟨b',rfl,rfl,rfl⟩
        exact .step k f (fun v b q j => (car k (o v)).mpr (up (b' :: v) b q (by rw [j]; rfl)))
          (mt (car k (o w)).mp n) (apart_next t top car (o w) a) (ih (.inl top) (car.more (o w)))

/-! ## The planned run -/

/-- At the start the condition at a cut is the one of `CleanAt`. -/
lemma Apart.ready (h : Firm S) (a : Apart S untouched c []) : Ready S c := by
  refine ⟨h,fun u v s t p q hu hv r => a hu hv ?_⟩
  have deep (u : Token S.X.ι) (m : (S.X.loc u).1 ∈ S.cuts) :
      ∃ s p, S.X.loc u = ((S.X.loc u).1,s :: p) := by
    obtain ⟨A,k⟩ := h.ok.cut _ m
    obtain ⟨p,l,w⟩ := (S.X.leaf u).at_root k rfl
    obtain ⟨b,q,rfl,_⟩ := spot_conj.mp w
    exact ⟨b,q,l⟩
  clear hu hv
  generalize u.1 = x, v.1 = y at r
  induction r with
  | rel k l h =>
    refine .rel _ _ ?_
    cases h with
    | edge h n => exact .edge h n
    | @cut u v e m n =>
      obtain ⟨s,p,hu⟩ := deep u m
      obtain ⟨t,q,hv⟩ := deep v (e ▸ m)
      rw [← e] at hv
      exact .port m hu hv (by rw [pending_untouched,pending_untouched]) fun x => n x.1
    | port _ _ b => exact b.elim
  | refl => exact .refl _
  | symm _ _ _ h => exact .symm _ _ h
  | trans _ _ _ _ _ h k => exact .trans _ _ _ h k

lemma carried_untouched : Carried T c (more untouched c []) untouched := by
  intro d w d₀ w₀ _ o
  refine iff_of_false id fun h => ?_
  rcases h with h|⟨e,h⟩
  · exact h
  · rcases o with ⟨n,_,e',_⟩|⟨b,_,_,e'⟩
    · exact n (e'.symm.trans e)
    · rw [h] at e'; cases e'

/-- The run that follows a plan duplicates nothing. -/
theorem Schedule.run {Ω : ASeq} {S : State} (h : Firm S) (ne : Nonempty S.X.ι) (e : S.rest = Ω)
    (p : Schedule S untouched) : ∃ Z : Annals Ω, Early S Z ∧ ∃ ν f, Threads S (ofAnnals Z) ν f := by
  induction k : S.weight using Nat.strong_induction_on generalizing S with
  | _ k ih =>
  subst k
  by_cases n : S.cuts = ∅
  · obtain rfl : S.Γ = Ω := (State.rest_empty n).symm.trans e
    have i := (ofAnnals_proof S.X ne h.lift).symm
    exact ⟨_,⟨S,.refl,⟨n,h.lift⟩,i⟩,threads_done n i⟩
  · cases p with
    | done f =>
      obtain ⟨c,m⟩ := Finset.nonempty_iff_ne_empty.mpr n
      obtain ⟨A,k⟩ := h.ok.cut c m
      obtain ⟨q,a,w⟩ := spot_exists (conj A A.dual)
      obtain ⟨b,q,rfl,w'⟩ := spot_conj.mp w
      obtain ⟨u,l⟩ := (h.lone c m _ k).all w
      exact (f u c b [] q m l).elim
    | @step _ c w u s q m hu up _ a k =>
      obtain rfl : w = [] := by
        cases w with
        | nil => rfl
        | cons b w => exact (up [] b w rfl).elim
      have g := a.ready h
      obtain ⟨S',r⟩ := progress h.ok m
      have st : Reduce S S' := ⟨c,m,r⟩
      obtain ⟨T,run,e₁,e₂,_,iso⟩ := collect_run S'
      obtain ⟨Γ',K',X'⟩ := S'
      obtain ⟨Γ₂,K₂,Y⟩ := T
      cases e₁; cases e₂
      obtain ⟨f,D,θ,g',t⟩ := firm_step g m r iso
      have rest : (⟨Γ',K',Y⟩ : State).rest = Ω := ((Step.ok (.inl st) h.ok).2).trans e
      have less : (⟨Γ',K',Y⟩ : State).weight < S.weight := by
        have w : (⟨Γ',K',Y⟩ : State).weight + 1 = S.weight := r.weight h.ok m
        omega
      obtain ⟨Z,⟨v,r',q⟩,ν,f',w⟩ := ih _ less f (ne.map θ) rest
        (k.next t (.inr ⟨rfl,rfl⟩) carried_untouched) rfl
      refine ⟨Z,⟨v,.head (.inr ⟨h.lift,st⟩) (.trans ?_ r'),q⟩,_,_,t.threads w⟩
      exact Relation.ReflTransGen.mono (fun _ _ => .inl) _ _ run

variable {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula} {P : Annals Γ} {Q : Annals Δ}

/-- The connectives of the cut formula have an order in which no step shares a link. -/
def Ordered (f : Compound.Frame Γ Δ Ω i j A) (P : Annals Γ) (Q : Annals Δ) : Prop :=
  ∃ c, ∃ h : Clear Ω c, Schedule (start f h (ofAnnals P) (ofAnnals Q)) untouched

/-- If the inputs are Mix-free, use every leaf of the cut formula once and have such an order,
then early collection reaches the result of G8b. -/
theorem ordered_contact (f : Compound.Frame Γ Δ Ω i j A) (tP : Compound.Target Γ)
    (tQ : Compound.Target Δ) (inc : Perm.Incomp Ω) (hP : StrongAt P 0) (hQ : StrongAt Q 0)
    (o : OnceEach P Q i j A) (k : Ordered f P Q) :
    ∃ Z, EliminateEarly f P Q Z ∧ Compound.Reduce f P Q Z := by
  obtain ⟨c,h,k⟩ := k
  have firm := start_firm f h hP hQ o
  have ne : Nonempty (start f h (ofAnnals P) (ofAnnals Q)).X.ι := (ofAnnals_live P).map .inl
  obtain ⟨Z,e,ν,g,t⟩ := k.run firm ne (start_rest h)
  have J := joined_of t
  obtain ⟨Z',r⟩ := Compound.reduce_total f tP tQ inc
    ((Examples.strong_links tP.inc P 0).mp hP).2.1 ((Examples.strong_links tQ.inc Q 0).mp hQ).2.1
  refine ⟨Z,⟨c,h,e⟩,?_⟩
  by_cases l : ∃ x s, A = lit x s
  · obtain ⟨x,s,rfl⟩ := l
    exact (mixfree_agreement hP hQ h Z).mp ((early_literal hP hQ h Z).mp ⟨c,h,e⟩)
  have big : Compound.Large Compound.graphs i j P Q Z' := by
    cases A with
    | lit x s => exact (l ⟨x,s,rfl⟩).elim
    | conj | disj => exact r
  obtain ⟨_,_,J'⟩ := large_joined f h (single_of_lone f.first o.1) (single_of_lone f.second o.2) big
  exact (Compound.reduce_congr (Image.iso_refl _) (Image.iso_refl _)
    (ofAnnals_iso.mp (J.unique (encode_lone f h o) cut_at J'))).mpr r

end PWS.LKStar.Hughes
