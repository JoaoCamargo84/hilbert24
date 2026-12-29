import ProofsWithoutSyntax.LKStarG12OverStep
import ProofsWithoutSyntax.LKStarAgreementOrderedInvariant

/-!
# Whole runs over a state without Mix

An early run above follows the steps in place below. At the end the result covers the proof that
the steps in place reach. If both have the same number of links, then no step shared a link, and
the run is an order of the connectives as in `Ordered`.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Mass

open PWS.LKStar.Formula
open Image (Annals)
open Perm (Addr ASeq)
open Hughes hiding Joined
open Hughes.Linking
open Turn (Origin)

/-! ## Conditions before a step from those after it -/

section Prev

variable {S T : State} {c d d₀ : Addr} {D : Token S.X.ι → Prop} {θ : S.X.ι → T.X.ι}
  {g : Token S.X.ι → Token T.X.ι} {R R' : Reduced} {w w₀ : Path}

/-- An end at a connective before the step is at the connective with the new name. -/
lemma place_new (t : Turn S T c D θ g) (o : Origin c d w d₀ w₀) {u : Token S.X.ι} (a : ¬ D u)
    {s : Bool} {p : Path} (h : S.X.loc u = (d₀,s :: (w₀ ++ p))) :
    T.X.loc (g u) = (d,s :: (w ++ p)) := by
  rcases o with ⟨n,_,rfl,rfl⟩|⟨b,rfl,rfl,rfl⟩
  · rcases t.shape a with ⟨_,_,e⟩|⟨_,_,_,e,_⟩
    · exact e.trans h
    · exact (n (congrArg Prod.fst (h.symm.trans e))).elim
  · rcases t.shape a with ⟨x,_⟩|⟨s',b',p',e,f,_⟩
    · exact (x (by rw [h])).elim
    · obtain ⟨rfl,k⟩ := List.cons.inj (congrArg Prod.snd (h.symm.trans e))
      obtain ⟨rfl,rfl⟩ := List.cons.inj k
      exact f

/-- An end outside the cuts stays there. -/
lemma alive_out (t : Turn S T c D θ g) {u : Token S.X.ι} (n : (S.X.loc u).1 ∉ S.cuts) :
    ¬ D u ∧ (T.X.loc (g u)).1 ∉ T.cuts := by
  have a : ¬ D u := fun a => by
    obtain ⟨s,e⟩ := t.flat a
    exact n (by rw [e]; exact t.here)
  refine ⟨a,?_⟩
  rcases t.shape a with ⟨x,y,e⟩|⟨_,_,_,e,_⟩
  · rw [e]; exact fun h => n ((t.cuts y).mp h).1
  · exact (n (by rw [e]; exact t.here)).elim

lemma edge_new (t : Turn S T c D θ g) {u v : Token S.X.ι} (h : S.X.C.Adj u v)
    (n : (S.X.loc u).1 ∉ S.cuts) : ¬ D u ∧ ¬ D v ∧ T.X.C.Adj (g u) (g v) ∧
      (T.X.loc (g u)).1 ∉ T.cuts := by
  obtain ⟨a,a'⟩ := alive_out t n
  obtain ⟨b,_⟩ := alive_out t ((S.X.hom h).1 ▸ n)
  exact ⟨a,b,(t.adj a b n).mpr h,a'⟩

lemma tied_new (t : Turn S T c D θ g) (top : R c []) (car : Carried T c R R')
    (o : Origin c d w d₀ w₀) {k l} (h : Tied S R d₀ w₀ k l) :
    Relation.EqvGen (Tied T R' d w) (θ k) (θ l) := by
  cases h with
  | @edge u v h n =>
    obtain ⟨a,b,e,n'⟩ := edge_new t h n
    rw [← t.link a,← t.link b]
    exact .rel _ _ (.edge e n')
  | @port u v e s s' p q m h k j n =>
    by_cases a : D u
    · have b : D v := (t.dead a).mp (by
        rw [k]
        have := (t.dead a).mpr a
        rw [h] at this; exact this)
      rw [t.glue a b]; exact .refl _
    · have b : ¬ D v := fun b => a ((t.dead b).mp (by
        rw [h]
        have := (t.dead b).mpr b
        rw [k] at this; exact this))
      rw [← t.link a,← t.link b]
      refine .rel _ _ ?_
      rcases t.shape a with ⟨x,y,f⟩|⟨s₁,b₁,p₁,f,f',r₁⟩
      · rcases t.shape b with ⟨x',y',f₂⟩|⟨_,_,_,f₂,_⟩
        · rw [h] at x y f
          rw [k] at f₂
          have me : e ∈ T.cuts := (t.cuts y).mpr ⟨m,x⟩
          have Re : R' e = R e := funext fun v => propext (car me (.inl ⟨x,y,rfl,rfl⟩))
          refine .port me f f₂ (by rw [Re]; exact j) fun z => n ?_
          rw [Re] at z
          exact (origin_iff (v:=pending (R e) p) (.inl ⟨x,y,rfl,rfl⟩) o).mp z
        · rw [h] at x
          exact (x (congrArg Prod.fst (k.symm.trans f₂))).elim
      · obtain ⟨rfl,h'⟩ := Prod.mk.inj (h.symm.trans f)
        obtain ⟨rfl,rfl⟩ := List.cons.inj h'
        rcases t.shape b with ⟨x',_⟩|⟨s₂,b₂,p₂,f₂,f₂',r₂⟩
        · rw [k] at x'; exact (x' rfl).elim
        · obtain ⟨_,k'⟩ := Prod.mk.inj (k.symm.trans f₂)
          obtain ⟨rfl,rfl⟩ := List.cons.inj k'
          have Rc (b : Bool) (r : child e b ∈ T.cuts) : R' (child e b) = fun v => R e (b :: v) :=
            funext fun v => propext (car r (.inr ⟨b,rfl,rfl,rfl⟩))
          have pd (b : Bool) (p : Path) : pending (R e) (b :: p) =
              b :: pending (fun v => R e (b :: v)) p := by rw [pending,if_pos top]
          rw [pd,pd] at j
          obtain ⟨rfl,j⟩ := List.cons.inj j
          refine .port r₁ f' f₂' (by rw [Rc _ r₁]; exact j) fun z => n ?_
          rw [Rc _ r₁] at z
          rw [pd]
          exact (origin_iff (v:=pending (fun v => R e (b₁ :: v)) p₁)
            (.inr ⟨b₁,rfl,rfl,rfl⟩) o).mp z

variable (fwd : ∀ {u v : Token S.X.ι}, ¬ D u → ¬ D v → (T.X.loc (g u)).1 = (T.X.loc (g v)).1 →
  (raw S.Γ).Adj (S.X.loc u) (S.X.loc v) → (raw T.Γ).Adj (T.X.loc (g u)) (T.X.loc (g v)))
include fwd

lemma apart_prev (t : Turn S T c D θ g) (top : R c []) (car : Carried T c R R')
    (o : Origin c d w d₀ w₀) (n : ¬ R d₀ w₀) (h : Apart T R' d w) : Apart S R d₀ w₀ := by
  intro u v s s' p q hu hv r
  have alive {u : Token S.X.ι} {s p} (hu : S.X.loc u = (d₀,s :: (w₀ ++ p))) : ¬ D u := by
    intro x
    obtain ⟨s₁,e⟩ := t.flat x
    obtain ⟨rfl,k⟩ := Prod.mk.inj (hu.symm.trans e)
    obtain ⟨rfl,_⟩ := List.append_eq_nil_iff.mp (List.cons.inj k).2
    exact n top
  have a := alive hu
  have b := alive hv
  have fu := place_new t o a hu
  have fv := place_new t o b hv
  have r' : Relation.EqvGen (Tied T R' d w) (θ u.1) (θ v.1) := by
    clear hu hv a b fu fv
    generalize u.1 = x, v.1 = y at r
    induction r with
    | rel _ _ h => exact tied_new t top car o h
    | refl => exact .refl _
    | symm _ _ _ h => exact .symm _ _ h
    | trans _ _ _ _ _ h k => exact .trans _ _ _ h k
  rw [← t.link a,← t.link b] at r'
  obtain ⟨z,k⟩ := h fu fv r'
  exact ⟨z,fun x y p' q' hp hq => (k hp hq).imp id fun n e => n (fwd a b (by rw [fu,fv]) e)⟩

theorem schedule_prev (t : Turn S T c D θ g) (p : Schedule T R') :
    ∀ {R}, R c [] → Carried T c R R' → Schedule S R := by
  induction p with
  | done h =>
    intro R top car
    refine .done fun u d₀ s p q m hu => ?_
    by_cases a : D u
    · obtain ⟨s₁,e⟩ := t.flat a
      obtain ⟨rfl,k⟩ := Prod.mk.inj (hu.symm.trans e)
      obtain ⟨rfl,_⟩ := List.append_eq_nil_iff.mp (List.cons.inj k).2
      exact top
    rcases t.shape a with ⟨x,y,e⟩|⟨s₁,b,p₁,e,f,r⟩
    · rw [hu] at x y e
      have md : d₀ ∈ T.cuts := (t.cuts y).mpr ⟨m,x⟩
      exact (car md (.inl ⟨x,y,rfl,rfl⟩)).mp (h (g u) d₀ s p q md e)
    · obtain ⟨rfl,k⟩ := Prod.mk.inj (hu.symm.trans e)
      cases p with
      | nil => exact top
      | cons b' p =>
        have k : s :: b' :: (p ++ q) = s₁ :: b :: p₁ := k
        injection k with k₁ k
        injection k with k₂ k₃
        subst k₁ k₂ k₃
        exact (car r (.inr ⟨b',rfl,rfl,rfl⟩)).mp (h (g u) _ s p q r f)
  | @step R' d w x s p m hx up n a _ ih =>
    intro R top car
    obtain ⟨u,al,rfl⟩ := t.sur x
    obtain ⟨d₀,w₀,o,m₀⟩ := origin_of t m w
    have n₀ : ¬ R d₀ w₀ := mt (car m o).mpr n
    refine .step m₀ (place_append t o al hx) ?_ n₀ (apart_prev fwd t top car o n₀ a)
      (ih (.inl top) (car.more o))
    intro v b q e
    rcases o with ⟨x,y,rfl,rfl⟩|⟨b',rfl,rfl,rfl⟩
    · exact (car m (.inl ⟨x,y,rfl,rfl⟩)).mp (up v b q e)
    · cases v with
      | nil => exact top
      | cons b₁ v =>
        have e : b' :: w = b₁ :: (v ++ b :: q) := e
        injection e with e₁ e₂
        subst e₁
        exact (car m (.inr ⟨b',rfl,rfl,rfl⟩)).mp (up v b q e₂)

omit fwd in
/-- At the start the condition of `CleanAt` is the one at a cut. -/
lemma apart_of_clean (k : CleanAt S c []) : Apart S untouched c [] := by
  intro u v s s' p q hu hv r
  refine k hu hv ?_
  clear hu hv
  generalize u.1 = x, v.1 = y at r
  induction r with
  | rel _ _ h =>
    refine .rel _ _ ?_
    cases h with
    | edge h n => exact .edge h n
    | @port u v d s t p q m h k j n =>
      refine .cut (by rw [h,k]) (by rw [h]; exact m) fun e => n ⟨?_,pending_untouched p⟩
      rw [h] at e; exact e
  | refl => exact .refl _
  | symm _ _ _ h => exact .symm _ _ h
  | trans _ _ _ _ _ h k => exact .trans _ _ _ h k

/-- An order for the next state gives one that starts with the cut c. -/
theorem schedule_before (t : Turn S T c D θ g) (k : CleanAt S c []) (p : Schedule T untouched)
    {u : Token S.X.ι} {s : Bool} {q : Path} (hu : S.X.loc u = (c,s :: q)) :
    Schedule S untouched :=
  .step (w:=[]) t.here hu (fun v b q h => by simp at h) id (apart_of_clean k)
    (schedule_prev fwd t p (.inr ⟨rfl,rfl⟩) carried_untouched)

/-- A clean connective of the next state is clean before the step. -/
theorem clean_prev (t : Turn S T c D θ g) {b : Bool} (m : child c b ∈ T.cuts)
    (h : CleanAt T (child c b) w) : CleanAt S c (b :: w) := by
  have em := t.none m
  intro u v s s' p q hu hv r
  have o : Origin c (child c b) w c (b :: w) := .inr ⟨b,rfl,rfl,rfl⟩
  have fu := place_new t o (em u) hu
  have fv := place_new t o (em v) hv
  have r' : Conn T (child c b) w (θ u.1) (θ v.1) := by
    clear hu hv fu fv
    generalize u.1 = x, v.1 = y at r
    induction r with
    | rel _ _ h =>
      cases h with
      | @edge u v h n =>
        obtain ⟨a,b',e,n'⟩ := edge_new t h n
        rw [← t.link a,← t.link b']
        exact .rel _ _ (.edge e n')
      | @cut u v e r n =>
        rw [← t.link (em u),← t.link (em v)]
        rcases t.shape (em u) with ⟨x,y,f⟩|⟨_,_,_,f,_⟩
        · rcases t.shape (em v) with ⟨x',y',f'⟩|⟨_,_,_,f',_⟩
          · refine .rel _ _ (.cut (by rw [f,f']; exact e) (by rw [f]; exact (t.cuts y).mpr ⟨r,x⟩)
              (by rw [f]; exact y b))
          · exact (n (e.trans (by rw [f']))).elim
        · exact (n (by rw [f])).elim
      | @port u v s t' p q h k x =>
        rw [← t.link (em u),← t.link (em v)]
        cases p with
        | nil => cases x
        | cons a p =>
          cases q with
          | nil => cases x
          | cons a' q =>
            obtain ⟨rfl,x⟩ := x
            have pl {u : Token S.X.ι} {s p} (h : S.X.loc u = (c,s :: a :: p)) :
                T.X.loc (g u) = (child c a,s :: p) ∧ child c a ∈ T.cuts := by
              rcases t.shape (em u) with ⟨x,_⟩|⟨s₁,b₁,p₁,e,f,r⟩
              · exact (x (by rw [h])).elim
              · obtain ⟨rfl,j⟩ := List.cons.inj (congrArg Prod.snd (h.symm.trans e))
                obtain ⟨rfl,rfl⟩ := List.cons.inj j
                exact ⟨f,r⟩
            obtain ⟨fu,mu⟩ := pl h
            obtain ⟨fv,_⟩ := pl k
            by_cases ab : a = b
            · subst ab
              exact .rel _ _ (.port fu fv (x.resolve_left fun y => y rfl))
            · refine .rel _ _ (.cut (by rw [fu,fv]) (by rw [fu]; exact mu) ?_)
              rw [fu]; exact fun e => ab (child_inj e)
    | refl => exact .refl _
    | symm _ _ _ h => exact .symm _ _ h
    | trans _ _ _ _ _ h k => exact .trans _ _ _ h k
  rw [← t.link (em u),← t.link (em v)] at r'
  obtain ⟨z,k⟩ := h fu fv r'
  exact ⟨z,fun x y p' q' hp hq => (k hp hq).imp id fun n e =>
    n (fwd (em u) (em v) (by rw [fu,fv]) e)⟩

end Prev

end PWS.LKStar.G12.Mass
