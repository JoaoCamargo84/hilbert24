import ProofsWithoutSyntax.LKStarHughesThread
import ProofsWithoutSyntax.LKStarHughesTiming

/-!
# Cuts without shared links

Early collection duplicates a link if two projections of a cut formula both keep it. `Clean`
excludes this at every connective of the cut formula before any step is made. `Turn` describes
a step that duplicates nothing: the links correspond, and two links that meet at a literal cut
become one. Such a step preserves `Good`, and the final proof is the input without the cut.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Image (Annals)
open Perm (Addr ASeq)

variable {Ω : ASeq}

/-- The paths p and q leave the path w at the same place and by the same branch. -/
def Beside : Path → Path → Path → Prop
  | d :: w, a :: p, b :: q => a = b ∧ (a ≠ d ∨ Beside w p q)
  | _, _, _ => False

lemma Beside.symm {w p q : Path} (h : Beside w p q) : Beside w q p := by
  induction w generalizing p q with
  | nil => cases h
  | cons d w ih =>
    cases p with
    | nil => cases h
    | cons a p =>
      cases q with
      | nil => cases h
      | cons b q =>
        obtain ⟨rfl,h⟩ := h
        exact ⟨rfl,h.imp id ih⟩

/-! ## Links that hang together -/

/-- An edge between the links k and l that is present when the cut c has been reduced down to the
connective at w, and all cuts at w are removed. An edge at a cut joins all links at it. -/
inductive Hung (S : State) (c : Addr) (w : Path) : S.X.ι → S.X.ι → Prop
  | edge {u v} (h : S.X.C.Adj u v) (n : (S.X.loc u).1 ∉ S.cuts) : Hung S c w u.1 v.1
  | cut {u v} (e : (S.X.loc u).1 = (S.X.loc v).1) (m : (S.X.loc u).1 ∈ S.cuts)
      (n : (S.X.loc u).1 ≠ c) : Hung S c w u.1 v.1
  | port {u v s t p q} (h : S.X.loc u = (c,s :: p)) (k : S.X.loc v = (c,t :: q))
      (b : Beside w p q) : Hung S c w u.1 v.1

abbrev Conn (S : State) (c : Addr) (w : Path) : S.X.ι → S.X.ι → Prop := Relation.EqvGen (Hung S c w)

/-- Links that hang together lie on the same side of the cut formula at w, and in the same half
of it if the connective there is a conjunction. -/
def CleanAt (S : State) (c : Addr) (w : Path) : Prop :=
  ∀ ⦃u v s t p q⦄, S.X.loc u = (c,s :: (w ++ p)) → S.X.loc v = (c,t :: (w ++ q)) →
    Conn S c w u.1 v.1 → s = t ∧ ∀ ⦃a b p' q'⦄, p = a :: p' → q = b :: q' →
      a = b ∨ ¬ (raw S.Γ).Adj (S.X.loc u) (S.X.loc v)

/-- What holds before every step of early collection while no link was duplicated. -/
structure Firm (S : State) : Prop where
  ok : S.Ok
  lift : S.X.Lifts Set.univ
  whole : ∀ K : Set S.X.ι, K.Nonempty → S.X.Lifts K → K = Set.univ
  lone : ∀ c ∈ S.cuts, ∀ A, S.Γ c = some A → S.X.Lone c A

/-- What holds before every step of early collection if no link is shared. -/
structure Good (S : State) : Prop extends Firm S where
  clean : ∀ c ∈ S.cuts, ∀ w, CleanAt S c w

/-- The reduction of the cut c duplicates no link. -/
structure Ready (S : State) (c : Addr) : Prop extends Firm S where
  now : CleanAt S c []

lemma Good.ready {S : State} {c : Addr} (h : Good S) (m : c ∈ S.cuts) : Ready S c :=
  ⟨h.toFirm,h.clean c m []⟩

/-! ## Steps that duplicate nothing -/

/-- θ takes the links of S to those of T, and g the ends that remain. The ends in D disappear
together with a literal cut c. -/
structure Turn (S T : State) (c : Addr) (D : Token S.X.ι → Prop) (θ : S.X.ι → T.X.ι)
    (g : Token S.X.ι → Token T.X.ι) : Prop where
  here : c ∈ S.cuts
  dead : ∀ {u v}, D u → ((S.X.loc v).1 = c ↔ D v)
  flat : ∀ {u}, D u → ∃ s, S.X.loc u = (c,[s])
  link : ∀ {u}, ¬ D u → (g u).1 = θ u.1
  inj : ∀ {u v}, ¬ D u → ¬ D v → g u = g v → u = v
  sur : ∀ w, ∃ u, ¬ D u ∧ g u = w
  shape : ∀ {u}, ¬ D u → ((S.X.loc u).1 ≠ c ∧ (∀ b, (S.X.loc u).1 ≠ child c b) ∧
      T.X.loc (g u) = S.X.loc u) ∨
    ∃ s b p, S.X.loc u = (c,s :: b :: p) ∧ T.X.loc (g u) = (child c b,s :: p) ∧ child c b ∈ T.cuts
  same : ∀ {k l}, θ k = θ l → k = l ∨ ∃ u v, u.1 = k ∧ v.1 = l ∧ D u ∧ D v
  glue : ∀ {u v}, D u → D v → θ u.1 = θ v.1
  adj : ∀ {u v}, ¬ D u → ¬ D v → (S.X.loc u).1 ∉ S.cuts →
    (T.X.C.Adj (g u) (g v) ↔ S.X.C.Adj u v)
  cuts : ∀ {d}, (∀ b, d ≠ child c b) → (d ∈ T.cuts ↔ d ∈ S.cuts ∧ d ≠ c)
  none : ∀ {b}, child c b ∈ T.cuts → ∀ u, ¬ D u
  back : ∀ {u v}, ¬ D u → ¬ D v → (raw T.Γ).Adj (T.X.loc (g u)) (T.X.loc (g v)) →
    (raw S.Γ).Adj (S.X.loc u) (S.X.loc v)

lemma child_self {c : Addr} (b : Bool) : c ≠ child c b := fun e => by
  have := congrArg List.length e
  simp at this

lemma child_inj {c : Addr} {a b : Bool} (h : child c a = child c b) : a = b := by
  cases a <;> cases b <;> simp_all [child]

namespace Turn

variable {S T : State} {c d d₀ : Addr} {D : Token S.X.ι → Prop} {θ : S.X.ι → T.X.ι}
variable {g : Token S.X.ι → Token T.X.ι} {w w₀ : Path} {k l : S.X.ι} {x y : T.X.ι}

/-- The connective w of the cut d in T is the connective w₀ of the cut d₀ in S. -/
def Origin (c d : Addr) (w : Path) (d₀ : Addr) (w₀ : Path) : Prop :=
  d ≠ c ∧ (∀ b, d ≠ child c b) ∧ d₀ = d ∧ w₀ = w ∨ ∃ b, d = child c b ∧ d₀ = c ∧ w₀ = b :: w

lemma place (t : Turn S T c D θ g) (o : Origin c d w d₀ w₀) {u : Token S.X.ι} (a : ¬ D u) {s : Bool}
    {p : Path} (h : T.X.loc (g u) = (d,s :: p)) : ∃ q, S.X.loc u = (d₀,s :: q) ∧
      ((d₀ = d ∧ w₀ = w ∧ q = p) ∨ ∃ b, w₀ = b :: w ∧ q = b :: p) := by
  rcases t.shape a with ⟨n,m,e⟩|⟨s',b,p',e,f,_⟩
  · rw [h] at e
    rcases o with ⟨_,_,rfl,rfl⟩|⟨b,rfl,_,_⟩
    · exact ⟨p,e.symm,.inl ⟨rfl,rfl,rfl⟩⟩
    · exact (m b (congrArg Prod.fst e).symm).elim
  · rw [h] at f
    have f₁ : d = child c b := congrArg Prod.fst f
    obtain ⟨rfl,rfl⟩ := List.cons.inj (congrArg Prod.snd f)
    rcases o with ⟨_,m,_,_⟩|⟨b',h',rfl,rfl⟩
    · exact (m b f₁).elim
    · obtain rfl := child_inj (h'.symm.trans f₁)
      exact ⟨_,e,.inr ⟨b',rfl,rfl⟩⟩

lemma tie (t : Turn S T c D θ g) (o : Origin c d w d₀ w₀) (m : d ∈ T.cuts) (h : θ k = θ l) :
    Conn S d₀ w₀ k l := by
  rcases t.same h with rfl|⟨u,v,rfl,rfl,a,b⟩
  · exact .refl _
  · have hu := (t.dead a).mpr a
    have hv := (t.dead a).mpr b
    rcases o with ⟨n,_,rfl,rfl⟩|⟨b',rfl,_,_⟩
    · exact .rel _ _ (.cut (hu.trans hv.symm) (hu ▸ t.here) (by rw [hu]; exact n.symm))
    · exact (t.none m u a).elim

lemma near (t : Turn S T c D θ g) (o : Origin c d w d₀ w₀) (m : d ∈ T.cuts) (h : Hung T d w x y) :
    ∃ k l, θ k = x ∧ θ l = y ∧ Conn S d₀ w₀ k l := by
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
  | @cut x y e r n =>
    obtain ⟨u,a,rfl⟩ := t.sur x
    obtain ⟨v,b,rfl⟩ := t.sur y
    refine ⟨u.1,v.1,(t.link a).symm,(t.link b).symm,.rel _ _ ?_⟩
    rcases t.shape a with ⟨p,q,e₁⟩|⟨s,i,p,e₁,f₁,r₁⟩ <;>
      rcases t.shape b with ⟨p',q',e₂⟩|⟨s',i',p',e₂,f₂,r₂⟩
    · rw [e₁] at e r n
      rw [e₂] at e
      have r := (t.cuts q).mp r
      refine .cut e r.1 ?_
      rcases o with ⟨_,_,rfl,_⟩|⟨_,_,rfl,_⟩
      · exact n
      · exact p
    · rw [e₁,f₂] at e; exact (q i' e).elim
    · rw [e₂,f₁] at e; exact (q' i e.symm).elim
    · rw [f₁,f₂] at e
      obtain rfl := child_inj e
      rcases o with ⟨n',_,rfl,_⟩|⟨j,rfl,rfl,rfl⟩
      · exact .cut (by rw [e₁,e₂]) (by rw [e₁]; exact t.here) (by rw [e₁]; exact n'.symm)
      · refine .port e₁ e₂ ⟨rfl,.inl fun e => n ?_⟩
        rw [f₁,e]
  | @port x y s s' p q h k b' =>
    obtain ⟨u,a,rfl⟩ := t.sur x
    obtain ⟨v,b,rfl⟩ := t.sur y
    refine ⟨u.1,v.1,(t.link a).symm,(t.link b).symm,.rel _ _ ?_⟩
    obtain ⟨p',e₁,f₁⟩ := t.place o a h
    obtain ⟨q',e₂,f₂⟩ := t.place o b k
    refine .port e₁ e₂ ?_
    rcases f₁ with ⟨_,rfl,rfl⟩|⟨i,rfl,rfl⟩
    · rcases f₂ with ⟨_,_,rfl⟩|⟨i,e,rfl⟩
      · exact b'
      · exact (List.cons_ne_self _ _ e.symm).elim
    · rcases f₂ with ⟨_,e,_⟩|⟨i',e,rfl⟩
      · exact (List.cons_ne_self _ _ e).elim
      · obtain rfl := (List.cons.inj e).1
        exact ⟨rfl,.inr b'⟩

lemma conn (t : Turn S T c D θ g) (o : Origin c d w d₀ w₀) (m : d ∈ T.cuts) (h : Conn T d w x y) :
    ∀ k l, θ k = x → θ l = y → Conn S d₀ w₀ k l := by
  induction h with
  | rel x y h =>
    rintro k l rfl rfl
    obtain ⟨k',l',e,e',h⟩ := t.near o m h
    exact .trans _ _ _ (t.tie o m e.symm) (.trans _ _ _ h (t.tie o m e'))
  | refl x => rintro k l rfl h; exact t.tie o m h.symm
  | symm x y _ ih => exact fun k l e e' => .symm _ _ (ih l k e' e)
  | trans x y z _ _ i j =>
    intro k l e e'
    obtain ⟨u,a,h⟩ := t.sur (y,false)
    have h : θ u.1 = y := (t.link a).symm.trans (congrArg Prod.fst h)
    exact .trans _ _ _ (i k u.1 e h) (j u.1 l h e')

/-- No link becomes shared. -/
theorem clean (t : Turn S T c D θ g) (h : ∀ c ∈ S.cuts, ∀ w, CleanAt S c w) :
    ∀ d ∈ T.cuts, ∀ w, CleanAt T d w := by
  intro d m w x y s s' p q hx hy r
  obtain ⟨u,a,rfl⟩ := t.sur x
  obtain ⟨v,b,rfl⟩ := t.sur y
  obtain ⟨d₀,w₀,o,m₀⟩ : ∃ d₀ w₀, Origin c d w d₀ w₀ ∧ d₀ ∈ S.cuts := by
    by_cases k : ∃ b, d = child c b
    · obtain ⟨b,rfl⟩ := k; exact ⟨c,b :: w,.inr ⟨b,rfl,rfl,rfl⟩,t.here⟩
    · push Not at k
      obtain ⟨m,n⟩ := (t.cuts k).mp m
      exact ⟨d,w,.inl ⟨n,k,rfl,rfl⟩,m⟩
  obtain ⟨p',e₁,f₁⟩ := t.place o a hx
  obtain ⟨q',e₂,f₂⟩ := t.place o b hy
  have r := t.conn o m r u.1 v.1 (t.link a).symm (t.link b).symm
  have key : p' = w₀ ++ p ∧ q' = w₀ ++ q := by
    rcases f₁ with ⟨_,rfl,rfl⟩|⟨i,rfl,rfl⟩
    · rcases f₂ with ⟨_,_,rfl⟩|⟨i,e,rfl⟩
      · exact ⟨rfl,rfl⟩
      · exact (List.cons_ne_self _ _ e.symm).elim
    · rcases f₂ with ⟨_,e,_⟩|⟨i',e,rfl⟩
      · exact (List.cons_ne_self _ _ e).elim
      · obtain rfl := (List.cons.inj e).1
        exact ⟨rfl,rfl⟩
  obtain ⟨rfl,rfl⟩ := key
  obtain ⟨z,h⟩ := h _ m₀ _ e₁ e₂ r
  exact ⟨z,fun i j p' q' hp hq => (h hp hq).imp id fun n k => n (t.back a b k)⟩

end Turn

/-! ## The proof without the cuts -/

/-- Z has the ends of S outside the cuts, with their edges. Links that meet at a leaf of a cut
have the same name. -/
structure Threads (S : State) (Z : Linking Ω) (ν : S.X.ι → ℕ) (g : Token S.X.ι → Token Z.ι) :
    Prop where
  meet : ∀ {u v d b p}, d ∈ S.cuts → S.X.loc u = (d,b :: p) → S.X.loc v = (d,(!b) :: p) →
    ν u.1 = ν v.1
  loc : ∀ u, (S.X.loc u).1 ∉ S.cuts → Z.loc (g u) = S.X.loc u
  link : ∀ u v, (S.X.loc u).1 ∉ S.cuts → (S.X.loc v).1 ∉ S.cuts →
    ((g u).1 = (g v).1 ↔ ν u.1 = ν v.1)
  adj : ∀ u v, (S.X.loc u).1 ∉ S.cuts → (S.X.loc v).1 ∉ S.cuts →
    (Z.C.Adj (g u) (g v) ↔ S.X.C.Adj u v)
  inj : ∀ u v, (S.X.loc u).1 ∉ S.cuts → (S.X.loc v).1 ∉ S.cuts → g u = g v → u = v
  all : ∀ w, ∃ u, (S.X.loc u).1 ∉ S.cuts ∧ g u = w

/-- Without cuts nothing has to be done. -/
lemma threads_done {S : State} {Z : Linking Ω} (n : S.cuts = ∅) (i : S.X.Iso Z) :
    ∃ ν g, Threads S Z ν g := by
  obtain ⟨e,adj,loc⟩ := i
  have out (d : Addr) : d ∉ S.cuts := by rw [n]; exact Finset.notMem_empty d
  let f := Fintype.equivFin S.X.ι
  refine ⟨fun k => (f k).val,fun u => (e u.1,u.2),⟨fun m => (out _ m).elim,fun u _ => loc u,
    fun u v _ _ => ?_,fun u v _ _ => (adj u v).symm,fun u v _ _ h => ?_,fun w => ?_⟩⟩
  · exact e.injective.eq_iff.trans (Fin.val_injective.comp f.injective).eq_iff.symm
  · obtain ⟨a,b⟩ := Prod.mk.inj h
    exact Prod.ext (e.injective a) b
  · exact ⟨(e.symm w.1,w.2),out _,Prod.ext (e.apply_symm_apply _) rfl⟩

theorem Turn.threads {S T : State} {c : Addr} {D : Token S.X.ι → Prop} {θ : S.X.ι → T.X.ι}
    {g : Token S.X.ι → Token T.X.ι} (t : Turn S T c D θ g) {Z : Linking Ω} {ν : T.X.ι → ℕ}
    {f : Token T.X.ι → Token Z.ι} (h : Threads T Z ν f) :
    Threads S Z (ν ∘ θ) (f ∘ g) := by
  -- an end outside the cuts remains, and its place is the same
  have out {u : Token S.X.ι} (n : (S.X.loc u).1 ∉ S.cuts) : ¬ D u ∧
      T.X.loc (g u) = S.X.loc u ∧ (T.X.loc (g u)).1 ∉ T.cuts := by
    have a : ¬ D u := fun a => n ((t.dead a).mpr a ▸ t.here)
    rcases t.shape a with ⟨p,q,e⟩|⟨s,b,p,e,_⟩
    · refine ⟨a,e,?_⟩
      rw [e,t.cuts q]
      exact fun h => n h.1
    · rw [e] at n; exact (n t.here).elim
  constructor
  · intro u v d b p m hu hv
    by_cases k : ∃ w, D w
    · obtain ⟨w,k⟩ := k
      by_cases e : d = c
      · subst e
        exact congrArg ν (t.glue ((t.dead k).mp (congrArg Prod.fst hu))
          ((t.dead k).mp (congrArg Prod.fst hv)))
      · have live {u b} (hu : S.X.loc u = (d,b :: p)) : ¬ D u :=
          fun a => e ((congrArg Prod.fst hu).symm.trans ((t.dead k).mpr a))
        have at_ {u b} (hu : S.X.loc u = (d,b :: p)) : T.X.loc (g u) = (d,b :: p) ∧ d ∈ T.cuts := by
          rcases t.shape (live hu) with ⟨x,q,e'⟩|⟨_,_,_,e',_⟩
          · refine ⟨e'.trans hu,?_⟩
            rw [hu] at q
            exact (t.cuts q).mpr ⟨m,e⟩
          · exact (e (congrArg Prod.fst (hu.symm.trans e'))).elim
        have := h.meet (at_ hu).2 (at_ hu).1 (at_ hv).1
        rwa [t.link (live hu),t.link (live hv)] at this
    · push Not at k
      have key : ν (g u).1 = ν (g v).1 := by
        rcases t.shape (k u) with ⟨x,q,e⟩|⟨s,i,p',e,f',r⟩ <;>
          rcases t.shape (k v) with ⟨x',q',e'⟩|⟨s',i',p'',e',f'',r'⟩
        · rw [hu] at x q
          exact h.meet ((t.cuts q).mpr ⟨m,x⟩) (e.trans hu) (e'.trans hv)
        · rw [hu] at x; rw [hv] at e'; exact (x (congrArg Prod.fst e')).elim
        · rw [hv] at x'; rw [hu] at e; exact (x' (congrArg Prod.fst e)).elim
        · rw [hu] at e; rw [hv] at e'
          obtain ⟨_,e⟩ := Prod.mk.inj e
          obtain ⟨_,e'⟩ := Prod.mk.inj e'
          obtain ⟨rfl,rfl⟩ := List.cons.inj e
          obtain ⟨z,e'⟩ := List.cons.inj e'
          obtain ⟨rfl,rfl⟩ := List.cons.inj e'
          rw [← z] at f''
          exact h.meet r f' f''
      rwa [t.link (k u),t.link (k v)] at key
  · intro u n
    obtain ⟨_,e,m⟩ := out n
    exact (h.loc _ m).trans e
  · intro u v n n'
    obtain ⟨a,_,m⟩ := out n
    obtain ⟨b,_,m'⟩ := out n'
    refine (h.link _ _ m m').trans ?_
    rw [t.link a,t.link b]; rfl
  · intro u v n n'
    obtain ⟨a,_,m⟩ := out n
    obtain ⟨b,_,m'⟩ := out n'
    exact (h.adj _ _ m m').trans (t.adj a b n)
  · intro u v n n' e
    obtain ⟨a,_,m⟩ := out n
    obtain ⟨b,_,m'⟩ := out n'
    exact t.inj a b (h.inj _ _ m m' e)
  · intro w
    obtain ⟨x,m,rfl⟩ := h.all w
    obtain ⟨u,a,rfl⟩ := t.sur x
    refine ⟨u,fun n => ?_,rfl⟩
    rcases t.shape a with ⟨p,q,e⟩|⟨s,b,p,_,e,r⟩
    · rw [e] at m; exact m ((t.cuts q).mpr ⟨n,p⟩)
    · rw [e] at m; exact m r

end PWS.LKStar.Hughes
