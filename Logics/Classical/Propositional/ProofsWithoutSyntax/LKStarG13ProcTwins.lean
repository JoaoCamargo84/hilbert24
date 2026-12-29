import ProofsWithoutSyntax.LKStarG13ProcParts

/-!
# G13 I3: merging twins

LK*W and LK* have no contraction of ⊤, so equal singletons are merged. In the early procedure this may
happen between any two steps of collection. `runs_change`: at a cut on a literal, ⊤ or ⊥ the order does
not matter. The results with merging are the results without it, after one vertex of each class of twins
has been kept, as in the relation `Collapse` of G7e.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G13.Proc

open PWS.LKStar.Formula PWS.LKStar.Hughes
open PWS.LKStar.Hughes.Linking
open PWS.LKStar.Perm (Addr ASeq)

variable {Γ Δ Θ : ASeq} {X : Linking Γ} {Y : Linking Θ} {R : Set Addr} {K J : Set X.ι} {s t u : State}
  {c : Addr} {r : Rule} {thin : Bool}

/-! ## Representatives -/

/-- Two ⊤-axioms at the same leaf with the same neighbours among the links of J. -/
structure TwinIn (X : Linking Γ) (J : Set X.ι) (k l : X.ι) : Prop where
  name : X.name k = 0
  loc : X.loc (k,false) = X.loc (l,false)
  adj : ∀ u : Token X.ι, u.1 ∈ J → (X.C.Adj (k,false) u ↔ X.C.Adj (l,false) u)

/-- K keeps every link that is no garbage, up to twins. -/
def Reps (thin : Bool) (X : Linking Γ) (K : Set X.ι) : Prop := ∀ k ∈ X.hub, ∃ l ∈ K,
  l ∈ X.hub ∧ (k = l ∨ (thin = true ∧ TwinIn X X.hub k l))

lemma reps_all : Reps thin X Set.univ := fun k m => ⟨k,trivial,m,.inl rfl⟩

lemma name_at {X Y : Linking Γ} {k : X.ι} {l : Y.ι} (e : X.loc (k,false) = Y.loc (l,false)) :
    X.name k = Y.name l := by
  have a := X.leaf (k,false)
  rw [e] at a
  simpa [PWS.LKStar.Graph.litLabel] using leaf_unique a (Y.leaf (l,false))

lemma TwinIn.other {k l : X.ι} (t : TwinIn X J k l) : X.name l = 0 :=
  (name_at t.loc).symm.trans t.name

section Spare
variable (g : Spares R Γ) (h : Open R X)
include g h

lemma no_last {k : X.ι} (e : X.name k = 0) {v : Token X.ι} : ¬ X.C.Adj (k,true) v := fun a =>
  spare_alone g (h k e) (X.hom a)

lemma rep_adj {k l : X.ι} (t : k = l ∨ (thin = true ∧ TwinIn X X.hub k l)) (b : Bool)
    {u : Token X.ι} (m : u.1 ∈ X.hub) : X.C.Adj (k,b) u ↔ X.C.Adj (l,b) u := by
  rcases t with rfl|⟨_,t⟩
  · exact Iff.rfl
  · cases b with
    | false => exact t.adj u m
    | true => exact iff_of_false (no_last g h t.name) (no_last g h t.other)

lemma reps_lifts (a : Reps thin X K) : X.Lifts (K ∩ X.hub) := by
  rintro u ⟨_,mu⟩ y r
  obtain ⟨⟨k,b⟩,mv,d,o⟩ := X.lifts_hub mu r
  obtain ⟨l,ml,hl,t⟩ := a k mv
  refine ⟨(l,b),⟨ml,hl⟩,((rep_adj g h t b mu).mp d.symm).symm,?_⟩
  rcases t with rfl|⟨_,t⟩
  · exact o
  · cases b with
    | false => rw [← t.loc]; exact o
    | true => exact (no_last g h t.name d.symm).elim

lemma reps_hub (a : Reps thin X K) (k : K) : k ∈ (X.keep K).hub ↔ k.val ∈ X.hub := by
  constructor
  · rintro ⟨J,l,m⟩
    exact ⟨_,pull_lifts.mp l,k,m,rfl⟩
  · intro m
    refine ⟨{l | l.val ∈ X.hub},pull_lifts.mpr ?_,m⟩
    convert reps_lifts g h a using 1
    ext l
    exact ⟨fun ⟨⟨_,n⟩,o,e⟩ => e ▸ ⟨n,o⟩,fun ⟨n,o⟩ => ⟨⟨l,n⟩,o,rfl⟩⟩

lemma reps_merge (a : Reps true X K) {k l : K} (t : Twin (X.keep K) k l) (n : k ≠ l) :
    Reps true X (K \ {k.val}) := by
  intro q m
  obtain ⟨p,mp,hp,w⟩ := a q m
  by_cases e : p = k.val
  · subst e
    have hk := (reps_hub g h a k).mpr hp
    have hl := (reps_hub g h a l).mp (twin_hub g (h.keep K) t hk)
    have w' : TwinIn X X.hub k.val l.val := by
      refine ⟨t.name,t.loc,?_⟩
      rintro ⟨u,b⟩ mu
      obtain ⟨v,mv,hv,x⟩ := a u mu
      have one := rep_adj g h x b (u:=(k.val,false)) hp
      have two := rep_adj g h x b (u:=(l.val,false)) hl
      have mid : X.C.Adj (k.val,false) (v,b) ↔ X.C.Adj (l.val,false) (v,b) := t.adj (⟨v,mv⟩,b)
      rw [X.C.adj_comm,one,X.C.adj_comm,mid,X.C.adj_comm,← two,X.C.adj_comm]
    refine ⟨l.val,⟨l.property,fun e => n (Subtype.ext e.symm)⟩,hl,.inr ⟨rfl,?_⟩⟩
    rcases w with rfl|⟨_,w⟩
    · exact w'
    · exact ⟨w.name,w.loc.trans w'.loc,fun u m => (w.adj u m).trans (w'.adj u m)⟩
  · exact ⟨p,⟨mp,e⟩,hp,w⟩

lemma reps_collect (a : Reps thin X K) {i : K} (f : (X.keep K).Fails Set.univ i) :
    Reps thin X (K \ {i.val}) := by
  intro q m
  obtain ⟨p,mp,hp,w⟩ := a q m
  refine ⟨p,⟨mp,?_⟩,hp,w⟩
  rintro rfl
  obtain ⟨J,l,o⟩ := (reps_hub g h a i).mpr hp
  obtain ⟨b,y,r,all⟩ := f
  obtain ⟨v,_,d,x⟩ := l (u:=(i,b)) o r
  exact x (all v trivial d)

end Spare

/-! ## Collecting and merging -/

/-- t is s with only the links of a set K of representatives. -/
def Cleaned (thin : Bool) (s t : State) : Prop := t.Γ = s.Γ ∧ t.cuts = s.cuts ∧
  ∃ K, Reps thin s.X K ∧ (s.X.keep K).Iso t.X

lemma keep_all (X : Linking Γ) : (X.keep Set.univ).Iso X :=
  ⟨Equiv.Set.univ _,fun _ _ => Iff.rfl,fun _ => rfl⟩

lemma cleaned_refl (s : State) : Cleaned thin s s := ⟨rfl,rfl,_,reps_all,keep_all _⟩

/-- To delete one more link. -/
lemma keep_less (e : K ≃ Y.ι) (a : ∀ u v, (X.keep K).C.Adj u v ↔ Y.C.Adj (e u.1,u.2) (e v.1,v.2))
    (b : ∀ u, Y.loc (e u.1,u.2) = (X.keep K).loc u) (k : K) {Z : Linking Δ}
    (z : (Y.keep {e k}ᶜ).Iso Z) : (X.keep (K \ {k.val})).Iso Z := by
  let φ : (K \ {k.val} : Set X.ι) ≃ ({e k}ᶜ : Set Y.ι) :=
    { toFun := fun l => ⟨e ⟨l.val,l.property.1⟩,fun q =>
        l.property.2 (congrArg Subtype.val (e.injective q))⟩
      invFun := fun l => ⟨(e.symm l.val).val,(e.symm l.val).property,fun q => l.property
        (e.symm_apply_eq.mp (Subtype.ext q))⟩
      left_inv := fun l => Subtype.ext
        (congrArg (fun z : K => z.val) (e.symm_apply_apply ⟨l.val,l.property.1⟩))
      right_inv := fun l => Subtype.ext (e.apply_symm_apply l.val) }
  have i : (X.keep (K \ {k.val})).Iso (Y.keep {e k}ᶜ) := ⟨φ,fun u v => a (⟨u.1.val,_⟩,u.2)
    (⟨v.1.val,_⟩,v.2),fun u => b (⟨u.1.val,_⟩,u.2)⟩
  exact i.trans z

section Clean
variable (g : Spares R s.Γ) (h : Open R s.X)
include g h

lemma cleaned_collect (a : Cleaned thin s t) (k : Collects t u) : Cleaned thin s u := by
  obtain ⟨Θ,C,Y⟩ := t
  obtain ⟨out,cuts,K,r,⟨e,a,b⟩⟩ := a
  cases out
  cases cuts
  obtain ⟨out,cuts,i,f,z⟩ := k
  obtain ⟨i,rfl⟩ := e.surjective i
  refine ⟨out,cuts,_,reps_collect g h r (i:=i) ?_,keep_less e a b i z⟩
  obtain ⟨x,y,d,all⟩ := f
  refine ⟨x,y,by rw [← b]; exact d,fun v _ o => ?_⟩
  have := all (e v.1,v.2) trivial ((a _ _).mp o)
  rwa [b] at this

lemma cleaned_merge (a : Cleaned true s t) (k : Merges t u) : Cleaned true s u := by
  obtain ⟨Θ,C,Y⟩ := t
  obtain ⟨out,cuts,K,r,⟨e,a,b⟩⟩ := a
  cases out
  cases cuts
  obtain ⟨out,cuts,k,l,n,w,z⟩ := k
  obtain ⟨k,rfl⟩ := e.surjective k
  obtain ⟨l,rfl⟩ := e.surjective l
  refine ⟨out,cuts,_,reps_merge g h r (k:=k) (l:=l) ⟨?_,?_,?_⟩ (fun q => n (q ▸ rfl)),
    keep_less e a b k z⟩
  · exact (name_at (b (k,false)).symm).trans w.name
  · exact (b (k,false)).symm.trans (w.loc.trans (b (l,false)))
  · exact fun v => (a (k,false) v).trans ((w.adj (e v.1,v.2)).trans (a (l,false) v).symm)

end Clean

/-! ## One atomic cut -/

lemma cleaned_step (g : Good R s) (a : Cleaned thin s t) (n : t.cuts = ∅) (h : Eager r thin t u) :
    Cleaned thin s u := by
  rcases h with ⟨_,c,m,_⟩|h|⟨e,h⟩
  · rw [n] at m; exact (Finset.notMem_empty c m).elim
  · exact cleaned_collect g.root g.opened a h
  · subst e; exact cleaned_merge g.root g.opened a h

/-- The reduction of an atomic cut leaves no new cut. -/
lemma atomic_out {x : ℕ} {b : Bool} (e : s.Γ c = some (conj (lit x b) (lit x (!b))))
    (h : CutBy r s c t) : t.cuts = s.cuts.erase c := by
  rcases h with ⟨h,_⟩|⟨_,_,_,cuts,_⟩
  · cases h with
    | orAnd A B f k => cases Option.some.inj (e.symm.trans k)
    | andOr A B f k => cases Option.some.inj (e.symm.trans k)
    | literal x b' side k out cuts iso => exact cuts
  · exact cuts

lemma rush_clean (g : Good R s) (n : s.cuts = ∅) (h : Rush r thin s t) : Cleaned thin s t := by
  induction h with
  | refl => exact cleaned_refl s
  | tail _ k ih => exact cleaned_step g ih (ih.2.1.trans n) k

/-- A run is before its only cut, or after it. -/
def Phase (r : Rule) (thin : Bool) (s : State) (c : Addr) (t : State) : Prop :=
  Cleaned thin s t ∨ ∃ s₁ t₁, Rush r thin s s₁ ∧ Cleaned thin s s₁ ∧ Tidy thin s₁ ∧
    CutBy r s₁ c t₁ ∧ Rush r thin t₁ t

variable {x : ℕ} {b : Bool}

theorem rush_phase (g : Good R s) (m : s.cuts = {c}) (h : Rush r thin s t) :
    Phase r thin s c t := by
  induction h with
  | refl => exact .inl (cleaned_refl s)
  | @tail t u h k ih =>
    rcases ih with a|⟨s₁,t₁,q,a,d,k₁,a'⟩
    · rcases k with ⟨d,c',m',k⟩|k|⟨e',k⟩
      · rw [a.2.1,m] at m'
        obtain rfl := Finset.mem_singleton.mp m'
        exact .inr ⟨t,u,h,a,d,k,.refl⟩
      · exact .inl (cleaned_collect g.root g.opened a k)
      · subst e'; exact .inl (cleaned_merge g.root g.opened a k)
    · exact .inr ⟨s₁,t₁,q,a,d,k₁,a'.tail k⟩

/-- The state after the only cut. -/
lemma cut_good (g : Good R s) (e : s.Γ c = some (conj (lit x b) (lit x (!b))))
    (m : s.cuts = {c}) {s₁ t₁ : State} (q : Rush r thin s s₁) (a : Cleaned thin s s₁)
    (k : CutBy r s₁ c t₁) : Good R t₁ ∧ t₁.cuts = ∅ := by
  have m₁ : c ∈ s₁.cuts := by rw [a.2.1,m]; exact Finset.mem_singleton_self c
  have g₁ := (run_good (rush_run q) g).1
  exact ⟨(Step.good (thin:=thin) (.cut c m₁ k) g₁).1,by
    rw [atomic_out (by rw [a.1]; exact e) k,a.2.1,m]; simp⟩

/-- Collect and merge as long as possible. -/
theorem settles (r : Rule) (thin : Bool) (g : Good R s) :
    ∃ t, Rush r thin s t ∧ Cleaned thin s t ∧ Tidy thin t := by
  have go : ∀ t, Rush r thin s t → Cleaned thin s t →
      ∃ t, Rush r thin s t ∧ Cleaned thin s t ∧ Tidy thin t := by
    intro t
    induction t using (terminates r thin).induction with
    | _ t ih =>
    intro h a
    rcases tidy_or thin t with k|⟨u,k|⟨e,k⟩⟩
    · exact ⟨t,h,a,k⟩
    · exact ih u ⟨((run_good (rush_run h) g).1).ok,.collect k⟩ (h.tail (.collect k))
        (cleaned_collect g.root g.opened a k)
    · subst e
      exact ih u ⟨((run_good (rush_run h) g).1).ok,.merge rfl k⟩ (h.tail (.merge rfl k))
        (cleaned_merge g.root g.opened a k)
  exact go s .refl (cleaned_refl s)

/-- K has exactly one of two twins and no garbage. -/
structure Chosen (thin : Bool) (X : Linking Γ) (K : Set X.ι) : Prop where
  reps : Reps thin X K
  sub : K ⊆ X.hub
  plain : thin = true → ∀ k l, Twin (X.keep K) k l → k = l

lemma cleaned_tidy (a : Cleaned thin s t) (k : Tidy thin t) :
    ∃ K, Chosen thin s.X K ∧ (s.X.keep K).Iso t.X := by
  obtain ⟨Θ,C,Y⟩ := t
  obtain ⟨out,cuts,K,r,i⟩ := a
  cases out
  cases cuts
  have k' : Tidy thin ⟨s.Γ,s.cuts,s.X.keep K⟩ := tidy_alike (Hughes.Alike.of_iso i.symm) k
  exact ⟨K,⟨r,fun q m => ⟨K,keep_lifts.mp k'.1,m⟩,k'.2⟩,i⟩

/-- No twins are left when the garbage is collected. -/
def Fine (X : Linking Γ) : Prop := ∀ k ∈ X.hub, ∀ l ∈ X.hub, TwinIn X X.hub k l → k = l

lemma chosen_hub (h : Chosen thin X K) (f : thin = true → Fine X) : K = X.hub := by
  refine Set.Subset.antisymm h.sub fun k m => ?_
  obtain ⟨l,ml,hl,rfl|⟨e,t⟩⟩ := h.reps k m
  · exact ml
  · rwa [f e k m l hl t]

lemma cleaned_core (f : thin = true → Fine s.X) (a : Cleaned thin s t) (k : Tidy thin t) :
    s.X.core.Iso t.X := by
  obtain ⟨K,h,i⟩ := cleaned_tidy a k
  obtain rfl := chosen_hub h f
  exact i

/-- Two ways of cleaning lead to the same state if no twins are left. -/
lemma same_core {thin' : Bool} (f : Fine s.X) (a : Cleaned thin s t)
    (k : Tidy thin t) (a' : Cleaned thin' s u) (k' : Tidy thin' u) : Hughes.Alike id t u := by
  have i := (cleaned_core (fun _ => f) a k).symm.trans (cleaned_core (fun _ => f) a' k')
  obtain ⟨Θ,C,Y⟩ := t
  obtain ⟨Θ',C',Y'⟩ := u
  obtain ⟨out,cuts,_⟩ := a
  obtain ⟨out',cuts',_⟩ := a'
  cases out
  cases cuts
  cases out'
  cases cuts'
  exact .of_iso i

/-- **From one way of cleaning to the other.** T is the state after the cut. -/
theorem runs_change (g : Good R s) (e : s.Γ c = some (conj (lit x b) (lit x (!b))))
    (m : s.cuts = {c}) (f : Fine s.X) (thin' : Bool) {N : Linking Θ}
    (h : LKStar.G13.Proc.Ends true r thin s N) : ∃ (T : State) (K K' : Set T.X.ι),
      Good R T ∧ T.cuts = ∅ ∧ T.rest = s.rest ∧ Chosen thin T.X K ∧ Chosen thin' T.X K' ∧
      (T.X.keep K).Iso N ∧
      LKStar.G13.Proc.Ends true r thin' s (T.X.keep K') := by
  obtain ⟨t,h,k,i⟩ := h
  rcases rush_phase g m h with a|⟨s₁,t₁,q,a,d,k₁,h₁⟩
  · have := a.2.1.symm.trans k.1
    rw [m] at this
    exact (Finset.singleton_ne_empty c this).elim
  obtain ⟨g₁,n₁⟩ := cut_good g e m q a k₁
  -- the other way to the cut
  obtain ⟨s₂,q₂,a₂,d₂⟩ := settles r thin' g
  have m₁ : c ∈ s₁.cuts := by rw [a.2.1,m]; exact Finset.mem_singleton_self c
  have o₁ := ((run_good (rush_run q) g).1).ok
  have o₂ := ((run_good (rush_run q₂) g).1).ok
  obtain ⟨t₂,k₂,w⟩ := cut_alike (same_core f a d a₂ d₂) o₁ o₂ m₁ k₁
  have k₂ : CutBy r s₂ c t₂ := k₂
  obtain ⟨g₂,n₂⟩ := cut_good g e m q₂ a₂ k₂
  have m₂ : c ∈ s₂.cuts := by rw [a₂.2.1,m]; exact Finset.mem_singleton_self c
  -- the first run again, and the second one
  obtain ⟨u,h₂,w',_,_,_⟩ := goes_alike (early:=true) w g₁.ok g₂.ok h₁
  obtain ⟨K,ch,i'⟩ := cleaned_tidy (rush_clean g₂ n₂ h₂) (tidy_alike w' k.2)
  obtain ⟨v,h₃,a₃,d₃⟩ := settles r thin' g₂
  obtain ⟨K',ch',i₃⟩ := cleaned_tidy a₃ d₃
  have rest : t₂.rest = s.rest :=
    (run_good (rush_run (q₂.tail (.cut d₂ c m₂ k₂))) g).2
  refine ⟨t₂,K,K',g₂,n₂,rest,ch,ch',?_,v,?_,⟨a₃.2.1.trans n₂,d₃⟩,i₃.symm⟩
  · exact i'.trans ((Hughes.Linking.renames_id.mp w'.iso).symm.trans i)
  · exact (q₂.tail (.cut d₂ c m₂ k₂)).trans h₃

end PWS.LKStar.G13.Proc
