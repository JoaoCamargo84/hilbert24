import ProofsWithoutSyntax.LKStarG13ProcSteps
import ProofsWithoutSyntax.LKStarHughesAlike
import ProofsWithoutSyntax.LKStarHughesCopies

/-!
# G13 I3: runs up to isomorphism and renaming

The results of the four systems, with garbage collected at any time or first, depend only on the
isomorphism class of the state and not on the addresses of its cuts (`Ends.alike`).
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G13.Proc

open PWS.LKStar.Formula PWS.LKStar.Hughes
open PWS.LKStar.Hughes.Linking
open PWS.LKStar.Perm (Addr ASeq)
open PWS.LKStar.Graph (litLabel)

variable {Γ Γ' Ω Ω' : ASeq} {ρ : Addr → Addr} {s s' t : State} {c : Addr} {r : Rule}
  {thin early : Bool}

/-! ## Twins -/

lemma name_renames {X : Linking Γ} {X' : Linking Γ'} (m : Match X X')
    (d : ∀ u, X'.loc (m.tok u) = ren ρ (X.loc u)) (root : ∀ z, Γ z ≠ none → Γ' (ρ z) = Γ z)
    (k : X.ι) : X'.name (m.e k) = X.name k := by
  obtain ⟨F,e,p⟩ := id (X.leaf (k,false))
  have a : Leaf Γ' (ren ρ (X.loc (k,false))) (litLabel X.name (k,false)) :=
    ⟨F,(root _ (by rw [e]; simp)).trans e,p⟩
  have b := X'.leaf (m.tok (k,false))
  rw [d] at b
  have q := leaf_unique b a
  simpa [litLabel,Match.tok] using q

lemma twin_renames {X : Linking Γ} {X' : Linking Γ'} (m : Match X X')
    (d : ∀ u, X'.loc (m.tok u) = ren ρ (X.loc u)) (root : ∀ z, Γ z ≠ none → Γ' (ρ z) = Γ z)
    (inj : ∀ z w, Γ z ≠ none → Γ w ≠ none → ρ z = ρ w → z = w) (k l : X.ι) :
    Twin X k l ↔ Twin X' (m.e k) (m.e l) := by
  have loc : X.loc (k,false) = X.loc (l,false) ↔
      X'.loc (m.e k,false) = X'.loc (m.e l,false) := by
    have a := d (k,false)
    have b := d (l,false)
    change X'.loc (m.e k,false) = _ at a
    change X'.loc (m.e l,false) = _ at b
    rw [a,b]
    constructor
    · intro e; rw [e]
    · intro e
      have e₁ := congrArg (fun q : Loc => q.1) e
      have e₂ := congrArg (fun q : Loc => q.2) e
      exact Prod.ext (inj _ _ (X.leaf _).live (X.leaf _).live e₁) e₂
  have adj : (∀ u, X.C.Adj (k,false) u ↔ X.C.Adj (l,false) u) ↔
      ∀ u, X'.C.Adj (m.e k,false) u ↔ X'.C.Adj (m.e l,false) u := by
    constructor
    · intro h ⟨u,b⟩
      obtain ⟨u,rfl⟩ := m.e.surjective u
      exact (m.adj (k,false) (u,b)).symm.trans ((h (u,b)).trans (m.adj (l,false) (u,b)))
    · intro h u
      exact (m.adj (k,false) u).trans ((h _).trans (m.adj (l,false) u).symm)
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨(name_renames m d root k).trans a,loc.mp b,adj.mp c⟩
  · rintro ⟨a,b,c⟩
    exact ⟨(name_renames m d root k).symm.trans a,loc.mpr b,adj.mpr c⟩

/-! ## Steps -/

lemma erase_alike (a : Alike ρ s s') (o : s.Ok) (o' : s'.Ok) (m : c ∈ s.cuts)
    {Y : Linking (Function.update s.Γ c none)} {Y' : Linking (Function.update s'.Γ (ρ c) none)}
    (iso : Y.Renames ρ Y') :
    Alike ρ ⟨_,s.cuts.erase c,Y⟩ ⟨_,s'.cuts.erase (ρ c),Y'⟩ := by
  have w := a.follows o o' m
  have old {z} (n : Function.update s.Γ c none z ≠ none) : z ≠ c ∧ s.Γ z ≠ none := by
    by_cases e : z = c
    · subst e; simp at n
    · exact ⟨e,by rwa [Function.update_of_ne e] at n⟩
  refine ⟨?_,?_,?_,?_,iso⟩
  · intro z n
    obtain ⟨e,k⟩ := old n
    dsimp only
    rw [Function.update_of_ne e,Function.update_of_ne (mt (w.only z k).mp e)]
    exact a.root z k
  · intro z y n k
    exact a.inj z y (old n).2 (old k).2
  · intro d k
    exact a.down d (Finset.mem_of_mem_erase k)
  · intro d
    simp only [Finset.mem_erase]
    constructor
    · rintro ⟨n,k⟩
      obtain ⟨e,k',rfl⟩ := (a.cuts d).mp k
      exact ⟨e,⟨fun q => n (q ▸ rfl),k'⟩,rfl⟩
    · rintro ⟨e,⟨n,k⟩,rfl⟩
      exact ⟨mt (w.only e (o.live k)).mp n,(a.cuts _).mpr ⟨e,k,rfl⟩⟩

theorem cut_alike (a : Alike ρ s s') (o : s.Ok) (o' : s'.Ok) (m : c ∈ s.cuts)
    (h : CutBy r s c t) : ∃ t', CutBy r s' (ρ c) t' ∧ Alike ρ t t' := by
  have same := a.root c (o.live m)
  cases h with
  | usual h n =>
    obtain ⟨t',k,b⟩ := a.cut o o' m h
    exact ⟨t',.usual k fun e => same ▸ n e,b⟩
  | drop e h out cuts iso =>
    obtain ⟨Θ,K,Y⟩ := t
    cases out
    cases cuts
    refine ⟨⟨_,_,s'.X.rest (ρ c) (within_update s'.Γ (ρ c))⟩,
      .drop e (same ▸ h) rfl rfl (.refl _),erase_alike a o o' m ?_⟩
    refine Renames.iso_left iso.symm ?_
    have w := a.follows o o' m
    obtain ⟨q,d⟩ := a.iso
    refine carry_renames q (fun k => forall_congr' fun b => not_congr ?_) fun u _ => d u
    change _ ↔ (s'.X.loc (q.tok (k,b))).1 = ρ c
    rw [d]
    exact (w.only _ (s.X.leaf (k,b)).live).symm

theorem merge_alike (a : Alike ρ s s') (h : Merges s t) : ∃ t', Merges s' t' ∧ Alike ρ t t' := by
  obtain ⟨Θ,K,Y⟩ := t
  obtain ⟨out,cuts,k,l,n,w,iso⟩ := h
  cases out
  cases cuts
  obtain ⟨m,d⟩ := a.iso
  refine ⟨⟨s'.Γ,s'.cuts,s'.X.keep {m.e k}ᶜ⟩,⟨rfl,rfl,m.e k,m.e l,fun e => n (m.e.injective e),
    (twin_renames m d a.root a.inj k l).mp w,.refl _⟩,a.root,a.inj,a.down,a.cuts,?_⟩
  refine Renames.iso_left iso.symm (keep_renames m d fun k => ?_)
  exact not_congr m.e.injective.eq_iff.symm

lemma lifts_alike (a : Alike ρ s s') (h : s.X.Lifts Set.univ) : s'.X.Lifts Set.univ := by
  obtain ⟨m,d⟩ := a.iso
  have := (lifts_renames m d a.root _).mp h
  rwa [Set.image_univ,m.e.surjective.range_eq] at this

lemma tidy_alike (a : Alike ρ s s') (h : Tidy thin s) : Tidy thin s' := by
  refine ⟨lifts_alike a h.1,fun e k l w => ?_⟩
  obtain ⟨m,d⟩ := a.iso
  obtain ⟨k,rfl⟩ := m.e.surjective k
  obtain ⟨l,rfl⟩ := m.e.surjective l
  exact congrArg m.e (h.2 e k l ((twin_renames m d a.root a.inj k l).mpr w))

lemma stop_alike (a : Alike ρ s s') (h : Stop thin s) : Stop thin s' :=
  ⟨Alike.no_cuts a h.1,tidy_alike a h.2⟩

/-! ## Both times of collection -/

/-- One step. With `early` a cut is reduced only when no garbage and no twins are left. -/
def Go (early : Bool) (r : Rule) (thin : Bool) (s t : State) : Prop :=
  if early then Eager r thin s t else Step r thin s t

lemma Go.step (h : Go early r thin s t) : Step r thin s t := by
  cases early with
  | false => exact h
  | true => exact Eager.step h

theorem go_alike (a : Alike ρ s s') (o : s.Ok) (o' : s'.Ok) (h : Go early r thin s t) :
    ∃ t', Go early r thin s' t' ∧ Alike ρ t t' := by
  cases early with
  | false =>
    rcases h with ⟨c,m,h⟩|h|⟨e,h⟩
    · obtain ⟨t',k,b⟩ := cut_alike a o o' m h
      exact ⟨t',.cut _ ((a.cuts _).mpr ⟨c,m,rfl⟩) k,b⟩
    · obtain ⟨t',k,b⟩ := a.collect h
      exact ⟨t',.collect k,b⟩
    · obtain ⟨t',k,b⟩ := merge_alike a h
      exact ⟨t',.merge e k,b⟩
  | true =>
    rcases h with ⟨d,c,m,h⟩|h|⟨e,h⟩
    · obtain ⟨t',k,b⟩ := cut_alike a o o' m h
      exact ⟨t',.cut (tidy_alike a d) _ ((a.cuts _).mpr ⟨c,m,rfl⟩) k,b⟩
    · obtain ⟨t',k,b⟩ := a.collect h
      exact ⟨t',.collect k,b⟩
    · obtain ⟨t',k,b⟩ := merge_alike a h
      exact ⟨t',.merge e k,b⟩

abbrev Goes (early : Bool) (r : Rule) (thin : Bool) : State → State → Prop :=
  Relation.ReflTransGen (Go early r thin)

lemma goes_run (h : Goes early r thin s t) : Run r thin s t :=
  Relation.ReflTransGen.mono (fun _ _ => Go.step) _ _ h

theorem goes_extends (early : Bool) (r : Rule) (thin : Bool) (o : s.Ok) :
    ∃ t, Goes early r thin s t ∧ Stop thin t := by
  cases early with
  | false => exact run_extends r thin o
  | true => exact rush_extends r thin o

theorem goes_alike (a : Alike ρ s s') (o : s.Ok) (o' : s'.Ok) (h : Goes early r thin s t) :
    ∃ t', Goes early r thin s' t' ∧ Alike ρ t t' ∧ t.Ok ∧ t'.Ok ∧ t.rest = s.rest := by
  induction h with
  | refl => exact ⟨s',.refl,a,o,o',rfl⟩
  | tail _ h ih =>
    obtain ⟨u,r,b,p,p',e⟩ := ih
    obtain ⟨v,k,d⟩ := go_alike b p p' h
    exact ⟨v,r.tail k,d,(h.step.ok p).1,(k.step.ok p').1,(h.step.ok p).2.trans e⟩

/-- N is a result of the state. -/
def Ends (early : Bool) (r : Rule) (thin : Bool) (s : State) (N : Linking Ω) : Prop :=
  ∃ t, Goes early r thin s t ∧ Stop thin t ∧ t.X.Iso N

lemma Ends.iso {N : Linking Ω} {N' : Linking Ω'} (h : Ends early r thin s N) (e : N.Iso N') :
    Ends early r thin s N' :=
  let ⟨t,g,f,i⟩ := h
  ⟨t,g,f,i.trans e⟩

/-- **Results do not depend on the addresses of the cuts**, and only on the isomorphism class. -/
theorem Ends.alike (a : Alike ρ s s') (o : s.Ok) (o' : s'.Ok)
    (fix : ∀ z, s.rest z ≠ none → ρ z = z) {N : Linking Ω} (h : Ends early r thin s N) :
    Ends early r thin s' N := by
  obtain ⟨t,g,f,i⟩ := h
  obtain ⟨t',g',b,_,_,e⟩ := goes_alike a o o' g
  refine ⟨t',g',stop_alike b f,?_⟩
  refine Iso.trans (Iso.symm (b.iso.iso fun z k => fix z ?_)) i
  rwa [← e,State.rest_empty f.1]

/-- **If garbage is collected first, the two rules for ⊤ and ⊥ have the same results.** -/
theorem ends_agree {R : Set Addr} (g : Good R s) {N : Linking Ω} :
    Ends true .copy thin s N ↔ Ends true .drop thin s N :=
  exists_congr fun _ => and_congr (rush_agree g) Iff.rfl

end PWS.LKStar.G13.Proc
