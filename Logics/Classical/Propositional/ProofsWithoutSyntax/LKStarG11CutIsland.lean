import ProofsWithoutSyntax.LKStarHughesTiming
import ProofsWithoutSyntax.LKStarMendTotal

/-!
# Parts of a proof that a cut does not touch

An island of X is a set of links that is not joined to the other links and lifts by itself.
If it avoids the cut roots, then every run of Hughes's procedure keeps a copy of it. If it
avoids a root whose formula is a conjunction, then rebuilding this root copies it twice.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Perm (Addr ASeq)
open Image (Annals JoinOK)
open Linking

variable {Γ Δ Λ Ω : ASeq} {T : Linking Λ} {X : Linking Γ} {Y : Linking Δ} {A B : Formula}
  {c i j : Addr} {S S' t : State}

/-- The links f k of X form a copy of T without edges to other links. -/
structure Island (T : Linking Λ) (X : Linking Γ) (f : T.ι → X.ι) : Prop where
  inj : Function.Injective f
  loc : ∀ u : Token T.ι, X.loc (f u.1,u.2) = T.loc u
  adj : ∀ u v : Token T.ι, X.C.Adj (f u.1,u.2) (f v.1,v.2) ↔ T.C.Adj u v
  out : ∀ (u : Token T.ι) (v : Token X.ι), X.C.Adj (f u.1,u.2) v → ∃ l, v.1 = f l
  form : ∀ u : Token T.ι, Γ (T.loc u).1 = Λ (T.loc u).1

namespace Island

variable {f : T.ι → X.ι}

lemma self (T : Linking Λ) : Island T T id :=
  ⟨fun _ _ h => h,fun _ => rfl,fun _ _ => Iff.rfl,fun _ v _ => ⟨v.1,rfl⟩,fun _ => rfl⟩

/-- An island lifts in X. -/
lemma lifts (h : Island T X f) (l : T.Lifts Set.univ) : X.Lifts (Set.range f) := by
  rintro ⟨_,s⟩ ⟨k,rfl⟩ y a
  have e := h.loc (k,s)
  have g := h.form (k,s)
  change X.loc (f k,s) = _ at e
  rw [e] at a
  obtain ⟨v,_,b,n⟩ := l (u:=(k,s)) trivial ((raw_congr g).mp a)
  refine ⟨(f v.1,v.2),⟨v.1,rfl⟩,(h.adj (k,s) v).mpr b,fun r => n ?_⟩
  rw [h.loc] at r
  exact (raw_congr (h.form v)).mp r

lemma iso {Y : Linking Γ} (h : Island T X f) (e : X.Iso Y) : ∃ g, Island T Y g := by
  obtain ⟨e,a,b⟩ := e
  refine ⟨e ∘ f,e.injective.comp h.inj,fun u => (b _).trans (h.loc u),
    fun u v => (a (f u.1,u.2) (f v.1,v.2)).symm.trans (h.adj u v),fun u v r => ?_,h.form⟩
  obtain ⟨v,s⟩ := v
  obtain ⟨v,rfl⟩ := e.surjective v
  obtain ⟨l,q⟩ := h.out u (v,s) ((a (f u.1,u.2) (v,s)).mpr r)
  exact ⟨l,congrArg e q⟩

/-- An island survives in every part that contains it. -/
lemma keep (h : Island T X f) {K : Set X.ι} (m : ∀ k, f k ∈ K) :
    Island T (X.keep K) fun k => ⟨f k,m k⟩ :=
  ⟨fun _ _ e => h.inj (congrArg Subtype.val e),h.loc,h.adj,fun u v r => by
    obtain ⟨l,e⟩ := h.out u (v.1.val,v.2) r
    exact ⟨l,Subtype.ext e⟩,h.form⟩

lemma core (h : Island T X f) (l : T.Lifts Set.univ) :
    Island T X.core fun k => ⟨f k,(h.lifts l).sub_hub ⟨k,rfl⟩⟩ := h.keep _

/-- A failure of the component test inside an island is one of X. -/
lemma tight (h : Island T X f) (t : X.Tight) : T.Tight := by
  intro x y w a b i r
  refine (h.adj x y).mp (t ((h.adj x w).mpr a) ((h.adj w y).mpr b) ?_ ?_)
  · rw [h.loc,h.loc,h.loc]; exact i
  · rw [h.loc,h.loc]; exact (raw_congr (h.form x)).mpr r

lemma conjoinL (h : Island T X f) (p : Plant Γ Ω i c false A B) (q : Plant Δ Ω j c true A B)
    (n : ∀ u, (T.loc u).1 ≠ i) : Island T (X.conjoin Y p q) fun k => .inl (f k) := by
  refine ⟨fun _ _ e => h.inj (Sum.inl.inj e),fun u => ?_,h.adj,?_,fun u => ?_⟩
  · change plant i c false (X.loc (f u.1,u.2)) = _
    rw [h.loc,plant_off (n u)]
  · rintro u ⟨v|v,s⟩ r
    · obtain ⟨l,e⟩ := h.out u (v,s) r
      exact ⟨l,congrArg _ e⟩
    · have m : (X.loc (f u.1,u.2)).1 = i := r.1
      rw [h.loc] at m
      exact (n u m).elim
  · have live := (X.leaf (f u.1,u.2)).live
    rw [h.loc] at live
    exact (p.ctx (n u) live).trans (h.form u)

lemma conjoinR {g : T.ι → Y.ι} (h : Island T Y g) (p : Plant Γ Ω i c false A B)
    (q : Plant Δ Ω j c true A B) (n : ∀ u, (T.loc u).1 ≠ j) :
    Island T (X.conjoin Y p q) fun k => .inr (g k) := by
  refine ⟨fun _ _ e => h.inj (Sum.inr.inj e),fun u => ?_,h.adj,?_,fun u => ?_⟩
  · change plant j c true (Y.loc (g u.1,u.2)) = _
    rw [h.loc,plant_off (n u)]
  · rintro u ⟨v|v,s⟩ r
    · have m : (Y.loc (g u.1,u.2)).1 = j := r.2
      rw [h.loc] at m
      exact (n u m).elim
    · obtain ⟨l,e⟩ := h.out u (v,s) r
      exact ⟨l,congrArg _ e⟩
  · have live := (Y.leaf (g u.1,u.2)).live
    rw [h.loc] at live
    exact (q.ctx (n u) live).trans (h.form u)

end Island

/-! ## The steps of Hughes's procedure -/

/-- S has a copy of T that avoids the pending cuts. -/
def Untouched (T : Linking Λ) (S : State) : Prop :=
  (∃ f, Island T S.X f) ∧ ∀ u, (T.loc u).1 ∉ S.cuts

lemma compound_same {κ : Type} (U : Table κ) (a b : κ) (z : Option Bool) (r s : Bool) :
    (U.compound c).adj ((a,z),r) ((b,z),s) = U.adj (a,r) (b,s) := ite_eq_left rfl

lemma Untouched.compound {o : Bool} (h : Untouched T S) (ok : S.Ok) (m : c ∈ S.cuts)
    (Γ' : S'.Γ = split S.Γ c A B)
    (cuts : S'.cuts = Insert.insert (0 :: c) (Insert.insert (1 :: c) (S.cuts.erase c)))
    (d : S'.X.Shows ((S.X.table.compound c).pick
      (Subtype.val : {q // S.X.table.Part c o q} → _))) : Untouched T S' := by
  obtain ⟨⟨f,h⟩,away⟩ := h
  have ne (u) : (T.loc u).1 ≠ c := fun e => away u (e ▸ m)
  have fresh := ok.fresh m
  have live (u : Token T.ι) : S.Γ (T.loc u).1 ≠ none := h.loc u ▸ (S.X.leaf _).live
  have off (u) := fresh.off (live u)
  obtain ⟨e,adj,loc⟩ := d
  have part (k : T.ι) : S.X.table.Part c o (f k,none) := fun r b => by
    have := b.1
    change (S.X.loc (f k,r)).1 = c at this
    rw [h.loc (k,r)] at this
    exact ne _ this
  have place (u : Token T.ι) : move c (S.X.loc (f u.1,u.2)) = T.loc u := by
    rw [h.loc,move_off (ne u)]
  refine ⟨⟨fun k => e ⟨(f k,none),part k⟩,fun a b q => ?_,fun u => ?_,fun u v => ?_,
    fun u v r => ?_,fun u => ?_⟩,fun u n => ?_⟩
  · exact h.inj (congrArg Prod.fst (congrArg Subtype.val (e.injective q)))
  · exact (loc (⟨(f u.1,none),part u.1⟩,u.2)).trans (place u)
  · refine (adj (⟨(f u.1,none),part u.1⟩,u.2) (⟨(f v.1,none),part v.1⟩,v.2)).trans ?_
    refine Iff.trans ?_ (h.adj u v)
    change (S.X.table.compound c).adj ((f u.1,none),u.2) ((f v.1,none),v.2) = true ↔ _
    rw [compound_same]
    exact decide_eq_true_iff
  · obtain ⟨v,s⟩ := v
    obtain ⟨⟨⟨v,z⟩,p⟩,rfl⟩ := e.surjective v
    replace r := (adj (⟨(f u.1,none),part u.1⟩,u.2) (⟨(v,z),p⟩,s)).mp r
    change (if (none : Option Bool) = z then decide (S.X.C.Adj (f u.1,u.2) (v,s))
      else decide ((move c (S.X.loc (f u.1,u.2))).1 = _ ∧ _)) = true at r
    by_cases q : none = z
    · rw [ite_eq_left q] at r
      subst q
      obtain ⟨l,q⟩ := h.out u (v,s) (of_decide_eq_true r)
      refine ⟨l,congrArg e (Subtype.ext ?_)⟩
      exact Prod.ext q rfl
    · rw [ite_eq_right q] at r
      replace r := (of_decide_eq_true r).2
      change (move c (S.X.loc (f u.1,u.2))).1 = _ ∨ (move c (S.X.loc (f u.1,u.2))).1 = _ at r
      rw [place] at r
      rcases r with r|r
      · exact (off u).1 r |>.elim
      · exact (off u).2 r |>.elim
  · rw [Γ',split_off (ne u) (off u)]
    exact h.form u
  · rw [cuts,Finset.mem_insert,Finset.mem_insert] at n
    rcases n with n|n|n
    · exact (off u).1 n
    · exact (off u).2 n
    · exact away u (Finset.mem_of_mem_erase n)

lemma Untouched.fused {b : Bool} (h : Untouched T S) (m : c ∈ S.cuts)
    (Γ' : S'.Γ = Function.update S.Γ c none) (cuts : S'.cuts = S.cuts.erase c)
    (d : S'.X.Shows ((S.X.table.literal c).pick
      (Subtype.val : {q // S.X.table.Slot c b q} → _))) : Untouched T S' := by
  obtain ⟨⟨f,h⟩,away⟩ := h
  have ne (u) : (T.loc u).1 ≠ c := fun e => away u (e ▸ m)
  have ne' (k r) : (S.X.table.loc (f k,r)).1 ≠ c := by
    change (S.X.loc (f k,r)).1 ≠ c
    rw [h.loc (k,r)]; exact ne _
  obtain ⟨e,adj,loc⟩ := d
  have slot (k : T.ι) : S.X.table.Slot c b (.inl (f k)) := ⟨ne' k _,ne' k _⟩
  refine ⟨⟨fun k => e ⟨.inl (f k),slot k⟩,fun a b q => ?_,fun u => ?_,fun u v => ?_,
    fun u v r => ?_,fun u => ?_⟩,fun u n => away u (Finset.mem_of_mem_erase (cuts ▸ n))⟩
  · exact h.inj (Sum.inl.inj (congrArg Subtype.val (e.injective q)))
  · exact (loc (⟨.inl (f u.1),slot u.1⟩,u.2)).trans (h.loc u)
  · refine (adj (⟨.inl (f u.1),slot u.1⟩,u.2) (⟨.inl (f v.1),slot v.1⟩,v.2)).trans ?_
    refine Iff.trans ?_ (h.adj u v)
    exact decide_eq_true_iff
  · obtain ⟨v,s⟩ := v
    obtain ⟨⟨v,p⟩,rfl⟩ := e.surjective v
    replace r := (adj (⟨.inl (f u.1),slot u.1⟩,u.2) (⟨v,p⟩,s)).mp r
    change S.X.table.sheet (.inl (f u.1,u.2)) (S.X.table.source c (v,s)) = true at r
    rcases v with v|⟨k,v⟩
    · obtain ⟨l,q⟩ := h.out u (v,s) (of_decide_eq_true r)
      exact ⟨l,congrArg e (Subtype.ext (congrArg Sum.inl q))⟩
    · by_cases q : (S.X.table.loc (v,s)).1 = c
      · rw [show S.X.table.source c (.inr (k,v),s) = .inl (k,s) from ite_eq_left q] at r
        obtain ⟨l,q⟩ := h.out u (k,s) (of_decide_eq_true r)
        have := p.1
        rw [show k = f l from q] at this
        exact (ne' l _ this).elim
      · rw [show S.X.table.source c (.inr (k,v),s) = .inr (k,(v,s)) from ite_eq_right q] at r
        cases r
  · rw [Γ',Function.update_of_ne (ne u)]
    exact h.form u

theorem Untouched.reduce (h : Untouched T S) (ok : S.Ok) (r : Reduce S S') : Untouched T S' := by
  obtain ⟨c,m,r⟩ := r
  obtain ⟨A,k⟩ := ok.cut c m
  have all {κ : Type} (P : κ → Prop) (q : κ) :
      P q ↔ ∃ m : {q // P q}, (Subtype.val : {q // P q} → κ) m = q :=
    ⟨fun h => ⟨⟨q,h⟩,rfl⟩,fun ⟨m,e⟩ => e ▸ m.property⟩
  cases A with
  | lit x s =>
    obtain ⟨a,b,side,d⟩ := r.shows_literal S.X.table_shows k
    exact h.fused m a b (d Subtype.val_injective (all _))
  | disj A B =>
    obtain ⟨a,b,d⟩ := r.shows_or S.X.table_shows k Subtype.val_injective (all _)
    exact h.compound ok m a b d
  | conj A B =>
    obtain ⟨a,b,d⟩ := r.shows_and S.X.table_shows k Subtype.val_injective (all _)
    exact h.compound ok m a b d

theorem Untouched.step (h : Untouched T S) (l : T.Lifts Set.univ) (ok : S.Ok) (r : Step S S') :
    Untouched T S' := by
  rcases r with r|⟨a,b,i,n,e⟩
  · exact h.reduce ok r
  · obtain ⟨Γ',cuts,X'⟩ := S'
    subst a b
    obtain ⟨⟨f,h⟩,away⟩ := h
    refine ⟨(h.keep fun k q => ?_).iso e,away⟩
    exact lifts_iff.mp (h.lifts l) (f k) ⟨k,rfl⟩ (q ▸ n.mono (Set.subset_univ _))

theorem Untouched.run (h : Untouched T S) (l : T.Lifts Set.univ) (ok : S.Ok) (r : Run S t) :
    Untouched T t := by
  induction r using Relation.ReflTransGen.head_induction_on with
  | refl => exact h
  | head s _ ih => exact ih (h.step l ok s) (s.ok ok).1

/-- Every result of Hughes's procedure has a copy of each part of an input that lifts by itself
and avoids the cut root. -/
theorem eliminate_island {f : Compound.Frame Γ Δ Ω i j A} {P : Annals Γ} {Q : Annals Δ}
    {Z : Annals Ω} {g : T.ι → (ofAnnals P).ι} (h : Island T (ofAnnals P) g)
    (l : T.Lifts Set.univ) (n : ∀ u, (T.loc u).1 ≠ i) (z : Eliminate f P Q Z) :
    ∃ g, Island T (ofAnnals Z) g := by
  obtain ⟨c,clear,t,r,fin,e⟩ := z
  have start : Untouched T (start f clear (ofAnnals P) (ofAnnals Q)) := by
    refine ⟨⟨_,h.conjoinL (plant_first f clear) (plant_second f clear) n⟩,fun u m => ?_⟩
    have m := Finset.mem_singleton.mp m
    have live := ((ofAnnals P).leaf (g u.1,u.2)).live
    rw [h.loc] at live
    refine clear (T.loc u).1 ?_ ⟨[],m.symm⟩
    rw [f.left (n u) live]
    exact live
  obtain ⟨⟨g,k⟩,_⟩ := start.run l (start_ok clear) r
  obtain ⟨Γ',cuts,X'⟩ := t
  have rest := (r.sound (start_ok clear) (start_lax clear P Q)).2.1.trans (start_rest clear)
  rw [State.rest_empty fin.1] at rest
  subst rest
  exact k.iso e

/-- If a part of an input away from the cut root lifts by itself and fails the test of G6, then
every result of Hughes's procedure fails it. -/
theorem eliminate_fails {f : Compound.Frame Γ Δ Ω i j A} {P : Annals Γ} {Q : Annals Δ}
    {Z : Annals Ω} {g : T.ι → (ofAnnals P).ι} (h : Island T (ofAnnals P) g)
    (l : T.Lifts Set.univ) (n : ∀ u, (T.loc u).1 ≠ i) (bad : ¬ T.Tight)
    (z : Eliminate f P Q Z) : ¬ JoinOK Z := by
  obtain ⟨g,k⟩ := eliminate_island h l n z
  exact fun q => bad (k.tight ((joinOK_iff_tight Z).mp q))

end PWS.LKStar.Hughes
