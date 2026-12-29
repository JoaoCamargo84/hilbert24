import ProofsWithoutSyntax.LKStarG11CutRepair
import ProofsWithoutSyntax.LKStarOutsidePairs

/-!
# Two copies of Hughes's ten-token proof

Next to each other they form a proof with two failing roots. The two orders of the repairs end
at different proofs that pass the test of G6. If the target has a further root with any formula
A, then a cut on A keeps a copy of the first proof, so all results of Hughes's procedure fail
the test.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Mend

open PWS.LKStar.Formula Hughes Hughes.Linking
open Perm (Addr ASeq)
open Image (Annals JoinOK iso_refl)
open Compound (Frame Target)

variable {Γ Δ Λ : ASeq} {A B : Formula} {c z : Addr} {X Y : Linking Γ} {ρ : Addr → Addr}

/-! ## Other addresses and further roots -/

lemma ren_carry (inj : Function.Injective ρ) (h : ∀ z, Γ z ≠ none → Δ (ρ z) = Γ z) :
    Carry Γ Δ Set.univ (ren ρ) := by
  refine ⟨fun {l a} _ k => ?_,fun {l m a b} _ _ k k' => ?_,fun {l y a} _ k r => ?_⟩
  · obtain ⟨A,e,t⟩ := k
    exact ⟨A,(h _ (by rw [e]; simp)).trans e,t⟩
  · obtain ⟨A,e,_⟩ := k
    have e' : Δ (ρ l.1) = some A := (h _ (by rw [e]; simp)).trans e
    rw [raw_at (l:=ren ρ l) e',raw_at (l:=l) e]
    exact and_congr inj.eq_iff Iff.rfl
  · obtain ⟨A,e,_⟩ := k
    have e' : Δ (ρ l.1) = some A := (h _ (by rw [e]; simp)).trans e
    have r := (raw_at (l:=ren ρ l) e').mp r
    exact ⟨(l.1,y.2),trivial,(raw_at (l:=l) e).mpr ⟨rfl,r.2⟩,Prod.ext r.1 rfl⟩

/-- X at the addresses ρ z in a larger target. -/
def place (X : Linking Γ) (inj : Function.Injective ρ) (h : ∀ z, Γ z ≠ none → Δ (ρ z) = Γ z) :
    Linking Δ := X.carry Set.univ (ren_carry inj h) fun _ _ => trivial

lemma place_lifts (inj : Function.Injective ρ) (h : ∀ z, Γ z ≠ none → Δ (ρ z) = Γ z)
    (l : X.Lifts Set.univ) : (place X inj h).Lifts Set.univ := by
  refine carry_lifts.mpr (liftsIn_univ.mpr ?_)
  convert l
  exact Set.image_univ.trans Subtype.range_val

lemma place_tight (inj : Function.Injective ρ) (h : ∀ z, Γ z ≠ none → Δ (ρ z) = Γ z) :
    TightAt (place X inj h) (ρ z) ↔ TightAt X z := by
  constructor
  · intro t x y w q a b i r
    exact t (x:=(⟨x.1,trivial⟩,x.2)) (y:=(⟨y.1,trivial⟩,y.2)) (w:=(⟨w.1,trivial⟩,w.2))
      (congrArg ρ q) a b i (((ren_carry inj h).adj trivial trivial (X.leaf x) (X.leaf y)).mpr r)
  · intro t x y w q a b i r
    exact t (x:=(x.1.val,x.2)) (y:=(y.1.val,y.2)) (w:=(w.1.val,w.2)) (inj q) a b i
      (((ren_carry inj h).adj trivial trivial (X.leaf _) (X.leaf _)).mp r)

lemma place_away (inj : Function.Injective ρ) (h : ∀ z, Γ z ≠ none → Δ (ρ z) = Γ z)
    (n : ∀ w, Γ w ≠ none → ρ w ≠ z) (u) : ((place X inj h).loc u).1 ≠ z :=
  n _ (X.leaf (u.1.val,u.2)).live

/-! ## Disjoint unions -/

lemma mix_left (X Y : Linking Γ) : Island X (X.mix Y) Sum.inl :=
  ⟨Sum.inl_injective,fun _ => rfl,fun _ _ => Iff.rfl,by
    rintro u ⟨v|v,s⟩ a
    · exact ⟨v,rfl⟩
    · exact a.1.elim,fun _ => rfl⟩

lemma mix_right (X Y : Linking Γ) : Island Y (X.mix Y) Sum.inr :=
  ⟨Sum.inr_injective,fun _ => rfl,fun _ _ => Iff.rfl,by
    rintro u ⟨v|v,s⟩ a
    · exact a.1.elim
    · exact ⟨v,rfl⟩,fun _ => rfl⟩

lemma mix_total (a : X.Lifts Set.univ) (b : Y.Lifts Set.univ) : (X.mix Y).Lifts Set.univ := by
  have := mix_lifts.mpr ⟨a,b⟩
  rwa [both_univ] at this

lemma mix_tight (a : TightAt X z) (b : TightAt Y z) : TightAt (X.mix Y) z := by
  rintro ⟨x|x,s⟩ ⟨y|y,s'⟩ ⟨w|w,s''⟩ q d e i r
  · exact a (x:=(x,s)) (y:=(y,s')) (w:=(w,s'')) q d e i r
  · exact d.1.elim
  · exact e.1.elim
  · exact d.1.elim
  · exact d.1.elim
  · exact e.1.elim
  · exact d.1.elim
  · exact b (x:=(x,s)) (y:=(y,s')) (w:=(w,s'')) q d e i r

/-- Two couplings that lift, side by side as an Annals proof. -/
def beside (X Y : Linking Γ) (n : Nonempty X.ι) (a : X.Lifts Set.univ) (b : Y.Lifts Set.univ) :
    Annals Γ := (X.mix Y).proof (n.map Sum.inl) (mix_total a b)

section Beside

variable {n : Nonempty X.ι} {a : X.Lifts Set.univ} {b : Y.Lifts Set.univ}

lemma beside_iso : (X.mix Y).Iso (ofAnnals (beside X Y n a b)) :=
  (ofAnnals_proof _ _ _).symm

lemma beside_left : ∃ f, Island X (ofAnnals (beside X Y n a b)) f :=
  (mix_left X Y).iso beside_iso

lemma beside_right : ∃ f, Island Y (ofAnnals (beside X Y n a b)) f :=
  (mix_right X Y).iso beside_iso

lemma beside_passes (h : TightAt X z) (k : TightAt Y z) : Passes (beside X Y n a b) z := by
  cases m : Γ z with
  | none => exact passes_free _ m
  | some A => exact (passes_iff _ m).mpr ((mix_tight h k).iso beside_iso)

lemma beside_private (h : ∀ k, ∃ s, (X.loc (k,s)).1 = z) (off : ∀ u, (Y.loc u).1 ≠ z)
    {z'} (away : ∀ u, (X.loc u).1 ≠ z') : Private (beside X Y n a b) z z' := by
  obtain ⟨e,adj,loc⟩ := beside_iso (n:=n) (a:=a) (b:=b)
  refine ⟨⟨X,fun k => e (.inl k),⟨fun _ _ q => Sum.inl.inj (e.injective q),fun u => ?_,
    fun u v => ?_,fun u v r => ?_,fun _ => rfl⟩,fun v q => ?_,away,h,n⟩⟩
  · exact loc (.inl u.1,u.2)
  · exact (adj (.inl u.1,u.2) (.inl v.1,v.2)).symm
  · obtain ⟨v,s⟩ := v
    obtain ⟨v,rfl⟩ := e.surjective v
    obtain ⟨l,q⟩ := (mix_left X Y).out u (v,s) ((adj (.inl u.1,u.2) (v,s)).mpr r)
    exact ⟨l,congrArg e q⟩
  · obtain ⟨v,s⟩ := v
    obtain ⟨v,rfl⟩ := e.surjective v
    have q : ((ofAnnals (beside X Y n a b)).loc (e v,s)).1 = z := q
    rw [loc (v,s)] at q
    rcases v with v|v
    · exact ⟨v,rfl⟩
    · exact (off (v,s) q).elim

end Beside

lemma island_tight {T : Linking Λ} {f : T.ι → X.ι} (h : Island T X f) (t : TightAt X z) :
    TightAt T z := by
  intro x y w q a b i r
  refine (h.adj x y).mp (t (by rw [h.loc]; exact q) ((h.adj x w).mpr a) ((h.adj w y).mpr b) ?_ ?_)
  · rw [h.loc,h.loc,h.loc]; exact i
  · rw [h.loc,h.loc]; exact (raw_congr (h.form x)).mpr r

lemma island_fails {T : Linking Λ} {P : Annals Γ} {f : T.ι → (ofAnnals P).ι}
    (h : Island T (ofAnnals P) f) (n : ¬ TightAt T z) : ¬ Passes P z := by
  intro p
  cases m : Γ z with
  | none =>
    refine n fun x y w q _ _ _ _ => (island_live h x (by rw [q]; exact m)).elim
  | some A => exact n (island_tight h ((passes_iff P m).mp p))

lemma Repair.keeps {T : Linking Λ} {P P' : Annals Γ} {f : T.ι → (ofAnnals P).ι}
    (r : Repair P c P') (h : Island T (ofAnnals P) f) (l : T.Lifts Set.univ)
    (n : ∀ u, (T.loc u).1 ≠ c) : ∃ f, Island T (ofAnnals P') f := by
  obtain ⟨A,m,r,_,i⟩ := r
  obtain ⟨g,k⟩ := island_avoids h m r n
  exact (k.core l).iso i.symm

/-! ## Two orders of repairs -/

namespace Double

def F : Linking Figure.goal := Table.linking Figure.fits Figure.at_goal

lemma f_iso : F.Iso (ofAnnals Figure.proof) :=
  (ofAnnals_proof _ ⟨(0 : Fin 5)⟩ Figure.lifts).symm

lemma f_fails : ¬ TightAt F [2] := fun h =>
  Pairs.fails_once.1 ((passes_iff Figure.proof (z:=[2]) (A:=Figure.form [2])
    (by decide +kernel)).mpr (h.iso f_iso))

lemma f_passes (n : z ≠ [2]) : TightAt F z := by
  cases m : Figure.goal z with
  | none =>
    intro x _ _ q _ _ _ _
    exact ((F.leaf x).live (by rw [q]; exact m)).elim
  | some A => exact ((passes_iff Figure.proof m).mp (Pairs.fails_once.2 z n)).iso f_iso.symm

/-- Every link has its positive end at the failing root. -/
lemma f_ends (k : F.ι) : ∃ s, (F.loc (k,s)).1 = [2] :=
  ⟨false,(by decide +kernel : ∀ k, (Figure.table.loc (k,false)).1 = [2]) k⟩

def up (z : Addr) : Addr := z.map (· + 3)

lemma up_inj : Function.Injective up :=
  List.map_injective_iff.mpr fun a b (h : a + 3 = b + 3) => by omega

/-- The three formulas of the ten-token proof, twice. -/
def goals (z : Addr) : Option Formula :=
  if z = [0] ∨ z = [1] ∨ z = [2] then some (Figure.form z) else
    if z = [3] then some (Figure.form [0]) else if z = [4] then some (Figure.form [1]) else
      if z = [5] then some (Figure.form [2]) else none

lemma low (z) (h : Figure.goal z ≠ none) : goals (id z) = Figure.goal z := by
  rcases Pairs.goal_live h with rfl|rfl|rfl <;> rfl

lemma high (z) (h : Figure.goal z ≠ none) : goals (up z) = Figure.goal z := by
  rcases Pairs.goal_live h with rfl|rfl|rfl <;> rfl

lemma goals_target : Target goals := by
  have key {z} (h : goals z ≠ none) : z ∈ ({[0],[1],[2],[3],[4],[5]} : Finset Addr) := by
    by_contra n
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at n
    exact h (by simp [goals,n])
  exact ⟨Examples.incomp_digits fun z h => by
    have := key h
    simp only [Finset.mem_insert,Finset.mem_singleton] at this
    rcases this with e|e|e|e|e|e <;> exact ⟨_,e⟩,
    (Finset.finite_toSet _).subset fun _ h => key h⟩

def first : Linking goals := place F Function.injective_id low
def second : Linking goals := place F up_inj high

lemma first_lifts : first.Lifts Set.univ := place_lifts _ _ Figure.lifts
lemma second_lifts : second.Lifts Set.univ := place_lifts _ _ Figure.lifts

lemma first_off (u) : (first.loc u).1 ≠ [5] :=
  place_away _ _ (fun w h => by rcases Pairs.goal_live h with rfl|rfl|rfl <;> decide) u

lemma second_off (u) : (second.loc u).1 ≠ [2] :=
  place_away _ _ (fun w h => by rcases Pairs.goal_live h with rfl|rfl|rfl <;> decide) u

lemma first_fails : ¬ TightAt first [2] := fun h => f_fails ((place_tight _ _).mp h)

lemma second_fails : ¬ TightAt second [5] := fun h =>
  f_fails ((place_tight (z:=[2]) up_inj high).mp h)

lemma first_passes (n : z ≠ [2]) : TightAt first z := (place_tight (z:=z) _ _).mpr (f_passes n)

lemma second_passes (n : z ≠ [5]) : TightAt second z := by
  intro x y w q a b i r
  have q' : up (F.loc (x.1.val,x.2)).1 = z := q
  have k : (F.loc (x.1.val,x.2)).1 ≠ [2] := fun e => n (by rw [← q',e]; rfl)
  exact (place_tight up_inj high).mpr (f_passes k) (x:=x) rfl a b i r

def proof : Annals goals := beside first second ⟨⟨(0 : Fin 5),trivial⟩⟩ first_lifts second_lifts

lemma fails_first : ¬ Passes proof [2] :=
  let ⟨_,h⟩ := beside_left; island_fails h first_fails

lemma fails_second : ¬ Passes proof [5] :=
  let ⟨_,h⟩ := beside_right; island_fails h second_fails

lemma passes_else (a : z ≠ [2]) (b : z ≠ [5]) : Passes proof z :=
  beside_passes (first_passes a) (second_passes b)

lemma finish {Q R : Annals goals} (a : Repair proof [2] Q) (b : Repair Q [5] R) : JoinOK R := by
  refine (joinOK_iff R).mpr fun z => ?_
  by_cases h : z = [5]
  · exact h ▸ b.passes.1
  refine b.passes.2 z ?_
  by_cases k : z = [2]
  · exact k ▸ a.passes.1
  · exact a.passes.2 z (passes_else k h)

lemma finish' {Q R : Annals goals} (a : Repair proof [5] Q) (b : Repair Q [2] R) :
    JoinOK R := by
  refine (joinOK_iff R).mpr fun z => ?_
  by_cases h : z = [2]
  · exact h ▸ b.passes.1
  refine b.passes.2 z ?_
  by_cases k : z = [5]
  · exact k ▸ a.passes.1
  · exact a.passes.2 z (passes_else h k)

end Double

/-- **The order of repairs matters.** Two sequences of repairs from the same proof end at
proofs that pass the test of G6 and are not isomorphic. -/
theorem repairs_diverge : ∃ (Γ : ASeq) (P Q₁ Q₂ R₁ R₂ : Annals Γ) (z₁ z₂ : Addr), Target Γ ∧
    Repair P z₁ Q₁ ∧ Repair Q₁ z₂ R₁ ∧ Repair P z₂ Q₂ ∧ Repair Q₂ z₁ R₂ ∧
      JoinOK R₁ ∧ JoinOK R₂ ∧ ¬ R₁.toData.Iso R₂.toData := by
  have inc := Double.goals_target.inc
  obtain ⟨Q₁,a⟩ := repair_exists inc Double.fails_first
  obtain ⟨Q₂,b⟩ := repair_exists inc Double.fails_second
  have h : ∃ f, Island Double.first (ofAnnals Double.proof) f := beside_left
  have k : ∃ f, Island Double.second (ofAnnals Double.proof) f := beside_right
  obtain ⟨_,h⟩ := h
  obtain ⟨_,k⟩ := k
  obtain ⟨_,h⟩ := b.keeps h Double.first_lifts Double.first_off
  obtain ⟨_,k⟩ := a.keeps k Double.second_lifts Double.second_off
  obtain ⟨R₁,a'⟩ := repair_exists inc (island_fails k Double.second_fails)
  obtain ⟨R₂,b'⟩ := repair_exists inc (island_fails h Double.first_fails)
  have own : Private Double.proof [2] [5] := beside_private
    (fun k : Double.first.ι => Double.f_ends k.val) Double.second_off Double.first_off
  exact ⟨_,_,Q₁,Q₂,R₁,R₂,[2],[5],Double.goals_target,a,a',b,b',Double.finish a a',
    Double.finish' b b',repairs_differ a a' b b' own (A:=disj (lit 1 false) (lit 1 false))
      (B:=disj (conj (lit 0 false) (lit 1 false)) (lit 2 false))
      (A':=disj (lit 1 false) (lit 1 false))
      (B':=disj (conj (lit 0 false) (lit 1 false)) (lit 2 false)) rfl rfl⟩

end PWS.LKStar.Mend
