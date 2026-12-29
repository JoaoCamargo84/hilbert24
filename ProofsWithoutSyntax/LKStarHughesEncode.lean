import ProofsWithoutSyntax.LKStarHughesAlike
import ProofsWithoutSyntax.LKStarCompoundFrame

/-!
# The encoding of a cut

⟨X ⩓ Y⟩ is the conjunction of two proofs on a fresh cut root. Its normal
forms define a relation on Annals proofs that respects isomorphism and
does not depend on the address of the cut root.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Image (Annals rootsOf iso_symm)
open Perm (Addr ASeq)

variable {Γ Δ Ω : ASeq} {A : Formula} {c c' i j z : Addr}

/-! ## Fresh cut roots -/

/-- No root in use lies at c or below it. -/
def Clear (Ω : ASeq) (c : Addr) : Prop := ∀ z, Ω z ≠ none → ¬ c <:+ z

lemma Clear.none (h : Clear Ω c) : Ω c = none := by
  by_contra n
  exact h c n (List.suffix_refl c)

lemma Clear.ne (h : Clear Ω c) (n : Ω z ≠ Option.none) : z ≠ c := fun e => n (e ▸ h.none)

theorem exists_clear (h : (rootsOf Ω).Finite) : ∃ c, Clear Ω c := by
  obtain ⟨n,k⟩ := (h.image List.length).bddAbove
  refine ⟨List.replicate (n+1) 0,fun z m e => ?_⟩
  have a : z.length ≤ n := k ⟨z,m,rfl⟩
  have b := e.length_le
  simp only [List.length_replicate] at b
  omega

/-- The residual target with the cut root A ⩓ Ā at c. -/
def cutTarget (Ω : ASeq) (c : Addr) (A : Formula) : ASeq :=
  Function.update Ω c (some (conj A A.dual))

lemma cut_at : cutTarget Ω c A c = some (conj A A.dual) := by simp [cutTarget]

lemma cut_off (h : z ≠ c) : cutTarget Ω c A z = Ω z := by simp [cutTarget,h]

lemma plant_first (f : Compound.Frame Γ Δ Ω i j A) (h : Clear Ω c) :
    Plant Γ (cutTarget Ω c A) i c false A A.dual where
  root := f.first
  out := cut_at
  ctx := fun n k => (cut_off (h.ne (by rwa [f.left n k]))).trans (f.left n k)
  off := fun n k => h.ne (by rwa [f.left n k])

lemma plant_second (f : Compound.Frame Γ Δ Ω i j A) (h : Clear Ω c) :
    Plant Δ (cutTarget Ω c A) j c true A A.dual where
  root := f.second
  out := cut_at
  ctx := fun n k => (cut_off (h.ne (by rwa [f.right n k]))).trans (f.right n k)
  off := fun n k => h.ne (by rwa [f.right n k])

/-! ## The encoding -/

namespace Linking

variable {X X' : Linking Γ} {Y Y' : Linking Δ}

/-- ⟨X ⩓ Y⟩ -/
def encode (X : Linking Γ) (Y : Linking Δ) (f : Compound.Frame Γ Δ Ω i j A) (h : Clear Ω c) :
    Linking (cutTarget Ω c A) := X.conjoin Y (plant_first f h) (plant_second f h)

theorem encode_lifts {f : Compound.Frame Γ Δ Ω i j A} {h : Clear Ω c} {K : Set X.ι}
    {J : Set Y.ι} : (X.encode Y f h).Lifts (both K J) ↔
      X.Lifts K ∧ Y.Lifts J ∧ (X.Reaches K i ↔ Y.Reaches J j) := conjoin_lifts _ _

lemma both_univ : both (X:=X) (Y:=Y) Set.univ Set.univ = Set.univ := by
  ext (k|k) <;> exact Iff.rfl

theorem encode_lax {f : Compound.Frame Γ Δ Ω i j A} {h : Clear Ω c} (a : X.Lax) (b : Y.Lax) :
    (X.encode Y f h).Lax := conjoin_lax _ _ a b

/-- If Y misses the cut formula, every couple of X that touches it fails. -/
theorem encode_fails {f : Compound.Frame Γ Δ Ω i j A} {h : Clear Ω c} {K : Set (X.ι ⊕ Y.ι)}
    (n : ¬ Y.Reaches Set.univ j) {u : Token X.ι} (e : (X.loc u).1 = i) :
    (X.encode Y f h).Fails K (.inl u.1) := by
  obtain ⟨p,a,t⟩ := spot_exists A.dual
  have w : Leaf Δ (j,p) a := ⟨_,f.second,t⟩
  refine ⟨u.2,_,(plant_first f h).across (plant_second f h) (X.leaf u) w e rfl,?_⟩
  rintro ⟨k|k,s⟩ _ r
  · exact (plant_first f h).across (plant_second f h) (X.leaf (k,s)) w
      ((X.hom r).1.symm.trans e) rfl
  · exact (n ⟨(k,s),Set.mem_univ _,r.2⟩).elim

theorem encode_fails_right {f : Compound.Frame Γ Δ Ω i j A} {h : Clear Ω c}
    {K : Set (X.ι ⊕ Y.ι)} (n : ¬ X.Reaches Set.univ i) {u : Token Y.ι} (e : (Y.loc u).1 = j) :
    (X.encode Y f h).Fails K (.inr u.1) := by
  obtain ⟨p,a,t⟩ := spot_exists A
  have w : Leaf Γ (i,p) a := ⟨_,f.first,t⟩
  refine ⟨u.2,_,((plant_first f h).across (plant_second f h) w (Y.leaf u) rfl e).symm,?_⟩
  rintro ⟨k|k,s⟩ _ r
  · exact (n ⟨(k,s),Set.mem_univ _,r.1⟩).elim
  · exact ((plant_first f h).across (plant_second f h) w (Y.leaf (k,s)) rfl
      ((Y.hom r).1.symm.trans e)).symm

end Linking

/-! ## Independence of the cut address -/

/-- Move every address at or below c to c'. -/
def shift (c c' z : Addr) : Addr := if h : c <:+ z then h.choose ++ c' else z

lemma shift_below (c c' p : Addr) : shift c c' (p ++ c) = p ++ c' := by
  have h : c <:+ p ++ c := List.suffix_append p c
  rw [shift,dite_eq_left h,List.append_cancel_right h.choose_spec]

lemma shift_self (c c' : Addr) : shift c c' c = c' := shift_below c c' []

lemma shift_off (h : ¬ c <:+ z) : shift c c' z = z := dite_eq_right h

/-- The state ⟨X ⩓ Y⟩ with one pending cut. -/
def start (f : Compound.Frame Γ Δ Ω i j A) (h : Clear Ω c) (X : Linking Γ) (Y : Linking Δ) :
    State := ⟨cutTarget Ω c A,{c},X.encode Y f h⟩

variable {f : Compound.Frame Γ Δ Ω i j A} {X X' : Linking Γ} {Y Y' : Linking Δ}

lemma start_ok (h : Clear Ω c) : (start f h X Y).Ok := by
  refine ⟨fun d m => ?_,fun d m z n e => ?_⟩
  · obtain rfl := Finset.mem_singleton.mp m
    exact ⟨A,cut_at⟩
  · obtain rfl := Finset.mem_singleton.mp m
    by_contra k
    refine h z ?_ e
    rwa [← cut_off (Ω:=Ω) (A:=A) k]

lemma start_rest (h : Clear Ω c) : (start f h X Y).rest = Ω := by
  funext z
  change (if z ∈ ({c} : Finset Addr) then none else cutTarget Ω c A z) = _
  by_cases e : z = c
  · subst e; simp [h.none]
  · simp [e,cut_off]

theorem start_alike (h : Clear Ω c) (h' : Clear Ω c') (x : X.Iso X') (y : Y.Iso Y') :
    Alike (shift c c') (start f h X Y) (start f h' X' Y') := by
  have old {z} (n : cutTarget Ω c A z ≠ none) : z = c ∨ z ≠ c ∧ Ω z ≠ none := by
    by_cases e : z = c
    · exact .inl e
    · exact .inr ⟨e,by rwa [cut_off e] at n⟩
  have fix {z} (n : Ω z ≠ none) : shift c c' z = z := shift_off (h z n)
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro z n
    rcases old n with rfl|⟨e,k⟩
    · exact (congrArg (cutTarget Ω c' A) (shift_self z c')).trans (cut_at.trans cut_at.symm)
    · exact (congrArg (cutTarget Ω c' A) (fix k)).trans
        ((cut_off (h'.ne k)).trans (cut_off e).symm)
  · intro z w n k e
    rcases old n with rfl|⟨a,b⟩ <;> rcases old k with rfl|⟨a',b'⟩
    · rfl
    · rw [shift_self,fix b'] at e
      exact (h'.ne b' e.symm).elim
    · rw [shift_self,fix b] at e
      exact (h'.ne b e).elim
    · rwa [fix b,fix b'] at e
  · intro d m p
    obtain rfl := Finset.mem_singleton.mp m
    rw [shift_below,shift_self]
  · intro d
    constructor
    · intro m
      obtain rfl := Finset.mem_singleton.mp m
      exact ⟨c,Finset.mem_singleton_self c,shift_self c d⟩
    · rintro ⟨e,m,rfl⟩
      obtain rfl := Finset.mem_singleton.mp m
      exact Finset.mem_singleton.mpr (shift_self e c')
  · exact Linking.conjoin_match (Linking.renames_id.mpr x) (Linking.renames_id.mpr y)
      (plant_first f h) (plant_second f h) (plant_first f h') (plant_second f h')
      only_id only_id (shift_self c c')
      (fun z n k => (fix (z:=z) (by rwa [f.left n k])).symm)
      (fun z n k => (fix (z:=z) (by rwa [f.right n k])).symm)

theorem start_outcome (h : Clear Ω c) (h' : Clear Ω c') (x : X.Iso X') (y : Y.Iso Y')
    {Z : Annals Ω} : Outcome (start f h X Y) Z ↔ Outcome (start f h' X' Y') Z := by
  constructor
  · refine (start_alike h h' x y).outcome (start_ok h) (start_ok h') fun z n => ?_
    rw [start_rest] at n; exact shift_off (h z n)
  · refine (start_alike h' h x.symm y.symm).outcome (start_ok h') (start_ok h) fun z n => ?_
    rw [start_rest] at n; exact shift_off (h' z n)

theorem start_late (h : Clear Ω c) (h' : Clear Ω c') (x : X.Iso X') (y : Y.Iso Y')
    {Z : Annals Ω} : Late (start f h X Y) Z ↔ Late (start f h' X' Y') Z := by
  constructor
  · refine (start_alike h h' x y).late (start_ok h) (start_ok h') fun z n => ?_
    rw [start_rest] at n; exact shift_off (h z n)
  · refine (start_alike h' h x.symm y.symm).late (start_ok h') (start_ok h) fun z n => ?_
    rw [start_rest] at n; exact shift_off (h' z n)

/-! ## The relation on Annals proofs -/

/-- Z is a normal form of ⟨X ⩓ Y⟩, with garbage collected at any time. -/
def Eliminate (f : Compound.Frame Γ Δ Ω i j A) (X : Annals Γ) (Y : Annals Δ)
    (Z : Annals Ω) : Prop :=
  ∃ (c : Addr) (h : Clear Ω c), Outcome (start f h (ofAnnals X) (ofAnnals Y)) Z

/-- The same with garbage collected only at the end. -/
def EliminateLate (f : Compound.Frame Γ Δ Ω i j A) (X : Annals Γ) (Y : Annals Δ) (Z : Annals Ω) :
    Prop := ∃ (c : Addr) (h : Clear Ω c), Late (start f h (ofAnnals X) (ofAnnals Y)) Z

variable {P P' : Annals Γ} {Q Q' : Annals Δ} {Z Z' : Annals Ω}

/-- Every admissible address of the cut root gives the same results. -/
theorem eliminate_iff (h : Clear Ω c) :
    Eliminate f P Q Z ↔ Outcome (start f h (ofAnnals P) (ofAnnals Q)) Z :=
  ⟨fun ⟨_,h',k⟩ => (start_outcome h' h (Linking.Iso.refl _) (Linking.Iso.refl _)).mp k,
    fun k => ⟨c,h,k⟩⟩

theorem eliminateLate_iff (h : Clear Ω c) :
    EliminateLate f P Q Z ↔ Late (start f h (ofAnnals P) (ofAnnals Q)) Z :=
  ⟨fun ⟨_,h',k⟩ => (start_late h' h (Linking.Iso.refl _) (Linking.Iso.refl _)).mp k,
    fun k => ⟨c,h,k⟩⟩

lemma EliminateLate.any (h : EliminateLate f P Q Z) : Eliminate f P Q Z :=
  let ⟨c,k,l⟩ := h
  ⟨c,k,l.outcome⟩

lemma Outcome.iso {s : State} (h : Outcome s Z) (e : Z.toData.Iso Z'.toData) : Outcome s Z' :=
  let ⟨t,r,k,i⟩ := h
  ⟨t,r,k,Linking.Iso.trans i (ofAnnals_iso.mpr e)⟩

lemma Late.iso {s : State} (h : Late s Z) (e : Z.toData.Iso Z'.toData) : Late s Z' :=
  let ⟨t,r,k,i⟩ := h
  ⟨t,r,k,Linking.Iso.trans i (ofAnnals_iso.mpr e)⟩

/-- Hughes's relation is closed under fixed-target isomorphism. -/
theorem eliminate_congr (x : P.toData.Iso P'.toData) (y : Q.toData.Iso Q'.toData)
    (z : Z.toData.Iso Z'.toData) : Eliminate f P Q Z ↔ Eliminate f P' Q' Z' := by
  constructor
  · rintro ⟨c,h,k⟩
    exact ⟨c,h,((start_outcome h h (ofAnnals_iso.mpr x) (ofAnnals_iso.mpr y)).mp k).iso z⟩
  · rintro ⟨c,h,k⟩
    exact ⟨c,h,((start_outcome h h (ofAnnals_iso.mpr x) (ofAnnals_iso.mpr y)).mpr
      (k.iso (iso_symm z)))⟩

theorem eliminateLate_congr (x : P.toData.Iso P'.toData) (y : Q.toData.Iso Q'.toData)
    (z : Z.toData.Iso Z'.toData) : EliminateLate f P Q Z ↔ EliminateLate f P' Q' Z' := by
  constructor
  · rintro ⟨c,h,k⟩
    exact ⟨c,h,((start_late h h (ofAnnals_iso.mpr x) (ofAnnals_iso.mpr y)).mp k).iso z⟩
  · rintro ⟨c,h,k⟩
    exact ⟨c,h,((start_late h h (ofAnnals_iso.mpr x) (ofAnnals_iso.mpr y)).mpr
      (k.iso (iso_symm z)))⟩

/-- The encoding of two proofs is a lax combinatorial proof. -/
theorem start_lax (h : Clear Ω c) (P : Annals Γ) (Q : Annals Δ) :
    (start f h (ofAnnals P) (ofAnnals Q)).X.Lax :=
  Linking.encode_lax (f:=f) (h:=h) (ofAnnals_lax P) (ofAnnals_lax Q)

/-- Every framed pair of Annals proofs has a result, of any rank and with
no condition on the inputs. -/
theorem eliminate_total (f : Compound.Frame Γ Δ Ω i j A) (h : (rootsOf Ω).Finite) (P : Annals Γ)
    (Q : Annals Δ) : ∃ Z : Annals Ω, Eliminate f P Q Z := by
  obtain ⟨c,k⟩ := exists_clear h
  obtain ⟨Z,l⟩ := normalizes (start_ok k) (start_lax (f:=f) k P Q) (start_rest k)
  exact ⟨Z,c,k,l⟩

/-- Every maximal sequence of steps from ⟨X ⩓ Y⟩ ends with an Annals proof
over the residual target. -/
theorem eliminate_sound (h : Clear Ω c) {t : State}
    (r : Run (start f h (ofAnnals P) (ofAnnals Q)) t) (stop : ∀ u, ¬ Step t u) :
    ∃ Z : Annals Ω, t.X.Iso (ofAnnals Z) ∧ Eliminate f P Q Z := by
  obtain ⟨Z,i,o⟩ := maximal_run (start_ok h) (start_lax h P Q) (start_rest h) r stop
  exact ⟨Z,i,c,h,o⟩

/-! ## When the encoding is an Annals proof -/

/-- The proof has a vertex at the root i. -/
def Meets (X : Annals Γ) (i : Addr) : Prop := ∃ v, (X.h v).z = i

lemma ofAnnals_reaches (X : Annals Γ) (i : Addr) :
    (ofAnnals X).Reaches Set.univ i ↔ Meets X i := by
  obtain ⟨φ,_,_,over⟩ := ofAnnals_data X
  have k (u : Token (ofAnnals X).ι) : ((ofAnnals X).loc u).1 = (X.h (φ u)).z := by
    rw [← (ofAnnals X).site_loc]
    exact congrArg Weak.Site.z (over u).symm
  constructor
  · rintro ⟨u,_,e⟩; exact ⟨φ u,(k u).symm.trans e⟩
  · rintro ⟨v,e⟩
    obtain ⟨u,rfl⟩ := φ.surjective v
    exact ⟨u,Set.mem_univ _,(k u).trans e⟩

/-- ⟨X ⩓ Y⟩ lifts everywhere iff both cut fibres are empty or both are not. -/
theorem encoding_proof (h : Clear Ω c) (P : Annals Γ) (Q : Annals Δ) :
    (∃ W : Annals (cutTarget Ω c A), (ofAnnals W).Iso ((ofAnnals P).encode (ofAnnals Q) f h)) ↔
      (Meets P i ↔ Meets Q j) := by
  have key : ((ofAnnals P).encode (ofAnnals Q) f h).Lifts Set.univ ↔ (Meets P i ↔ Meets Q j) := by
    have := Linking.encode_lifts (X:=ofAnnals P) (Y:=ofAnnals Q) (f:=f) (h:=h)
      (K:=Set.univ) (J:=Set.univ)
    rw [Linking.both_univ] at this
    refine this.trans ⟨fun k => ?_,fun k => ⟨ofAnnals_lifts P,ofAnnals_lifts Q,?_⟩⟩
    · rw [← ofAnnals_reaches,← ofAnnals_reaches]; exact k.2.2
    · rw [ofAnnals_reaches,ofAnnals_reaches]; exact k
  rw [← key]
  constructor
  · rintro ⟨W,e⟩
    exact e.lifts.mp (ofAnnals_lifts W)
  · intro k
    obtain ⟨n,_⟩ := start_lax (f:=f) h P Q
    exact ⟨_,ofAnnals_proof _ ⟨n⟩ k⟩

end PWS.LKStar.Hughes
