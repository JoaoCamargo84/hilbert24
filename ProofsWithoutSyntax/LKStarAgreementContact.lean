import ProofsWithoutSyntax.LKStarAgreementGap
import ProofsWithoutSyntax.LKStarAgreementOrderedInvariant

/-!
# Contact is weaker than agreement

At `Gap.cut` one early run reaches the result of G8b and another one does not. So the two
conditions differ even if every leaf of the cut formula is used once. At `Gap.lost` no run
reaches the result of G8b, although there is no bridge.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Image (Annals strongProof)
open Linking State Eval
open Atomic (StrongAt)
open Perm (Addr ASeq PT)
open Sample (p n ax par tens)

namespace Eval

/-- The end of the run that takes the given choices. -/
def path (F : ℕ → Formula) (g : Tab → Tab) (cs : List ℕ) : List ℕ → Tab → Option Tab :=
  List.rec (fun K T => List.casesOn K (some (hub F T)) fun _ _ => none)
    (fun i _ r K T => List.casesOn K (some (hub F T)) fun _ _ =>
      Option.rec none (fun p => r p.1 p.2) (next F K (g T))[i]?) cs

lemma path_mem {F : ℕ → Formula} {g : Tab → Tab} {R : Tab} : ∀ {cs K T n}, cs.length < n →
    path F g cs K T = some R → R ∈ runs F g n K T := by
  intro cs
  induction cs with
  | nil =>
    intro K T n l h
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt l)
    cases K with
    | nil => cases h; exact List.mem_singleton_self _
    | cons => cases h
  | cons i cs ih =>
    intro K T n l h
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) l))
    cases K with
    | nil => cases h; exact List.mem_singleton_self _
    | cons c K =>
      change Option.rec (motive:=fun _ => Option Tab) none (fun p => path F g cs p.1 p.2)
        (next F (c :: K) (g T))[i]? = some R at h
      cases e : (next F (c :: K) (g T))[i]? with
      | none => rw [e] at h; cases h
      | some p =>
        rw [e] at h
        change R ∈ spread (next F (c :: K) (g T)) fun p => runs F g n p.1 p.2
        rw [spread_eq]
        exact List.mem_flatMap.mpr ⟨p,List.mem_of_getElem? e,
          ih (Nat.lt_of_succ_lt_succ l) h⟩


/-- Whether the run with these choices ends at the table of G8b. -/
def reachesTarget (k : Trial) (cs : List ℕ) : Option Bool :=
  Option.rec none (fun s => Option.rec none (fun C => Option.rec none
      (fun R => cond (Nat.beq (size R) 0) none (some (twin R C)))
        (path (scheme k.A (remain 1 2 s.1 s.2)) (hub (scheme k.A (remain 1 2 s.1 s.2))) cs [128]
          (join 128 1 2 (table k.x) (table k.y))))
    (target k.A s.1 s.2 (remain 1 2 s.1 s.2) (table k.x) (table k.y)
      (join 128 1 2 (table k.x) (table k.y)))) (setting k)

/-- One run is enough for a result of early collection. -/
theorem reachesTarget_spec {k : Trial} {cs : List ℕ} {b : Bool} (l : cs.length < 8)
    (h : reachesTarget k cs = some b) (c : k.Cut) :
    ∃ Z, Trial.Early c Z ∧ (Trial.Large c Z ↔ b = true) := by
  unfold reachesTarget at h
  cases i : setting k with
  | none => rw [i] at h; cases h
  | some s =>
    rw [i] at h
    obtain ⟨c',s,bx,by_⟩ := setting_spec (G:=s.1) (H:=s.2) i
    obtain rfl : c' = c := rfl
    dsimp only at h
    cases t : target k.A _ _ (remain 1 2 _ _) (table k.x) (table k.y)
      (join 128 1 2 (table k.x) (table k.y)) with
    | none => rw [t] at h; cases h
    | some C =>
      rw [t] at h
      dsimp only at h
      cases e : path (scheme k.A (remain 1 2 _ _)) (hub (scheme k.A (remain 1 2 _ _))) cs [128]
        (join 128 1 2 (table k.x) (table k.y)) with
      | none => rw [e] at h; cases h
      | some R =>
        rw [e] at h
        have p := strong_shows c'.left bx
        have q := strong_shows c'.right by_
        have ne : R ≠ [] := by rintro rfl; cases h
        have nz : Nat.beq (size R) 0 = false := beq_false.mpr fun q => ne (by
          rw [size_eq] at q; exact List.length_eq_zero_iff.mp q)
        change cond (Nat.beq (size R) 0) none (some (twin R C)) = _ at h
        rw [nz,Bool.cond_false] at h
        obtain ⟨Z,z,w⟩ := ((s.early p q).2 R (path_mem l e)).resolve_left ne
        refine ⟨Z,z,((s.large p q (strong_free c'.left bx) (strong_free c'.right by_) t) Z).trans ?_⟩
        rw [← Option.some.inj h,twin_iff]
        exact ⟨shows_same w,fun k => w.like k⟩

end Eval

namespace Gap

lemma first_run : Eval.reachesTarget cut [0,1,0,0,0,0,0] = some true := by decide +kernel

lemma second_run : Eval.reachesTarget cut [0,0,0,0,0,0,0] = some false := by decide +kernel

/-- For these inputs contact holds and agreement fails. -/
theorem contact_only : cut.Partly := by
  obtain ⟨k,_⟩ := separates
  obtain ⟨Y,y,a⟩ := Eval.reachesTarget_spec (by decide) first_run k
  obtain ⟨Z,z,b⟩ := Eval.reachesTarget_spec (by decide) second_run k
  exact ⟨k,⟨Y,y,a.mpr rfl⟩,Z,z,fun l => Bool.false_ne_true (b.mp l)⟩

/-- The cut formula is (p̄ ∨ p) ∧ (p̄ ∨ p). The first proof has no context, and the second one
has the context (p ∨ p̄) ∧ p̄, p. -/
def lost : Trial := ⟨conj (disj n p) (disj n p),
  tens [0] (par [0,0] (ax [1,0,0] [0,0,0])) (par [1,0] (ax [1,1,0] [0,1,0])),
  par [1] (tens [2] (par [0,2] (tens [0,1] (tens [1,1] (ax [0,1,1] [1,0,2]) (ax [0,0,1] [1,1,1]))
    (ax [0,0,2] [1,0,1]))) (ax [3] [1,2]))⟩

lemma lost_verdict : Eval.verdict lost = some (false,true) := by decide +kernel

/-- No early run reaches the result of G8b. -/
theorem lost_apart : lost.Apart := Trial.apart lost_verdict

/-- The table of the encoding. -/
def K : Tab := join 128 1 2 (table lost.x) (table lost.y)

lemma lost_ready : (setting lost).isSome = true := by decide +kernel

lemma lost_simple : simply lost = true := by decide +kernel

lemma lost_once : ∀ u v : Token (Fin K.length), (K.table.loc u).1 ≠ [7] →
    K.table.loc u = K.table.loc v → u = v := by
  have : ∀ u v : Token (Fin K.length), (pick K[u.1] u.2).root ≠ 128 →
      (pick K[u.1] u.2).root = (pick K[v.1] v.2).root →
        (pick K[u.1] u.2).path = (pick K[v.1] v.2).path → u = v := by decide +kernel
  exact fun u v a e => this u v (fun h => a ((congrArg dec h).trans dec_cut))
    (dec_inj.mp (congrArg Prod.fst e)) (congrArg Prod.snd e)

lemma lost_split : ∀ u v : Token (Fin K.length), (0 : ℕ) = 0 →
    (K.table.loc u).1 = [7] → (K.table.loc v).1 = [7] → (K.table.loc (mate u)).1 ≠ [7] →
      (K.table.loc (mate v)).1 ≠ [7] → parting (conj lost.A lost.A.dual) (K.table.loc u).2
        (K.table.loc v).2 = false := by
  have : ∀ u v : Token (Fin K.length), (pick K[u.1] u.2).root = 128 →
      (pick K[v.1] v.2).root = 128 → (pick K[u.1] !u.2).root ≠ 128 →
        (pick K[v.1] !v.2).root ≠ 128 → parting (conj lost.A lost.A.dual) (pick K[u.1] u.2).path
          (pick K[v.1] v.2).path = false := by decide +kernel
  have go {n} : dec n = [7] ↔ n = 128 := by rw [← dec_cut]; exact dec_inj
  exact fun u v _ a b c d => this u v (go.mp a) (go.mp b) (mt go.mpr c) (mt go.mpr d)

/-- The necessary condition holds here and there is no contact. Every leaf of the cut formula
is used once, and every leaf of the context at most once. So there is also no order. -/
theorem lost_conditions : ∃ k : lost.Cut,
    OnceEach (strongProof k.left) (strongProof k.right) [0] [1] lost.A ∧
      (∀ c (h : Clear lost.rest c),
        Sparse (start k.frame h (ofAnnals (strongProof k.left)) (ofAnnals (strongProof k.right)))) ∧
      Unbridged k.frame (strongProof k.left) (strongProof k.right) ∧
        ¬ Ordered k.frame (strongProof k.left) (strongProof k.right) ∧
          ∀ Z, Trial.Early k Z → ¬ Trial.Large k Z := by
  obtain ⟨⟨G,H⟩,e⟩ := Option.isSome_iff_exists.mp lost_ready
  obtain ⟨k,s,bx,by_⟩ := setting_spec e
  have d₁ : dec 1 = [0] := dec_code [0]
  have d₂ : dec 2 = [1] := dec_code [1]
  have d₇ : dec 128 = [7] := dec_code [7]
  have h : Clear lost.rest [7] := by
    obtain ⟨_,_,a,b,_⟩ := s.parts
    have := flat_clear (n:=7) a b
    rw [dec_code] at this
    rw [s.rest]; exact this
  have a := strong_shows k.left bx
  have b := strong_shows k.right by_
  have sh : (start k.frame h (ofAnnals (strongProof k.left)) (ofAnnals (strongProof k.right))).X.Shows
      K.table := by
    have := (a.encode b k.frame h).like (by
      have := same_join (c:=128) (i:=1) (j:=2) (T:=table lost.x) (S:=table lost.y)
      rw [d₁,d₂,d₇] at this
      exact this)
    exact this
  have root : (start k.frame h (ofAnnals (strongProof k.left)) (ofAnnals (strongProof k.right))).Γ
      [7] = some (conj lost.A lost.A.dual) :=
    cut_at (Ω:=lost.rest) (c:=[7]) (A:=lost.A)
  have once : OnceEach (strongProof k.left) (strongProof k.right) [0] [1] lost.A := by
    have x := lone_iff (c:=1) (A:=lost.A) a (by rw [d₁]; exact k.frame.first)
    have y := lone_iff (c:=2) (A:=lost.A.dual) b (by rw [d₂]; exact k.frame.second)
    rw [d₁] at x
    rw [d₂] at y
    obtain ⟨p,q⟩ := cond_true_iff.mp lost_simple
    exact ⟨x.mp p,y.mp q⟩
  obtain ⟨k',ap⟩ := lost_apart
  refine ⟨k,once,fun c g => ?_,(criteria_at k.frame h).2.mpr (unbridged rfl sh root (fun _ => 0)
    (fun _ _ _ _ => rfl) lost_split),fun o => ?_,ap⟩
  · obtain ⟨e⟩ := start_same (ρ₁:=1) (ρ₂:=1) (X:=strongProof k.left) (Y:=strongProof k.right)
      (X':=strongProof k.left) (Y':=strongProof k.right)
      ⟨rfl,rfl,fun _ => rfl,fun _ => rfl⟩ k.frame k.frame h g (Linking.renames_id.mpr (.refl _))
      (Linking.renames_id.mpr (.refl _))
    exact e.sparse_iff.mp (sparse_of rfl sh lost_once)
  · have t := s.parts
    obtain ⟨Z,z,l⟩ := ordered_contact k.frame
      ⟨s.first ▸ flat_incomp t.1,s.first ▸ seqOf_finite _⟩
      ⟨s.second ▸ flat_incomp t.2.1,s.second ▸ seqOf_finite _⟩ s.incomp
      (strong_free k.left bx) (strong_free k.right by_) once o
    exact ap Z z l

end Gap

end PWS.LKStar.Hughes
