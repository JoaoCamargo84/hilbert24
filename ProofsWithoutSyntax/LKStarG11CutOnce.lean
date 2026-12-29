import ProofsWithoutSyntax.LKStarHughesCounts
import ProofsWithoutSyntax.LKStarHughesSingle

/-!
# The cuts of the sample that use every leaf of the cut formula once

There are 290 of them. Early collection has exactly the results of G8b in 258, and no result of
G8b in the other 32. The 12 cuts where it has results of G8b and others are among the 18 cuts
that use a leaf twice.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula Linking
open Perm (Addr ASeq PT)
open Image (Annals strongProof)

/-- Both inputs use the cut formula as a single copy. -/
def Trial.SingleUse (k : Trial) : Prop :=
  ∃ c : k.Cut, Single (strongProof c.left) [0] ∧ Single (strongProof c.right) [1]

namespace Eval

variable {Γ : ASeq} {T : Tab} {X : Linking Γ} {c : ℕ} {A : Formula}

/-- Two ends lie at the same leaf below the root c. -/
def doubled (c : ℕ) (T : Tab) : Bool :=
  someOf (fun x => cond (Nat.beq x.2.root c) (someOf (fun y => cond (Nat.beq y.2.root c)
    (cond (same x.2.path y.2.path) (cond (Nat.beq x.1 y.1) false true) false) false) (seats T))
      false) (seats T)

lemma of_cond {a b : Bool} (h : cond a b false = true) : a = true ∧ b = true := by
  cases a
  · exact (Bool.false_ne_true h).elim
  · exact ⟨rfl,h⟩

theorem doubled_spec (h : X.Shows T.table) (d : doubled c T = true) : ¬ X.Lone (dec c) A := by
  obtain ⟨e,_,loc⟩ := h
  unfold doubled at d
  rw [someOf_eq] at d
  obtain ⟨x,mx,d⟩ := d
  obtain ⟨rx,d⟩ := of_cond d
  rw [someOf_eq] at d
  obtain ⟨y,my,d⟩ := d
  obtain ⟨ry,d⟩ := of_cond d
  obtain ⟨p,d⟩ := of_cond d
  obtain ⟨u,rfl⟩ := mem_seats.mp mx
  obtain ⟨v,rfl⟩ := mem_seats.mp my
  intro l
  have eu : X.loc (e u.1,u.2) = (dec c,(pick T[u.1] u.2).path) :=
    (loc u).trans (Prod.ext (congrArg dec (beq_iff.mp rx)) rfl)
  have ev : X.loc (e v.1,v.2) = (dec c,(pick T[u.1] u.2).path) :=
    (loc v).trans (Prod.ext (congrArg dec (beq_iff.mp ry)) (same_iff.mp p).symm)
  have q := l.one eu ev
  have q : u = v := Prod.ext (e.injective (congrArg Prod.fst q)) (congrArg Prod.snd q :)
  subst q
  rw [beq_iff.mpr rfl] at d
  cases d

/-- Some leaf of the cut formula is used twice. -/
def many (k : Trial) : Bool := cond (doubled 1 (table k.x)) true (doubled 2 (table k.y))

def solo (k : Trial) : Bool := cond (setting k).isSome
  (cond (lone 1 k.A (table k.x)) (lone 2 k.A.dual (table k.y)) false) false

def told (k : Trial) : Bool := cond (many k) (setting k).isSome (solo k)

lemma single_lone {t : PT} (h : Perm.Proves t t.concl) {i : Addr} {F : Formula}
    (e : t.concl i = some F) :
    Single (strongProof h) i ↔ (ofAnnals (strongProof h)).Lone i F := by
  have a : Compound.Target t.concl := ⟨h.2.2,Image.roots_finite t⟩
  exact single_iff a e ((Image.strong_image_iff a.inc _).mp ⟨t,h,Image.iso_refl _⟩).2

lemma of_or {a b : Bool} (h : cond a true b = true) : a = true ∨ b = true := by
  cases a
  · exact .inr h
  · exact .inl rfl

theorem told_spec {k : Trial} (h : told k = true) : k.SingleUse ↔ many k = false := by
  have shown (c : k.Cut) (bx : Basic k.x) (by_ : Basic k.y) :
      (Single (strongProof c.left) [0] ↔ (ofAnnals (strongProof c.left)).Lone (dec 1) k.A) ∧
      (Single (strongProof c.right) [1] ↔ (ofAnnals (strongProof c.right)).Lone (dec 2) k.A.dual) ∧
      (ofAnnals (strongProof c.left)).Shows (table k.x).table ∧
        (ofAnnals (strongProof c.right)).Shows (table k.y).table :=
    have one : dec 1 = [0] := by rw [← (by decide +kernel : code [0] = 1),dec_code]
    have two : dec 2 = [1] := by rw [← (by decide +kernel : code [1] = 2),dec_code]
    ⟨by rw [one]; exact single_lone c.left c.frame.first,by
      rw [two]; exact single_lone c.right c.frame.second,
      strong_shows c.left bx,strong_shows c.right by_⟩
  have parts (h : (setting k).isSome = true) : ∃ _ : k.Cut, Basic k.x ∧ Basic k.y := by
    obtain ⟨s,e⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨c,_,a,b⟩ := setting_spec (G:=s.1) (H:=s.2) e
    exact ⟨c,a,b⟩
  unfold told at h
  cases m : many k with
  | true =>
    rw [m] at h
    obtain ⟨c,bx,by_⟩ := parts h
    obtain ⟨a,b,sx,sy⟩ := shown c bx by_
    refine iff_of_false (fun ⟨_,p,q⟩ => ?_) (by simp)
    rcases of_or m with d|d
    · exact doubled_spec sx d (a.mp p)
    · exact doubled_spec sy d (b.mp q)
  | false =>
    rw [m] at h
    obtain ⟨i,h⟩ := of_cond h
    obtain ⟨l,r⟩ := of_cond h
    obtain ⟨c,bx,by_⟩ := parts i
    obtain ⟨a,b,sx,sy⟩ := shown c bx by_
    exact iff_of_true ⟨c,a.mpr (lone_spec sx l),b.mpr (lone_spec sy r)⟩ rfl

end Eval

namespace Sample

lemma listed_told : Eval.every Eval.told listed = true := by decide +kernel
lemma mirrored_told : Eval.every Eval.told mirrored = true := by decide +kernel

lemma once_iff : ∀ k ∈ sample, k.SingleUse ↔ Eval.many k = false := by
  have a := listed_told
  have b := mirrored_told
  rw [Eval.every_eq] at a b
  exact fun k m => Eval.told_spec ((List.mem_append.mp m).elim (a k) (b k))

lemma twice_tally : Tally (listed.filter Eval.many ++ mirrored.filter Eval.many) 6 12 0 :=
  Eval.tally_spec (by decide +kernel)

lemma count_once (p : Trial → Prop) (n : ℕ) (t : sample.countP (fun k => p k) = n) (m : ℕ)
    (h : (listed.filter Eval.many ++ mirrored.filter Eval.many).countP (fun k => p k) = m) :
    sample.countP (fun k => k.SingleUse ∧ p k) + m = n := by
  rw [← List.filter_append] at h
  change (sample.filter Eval.many).countP _ = m at h
  rw [← t,← h,List.countP_filter,List.countP_congr (q:=fun k => decide (p k) && !Eval.many k)
    fun k m => by simp [once_iff k m,and_comm]]
  generalize sample = L
  induction L with
  | nil => rfl
  | cons k L ih =>
    simp only [List.countP_cons] at ih ⊢
    by_cases q : p k <;> cases Eval.many k <;> simp [q] at ih ⊢ <;> omega

/-- 290 cuts of the sample use every leaf of the cut formula once on both sides. Early
collection has exactly the results of G8b in 258 of them and no result of G8b in 32. -/
theorem single_counts : sample.countP (fun k => k.SingleUse) = 290 ∧
    sample.countP (fun k => k.SingleUse ∧ k.Agree) = 258 ∧
      sample.countP (fun k => k.SingleUse ∧ k.Partly) = 0 ∧
        sample.countP (fun k => k.SingleUse ∧ k.Apart) = 32 := by
  obtain ⟨_,_,a,b,c⟩ := sample_counts
  refine ⟨?_,?_,?_,?_⟩
  · rw [List.countP_congr (q:=fun k => !Eval.many k) fun k m => by simp [once_iff k m]]
    decide +kernel
  · have := count_once _ _ a _ twice_tally.agree; omega
  · have := count_once _ _ b _ twice_tally.partly; omega
  · have := count_once _ _ c _ twice_tally.apart; omega

end Sample

end PWS.LKStar.Hughes
