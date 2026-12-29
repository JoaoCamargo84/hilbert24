import ProofsWithoutSyntax.LKStarTreeIso

noncomputable section
open scoped Classical

namespace PWS.LKStar.CutTree

open Image
open Perm (Addr ASeq)

/-! # Fibre sizes in the two atomic orientations

In the copied input each residual vertex occurs once per receiving hit.
In the receiving input only the partners of the cut hits are multiplied.
Work on the actual preimage of a specified root, without assuming a
canonical signing for either input or the output.
-/

def hits {Γ : ASeq} (X : Annals Γ) (z : Addr) :=
  Nat.card {u // (X.h u).z = z}

theorem iso_hits {Γ : ASeq} {X Y : Annals Γ} (h : X.toData.Iso Y.toData) (z : Addr) :
    hits X z = hits Y z := by
  obtain ⟨e,_,_,p⟩ := h
  apply Nat.card_congr (e.subtypeEquiv ?_)
  intro x
  have k : Y.h (e x) = X.h x := p x
  rw [k]

theorem iso_size {Γ : ASeq} {X Y : Annals Γ} (h : X.toData.Iso Y.toData) :
    Nat.card X.W = Nat.card Y.W := by
  obtain ⟨e,_⟩ := h
  exact Nat.card_congr e

theorem tag_hits {V : Type} [Fintype V] {Γ : ASeq} (v : V) (X : Annals Γ) (z : Addr) :
    hits (tagProof v X) (tag v z) = hits X z := by
  unfold hits
  apply Nat.card_congr ((Equiv.refl X.W).subtypeEquiv ?_)
  intro x
  exact tag_eq.trans (and_iff_right rfl)

namespace Fibre

open Atomic

abbrev Signed (L : Port) (z : Addr) := {u : L.T // (L.tip u).z = z}
abbrev Moved (L : Port) (z : Addr) := {u : Signed L z // L.used u.val.1}
abbrev Fixed (L : Port) (z : Addr) := {u : Signed L z // ¬ L.used u.val.1}
abbrev Out {L R : Port} {Ω : ASeq} (h : Frame L R Ω) (z : Addr) :=
  {u : Ends L R // (h.tip u).z = z}

theorem signed_card (L : Port) (z : Addr) : Nat.card (Signed L z) = hits L.X z :=
  Nat.card_congr (L.d.e.subtypeEquiv fun _ => Iff.rfl)

theorem partition (L : Port) (z : Addr) :
    Nat.card (Moved L z) + Nat.card (Fixed L z) = hits L.X z := by
  rw [← signed_card, ← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl (fun u : Signed L z => L.used u.val.1))

variable {L R : Port} {Ω : ASeq} {z : Addr}

lemma from_left (h : Frame L R Ω) (n : z ≠ L.x) (k : L.Γ z ≠ none) (w : Out h z) :
    ∃ u : Signed L z, proj L R w.val = .inl u.val := by
  have p := w.property
  cases e : proj L R w.val with
  | inl u =>
    rw [h.left_tip e] at p
    exact ⟨⟨u,p⟩,rfl⟩
  | inr q =>
    rw [h.right_tip e] at p
    have a : (R.tip q.2).z = z := p
    subst z
    exact (h.apart n k (proj_right e).1
      (Option.ne_none_iff_exists'.mpr ⟨_,(R.tip q.2).live⟩)).elim

def toRight (h : Frame L R Ω) (n : z ≠ R.x) (v : L.Hit × Signed R z) : Out h z :=
  ⟨cp v.1 v.2.val,by
    rw [h.right_tip (proj_cp v.1 (v:=v.2.val) (fun p => n (v.2.property.symm.trans p)))]
    exact v.2.property⟩

theorem right_bijective (h : Frame L R Ω) (n : z ≠ R.x) (k : R.Γ z ≠ none) :
    Function.Bijective (toRight h n) := by
  have p (a : L.Hit × Signed R z) :
      proj L R (toRight h n a).val = .inr (a.1,a.2.val) :=
    proj_cp _ (fun t => n (a.2.property.symm.trans t))
  constructor
  · intro x y eq
    have m := Sum.inr.inj ((p x).symm.trans ((congrArg (fun w => proj L R w.val) eq).trans (p y)))
    exact Prod.ext (Prod.mk.inj m).1 (Subtype.ext (Prod.mk.inj m).2)
  · intro w
    have a := w.property
    cases e : proj L R w.val with
    | inl u =>
      rw [h.left_tip e] at a
      have t : (L.tip u).z = z := a
      subst z
      exact (h.swap.apart n k (proj_left h e)
        (Option.ne_none_iff_exists'.mpr ⟨_,(L.tip u).live⟩)).elim
    | inr q =>
      rw [h.right_tip e] at a
      exact ⟨(q.1,⟨q.2,a⟩),Subtype.ext (proj_right e).2.symm⟩

theorem right_hits (h : Frame L R Ω) (ok : Allowed L R) (n : z ≠ R.x) (k : R.Γ z ≠ none) :
    hits (compose h ok) z = L.mult * hits R.X z := by
  rw [← signed_card,Port.mult,← Nat.card_prod]
  exact Nat.card_congr (Equiv.ofBijective _ (right_bijective h n k)).symm

/-- Each moved end has the polarity of the opposite cut port. -/
lemma moved_sign (h : Frame L R Ω) (n : z ≠ L.x) (u : Moved L z) :
    u.val.val.2 = R.s := by
  have a : u.val.val.2 ≠ L.s := by
    intro eq
    have p : L.atRoot u.val.val := by
      have t : (u.val.val.1,L.s) = u.val.val := Prod.ext rfl eq.symm
      exact t ▸ (show L.atRoot (u.val.val.1,L.s) from u.property)
    exact n (u.val.property.symm.trans p)
  rw [h.sign]
  exact (show ∀ x y : Bool, x ≠ y → x = !y by decide) _ _ a

def oldEnd (L R : Port) {z : Addr} (u : Fixed L z) : Ends L R :=
  old ⟨u.val.val.1,u.property⟩ u.val.val.2

def newEnd (L R : Port) {z : Addr} (u : Moved L z) (v : R.Hit) : Ends L R :=
  cp ⟨u.val.val.1,u.property⟩ (v.val,R.s)

lemma old_proj (u : Fixed L z) :
    proj L R (oldEnd L R u) = .inl u.val.val := rfl

lemma new_proj (h : Frame L R Ω) (n : z ≠ L.x) (u : Moved L z) (v : R.Hit) :
    proj L R (newEnd L R u v) = .inl u.val.val := by
  unfold newEnd
  rw [proj_hit _ (v:=(v.val,R.s)) v.property]
  simp only [← moved_sign h n u,Prod.mk.eta]

def toLeft (h : Frame L R Ω) (n : z ≠ L.x) : (Moved L z × R.Hit) ⊕ Fixed L z → Out h z
  | .inl (u,v) => ⟨newEnd L R u v,by rw [h.left_tip (new_proj h n u v)]; exact u.val.property⟩
  | .inr u => ⟨oldEnd L R u,by rw [h.left_tip (old_proj u)]; exact u.val.property⟩

theorem left_bijective (h : Frame L R Ω) (n : z ≠ L.x) (k : L.Γ z ≠ none) :
    Function.Bijective (toLeft h n) := by
  constructor
  · rintro (⟨u,v⟩|x) (⟨s,t⟩|y) a
    · have b := congrArg Subtype.val a
      have d := Sum.inl.inj ((new_proj h n u v).symm.trans
        ((congrArg (proj L R) b).trans (new_proj h n s t)))
      have e := Sum.inr.inj (congrArg Prod.fst b)
      exact congrArg Sum.inl (Prod.ext (Subtype.ext (Subtype.ext d))
        (Subtype.ext (congrArg Prod.snd e)))
    · exact (Sum.inr_ne_inl (congrArg Prod.fst (congrArg Subtype.val a))).elim
    · exact (Sum.inl_ne_inr (congrArg Prod.fst (congrArg Subtype.val a))).elim
    · have d := Sum.inl.inj ((old_proj x).symm.trans
        ((congrArg (proj L R) (congrArg Subtype.val a)).trans (old_proj y)))
      exact congrArg Sum.inr (Subtype.ext (Subtype.ext d))
  · rintro ⟨⟨i|⟨i,j⟩,b⟩,p⟩
    · have a : (L.tip (i.val,b)).z = z := by
        change (h.tip (old i b)).z = z at p
        rw [h.left_tip (proj_old i b)] at p
        exact p
      exact ⟨.inr ⟨⟨(i.val,b),a⟩,i.property⟩,rfl⟩
    · let w : Out h z := ⟨cp i (j,b),p⟩
      obtain ⟨u,e⟩ := from_left h n k w
      change proj L R (cp i (j,b)) = _ at e
      by_cases m : R.atRoot (j,b)
      · have a := (Port.root_info m).2
        change b = R.s at a
        subst b
        rw [proj_hit i m] at e
        have a : (L.tip (i.val,R.s)).z = z := (Sum.inl.inj e).symm ▸ u.property
        exact ⟨.inl (⟨⟨(i.val,R.s),a⟩,i.property⟩,⟨j,m⟩),rfl⟩
      · rw [proj_cp i m] at e
        contradiction

theorem left_hits (h : Frame L R Ω) (ok : Allowed L R) (n : z ≠ L.x) (k : L.Γ z ≠ none) :
    hits (compose h ok) z = Nat.card (Moved L z) * R.mult + Nat.card (Fixed L z) := by
  rw [Port.mult,← Nat.card_prod,← Nat.card_sum]
  exact Nat.card_congr (Equiv.ofBijective _ (left_bijective h n k)).symm

end Fibre
end PWS.LKStar.CutTree
