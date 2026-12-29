import ProofsWithoutSyntax.LKStarG13Spin
import ProofsWithoutSyntax.LKStarNInst

/-! # G13 D1: rotations and normal forms, part 2

`Rotation.nrm`: the normal forms of two proofs that differ by one rotation differ by rotations only,
for every set of dead roots. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Full

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm

variable {p q t u v a b m n P Q R : FPT} {x y z : Addr} {A B : Formula} {r s : URule}
  {S T : Set Addr} {Γ Γ' : ASeq} {c : ℕ} {d e : Bool}

/-! ## More dead roots leave less -/

lemma force_mono {D E : Prop} (e : S ⊆ T) (i : D → E) : force S y D ⊆ force T y E := by
  intro z m
  simp only [force,Set.mem_ofPred_eq] at m ⊢
  split_ifs at m ⊢
  · exact i m
  · exact e m

lemma pull_mono (e : S ⊆ T) : pull S r x ⊆ pull T r x := by
  intro z m
  rw [mem_pull] at m ⊢
  split_ifs at m ⊢ <;> exact e m

/-- What is dead stays dead. -/
theorem nrm_mono (h : FGood t) (e : S ⊆ T) (n : (nrm t S).concl z = none) :
    (nrm t T).concl z = none := by
  induction t generalizing S T z with
  | ax x y k | ident x y A =>
    simp only [nrm] at n ⊢
    by_cases j : x ∈ T ∨ y ∈ T
    · rw [ite_eq_left j]; rfl
    · rw [ite_eq_right (mt (Or.imp (e ·) (e ·)) j)] at n; rwa [ite_eq_right j]
  | star => rfl
  | mark x p ih => exact ih h.mark (Set.insert_subset_insert e) n
  | wk x A p ih => exact ih h.wk e n
  | mix p q ip iq =>
    obtain ⟨n1,n2⟩ := jn_none.mp n
    exact jn_none.mpr ⟨ip h.mix.1 e n1,iq h.mix.2 e n2⟩
  | un r x p ih =>
    by_cases i : z ∈ Inputs r x
    · exact nrm_absent h T (unOp_input _ _ i)
    have ha S := nrm_good h.un (pull S r x)
    have sub S := nrm_live h.un (pull S r x)
    have k {z} : (nrm p (pull S r x)).concl z = none → (nrm p (pull T r x)).concl z = none :=
      ih h.un (pull_mono e)
    simp only [nrm] at n ⊢
    by_cases zx : z = x
    · subst zx
      have dd := reb_head h (ha S) (nrm_sub h.un _) n
      rw [reb_dead fun z i => k (dd z i)]
      exact nrm_absent h.un _ h.1.2.2
    rw [reb_side h (ha S) (sub S) zx i] at n
    rw [reb_side h (ha T) (sub T) zx i]
    exact k n
  | and x p q ip iq =>
    by_cases z0 : z = 0::x
    · subst z0; exact nrm_absent h T (andOp_zero _ _ _)
    by_cases z1 : z = 1::x
    · subst z1; exact nrm_absent h T (andOp_one _ _ _)
    obtain ⟨_,_,px,qx,_⟩ := h.and_facts
    have jp {D E : Prop} (i : D → E) {z} : (nrm p (force S (0::x) D)).concl z = none →
        (nrm p (force T (0::x) E)).concl z = none := ip h.and.1 (force_mono e i)
    have jq {D E : Prop} (i : D → E) {z} : (nrm q (force S (1::x) D)).concl z = none →
        (nrm q (force T (1::x) E)).concl z = none := iq h.and.2 (force_mono e i)
    have tt {D : Prop} : D → True := fun _ => trivial
    simp only [nrm] at n ⊢
    by_cases k : (nrm p (force T (0::x) (x ∈ T))).concl (0::x) = none
    · rw [ite_eq_left k]
      have w : nrm p (force T (0::x) True) = nrm p (force T (0::x) (x ∈ T)) := by
        have := nrm_force h.and.1 k True tt
        rwa [show force (force T (0::x) (x ∈ T)) (0::x) True = force T (0::x) True by
          ext y; by_cases i : y = 0::x <;> simp [force,i]] at this
      by_cases zx : z = x
      · subst zx; exact jn_none.mpr ⟨nrm_absent h.and.1 _ px,nrm_absent h.and.2 _ qx⟩
      split_ifs at n with l l'
      · obtain ⟨n1,n2⟩ := jn_none.mp n
        exact jn_none.mpr ⟨jp (e ·) n1,jq id n2⟩
      · obtain ⟨n1,n2⟩ := jn_none.mp n
        exact jn_none.mpr ⟨w ▸ jp id n1,jq tt n2⟩
      · rw [and_concl_of_ne zx z0 z1] at n
        obtain ⟨n1,n2⟩ := Option.or_eq_none_iff.mp n
        exact jn_none.mpr ⟨jp (e ·) n1,jq tt n2⟩
    rw [ite_eq_right k]
    rw [ite_eq_right fun l => k (jp (e ·) l)] at n
    by_cases k' : (nrm q (force T (1::x) (x ∈ T))).concl (1::x) = none
    · rw [ite_eq_left k']
      by_cases zx : z = x
      · subst zx; exact jn_none.mpr ⟨nrm_absent h.and.1 _ px,nrm_absent h.and.2 _ qx⟩
      split_ifs at n with l'
      · obtain ⟨n1,n2⟩ := jn_none.mp n
        exact jn_none.mpr ⟨jp id n1,jq (e ·) n2⟩
      · rw [and_concl_of_ne zx z0 z1] at n
        obtain ⟨n1,n2⟩ := Option.or_eq_none_iff.mp n
        exact jn_none.mpr ⟨jp tt n1,jq (e ·) n2⟩
    rw [ite_eq_right k']
    rw [ite_eq_right fun l => k' (jq (e ·) l)] at n
    by_cases zx : z = x
    · subst zx
      simp only [FPT.concl,andOp,ite_true] at n
      exact (andSeq_live (fun l => k (jp (e ·) l)) (fun l => k' (jq (e ·) l)) n).elim
    rw [and_concl_of_ne zx z0 z1] at n ⊢
    obtain ⟨n1,n2⟩ := Option.or_eq_none_iff.mp n
    exact Option.or_eq_none_iff.mpr ⟨jp (e ·) n1,jq (e ·) n2⟩

/-! ## Conjunctions with a side -/

lemma an_good (h : FGood (an d x p q)) : FGood p ∧ FGood q := by
  cases d
  · exact h.and
  · exact h.and.symm

/-- The roots of a conjunction with a side. -/
lemma an_facts (h : FGood (an d x p q)) : p.concl (dg d::x) ≠ none ∧ q.concl (dg (!d)::x) ≠ none ∧
    p.concl x = none ∧ q.concl x = none ∧ Disj p.concl q.concl := by
  cases d
  · exact ⟨h.1.2.2.1,h.1.2.2.2.1,h.1.2.2.2.2.1,h.1.2.2.2.2.2.1,h.1.2.2.2.2.2.2⟩
  · exact ⟨h.1.2.2.2.1,h.1.2.2.1,h.1.2.2.2.2.2.1,h.1.2.2.2.2.1,fun z => (h.1.2.2.2.2.2.2 z).symm⟩

lemma force_force {D E : Prop} : force (force S z D) z E = force S z E := by
  ext y; by_cases i : y = z <;> simp [force,i]

/-- Kill a root that is dead already. -/
lemma nrm_kill (h : FGood t) {D : Prop} (n : (nrm t (force S z D)).concl z = none) :
    nrm t (force S z True) = nrm t (force S z D) := by
  have := nrm_force h n True fun _ => trivial
  rwa [force_force] at this

lemma nrm_an (h : FGood (an d x p q)) (S : Set Addr) : nrm (an d x p q) S =
    if (nrm p (force S (dg d::x) (x ∈ S))).concl (dg d::x) = none then
      jd d (nrm p (force S (dg d::x) (x ∈ S))) (nrm q (force S (dg (!d)::x) True))
    else if (nrm q (force S (dg (!d)::x) (x ∈ S))).concl (dg (!d)::x) = none then
      jd d (nrm p (force S (dg d::x) True)) (nrm q (force S (dg (!d)::x) (x ∈ S)))
    else an d x (nrm p (force S (dg d::x) (x ∈ S))) (nrm q (force S (dg (!d)::x) (x ∈ S))) := by
  cases d
  · rfl
  simp only [an,cond,nrm,jd,dg,Bool.not_true]
  split_ifs with k l l <;> try rfl
  rw [nrm_kill h.and.1 k,nrm_kill h.and.2 l]

lemma nrm_mx (S : Set Addr) : nrm (mx d p q) S = jd d (nrm p S) (nrm q S) := by cases d <;> rfl

/-! ## Conjunctions and Mix -/

lemma dg_ne (i : Indep x y) : dg d::x ≠ dg e::y := i.cons_ne_cons _ _

lemma an_side (i : Indep x y) : (an e y p q).concl (dg d::x) = none ↔
    p.concl (dg d::x) = none ∧ q.concl (dg d::x) = none := by
  have h0 : dg d::x ≠ y := i.cons_ne _
  cases e
  · simp only [an,cond]
    rw [and_concl_of_ne h0 (i.cons_ne_cons _ _) (i.cons_ne_cons _ _),Option.or_eq_none_iff]
  · simp only [an,cond]
    rw [and_concl_of_ne h0 (i.cons_ne_cons _ _) (i.cons_ne_cons _ _),Option.or_eq_none_iff,and_comm]

/-- Mix and a conjunction. -/
theorem nrm_ma (h : FGood (mx d (an e y P Q) R)) (h' : FGood (an e y (mx d P R) Q)) :
    Spins (nrm (mx d (an e y P Q) R) S) (nrm (an e y (mx d P R) Q) S) := by
  have g := nrm_good h S
  have hR : FGood R := by cases d; exacts [h.mix.2,h.mix.1]
  have hA : FGood (an e y P Q) := by cases d; exacts [h.mix.1,h.mix.2]
  have hM := (an_good h').1
  have n : R.concl (dg e::y) = none := by
    have k := (an_facts hA).1
    cases d
    · exact (hM.1.2.2 _).resolve_left k
    · exact (hM.1.2.2 _).resolve_right k
  have o D : nrm R (force S (dg e::y) D) = nrm R S := nrm_off hR n D
  have nS : (nrm R S).concl (dg e::y) = none := nrm_absent hR _ n
  rw [nrm_mx,nrm_an hA] at g ⊢
  rw [nrm_an h']
  simp only [nrm_mx,o,jd_none,nS,and_true]
  split_ifs at g ⊢ with k l
  · exact jd_jd g
  · exact jd_jd g
  · exact jd_an (ne_star k) g

/-- Two conjunctions, stated for the reductions of the three premises. -/
lemma pair_cases {s t : Prop} {P' : Prop → Prop → FPT} {q r A B' : Prop → FPT} {L M : FPT}
    (i : Indep x y)
    (p1 : ∀ b, (P' s b).concl (dg d::x) = none → P' True b = P' s b)
    (p2 : ∀ a, (P' a t).concl (dg e::y) = none → P' a True = P' a t)
    (m1 : (P' s t).concl (dg d::x) = none → (P' s True).concl (dg d::x) = none)
    (m2 : (P' s t).concl (dg e::y) = none → (P' True t).concl (dg e::y) = none)
    (hq : (q t).concl (dg (!e)::y) = none → q True = q t)
    (hr : (r s).concl (dg (!d)::x) = none → r True = r s)
    (nq : ∀ b, (q b).concl (dg d::x) = none) (nr : ∀ a, (r a).concl (dg e::y) = none)
    (hA : ∀ a, A a = if (P' a t).concl (dg e::y) = none then jd e (P' a t) (q True)
      else if (q t).concl (dg (!e)::y) = none then jd e (P' a True) (q t) else an e y (P' a t) (q t))
    (hB : ∀ b, B' b = if (P' s b).concl (dg d::x) = none then jd d (P' s b) (r True)
      else if (r s).concl (dg (!d)::x) = none then jd d (P' True b) (r s) else an d x (P' s b) (r s))
    (hL : L = if (A s).concl (dg d::x) = none then jd d (A s) (r True)
      else if (r s).concl (dg (!d)::x) = none then jd d (A True) (r s) else an d x (A s) (r s))
    (hM : M = if (B' t).concl (dg e::y) = none then jd e (B' t) (q True)
      else if (q t).concl (dg (!e)::y) = none then jd e (B' True) (q t) else an e y (B' t) (q t))
    (gL : FGood L) (gM : FGood M) : Spins L M := by
  by_cases k2 : (P' s t).concl (dg e::y) = none
  · have a1 : A s = jd e (P' s t) (q True) := by rw [hA,ite_eq_left k2]
    by_cases k1 : (P' s t).concl (dg d::x) = none
    · have b1 : B' t = jd d (P' s t) (r True) := by rw [hB,ite_eq_left k1]
      rw [ite_eq_left (by rw [a1,jd_none]; exact ⟨k1,nq _⟩),a1] at hL
      rw [ite_eq_left (by rw [b1,jd_none]; exact ⟨k2,nr _⟩),b1] at hM
      rw [hL] at gL ⊢; rw [hM]; exact jd_jd gL
    rw [ite_eq_right (by rw [a1,jd_none]; exact fun h => k1 h.1)] at hL
    by_cases l1 : (r s).concl (dg (!d)::x) = none
    · have a2 : A True = jd e (P' True t) (q True) := by rw [hA,ite_eq_left (m2 k2)]
      have b1 : B' t = jd d (P' True t) (r s) := by rw [hB,ite_eq_right k1,ite_eq_left l1]
      rw [ite_eq_left l1,a2] at hL
      rw [ite_eq_left (by rw [b1,jd_none]; exact ⟨m2 k2,nr _⟩),b1] at hM
      rw [hL] at gL ⊢; rw [hM]; exact jd_jd gL
    · have b1 : B' t = an d x (P' s t) (r s) := by rw [hB,ite_eq_right k1,ite_eq_right l1]
      rw [ite_eq_right l1,a1] at hL
      rw [ite_eq_left (by rw [b1,an_side i.symm]; exact ⟨k2,nr _⟩),b1] at hM
      rw [hM] at gM ⊢; rw [hL]; exact (jd_an (ne_star k1) gM).symm
  by_cases l2 : (q t).concl (dg (!e)::y) = none
  · have a1 : A s = jd e (P' s True) (q t) := by rw [hA,ite_eq_right k2,ite_eq_left l2]
    by_cases n1 : (P' s True).concl (dg d::x) = none
    · have b2 : B' True = jd d (P' s True) (r True) := by rw [hB,ite_eq_left n1]
      rw [ite_eq_left (by rw [a1,jd_none]; exact ⟨n1,nq _⟩),a1] at hL
      by_cases o : (B' t).concl (dg e::y) = none
      · -- both sides kill the common premise
        rw [ite_eq_left o] at hM
        have k1 : (P' s t).concl (dg d::x) ≠ none := by
          intro k1
          rw [hB,ite_eq_left k1,jd_none] at o
          exact k2 o.1
        have l1 : (r s).concl (dg (!d)::x) = none := by
          by_contra l1
          rw [hB,ite_eq_right k1,ite_eq_right l1,an_side i.symm] at o
          exact k2 o.1
        have b1 : B' t = jd d (P' True t) (r s) := by rw [hB,ite_eq_right k1,ite_eq_left l1]
        rw [b1,jd_none] at o
        have w : P' s True = P' True t := by rw [← p1 _ n1,p2 _ o.1]
        rw [b1,hq l2] at hM
        rw [w,hr l1] at hL
        rw [hL] at gL ⊢; rw [hM]; exact jd_jd gL
      · rw [ite_eq_right o,ite_eq_left l2,b2] at hM
        rw [hL] at gL ⊢; rw [hM]; exact jd_jd gL
    have k1 : (P' s t).concl (dg d::x) ≠ none := fun k => n1 (m1 k)
    rw [ite_eq_right (by rw [a1,jd_none]; exact fun h => n1 h.1)] at hL
    by_cases l1 : (r s).concl (dg (!d)::x) = none
    · have b1 : B' t = jd d (P' True t) (r s) := by rw [hB,ite_eq_right k1,ite_eq_left l1]
      rw [ite_eq_left l1] at hL
      by_cases o : (P' True t).concl (dg e::y) = none
      · rw [hA,ite_eq_left o] at hL
        rw [ite_eq_left (by rw [b1,jd_none]; exact ⟨o,nr _⟩),b1] at hM
        rw [hL] at gL ⊢; rw [hM]; exact jd_jd gL
      · rw [hA,ite_eq_right o,ite_eq_left l2] at hL
        rw [ite_eq_right (by rw [b1,jd_none]; exact fun h => o h.1),ite_eq_left l2,hB,
          ite_eq_right n1,ite_eq_left l1] at hM
        rw [hL] at gL ⊢; rw [hM]; exact jd_jd gL
    · have b1 : B' t = an d x (P' s t) (r s) := by rw [hB,ite_eq_right k1,ite_eq_right l1]
      rw [ite_eq_right l1,a1] at hL
      rw [ite_eq_right (by rw [b1,an_side i.symm]; exact fun h => k2 h.1),ite_eq_left l2,hB,
        ite_eq_right n1,ite_eq_right l1] at hM
      rw [hM] at gM ⊢; rw [hL]; exact (jd_an (ne_star n1) gM).symm
  have a1 : A s = an e y (P' s t) (q t) := by rw [hA,ite_eq_right k2,ite_eq_right l2]
  by_cases k1 : (P' s t).concl (dg d::x) = none
  · have b1 : B' t = jd d (P' s t) (r True) := by rw [hB,ite_eq_left k1]
    rw [ite_eq_left (by rw [a1,an_side i]; exact ⟨k1,nq _⟩),a1] at hL
    rw [ite_eq_right (by rw [b1,jd_none]; exact fun h => k2 h.1),ite_eq_right l2,b1] at hM
    rw [hL] at gL ⊢; rw [hM]; exact jd_an (ne_star k2) gL
  rw [ite_eq_right (by rw [a1,an_side i]; exact fun h => k1 h.1)] at hL
  by_cases l1 : (r s).concl (dg (!d)::x) = none
  · have b1 : B' t = jd d (P' True t) (r s) := by rw [hB,ite_eq_right k1,ite_eq_left l1]
    rw [ite_eq_left l1] at hL
    by_cases o : (P' True t).concl (dg e::y) = none
    · rw [hA,ite_eq_left o] at hL
      rw [ite_eq_left (by rw [b1,jd_none]; exact ⟨o,nr _⟩),b1] at hM
      rw [hL] at gL ⊢; rw [hM]; exact jd_jd gL
    · rw [hA,ite_eq_right o,ite_eq_right l2] at hL
      rw [ite_eq_right (by rw [b1,jd_none]; exact fun h => o h.1),ite_eq_right l2,b1] at hM
      rw [hL] at gL ⊢; rw [hM]; exact jd_an (ne_star o) gL
  · have b1 : B' t = an d x (P' s t) (r s) := by rw [hB,ite_eq_right k1,ite_eq_right l1]
    rw [ite_eq_right l1,a1] at hL
    rw [ite_eq_right (by rw [b1,an_side i.symm]; exact fun h => k2 h.1),ite_eq_right l2,b1] at hM
    rw [hL] at gL ⊢; rw [hM]; exact an_an i k1 gL

/-- Two conjunctions. -/
theorem nrm_aa (i : Indep x y) (h : FGood (an d x (an e y P Q) R)) (h' : FGood (an e y (an d x P R) Q)) :
    Spins (nrm (an d x (an e y P Q) R) S) (nrm (an e y (an d x P R) Q) S) := by
  obtain ⟨hA,hR⟩ := an_good h
  obtain ⟨hB,hQ⟩ := an_good h'
  have hP := (an_good hA).1
  have xy : dg d::x ≠ dg e::y := dg_ne i
  have P1 := (an_facts hB).1
  have P2 := (an_facts hA).1
  have Q1 : Q.concl (dg d::x) = none := ((an_facts hA).2.2.2.2 _).resolve_left P1
  have R2 : R.concl (dg e::y) = none := ((an_facts hB).2.2.2.2 _).resolve_left P2
  have fc (D E : Prop) : force (force S (dg e::y) E) (dg d::x) D =
      force (force S (dg d::x) D) (dg e::y) E := by
    ext z
    simp only [force,Set.mem_ofPred_eq]
    by_cases a : z = dg d::x
    · subst a; simp [xy]
    · simp [a]
  have fx (D : Prop) : (y ∈ force S (dg d::x) D) = (y ∈ S) := by
    simp [force,(i.symm.ne_cons _ : y ≠ dg d::x)]
  have fy (D : Prop) : (x ∈ force S (dg e::y) D) = (x ∈ S) := by
    simp [force,(i.ne_cons _ : x ≠ dg e::y)]
  have oQ (D E : Prop) : nrm Q (force (force S (dg d::x) D) (dg (!e)::y) E) =
      nrm Q (force S (dg (!e)::y) E) := by
    refine nrm_congr hQ fun z m => ?_
    have : z ≠ dg d::x := by rintro rfl; exact m Q1
    simp [force,this]
  have oR (D E : Prop) : nrm R (force (force S (dg e::y) D) (dg (!d)::x) E) =
      nrm R (force S (dg (!d)::x) E) := by
    refine nrm_congr hR fun z m => ?_
    have : z ≠ dg e::y := by rintro rfl; exact m R2
    simp [force,this]
  refine pair_cases (d:=d) (e:=e) (s:=x ∈ S) (t:=y ∈ S)
    (P':=fun a b => nrm P (force (force S (dg d::x) a) (dg e::y) b))
    (q:=fun b => nrm Q (force S (dg (!e)::y) b)) (r:=fun a => nrm R (force S (dg (!d)::x) a))
    (A:=fun a => nrm (an e y P Q) (force S (dg d::x) a))
    (B':=fun b => nrm (an d x P R) (force S (dg e::y) b)) i ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (nrm_good h S) (nrm_good h' S)
  · intro b k
    simp only [← fc] at k ⊢
    exact nrm_kill hP k
  · exact fun a k => nrm_kill hP k
  · exact nrm_mono hP (force_mono (fun _ => id) fun _ => trivial)
  · exact nrm_mono hP (force_mono (force_mono (fun _ => id) fun _ => trivial) id)
  · exact fun k => nrm_kill hQ k
  · exact fun k => nrm_kill hR k
  · exact fun b => nrm_absent hQ _ Q1
  · exact fun a => nrm_absent hR _ R2
  · intro a
    simp only [nrm_an hA,fx,oQ]
  · intro b
    simp only [nrm_an hB,fy,oR,fc]
  · exact nrm_an h S
  · exact nrm_an h' S

/-! ## Unary rules -/

lemma nrm_un' (h : FGood (.un r x p)) (S : Set Addr) : ∃ K : Kind,
    K = kind r x p.concl (nrm p (pull S r x)).concl ∧ K.Fits r x (nrm p (pull S r x)).concl ∧
      nrm (.un r x p) S = K.act x (nrm p (pull S r x)) :=
  ⟨_,rfl,kind_fits h (nrm_live h.un _),nrm_un r x p S⟩

/-- A unary rule and a Mix. -/
theorem nrm_mu (h : FGood (mx d (.un s y P) Q)) (h' : FGood (.un s y (mx d P Q))) :
    Spins (nrm (mx d (.un s y P) Q) S) (nrm (.un s y (mx d P Q)) S) := by
  have g := nrm_good h S
  have hu : FGood (.un s y P) := by cases d; exacts [h.mix.1,h.mix.2]
  have hQ : FGood Q := by cases d; exacts [h.mix.2,h.mix.1]
  have cc z : (mx d (.un s y P) Q).concl z = none ↔ (FPT.un s y P).concl z = none ∧ Q.concl z = none := by
    cases d
    · exact Option.or_eq_none_iff
    · exact Option.or_eq_none_iff.trans and_comm
  have dj z : (FPT.un s y P).concl z = none ∨ Q.concl z = none := by
    cases d; exacts [h.1.2.2 z,(h.1.2.2 z).symm]
  have hy : (FPT.un s y P).concl y ≠ none := by simpa [FPT.concl] using hu.1.2.1
  have Qy : Q.concl y = none := (dj y).resolve_left hy
  have n1 z (m : Q.concl z ≠ none) : ¬ y <:+ z := fun i => m
    (h.2 _ _ (fun e => hy ((cc y).mp e).1) (fun e => m ((cc z).mp e).2) i ▸ Qy)
  have n2 z (m : Q.concl z ≠ none) : ¬ z <:+ y := fun i => m
    (h.2 _ _ (fun e => m ((cc z).mp e).2) (fun e => hy ((cc y).mp e).1) i ▸ Qy)
  have ni z (i : z ∈ Inputs s y) : Q.concl z = none := by
    by_contra m
    obtain ⟨k,_,rfl⟩ := mem_inputs.mp i
    exact n1 _ m (List.suffix_cons k y)
  have oQ : nrm Q (pull S s y) = nrm Q S := nrm_congr hQ fun z m => by
    rw [mem_pull,ite_eq_right fun i => m (ni z i)]
  obtain ⟨K,eK,fK,e⟩ := nrm_un' hu S
  have e' : nrm (.un s y (mx d P Q)) S = K.act y (jd d (nrm P (pull S s y)) (nrm Q S)) := by
    rw [nrm_un,nrm_mx,oQ,eK]
    congr 1
    refine kind_congr (fun z i => ?_) fun z i => ?_
    · cases d <;> simp [mx,FPT.concl,mixOp,ni z i]
    · have := nrm_absent hQ S (ni z i)
      cases d <;> simp [jd,jn_concl,mixOp,this]
  rw [nrm_mx,e] at g ⊢
  rw [e']
  exact jd_act fK (nrm_good hQ S) (fun z m => n1 z (nrm_live hQ S z m))
    (fun z m => n2 z (nrm_live hQ S z m)) g

/-- A unary rule and a conjunction. -/
theorem nrm_au (i : Indep x y) (h : FGood (an d x (.un s y P) Q)) (h' : FGood (.un s y (an d x P Q))) :
    Spins (nrm (an d x (.un s y P) Q) S) (nrm (.un s y (an d x P Q)) S) := by
  have g := nrm_good h S
  obtain ⟨hu,hQ⟩ := an_good h
  have hP := hu.un
  obtain ⟨k1,k2,k3,k4,dj⟩ := an_facts h
  have ha := h'.un
  have xn : x ∉ Inputs s y := i.not_mem_inputs s
  have dn : dg d::x ∉ Inputs s y := i.cons_not_mem_inputs _
  have dn' : dg (!d)::x ∉ Inputs s y := i.cons_not_mem_inputs _
  have hy : (FPT.un s y P).concl y ≠ none := by simpa [FPT.concl] using hu.1.2.1
  have Qy : Q.concl y = none := (dj y).resolve_left hy
  -- the other premise has no root that is comparable with y
  have cc {z} (nx : z ≠ x) (n0 : z ≠ dg d::x) (n1 : z ≠ dg (!d)::x)
      (m : (FPT.un s y P).concl z ≠ none ∨ Q.concl z ≠ none) : (an d x (.un s y P) Q).concl z ≠ none := by
    cases d
    · simp only [an,cond]
      rw [and_concl_of_ne nx n0 n1,ne_eq,Option.or_eq_none_iff]; tauto
    · simp only [an,cond]
      rw [and_concl_of_ne nx n1 n0,ne_eq,Option.or_eq_none_iff]; tauto
  have cy := cc i.symm.ne (i.symm.ne_cons _) (i.symm.ne_cons _) (.inl hy)
  have side z (m : Q.concl z ≠ none) : ¬ y <:+ z ∧ ¬ z <:+ y := by
    by_cases e : z = dg (!d)::x
    · subst e
      constructor
      · intro w
        rcases List.suffix_cons_iff.mp w with w|w
        exacts [i.symm.ne_cons _ w,i.2 w]
      · exact fun w => i.1 ((List.suffix_cons _ x).trans w)
    have nx : z ≠ x := by rintro rfl; exact m k4
    have n0 : z ≠ dg d::x := by rintro rfl; exact m ((dj _).resolve_left k1)
    have cz := cc nx n0 e (.inr m)
    exact ⟨fun w => m (h.2 _ _ cy cz w ▸ Qy),fun w => m (h.2 _ _ cz cy w ▸ Qy)⟩
  have ni z (j : z ∈ Inputs s y) : Q.concl z = none := by
    by_contra m
    obtain ⟨k,_,rfl⟩ := mem_inputs.mp j
    exact (side _ m).1 (List.suffix_cons k y)
  have oQ (D) : nrm Q (force (pull S s y) (dg (!d)::x) D) = nrm Q (force S (dg (!d)::x) D) :=
    nrm_congr hQ fun z m => by
      simp only [force,Set.mem_ofPred_eq,mem_pull,ite_eq_right fun j => m (ni z j)]
  have oP (D) : pull (force S (dg d::x) D) s y = force (pull S s y) (dg d::x) D := by
    ext z
    have : y ∈ force S (dg d::x) D ↔ y ∈ S := by
      simp [force,(i.symm.ne_cons _ : y ≠ dg d::x)]
    simp only [mem_pull,this]
    by_cases e : z = dg d::x
    · subst e; simp [force,dn]
    · simp [force,e,mem_pull]
  have xs : (x ∈ pull S s y) = (x ∈ S) := by rw [mem_pull,ite_eq_right xn]
  have hq D := nrm_good hQ (force S (dg (!d)::x) D)
  have q0 D z (j : z ∈ Inputs s y) : (nrm Q (force S (dg (!d)::x) D)).concl z = none :=
    nrm_absent hQ _ (ni z j)
  have q1 D z (m : (nrm Q (force S (dg (!d)::x) D)).concl z ≠ none) := side z (nrm_live hQ _ z m)
  -- the kind of the rule before and after
  have kn (D : Prop) : ∃ K : Kind, K.Fits s y (nrm P (force (pull S s y) (dg d::x) D)).concl ∧
      nrm (.un s y P) (force S (dg d::x) D) = K.act y (nrm P (force (pull S s y) (dg d::x) D)) ∧
      K = kind s y P.concl (nrm P (force (pull S s y) (dg d::x) D)).concl := by
    obtain ⟨K,eK,fK,e⟩ := nrm_un' hu (force S (dg d::x) D)
    rw [oP] at eK fK e
    exact ⟨K,fK,e,eK⟩
  have cong {L : ASeq} {D : Prop}
      (l : ∀ z ∈ Inputs s y, L z = (nrm P (force (pull S s y) (dg d::x) D)).concl z) :
      kind s y (an d x P Q).concl L = kind s y P.concl (nrm P (force (pull S s y) (dg d::x) D)).concl := by
    refine kind_congr (fun z j => ?_) l
    have nx : z ≠ x := by rintro rfl; exact xn j
    have n0 : z ≠ dg d::x := by rintro rfl; exact dn j
    have n1 : z ≠ dg (!d)::x := by rintro rfl; exact dn' j
    cases d
    · simp only [an,cond]; rw [and_concl_of_ne nx n0 n1,ni z j,Option.or_none]
    · simp only [an,cond]; rw [and_concl_of_ne nx n1 n0,ni z j,Option.none_or]
  have cd (D : Prop) : (nrm (.un s y P) (force S (dg d::x) D)).concl (dg d::x) = none ↔
      (nrm P (force (pull S s y) (dg d::x) D)).concl (dg d::x) = none := by
    simp only [nrm,oP]
    rw [reb_side hu (nrm_good hP _) (nrm_live hP _) (i.cons_ne _) dn]
  have jj {D E : Prop} {z} (j : z ∈ Inputs s y) :
      (jd d (nrm P (force (pull S s y) (dg d::x) D)) (nrm Q (force S (dg (!d)::x) E))).concl z =
        (nrm P (force (pull S s y) (dg d::x) D)).concl z := by
    have o := q0 E z j
    cases d <;> simp only [jd,cond,jn_concl,mixOp,Bool.not_true,Bool.not_false] at o ⊢ <;> rw [o] <;> simp
  have aj {D E : Prop} {z} (j : z ∈ Inputs s y) :
      (an d x (nrm P (force (pull S s y) (dg d::x) D)) (nrm Q (force S (dg (!d)::x) E))).concl z =
        (nrm P (force (pull S s y) (dg d::x) D)).concl z := by
    have nx : z ≠ x := by rintro rfl; exact xn j
    have n0 : z ≠ dg d::x := by rintro rfl; exact dn j
    have n1 : z ≠ dg (!d)::x := by rintro rfl; exact dn' j
    cases d
    · simp only [an,cond]; rw [and_concl_of_ne nx n0 n1,q0 _ z j,Option.or_none]
    · simp only [an,cond]; rw [and_concl_of_ne nx n1 n0,q0 _ z j,Option.none_or]
  rw [nrm_un s y (an d x P Q),nrm_an ha]
  rw [nrm_an h] at g ⊢
  simp only [cd,oQ,xs] at g ⊢
  split_ifs at g ⊢ with a b
  · obtain ⟨K,fK,e,eK⟩ := kn (x ∈ S)
    rw [cong fun z j => jj j,← eK]
    rw [e] at g ⊢
    exact jd_act fK (hq _) (fun z m => (q1 _ z m).1) (fun z m => (q1 _ z m).2) g
  · obtain ⟨K,fK,e,eK⟩ := kn True
    rw [cong fun z j => jj j,← eK]
    rw [e] at g ⊢
    exact jd_act fK (hq _) (fun z m => (q1 _ z m).1) (fun z m => (q1 _ z m).2) g
  · obtain ⟨K,fK,e,eK⟩ := kn (x ∈ S)
    rw [cong fun z j => aj j,← eK]
    rw [e] at g ⊢
    exact an_act i (hq _) (fun z m => (q1 _ z m).1) (fun z m => (q1 _ z m).2) g

/-- Two unary rules. -/
theorem nrm_uu (i : Indep x y) (h : FGood (.un r x (.un s y t))) (h' : FGood (.un s y (.un r x t))) :
    Spins (nrm (.un r x (.un s y t)) S) (nrm (.un s y (.un r x t)) S) := by
  have g := nrm_good h S
  have ht := h.un.un
  have sets : pull (pull S r x) s y = pull (pull S s y) r x := by
    ext z
    simp only [mem_pull,ite_eq_right (i.symm.not_mem_inputs r),ite_eq_right (i.not_mem_inputs s)]
    by_cases a : z ∈ Inputs s y
    · have b : z ∉ Inputs r x := i.symm.input_not_mem a
      simp [a,b]
    · by_cases b : z ∈ Inputs r x <;> simp [a,b]
  set w := nrm t (pull (pull S r x) s y) with ew
  have hw : FGood w := nrm_good ht _
  have sw : ∀ z, w.concl z ≠ none → t.concl z ≠ none := nrm_live ht _
  have e1 : nrm (.un s y t) (pull S r x) = (kind s y t.concl w.concl).act y w := nrm_un ..
  have e2 : nrm (.un r x t) (pull S s y) = (kind r x t.concl w.concl).act x w := by
    rw [nrm_un,← sets]
  have c1 : kind r x (FPT.un s y t).concl ((kind s y t.concl w.concl).act y w).concl =
      kind r x t.concl w.concl := by
    refine kind_congr (fun z j => ?_) fun z j => ?_
    · exact unOp_of_ne _ _ (by rintro rfl; exact i.symm.not_mem_inputs r j) (i.input_not_mem j)
    · rw [← reb_kind]
      exact reb_side h.un hw sw (by rintro rfl; exact i.symm.not_mem_inputs r j) (i.input_not_mem j)
  have c2 : kind s y (FPT.un r x t).concl ((kind r x t.concl w.concl).act x w).concl =
      kind s y t.concl w.concl := by
    refine kind_congr (fun z j => ?_) fun z j => ?_
    · exact unOp_of_ne _ _ (by rintro rfl; exact i.not_mem_inputs s j) (i.symm.input_not_mem j)
    · rw [← reb_kind]
      exact reb_side h'.un hw sw (by rintro rfl; exact i.not_mem_inputs s j) (i.symm.input_not_mem j)
  rw [nrm_un s y,e2,c2]
  rw [nrm_un r x,e1,c1] at g ⊢
  exact act_act i g

/-! ## The two rotations of contractions -/

lemma uni_cone (σ : Addr ≃ Addr) (k : ∀ y, Γ y ≠ none → ∀ l : Addr, σ (l ++ y) = l ++ σ y) :
    Uni σ (cone Γ) where
  inj := σ.injective.injOn
  cons := by
    rintro _ ⟨y,hy,l,rfl⟩ d
    rw [← List.cons_append,k y hy,k y hy,List.cons_append]
  closed := by
    rintro _ ⟨y,hy,s⟩ d
    exact ⟨y,hy,s.trans (List.suffix_cons _ _)⟩

lemma rd_eq (ha : a.WF) {f g : Addr → Addr}
    (k : ∀ y, a.concl y ≠ none → ∀ l : Addr, f (l ++ y) = g (l ++ y)) : a.readdress f = a.readdress g := by
  refine G12.readdress_occ_wf ha fun z o => ?_
  obtain ⟨y,m,l,rfl⟩ := FPT.exists_root ha o
  exact k y m l

lemma rd_id (ha : a.WF) {f : Addr → Addr}
    (k : ∀ y, a.concl y ≠ none → ∀ l : Addr, f (l ++ y) = l ++ y) : a.readdress f = a := by
  conv_rhs => rw [← readdress_id' a]
  exact rd_eq ha k

lemma act_head (h : FGood (.un r x p)) (ha : FGood a)
    (sub : ∀ z, a.concl z = none ∨ a.concl z = p.concl z) :
    ((kind r x Γ a.concl).act x a).concl x = none ↔ ∀ z ∈ Inputs r x, a.concl z = none := by
  rw [← reb_kind]
  refine ⟨reb_head h ha sub,fun dd => ?_⟩
  rw [reb_dead dd]
  exact (sub x).elim _root_.id fun e => e.trans h.1.2.2

lemma act_side (h : FGood (.un r x p)) (ha : FGood a) (s : ∀ z, a.concl z ≠ none → p.concl z ≠ none)
    (nx : z ≠ x) (ni : z ∉ Inputs r x) : ((kind r x Γ a.concl).act x a).concl z = a.concl z := by
  rw [← reb_kind]; exact reb_side h ha s nx ni

lemma drop_miss {c c' : ℕ} (n : c ≠ c') (l : Addr) : dropCopy x c (l ++ c'::x) = l ++ c'::x := by
  have : ¬ c::x <:+ l ++ c'::x := by
    rintro ⟨v,k⟩
    have k' : v ++ [c] = l ++ [c'] := List.append_cancel_right (bs:=x) (by simpa using k)
    have := (List.append_inj' k' rfl).2
    simp only [List.cons.injEq,and_true] at this
    exact n this
  simp [dropCopy,this]

lemma drop_under {c d : ℕ} (l : Addr) : dropCopy x c (l ++ d::c::x) = l ++ d::x := by
  simpa using drop_append x c (l ++ [d])

lemma comm_two (x l : Addr) : commMap x (l ++ 2::x) = l ++ 3::x := by
  have : l ++ 2::x = (l ++ [2]) ++ x := by simp
  rw [this]
  exact (stemMap_append x (l ++ [2]) commR).trans (by simp [commR])

lemma comm_three (x l : Addr) : commMap x (l ++ 3::x) = l ++ 2::x := by
  have : l ++ 3::x = (l ++ [3]) ++ x := by simp
  rw [this]
  exact (stemMap_append x (l ++ [3]) commR).trans (by simp [commR])

lemma comm_out (h : ¬ x <:+ z) : commMap x z = z := stemMap_of_not _ h

lemma assoc_one (x l : Addr) : assocMap x (l ++ 2::2::x) = l ++ 2::x := by
  have : l ++ 2::2::x = (l ++ [2,2]) ++ x := by simp
  rw [this]
  exact (stemMap_append x (l ++ [2,2]) assocR).trans (by simp [assocR])

lemma assoc_two (x l : Addr) : assocMap x (l ++ 3::2::x) = l ++ 2::3::x := by
  have : l ++ 3::2::x = (l ++ [3,2]) ++ x := by simp
  rw [this]
  exact (stemMap_append x (l ++ [3,2]) assocR).trans (by simp [assocR])

lemma assoc_three (x l : Addr) : assocMap x (l ++ 3::x) = l ++ 3::3::x := by
  have : l ++ 3::x = (l ++ [3]) ++ x := by simp
  rw [this]
  refine (stemMap_append x (l ++ [3]) assocR).trans ?_
  rcases h : l.reverse with _ | ⟨c,v⟩
  · obtain rfl : l = [] := by simpa using h
    simp [assocR]
  · have : l = v.reverse ++ [c] := by rw [← List.reverse_reverse l,h]; simp
    subst this
    simp [assocR]

lemma assoc_out (h : ¬ x <:+ z) : assocMap x z = z := stemMap_of_not _ h

lemma append_out (h : ¬ x <:+ y ∧ ¬ y <:+ x) (l : Addr) : ¬ x <:+ l ++ y := incomp_append h l

/-- Contraction is commutative. -/
theorem nrm_comm (h : FGood (.un .ctr x t)) :
    Spins (nrm (.un .ctr x t) S) (nrm (.un .ctr x (t.readdress (commMap x))) S) := by
  have g := nrm_good h S
  have ht := h.un
  have roots {y} (m : t.concl y ≠ none) : y = 2::x ∨ y = 3::x ∨ (¬ x <:+ y ∧ ¬ y <:+ x) := by
    rcases roots_un h m with i | i
    · simpa [Inputs,URule.digits,or_assoc] using Or.inl (b := ¬ x <:+ y ∧ ¬ y <:+ x) i
    · exact .inr (.inr i)
  have U : Uni (commMap x) (cone t.concl) := uni_cone _ fun y m l => by
    rcases roots m with rfl | rfl | i
    · rw [comm_two,show commMap x (2::x) = 3::x from comm_two x []]
    · rw [comm_three,show commMap x (3::x) = 2::x from comm_three x []]
    · rw [comm_out (append_out i l),comm_out i.1]
  have e : nrm (t.readdress (commMap x)) (pull S .ctr x) = (nrm t (pull S .ctr x)).readdress (commMap x) := by
    rw [nrm_readdress (S:={z | commMap x z ∈ pull S .ctr x}) U ht (fun z o => occurs_cone ht.1 o)
      fun z _ => Iff.rfl]
    congr 1
    refine nrm_congr ht fun z m => ?_
    simp only [Set.mem_ofPred_eq,mem_pull]
    rcases roots m with rfl | rfl | i
    · rw [show commMap x (2::x) = 3::x from comm_two x []]; simp [Inputs,URule.digits]
    · rw [show commMap x (3::x) = 2::x from comm_three x []]; simp [Inputs,URule.digits]
    · rw [comm_out i.1]
  set a := nrm t (pull S .ctr x) with ea
  have ha : FGood a := nrm_good ht _
  have sub : ∀ z, a.concl z ≠ none → t.concl z ≠ none := nrm_live ht _
  have oa : ∀ z, a.Occurs z → z ∈ cone t.concl := nrm_occurs ht _ U.closed fun z o => occurs_cone ht.1 o
  obtain ⟨A,l2,l3⟩ := fctr_seq_ne_none h.1.2.1
  have m2 : (2::x) ∈ cone t.concl := ⟨2::x,by simp [l2],List.suffix_refl _⟩
  have m3 : (3::x) ∈ cone t.concl := ⟨3::x,by simp [l3],List.suffix_refl _⟩
  have c2 : (a.readdress (commMap x)).concl (2::x) = a.concl (3::x) := by
    have := U.concl a oa m3
    rwa [show commMap x (3::x) = 2::x from comm_three x []] at this
  have c3 : (a.readdress (commMap x)).concl (3::x) = a.concl (2::x) := by
    have := U.concl a oa m2
    rwa [show commMap x (2::x) = 3::x from comm_two x []] at this
  rw [nrm_un .ctr x (t.readdress (commMap x)),e]
  rw [nrm_un,← ea] at g ⊢
  simp only [kind,c2,c3] at g ⊢
  by_cases k2 : a.concl (2::x) = none <;> by_cases k3 : a.concl (3::x) = none
  · simp only [k2,k3,ite_true,Kind.act]
    refine .of_eq (rd_id ha.1 fun y m l => ?_).symm
    rcases roots (sub y m) with rfl | rfl | i
    exacts [(m k2).elim,(m k3).elim,comm_out (append_out i l)]
  · simp only [k2,k3,ite_true,ite_false,Kind.act]
    refine .of_eq ?_
    rw [readdress_comp]
    refine rd_eq ha.1 fun y m l => ?_
    rcases roots (sub y m) with rfl | rfl | i
    · exact (m k2).elim
    · simp only [Function.comp,comm_three,drop_append]
    · simp only [Function.comp,comm_out (append_out i l),drop_out (append_out i l)]
  · simp only [k2,k3,ite_true,ite_false,Kind.act]
    refine .of_eq ?_
    rw [readdress_comp]
    refine rd_eq ha.1 fun y m l => ?_
    rcases roots (sub y m) with rfl | rfl | i
    · simp only [Function.comp,comm_two,drop_append]
    · exact (m k3).elim
    · simp only [Function.comp,comm_out (append_out i l),drop_out (append_out i l)]
  · simp only [k2,k3,ite_false,Kind.act] at g ⊢
    exact .one (.ctrComm g)

/-- Contraction is associative. -/
theorem nrm_assoc (h : FGood (.un .ctr x (.un .ctr (2::x) t)))
    (h' : FGood (.un .ctr x (.un .ctr (3::x) (t.readdress (assocMap x))))) :
    Spins (nrm (.un .ctr x (.un .ctr (2::x) t)) S)
      (nrm (.un .ctr x (.un .ctr (3::x) (t.readdress (assocMap x)))) S) := by
  have g := nrm_good h S
  have hi := h.un
  have hi' := h'.un
  have ht := hi.un
  -- the four kinds of roots of the common premise
  have roots {y} (m : t.concl y ≠ none) :
      y = 2::2::x ∨ y = 3::2::x ∨ y = 3::x ∨ (¬ x <:+ y ∧ ¬ y <:+ x) := by
    by_cases i : y ∈ Inputs .ctr (2::x)
    · have : y = 2::2::x ∨ y = 3::2::x := by simpa [Inputs,URule.digits] using i
      tauto
    have y2 : y ≠ 2::x := by rintro rfl; exact m hi.1.2.2
    have n : (FPT.un .ctr (2::x) t).concl y ≠ none := by
      simp only [FPT.concl]; rwa [unOp_of_ne _ _ y2 i]
    rcases roots_un h n with j | j
    · have : y = 2::x ∨ y = 3::x := by simpa [Inputs,URule.digits] using j
      tauto
    · tauto
  have σ1 := assoc_one x []
  have σ2 := assoc_two x []
  have σ3 := assoc_three x []
  simp only [List.nil_append] at σ1 σ2 σ3
  have U : Uni (assocMap x) (cone t.concl) := uni_cone _ fun y m l => by
    rcases roots m with rfl | rfl | rfl | i
    · rw [assoc_one,σ1]
    · rw [assoc_two,σ2]
    · rw [assoc_three,σ3]
    · rw [assoc_out (append_out i l),assoc_out i.1]
  have xx {c : ℕ} : x ≠ c::x := fun k => by simpa using congrArg List.length k
  set T := pull (pull S .ctr x) .ctr (2::x) with eT
  set T' := pull (pull S .ctr x) .ctr (3::x) with eT'
  have e : nrm (t.readdress (assocMap x)) T' = (nrm t T).readdress (assocMap x) := by
    rw [nrm_readdress (S:={z | assocMap x z ∈ T'}) U ht (fun z o => occurs_cone ht.1 o)
      fun z _ => Iff.rfl]
    congr 1
    refine nrm_congr ht fun z m => ?_
    simp only [Set.mem_ofPred_eq,eT,eT',mem_pull]
    have q2 : (2::x) ∈ Inputs .ctr x := by simp [Inputs,URule.digits]
    have q3 : (3::x) ∈ Inputs .ctr x := by simp [Inputs,URule.digits]
    rcases roots m with rfl | rfl | rfl | i
    · rw [σ1]; simp [Inputs,URule.digits,xx]
    · rw [σ2]; simp [Inputs,URule.digits]
    · rw [σ3]; simp [Inputs,URule.digits,xx]
    · have o c d : z ≠ c::d::x := by
        rintro rfl
        exact i.1 ((List.suffix_cons d x).trans (List.suffix_cons c _))
      rw [assoc_out i.1]; simp [Inputs,URule.digits,o]
  set a := nrm t T with ea
  have ha : FGood a := nrm_good ht _
  have sub : ∀ z, a.concl z ≠ none → t.concl z ≠ none := nrm_live ht _
  have eqs : ∀ z, a.concl z = none ∨ a.concl z = t.concl z := nrm_sub ht _
  have oa : ∀ z, a.Occurs z → z ∈ cone t.concl := nrm_occurs ht _ U.closed fun z o => occurs_cone ht.1 o
  have h3 : t.concl (3::x) ≠ none := by
    obtain ⟨A,_,l3⟩ := fctr_seq_ne_none h.1.2.1
    simp only [FPT.concl] at l3
    rw [unOp_of_ne _ _ (by simp) (by simp [URule.digits,xx])] at l3
    simp [l3]
  obtain ⟨A,l2,l2'⟩ := fctr_seq_ne_none hi.1.2.1
  set b := a.readdress (assocMap x) with eb
  have c1 : b.concl (2::x) = a.concl (2::2::x) := by
    have := U.concl a oa (z:=2::2::x) ⟨_,by simp [l2],List.suffix_refl _⟩
    rwa [σ1] at this
  have c2 : b.concl (2::3::x) = a.concl (3::2::x) := by
    have := U.concl a oa (z:=3::2::x) ⟨_,by simp [l2'],List.suffix_refl _⟩
    rwa [σ2] at this
  have c3 : b.concl (3::3::x) = a.concl (3::x) := by
    have := U.concl a oa (z:=3::x) ⟨_,h3,List.suffix_refl _⟩
    rwa [σ3] at this
  have hb : FGood b := e ▸ nrm_good hi'.un _
  have subb : ∀ z, b.concl z ≠ none → (t.readdress (assocMap x)).concl z ≠ none := e ▸ nrm_live hi'.un _
  have eqb : ∀ z, b.concl z = none ∨ b.concl z = (t.readdress (assocMap x)).concl z :=
    e ▸ nrm_sub hi'.un _
  -- the left side
  have L : nrm (.un .ctr x (.un .ctr (2::x) t)) S =
      (kind .ctr x (FPT.un .ctr (2::x) t).concl
        ((kind .ctr (2::x) t.concl a.concl).act (2::x) a).concl).act x
          ((kind .ctr (2::x) t.concl a.concl).act (2::x) a) := by
    rw [nrm_un,nrm_un]
  have R : nrm (.un .ctr x (.un .ctr (3::x) (t.readdress (assocMap x)))) S =
      (kind .ctr x (FPT.un .ctr (3::x) (t.readdress (assocMap x))).concl
        ((kind .ctr (3::x) (t.readdress (assocMap x)).concl b.concl).act (3::x) b).concl).act x
          ((kind .ctr (3::x) (t.readdress (assocMap x)).concl b.concl).act (3::x) b) := by
    rw [nrm_un,nrm_un,e]
  have L2 := act_head (Γ:=t.concl) hi ha eqs
  have L3 : ((kind .ctr (2::x) t.concl a.concl).act (2::x) a).concl (3::x) = a.concl (3::x) :=
    act_side hi ha sub (by simp) (by simp [Inputs,URule.digits,xx])
  have R2 : ((kind .ctr (3::x) (t.readdress (assocMap x)).concl b.concl).act (3::x) b).concl (2::x) =
      a.concl (2::2::x) :=
    (act_side hi' hb subb (by simp) (by simp [Inputs,URule.digits,xx])).trans c1
  have R3 := act_head (Γ:=(t.readdress (assocMap x)).concl) hi' hb eqb
  simp only [Inputs,URule.digits,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false,
    forall_eq_or_imp,forall_eq,c2,c3] at L2 R3
  rw [L] at g
  rw [L,R]
  generalize hK : kind .ctr (2::x) t.concl a.concl = K at g L2 L3 ⊢
  generalize hK' : kind .ctr (3::x) (t.readdress (assocMap x)).concl b.concl = K' at R2 R3 ⊢
  simp only [kind,c2,c3] at hK hK'
  simp only [kind,L2,L3] at g
  simp only [kind,L2,L3,R2,R3]
  have pt {f g : Addr → Addr}
      (k1 : a.concl (2::2::x) ≠ none → ∀ l : Addr, f (l ++ 2::2::x) = g (l ++ 2::2::x))
      (k2 : a.concl (3::2::x) ≠ none → ∀ l : Addr, f (l ++ 3::2::x) = g (l ++ 3::2::x))
      (k3 : a.concl (3::x) ≠ none → ∀ l : Addr, f (l ++ 3::x) = g (l ++ 3::x))
      (k4 : ∀ y, ¬ x <:+ y → f y = g y) : a.readdress f = a.readdress g := by
    refine rd_eq ha.1 fun y m l => ?_
    rcases roots (sub y m) with rfl | rfl | rfl | i
    exacts [k1 m l,k2 m l,k3 m l,k4 _ (append_out i l)]
  have o2 {z} (h : ¬ x <:+ z) c d : dropCopy (d::x) c z = z :=
    drop_out fun s => h ((List.suffix_cons d x).trans s)
  by_cases n1 : a.concl (2::2::x) = none <;> by_cases n2 : a.concl (3::2::x) = none <;>
    by_cases n3 : a.concl (3::x) = none
  all_goals
    simp only [n1,n2,n3,ite_true,ite_false,and_true,and_false,and_self] at hK hK' g ⊢
    subst hK hK'
    simp only [Kind.act] at g ⊢
  · refine .of_eq (rd_id ha.1 fun y m l => ?_).symm
    rcases roots (sub y m) with rfl | rfl | rfl | i
    exacts [(m n1).elim,(m n2).elim,(m n3).elim,assoc_out (append_out i l)]
  · refine .of_eq ?_
    rw [eb,readdress_comp,readdress_comp]
    refine pt (fun m => (m n1).elim) (fun m => (m n2).elim) (fun _ l => ?_) fun y i => ?_
    · simp only [Function.comp,assoc_three,drop_append]
    · simp only [Function.comp,assoc_out i,o2 i,drop_out i]
  · refine .of_eq ?_
    rw [eb,readdress_comp,readdress_comp,readdress_comp]
    refine pt (fun m => (m n1).elim) (fun _ l => ?_) (fun m => (m n3).elim) fun y i => ?_
    · simp only [Function.comp,assoc_two,drop_append]
    · simp only [Function.comp,assoc_out i,o2 i,drop_out i]
  · refine .of_eq ?_
    simp only [FPT.readdress]
    rw [eb,readdress_comp,show dropCopy x 3 (3::x) = x from drop_append x 3 []]
    congr 1
    refine pt (fun m => (m n1).elim) (fun _ l => ?_) (fun _ l => ?_) fun y i => ?_
    · simp only [Function.comp,assoc_two,drop_append,drop_under]
    · simp only [Function.comp,assoc_three,G12.drop_base (show 3 ≠ 2 by decide),drop_under]
    · simp only [Function.comp,assoc_out i,o2 i,drop_out i]
  · refine .of_eq ?_
    rw [eb,readdress_comp,readdress_comp]
    refine pt (fun _ l => ?_) (fun m => (m n2).elim) (fun m => (m n3).elim) fun y i => ?_
    · simp only [Function.comp,assoc_one,drop_append]
    · simp only [Function.comp,assoc_out i,o2 i,drop_out i]
  · refine .of_eq ?_
    rw [eb,readdress_comp]
    congr 1
    refine pt (fun _ l => ?_) (fun m => (m n2).elim) (fun _ l => ?_) fun y i => ?_
    · simp only [Function.comp,assoc_one,drop_append,G12.drop_base (show 2 ≠ 3 by decide)]
    · simp only [Function.comp,assoc_three,drop_append,G12.drop_base (show 3 ≠ 2 by decide)]
    · simp only [Function.comp,assoc_out i,o2 i]
  · refine .of_eq ?_
    simp only [FPT.readdress]
    rw [eb,readdress_comp,show dropCopy x 2 (2::x) = x from drop_append x 2 []]
    congr 1
    refine pt (fun _ l => ?_) (fun _ l => ?_) (fun m => (m n3).elim) fun y i => ?_
    · simp only [Function.comp,assoc_one,drop_under,G12.drop_base (show 2 ≠ 3 by decide)]
    · simp only [Function.comp,assoc_two,drop_under,drop_append]
    · simp only [Function.comp,assoc_out i,o2 i,drop_out i]
  · exact .one (.ctrAssoc g)

/-! ## All rotations -/

/-- **Rotated proofs have rotated normal forms**, for every set of dead roots. -/
theorem Rotation.nrm (m : Rotation p q) (S : Set Addr) :
    Spins (Full.nrm p S) (Full.nrm q S) := by
  have h := m.sound.1
  have h' : FGood q := (Spins.one m).good h
  cases m with
  | uu i _ => exact nrm_uu i h h'
  | mixL _ => exact nrm_mu (d:=false) h h'
  | mixR _ => exact nrm_mu (d:=true) h h'
  | andL i _ => exact nrm_au (d:=false) i h h'
  | andR i _ => exact nrm_au (d:=true) i h h'
  | aa00 i _ _ => exact nrm_aa (d:=false) (e:=false) i h h'
  | aa01 i _ _ => exact nrm_aa (d:=false) (e:=true) i h h'
  | aa10 i _ _ => exact nrm_aa (d:=true) (e:=false) i h h'
  | aa11 i _ _ => exact nrm_aa (d:=true) (e:=true) i h h'
  | ma00 _ => exact nrm_ma (d:=false) (e:=false) h h'
  | ma01 _ => exact nrm_ma (d:=false) (e:=true) h h'
  | ma10 _ => exact nrm_ma (d:=true) (e:=false) h h'
  | ma11 _ => exact nrm_ma (d:=true) (e:=true) h h'
  | mixComm _ => exact jn_comm (nrm_good h S)
  | mixAssoc _ => exact jn_assoc (nrm_good h S)
  | ctrComm _ => exact nrm_comm h
  | ctrAssoc _ => exact nrm_assoc h h'

end PWS.LKStar.Weak.Full
