import ProofsWithoutSyntax.LKStarG13Size

/-! # G13 A2 without units: no family below the bounds

`two` and `four` show that small schemes keep the number of conjunctions; `linear_size` and
`mixless_size` give the least size bounds 3 and 5. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Syn.Size

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Weak (addRoot)
open PWS.LKStar.Weak.Marked hiding Frame
open PWS.LKStar.Weak.Marked.Size (Live live_of_iso live_empty)
open PWS.LKStar.Syn.Need (In Closed)

variable {t u p q : MPT} {x y z a b : Addr} {A B : Formula} {G : Formula → Prop} {Γ : ASeq}
  {V : Val} {θ : ℕ → MPT} {S : Schema} {L R : Frame} {σ : Addr → Addr} {s : Set Addr}

/-! ## Counting in frames -/

def fands : Frame → ℕ
  | .hole .. | .ax .. | .star => 0
  | .wk _ _ t | .mark _ t | .un _ _ t => fands t
  | .and _ t u => fands t + fands u + 1
  | .mix t u => fands t + fands u

def faxs : Frame → ℕ
  | .hole .. | .star => 0
  | .ax .. => 1
  | .wk _ _ t | .mark _ t | .un _ _ t => faxs t
  | .and _ t u | .mix t u => faxs t + faxs u

def fmixs : Frame → ℕ
  | .hole .. | .ax .. | .star => 0
  | .wk _ _ t | .mark _ t | .un _ _ t => fmixs t
  | .and _ t u => fmixs t + fmixs u
  | .mix t u => fmixs t + fmixs u + 1

def fmarks : Frame → ℕ
  | .hole .. | .ax .. | .star => 0
  | .mark _ t => fmarks t + 1
  | .wk _ _ t | .un _ _ t => fmarks t
  | .and _ t u | .mix t u => fmarks t + fmarks u

def fwks : Frame → ℕ
  | .hole .. | .ax .. | .star => 0
  | .wk _ _ t => fwks t + 1
  | .mark _ t | .un _ _ t => fwks t
  | .and _ t u | .mix t u => fwks t + fwks u

def funs : Frame → ℕ
  | .hole .. | .ax .. | .star => 0
  | .un _ _ t => funs t + 1
  | .mark _ t | .wk _ _ t => funs t
  | .and _ t u | .mix t u => funs t + funs u

def fpaid (V : Val) : Frame → ℕ
  | .hole .. | .ax .. | .star => 0
  | .wk _ A t => dis (A.at V) + fpaid V t
  | .mark _ t => fpaid V t
  | .un r _ t => gain (r.at V) + fpaid V t
  | .and _ t u | .mix t u => fpaid V t + fpaid V u

lemma size_eq (F : Frame) :
    F.size = fands F + faxs F + fmixs F + fmarks F + fwks F + funs F := by
  induction F <;> simp only [Frame.size,fands,faxs,fmixs,fmarks,fwks,funs] <;> omega

lemma leaves {F : Frame} (s : F.StarFree) :
    F.uses.length + faxs F = fands F + fmixs F + 1 := by
  induction F with
  | hole | ax => simp [Frame.uses,Frame.holes,faxs,fands,fmixs]
  | star => exact s.elim
  | un _ _ _ i | wk _ _ _ i | mark _ _ i => exact i s
  | and _ _ _ i j | mix _ _ i j =>
    have a := i s.1
    have b := j s.2
    simp only [Frame.uses,Frame.holes,List.map_append,List.length_append,List.length_map,faxs,fands,
      fmixs] at a b ⊢
    omega

lemma ands_readdress : ands (p.readdress σ) = ands p := by
  induction p <;> simp_all [MPT.readdress,ands]
lemma paid_readdress : paid (p.readdress σ) = paid p := by
  induction p <;> simp_all [MPT.readdress,paid]
lemma axs_readdress : axs (p.readdress σ) = axs p := by
  induction p <;> simp_all [MPT.readdress,axs]

lemma ands_fill : ∀ F : Frame, ands (F.fill V θ) = fands F + (F.uses.map fun i => ands (θ i)).sum
  | .hole i [] => by simp [Frame.fill,fands,Frame.uses,Frame.holes]
  | .hole i (_ :: _) => by simp [Frame.fill,fands,Frame.uses,Frame.holes,ands_readdress]
  | .ax .. | .star => by simp [Frame.fill,fands,Frame.uses,Frame.holes,ands]
  | .un _ _ t | .wk _ _ t | .mark _ t => ands_fill t
  | .and _ t u | .mix t u => by
    have a := ands_fill t
    have b := ands_fill u
    simp only [Frame.uses] at a b
    simp only [Frame.fill,ands,fands,Frame.uses,Frame.holes,List.map_append,List.sum_append,a,b]
    omega

lemma axs_fill : ∀ F : Frame, axs (F.fill V θ) = faxs F + (F.uses.map fun i => axs (θ i)).sum
  | .hole i [] => by simp [Frame.fill,faxs,Frame.uses,Frame.holes]
  | .hole i (_ :: _) => by simp [Frame.fill,faxs,Frame.uses,Frame.holes,axs_readdress]
  | .ax .. | .star => by simp [Frame.fill,faxs,Frame.uses,Frame.holes,axs]
  | .un _ _ t | .wk _ _ t | .mark _ t => axs_fill t
  | .and _ t u | .mix t u => by
    have a := axs_fill t
    have b := axs_fill u
    simp only [Frame.uses] at a b
    simp only [Frame.fill,axs,faxs,Frame.uses,Frame.holes,List.map_append,List.sum_append,a,b]
    omega

lemma paid_fill : ∀ F : Frame, paid (F.fill V θ) = fpaid V F + (F.uses.map fun i => paid (θ i)).sum
  | .hole i [] => by simp [Frame.fill,fpaid,Frame.uses,Frame.holes]
  | .hole i (_ :: _) => by simp [Frame.fill,fpaid,Frame.uses,Frame.holes,paid_readdress]
  | .ax .. | .star => by simp [Frame.fill,fpaid,Frame.uses,Frame.holes,paid]
  | .mark _ t => paid_fill t
  | .un _ _ t | .wk _ _ t => by
    have a := paid_fill t
    simp only [Frame.uses] at a
    simp only [Frame.fill,paid,fpaid,Frame.uses,Frame.holes,a]
    omega
  | .and _ t u | .mix t u => by
    have a := paid_fill t
    have b := paid_fill u
    simp only [Frame.uses] at a b
    simp only [Frame.fill,paid,fpaid,Frame.uses,Frame.holes,List.map_append,List.sum_append,a,b]
    omega

lemma mixes_fill (F : Frame) : fmixs F ≤ mMixes (F.fill V θ) := by
  induction F <;> simp only [Frame.fill,fmixs,mMixes] <;> omega

/-! ## The formulas of the two proofs -/

/-- The only conjunction has two inputs of weight 3; no formula weighs more, and the inputs of a
disjunction weigh at most 1. -/
structure Few (G : Formula → Prop) : Prop where
  closed : Closed G
  conj : ∀ {A B}, G (.conj A B) → dis A = 3 ∧ dis B = 3
  top : ∀ {A}, G A → dis A ≤ 3
  half : ∀ {A B}, G (.disj A B) → dis A ≤ 1 ∧ dis B ≤ 1

lemma plug_in (c : Closed G) {C : Context} (h : MGood (C.plug p)) (k : In G (C.plug p).concl) :
    In G p.concl := by
  induction C with
  | hole => exact k
  | wk _ _ _ i => exact i h.wk (k.wk h)
  | un _ _ _ i => exact i h.un (k.un c h)
  | mark _ _ i => exact i h.mark k
  | andL _ _ _ i => exact i h.and.1 (k.andL c h)
  | andR _ _ _ i => exact i h.and.2 (k.andR c h)
  | mixL _ _ i => exact i h.mix.1 (in_mixL k)
  | mixR _ _ i => exact i h.mix.2 (in_mixR h k)

lemma paid_le (c : Few G) {F : Frame} (h : MGood (F.fill V θ)) (k : In G (F.fill V θ).concl) :
    fpaid V F ≤ 3 * fwks F + 2 * funs F := by
  induction F with
  | hole | ax | star => simp [fpaid]
  | mark _ t i => exact i h.mark k
  | wk a A t i =>
    have l := i h.wk (k.wk h)
    have m := c.top (k (a.at V) (A.at V) (by simp [Frame.fill,MPT.concl,addRoot]))
    simp only [fpaid,fwks,funs]; omega
  | and a t u i j =>
    have l := i h.and.1 (k.andL c.closed h)
    have m := j h.and.2 (k.andR c.closed h)
    simp only [fpaid,fwks,funs]; omega
  | mix t u i j =>
    have l := i h.mix.1 (in_mixL k)
    have m := j h.mix.2 (in_mixR h k)
    simp only [fpaid,fwks,funs]; omega
  | un r a t i =>
    have l := i h.un (k.un c.closed h)
    have m : gain (r.at V) ≤ 2 := by
      have s := k (a.at V)
      have w := h.1.2.1
      simp only [Frame.fill,MPT.concl,unOp_self] at s
      cases r with
      | or₀ B =>
        obtain ⟨A,f⟩ := Option.ne_none_iff_exists'.mp
          (URule.input_ne_none w (z := 0::a.at V) (by simp [RTm.at,URule.digits]))
        have := (c.half (s (.disj A (B.at V)) (by simp [RTm.at,URule.seq,f]))).2
        simp only [RTm.at,gain]; omega
      | or₁ B =>
        obtain ⟨A,f⟩ := Option.ne_none_iff_exists'.mp
          (URule.input_ne_none w (z := 1::a.at V) (by simp [RTm.at,URule.digits]))
        have := (c.half (s (.disj (B.at V) A) (by simp [RTm.at,URule.seq,f]))).1
        simp only [RTm.at,gain]; omega
      | or₂ => simp [RTm.at,gain]
      | ctr => simp [RTm.at,gain]
    simp only [fpaid,fwks,funs]; omega

/-- The balance of the two sides of an instance. -/
lemma balance (c : Few G) (u : L.uses.Perm R.uses) (gl : MGood (L.fill V θ))
    (gr : MGood (R.fill V θ)) (e : (L.fill V θ).concl = (R.fill V θ).concl)
    (k : In G (L.fill V θ).concl) : fpaid V L + 6 * fands R = fpaid V R + 6 * fands L := by
  have w : ∀ {A B}, G (.conj A B) → dis A + dis B = 6 := fun h => by
    have := c.conj h; omega
  have a := tot_ands c.closed w gl k
  have b := tot_ands c.closed w gr (e ▸ k)
  rw [ands_fill,paid_fill] at a b
  have d := (u.map fun i => ands (θ i)).sum_eq
  have f := (u.map fun i => paid (θ i)).sum_eq
  rw [e] at a
  omega

lemma ands_eq (u : L.uses.Perm R.uses) (e : fands L = fands R) :
    ands (L.fill V θ) = ands (R.fill V θ) := by
  rw [ands_fill,ands_fill,e,(u.map fun i => ands (θ i)).sum_eq]

lemma uses_perm (l : S.Linear) : S.lhs.uses.Perm S.rhs.uses :=
  (List.perm_ext_iff_of_nodup l.1.1 l.2.1).mpr fun _ => ⟨fun m => l.2.2 m,fun m => l.1.2.2.1 m⟩

/-- **Two rules on each side keep the number of conjunctions.** -/
theorem two (c : Few G) (l : S.Linear) (b : S.Bounded 2) (r : S.Root p q) (k : In G p.concl) :
    ands p = ands q := by
  obtain ⟨V,θ,-,rfl,rfl,gl,gr,e⟩ := r
  have m := balance c (uses_perm l) gl gr e k
  have i := paid_le c gl k
  have j := paid_le c gr (e ▸ k)
  have f := size_eq S.lhs
  have g := size_eq S.rhs
  have := b.1
  have := b.2.1
  exact ands_eq (uses_perm l) (by omega)

/-! ## Erasing the links of the holes -/

/-- Axioms become weakenings of the empty proof. -/
def unlink : MPT → MPT
  | .ax a b n => .wk a (.lit n false) (.wk b (.lit n true) .star)
  | .star => .star
  | .wk x A p => .wk x A (unlink p)
  | .mark x p => .mark x (unlink p)
  | .un r x p => .un r x (unlink p)
  | .and x p q => .and x (unlink p) (unlink q)
  | .mix p q => .mix (unlink p) (unlink q)

lemma unlink_concl : (unlink p).concl = p.concl := by
  induction p with
  | ax a b n =>
    funext z
    simp only [unlink,MPT.concl,addRoot,axOp]
  | _ => simp_all [unlink,MPT.concl]

lemma unlink_wf : (unlink p).WF ↔ p.WF := by
  induction p with
  | ax a b n =>
    simp only [unlink,MPT.WF,MPT.concl,addRoot,true_and,and_true]
    by_cases e : a = b <;> simp [e]
  | star => rfl
  | _ => simp_all [unlink,MPT.WF,unlink_concl]

lemma unlink_readdress : (unlink p).readdress σ = unlink (p.readdress σ) := by
  induction p <;> simp_all [unlink,MPT.readdress]

lemma unlink_axs : axs (unlink p) = 0 := by
  induction p <;> simp_all [unlink,axs]

lemma fill_unlink (F : Frame) : (F.fill V fun i => unlink (θ i)).concl = (F.fill V θ).concl ∧
    ((F.fill V fun i => unlink (θ i)).WF ↔ (F.fill V θ).WF) := by
  induction F with
  | hole i σ =>
    cases σ with
    | nil => exact ⟨unlink_concl,unlink_wf⟩
    | cons c l =>
      simp only [Frame.fill,unlink_readdress]
      exact ⟨unlink_concl,unlink_wf⟩
  | ax | star => exact ⟨rfl,Iff.rfl⟩
  | un _ _ _ i | wk _ _ _ i | mark _ _ i => simp [Frame.fill,MPT.concl,MPT.WF,i.1,i.2]
  | and _ _ _ i j | mix _ _ i j => simp [Frame.fill,MPT.concl,MPT.WF,i.1,i.2,j.1,j.2]

lemma unlink_good (F : Frame) (h : MGood (F.fill V θ)) :
    MGood (F.fill V fun i => unlink (θ i)) :=
  ⟨(fill_unlink F).2.mpr h.1,by rw [(fill_unlink F).1]; exact h.2⟩

/-- Without axioms nothing is live. -/
lemma dead (h : axs p = 0) (a : Live p s) : s = ∅ := by
  induction p generalizing s with
  | ax => simp [axs] at h
  | star => exact a
  | wk _ _ _ i => exact i h a
  | mark _ _ i => exact i h a.1
  | un r x p i =>
    obtain ⟨u,a,rfl⟩ := a
    rw [i h a]; ext; simp [Weak.Marked.Size.up]
  | mix p q i j =>
    obtain ⟨u,v,a,b,rfl⟩ := a
    simp only [axs,Nat.add_eq_zero_iff] at h
    rw [i h.1 a,j h.2 b]; simp
  | and x p q i j =>
    obtain ⟨u,v,a,b,-,rfl⟩ := a
    simp only [axs,Nat.add_eq_zero_iff] at h
    rw [i h.1 a,j h.2 b]; ext; simp [Weak.Marked.Size.join]

/-- An axiom below `∧`, `W` and Mix only is live. -/
lemma alive (c : Few G) {F : Frame} (h : MGood (F.fill V θ)) (k : In G (F.fill V θ).concl)
    (e : funs F = 0) (m : fmarks F = 0) (n : 0 < faxs F) :
    ∃ s, s.Nonempty ∧ Live (F.fill V θ) s ∧
      ∀ z ∈ s, ∃ n β, (F.fill V θ).concl z = some (.lit n β) := by
  have lit {A : Formula} {n : ℕ} {β : Bool} (a : dis A = 3) (b : A = .lit n β) : False := by
    subst b; simp [dis] at a
  induction F with
  | hole | star => simp [faxs] at n
  | un => simp [funs] at e
  | mark => simp [fmarks] at m
  | ax a b j =>
    refine ⟨{a.at V,b.at V},⟨_,.inl rfl⟩,.inr rfl,?_⟩
    rintro z (rfl | rfl)
    · refine ⟨V.name j,false,?_⟩
      simp only [Frame.fill,MPT.concl,axOp,ite_true]
    · refine ⟨V.name j,true,?_⟩
      simp only [Frame.fill,MPT.concl,axOp]
      rw [ite_eq_right (show b.at V ≠ a.at V from fun e => h.1 e.symm)]
      exact ite_true _ _
  | wk a A t i =>
    obtain ⟨s,f,l,o⟩ := i h.wk (k.wk h) e m n
    refine ⟨s,f,l,fun z j => ?_⟩
    obtain ⟨n,β,w⟩ := o z j
    have d : z ≠ a.at V := by rintro rfl; rw [h.1.2] at w; cases w
    exact ⟨n,β,by simp only [Frame.fill,MPT.concl,addRoot]; rw [ite_eq_right d,w]⟩
  | mix t u i j =>
    simp only [funs,fmarks,faxs,Nat.add_eq_zero_iff] at e m n
    by_cases f : 0 < faxs t
    · obtain ⟨s,f,l,o⟩ := i h.mix.1 (in_mixL k) e.1 m.1 f
      refine ⟨s,f,⟨s,∅,l,live_empty _,by simp⟩,fun z j => ?_⟩
      obtain ⟨n,β,w⟩ := o z j
      exact ⟨n,β,by simp [Frame.fill,MPT.concl,mixOp,w]⟩
    · obtain ⟨s,f,l,o⟩ := j h.mix.2 (in_mixR h k) e.2 m.2 (by omega)
      refine ⟨s,f,⟨∅,s,live_empty _,l,by simp⟩,fun z j => ?_⟩
      obtain ⟨n,β,w⟩ := o z j
      have d := (h.1.2.2 z).resolve_right (by simp [w])
      exact ⟨n,β,by simp [Frame.fill,MPT.concl,mixOp,w,d]⟩
  | and a t u i j =>
    simp only [funs,fmarks,faxs,Nat.add_eq_zero_iff] at e m n
    obtain ⟨A,hA⟩ := Option.ne_none_iff_exists'.mp h.1.2.2.1
    obtain ⟨B,hB⟩ := Option.ne_none_iff_exists'.mp h.1.2.2.2.1
    have w := c.conj (k (a.at V) (.conj A B) (by simp [Frame.fill,MPT.concl,andSeq,andV,hA,hB]))
    have hd := h.1.2.2.2.2.2.2
    by_cases f : 0 < faxs t
    · obtain ⟨s,f,l,o⟩ := i h.and.1 (k.andL c.closed h) e.1 m.1 f
      have out : 0::a.at V ∉ s := fun j => by
        obtain ⟨n,β,g⟩ := o _ j
        exact lit w.1 (Option.some.inj (hA.symm.trans g))
      have ne : ∀ z ∈ s, z ≠ a.at V ∧ z ≠ 0::a.at V ∧ z ≠ 1::a.at V := by
        intro z j
        obtain ⟨n,β,g⟩ := o z j
        refine ⟨?_,?_,?_⟩ <;> rintro rfl
        · rw [h.1.2.2.2.2.1] at g; cases g
        · exact out j
        · rw [(hd _).resolve_right h.1.2.2.2.1] at g; cases g
      refine ⟨s,f,⟨s,∅,l,live_empty _,by simp [out],?_⟩,fun z j => ?_⟩
      · ext z
        simp only [Weak.Marked.Size.join,Set.mem_ofPred_eq,Set.mem_empty_iff_false,false_and,
          or_false,out,and_false,false_or]
        exact ⟨fun j => ⟨(ne z j).1,j,(ne z j).2.1⟩,fun j => j.2.1⟩
      · obtain ⟨n,β,g⟩ := o z j
        obtain ⟨d,d₀,d₁⟩ := ne z j
        exact ⟨n,β,by simp only [Frame.fill]; rw [Weak.Marked.and_concl_of_ne d d₀ d₁,g]; rfl⟩
    · obtain ⟨s,f,l,o⟩ := j h.and.2 (k.andR c.closed h) e.2 m.2 (by omega)
      have out : 1::a.at V ∉ s := fun j => by
        obtain ⟨n,β,g⟩ := o _ j
        exact lit w.2 (Option.some.inj (hB.symm.trans g))
      have ne : ∀ z ∈ s, z ≠ a.at V ∧ z ≠ 0::a.at V ∧ z ≠ 1::a.at V := by
        intro z j
        obtain ⟨n,β,g⟩ := o z j
        refine ⟨?_,?_,?_⟩ <;> rintro rfl
        · rw [h.1.2.2.2.2.2.1] at g; cases g
        · rw [(hd _).resolve_left h.1.2.2.1] at g; cases g
        · exact out j
      refine ⟨s,f,⟨∅,s,live_empty _,l,by simp [out],?_⟩,fun z j => ?_⟩
      · ext z
        simp only [Weak.Marked.Size.join,Set.mem_ofPred_eq,Set.mem_empty_iff_false,false_and,
          and_false,false_or]
        exact ⟨fun j => ⟨(ne z j).1,j,(ne z j).2.2⟩,fun j => j.2.1⟩
      · obtain ⟨n,β,g⟩ := o z j
        obtain ⟨d,d₀,d₁⟩ := ne z j
        have r := (hd z).resolve_right (by rw [g]; simp)
        exact ⟨n,β,by simp only [Frame.fill]; rw [Weak.Marked.and_concl_of_ne d d₀ d₁,g,r]; rfl⟩

private lemma core (c : Few G) (u : L.uses.Perm R.uses) (sl : L.StarFree) (sr : R.StarFree)
    (ml : fmixs L = 0) (mr : fmixs R = 0) (bl : L.size ≤ 4)
    (gl : MGood (L.fill V θ)) (gr : MGood (R.fill V θ))
    (e : (L.fill V θ).concl = (R.fill V θ).concl) (k : In G (L.fill V θ).concl)
    (o : Iso (L.fill V fun i => unlink (θ i)) (R.fill V fun i => unlink (θ i))) :
    ¬ fands R < fands L := by
  intro d
  have m := balance c u gl gr e k
  have i := paid_le c gl k
  have f := size_eq L
  have g := size_eq R
  have w := leaves sl
  have w' := leaves sr
  have n := u.length_eq
  have key : funs L = 0 ∧ fmarks L = 0 ∧ 0 < faxs L ∧ faxs R = 0 := by omega
  obtain ⟨a₁,a₂,a₃,a₄⟩ := key
  have el := (fill_unlink (V := V) (θ := θ) L).1
  have er := (fill_unlink (V := V) (θ := θ) R).1
  obtain ⟨s,hs,l,-⟩ := alive c (unlink_good L gl) (el.symm ▸ k) a₁ a₂ a₃
  have l' := (live_of_iso (unlink_good L gl) (unlink_good R gr) (el.trans (e.trans er.symm)) o).mp l
  have z := dead (p := R.fill V fun i => unlink (θ i))
    (by rw [axs_fill,a₄]; simp [unlink_axs]) l'
  rw [z] at hs
  exact Set.not_nonempty_empty hs

/-- **Without Mix, four rules on each side keep the number of conjunctions.** -/
theorem four (c : Few G) (l : S.Linear) (f : S.StarFree) (o : S.Sound) (b : S.Bounded 4)
    (r : S.Root p q) (k : In G p.concl) (mp : mMixes p = 0) (mq : mMixes q = 0) :
    ands p = ands q := by
  obtain ⟨V,θ,⟨h,h'⟩,rfl,rfl,gl,gr,e⟩ := r
  have el := (fill_unlink (V := V) (θ := θ) S.lhs).1
  have er := (fill_unlink (V := V) (θ := θ) S.rhs).1
  have i : Iso (S.lhs.fill V fun i => unlink (θ i)) (S.rhs.fill V fun i => unlink (θ i)) :=
    o _ _ ⟨V,_,⟨h,fun i m => by rw [unlink_concl]; exact h' i m⟩,rfl,rfl,unlink_good _ gl,
      unlink_good _ gr,el.trans (e.trans er.symm)⟩
  have ml := mixes_fill (V := V) (θ := θ) S.lhs
  have mr := mixes_fill (V := V) (θ := θ) S.rhs
  have u := uses_perm l
  have a := core c u f.1 f.2 (by omega) (by omega) b.1 gl gr e k i
  have d := core c u.symm f.2 f.1 (by omega) (by omega) b.2.1 gr gl e.symm (e ▸ k) i.symm
  exact ands_eq u (by omega)

end PWS.LKStar.Syn.Size
