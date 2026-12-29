import ProofsWithoutSyntax.LKStarG12Reduct

/-! # G12, c2: the directed rules do not terminate, but they are confluent

* `looping`: two exchanges of weakenings lead back to the same proof.
* `LRule.nrm_eq`: a rule keeps the normal form, for every set of dead roots.
* `confluent`: two reducts of a well-formed marked proof have a common reduct.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Full

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm

variable {p q t u v w a b : FPT} {x y z : Addr} {A B : Formula} {r : URule}
  {S T : Set Addr} {l : List Addr} {Γ Γ' : ASeq} {c d : ℕ}

/-! ## Marking dead roots -/

/-- If all roots in T are dead after killing S, then killing T gives the same. -/
theorem nrm_grow (h : FGood t) (e : S ⊆ T) (k : ∀ z ∈ T, (nrm t S).concl z = none) :
    nrm t T = nrm t S := by
  induction t generalizing S T with
  | ax x y n | ident x y A =>
    simp only [nrm] at k ⊢
    by_cases m : x ∈ S ∨ y ∈ S
    · rw [ite_eq_left m,ite_eq_left (m.imp (e ·) (e ·))]
    rw [ite_eq_right m] at k ⊢
    refine ite_eq_right ?_
    rintro (i|i)
    · exact absurd (k _ i) (by simp [FPT.concl,axOp])
    · refine absurd (k _ i) ?_
      by_cases j : y = x <;> simp [FPT.concl,axOp,j]
  | star => rfl
  | mark x p ih =>
    refine ih h.mark (Set.insert_subset_insert e) ?_
    rintro z (rfl|m)
    · exact nrm_mem h.mark (.inl rfl)
    exact k z m
  | wk x A p ih => exact ih h.wk e k
  | un r x p ih =>
    have ha := nrm_good h.un (pull S r x)
    have s := nrm_sub h.un (pull S r x)
    have sub := nrm_live h.un (pull S r x)
    have eq : nrm p (pull T r x) = nrm p (pull S r x) := by
      refine ih h.un ?_ ?_
      · intro z m
        rw [mem_pull] at m ⊢
        split_ifs at m ⊢ <;> exact e m
      · intro z m
        rw [mem_pull] at m
        split_ifs at m with i
        · exact reb_head h ha s (k x m) z i
        by_cases zx : z = x
        · subst zx; exact nrm_absent h.un _ h.1.2.2
        have := k z m
        simp only [nrm] at this
        rwa [reb_side h ha sub zx i] at this
    simp only [nrm,eq]
  | mix p q ip iq =>
    have k' z (m : z ∈ T) := jn_none.mp (k z m)
    simp only [nrm,ip h.mix.1 e fun z m => (k' z m).1,iq h.mix.2 e fun z m => (k' z m).2]
  | and x p q ip iq =>
    have fs {D E : Prop} {y} (i : D → E) : force S y D ⊆ force T y E := by
      intro z m
      simp only [force,Set.mem_ofPred_eq] at m ⊢
      split_ifs at m ⊢
      · exact i m
      · exact e m
    have ft {a : FPT} {y} {D : Prop} (o : D → a.concl y = none)
        (g : ∀ z ∈ T, z ≠ y → a.concl z = none) : ∀ z ∈ force T y D, a.concl z = none := by
      intro z m
      simp only [force,Set.mem_ofPred_eq] at m
      split_ifs at m with j
      · exact j ▸ o m
      · exact g z m j
    have dp : (nrm p (force S (0::x) True)).concl (0::x) = none :=
      nrm_mem h.and.1 (by simp [force])
    have dq : (nrm q (force S (1::x) True)).concl (1::x) = none :=
      nrm_mem h.and.2 (by simp [force])
    simp only [nrm] at k ⊢
    by_cases m : (nrm p (force S (0::x) (x ∈ S))).concl (0::x) = none
    · rw [ite_eq_left m] at k ⊢
      have k' z (m : z ∈ T) := jn_none.mp (k z m)
      have e1 : nrm p (force T (0::x) (x ∈ T)) = nrm p (force S (0::x) (x ∈ S)) :=
        ip h.and.1 (fs (e ·)) (ft (fun _ => m) fun z i _ => (k' z i).1)
      have e2 : nrm q (force T (1::x) True) = nrm q (force S (1::x) True) :=
        iq h.and.2 (fs id) (ft (fun _ => dq) fun z i _ => (k' z i).2)
      rw [e1,e2,ite_eq_left m]
    rw [ite_eq_right m] at k ⊢
    by_cases n : (nrm q (force S (1::x) (x ∈ S))).concl (1::x) = none
    · rw [ite_eq_left n] at k ⊢
      have k' z (m : z ∈ T) := jn_none.mp (k z m)
      have e2 : nrm q (force T (1::x) (x ∈ T)) = nrm q (force S (1::x) (x ∈ S)) :=
        iq h.and.2 (fs (e ·)) (ft (fun _ => n) fun z i _ => (k' z i).2)
      have e1 : nrm p (force T (0::x) True) = nrm p (force S (0::x) True) :=
        ip h.and.1 (fs id) (ft (fun _ => dp) fun z i _ => (k' z i).1)
      by_cases m' : (nrm p (force T (0::x) (x ∈ T))).concl (0::x) = none
      · -- the right part dies on its own account, so killing it changes nothing
        have o : nrm q (force T (1::x) True) = nrm q (force S (1::x) (x ∈ S)) :=
          iq h.and.2 (fs fun _ => trivial) (ft (fun _ => n) fun z i _ => (k' z i).2)
        have o' : nrm p (force T (0::x) True) = nrm p (force T (0::x) (x ∈ T)) := by
          refine ip h.and.1 ?_ ?_
          · intro z i
            simp only [force,Set.mem_ofPred_eq] at i ⊢
            split_ifs at i ⊢
            exact i
          · intro z i
            simp only [force,Set.mem_ofPred_eq] at i
            split_ifs at i with j
            · exact j ▸ m'
            · exact nrm_mem h.and.1 (by simpa [force,j] using i)
        rw [ite_eq_left m',o,← o',e1]
      rw [ite_eq_right m',e2,ite_eq_left n,e1]
    rw [ite_eq_right n] at k ⊢
    have xt : x ∉ T := by
      intro i
      have := k x i
      simp only [FPT.concl,andOp,ite_true] at this
      exact andSeq_live m n this
    have xs : x ∉ S := fun i => xt (e i)
    obtain ⟨_,_,px,qx,_,p1,q0⟩ := h.and_facts
    have k' z (i : z ∈ T) (n0 : z ≠ 0::x) (n1 : z ≠ 1::x) := by
      have := k z i
      rw [and_concl_of_ne (by rintro rfl; exact xt i) n0 n1] at this
      exact Option.or_eq_none_iff.mp this
    have e1 : nrm p (force T (0::x) (x ∈ T)) = nrm p (force S (0::x) (x ∈ S)) := by
      refine ip h.and.1 (fs (e ·)) (ft (fun i => (xt i).elim) fun z i n0 => ?_)
      by_cases n1 : z = 1::x
      · subst n1; exact nrm_absent h.and.1 _ p1
      exact (k' z i n0 n1).1
    have e2 : nrm q (force T (1::x) (x ∈ T)) = nrm q (force S (1::x) (x ∈ S)) := by
      refine iq h.and.2 (fs (e ·)) (ft (fun i => (xt i).elim) fun z i n1 => ?_)
      by_cases n0 : z = 0::x
      · subst n0; exact nrm_absent h.and.2 _ q0
      exact (k' z i n0 n1).2
    rw [e1,e2,ite_eq_right m,ite_eq_right n]

/-- Only the roots matter. -/
theorem nrm_congr (h : FGood t) (e : ∀ z, t.concl z ≠ none → (z ∈ S ↔ z ∈ T)) :
    nrm t S = nrm t T := by
  have k {S T : Set Addr} (e : ∀ z, t.concl z ≠ none → (z ∈ S ↔ z ∈ T)) :
      nrm t (S ∪ T) = nrm t S := by
    refine nrm_grow h Set.subset_union_left ?_
    rintro z (m|m)
    · exact nrm_mem h m
    by_cases n : t.concl z = none
    · exact nrm_absent h S n
    exact nrm_mem h ((e z n).mpr m)
  rw [← k e,Set.union_comm,k fun z n => (e z n).symm]

/-- A root that dies anyway may be killed. -/
lemma nrm_insert (h : FGood t) (n : (nrm t S).concl z = none) : nrm t (insert z S) = nrm t S := by
  refine nrm_grow h (Set.subset_insert z S) ?_
  rintro y (rfl|m)
  · exact n
  · exact nrm_mem h m

lemma nrm_force (h : FGood t) (n : (nrm t S).concl z = none) (D : Prop) (d : z ∈ S → D) :
    nrm t (force S z D) = nrm t S := by
  by_cases k : D
  · rw [← nrm_insert h n]
    congr 1
    ext y
    by_cases e : y = z <;> simp [force,e,k]
  · congr 1
    ext y
    by_cases e : y = z
    · subst e; simpa [force,k] using mt d k
    · simp [force,e]

/-! ## Readdressing -/

lemma nrm_markFree (t : FPT) (S : Set Addr) : (nrm t S).MarkFree := by
  have j {a b : FPT} (ha : a.MarkFree) (hb : b.MarkFree) : (jn a b).MarkFree := by
    cases a <;> cases b <;> first | exact hb | exact ha | exact ⟨ha,hb⟩
  induction t generalizing S with
  | ax | ident => simp only [nrm]; split <;> trivial
  | star => trivial
  | mark _ _ ih | wk _ _ _ ih => exact ih _
  | un r x p ih =>
    have k := ih (pull S r x)
    cases r <;> simp only [nrm,reb] <;> split_ifs <;>
      first | exact k | exact (markFree_readdress _ _).mpr k
  | mix p q ip iq => exact j (ip _) (iq _)
  | and x p q ip iq =>
    simp only [nrm]
    split_ifs
    · exact j (ip _) (iq _)
    · exact j (ip _) (iq _)
    · exact ⟨ip _,iq _⟩

section Move
variable {σ : Addr → Addr} {C : Set Addr}

/-- What is left of a proof lies over its roots. -/
lemma nrm_occurs (h : FGood t) (C : Set Addr) (cl : ∀ y ∈ C, ∀ d : ℕ, d :: y ∈ C)
    (o : ∀ z, t.Occurs z → z ∈ C) : ∀ z, (nrm t S).Occurs z → z ∈ C := by
  intro z m
  obtain ⟨y,k,⟨l,rfl⟩⟩ := FPT.exists_root (nrm_good h S).1 m
  exact mem_append_of_closed cl l (o y (concl_occurs (nrm_live h S y k)))

theorem nrm_readdress (U : Uni σ C) (h : FGood t) (o : ∀ z, t.Occurs z → z ∈ C)
    (e : ∀ z ∈ C, (z ∈ S ↔ σ z ∈ T)) : nrm (t.readdress σ) T = (nrm t S).readdress σ := by
  induction t generalizing S T with
  | ax x y n | ident x y A =>
    simp only [nrm,FPT.readdress,← e x (o x (.inl rfl)),← e y (o y (.inr rfl))]
    split <;> rfl
  | star => rfl
  | mark x p ih =>
    have hx : x ∈ C := o x (concl_occurs h.1.2)
    refine ih h.mark o fun z m => ?_
    simp only [Set.mem_insert_iff,e z m,U.eq_iff m hx]
  | wk x A p ih => exact ih h.wk (fun z m => o z (.inr m)) e
  | mix p q ip iq =>
    simp only [nrm,FPT.readdress,jn_readdress]
    rw [ip h.mix.1 (fun z m => o z (.inl m)) e,iq h.mix.2 (fun z m => o z (.inr m)) e]
  | un r x p ih =>
    have hx : x ∈ C := o x (.inl rfl)
    have op : ∀ z, p.Occurs z → z ∈ C := fun z m => o z (.inr m)
    have k := ih (S:=pull S r x) (T:=pull T r (σ x)) h.un op fun z m => by
      rw [mem_pull,mem_pull]
      have i := U.mem_inputs_iff hx m r
      by_cases j : z ∈ Inputs r x
      · rw [ite_eq_left j,ite_eq_left (i.mpr j)]; exact e x hx
      · rw [ite_eq_right j,ite_eq_right (mt i.mp j)]; exact e z m
    simp only [nrm,FPT.readdress,k]
    set a := nrm p (pull S r x) with ea
    have oa : ∀ z, a.Occurs z → z ∈ C := nrm_occurs h.un C U.closed op
    have ha : FGood a := nrm_good h.un _
    have sub : ∀ z, a.concl z ≠ none → p.concl z ≠ none := nrm_live h.un _
    have co (d) : (a.readdress σ).concl (d :: σ x) = a.concl (d::x) := by
      rw [← U.cons x hx d]; exact U.concl a oa (U.closed x hx d)
    have cp (d) : (p.readdress σ).concl (d :: σ x) = p.concl (d::x) := by
      rw [← U.cons x hx d]; exact U.concl p op (U.closed x hx d)
    have rise {c} (n : a.concl (c::x) ≠ none)
        (d : ∀ z ∈ Inputs .ctr x, z ≠ c::x → a.concl z = none) (hr : FGood (.un .ctr x p)) :
        (a.readdress σ).readdress (dropCopy (σ x) c) =
          (a.readdress (dropCopy x c)).readdress σ := by
      have so := sole_left hr sub n d
      rw [readdress_comp,readdress_comp]
      refine readdress_occ_mf (nrm_markFree _ _) fun z m => ?_
      obtain ⟨y,k,⟨l,rfl⟩⟩ := FPT.exists_root ha.1 m
      have hy := oa y (concl_occurs k)
      simp only [Function.comp]
      by_cases s : x <:+ y
      · obtain rfl := so.only y k s
        rw [drop_append,U.append l hy,U.cons x hx,drop_append,U.append l hx]
      · have n1 : ¬ c::x <:+ l ++ y := by
          intro i
          rcases List.suffix_or_suffix_of_suffix i (List.suffix_append l y) with j|j
          · exact s (suffix_of_cons_suffix j)
          · exact s (ha.2 _ _ k so.main j ▸ List.suffix_cons c x)
        have n2 : ¬ c::σ x <:+ σ (l ++ y) := by
          rintro ⟨m',j⟩
          rw [← U.cons x hx,← U.append m' (U.closed x hx c)] at j
          exact n1 ⟨m',U.inj (U.mem_append m' (U.closed x hx c)) (U.mem_append l hy) j⟩
        simp only [dropCopy,n1,n2,ite_false]
    cases r with
    | or₀ | or₁ => simp only [reb,co]; split <;> rfl
    | or₂ => simp only [reb,co,cp]; split_ifs <;> rfl
    | ctr =>
      simp only [reb,co]
      split_ifs with m n n
      · rfl
      · exact rise n (by simp [Inputs,URule.digits,m]) h
      · exact rise m (by simp [Inputs,URule.digits,n]) h
      · rfl
  | and x p q ip iq =>
    have hx : x ∈ C := o x (.inl rfl)
    have op : ∀ z, p.Occurs z → z ∈ C := fun z m => o z (.inr (.inl m))
    have oq : ∀ z, q.Occurs z → z ∈ C := fun z m => o z (.inr (.inr m))
    have f (d : ℕ) {D E : Prop} (i : D ↔ E) :
        ∀ z ∈ C, z ∈ force S (d::x) D ↔ σ z ∈ force T (d::σ x) E := by
      intro z m
      simp only [force,Set.mem_ofPred_eq,← U.cons x hx,U.eq_iff m (U.closed x hx d)]
      split
      · exact i
      · exact e z m
    have co {t : FPT} {S} (g : FGood t) (ot : ∀ z, t.Occurs z → z ∈ C) (d) :
        ((nrm t S).readdress σ).concl (d :: σ x) = (nrm t S).concl (d::x) := by
      rw [← U.cons x hx d]; exact U.concl _ (nrm_occurs g C U.closed ot) (U.closed x hx d)
    simp only [nrm,FPT.readdress,ip h.and.1 op (f 0 (e x hx)),ip h.and.1 op (f 0 (Iff.refl True)),
      iq h.and.2 oq (f 1 (e x hx)),iq h.and.2 oq (f 1 (Iff.refl True)),
      co h.and.1 op,co h.and.2 oq]
    split_ifs
    · exact (jn_readdress _ _ _).symm
    · exact (jn_readdress _ _ _).symm
    · rfl

end Move

/-! ## Every rule keeps the normal form -/

lemma concl_wk_none (h : FGood (.wk x A p)) (S : Set Addr) : (nrm p S).concl x = none :=
  nrm_absent h.wk S h.1.2

lemma nrm_off (h : FGood t) (n : t.concl z = none) (D : Prop) : nrm t (force S z D) = nrm t S := by
  refine nrm_congr h fun y m => ?_
  have : y ≠ z := by rintro rfl; exact m n
  simp [force,this]

lemma marks_nrm (l : List Addr) (t : FPT) (S : Set Addr) :
    nrm (marks l t) S = nrm t ({z | z ∈ l} ∪ S) := by
  induction l generalizing S with
  | nil => simp [marks]
  | cons x l ih =>
    simp only [marks,nrm,ih]
    congr 1
    ext z
    simp only [Set.mem_union,Set.mem_ofPred_eq,Set.mem_insert_iff,List.mem_cons]
    tauto

lemma reb_congr (e : ∀ z ∈ Inputs r x, Γ z = Γ' z) : reb r x Γ a = reb r x Γ' a := by
  cases r with
  | or₂ =>
    simp only [reb,e (0::x) (by simp [Inputs,URule.digits]),
      e (1::x) (by simp [Inputs,URule.digits])]
  | _ => rfl

theorem LRule.nrm_eq (m : LRule p q) (h : FGood p) (S : Set Addr) : nrm p S = nrm q S := by
  cases m with
  | @o2 x A p d c b =>
    have hp := h.un.wk
    obtain ⟨so,ec⟩ := only_copy b h
    have hc : c::x ∈ Inputs .ctr x := by
      rcases b with ⟨_,rfl⟩|⟨_,rfl⟩ <;> simp [Inputs,URule.digits]
    have k : nrm (p.readdress (dropCopy x c)) S = (nrm p (pull S .ctr x)).readdress (dropCopy x c) := by
      rw [nrm_readdress (S:={z | dropCopy x c z ∈ S}) (uni_drop x c) hp (o2_occurs b h)
        (fun z _ => Iff.rfl)]
      congr 1
      refine nrm_congr hp fun z m => ?_
      rw [mem_pull,Set.mem_ofPred_eq]
      by_cases s : x <:+ z
      · obtain rfl := so.only z m s
        rw [ite_eq_left hc,show dropCopy x c (c::x) = x from drop_append x c []]
      · have i : z ∉ Inputs .ctr x := by
          intro i
          obtain ⟨d,_,rfl⟩ := mem_inputs.mp i
          exact s (List.suffix_cons d x)
        rw [ite_eq_right i,drop_out s]
    rw [k]
    have dd : (nrm p (pull S .ctr x)).concl (d::x) = none := concl_wk_none h.un _
    have fix : (nrm p (pull S .ctr x)).concl (c::x) = none →
        (nrm p (pull S .ctr x)).readdress (dropCopy x c) = nrm p (pull S .ctr x) := by
      intro n
      conv_rhs => rw [← readdress_id' (nrm p (pull S .ctr x))]
      refine readdress_occ_mf (nrm_markFree _ _) fun w m => ?_
      obtain ⟨y,k,yw⟩ := FPT.exists_root (nrm_good hp _).1 m
      have py := nrm_live hp _ y k
      have ny : ¬ x <:+ y := fun s => k (so.only y py s ▸ n)
      have nw : ¬ c::x <:+ w := by
        intro i
        rcases List.suffix_or_suffix_of_suffix i yw with j|j
        · exact ny (suffix_of_cons_suffix j)
        · exact ny (hp.2 _ _ py so.main j ▸ List.suffix_cons c x)
      simp [dropCopy,nw]
    change reb .ctr x _ (nrm p (pull S .ctr x)) = _
    generalize nrm p (pull S .ctr x) = a at dd fix ⊢
    simp only [reb]
    rcases b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [ite_eq_left dd]
      split
      next n => exact (fix n).symm
      next => rfl
    · by_cases n : a.concl (2::x) = none
      · rw [ite_eq_left n,ite_eq_left dd]; exact (fix n).symm
      · rw [ite_eq_right n,ite_eq_left dd]
  | ww => rfl
  | @wun x y A r p b =>
    simp only [nrm]
    refine reb_congr fun z i => ?_
    have : z ≠ y := by rintro rfl; exact b i
    simp [FPT.concl,addRoot,this]
  | wmixL | wmixR => rfl
  | wandL b | wandR b => rfl
  | @o4 x A B p q =>
    have a D : (nrm p (force S (0::x) D)).concl (0::x) = none := concl_wk_none h.and.1 _
    simp only [nrm,a,ite_true]
    rw [nrm_off h.and.1.wk h.and.1.1.2,nrm_off h.and.2.wk h.and.2.1.2]
  | @o3a x A p =>
    have a : (nrm p (pull S .or₂ x)).concl (0::x) = none := concl_wk_none h.un _
    have e : nrm p (pull S (.or₁ A) x) = nrm p (pull S .or₂ x) := by
      refine nrm_congr h.un.wk fun z m => ?_
      have : z ≠ 0::x := by rintro rfl; exact m h.un.1.2
      simp [mem_pull,Inputs,URule.digits,this]
    simp only [nrm,reb,e,a,ite_true]
    simp [FPT.concl,addRoot]
  | @o3b x B p =>
    have a : (nrm p (pull S .or₂ x)).concl (1::x) = none := concl_wk_none h.un _
    have e : nrm p (pull S (.or₀ B) x) = nrm p (pull S .or₂ x) := by
      refine nrm_congr h.un.wk fun z m => ?_
      have : z ≠ 1::x := by rintro rfl; exact m h.un.1.2
      simp [mem_pull,Inputs,URule.digits,this]
    simp only [nrm,reb,e,a,ite_true]
    simp [FPT.concl,addRoot]
  | @o3c x A B p =>
    have a : (nrm p (pull S (.or₀ B) x)).concl (0::x) = none := concl_wk_none h.un _
    simp only [nrm,reb,a,ite_true]
    refine nrm_congr h.un.wk fun z m => ?_
    have : z ≠ 0::x := by rintro rfl; exact m h.un.1.2
    simp [mem_pull,Inputs,URule.digits,this]
  | @o3d x A B p =>
    have a : (nrm p (pull S (.or₁ A) x)).concl (1::x) = none := concl_wk_none h.un _
    simp only [nrm,reb,a,ite_true]
    refine nrm_congr h.un.wk fun z m => ?_
    have : z ≠ 1::x := by rintro rfl; exact m h.un.1.2
    simp [mem_pull,Inputs,URule.digits,this]
  | @m2un x r p =>
    simp only [nrm,marks_nrm,marks_concl]
    refine congrArg (reb r x _) (nrm_congr h.mark.un fun z m => ?_)
    have nx : z ≠ x := by rintro rfl; exact m h.mark.1.2.2
    simp only [mem_pull,Set.mem_insert_iff,Set.mem_union,Set.mem_ofPred_eq,nx,true_or,false_or]
    split <;> simp_all
  | @m2side x y r p n =>
    have hy : y ∉ Inputs r x := fun i => h.1.2 (unOp_input _ _ i)
    refine congrArg (fun T => reb r x p.concl (nrm p T)) (Set.ext fun z => ?_)
    simp only [mem_pull,Set.mem_insert_iff,Ne.symm n,false_or]
    split
    next i => simp [show z ≠ y by rintro rfl; exact hy i]
    next => rfl
  | m2wk n => rfl
  | @m2and x p q =>
    obtain ⟨_,_,px,qx,_⟩ := h.mark.and_facts
    have e {t : FPT} (g : FGood t) (tx : t.concl x = none) (d : ℕ) (D : Prop) :
        nrm t (insert (d::x) (force S (d::x) D)) = nrm t (force (insert x S) (d::x) True) := by
      refine nrm_congr g fun z m => ?_
      have nx : z ≠ x := by rintro rfl; exact m tx
      by_cases i : z = d::x <;> simp [force,i,nx]
    have a : (nrm p (force (insert x S) (0::x) True)).concl (0::x) = none :=
      nrm_mem h.mark.and.1 (by simp [force])
    simp only [nrm,Set.mem_insert_iff,true_or,e h.mark.and.1 px,e h.mark.and.2 qx,a,ite_true]
  | @m2mixL y p q a =>
    have n := (h.mark.1.2.2 y).resolve_left a
    simp only [nrm]
    congr 1
    refine nrm_congr h.mark.mix.2 fun z m => ?_
    simp [show z ≠ y by rintro rfl; exact m n]
  | @m2mixR y p q a =>
    have n := (h.mark.1.2.2 y).resolve_right a
    simp only [nrm]
    congr 1
    refine nrm_congr h.mark.mix.1 fun z m => ?_
    simp [show z ≠ y by rintro rfl; exact m n]
  | @m2andL x y p q a n =>
    obtain ⟨_,_,px,_,d,p1,_⟩ := h.mark.and_facts
    have n' := (d y).resolve_left a
    have yx : y ≠ x := by rintro rfl; exact a px
    have e1 (D : Prop) : nrm p (force (insert y S) (0::x) D) = nrm p (insert y (force S (0::x) D)) := by
      congr 1; ext z; by_cases i : z = 0::x <;> simp [force,i,Ne.symm n]
    have e2 (D : Prop) : nrm q (force (insert y S) (1::x) D) = nrm q (force S (1::x) D) := by
      refine nrm_congr h.mark.and.2 fun z m => ?_
      have : z ≠ y := by rintro rfl; exact m n'
      simp [force,this]
    simp only [nrm,Set.mem_insert_iff,Ne.symm yx,false_or,e1,e2]
    congr
  | @m2andR x y p q a n =>
    obtain ⟨_,_,_,qx,d,_,_⟩ := h.mark.and_facts
    have n' := (d y).resolve_right a
    have yx : y ≠ x := by rintro rfl; exact a qx
    have e1 (D : Prop) : nrm q (force (insert y S) (1::x) D) = nrm q (insert y (force S (1::x) D)) := by
      congr 1; ext z; by_cases i : z = 1::x <;> simp [force,i,Ne.symm n]
    have e2 (D : Prop) : nrm p (force (insert y S) (0::x) D) = nrm p (force S (0::x) D) := by
      refine nrm_congr h.mark.and.1 fun z m => ?_
      have : z ≠ y := by rintro rfl; exact m n'
      simp [force,this]
    simp only [nrm,Set.mem_insert_iff,Ne.symm yx,false_or,e1,e2]
    congr
  | m2comm => exact congrArg (nrm _) (Set.insert_comm _ _ _)
  | m2idem => simp only [nrm,Set.insert_idem]
  | @m3 x A p =>
    refine nrm_congr h.mark.wk fun z m => ?_
    simp [show z ≠ x by rintro rfl; exact m h.mark.1.2]
  | m5L => rfl
  | m5R => simp only [nrm]; cases nrm q S <;> rfl
  | @m1R x A p q =>
    have a D : (nrm p (force S (0::x) D)).concl (0::x) = none := concl_wk_none h.and.1 _
    simp only [nrm,a,ite_true]
    congr 2
    ext z; by_cases i : z = 1::x <;> simp [force,i]
  | @m1L x B p q =>
    have b : (nrm q S).concl (1::x) = none := concl_wk_none h.and.2 _
    have e (D : Prop) : insert (0::x) (force S (0::x) D) = force S (0::x) True := by
      ext z; by_cases i : z = 0::x <;> simp [force,i]
    have dp : (nrm p (force S (0::x) True)).concl (0::x) = none :=
      nrm_mem h.and.1 (by simp [force])
    have qq (D : Prop) : nrm q (force S (1::x) D) = nrm q S := nrm_off h.and.2.wk h.and.2.1.2 D
    simp only [nrm,qq,e,dp,b,ite_true]
    split
    next m =>
      have o := nrm_insert h.and.1 m
      rw [e] at o; rw [o]
    next => rfl
  | @m4 x y z n b =>
    refine ite_eq_left ?_
    rcases b with rfl|rfl <;> simp
  | @m4id x y z A b =>
    refine ite_eq_left ?_
    rcases b with rfl|rfl <;> simp

lemma LStep.good (s : LStep p q) (h : FGood p) : FGood q :=
  LRed.good (Relation.ReflTransGen.single s) h

/-- A context sees a proof only through its roots and its normal forms. -/
lemma plug_nrm (C : Context) (c : p.concl = q.concl) (e : ∀ S, nrm p S = nrm q S) (S : Set Addr) :
    nrm (C.plug p) S = nrm (C.plug q) S := by
  have k : ∀ C : Context, (C.plug p).concl = (C.plug q).concl := fun C => plug_concl C c
  induction C generalizing S with
  | hole => exact e S
  | wk x A C ih | mark x C ih => exact ih _
  | un r x C ih => simp only [Context.plug,nrm,ih,k C]
  | andL x C t ih | andR x t C ih => simp only [Context.plug,nrm,ih]
  | mixL C t ih | mixR t C ih => simp only [Context.plug,nrm,ih]

/-- **Directed reduction keeps the normal form.** -/
theorem LRed.nrm_eq (e : LRed p q) : nrm p ∅ = nrm q ∅ := by
  induction e with
  | refl => rfl
  | tail e s ih =>
    obtain ⟨C,a,b,m,g,rfl,rfl⟩ := s.exists_ctx
    exact ih.trans (plug_nrm C (LRed.single m g).structural.2 (m.nrm_eq g) ∅)

/-- **Confluence.** Two reducts of a well-formed marked proof have a common reduct. -/
theorem confluent (h : FGood u) (a : LRed u v) (b : LRed u w) : ∃ t, LRed v t ∧ LRed w t := by
  obtain ⟨s,c,m⟩ := reduces (a.good h)
  obtain ⟨t,d,n⟩ := reduces (b.good h)
  rw [← a.nrm_eq] at m
  rw [← b.nrm_eq] at n
  have eq : s.concl = t.concl := by
    rw [← c.structural.2,← d.structural.2,← a.structural.2,← b.structural.2]
  exact ⟨t,c.trans (m.unique n (c.good (a.good h)) (d.good (b.good h)) eq),d⟩

/-! ## The loop -/

/-- An axiom under two weakenings. -/
def swing (b : Bool) : FPT :=
  .wk [cond b 2 3] (.lit 0 false) (.wk [cond b 3 2] (.lit 0 false) (.ax [0] [1] 0))

lemma swing_good (b : Bool) : FGood (swing b) := by
  cases b
  all_goals
    refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
    · exact show ([0] : Addr) ≠ [1] by decide
    · simp [FPT.concl,axOp]
    · simp [FPT.concl,axOp,addRoot]
    · intro y z m n s
      simp only [swing,FPT.concl,axOp,addRoot] at m n
      split_ifs at m n <;> subst_vars <;> first | rfl | exact (m rfl).elim | exact (n rfl).elim |
        exact absurd s (by decide)

lemma swing_step (b : Bool) : LStep (swing b) (swing !b) := by
  cases b <;> exact .rule .ww (swing_good _)

/-- **A loop.** The exchange of two weakenings undoes itself. -/
theorem looping : ∃ f : ℕ → FPT, FGood (f 0) ∧ ∀ n, LStep (f n) (f (n+1)) := by
  refine ⟨fun n => swing (n % 2 = 0),swing_good _,fun n => ?_⟩
  have : decide ((n+1) % 2 = 0) = !decide (n % 2 = 0) := by
    rcases Nat.mod_two_eq_zero_or_one n with e|e <;> simp [Nat.add_mod,e]
  simp only [this]
  exact swing_step _

end PWS.LKStar.Weak.Full
