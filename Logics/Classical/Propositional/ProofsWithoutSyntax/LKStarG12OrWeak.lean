import ProofsWithoutSyntax.LKStarG12Shape

/-! # c3: a weakening above a disjunction

Without `wun_or2` a weakened literal `5` cannot pass the disjunction of the two ends of a link.
`late p` says that the proof ends in this disjunction with a literal `5` above it, and then only
in contractions, weakenings by `5` and marks. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Need.OrWeak

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Weak.Marked PWS.LKStar.Weak.Marked.Free
open PWS.LKStar.Weak (addRoot)
open PWS.LKStar.Syn hiding Frame Schema.Step
open PWS.LKStar.Syn.Need (Nm R sch In Closed drop_equiv comm_spec assoc_spec)
open PWS.LKStar.Syn.Need.Act (l d)
open PWS.LKStar.G12.Erase (Real)

variable {p q t : MPT} {x y z : Addr} {A B : Formula} {r : URule} {n : ℕ} {Γ : ASeq}

/-- Both ends of a link `1` at the inputs of `x`, and some literals `5`. -/
structure Late (x : Addr) (Γ : ASeq) : Prop where
  left : Γ (0::x) = some (l 1)
  right : Γ (1::x) = some (d 1)
  rest : ∀ z A, z ≠ 0::x → z ≠ 1::x → Γ z = some A → A = l 5
  five : ∃ z, Γ z = some (l 5)

def late : MPT → Prop
  | .ax .. | .star | .and .. | .mix .. => False
  | .wk _ A p => A = l 5 ∧ late p
  | .mark _ p => late p
  | .un r x p => match r with
    | .ctr => late p
    | .or₂ => Late x p.concl
    | _ => False

lemma ne₁ : l 1 ≠ l 5 ∧ d 1 ≠ l 5 ∧ ¬ l 1 = d 1 := by simp [l,d]

/-- A proof of literals `5` and one end of the link does not exist. -/
lemma no_half (h : p.WF) (f : p.StarFree) {c : ℕ} (k : ∀ z A, z ≠ c::x → p.concl z = some A → A = l 5)
    (m : p.concl (c::x) = some (l 1) ∨ p.concl (c::x) = some (d 1) ∨ p.concl (c::x) = none) :
    False := by
  rcases m with m | m
  · obtain ⟨z,A,e,v⟩ := sound h f fun _ => False
    by_cases g : z = c::x
    · subst g; rw [m] at e; cases e; exact v
    · rw [k z A g e] at v; exact v
  · obtain ⟨z,A,e,v⟩ := sound h f fun n => n = 1
    by_cases g : z = c::x
    · subst g
      rcases m with m | m <;> rw [m] at e <;> cases e
      exact v rfl
    · rw [k z A g e] at v; exact absurd v (by simp [val,l])

/-- Mix does not end in such a disjunction. -/
lemma no_mix (h : (MPT.mix p q).WF) (f : p.StarFree) (g : q.StarFree) : ¬ Late x (MPT.mix p q).concl := by
  intro L
  have a {z A} (e : p.concl z = some A) : (MPT.mix p q).concl z = some A := by
    simp [MPT.concl,mixOp,e]
  have b {z A} (e : q.concl z = some A) : (MPT.mix p q).concl z = some A := by
    have := (h.2.2 z).resolve_right (by simp [e])
    simp [MPT.concl,mixOp,e,this]
  have side {t : MPT} (h : t.WF) (f : t.StarFree) (a : ∀ z A, t.concl z = some A → (MPT.mix p q).concl z = some A) :
      t.concl (0::x) ≠ none := by
    intro k
    refine no_half (x := x) (c := 1) h f (fun z A n e => ?_) ?_
    · by_cases m : z = 0::x
      · subst m; rw [k] at e; cases e
      · exact L.rest z A m n (a z A e)
    · cases e : t.concl (1::x) with
      | none => exact .inr (.inr rfl)
      | some A => have := a _ _ e; rw [L.right] at this; cases this; exact .inr (.inl rfl)
  exact (h.2.2 (0::x)).elim (side h.1 f fun _ _ => a) (side h.2.1 g fun _ _ => b)

/-- An independent contraction changes nothing. -/
lemma late_ctr (i : Indep x y) (h : MGood (.un .ctr y p)) :
    Late x (MPT.un .ctr y p).concl ↔ Late x p.concl := by
  obtain ⟨C,a,b,k⟩ := Perm.ctr_seq_ne_none h.1.2.1
  have s : (MPT.un .ctr y p).concl y = some C := by simp [MPT.concl,URule.seq,a,b,k]
  have o {z} (n : z ≠ y) (n₂ : z ≠ 2::y) (n₃ : z ≠ 3::y) :
      (MPT.un .ctr y p).concl z = p.concl z := by
    simp only [MPT.concl]; rw [unOp_of_ne _ _ n (by simpa [URule.digits] using ⟨n₂,n₃⟩)]
  have c (d : ℕ) := o (z := d::x) (i.cons_ne d) (i.cons_ne_cons d 2) (i.cons_ne_cons d 3)
  have ch (d : ℕ) : (MPT.un .ctr y p).concl (d::y) = none := h.child_none h.un_seq d
  have yx (d : ℕ) : y ≠ d::x := (i.cons_ne d).symm
  have yx' (c d : ℕ) : c::y ≠ d::x := (i.cons_ne_cons d c).symm
  constructor
  · intro L
    have five : C = l 5 := L.rest y C (yx 0) (yx 1) s
    refine ⟨(c 0).symm.trans L.left,(c 1).symm.trans L.right,fun z A n₀ n₁ e => ?_,
      ⟨2::y,by rw [a,five]⟩⟩
    by_cases f : z = y
    · subst f; rw [h.1.2.2] at e; cases e
    by_cases f₂ : z = 2::y
    · subst f₂; rw [a] at e; cases e; exact five
    by_cases f₃ : z = 3::y
    · subst f₃; rw [b] at e; cases e; exact five
    · exact L.rest z A n₀ n₁ ((o f f₂ f₃).trans e)
  · intro L
    have five : C = l 5 := L.rest _ C (yx' 2 0) (yx' 2 1) a
    refine ⟨(c 0).trans L.left,(c 1).trans L.right,fun z A n₀ n₁ e => ?_,⟨y,by rw [s,five]⟩⟩
    by_cases f : z = y
    · subst f; rw [s] at e; cases e; exact five
    by_cases f₂ : z = 2::y
    · subst f₂; rw [ch] at e; cases e
    by_cases f₃ : z = 3::y
    · subst f₃; rw [ch] at e; cases e
    · exact L.rest z A n₀ n₁ ((o f f₂ f₃).symm.trans e)

/-- A root that is not a literal. -/
lemma not_late {z : Addr} (e : Γ z = some A) (a : A ≠ l 1) (b : A ≠ d 1) (c : A ≠ l 5) : ¬ Late x Γ := by
  intro L
  by_cases f : z = 0::x
  · subst f; rw [L.left] at e; cases e; exact a rfl
  by_cases f' : z = 1::x
  · subst f'; rw [L.right] at e; cases e; exact b rfl
  · exact c (L.rest z A f f' e)

lemma or_root (h : MGood (.un r y p)) (k : r ≠ .ctr) : ∃ A B, (MPT.un r y p).concl y = some (.disj A B) := by
  obtain ⟨C,e⟩ := Option.ne_none_iff_exists'.mp h.un_seq
  have e' := e
  simp only [MPT.concl,unOp_self] at e'
  cases r with
  | or₀ | or₁ =>
    simp only [URule.seq,Option.map_eq_some_iff] at e'
    obtain ⟨a,-,rfl⟩ := e'; exact ⟨_,_,e⟩
  | or₂ =>
    simp only [URule.seq] at e'
    split at e'
    · cases e'; exact ⟨_,_,e⟩
    · cases e'
  | ctr => exact (k rfl).elim

lemma late_or (h : MGood (.un r y p)) (k : r ≠ .ctr) : ¬ Late x (MPT.un r y p).concl := by
  obtain ⟨A,B,e⟩ := or_root h k
  exact not_late e (by simp [l]) (by simp [d]) (by simp [l])

lemma late_and (h : MGood (.and y p q)) : ¬ Late x (MPT.and y p q).concl := by
  obtain ⟨A,a⟩ := Option.ne_none_iff_exists'.mp h.1.2.2.1
  obtain ⟨B,b⟩ := Option.ne_none_iff_exists'.mp h.1.2.2.2.1
  exact not_late (z := y) (A := .conj A B) (by simp [MPT.concl,andSeq,andV,a,b]) (by simp [l])
    (by simp [d]) (by simp [l])

lemma late_readdress {τ : Addr ≃ Addr} (h : Respects τ p) : late (p.readdress τ) = late p := by
  induction p with
  | wk x A p i => simp only [MPT.readdress,late]; rw [i fun y a => h y a]
  | mark x p i => exact i fun y a => h y a
  | un r x p i =>
    cases r with
    | ctr => exact i fun y a => h y (.inr a)
    | or₂ =>
      have hx := h x (.inl rfl)
      have c (z) : (p.readdress τ).concl (τ z) = p.concl z := by
        rw [concl_readdress τ p fun y a => h y (.inr a),Equiv.symm_apply_apply]
      simp only [MPT.readdress,late]
      refine propext ⟨fun L => ?_,fun L => ?_⟩
      · refine ⟨(c _).symm.trans ((congrArg _ (hx 0)).trans L.left),
          (c _).symm.trans ((congrArg _ (hx 1)).trans L.right),fun z A n₀ n₁ e => ?_,?_⟩
        · refine L.rest (τ z) A (fun f => n₀ ?_) (fun f => n₁ ?_) ((c z).trans e)
          · exact τ.injective (f.trans (hx 0).symm)
          · exact τ.injective (f.trans (hx 1).symm)
        · obtain ⟨z,e⟩ := L.five
          exact ⟨τ.symm z,by rw [← c,Equiv.apply_symm_apply]; exact e⟩
      · refine ⟨by rw [← hx,c]; exact L.left,by rw [← hx,c]; exact L.right,fun z A n₀ n₁ e => ?_,?_⟩
        · rw [← τ.apply_symm_apply z,c] at e
          refine L.rest _ A (fun f => n₀ ?_) (fun f => n₁ ?_) e
          · rw [← hx,← f,Equiv.apply_symm_apply]
          · rw [← hx,← f,Equiv.apply_symm_apply]
        · obtain ⟨z,e⟩ := L.five; exact ⟨τ z,(c z).trans e⟩
    | _ => rfl
  | _ => rfl

lemma late_unL (h : MGood (.un r x (.and y p q))) : ¬ late (.un r x (.and y p q)) := by
  cases r <;> simp only [late,not_false_eq_true]
  exact late_and h.un

lemma late_unM (h : MGood (.un r x (.mix p q))) (f : p.StarFree) (g : q.StarFree) :
    ¬ late (.un r x (.mix p q)) := by
  cases r <;> simp only [late,not_false_eq_true]
  exact no_mix h.un.1 f g

/-- All roots of a late proof but the disjunction are literals `5`. -/
lemma late_roots (h : MGood p) (m : late p) : ∀ z A, p.concl z = some A → A = l 5 ∨
    A = .disj (l 1) (d 1) := by
  induction p with
  | wk x B p i =>
    intro z A e
    simp only [MPT.concl,addRoot] at e
    split_ifs at e
    · cases e; exact .inl m.1
    · exact i h.wk m.2 z A e
  | mark x p i => exact i h.mark m
  | un r x p i =>
    cases r with
    | ctr => exact (in_ctr (G := fun A => A = l 5 ∨ A = .disj (l 1) (d 1)) h).mpr (i h.un m)
    | or₂ =>
      intro z A e
      by_cases k : z = x
      · subst k
        simp only [MPT.concl,unOp_self,URule.seq,m.left,m.right] at e
        cases e; exact .inr rfl
      · by_cases k' : z ∈ Inputs .or₂ x
        · obtain ⟨c,-,rfl⟩ := List.mem_map.mp k'
          rw [h.child_none h.un_seq] at e; cases e
        · simp only [MPT.concl] at e
          rw [unOp_of_ne _ _ k k'] at e
          refine .inl (m.rest z A ?_ ?_ e) <;> rintro rfl <;> exact k' (by simp [Inputs,URule.digits])
    | _ => exact m.elim
  | _ => exact m.elim

lemma five_of {c c' : ℕ} (b : Copies c c') (h : MGood (.un .ctr x (.wk (c::x) A p))) (m : late p) :
    A = l 5 := by
  obtain ⟨-,e,k⟩ := only_copy b h
  exact (late_roots h.un.wk m _ A e).resolve_right fun f => by rw [f] at k; cases k

theorem late_inv : Invariant late (fun _ => True) (· = .wun_or2) where
  ctx {p q} C c e _ := by
    clear * - c e
    induction C with
    | un r x C i => cases r <;> simp only [Context.plug,late,i,plug_concl C c]
    | _ => simp_all [Context.plug,late]
  rule {n p q} k o e h g tr f f' := by
    cases e
    case exchange => exact (k.1 rfl).elim
    case swap => exact (k.2.1 rfl).elim
    case drop => exact (k.2.2 rfl).elim
    case wun_or2 => exact (o rfl).elim
    case o2a x A p =>
      have so := only_copy (.inl ⟨rfl,rfl⟩) h
      obtain ⟨τ,a,e,-,-⟩ := drop_equiv h.un.wk so.1
      rw [e,late_readdress a]
      simp only [late]
      refine propext ⟨fun m => m.2,fun m => ⟨?_,m⟩⟩
      exact five_of (.inl ⟨rfl,rfl⟩) h m
    case o2b x A p =>
      have so := only_copy (.inr ⟨rfl,rfl⟩) h
      obtain ⟨τ,a,e,-,-⟩ := drop_equiv h.un.wk so.1
      rw [e,late_readdress a]
      simp only [late]
      refine propext ⟨fun m => m.2,fun m => ⟨?_,m⟩⟩
      exact five_of (.inr ⟨rfl,rfl⟩) h m
    case o3a x A p =>
      simp only [late]
      refine eq_false fun L => no_half (x := x) (c := 1) h.un.wk.1 f (fun z B n e => ?_) ?_
      · by_cases m : z = 0::x
        · subst m; rw [h.un.1.2] at e; cases e
        · exact L.rest z B m n (by simpa [MPT.concl,addRoot,m] using e)
      · have := L.right; simp only [MPT.concl,addRoot] at this
        exact .inr (.inl (by simpa using this))
    case o3b x B p =>
      simp only [late]
      refine eq_false fun L => no_half (x := x) (c := 0) h.un.wk.1 f (fun z B n e => ?_) ?_
      · by_cases m : z = 1::x
        · subst m; rw [h.un.1.2] at e; cases e
        · exact L.rest z B n m (by simpa [MPT.concl,addRoot,m] using e)
      · have := L.left; simp only [MPT.concl,addRoot] at this
        exact .inl (by simpa using this)
    case ww => simp only [late]; exact propext and_left_comm
    all_goals first | rfl | simp [late,marks,dax,K,l]
  rot {p q} e h g _ f := by
    cases e with
    | @uu r s x y P i _ =>
      have key {r s : URule} {x y : Addr} (i : Indep x y) (h : MGood (.un r x (.un s y P)))
          (g : MGood (.un s y (.un r x P))) (o : s ≠ .ctr ∨ r = .ctr) :
          late (.un r x (.un s y P)) = late (.un s y (.un r x P)) := by
        by_cases a : r = .ctr
        · subst a
          cases s
          case or₂ => exact propext (late_ctr i.symm g.un).symm
          all_goals rfl
        · have o' := o.resolve_right a
          have p₁ : ¬ late (.un r x (.un s y P)) := by
            cases r <;> simp only [late,not_false_eq_true]
            exacts [late_or h.un o',(a rfl).elim]
          have p₂ : ¬ late (.un s y (.un r x P)) := by
            cases s <;> simp only [late,not_false_eq_true]
            exacts [late_or g.un a,(o' rfl).elim]
          exact propext (iff_of_false p₁ p₂)
      by_cases a : s ≠ .ctr ∨ r = .ctr
      · exact key i h g a
      · push Not at a
        exact (key i.symm g h (.inr a.1)).symm
    | mixL _ => exact propext (iff_of_false id (late_unM g f.1 f.2))
    | mixR _ => exact propext (iff_of_false id (late_unM g f.1 f.2))
    | andL i _ => exact propext (iff_of_false id (late_unL g))
    | andR i _ => exact propext (iff_of_false id (late_unL g))
    | ctrComm _ => simp only [late]; rw [late_readdress (comm_spec h).1]
    | ctrAssoc _ => simp only [late]; rw [late_readdress (assoc_spec h).1]
    | _ => rfl

theorem c3_wun_or2 : Qc3 s_wun_or2 := by
  refine c3_pair late_inv (m := 12)
    (a := .un .or₂ [1] (.wk [4] (l 5) (.ax [0,1] [1,1] 1)))
    (b := .wk [4] (l 5) (.un .or₂ [1] (.ax [0,1] [1,1] 1))) (by decide +kernel) ?_
  have a : late (embed (.un .or₂ [1] (.wk [4] (l 5) (.ax [0,1] [1,1] 1)))) := by
    refine ⟨by simp [embed,MPT.concl,addRoot,axOp,l],by simp [embed,MPT.concl,addRoot,axOp,d],
      fun z A n m e => ?_,⟨[4],by simp [embed,MPT.concl,addRoot]⟩⟩
    simp only [embed,MPT.concl,addRoot,axOp,n,m,if_false] at e
    split_ifs at e; exact (Option.some.inj e).symm
  have b : ¬ late (embed (.wk [4] (l 5) (.un .or₂ [1] (.ax [0,1] [1,1] 1)))) := by
    rintro ⟨-,L⟩
    obtain ⟨z,e⟩ := L.five
    simp only [embed,MPT.concl,axOp] at e
    split_ifs at e <;> cases e
  exact fun e => b (e ▸ a)

end PWS.LKStar.G12.Need.OrWeak
