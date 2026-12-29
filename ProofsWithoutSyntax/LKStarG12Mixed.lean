import ProofsWithoutSyntax.LKStarG12Statements

/-!
# c6 · D for every pair of ∨-rules

A one-sided ∨-rule is `or₂` over a weakening (O3). So each redex is a redex of the binary D whose
premise is weakened, and O2 removes the contraction copies that come from weakenings. The
composite of the readdressings is `kappa` on all addresses that occur (`kappa_split`).
-/

set_option linter.unusedSimpArgs false

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12

open Perm PWS.LKStar.Formula Weak Weak.Full

variable {t p q ρ : FPT} {x y z : Addr} {A B : Formula} {r : URule}

/-! ## Readdressing on the addresses that occur -/

lemma readdress_occ_wf {σ τ : Addr → Addr} (w : t.WF)
    (h : ∀ z, t.Occurs z → σ z = τ z) : t.readdress σ = t.readdress τ := by
  induction t with
  | ax x y n | ident x y A => simp [FPT.readdress,h x (.inl rfl),h y (.inr rfl)]
  | un r x t ih | wk x A t ih =>
    simp [FPT.readdress,h x (.inl rfl),ih w.1 fun z k => h z (.inr k)]
  | and x p q i j =>
    simp [FPT.readdress,h x (.inl rfl),i w.1 fun z k => h z (.inr (.inl k)),
      j w.2.1 fun z k => h z (.inr (.inr k))]
  | mix p q i j =>
    simp [FPT.readdress,i w.1 fun z k => h z (.inl k),j w.2.1 fun z k => h z (.inr k)]
  | star => rfl
  | mark x t ih => simp [FPT.readdress,h x (concl_occurs w.2),ih w.1 h]

lemma kappa_append (a b : Intro) (x u : Addr) {d c : ℕ} (hc : c = 2 ∨ c = 3) (hd : d = 0 ∨ d = 1) :
    kappa a b x (u ++ d::c::x) = u ++ (if a.uses d ∧ b.uses d then c::d::x else d::x) := by
  have h : ∃ u' d' c', (c' = 2 ∨ c' = 3) ∧ (d' = 0 ∨ d' = 1) ∧ u ++ d::c::x = u' ++ d'::c'::x :=
    ⟨u,d,c,hc,hd,rfl⟩
  have e := h.choose_spec.choose_spec.choose_spec.2.2
  have e' : u ++ [d,c] = h.choose ++ [h.choose_spec.choose,h.choose_spec.choose_spec.choose] :=
    List.append_cancel_right (bs:=x) (by simpa using e)
  obtain ⟨e1,e2⟩ := List.append_inj' e' rfl
  simp only [List.cons.injEq,and_true] at e2
  have k : ∀ u' d' c', u = u' → d = d' → c = c' →
      u' ++ (if a.uses d' ∧ b.uses d' then c'::d'::x else d'::x) =
        u ++ (if a.uses d ∧ b.uses d then c::d::x else d::x) := by
    rintro _ _ _ rfl rfl rfl; rfl
  unfold kappa
  rw [dite_eq_left h]
  exact k _ _ _ e1 e2.1 e2.2

lemma kappa_out (a b : Intro) (h : ¬ x <:+ z) : kappa a b x z = z := by
  unfold kappa
  rw [dite_eq_right]
  rintro ⟨u,d,c,-,-,rfl⟩
  exact h ⟨u ++ [d,c],by simp⟩

lemma drop_other {d e c c' : ℕ} (n : d ≠ e) (u : Addr) :
    dropCopy (e::x) c (u ++ c'::d::x) = u ++ c'::d::x := by
  have : ¬ c::e::x <:+ u ++ c'::d::x := by
    rintro ⟨v,k⟩
    have k' : v ++ [c,e] = u ++ [c',d] := List.append_cancel_right (bs:=x) (by simpa using k)
    have := (List.append_inj' k' rfl).2
    simp only [List.cons.injEq,and_true] at this
    exact n this.2.symm
  simp [dropCopy,this]

lemma drop_low {e c d : ℕ} : dropCopy (e::x) c (d::x) = d::x := by
  have : ¬ c::e::x <:+ d::x := fun k => by have := k.length_le; simp at this
  simp [dropCopy,this]

lemma drop_base {d e c : ℕ} (n : d ≠ e) (u : Addr) :
    dropCopy (e::x) c (u ++ d::x) = u ++ d::x := by
  rcases List.eq_nil_or_concat u with rfl|⟨v,c',rfl⟩
  · exact drop_low
  · simpa using drop_other (x:=x) (c:=c) (c':=c') n v

lemma drop_outside {e c : ℕ} (h : ¬ x <:+ z) : dropCopy (e::x) c z = z :=
  drop_out fun k => h (suffix_of_cons_suffix k)

/-! ## One-sided rules as binary rules -/

/-- The weakenings that make a rule binary. -/
def fill (A B : Formula) (x : Addr) (t : FPT) : Intro → FPT
  | .left => .wk (1::x) B t
  | .right => .wk (0::x) A t
  | .both => t

/-- A path from a well-formed proof. -/
def Go (p q : FPT) : Prop := FGood p → MarkedEq p q

namespace Go
lemma refl (p : FPT) : Go p p := fun _ => .refl _
lemma trans (e : Go p q) (d : Go q t) : Go p t := fun h => (e h).trans (d ((e h).good h))
lemma ctx (C : Full.Context) (e : Go p q) : Go (C.plug p) (C.plug q) :=
  fun h => (e (Context.good h)).ctx C
lemma rule (m : Rule p q) : Go p q := fun h => .one (.localRule m h)
lemma un (e : Go p q) : Go (.un r x p) (.un r x q) := e.ctx (.un r x .hole)
lemma wk (e : Go p q) : Go (.wk x A p) (.wk x A q) := e.ctx (.wk x A .hole)
end Go

lemma expand (i : Intro) :
    Go (.un (i.rule A B) x t) (.un .or₂ x (fill A B x t i)) := by
  intro h
  cases i with
  | both => exact .refl _
  | left =>
    have b := h.child_none h.un_seq 1
    simp [Intro.rule,FPT.concl,unOp,URule.digits] at b
    obtain ⟨A,k⟩ := Option.ne_none_iff_exists'.mp
      (URule.finput_ne_none h.1.2.1 (z:=0::x) (by simp [Intro.rule,URule.digits]))
    refine (MarkedEq.one (.localRule .o3b (h.build ⟨⟨h.un.1,b⟩,
      by simp [URule.fseq,FPT.concl,addRoot,k],by simp [FPT.concl,addRoot,h.1.2.2]⟩ ?_))).symm
    funext y
    by_cases e : y = 1::x
    · simp [Intro.rule,FPT.concl,e,b,unOp,URule.digits]
    simp [Intro.rule,FPT.concl,addRoot,URule.fseq,unOp,URule.digits,e,k]
  | right =>
    have b := h.child_none h.un_seq 0
    simp [Intro.rule,FPT.concl,unOp,URule.digits] at b
    obtain ⟨B,k⟩ := Option.ne_none_iff_exists'.mp
      (URule.finput_ne_none h.1.2.1 (z:=1::x) (by simp [Intro.rule,URule.digits]))
    refine (MarkedEq.one (.localRule .o3a (h.build ⟨⟨h.un.1,b⟩,
      by simp [URule.fseq,FPT.concl,addRoot,k],by simp [FPT.concl,addRoot,h.1.2.2]⟩ ?_))).symm
    funext y
    by_cases e : y = 0::x
    · simp [Intro.rule,FPT.concl,e,b,unOp,URule.digits]
    simp [Intro.rule,FPT.concl,addRoot,URule.fseq,unOp,URule.digits,e,k]

lemma lift_wk (b : y ∉ Inputs r x) (d : y ≠ x) :
    Go (.wk y A (.un r x t)) (.un r x (.wk y A t)) := by
  intro h
  have n := h.1.2
  simp only [FPT.concl,unOp_of_ne _ _ d b] at n
  have c := r.fseq_congr (x:=x) (Γ:=(FPT.wk y A t).concl) (Γ':=t.concl)
    (fun i m => by
      have : i::x ≠ y := fun k => b (mem_inputs.mpr ⟨_,m,k.symm⟩)
      simp [FPT.concl,addRoot,this])
  refine (MarkedEq.one (.localRule (.wun b) (h.build ⟨⟨h.wk.1.1,n⟩,by rw [c]; exact h.wk.1.2.1,
    by simp [FPT.concl,addRoot,d.symm,h.wk.1.2.2]⟩ ?_))).symm
  funext z
  simp only [FPT.concl] at c ⊢
  rw [c]
  by_cases k : z = y
  · subst z; rw [unOp_of_ne _ _ d b]; simp [addRoot]
  simp [addRoot,unOp,k]

lemma lift_fill (i : Intro) (x : Addr) : Go (fill A B (2::x) (.un .or₂ (3::x) t) i)
    (.un .or₂ (3::x) (fill A B (2::x) t i)) := by
  cases i with
  | both => exact .refl _
  | left | right => exact lift_wk (by simp [Inputs,URule.digits]) (by simp)

/-- The premise of D with both rules binary. -/
def full (a b : Intro) (A B : Formula) (x : Addr) (ρ : FPT) : FPT :=
  fill A B (2::x) (fill A B (3::x) ρ b) a

lemma to_full (a b : Intro) :
    Go (.un .ctr x (.un (a.rule A B) (2::x) (.un (b.rule A B) (3::x) ρ)))
      (.un .ctr x (.un .or₂ (2::x) (.un .or₂ (3::x) (full a b A B x ρ)))) :=
  (Go.un (((expand b).un).trans ((expand a).trans (Go.un (lift_fill a x)))))

/-! ## The addresses that occur -/

lemma fill_good {i : Intro} (h : FGood (fill A B x t i)) : FGood t := by
  cases i
  · exact h.wk
  · exact h.wk
  · exact h

lemma fill_live {i : Intro} (h : FGood (fill A B x t i)) (k : t.concl z ≠ none) :
    (fill A B x t i).concl z ≠ none ∧ (i = .left → z ≠ 1::x) ∧ (i = .right → z ≠ 0::x) := by
  cases i with
  | both => exact ⟨k,nofun,nofun⟩
  | left =>
    have n : z ≠ 1::x := by rintro rfl; exact k h.1.2
    exact ⟨by simpa [fill,FPT.concl,addRoot,n] using k,fun _ => n,nofun⟩
  | right =>
    have n : z ≠ 0::x := by rintro rfl; exact k h.1.2
    exact ⟨by simpa [fill,FPT.concl,addRoot,n] using k,nofun,fun _ => n⟩

lemma occurs_split {a b : Intro}
    (h : FGood (.un .ctr x (.un .or₂ (2::x) (.un .or₂ (3::x) (full a b A B x ρ)))))
    (k : ρ.Occurs z) : (∃ u d c, z = u ++ d::c::x ∧ (d = 0 ∨ d = 1) ∧
      (c = 2 ∧ a.uses d ∨ c = 3 ∧ b.uses d)) ∨ ¬ x <:+ z := by
  obtain ⟨A',B',D⟩ := h.dRedex
  have g := D.good
  have g' := fill_good g
  obtain ⟨y,ky,yz⟩ := FPT.exists_root (fill_good g').1 k
  obtain ⟨k1,l1,r1⟩ := fill_live g' ky
  obtain ⟨k2,l2,r2⟩ := fill_live g k1
  by_cases s : x <:+ z
  · left
    have xy : x <:+ y := (List.suffix_or_suffix_of_suffix s yz).resolve_right (D.above y k2)
    obtain ⟨u,rfl⟩ := yz
    by_cases e1 : y = 0::2::x
    · subst e1
      exact ⟨u,0,2,rfl,.inl rfl,.inl ⟨rfl,by cases a <;> simp_all [Intro.uses]⟩⟩
    by_cases e2 : y = 1::2::x
    · subst e2
      exact ⟨u,1,2,rfl,.inr rfl,.inl ⟨rfl,by cases a <;> simp_all [Intro.uses]⟩⟩
    by_cases e3 : y = 0::3::x
    · subst e3
      exact ⟨u,0,3,rfl,.inl rfl,.inr ⟨rfl,by cases b <;> simp_all [Intro.uses]⟩⟩
    by_cases e4 : y = 1::3::x
    · subst e4
      exact ⟨u,1,3,rfl,.inr rfl,.inr ⟨rfl,by cases b <;> simp_all [Intro.uses]⟩⟩
    exact (k2 (D.cone y xy e1 e2 e3 e4)).elim
  · exact .inr s

/-- Equality with κ can be checked on the four stems. -/
lemma to_kappa {a b : Intro} (σ : Addr → Addr)
    (h : FGood (.un .ctr x (.un .or₂ (2::x) (.un .or₂ (3::x) (full a b A B x ρ)))))
    (o : ∀ z, ¬ x <:+ z → σ z = z)
    (k : ∀ u d c, (d = 0 ∨ d = 1) → (c = 2 ∧ a.uses d ∨ c = 3 ∧ b.uses d) →
      σ (u ++ d::c::x) = u ++ (if a.uses d ∧ b.uses d then c::d::x else d::x)) :
    ρ.readdress σ = ρ.readdress (kappa a b x) := by
  refine readdress_occ_wf (fill_good (fill_good h.un.un.un)).1 fun z m => ?_
  rcases occurs_split h m with ⟨u,d,c,rfl,hd,hc⟩|n
  · rw [k u d c hd hc,kappa_append a b x u (hc.imp And.left And.left) hd]
  · rw [o z n,kappa_out a b n]

lemma dMap_stem (u : Addr) {d c : ℕ} (hd : d = 0 ∨ d = 1) (hc : c = 2 ∨ c = 3) :
    dMap x (u ++ d::c::x) = u ++ c::d::x := by
  refine dMap_swap x u d c ?_
  rcases hd with rfl|rfl <;> rcases hc with rfl|rfl <;> rfl

/-! ## Removing the copies of weakenings -/

/-- O2 at the copy d; the copy c survives. -/
lemma o2 {d c : ℕ} (b : Copies d c) :
    Go (.un .ctr y (.wk (d::y) A t)) (t.readdress (dropCopy y c)) := .rule (.o2 b)

lemma past {c : ℕ} : Go (.un .ctr (1::x) (.wk (c::0::x) A t))
    (.wk (c::0::x) A (.un .ctr (1::x) t)) :=
  .rule (.wun (by simp [Inputs,URule.digits]))

lemma collapse (a b : Intro)
    (h : FGood (.un .ctr x (.un .or₂ (2::x) (.un .or₂ (3::x) (full a b A B x ρ))))) :
    Go (.un .or₂ x (.un .ctr (0::x) (.un .ctr (1::x) ((full a b A B x ρ).readdress (dMap x)))))
      (.un ((a.join b).rule A B) x
        (merge a b 0 x (merge a b 1 x (ρ.readdress (kappa a b x))))) := by
  have s (d c : ℕ) (hd : d = 0 ∨ d = 1) (hc : c = 2 ∨ c = 3) :
      dMap x (d::c::x) = c::d::x := dMap_stem [] hd hc
  have s02 := s 0 2 (by simp) (by simp)
  have s12 := s 1 2 (by simp) (by simp)
  have s03 := s 0 3 (by simp) (by simp)
  have s13 := s 1 3 (by simp) (by simp)
  have c23 : Copies 2 3 := .inl ⟨rfl,rfl⟩
  have c32 : Copies 3 2 := .inr ⟨rfl,rfl⟩
  have out {e c : ℕ} {z : Addr} (n : ¬ x <:+ z) : dropCopy (e::x) c z = z := drop_outside n
  have hit {e c : ℕ} : dropCopy (e::x) c (c::e::x) = e::x := drop_append (e::x) c []
  have miss {e d c c' : ℕ} (n : d ≠ e) : dropCopy (e::x) c (c'::d::x) = c'::d::x :=
    drop_other n []
  have stem {u : Addr} {d c : ℕ} := dMap_stem (x:=x) u (d:=d) (c:=c)
  cases a <;> cases b <;>
    simp only [full,fill,FPT.readdress,s02,s12,s03,s13,merge,Intro.uses,Intro.join,Intro.rule] <;>
    norm_num
  · -- left, left
    rw [← to_kappa (dropCopy (1::x) 3 ∘ dMap x) h (fun z n => by simp [dMap_out n,out n])
      (by
        rintro u d c (rfl|rfl) (⟨rfl,k⟩|⟨rfl,k⟩) <;>
          simp_all [Intro.uses,drop_append,drop_other,drop_base]),← readdress_comp]
    refine (Go.un (Go.un (o2 c23))).trans ?_
    simp only [FPT.readdress,hit]
    exact (Go.un (.rule (.wun (by simp [Inputs,URule.digits])))).trans (.rule .o3b)
  · -- left, right
    rw [← to_kappa (dropCopy (0::x) 2 ∘ dropCopy (1::x) 3 ∘ dMap x) h
      (fun z n => by simp [dMap_out n,out n]) (by
        rintro u d c (rfl|rfl) (⟨rfl,k⟩|⟨rfl,k⟩) <;>
          simp_all [Intro.uses,drop_append,drop_other,drop_base]),← readdress_comp,← readdress_comp]
    refine (Go.un (Go.un (o2 c23))).trans ?_
    simp only [FPT.readdress,miss (show 0 ≠ 1 by decide)]
    exact Go.un (o2 c32)
  · -- left, both
    rw [← to_kappa (dropCopy (1::x) 3 ∘ dMap x) h (fun z n => by simp [dMap_out n,out n])
      (by
        rintro u d c (rfl|rfl) (⟨rfl,k⟩|⟨rfl,k⟩) <;>
          simp_all [Intro.uses,drop_append,drop_other,drop_base]),← readdress_comp]
    exact Go.un (Go.un (o2 c23))
  · -- right, left
    rw [← to_kappa (dropCopy (0::x) 3 ∘ dropCopy (1::x) 2 ∘ dMap x) h
      (fun z n => by simp [dMap_out n,out n]) (by
        rintro u d c (rfl|rfl) (⟨rfl,k⟩|⟨rfl,k⟩) <;>
          simp_all [Intro.uses,drop_append,drop_other,drop_base]),← readdress_comp,← readdress_comp]
    refine (Go.un (Go.un (past.trans (Go.wk (o2 c32))))).trans ?_
    exact Go.un (o2 c23)
  · -- right, right
    rw [← to_kappa (dropCopy (0::x) 3 ∘ dMap x) h (fun z n => by simp [dMap_out n,out n])
      (by
        rintro u d c (rfl|rfl) (⟨rfl,k⟩|⟨rfl,k⟩) <;>
          simp_all [Intro.uses,drop_append,drop_other,drop_base]),← readdress_comp]
    refine (Go.un ((Go.un (past.trans (Go.wk past))).trans (o2 c23))).trans ?_
    simp only [FPT.readdress,hit,drop_low]
    exact .rule .o3a
  · -- right, both
    rw [← to_kappa (dropCopy (0::x) 3 ∘ dMap x) h (fun z n => by simp [dMap_out n,out n])
      (by
        rintro u d c (rfl|rfl) (⟨rfl,k⟩|⟨rfl,k⟩) <;>
          simp_all [Intro.uses,drop_append,drop_other,drop_base]),← readdress_comp]
    refine (Go.un ((Go.un past).trans (o2 c23))).trans ?_
    simp only [FPT.readdress,drop_low]
    exact .refl _
  · -- both, left
    rw [← to_kappa (dropCopy (1::x) 2 ∘ dMap x) h (fun z n => by simp [dMap_out n,out n])
      (by
        rintro u d c (rfl|rfl) (⟨rfl,k⟩|⟨rfl,k⟩) <;>
          simp_all [Intro.uses,drop_append,drop_other,drop_base]),← readdress_comp]
    exact Go.un (Go.un (o2 c32))
  · -- both, right
    rw [← to_kappa (dropCopy (0::x) 2 ∘ dMap x) h (fun z n => by simp [dMap_out n,out n])
      (by
        rintro u d c (rfl|rfl) (⟨rfl,k⟩|⟨rfl,k⟩) <;>
          simp_all [Intro.uses,drop_append,drop_other,drop_base]),← readdress_comp]
    refine (Go.un ((Go.un past).trans (o2 c32))).trans ?_
    simp only [FPT.readdress,drop_low]
    exact .refl _
  · -- both, both
    rw [← to_kappa (dMap x) h (fun z n => dMap_out n) (by
        rintro u d c (rfl|rfl) (⟨rfl,k⟩|⟨rfl,k⟩) <;>
          simp_all [Intro.uses,drop_append,drop_other,drop_base])]
    exact .refl _

/-- c6. -/
theorem c6 (a b : Intro) : Qc6 a b := by
  intro A B x ρ C h
  refine MarkedEq.ctx C ?_
  have e := to_full a b h
  have g := e.good h
  exact e.trans ((Go.trans (.rule .d) (collapse a b g)) g)

end PWS.LKStar.G12
