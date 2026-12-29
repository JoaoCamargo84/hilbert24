import ProofsWithoutSyntax.LKStarG12Tower

/-!
# H1 · Tokens over a set of leaves

`G12.c8` follows an occurrence of Z_k that has a token over every leaf. Lemma N1 of G5_LOCAL §5 is about
the number of tokens. So the lemmas are proved here for any set Λ of leaves: `Holds Λ F t` says that F is
a root of t with tokens over the leaves in Λ.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G13.N1

open PWS.LKStar.Formula Perm Weak Weak.Full
open PWS.LKStar.Graph
open G12.TheoremN

variable {t p q P Q a b : FPT} {x y z : Addr} {A B F G : Formula} {r : URule} {c l : Path}
  {n m k s i j : ℕ} {Λ : Set Path}

/-- All leaves in Λ, seen from the path c of the root z, carry tokens. -/
def On (Λ : Set Path) (t : FPT) (z : Addr) (c : Path) : Prop := ∀ l ∈ Λ, Tok t z (c ++ l)

/-- F is a root with tokens over the leaves in Λ. -/
def Holds (Λ : Set Path) (F : Formula) (t : FPT) : Prop := ∃ z, t.concl z = some F ∧ On Λ t z []

/-- F lies at depth at most n in a root, with tokens over the leaves in Λ. -/
def Deep (Λ : Set Path) (t : FPT) (F : Formula) (n : ℕ) : Prop :=
  ∃ z A c, t.concl z = some A ∧ A.sub c = some F ∧ c.length ≤ n ∧ On Λ t z c

lemma on_ne (ne : Λ.Nonempty) (h : On Λ t z c) : ∃ l, Tok t z (c ++ l) :=
  let ⟨l,hl⟩ := ne; ⟨l,h l hl⟩

lemma Deep.mono {m : ℕ} (h : Deep Λ t F n) (k : n ≤ m) : Deep Λ t F m := by
  obtain ⟨z,A,c,hz,hs,hl,hc⟩ := h; exact ⟨z,A,c,hz,hs,hl.trans k,hc⟩

lemma depth_root (h : Holds Λ F t) (n : ℕ) : Deep Λ t F n := by
  obtain ⟨z,hz,hc⟩ := h; exact ⟨z,F,[],hz,Formula.sub_nil F,Nat.zero_le _,hc⟩

lemma depth_un (h : FGood (.un r x t)) (d : Deep Λ t F n) : Deep Λ (.un r x t) F (n+1) := by
  have hw := h.1
  obtain ⟨z,A,c,hz,hs,hl,hc⟩ := d
  have hx : (FPT.un r x t).concl x = r.fseq x t.concl := by simp [FPT.concl,unOp]
  by_cases hi : z ∈ Inputs r x
  · obtain ⟨d,hd,rfl⟩ := mem_inputs.mp hi
    cases r with
    | or₀ B =>
      simp only [URule.digits,List.mem_singleton] at hd; subst hd
      exact ⟨x,.disj A B,false::c,by simp [hx,URule.fseq,hz],hs,by simp; omega,
        fun l hl => tok_or₀.mpr ⟨_,rfl,hc l hl⟩⟩
    | or₁ A₁ =>
      simp only [URule.digits,List.mem_singleton] at hd; subst hd
      exact ⟨x,.disj A₁ A,true::c,by simp [hx,URule.fseq,hz],hs,by simp; omega,
        fun l hl => tok_or₁.mpr ⟨_,rfl,hc l hl⟩⟩
    | or₂ =>
      obtain ⟨A₀,a₀⟩ := Option.ne_none_iff_exists'.mp
        (URule.finput_ne_none hw.2.1 (mem_inputs.mpr ⟨0,by simp [URule.digits],rfl⟩))
      obtain ⟨B₀,b₁⟩ := Option.ne_none_iff_exists'.mp
        (URule.finput_ne_none hw.2.1 (mem_inputs.mpr ⟨1,by simp [URule.digits],rfl⟩))
      have e : (FPT.un .or₂ x t).concl x = some (.disj A₀ B₀) := by simp [hx,URule.fseq,a₀,b₁]
      simp only [URule.digits,List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with rfl|rfl
      · rw [a₀] at hz; cases hz
        exact ⟨x,_,false::c,e,hs,by simp; omega,fun l hl => (tok_or₂ hw).mpr (.inl ⟨_,rfl,hc l hl⟩)⟩
      · rw [b₁] at hz; cases hz
        exact ⟨x,_,true::c,e,hs,by simp; omega,fun l hl => (tok_or₂ hw).mpr (.inr ⟨_,rfl,hc l hl⟩)⟩
    | ctr =>
      obtain ⟨A₀,a₂,a₃⟩ := fctr_seq_ne_none hw.2.1
      have e : (FPT.un .ctr x t).concl x = some A₀ := by rw [hx]; exact fctr_seq_eq a₂ a₃
      simp only [URule.digits,List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with rfl|rfl
      · rw [a₂] at hz; cases hz
        exact ⟨x,_,c,e,hs,by omega,fun l hl => (tok_ctr h).mpr (.inl (hc l hl))⟩
      · rw [a₃] at hz; cases hz
        exact ⟨x,_,c,e,hs,by omega,fun l hl => (tok_ctr h).mpr (.inr (hc l hl))⟩
  · have zx : z ≠ x := by rintro rfl; rw [hw.2.2] at hz; cases hz
    exact ⟨z,A,c,by simp only [FPT.concl]; rw [unOp_of_ne _ _ zx hi,hz],hs,by omega,
      fun l hl => (tok_un_other zx hi).mpr (hc l hl)⟩

lemma depth_wk (hw : (FPT.wk x B t).WF) (d : Deep Λ t F n) : Deep Λ (.wk x B t) F n := by
  obtain ⟨z,A,c,hz,hs,hl,hc⟩ := d
  have zx : z ≠ x := by rintro rfl; rw [hw.2] at hz; cases hz
  exact ⟨z,A,c,by simp [FPT.concl,addRoot,zx,hz],hs,hl,fun l hl => (tok_wk zx).mpr (hc l hl)⟩

lemma depth_andL (hw : (FPT.and x P Q).WF) (d : Deep Λ P F n) : Deep Λ (.and x P Q) F (n+1) := by
  obtain ⟨z,A,c,hz,hs,hl,hc⟩ := d
  by_cases e : z = 0::x
  · subst e
    obtain ⟨B₀,hB⟩ := Option.ne_none_iff_exists'.mp hw.2.2.2.1
    exact ⟨x,.conj A B₀,false::c,by simp [FPT.concl,andSeq,andV,hz,hB],hs,by simp; omega,
      fun l hl => tok_and₀ hw (hc l hl)⟩
  have pz : P.concl z ≠ none := by rw [hz]; simp
  exact ⟨z,A,c,by rw [concl_andL hw pz e,hz],hs,by omega,fun l hl => (tok_andL hw pz e).mpr (hc l hl)⟩

lemma depth_andR (hw : (FPT.and x P Q).WF) (d : Deep Λ Q F n) : Deep Λ (.and x P Q) F (n+1) := by
  obtain ⟨z,A,c,hz,hs,hl,hc⟩ := d
  by_cases e : z = 1::x
  · subst e
    obtain ⟨A₀,hA⟩ := Option.ne_none_iff_exists'.mp hw.2.2.1
    exact ⟨x,.conj A₀ A,true::c,by simp [FPT.concl,andSeq,andV,hz,hA],hs,by simp; omega,
      fun l hl => tok_and₁ hw (hc l hl)⟩
  have qz : Q.concl z ≠ none := by rw [hz]; simp
  exact ⟨z,A,c,by rw [concl_andR hw qz e,hz],hs,by omega,fun l hl => (tok_andR hw qz e).mpr (hc l hl)⟩

lemma depth_mixL (hw : (FPT.mix P Q).WF) (d : Deep Λ P F n) : Deep Λ (.mix P Q) F n := by
  obtain ⟨z,A,c,hz,hs,hl,hc⟩ := d
  have pz : P.concl z ≠ none := by rw [hz]; simp
  exact ⟨z,A,c,by rw [concl_mixL pz,hz],hs,hl,fun l hl => (tok_mixL hw pz).mpr (hc l hl)⟩

lemma depth_mixR (hw : (FPT.mix P Q).WF) (d : Deep Λ Q F n) : Deep Λ (.mix P Q) F n := by
  obtain ⟨z,A,c,hz,hs,hl,hc⟩ := d
  have qz : Q.concl z ≠ none := by rw [hz]; simp
  exact ⟨z,A,c,by rw [concl_mixR hw qz,hz],hs,hl,fun l hl => (tok_mixR hw qz).mpr (hc l hl)⟩

/-- A covered root in a frame lies in a hole or at a bounded depth of the conclusion. -/
theorem frame_cov (L : OT) (θ : ℕ → FPT) (hw : FGood (L.fill θ)) (hc : Inside (Holds Λ F) (L.fill θ)) :
    (∃ h ∈ L.holes, Inside (Holds Λ F) (OT.read θ h)) ∨ Deep Λ (L.fill θ) F L.rules := by
  induction L with
  | hole i f => exact .inl ⟨(i,f),List.mem_singleton_self _,hc⟩
  | ax => exact .inr (depth_root (inside_ax hc) _)
  | ident => exact .inr (depth_root (inside_ident hc) _)
  | star => exact .inr (depth_root (inside_star hc) _)
  | un r x L ih =>
    rcases inside_un hc with h|h
    · exact .inr (depth_root h _)
    · rcases ih hw.un h with h|d
      · exact .inl h
      · exact .inr (depth_un hw d)
  | wk x A L ih =>
    rcases inside_wk hc with h|h
    · exact .inr (depth_root h _)
    · rcases ih hw.wk h with h|d
      · exact .inl h
      · exact .inr ((depth_wk hw.1 d).mono (by simp [OT.rules]))
  | and x L₁ L₂ i₁ i₂ =>
    rcases inside_and hc with h|h|h
    · exact .inr (depth_root h _)
    · rcases i₁ hw.and.1 h with ⟨hl,m,k⟩|d
      · exact .inl ⟨hl,List.mem_append_left _ m,k⟩
      · exact .inr ((depth_andL hw.1 d).mono (by simp only [OT.rules]; omega))
    · rcases i₂ hw.and.2 h with ⟨hl,m,k⟩|d
      · exact .inl ⟨hl,List.mem_append_right _ m,k⟩
      · exact .inr ((depth_andR hw.1 d).mono (by simp only [OT.rules]; omega))
  | mix L₁ L₂ i₁ i₂ =>
    rcases inside_mix hc with h|h|h
    · exact .inr (depth_root h _)
    · rcases i₁ hw.mix.1 h with ⟨hl,m,k⟩|d
      · exact .inl ⟨hl,List.mem_append_left _ m,k⟩
      · exact .inr ((depth_mixL hw.1 d).mono (by simp only [OT.rules]; omega))
    · rcases i₂ hw.mix.2 h with ⟨hl,m,k⟩|d
      · exact .inl ⟨hl,List.mem_append_right _ m,k⟩
      · exact .inr ((depth_mixR hw.1 d).mono (by simp only [OT.rules]; omega))

/-! ## Transport -/

lemma holds_readdress {σ : Addr → Addr} {C : Set Addr} (U : Uni σ C)
    (ht : ∀ z, t.Occurs z → z ∈ C) : Holds Λ F (t.readdress σ) ↔ Holds Λ F t := by
  have k {z} (hz : z ∈ C) : On Λ (t.readdress σ) (σ z) [] ↔ On Λ t z [] :=
    forall₂_congr fun l _ => by
      rw [tok_iff 0 false,tok_iff 0 false]; exact hasClq_readdress U ht hz
  constructor
  · rintro ⟨w,e,h⟩
    obtain ⟨z,hz,rfl⟩ := U.concl_image t ht (w := w) (by rw [e]; simp)
    have hc := ht z (concl_occurs hz)
    exact ⟨z,by rwa [U.concl t ht hc] at e,(k hc).mp h⟩
  · rintro ⟨z,e,h⟩
    have hc := ht z (concl_occurs (by rw [e]; simp))
    exact ⟨σ z,by rw [U.concl t ht hc,e],(k hc).mpr h⟩

theorem inside_transport {θ : FPT} {f : Addr → Addr} (h : FGood θ) (k : TMap θ.concl f) :
    Inside (Holds Λ F) (transport f θ) ↔ Inside (Holds Λ F) θ := by
  have U := uni_stem h.2 k
  have o : ∀ z, θ.Occurs z → z ∈ cone θ.concl := fun _ o => occurs_cone h.1 o
  constructor
  · rintro ⟨D',u,e,hu⟩
    obtain ⟨D,p,rfl,rfl⟩ := readdress_plug_inv _ D' e
    exact ⟨D,p,rfl,(holds_readdress U fun z m => o z (occurs_plug D m)).mp hu⟩
  · rintro ⟨D,p,e₁,hp⟩
    obtain ⟨D',e⟩ := readdress_plug (stem θ.concl f) D p
    subst e₁
    exact ⟨D',_,e,(holds_readdress U fun z m => o z (occurs_plug D m)).mpr hp⟩

/-- A covered root crosses a context if this holds at the hole. -/
theorem inside_plug (hF : PosDisj F) (C : Full.Context) (ha : FGood (C.plug a)) (hb : FGood (C.plug b))
    (e : a.concl = b.concl) (T : Loose a b) (h : Inside (Holds Λ F) a → Inside (Holds Λ F) b) :
    Inside (Holds Λ F) (C.plug a) → Inside (Holds Λ F) (C.plug b) := by
  have top (C : Full.Context) (ha : FGood (C.plug a)) (hb : FGood (C.plug b)) :
      Holds Λ F (C.plug a) → Holds Λ F (C.plug b) := fun ⟨z,hz,k⟩ =>
    ⟨z,plug_concl C e ▸ hz,fun l hl => loose_plug C ha hb e T z F _ hz hF (k l hl)⟩
  induction C with
  | hole => exact h
  | wk x A C ih =>
    intro k
    rcases inside_wk k with k|k
    · exact .root (top (.wk x A C) ha hb k)
    · exact (ih ha.wk hb.wk k).plug (.wk x A .hole)
  | mark x C ih =>
    intro k
    rcases inside_mark k with k|k
    · exact .root (top (.mark x C) ha hb k)
    · exact (ih ha.mark hb.mark k).plug (.mark x .hole)
  | un r x C ih =>
    intro k
    rcases inside_un k with k|k
    · exact .root (top (.un r x C) ha hb k)
    · exact (ih ha.un hb.un k).plug (.un r x .hole)
  | andL x C q ih =>
    intro k
    rcases inside_and k with k|k|k
    · exact .root (top (.andL x C q) ha hb k)
    · exact (ih ha.and.1 hb.and.1 k).plug (.andL x .hole q)
    · exact k.plug (.andR x (C.plug b) .hole)
  | andR x p C ih =>
    intro k
    rcases inside_and k with k|k|k
    · exact .root (top (.andR x p C) ha hb k)
    · exact k.plug (.andL x .hole (C.plug b))
    · exact (ih ha.and.2 hb.and.2 k).plug (.andR x p .hole)
  | mixL C q ih =>
    intro k
    rcases inside_mix k with k|k|k
    · exact .root (top (.mixL C q) ha hb k)
    · exact (ih ha.mix.1 hb.mix.1 k).plug (.mixL .hole q)
    · exact k.plug (.mixR (C.plug b) .hole)
  | mixR p C ih =>
    intro k
    rcases inside_mix k with k|k|k
    · exact .root (top (.mixR p C) ha hb k)
    · exact k.plug (.mixL .hole (C.plug b))
    · exact (ih ha.mix.2 hb.mix.2 k).plug (.mixR p .hole)

/-! ## The origin of the tokens -/

theorem origin {M : ℕ} (ne : Λ.Nonempty) (h : FGood t) (T : Tame t) (e : m + i = M)
    (hz : t.concl z = some (zed m (k+i))) (hc : On Λ t z (List.replicate i true)) :
    Inside (Holds Λ (zed M k)) t := by
  induction t generalizing z m i with
  | ident => exact T.elim
  | star => cases hz
  | ax x y n =>
    cases i with
    | zero => cases e; exact .root ⟨z,hz,hc⟩
    | succ i =>
      have hz : (FPT.ax x y n).concl z = some (.disj (lit (atomB m) false) (zed (m+1) (k+i))) := hz
      simp only [FPT.concl,axOp] at hz
      split_ifs at hz <;> cases hz
  | mark x t ih => exact (ih h.mark T e hz hc).plug (.mark x .hole)
  | wk x A t ih =>
    by_cases zx : z = x
    · subst zx; obtain ⟨l,h⟩ := on_ne ne hc; exact (not_tok_wk h).elim
    have j : t.concl z = some (zed m (k+i)) := by simpa [FPT.concl,addRoot,zx] using hz
    exact (ih h.wk T e j fun l hl => (tok_wk zx).mp (hc l hl)).plug (.wk x A .hole)
  | un r x t ih =>
    by_cases zx : z = x
    · subst zx
      cases i with
      | zero => cases e; exact .root ⟨z,hz,hc⟩
      | succ i =>
      have hz : (FPT.un r z t).concl z = some (.disj (lit (atomB m) false) (zed (m+1) (k+i))) := hz
      have hz : r.fseq z t.concl = some (.disj (lit (atomB m) false) (zed (m+1) (k+i))) := by
        simpa [FPT.concl,unOp] using hz
      have step (j : t.concl (1::z) = some (zed (m+1) (k+i)))
          (f : ∀ l, l ∈ Λ → Tok t (1::z) (List.replicate i true ++ l)) :
          Inside (Holds Λ (zed M k)) t := ih h.un T.1 (by omega) j f
      cases r with
      | or₀ B =>
        obtain ⟨l,h⟩ := on_ne ne hc
        obtain ⟨d,e,-⟩ := tok_or₀.mp h
        cases e
      | or₁ A =>
        obtain ⟨B,j,f⟩ := Option.map_eq_some_iff.mp hz
        cases f
        refine (step j fun l hl => ?_).plug (.un (.or₁ _) z .hole)
        obtain ⟨d,e,h⟩ := tok_or₁.mp (hc l hl)
        cases e; exact h
      | or₂ =>
        simp only [URule.fseq] at hz
        split at hz
        next A B k k' =>
          cases hz
          refine (step k' fun l hl => ?_).plug (.un .or₂ z .hole)
          rcases (tok_or₂ h.1).mp (hc l hl) with ⟨d,e,h⟩|⟨d,e,h⟩
          · cases e
          · cases e; exact h
        · cases hz
      | ctr =>
        obtain ⟨A,k₁,k₂⟩ := fctr_seq_ne_none h.1.2.1
        rw [fctr_seq_eq k₁ k₂] at hz
        cases hz
        cases T.2 rfl _ k₁
    by_cases j : z ∈ Inputs r x
    · simp [FPT.concl,unOp,zx,j] at hz
    · have w : t.concl z = some (zed m (k+i)) := by simpa [FPT.concl,unOp,zx,j] using hz
      exact (ih h.un T.1 e w fun l hl => (tok_un_other zx j).mp (hc l hl)).plug (.un r x .hole)
  | and x p q ip iq =>
    by_cases zx : z = x
    · subst zx
      cases i with
      | zero => cases e; exact .root ⟨z,hz,hc⟩
      | succ i =>
      have hz : (FPT.and z p q).concl z = some (.disj (lit (atomB m) false) (zed (m+1) (k+i))) := hz
      obtain ⟨F₀,a₀⟩ := Option.ne_none_iff_exists'.mp h.1.2.2.1
      obtain ⟨F₁,a₁⟩ := Option.ne_none_iff_exists'.mp h.1.2.2.2.1
      simp [FPT.concl,andSeq,andV,a₀,a₁] at hz
    by_cases e0 : z = 0::x
    · subst e0; simp [FPT.concl,andOp] at hz
    by_cases e1 : z = 1::x
    · subst e1; simp [FPT.concl,andOp] at hz
    by_cases pz : p.concl z = none
    · have qz : q.concl z ≠ none := by intro n; simp [FPT.concl,andOp,zx,e0,e1,pz,n] at hz
      have w : q.concl z = some (zed m (k+i)) := by rw [← concl_andR h.1 qz e1]; exact hz
      exact (iq h.and.2 T.2 e w fun l hl => (tok_andR h.1 qz e1).mp (hc l hl)).plug (.andR x p .hole)
    · have w : p.concl z = some (zed m (k+i)) := by rw [← concl_andL h.1 pz e0]; exact hz
      exact (ip h.and.1 T.1 e w fun l hl => (tok_andL h.1 pz e0).mp (hc l hl)).plug (.andL x .hole q)
  | mix p q ip iq =>
    by_cases pz : p.concl z = none
    · have qz : q.concl z ≠ none := by intro n; simp [FPT.concl,mixOp,pz,n] at hz
      have w : q.concl z = some (zed m (k+i)) := by rw [← concl_mixR h.1 qz]; exact hz
      exact (iq h.mix.2 T.2 e w fun l hl => (tok_mixR h.1 qz).mp (hc l hl)).plug (.mixR p .hole)
    · have w : p.concl z = some (zed m (k+i)) := by rw [← concl_mixL pz]; exact hz
      exact (ip h.mix.1 T.1 e w fun l hl => (tok_mixL h.1 pz).mp (hc l hl)).plug (.mixL .hole q)

end PWS.LKStar.G13.N1
