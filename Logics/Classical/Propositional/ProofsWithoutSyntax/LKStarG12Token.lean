import ProofsWithoutSyntax.LKStarG12Tame
import ProofsWithoutSyntax.LKStarN2Context
import ProofsWithoutSyntax.LKStarHughesSingle

/-!
# c8 · Tokens over the leaves of a formula

`Tok t z c`: some token of the drawing lies over the leaf c of the root z. `Cov t z F c`: all
leaves of F, which is at the path c, have a token. The lemmas pass these through one rule,
through a context, and through an isomorphism of combinatorial proofs.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Full

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Graph

variable {t p q P Q a b : FPT} {x y z : Addr} {A B F G : Formula} {r : URule} {c l : Path} {n : ℕ}

def Tok (t : FPT) (z : Addr) (c : Path) : Prop :=
  ∃ g u, lax t _root_.id z = some g ∧ (u,c) ∈ g.vertices

/-- A token is a full clique over a literal. -/
lemma hasClq_lit {ι : Type} {f : t.Wire → ι} {m : ℕ} {s : Bool} : HasClq t f z (.lit m s) c ↔
    ∃ g u, lax t f z = some g ∧ (u,c) ∈ g.vertices := by
  constructor
  · rintro ⟨g,K,e,k⟩
    obtain ⟨u,-,m⟩ := k.1 [] trivial
    exact ⟨g,u,e,by simpa using m⟩
  · rintro ⟨g,u,e,m⟩
    refine ⟨g,{u},e,fun l hl => ⟨u,rfl,?_⟩,?_,?_⟩
    · cases l with
      | nil => simpa using m
      | cons => exact hl.elim
    · rintro _ rfl; exact ⟨[],trivial,by simpa using m⟩
    · rintro _ rfl _ rfl h; exact (h rfl).elim

lemma tok_iff (m : ℕ) (s : Bool) : Tok t z c ↔ HasClq t _root_.id z (.lit m s) c := hasClq_lit.symm

lemma tok_un_other (n : z ≠ x) (i : z ∉ Inputs r x) : Tok (.un r x t) z c ↔ Tok t z c := by
  rw [tok_iff 0 false,tok_iff 0 false]; exact hasClq_un_other n i

lemma fork_nil {ι : Type} {b : Bool} {g h : Graph ι} {u : Token ι} : (u,[]) ∉ (fork b g h).vertices := by
  simp [fork]

lemma not_empty {ι : Type} {u : Token ι} : (u,c) ∉ (Graph.empty : Graph ι).vertices := by
  simp [Graph.empty]

lemma lax_or₂ {ι : Type} {f : t.Wire → ι} {g₀ g₁ : Graph ι} (h₀ : lax t f (0::x) = some g₀)
    (h₁ : lax t f (1::x) = some g₁) : lax (.un .or₂ x t) f x = some (fork false g₀ g₁) := by
  simp [lax,unOp,URule.graph,h₀,h₁]

lemma tok_or₀ : Tok (.un (.or₀ B) x t) x c ↔ ∃ d, c = false::d ∧ Tok t (0::x) d := by
  constructor
  · rintro ⟨g,u,e,m⟩
    simp only [lax,unOp,URule.graph,ite_true] at e
    replace e : Option.map (fun g₁ : Graph t.Wire => fork false g₁ Graph.empty) (lax t _root_.id (0::x)) =
      some g := e
    cases h : lax t _root_.id (0::x) with
    | none => rw [h] at e; cases e
    | some g₀ =>
      rw [h] at e
      cases e
      match c with
      | [] => exact (fork_nil m).elim
      | false::d => exact ⟨d,rfl,g₀,u,h,Hughes.fork_low.mp m⟩
      | true::d => exact (not_empty (Hughes.fork_high.mp m)).elim
  · rintro ⟨d,rfl,h⟩
    rw [tok_iff 0 false] at h ⊢; exact hasClq_or₀ h

lemma tok_or₁ : Tok (.un (.or₁ A) x t) x c ↔ ∃ d, c = true::d ∧ Tok t (1::x) d := by
  constructor
  · rintro ⟨g,u,e,m⟩
    simp only [lax,unOp,URule.graph,ite_true] at e
    replace e : Option.map (fun g₁ : Graph t.Wire => fork false Graph.empty g₁) (lax t _root_.id (1::x)) =
      some g := e
    cases h : lax t _root_.id (1::x) with
    | none => rw [h] at e; cases e
    | some g₀ =>
      rw [h] at e
      cases e
      match c with
      | [] => exact (fork_nil m).elim
      | false::d => exact (not_empty (Hughes.fork_low.mp m)).elim
      | true::d => exact ⟨d,rfl,g₀,u,h,Hughes.fork_high.mp m⟩
  · rintro ⟨d,rfl,h⟩
    rw [tok_iff 0 false] at h ⊢; exact hasClq_or₁ h

lemma tok_or₂ (hw : (FPT.un .or₂ x t).WF) : Tok (.un .or₂ x t) x c ↔
    (∃ d, c = false::d ∧ Tok t (0::x) d) ∨ ∃ d, c = true::d ∧ Tok t (1::x) d := by
  constructor
  · rintro ⟨g,u,e,m⟩
    obtain ⟨g₀,h₀⟩ := lax_input (f := _root_.id) hw (d := 0) (by simp [URule.digits])
    obtain ⟨g₁,h₁⟩ := lax_input (f := _root_.id) hw (d := 1) (by simp [URule.digits])
    have e' : lax (.un .or₂ x t) _root_.id x = some (fork false g₀ g₁) :=
      lax_or₂ h₀ h₁
    rw [e'] at e
    cases e
    match c with
    | [] => exact (fork_nil m).elim
    | false::d => exact .inl ⟨d,rfl,g₀,u,h₀,Hughes.fork_low.mp m⟩
    | true::d => exact .inr ⟨d,rfl,g₁,u,h₁,Hughes.fork_high.mp m⟩
  · rintro (⟨d,rfl,h⟩|⟨d,rfl,h⟩)
    · rw [tok_iff 0 false] at h ⊢; exact hasClq_or₂L hw h
    · rw [tok_iff 0 false] at h ⊢; exact hasClq_or₂R hw h

lemma tok_ctr (h : FGood (.un .ctr x t)) :
    Tok (.un .ctr x t) x c ↔ Tok t (2::x) c ∨ Tok t (3::x) c := by
  simp only [tok_iff 0 false]
  exact ⟨hasClq_ctr_split h Function.injective_id,
    fun k => k.elim (hasClq_ctrL h.1) (hasClq_ctrR h.1)⟩

lemma tok_wk (n : z ≠ x) : Tok (.wk x A t) z c ↔ Tok t z c := by
  rw [tok_iff 0 false,tok_iff 0 false]; exact hasClq_wk_iff n

lemma not_tok_wk : ¬ Tok (.wk x A t) x c := by rw [tok_iff 0 false]; exact not_hasClq_wk

lemma tok_andL (hw : (FPT.and x P Q).WF) (hz : P.concl z ≠ none) (h0 : z ≠ 0::x) :
    Tok (.and x P Q) z c ↔ Tok P z c := by
  rw [tok_iff 0 false,tok_iff 0 false]; exact idL_andL hw hz h0

lemma tok_andR (hw : (FPT.and x P Q).WF) (hz : Q.concl z ≠ none) (h1 : z ≠ 1::x) :
    Tok (.and x P Q) z c ↔ Tok Q z c := by
  rw [tok_iff 0 false,tok_iff 0 false]; exact idL_andR hw hz h1

lemma tok_mixL (hw : (FPT.mix P Q).WF) (hz : P.concl z ≠ none) :
    Tok (.mix P Q) z c ↔ Tok P z c := by
  rw [tok_iff 0 false,tok_iff 0 false]; exact idL_mixL hw hz

lemma tok_mixR (hw : (FPT.mix P Q).WF) (hz : Q.concl z ≠ none) :
    Tok (.mix P Q) z c ↔ Tok Q z c := by
  rw [tok_iff 0 false,tok_iff 0 false]; exact idL_mixR hw hz

lemma tok_and₀ (hw : (FPT.and x P Q).WF) (h : Tok P (0::x) c) : Tok (.and x P Q) x (false::c) := by
  rw [tok_iff 0 false] at h ⊢; exact hasClq_andL_prin hw (h.rename Sum.inl)

lemma tok_and₁ (hw : (FPT.and x P Q).WF) (h : Tok Q (1::x) c) : Tok (.and x P Q) x (true::c) := by
  rw [tok_iff 0 false] at h ⊢; exact hasClq_andR_prin hw (h.rename Sum.inr)

/-! ## Covered formulas -/

/-- Every leaf of F, which is at the path c of the root z, carries a token. -/
def Cov (t : FPT) (z : Addr) (F : Formula) (c : Path) : Prop := ∀ l, F.LeafPath l → Tok t z (c ++ l)

/-- F is a covered root formula. -/
def RootCov (F : Formula) (t : FPT) : Prop := ∃ z, t.concl z = some F ∧ Cov t z F []

/-- Some subproof has the property. -/
def Inside (R : FPT → Prop) (t : FPT) : Prop := ∃ (C : Context) (p : FPT), t = C.plug p ∧ R p

section
variable {R : FPT → Prop}

lemma Inside.root (h : R t) : Inside R t := ⟨.hole,t,rfl,h⟩

lemma Inside.plug (C : Context) (h : Inside R t) : Inside R (C.plug t) := by
  obtain ⟨D,p,rfl,k⟩ := h
  exact ⟨C.comp D,p,(Context.plug_comp C D p).symm,k⟩

lemma inside_un (h : Inside R (.un r x t)) : R (.un r x t) ∨ Inside R t := by
  obtain ⟨C,p,e,k⟩ := h
  cases C with
  | hole => exact .inl (e ▸ k)
  | un _ _ C => obtain ⟨-,-,rfl⟩ := FPT.un.inj e; exact .inr ⟨C,p,rfl,k⟩
  | _ => cases e

lemma inside_wk (h : Inside R (.wk x A t)) : R (.wk x A t) ∨ Inside R t := by
  obtain ⟨C,p,e,k⟩ := h
  cases C with
  | hole => exact .inl (e ▸ k)
  | wk _ _ C => obtain ⟨-,-,rfl⟩ := FPT.wk.inj e; exact .inr ⟨C,p,rfl,k⟩
  | _ => cases e

lemma inside_mark (h : Inside R (.mark x t)) : R (.mark x t) ∨ Inside R t := by
  obtain ⟨C,p,e,k⟩ := h
  cases C with
  | hole => exact .inl (e ▸ k)
  | mark _ C => obtain ⟨-,rfl⟩ := FPT.mark.inj e; exact .inr ⟨C,p,rfl,k⟩
  | _ => cases e

lemma inside_and (h : Inside R (.and x P Q)) : R (.and x P Q) ∨ Inside R P ∨ Inside R Q := by
  obtain ⟨C,p,e,k⟩ := h
  cases C with
  | hole => exact .inl (e ▸ k)
  | andL _ C _ => obtain ⟨-,rfl,-⟩ := FPT.and.inj e; exact .inr (.inl ⟨C,p,rfl,k⟩)
  | andR _ _ C => obtain ⟨-,-,rfl⟩ := FPT.and.inj e; exact .inr (.inr ⟨C,p,rfl,k⟩)
  | _ => cases e

lemma inside_mix (h : Inside R (.mix P Q)) : R (.mix P Q) ∨ Inside R P ∨ Inside R Q := by
  obtain ⟨C,p,e,k⟩ := h
  cases C with
  | hole => exact .inl (e ▸ k)
  | mixL C _ => obtain ⟨rfl,-⟩ := FPT.mix.inj e; exact .inr (.inl ⟨C,p,rfl,k⟩)
  | mixR _ C => obtain ⟨-,rfl⟩ := FPT.mix.inj e; exact .inr (.inr ⟨C,p,rfl,k⟩)
  | _ => cases e

lemma inside_leaf (h : Inside R t) (ht : ∀ (C : Context) (p : FPT), t = C.plug p → C = .hole) : R t := by
  obtain ⟨C,p,e,k⟩ := h
  obtain rfl := ht C p e
  exact e ▸ k

lemma inside_ax {n : ℕ} (h : Inside R (.ax x y n)) : R (.ax x y n) :=
  inside_leaf h fun C _ e => by cases C <;> first | rfl | cases e

lemma inside_ident (h : Inside R (.ident x y A)) : R (.ident x y A) :=
  inside_leaf h fun C _ e => by cases C <;> first | rfl | cases e

lemma inside_star (h : Inside R .star) : R .star :=
  inside_leaf h fun C _ e => by cases C <;> first | rfl | cases e

end

/-! ## Covered formulas inside a root formula -/

def Depth (t : FPT) (F : Formula) (n : ℕ) : Prop :=
  ∃ z A c, t.concl z = some A ∧ A.sub c = some F ∧ c.length ≤ n ∧ Cov t z F c

lemma Depth.mono {m : ℕ} (h : Depth t F n) (k : n ≤ m) : Depth t F m := by
  obtain ⟨z,A,c,hz,hs,hl,hc⟩ := h; exact ⟨z,A,c,hz,hs,hl.trans k,hc⟩

lemma depth_root (h : RootCov F t) (n : ℕ) : Depth t F n := by
  obtain ⟨z,hz,hc⟩ := h; exact ⟨z,F,[],hz,Formula.sub_nil F,Nat.zero_le _,hc⟩

lemma depth_un (h : FGood (.un r x t)) (d : Depth t F n) : Depth (.un r x t) F (n+1) := by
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

lemma depth_wk (hw : (FPT.wk x B t).WF) (d : Depth t F n) : Depth (.wk x B t) F n := by
  obtain ⟨z,A,c,hz,hs,hl,hc⟩ := d
  have zx : z ≠ x := by rintro rfl; rw [hw.2] at hz; cases hz
  exact ⟨z,A,c,by simp [FPT.concl,addRoot,zx,hz],hs,hl,fun l hl => (tok_wk zx).mpr (hc l hl)⟩

lemma depth_andL (hw : (FPT.and x P Q).WF) (d : Depth P F n) : Depth (.and x P Q) F (n+1) := by
  obtain ⟨z,A,c,hz,hs,hl,hc⟩ := d
  by_cases e : z = 0::x
  · subst e
    obtain ⟨B₀,hB⟩ := Option.ne_none_iff_exists'.mp hw.2.2.2.1
    exact ⟨x,.conj A B₀,false::c,by simp [FPT.concl,andSeq,andV,hz,hB],hs,by simp; omega,
      fun l hl => tok_and₀ hw (hc l hl)⟩
  have pz : P.concl z ≠ none := by rw [hz]; simp
  exact ⟨z,A,c,by rw [concl_andL hw pz e,hz],hs,by omega,fun l hl => (tok_andL hw pz e).mpr (hc l hl)⟩

lemma depth_andR (hw : (FPT.and x P Q).WF) (d : Depth Q F n) : Depth (.and x P Q) F (n+1) := by
  obtain ⟨z,A,c,hz,hs,hl,hc⟩ := d
  by_cases e : z = 1::x
  · subst e
    obtain ⟨A₀,hA⟩ := Option.ne_none_iff_exists'.mp hw.2.2.1
    exact ⟨x,.conj A₀ A,true::c,by simp [FPT.concl,andSeq,andV,hz,hA],hs,by simp; omega,
      fun l hl => tok_and₁ hw (hc l hl)⟩
  have qz : Q.concl z ≠ none := by rw [hz]; simp
  exact ⟨z,A,c,by rw [concl_andR hw qz e,hz],hs,by omega,fun l hl => (tok_andR hw qz e).mpr (hc l hl)⟩

lemma depth_mixL (hw : (FPT.mix P Q).WF) (d : Depth P F n) : Depth (.mix P Q) F n := by
  obtain ⟨z,A,c,hz,hs,hl,hc⟩ := d
  have pz : P.concl z ≠ none := by rw [hz]; simp
  exact ⟨z,A,c,by rw [concl_mixL pz,hz],hs,hl,fun l hl => (tok_mixL hw pz).mpr (hc l hl)⟩

lemma depth_mixR (hw : (FPT.mix P Q).WF) (d : Depth Q F n) : Depth (.mix P Q) F n := by
  obtain ⟨z,A,c,hz,hs,hl,hc⟩ := d
  have qz : Q.concl z ≠ none := by rw [hz]; simp
  exact ⟨z,A,c,by rw [concl_mixR hw qz,hz],hs,hl,fun l hl => (tok_mixR hw qz).mpr (hc l hl)⟩

/-- A covered root in a frame lies in a hole or at a bounded depth of the conclusion. -/
theorem frame_cov (L : OT) (θ : ℕ → FPT) (hw : FGood (L.fill θ)) (hc : Inside (RootCov F) (L.fill θ)) :
    (∃ h ∈ L.holes, Inside (RootCov F) (OT.read θ h)) ∨ Depth (L.fill θ) F L.rules := by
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

lemma rootCov_readdress {σ : Addr → Addr} {C : Set Addr} (U : Uni σ C)
    (ht : ∀ z, t.Occurs z → z ∈ C) : RootCov F (t.readdress σ) ↔ RootCov F t := by
  have k {z} (hz : z ∈ C) : Cov (t.readdress σ) (σ z) F [] ↔ Cov t z F [] :=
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
    Inside (RootCov F) (transport f θ) ↔ Inside (RootCov F) θ := by
  have U := uni_stem h.2 k
  have o : ∀ z, θ.Occurs z → z ∈ cone θ.concl := fun _ o => occurs_cone h.1 o
  constructor
  · rintro ⟨D',u,e,hu⟩
    obtain ⟨D,p,rfl,rfl⟩ := readdress_plug_inv _ D' e
    exact ⟨D,p,rfl,(rootCov_readdress U fun z m => o z (occurs_plug D m)).mp hu⟩
  · rintro ⟨D,p,e₁,hp⟩
    obtain ⟨D',e⟩ := readdress_plug (stem θ.concl f) D p
    subst e₁
    exact ⟨D',_,e,(rootCov_readdress U fun z m => o z (occurs_plug D m)).mpr hp⟩

/-! ## Disjunctions of positive literals through a context -/

/-- Disjunctions of positive literals. -/
def PosDisj : Formula → Prop
  | .lit _ s => s = false
  | .disj A B => PosDisj A ∧ PosDisj B
  | .conj _ _ => False

/-- Every token over such a root of a has one of b at the same place. -/
def Loose (a b : FPT) : Prop := ∀ z G c, a.concl z = some G → PosDisj G → Tok a z c → Tok b z c

lemma loose_plug (C : Context) (ha : FGood (C.plug a)) (hb : FGood (C.plug b))
    (e : a.concl = b.concl) (T : Loose a b) : Loose (C.plug a) (C.plug b) := by
  induction C with
  | hole => exact T
  | mark x C ih => exact ih ha.mark hb.mark
  | wk x A C ih =>
    intro z G c hz hG h
    by_cases zx : z = x
    · subst zx; exact (not_tok_wk h).elim
    exact (tok_wk zx).mpr (ih ha.wk hb.wk z G c (by simpa [Context.plug,FPT.concl,addRoot,zx] using hz)
      hG ((tok_wk zx).mp h))
  | un r x C ih =>
    have T := ih ha.un hb.un
    intro z G c hz hG h
    by_cases zx : z = x
    · subst zx
      have hz : r.fseq z (C.plug a).concl = some G := by simpa [Context.plug,FPT.concl,unOp] using hz
      cases r with
      | or₀ B =>
        obtain ⟨A,k,rfl⟩ := Option.map_eq_some_iff.mp hz
        obtain ⟨d,rfl,j⟩ := tok_or₀.mp h
        exact tok_or₀.mpr ⟨d,rfl,T _ _ _ k hG.1 j⟩
      | or₁ A =>
        obtain ⟨B,k,rfl⟩ := Option.map_eq_some_iff.mp hz
        obtain ⟨d,rfl,j⟩ := tok_or₁.mp h
        exact tok_or₁.mpr ⟨d,rfl,T _ _ _ k hG.2 j⟩
      | or₂ =>
        simp only [URule.fseq] at hz
        split at hz
        next A B k k' =>
          cases hz
          rcases (tok_or₂ ha.1).mp h with ⟨d,rfl,j⟩|⟨d,rfl,j⟩
          · exact (tok_or₂ hb.1).mpr (.inl ⟨d,rfl,T _ _ _ k hG.1 j⟩)
          · exact (tok_or₂ hb.1).mpr (.inr ⟨d,rfl,T _ _ _ k' hG.2 j⟩)
        · cases hz
      | ctr =>
        obtain ⟨A,k,k'⟩ := fctr_seq_ne_none ha.1.2.1
        rw [fctr_seq_eq k k'] at hz
        cases hz
        exact (tok_ctr hb).mpr (((tok_ctr ha).mp h).imp (T _ _ _ k hG) (T _ _ _ k' hG))
    by_cases i : z ∈ Inputs r x
    · simp [Context.plug,FPT.concl,unOp,zx,i] at hz
    · exact (tok_un_other zx i).mpr (T z G c (by simpa [Context.plug,FPT.concl,unOp,zx,i] using hz) hG
        ((tok_un_other zx i).mp h))
  | andL x C q ih =>
    have T := ih ha.and.1 hb.and.1
    have ec := plug_concl C e
    intro z G c hz hG h
    by_cases zx : z = x
    · subst zx
      obtain ⟨F₀,a₀⟩ := Option.ne_none_iff_exists'.mp ha.1.2.2.1
      obtain ⟨F₁,a₁⟩ := Option.ne_none_iff_exists'.mp ha.1.2.2.2.1
      have : G = .conj F₀ F₁ := by
        simp [Context.plug,FPT.concl,andSeq,andV,a₀,a₁] at hz; exact hz.symm
      subst this; exact hG.elim
    by_cases e0 : z = 0::x
    · subst e0; simp [Context.plug,FPT.concl,andOp] at hz
    by_cases e1 : z = 1::x
    · subst e1; simp [Context.plug,FPT.concl,andOp] at hz
    by_cases pz : (C.plug a).concl z = none
    · have qz : q.concl z ≠ none := by
        intro n; simp [Context.plug,FPT.concl,andOp,zx,e0,e1,pz,n] at hz
      exact (tok_andR hb.1 qz e1).mpr ((tok_andR ha.1 qz e1).mp h)
    · have k : (C.plug a).concl z = some G := by rw [← concl_andL ha.1 pz e0]; exact hz
      exact (tok_andL hb.1 (ec ▸ pz) e0).mpr (T z G c k hG ((tok_andL ha.1 pz e0).mp h))
  | andR x p C ih =>
    have T := ih ha.and.2 hb.and.2
    have ec := plug_concl C e
    intro z G c hz hG h
    by_cases zx : z = x
    · subst zx
      obtain ⟨F₀,a₀⟩ := Option.ne_none_iff_exists'.mp ha.1.2.2.1
      obtain ⟨F₁,a₁⟩ := Option.ne_none_iff_exists'.mp ha.1.2.2.2.1
      have : G = .conj F₀ F₁ := by
        simp [Context.plug,FPT.concl,andSeq,andV,a₀,a₁] at hz; exact hz.symm
      subst this; exact hG.elim
    by_cases e0 : z = 0::x
    · subst e0; simp [Context.plug,FPT.concl,andOp] at hz
    by_cases e1 : z = 1::x
    · subst e1; simp [Context.plug,FPT.concl,andOp] at hz
    by_cases qz : (C.plug a).concl z = none
    · have pz : p.concl z ≠ none := by
        intro n; simp [Context.plug,FPT.concl,andOp,zx,e0,e1,qz,n] at hz
      exact (tok_andL hb.1 pz e0).mpr ((tok_andL ha.1 pz e0).mp h)
    · have k : (C.plug a).concl z = some G := by rw [← concl_andR ha.1 qz e1]; exact hz
      exact (tok_andR hb.1 (ec ▸ qz) e1).mpr (T z G c k hG ((tok_andR ha.1 qz e1).mp h))
  | mixL C q ih =>
    have T := ih ha.mix.1 hb.mix.1
    have ec := plug_concl C e
    intro z G c hz hG h
    by_cases pz : (C.plug a).concl z = none
    · have qz : q.concl z ≠ none := by intro n; simp [Context.plug,FPT.concl,mixOp,pz,n] at hz
      exact (tok_mixR hb.1 qz).mpr ((tok_mixR ha.1 qz).mp h)
    · have k : (C.plug a).concl z = some G := by rw [← concl_mixL pz]; exact hz
      exact (tok_mixL hb.1 (ec ▸ pz)).mpr (T z G c k hG ((tok_mixL ha.1 pz).mp h))
  | mixR p C ih =>
    have T := ih ha.mix.2 hb.mix.2
    have ec := plug_concl C e
    intro z G c hz hG h
    by_cases qz : (C.plug a).concl z = none
    · have pz : p.concl z ≠ none := by intro n; simp [Context.plug,FPT.concl,mixOp,qz,n] at hz
      exact (tok_mixL hb.1 pz).mpr ((tok_mixL ha.1 pz).mp h)
    · have k : (C.plug a).concl z = some G := by rw [← concl_mixR ha.1 qz]; exact hz
      exact (tok_mixR hb.1 (ec ▸ qz)).mpr (T z G c k hG ((tok_mixR ha.1 qz).mp h))

/-- A covered root crosses a context if this holds at the hole. -/
theorem inside_plug (hF : PosDisj F) (C : Context) (ha : FGood (C.plug a)) (hb : FGood (C.plug b))
    (e : a.concl = b.concl) (T : Loose a b) (h : Inside (RootCov F) a → Inside (RootCov F) b) :
    Inside (RootCov F) (C.plug a) → Inside (RootCov F) (C.plug b) := by
  have top (C : Context) (ha : FGood (C.plug a)) (hb : FGood (C.plug b)) :
      RootCov F (C.plug a) → RootCov F (C.plug b) := fun ⟨z,hz,k⟩ =>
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

end PWS.LKStar.Weak.Full
