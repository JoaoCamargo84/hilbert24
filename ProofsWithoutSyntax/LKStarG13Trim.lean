import ProofsWithoutSyntax.LKStarG13TinyPush
import ProofsWithoutSyntax.LKStarG12Part

/-! # G13 A1, setting L1: marks close axioms without M3

`trim` has 21 of the 40 schemes. It lacks M3 and M6 and has M1. An axiom is a contraction of a dead
copy and a second copy beside it, by `absorb`. So the weakenings and the other marks of a marked
axiom can move to the dead copy, and the mark reaches the second copy (`leaf_route`). By induction a
mark closes all axioms above it (`mark_kill`). -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G13.Trim

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Weak (addRoot)
open PWS.LKStar.Weak.Marked PWS.LKStar.MixFree
open PWS.LKStar.Weak.Marked.Free
open PWS.LKStar.Weak.Marked.Small (Two kill kill_congr occurs_kill concl_kill)
open PWS.LKStar.Weak.Marked.Slim (wks wks_append wks_plug wks_good wks_base wks_cases wks_mem)
open PWS.LKStar.Weak.Marked.Tiny (marks_plug marks_good marks_live marks_build
  marks_append below below_cons above_below side side_cons above_sideL above_sideR last_split
  layers_same kill_wks)
open PWS.LKStar.Syn hiding Frame Schema.Step
open PWS.LKStar.Syn.Need (Nm R sch)
open PWS.LKStar.G12.Erase (Walk Real sch_injective real_mem)
open PWS.LKStar.G12.Erase renaming leaf → lf, two → pair
open PWS.LKStar.G12.NoM3 (Nrm kill_kill kill_none nrm_hat mix_side mix_side')

variable {p q s t u v P Q U : MPT} {x y z w a b : Addr} {A B C D E F : Formula} {r : URule}
  {f g : Addr → Prop} {n m d c : ℕ} {k : Bool} {l : List Addr} {L : List (Addr × Formula)}

/-- The 21 schemes. -/
def names : List Nm := [.o2b,.wun_or2,.wun_ctr,.wmixL,.o4,.o3a,.o3b,.o3d,.m2un_or2,.m2un_ctr,
  .m2side_or2,.m2side_ctr,.m2and,.m2mixL,.m2andL,.m2andR,.flip,.absorb,.wandR,.m1R,.m1L]

def trim : List Schema := names.map sch

theorem trim_list : trim = [s_o2b,s_wun_or2,s_wun_ctr,s_wmixL,s_o4,s_o3a,s_o3b,s_o3d,s_m2un_or2,
  s_m2un_ctr,s_m2side_or2,s_m2side_ctr,s_m2and,s_m2mixL,s_m2andL,s_m2andR,s_flip,s_absorb,s_wandR,
  s_m1R,s_m1L] := rfl

lemma trim_sub : trim ⊆ linear := by
  intro S h
  obtain ⟨n,m,rfl⟩ := List.mem_map.mp h
  refine real_mem ?_
  revert m; cases n <;> simp [names,Real]

/-! ## Paths -/

/-- A path of the 21 schemes and the rotations. -/
def W (p q : MPT) : Prop := Walk trim p q

namespace W

lemma refl (p : MPT) : W p p := Walk.refl p
lemma of_eq (e : p = q) : W p q := e ▸ refl p
lemma symm (e : W p q) : W q p := Walk.symm e
lemma trans (e : W p q) (a : W q t) : W p t := Walk.trans e a
lemma old (e : W p q) : FEq p q := Walk.old trim_sub e
lemma good (e : W p q) (h : MGood p) : MGood q := e.old.good h
lemma ctx (C : Context) (e : W p q) : W (C.plug p) (C.plug q) := Walk.ctx C e
lemma wk (e : W p q) : W (.wk x A p) (.wk x A q) := e.ctx (.wk x A .hole)
lemma un (e : W p q) : W (.un r x p) (.un r x q) := e.ctx (.un r x .hole)
lemma mark (e : W p q) : W (.mark x p) (.mark x q) := e.ctx (.mark x .hole)
lemma andL (e : W p q) : W (.and x p t) (.and x q t) := e.ctx (.andL x .hole t)
lemma andR (e : W p q) : W (.and x t p) (.and x t q) := e.ctx (.andR x t .hole)
lemma mixL (e : W p q) : W (.mix p t) (.mix q t) := e.ctx (.mixL .hole t)
lemma mixR (e : W p q) : W (.mix t p) (.mix t q) := e.ctx (.mixR t .hole)
lemma perm (a : Rotation p q) : W p q := Walk.perm a

/-- A scheme of the family. -/
lemma rule {n : Nm} (m : R n p q) (h : MGood p) (k : n ∈ names := by simp [names]) : W p q :=
  Walk.rule (List.mem_map_of_mem k) trim_sub m h

end W

/-- A path from every well-formed proof of this form. -/
def Route (p q : MPT) : Prop := MGood p → W p q

namespace Route

lemma refl (p : MPT) : Route p p := fun _ => .refl _
lemma trans (e : Route p q) (d : Route q t) : Route p t := fun h => (e h).trans (d ((e h).good h))
lemma ctx (C : Context) (e : Route p q) : Route (C.plug p) (C.plug q) :=
  fun h => (e (Context.good h)).ctx C
lemma wk (e : Route p q) : Route (.wk x A p) (.wk x A q) := e.ctx (.wk x A .hole)
lemma un (e : Route p q) : Route (.un r x p) (.un r x q) := e.ctx (.un r x .hole)
lemma mark (e : Route p q) : Route (.mark x p) (.mark x q) := e.ctx (.mark x .hole)
lemma rule {n : Nm} (m : R n p q) (k : n ∈ names := by simp [names]) : Route p q :=
  fun h => W.rule m h k
lemma perm (m : MGood p → Rotation p q) : Route p q := fun h => .perm (m h)

end Route

lemma law (e : FRule p q) (h : MGood p) : MGood q := by
  have l := e.law h
  exact h.build l.1 l.2.1

/-! ## Derived rules -/

lemma intoR (d : Indep y x) : Route (.wk y B (.and x p q)) (.and x p (.wk y B q)) := by
  intro h
  obtain ⟨l,b,c,e,f,_,_⟩ := h.wk.and_facts
  have n := h.1.2
  rw [Weak.Marked.and_concl_of_ne d.ne (d.ne_cons 0) (d.ne_cons 1),Option.or_eq_none_iff] at n
  apply W.symm
  apply Route.rule (.wandR (d.ne_cons 1))
  refine h.build ⟨h.wk.1.1,⟨h.wk.1.2.1,n.2⟩,l,?_,c,?_,?_⟩ ?_
  · simp [MPT.concl,addRoot,(d.ne_cons 1).symm,b]
  · simp [MPT.concl,addRoot,d.ne.symm,e]
  · intro z
    by_cases k : z = y
    · exact .inl (k ▸ n.1)
    simpa [MPT.concl,addRoot,k] using f z
  funext z
  by_cases k : z = y
  · simp [MPT.concl,addRoot,andOp,k,d.ne,d.ne_cons,n.1]
  simp [MPT.concl,addRoot,andSeq,andV,andOp,k,(d.ne_cons 1).symm]

lemma wun (t : Two r) (b : y ∉ Inputs r x) :
    Route (.un r x (.wk y A p)) (.wk y A (.un r x p)) := by
  rcases t with rfl | rfl
  · exact .rule (.wun_or2 b)
  · exact .rule (.wun_ctr b)

lemma intoUn (t : Two r) (d : Indep y x) :
    Route (.wk y A (.un r x p)) (.un r x (.wk y A p)) := by
  intro h
  have n := h.1.2
  simp only [MPT.concl,unOp_of_ne _ _ d.ne (d.not_mem_inputs r)] at n
  have c := r.seq_congr (x:=x) (Γ:=(MPT.wk y A p).concl) (Γ':=p.concl)
    (fun i _ => by simp [MPT.concl,addRoot,(d.ne_cons i).symm])
  apply W.symm
  apply wun t (d.not_mem_inputs r)
  refine h.build ⟨⟨h.wk.1.1,n⟩,by rw [c]; exact h.wk.1.2.1,
    by simp [MPT.concl,addRoot,d.ne.symm,h.wk.1.2.2]⟩ ?_
  funext z
  simp only [MPT.concl] at c ⊢
  rw [c]
  by_cases k : z = y
  · subst z; rw [unOp_of_ne _ _ d.ne (d.not_mem_inputs r)]; simp [addRoot]
  simp [addRoot,unOp,k]

lemma comm : Route (.mix p q) (.mix q p) := .perm .mixComm

lemma intoMixL : Route (.wk y A (.mix p q)) (.mix (.wk y A p) q) := by
  intro h
  have n : p.concl y = none ∧ q.concl y = none := by
    have := h.1.2; simpa [MPT.concl,mixOp] using this
  apply W.symm
  apply Route.rule .wmixL
  refine h.build ⟨⟨h.wk.1.1,n.1⟩,h.wk.1.2.1,fun z => ?_⟩ ?_
  · by_cases k : z = y
    · exact .inr (k ▸ n.2)
    simpa [MPT.concl,addRoot,k] using h.wk.1.2.2 z
  funext z
  by_cases k : z = y <;> simp [MPT.concl,addRoot,mixOp,k]

lemma markL (a : p.concl y ≠ none) : Route (.mark y (.mix p q)) (.mix (.mark y p) q) :=
  .rule (.m2mixL a)

lemma markR (a : q.concl y ≠ none) : Route (.mark y (.mix p q)) (.mix p (.mark y q)) :=
  comm.mark.trans ((markL a).trans comm)

lemma m2un (t : Two r) : Route (.mark x (.un r x p)) (.un r x (marks (Inputs r x) p)) := by
  rcases t with rfl | rfl
  · exact .rule .m2un_or2
  · exact .rule .m2un_ctr

lemma m2side (t : Two r) (n : y ≠ x) : Route (.mark y (.un r x p)) (.un r x (.mark y p)) := by
  rcases t with rfl | rfl
  · exact .rule (.m2side_or2 n)
  · exact .rule (.m2side_ctr n)

lemma fillR : Route (.un (.or₀ B) x p) (.un .or₂ x (.wk (1::x) B p)) := by
  intro h
  have b := h.child_none h.un_seq 1
  simp [MPT.concl,unOp,URule.digits] at b
  obtain ⟨A,k⟩ := Option.ne_none_iff_exists'.mp
    (URule.input_ne_none h.1.2.1 (z:=0::x) (by simp [URule.digits]))
  apply W.symm
  apply Route.rule .o3b
  refine h.build ⟨⟨h.un.1,b⟩,by simp [URule.seq,MPT.concl,addRoot,k],
    by simp [MPT.concl,addRoot,h.1.2.2]⟩ ?_
  funext y
  by_cases e : y = 1::x
  · simp [MPT.concl,e,b,unOp,URule.digits]
  simp [MPT.concl,addRoot,URule.seq,unOp,URule.digits,e,k]

lemma fillL : Route (.un (.or₁ A) x p) (.un .or₂ x (.wk (0::x) A p)) := by
  intro h
  have b := h.child_none h.un_seq 0
  simp [MPT.concl,unOp,URule.digits] at b
  obtain ⟨B,k⟩ := Option.ne_none_iff_exists'.mp
    (URule.input_ne_none h.1.2.1 (z:=1::x) (by simp [URule.digits]))
  apply W.symm
  apply Route.rule .o3a
  refine h.build ⟨⟨h.un.1,b⟩,by simp [URule.seq,MPT.concl,addRoot,k],
    by simp [MPT.concl,addRoot,h.1.2.2]⟩ ?_
  funext y
  by_cases e : y = 0::x
  · simp [MPT.concl,e,b,unOp,URule.digits]
  simp [MPT.concl,addRoot,URule.seq,unOp,URule.digits,e,k]

lemma absorb : Route (.mix (dax x y n) p) (.wk x (.lit n false) (.wk y (.lit n true) p)) :=
  .rule .absorb

lemma lf_concl : (lf k a b n).concl = (MPT.ax a b n).concl := by cases k <;> rfl

lemma lf_addr {σ : Addr → Addr} : (lf k a b n).readdress σ = lf k (σ a) (σ b) n := by
  cases k <;> rfl

/-- An axiom is a contraction of a dead copy beside a second copy. -/
lemma split (d : Indep a b) (h : MGood (lf k a b n)) :
    W (lf k a b n) (.un .ctr b (.un .ctr a (pair k a b n))) := by
  let := G12.Erase.six
  have g := (G12.Erase.split_back d h).1
  refine W.symm ?_
  have a₁ := absorb (g.un.un)
  have g₁ := (a₁.un (x := a) (r := .ctr)).un (r := .ctr) (x := b) |>.good g
  have a₂ := W.rule .o2b g₁.un
  have e₂ : (MPT.wk (3::b) (.lit n true) (lf k (2::a) (2::b) n)).readdress (dropCopy a 2) =
      .wk (3::b) (.lit n true) (lf k a (2::b) n) := by
    have o (i) : dropCopy a 2 (i::b) = i::b := drop_out fun s =>
      (List.suffix_cons_iff.mp s).elim (d.ne_cons i) d.1
    simp only [MPT.readdress,lf_addr,o]
    rw [show dropCopy a 2 (2::a) = a from drop_append a 2 []]
  rw [e₂] at a₂
  have g₂ := a₂.un.good g₁
  have a₃ := W.rule .o2b g₂
  have e₃ : (lf k a (2::b) n).readdress (dropCopy b 2) = lf k a b n := by
    rw [lf_addr,show dropCopy b 2 (2::b) = b from drop_append b 2 [],drop_out d.2]
  rw [e₃] at a₃
  exact a₁.un.un.trans (a₂.un.trans a₃)

/-! ## Stacks -/

lemma wks_walk (L) (e : W p q) : W (wks L p) (wks L q) := by
  obtain ⟨C,h⟩ := wks_plug L; rw [h,h]; exact e.ctx C

lemma marks_walk (l) (e : W p q) : W (marks l p) (marks l q) := by
  obtain ⟨C,h⟩ := marks_plug l; rw [h,h]; exact e.ctx C

lemma wks_un (t : Two r) (h : MGood (wks L (.un r x p))) :
    W (wks L (.un r x p)) (.un r x (wks L p)) := by
  induction L with
  | nil => exact .refl _
  | cons e L i =>
    have a := (i h.wk).wk (x := e.1) (A := e.2)
    have k : (wks L (.un r x p)).concl x ≠ none := by
      rw [wks_base h.wk (wks_good h.wk).un_seq]; exact (wks_good h.wk).un_seq
    exact a.trans (intoUn t (h.apart x k) (a.good h))

lemma wks_mixL (h : MGood (wks L (.mix p q))) : W (wks L (.mix p q)) (.mix (wks L p) q) := by
  induction L with
  | nil => exact .refl _
  | cons e L i =>
    have a := (i h.wk).wk (x := e.1) (A := e.2)
    exact a.trans (intoMixL (a.good h))

lemma marks_un (t : Two r) (n : x ∉ l) (h : MGood (marks l (.un r x p))) :
    W (marks l (.un r x p)) (.un r x (marks l p)) := by
  induction l with
  | nil => exact .refl _
  | cons e l i =>
    have a := (i (fun m => n (List.mem_cons_of_mem _ m)) h.mark).mark (x := e)
    exact a.trans (m2side t (by rintro rfl; exact n (by simp)) (a.good h))

lemma marks_mixL (m : ∀ z ∈ l, p.concl z ≠ none) (h : MGood (marks l (.mix p q))) :
    W (marks l (.mix p q)) (.mix (marks l p) q) := by
  induction l with
  | nil => exact .refl _
  | cons e l i =>
    have a := (i (fun z k => m z (List.mem_cons_of_mem _ k)) h.mark).mark (x := e)
    exact a.trans (markL (by rw [marks_concl]; exact m e (by simp)) (a.good h))

/-! ## The leaf -/

/-- A mark enters two contractions. -/
lemma mark_two (d : Indep a b) (k : y = a ∨ y = b) :
    Route (.mark y (.un .ctr b (.un .ctr a p)))
      (.un .ctr b (.un .ctr a (.mark (2::y) (.mark (3::y) p)))) := by
  rcases k with rfl | rfl
  · exact (m2side (.inr rfl) d.ne).trans (m2un (.inr rfl)).un
  · exact (m2un (.inr rfl)).trans (((m2side (.inr rfl) (d.ne_cons 3).symm).mark.trans
      (m2side (.inr rfl) (d.ne_cons 2).symm)).un)

lemma leaf_ne (h : MGood (lf k a b n)) : a ≠ b := by cases k; exacts [h.1,h.1.1]

/-- The weakenings and the other marks stand on the dead copy, and the mark reaches both. -/
theorem leaf_route (j : y = a ∨ y = b) (na : a ∉ l) (nb : b ∉ l)
    (h : MGood (.mark y (marks l (wks L (lf k a b n))))) :
    W (.mark y (marks l (wks L (lf k a b n))))
      (.un .ctr b (.un .ctr a (.mix (.mark (3::y) (marks l (wks L (dax (3::a) (3::b) n))))
        (.mark (2::y) (lf k (2::a) (2::b) n))))) := by
  have base : MGood (wks L (lf k a b n)) := marks_good h.mark
  have ha : MGood (lf k a b n) := wks_good base
  have ab := leaf_ne ha
  have ca : (lf k a b n).concl a ≠ none := by simp [lf_concl,MPT.concl,axOp]
  have cb : (lf k a b n).concl b ≠ none := by simp [lf_concl,MPT.concl,axOp,ab.symm]
  have ia : Indep a b := roots_indep ha.2 ca cb ab
  -- marked roots are weakened
  have ml : ∀ z ∈ l, ∃ C, (z,C) ∈ L := by
    intro z m
    obtain ⟨C,hC⟩ := Option.ne_none_iff_exists'.mp (marks_live h.mark m)
    rcases wks_cases hC with i | i
    · exact ⟨C,i⟩
    · exfalso
      rw [lf_concl] at i
      simp only [MPT.concl,axOp] at i
      split_ifs at i with e₁ e₂
      · exact na (e₁ ▸ m)
      · exact nb (e₂ ▸ m)
  have a₁ := (marks_walk l (wks_walk L (split ia ha))).mark (x := y)
  have h₁ := a₁.good h
  -- the weakenings go to the dead copy
  have g₁ := marks_good h₁.mark
  have c₁ := wks_un (.inr rfl) g₁
  have k₁ := c₁.good g₁
  have c₂ := (wks_un (.inr rfl) k₁.un).un (r := .ctr) (x := b)
  have k₂ := c₂.good k₁
  have c₃ := ((wks_mixL k₂.un.un).un (r := .ctr) (x := a)).un (r := .ctr) (x := b)
  have a₂ := (marks_walk l (c₁.trans (c₂.trans c₃))).mark (x := y)
  have h₂ := a₂.good h₁
  -- so do the other marks
  have d₁ := marks_un (.inr rfl) nb h₂.mark
  have j₁ := d₁.good h₂.mark
  have d₂ := (marks_un (.inr rfl) na j₁.un).un (r := .ctr) (x := b)
  have j₂ := d₂.good j₁
  have live : ∀ z ∈ l, (wks L (dax (3::a) (3::b) n)).concl z ≠ none := by
    intro z m
    obtain ⟨C,hC⟩ := ml z m
    rw [wks_mem (marks_good j₂.un.un).mix.1 hC]; simp
  have d₃ := ((marks_mixL live j₂.un.un).un (r := .ctr) (x := a)).un (r := .ctr) (x := b)
  have a₃ := (d₁.trans (d₂.trans d₃)).mark (x := y)
  have h₃ := a₃.good h₂
  -- the mark enters both copies
  have a₄ := mark_two ia j h₃
  have h₄ := a₄.good h₃
  have m₃ : (marks l (wks L (dax (3::a) (3::b) n))).concl (3::y) ≠ none := by
    have o : (dax (3::a) (3::b) n).concl (3::y) ≠ none := by
      rcases j with rfl | rfl <;> simp [dax,MPT.concl,axOp,ab.symm]
    rw [marks_concl,wks_base (marks_good h₄.un.un.mark.mark.mix.1) o]; exact o
  have m₂ : (lf k (2::a) (2::b) n).concl (2::y) ≠ none := by
    rw [lf_concl]; rcases j with rfl | rfl <;> simp [MPT.concl,axOp,ab.symm]
  have e₁ := (markL m₃ h₄.un.un.mark).mark (x := 2::y)
  have a₅ := e₁.trans (markR m₂ (e₁.good h₄.un.un))
  exact a₁.trans (a₂.trans (a₃.trans (a₄.trans a₅.un.un)))

/-- A mark on a leg closes the axiom. -/
lemma close (j : y = a ∨ y = b) : Route (.mark y (.ax a b n)) (dax a b n) := by
  rcases j with rfl | rfl
  · exact .refl _
  · exact .rule .flip

/-- Contract a marked dead axiom with weakened first copies. -/
lemma collapse (j : y = a ∨ y = b) (ia : Indep a b)
    (h : MGood (.un .ctr b (.un .ctr a (.wk (2::a) (.lit n false)
      (.wk (2::b) (.lit n true) (.mark (3::y) (dax (3::a) (3::b) n))))))) :
    W (.un .ctr b (.un .ctr a (.wk (2::a) (.lit n false)
      (.wk (2::b) (.lit n true) (.mark (3::y) (dax (3::a) (3::b) n)))))) (.mark y (dax a b n)) := by
  let := G12.Erase.six
  have mem : sch .o2b ∈ trim := List.mem_map_of_mem (by simp [names])
  have e₁ : W _ _ := G12.Erase.other_copy trim_sub mem h.un
  have ya : dropCopy a 3 (3::y) = if y = a then a else 3::y := by
    rcases j with rfl | rfl
    · rw [ite_eq_left rfl]; exact drop_append y 3 []
    · rw [ite_eq_right ia.ne.symm]; exact drop_out (deeperR ia 3).1
  have r₁ : (MPT.wk (2::b) (.lit n true) (.mark (3::y) (dax (3::a) (3::b) n))).readdress
      (dropCopy a 3) = .wk (2::b) (.lit n true) (.mark (if y = a then a else 3::y)
        (dax a (3::b) n)) := by
    simp only [MPT.readdress,dax,show dropCopy a 3 (3::a) = a from drop_append a 3 [],
      drop_out (deeperR ia 2).1,drop_out (deeperR ia 3).1,ya]
  rw [r₁] at e₁
  have e₂ := e₁.un (r := .ctr) (x := b)
  have g₂ := e₂.good h
  have e₃ : W _ _ := G12.Erase.other_copy trim_sub mem g₂
  have r₃ : (MPT.mark (if y = a then a else 3::y) (dax a (3::b) n)).readdress (dropCopy b 3) =
      .mark y (dax a b n) := by
    have yb : dropCopy b 3 (if y = a then a else 3::y) = y := by
      rcases j with rfl | rfl
      · rw [ite_eq_left rfl]; exact drop_out ia.2
      · rw [ite_eq_right ia.ne.symm]; exact drop_append y 3 []
    simp only [MPT.readdress,dax,show dropCopy b 3 (3::b) = b from drop_append b 3 [],
      drop_out ia.2,yb]
  rw [r₃] at e₃
  exact e₂.trans e₃

/-- **A mark on a dead axiom disappears.** -/
theorem idem_leaf (j : y = a ∨ y = b) (h : MGood (.mark y (dax a b n))) :
    W (.mark y (dax a b n)) (dax a b n) := by
  have ha : MGood (.ax a b n) := h.mark.mark
  have ab : a ≠ b := ha.1
  have ia : Indep a b := roots_indep ha.2 (by simp [MPT.concl,axOp]) (by simp [MPT.concl,axOp,ab.symm]) ab
  have hy : MGood (.mark y (.ax a b n)) := ⟨⟨ha.1,h.1.2⟩,h.2⟩
  have a₁ := leaf_route (k := false) (l := []) (L := []) j (by simp) (by simp) hy
  have h₁ := a₁.good hy
  have j₂ : 2::y = 2::a ∨ 2::y = 2::b := by rcases j with rfl | rfl <;> simp
  have a₂ := (((close j₂ h₁.un.un.mix.2).mixR (t := .mark (3::y) (dax (3::a) (3::b) n))).un
    (r := .ctr) (x := a)).un (r := .ctr) (x := b)
  have h₂ := a₂.good h₁
  have a₃ := (((comm.trans absorb) h₂.un.un).un (r := .ctr) (x := a)).un (r := .ctr) (x := b)
  have h₃ := a₃.good h₂
  exact ((close j hy).symm.trans (a₁.trans (a₂.trans (a₃.trans (collapse j ia h₃))))).symm

/-- **A marked axiom can be closed**, whatever is weakened there. -/
theorem leaf_kill (j : y = a ∨ y = b) (na : a ∉ l) (nb : b ∉ l)
    (h : MGood (.mark y (marks l (wks L (.ax a b n))))) :
    W (.mark y (marks l (wks L (.ax a b n)))) (.mark y (marks l (wks L (dax a b n)))) := by
  have hab : MGood (.ax a b n) := wks_good (marks_good h.mark)
  obtain ⟨c,s⟩ := layers_same (y := y) (l := l) (L := L) (p := .ax a b n) (q := dax a b n) rfl
    (iff_of_true hab.1 ⟨hab.1,by simp [MPT.concl,axOp]⟩)
  have h' : MGood (.mark y (marks l (wks L (dax a b n)))) := h.build (s.mp h.1) c.symm
  have e := leaf_route (k := false) j na nb h
  have e' := leaf_route (k := true) j na nb h'
  have j₂ : 2::y = 2::a ∨ 2::y = 2::b := by rcases j with rfl | rfl <;> simp
  have o := (close j₂ (e.good h).un.un.mix.2).trans (idem_leaf j₂ (e'.good h').un.un.mix.2).symm
  exact e.trans (o.mixR.un.un.trans e'.symm)

end PWS.LKStar.G13.Trim
