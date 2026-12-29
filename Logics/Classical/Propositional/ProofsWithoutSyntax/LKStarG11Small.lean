import ProofsWithoutSyntax.LKStarFreeMFFamily

/-! # A smaller family for Mix-free proofs: rules and local derivations

`SRule` keeps the rules of 22 of the 43 schemes of `Syn.mixless`. The rules with one input, M1 and
the commutation of a simulated Mix with the other rules are derived here in place. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Marked.Small

open PWS.LKStar.Formula PWS.LKStar.Perm PWS.LKStar.MixFree
open PWS.LKStar.Weak.Marked.Free

variable {Γ : ASeq} {p q t u v : MPT} {x y z w a b : Addr} {A B D E F : Formula} {r : URule}
  {l k j : List Addr} {σ : Addr → Addr} {n m : ℕ}

/-! ## Facts about addresses -/

lemma _root_.PWS.LKStar.Weak.Marked.MGood.mark_ne_child (h : MGood (.mark y (.un r x p)))
    (_n : y ≠ x) (i : ℕ) : y ≠ i::x := by
  rintro rfl
  exact h.1.2 (h.mark.child_none h.mark.un_seq i)

lemma _root_.PWS.LKStar.Weak.Marked.MGood.apart_un (h : MGood (.un r x (.wk y A p)))
    (b : y ∉ Inputs r x) : y ∉ Inputs .or₂ x := by
  have m : (MPT.un r x (.wk y A p)).concl y ≠ none := by
    have n : y ≠ x := by
      rintro rfl; exact absurd h.1.2.2 (by simp [MPT.concl,addRoot])
    simp only [MPT.concl]
    rw [unOp_of_ne _ _ n b]; simp [addRoot]
  intro i
  simp only [Inputs,URule.digits,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,
    or_false] at i
  rcases i with rfl | rfl
  · exact m (h.child_none h.un_seq 0)
  · exact m (h.child_none h.un_seq 1)

lemma law_m3_back (h : MGood (.and x (.wk (0::x) A p) q)) :
    MGood (.and x (.mark (0::x) (.wk (0::x) A p)) q) :=
  (plug_good (p := .wk (0::x) A p) (q := .mark (0::x) (.wk (0::x) A p)) (.andL x .hole q) rfl (iff_of_true h.and.1.1 ⟨h.and.1.1,by simp [MPT.concl,addRoot]⟩)).mp h

lemma law_m3_back' (h : MGood (.and x p (.wk (1::x) B q))) :
    MGood (.and x p (.mark (1::x) (.wk (1::x) B q))) :=
  (plug_good (p := .wk (1::x) B q) (q := .mark (1::x) (.wk (1::x) B q)) (.andR x p .hole) rfl (iff_of_true h.and.2.1 ⟨h.and.2.1,by simp [MPT.concl,addRoot]⟩)).mp h

/-- The rules `∨` with two inputs and contraction. The other two unary rules are derived. -/
def Two (r : URule) : Prop := r = .or₂ ∨ r = .ctr

/-- The rules kept from the family of 43 schemes. -/
inductive SRule : MPT → MPT → Prop where
  | o2 {x : Addr} {A : Formula} {p : MPT} :
      SRule (.un .ctr x (.wk (3::x) A p)) (p.readdress (dropCopy x 2))
  | ww {x y : Addr} {A B : Formula} {p : MPT} :
      SRule (.wk y B (.wk x A p)) (.wk x A (.wk y B p))
  | wun {x y : Addr} {A : Formula} {r : URule} {p : MPT} (d : Two r) (b : y ∉ Inputs r x) :
      SRule (.un r x (.wk y A p)) (.wk y A (.un r x p))
  | wandL {x y : Addr} {A : Formula} {p q : MPT} (b : y ≠ 0::x) :
      SRule (.and x (.wk y A p) q) (.wk y A (.and x p q))
  | wandR {x y : Addr} {B : Formula} {p q : MPT} (b : y ≠ 1::x) :
      SRule (.and x p (.wk y B q)) (.wk y B (.and x p q))
  | o3a {x : Addr} {A : Formula} {p : MPT} :
      SRule (.un .or₂ x (.wk (0::x) A p)) (.un (.or₁ A) x p)
  | o3b {x : Addr} {B : Formula} {p : MPT} :
      SRule (.un .or₂ x (.wk (1::x) B p)) (.un (.or₀ B) x p)
  | o3d {x : Addr} {A B : Formula} {p : MPT} :
      SRule (.un (.or₁ A) x (.wk (1::x) B p)) (.wk x (.disj A B) p)
  | m2un {x : Addr} {r : URule} {p : MPT} (d : Two r) :
      SRule (.mark x (.un r x p)) (.un r x (marks (Inputs r x) p))
  | m2side {x y : Addr} {r : URule} {p : MPT} (d : Two r) (n : y ≠ x) :
      SRule (.mark y (.un r x p)) (.un r x (.mark y p))
  | m2wk {x y : Addr} {A : Formula} {p : MPT} (n : y ≠ x) :
      SRule (.mark y (.wk x A p)) (.wk x A (.mark y p))
  | m2and {x : Addr} {p q : MPT} :
      SRule (.mark x (.and x p q)) (.and x (.mark (0::x) p) (.mark (1::x) q))
  | m2andL {x y : Addr} {p q : MPT} (a : p.concl y ≠ none) (n : y ≠ 0::x) :
      SRule (.mark y (.and x p q)) (.and x (.mark y p) q)
  | m2andR {x y : Addr} {p q : MPT} (a : q.concl y ≠ none) (n : y ≠ 1::x) :
      SRule (.mark y (.and x p q)) (.and x p (.mark y q))
  | m3 {x : Addr} {A : Formula} {p : MPT} : SRule (.mark x (.wk x A p)) (.wk x A p)
  | flip {x y : Addr} {n : ℕ} : SRule (.mark y (.ax x y n)) (dax x y n)
  | m6R {x : Addr} {p q : MPT} :
      SRule (.and x (.mark (0::x) p) q) (.and x (.mark (0::x) p) (.mark (1::x) q))
  | m6L {x : Addr} {p q : MPT} :
      SRule (.and x p (.mark (1::x) q)) (.and x (.mark (0::x) p) (.mark (1::x) q))
  | drop {x a b : Addr} {A B : Formula} {n : ℕ} {p : MPT} :
      SRule (K x A B (dax a b n) p)
        (.wk x (.conj A B) (.wk a (.lit n false) (.wk b (.lit n true) p)))

/-- Each kept rule is a rule of the larger family. -/
lemma SRule.old (s : SRule p q) (h : MGood p) : FreeMF.GStep p q := by
  cases s with
  | o2 => exact .free (.rule (.o2 (.inr ⟨rfl,rfl⟩)) h)
  | ww => exact .free (.rule .ww h)
  | wun _ b => exact .free (.rule (.wun b) h)
  | wandL b => exact .free (.rule (.wandL b) h)
  | wandR b => exact .free (.rule (.wandR b) h)
  | o3a => exact .free (.rule .o3a h)
  | o3b => exact .free (.rule .o3b h)
  | o3d => exact .free (.rule .o3d h)
  | m2un => exact .free (.rule .m2un h)
  | m2side _ n => exact .free (.rule (.m2side n) h)
  | m2wk n => exact .free (.rule (.m2wk n) h)
  | m2and => exact .free (.rule .m2and h)
  | m2andL a n => exact .free (.rule (.m2andL a n) h)
  | m2andR a n => exact .free (.rule (.m2andR a n) h)
  | m3 => exact .free (.rule .m3 h)
  | flip => exact .free (.rule .flip h)
  | m6R => exact .free (.rule .m6R h)
  | m6L => exact .free (.rule .m6L h)
  | drop => exact .absorb h

/-- One kept rule or rotation in a marked context. -/
inductive SStep : MPT → MPT → Prop where
  | rule {p q : MPT} : SRule p q → MGood p → SStep p q
  | perm {p q : MPT} : Rotation p q → SStep p q
  | ctx {p q : MPT} (C : Context) : SStep p q → SStep (C.plug p) (C.plug q)

lemma SStep.old (s : SStep p q) : FreeMF.GStep p q := by
  induction s with
  | rule m h => exact m.old h
  | perm m => exact .free (.perm m)
  | ctx C _ i => exact .ctx C i

lemma mMixes_marks : mMixes (marks l p) = mMixes p := by
  induction l <;> simp_all [marks, mMixes]

lemma SRule.mixes (s : SRule p q) : mMixes p = mMixes q := by
  cases s <;> simp [mMixes, mMixes_marks, mMixes_addr, K, dax]

/-- No kept rule changes the number of Mixes. -/
lemma SStep.mixes (s : SStep p q) : mMixes p = mMixes q := by
  induction s with
  | rule m _ => exact m.mixes
  | perm m => exact m.counts.1
  | @ctx p q C _ i => rw [(C.counts (p:=p)).1,(C.counts (p:=q)).1,i]

def Walk : MPT → MPT → Prop := Relation.EqvGen SStep

namespace Walk

lemma one (e : SStep p q) : Walk p q := .rel _ _ e
lemma refl (p : MPT) : Walk p p := Relation.EqvGen.refl _
lemma symm (e : Walk p q) : Walk q p := Relation.EqvGen.symm _ _ e
lemma trans (e : Walk p q) (a : Walk q t) : Walk p t := Relation.EqvGen.trans _ _ _ e a

lemma old (e : Walk p q) : FreeMF.Walk p q := by
  induction e with
  | rel _ _ h => exact .one h.old h.mixes
  | refl => exact .refl _
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j

lemma good (e : Walk p q) (h : MGood p) : MGood q := e.old.good h
lemma concl (e : Walk p q) : p.concl = q.concl := e.old.concl
theorem sound (e : Walk p q) (h : MGood p) : Iso p q := e.old.sound h
lemma mixes_eq (e : Walk p q) : mMixes p = mMixes q := e.old.mixes_eq

lemma ctx (C : Context) (e : Walk p q) : Walk (C.plug p) (C.plug q) := by
  induction e with
  | rel a b m => exact one (.ctx C m)
  | refl => exact refl _
  | symm _ _ _ i => exact symm i
  | trans _ _ _ _ _ i j => exact trans i j

lemma wk (e : Walk p q) : Walk (.wk x A p) (.wk x A q) := e.ctx (.wk x A .hole)
lemma un (e : Walk p q) : Walk (.un r x p) (.un r x q) := e.ctx (.un r x .hole)
lemma mark (e : Walk p q) : Walk (.mark x p) (.mark x q) := e.ctx (.mark x .hole)
lemma andL (e : Walk p q) : Walk (.and x p t) (.and x q t) := e.ctx (.andL x .hole t)
lemma andR (e : Walk p q) : Walk (.and x t p) (.and x t q) := e.ctx (.andR x t .hole)
lemma kL (e : Walk p q) : Walk (K x A B p t) (K x A B q t) := e.wk.andL
lemma kR (e : Walk p q) : Walk (K x A B t p) (K x A B t q) := e.wk.andR
lemma perm (a : Rotation p q) : Walk p q := one (.perm a)
lemma rule (a : SRule p q) (h : MGood p) : Walk p q := one (.rule a h)

end Walk

/-- Calculations requiring just well-formedness of the displayed source. -/
def Route (p q : MPT) := MGood p → Walk p q

lemma Route.trans (e : Route p q) (a : Route q t) : Route p t :=
  fun h => (e h).trans (a ((e h).good h))
lemma Route.ctx (C : Context) (e : Route p q) : Route (C.plug p) (C.plug q) :=
  fun h => (e (Context.good h)).ctx C
lemma Route.wk (e : Route p q) : Route (.wk x A p) (.wk x A q) := e.ctx (.wk x A .hole)
lemma Route.un (e : Route p q) : Route (.un r x p) (.un r x q) := e.ctx (.un r x .hole)
lemma Route.mark (e : Route p q) : Route (.mark x p) (.mark x q) := e.ctx (.mark x .hole)
lemma Route.andL (e : Route p q) : Route (.and x p t) (.and x q t) := e.ctx (.andL x .hole t)
lemma Route.andR (e : Route p q) : Route (.and x t p) (.and x t q) := e.ctx (.andR x t .hole)
lemma Route.kL (e : Route p q) : Route (K x A B p t) (K x A B q t) := e.wk.andL
lemma Route.kR (e : Route p q) : Route (K x A B t p) (K x A B t q) := e.wk.andR
lemma Route.rule (a : SRule p q) : Route p q := fun h => Walk.rule a h
lemma Route.perm (e : MGood p → Rotation p q) : Route p q := fun h => Walk.perm (e h)

/-- A rule read from right to left. The left side is good because the rules are laws. -/
lemma Route.back (a : SRule q p) (g : MGood p → MGood q) : Route p q :=
  fun h => (Walk.rule a (g h)).symm

/-! ## Dropping the other copy -/

/-- The first copy is dropped after the two copies are exchanged. -/
lemma Route.o2 {d c : ℕ} (b : Copies d c) :
    Route (.un .ctr x (.wk (d::x) A p)) (p.readdress (dropCopy x c)) := by
  rcases b with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  swap; · exact Route.rule .o2
  intro h
  have two : commMap x (2::x) = 3::x := by
    rw [← commMap_symm_three x,Equiv.apply_symm_apply]
  have three : commMap x (3::x) = 2::x := by
    rw [← commMap_symm_two x,Equiv.apply_symm_apply]
  have hσ : ∀ y, p.Principals y → ∀ d, commMap x (d::y) = d :: commMap x y := by
    intro y hy d
    have hy' := h.not_principal_above (d := 2) (by simp [URule.digits])
      (show (MPT.wk (2::x) A p).Principals y from by simp [MPT.Principals,hy])
    refine stemMap_cons x commR y d (fun w hw => commR_append _ d ?_)
      (fun h => hy' (h ▸ List.suffix_cons d y))
    intro h0
    rw [List.reverse_eq_nil_iff] at h0
    subst h0
    exact hy' (by simp [hw])
  have e := Walk.perm (.ctrComm h)
  have g := e.good h
  simp only [MPT.readdress,two] at e g
  have s := (only_copy (c:=3) (.inl ⟨rfl,rfl⟩) h).1
  have s' := (only_copy (c:=2) (.inr ⟨rfl,rfl⟩) g).1
  refine e.trans ?_
  have k := Walk.rule .o2 g
  rw [readdress_twice] at k
  have pri (y) (o : p.Principals y) :
      (p.readdress (commMap x)).Principals (commMap x y) := by
    clear h e g s s' k hσ
    induction p <;> simp only [MPT.readdress,MPT.Principals,Equiv.apply_eq_iff_eq] at * <;> tauto
  rw [readdress_congr h.un.wk.1 (σ := dropCopy x 2 ∘ commMap x) (τ := dropCopy x 3) ?_ (drop_children h.un.wk s) ?_] at k
  · exact k
  · intro y o j
    simp only [Function.comp_apply,hσ y o j]
    exact drop_children g.un.wk s' _ (pri y o) j
  · intro z m
    change dropCopy x 2 (commMap x z) = dropCopy x 3 z
    by_cases f : x <:+ z
    · rw [s.only z m f,three]
      exact (drop_append x 2 []).trans (drop_append x 3 []).symm
    · rw [show commMap x z = z from by
        rw [Equiv.apply_eq_iff_eq_symm_apply,commMap_symm_of_not f],drop_out f,drop_out f]

/-! ## The unary rules with one input -/

/-- Fill the missing disjunct. -/
lemma Route.fillR : Route (.un (.or₀ B) x p) (.un .or₂ x (.wk (1::x) B p)) := by
  intro h
  have b := h.child_none h.un_seq 1
  simp [MPT.concl,unOp,URule.digits] at b
  obtain ⟨A,k⟩ := Option.ne_none_iff_exists'.mp
    (URule.input_ne_none h.1.2.1 (z:=0::x) (by simp [URule.digits]))
  apply Walk.symm
  apply Walk.rule .o3b
  refine h.build ⟨⟨h.un.1,b⟩,by simp [URule.seq,MPT.concl,addRoot,k],
    by simp [MPT.concl,addRoot,h.1.2.2]⟩ ?_
  funext y
  by_cases e : y = 1::x
  · simp [MPT.concl,e,b,unOp,URule.digits]
  simp [MPT.concl,addRoot,URule.seq,unOp,URule.digits,e,k]

lemma Route.fillL : Route (.un (.or₁ A) x p) (.un .or₂ x (.wk (0::x) A p)) := by
  intro h
  have b := h.child_none h.un_seq 0
  simp [MPT.concl,unOp,URule.digits] at b
  obtain ⟨B,k⟩ := Option.ne_none_iff_exists'.mp
    (URule.input_ne_none h.1.2.1 (z:=1::x) (by simp [URule.digits]))
  apply Walk.symm
  apply Walk.rule .o3a
  refine h.build ⟨⟨h.un.1,b⟩,by simp [URule.seq,MPT.concl,addRoot,k],
    by simp [MPT.concl,addRoot,h.1.2.2]⟩ ?_
  funext y
  by_cases e : y = 0::x
  · simp [MPT.concl,e,b,unOp,URule.digits]
  simp [MPT.concl,addRoot,URule.seq,unOp,URule.digits,e,k]

lemma Route.wun (b : y ∉ Inputs r x) :
    Route (.un r x (.wk y A p)) (.wk y A (.un r x p)) := by
  cases r with
  | or₂ => exact Route.rule (.wun (.inl rfl) b)
  | ctr => exact Route.rule (.wun (.inr rfl) b)
  | or₀ B =>
    intro h
    have d := h.apart_un b
    exact (((Route.fillR).trans (Route.rule .ww).un).trans
      ((Route.rule (.wun (.inl rfl) d)).trans (Route.rule .o3b).wk)) h
  | or₁ B =>
    intro h
    have d := h.apart_un b
    exact (((Route.fillL).trans (Route.rule .ww).un).trans
      ((Route.rule (.wun (.inl rfl) d)).trans (Route.rule .o3a).wk)) h

lemma Route.o3c : Route (.un (.or₀ B) x (.wk (0::x) A p)) (.wk x (.disj A B) p) :=
  ((Route.fillR).trans (Route.rule .ww).un).trans
    ((Route.rule .o3a).trans (Route.rule .o3d))

lemma Route.m2side (n : y ≠ x) : Route (.mark y (.un r x p)) (.un r x (.mark y p)) := by
  cases r with
  | or₂ => exact Route.rule (.m2side (.inl rfl) n)
  | ctr => exact Route.rule (.m2side (.inr rfl) n)
  | or₀ B =>
    intro h
    have d : y ≠ 1::x := h.mark_ne_child n 1
    exact ((Route.fillR.mark.trans (Route.rule (.m2side (.inl rfl) n))).trans
      ((Route.rule (.m2wk d)).un.trans (Route.rule .o3b))) h
  | or₁ B =>
    intro h
    have d : y ≠ 0::x := h.mark_ne_child n 0
    exact ((Route.fillL.mark.trans (Route.rule (.m2side (.inl rfl) n))).trans
      ((Route.rule (.m2wk d)).un.trans (Route.rule .o3a))) h

lemma Route.m2un : Route (.mark x (.un r x p)) (.un r x (marks (Inputs r x) p)) := by
  cases r with
  | or₂ => exact Route.rule (.m2un (.inl rfl))
  | ctr => exact Route.rule (.m2un (.inr rfl))
  | or₀ B =>
    exact (Route.fillR.mark.trans (Route.rule (.m2un (.inl rfl)))).trans
      (((Route.rule .m3).mark.trans (Route.rule (.m2wk (by simp)))).un.trans (Route.rule .o3b))
  | or₁ B =>
    exact (Route.fillL.mark.trans (Route.rule (.m2un (.inl rfl)))).trans
      (((Route.rule (.m2wk (by simp))).mark.trans (Route.rule .m3)).un.trans (Route.rule .o3a))

/-- The rule M1 is M3 followed by M6. -/
lemma Route.m1R : Route (.and x (.wk (0::x) A p) q) (.and x (.wk (0::x) A p) (.mark (1::x) q)) :=
  fun h => by
    have g : MGood (.and x (.mark (0::x) (.wk (0::x) A p)) q) := (law_m3_back h)
    exact ((Walk.rule .m3 g.and.1).symm.andL.trans (Walk.rule .m6R g)).trans
      (Walk.rule .m3 g.and.1).andL
lemma Route.m1L : Route (.and x p (.wk (1::x) B q)) (.and x (.mark (0::x) p) (.wk (1::x) B q)) :=
  fun h => by
    have g : MGood (.and x p (.mark (1::x) (.wk (1::x) B q))) := (law_m3_back' h)
    exact ((Walk.rule .m3 g.and.2).symm.andR.trans (Walk.rule .m6L g)).trans
      (Walk.rule .m3 g.and.2).andR

lemma Route.intoL (d : Indep y x) :
    Route (.wk y A (.and x p q)) (.and x (.wk y A p) q) := by
  intro h
  obtain ⟨l,b,c,e,f,_,_⟩ := h.wk.and_facts
  have n := h.1.2
  rw [and_concl_of_ne d.ne (d.ne_cons 0) (d.ne_cons 1),Option.or_eq_none_iff] at n
  apply Walk.symm
  apply Walk.rule (.wandL (d.ne_cons 0))
  refine h.build ⟨⟨h.wk.1.1,n.1⟩,h.wk.1.2.1,?_,b,?_,e,?_⟩ ?_
  · simp [MPT.concl,addRoot,(d.ne_cons 0).symm,l]
  · simp [MPT.concl,addRoot,d.ne.symm,c]
  · intro z
    by_cases k : z = y
    · exact .inr (k ▸ n.2)
    simpa [MPT.concl,addRoot,k] using f z
  funext z
  by_cases k : z = y
  · simp [MPT.concl,addRoot,andOp,k,d.ne,d.ne_cons]
  simp [MPT.concl,addRoot,andSeq,andV,andOp,k,(d.ne_cons 0).symm]

lemma Route.intoR (d : Indep y x) :
    Route (.wk y B (.and x p q)) (.and x p (.wk y B q)) := by
  intro h
  obtain ⟨l,b,c,e,f,_,_⟩ := h.wk.and_facts
  have n := h.1.2
  rw [and_concl_of_ne d.ne (d.ne_cons 0) (d.ne_cons 1),Option.or_eq_none_iff] at n
  apply Walk.symm
  apply Walk.rule (.wandR (d.ne_cons 1))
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

lemma Route.intoUn (d : Indep y x) :
    Route (.wk y A (.un r x p)) (.un r x (.wk y A p)) := by
  intro h
  have n := h.1.2
  simp only [MPT.concl,unOp_of_ne _ _ d.ne (d.not_mem_inputs r)] at n
  have c := r.seq_congr (x:=x) (Γ:=(MPT.wk y A p).concl) (Γ':=p.concl)
    (fun i _ => by simp [MPT.concl,addRoot,(d.ne_cons i).symm])
  apply Walk.symm
  apply Route.wun (d.not_mem_inputs r)
  refine h.build ⟨⟨h.wk.1.1,n⟩,by rw [c]; exact h.wk.1.2.1,
    by simp [MPT.concl,addRoot,d.ne.symm,h.wk.1.2.2]⟩ ?_
  funext z
  simp only [MPT.concl] at c ⊢
  rw [c]
  by_cases k : z = y
  · subst z; rw [unOp_of_ne _ _ d.ne (d.not_mem_inputs r)]; simp [addRoot]
  simp [addRoot,unOp,k]

lemma Route.kwL (d : Indep y x) :
    Route (K x A B (.wk y D p) q) (.wk y D (K x A B p q)) :=
  (Route.rule .ww).andL.trans (Route.rule (.wandL (d.ne_cons 0)))

lemma Route.kwR (d : Indep y x) :
    Route (K x A B p (.wk y D q)) (.wk y D (K x A B p q)) :=
  (Route.rule .ww).andR.trans (Route.rule (.wandR (d.ne_cons 1)))

lemma Route.pushKL (d : Indep y x) :
    Route (.wk y D (K x A B p q)) (K x A B (.wk y D p) q) :=
  (Route.intoL d).trans (Route.rule .ww).andL

lemma Route.pushKR (d : Indep y x) :
    Route (.wk y D (K x A B p q)) (K x A B p (.wk y D q)) :=
  (Route.intoR d).trans (Route.rule .ww).andR

lemma Route.kuL (d : Indep x y) :
    Route (K x A B (.un r y p) q) (.un r y (K x A B p q)) :=
  (Route.intoUn (deeper d (List.suffix_cons 0 _))).andL.trans (Route.perm (.andL d))

lemma Route.kuR (d : Indep x y) :
    Route (K x A B p (.un r y q)) (.un r y (K x A B p q)) :=
  (Route.intoUn (deeper d (List.suffix_cons 1 _))).andR.trans (Route.perm (.andR d))

lemma Route.ma00 (d : Indep x y) :
    Route (K x A B (.and y p q) t) (.and y (K x A B p t) q) :=
  (Route.intoL (deeper d (List.suffix_cons 0 _))).andL.trans
    (Route.perm (.aa00 d (by simp [MPT.concl,addRoot])))

lemma Route.ma01 (d : Indep x y) :
    Route (K x A B (.and y p q) t) (.and y p (K x A B q t)) :=
  (Route.intoR (deeper d (List.suffix_cons 0 _))).andL.trans
    (Route.perm (.aa01 d (by simp [MPT.concl,addRoot])))

lemma Route.ma10 (d : Indep x y) :
    Route (K x A B t (.and y p q)) (.and y (K x A B t p) q) :=
  (Route.intoL (deeper d (List.suffix_cons 1 _))).andR.trans
    (Route.perm (.aa10 d (by simp [MPT.concl,addRoot])))

lemma Route.ma11 (d : Indep x y) :
    Route (K x A B t (.and y p q)) (.and y p (K x A B t q)) :=
  (Route.intoR (deeper d (List.suffix_cons 1 _))).andR.trans
    (Route.perm (.aa11 d (by simp [MPT.concl,addRoot])))

lemma Route.kk00 (d : Indep x y) :
    Route (K x A B (K y D E p q) t) (K y D E (K x A B p t) q) :=
  (Route.ma00 d).trans (Route.kwL (deeper d.symm (List.suffix_cons 0 _))).andL

lemma Route.kk01 (d : Indep x y) :
    Route (K x A B (K y D E p q) t) (K y D E p (K x A B q t)) :=
  (Route.ma01 d).trans (Route.kwL (deeper d.symm (List.suffix_cons 1 _))).andR

lemma Walk.pad (e : Walk p q) (A B : Formula) (l : List Addr) :
    Walk (Marked.pad A B l p) (Marked.pad A B l q) := by
  induction l with
  | nil => exact e
  | cons _ _ ih => exact ih.wk

lemma perm_pad (a : l.Perm k) : Route (pad A B l p) (pad A B k p) := by
  induction a with
  | nil => exact fun _ => Walk.refl _
  | cons _ _ ih => exact ih.wk
  | swap => exact Route.rule .ww
  | trans _ _ i j => exact i.trans j

lemma Route.intoMark (n : y ≠ x) :
    Route (.wk y A (.mark x p)) (.mark x (.wk y A p)) := by
  intro h
  have a : MGood (.mark x (.wk y A p)) :=
    ⟨⟨⟨h.wk.1.1,h.1.2⟩,by simp [MPT.concl,addRoot,n.symm,h.wk.1.2]⟩, h.2⟩
  exact (Walk.rule (.m2wk n.symm) a).symm

end PWS.LKStar.Weak.Marked.Small
