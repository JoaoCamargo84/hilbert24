import ProofsWithoutSyntax.LKStarG11LiveMark

/-! # G11-b: the rules without M3, or without M6

`Slim b` has the rules of the family of 43 schemes for proofs without Mix, except that M3 occurs
only for `b = false` and the two rules M6 only for `b = true`. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Marked.Slim

open PWS.LKStar.Formula PWS.LKStar.Perm PWS.LKStar.MixFree
open PWS.LKStar.Weak.Marked.Free
open PWS.LKStar.Weak.Marked.Small (Plain Nrm kill hat growD growD_good drop_good concl_K)

variable {b b₀ : Bool} {Γ : ASeq} {p q t u v : MPT} {x y z w a c : Addr} {A B C D E F : Formula}
  {r : URule} {l k j : List Addr} {σ : Addr → Addr} {n m : ℕ}

/-- The rules. -/
inductive LRule (b : Bool) : MPT → MPT → Prop where
  | o2 {x : Addr} {A : Formula} {p : MPT} {d c : ℕ} (i : Copies d c) :
      LRule b (.un .ctr x (.wk (d::x) A p)) (p.readdress (dropCopy x c))
  | ww {x y : Addr} {A B : Formula} {p : MPT} :
      LRule b (.wk y B (.wk x A p)) (.wk x A (.wk y B p))
  | wun {x y : Addr} {A : Formula} {r : URule} {p : MPT} (i : y ∉ Inputs r x) :
      LRule b (.un r x (.wk y A p)) (.wk y A (.un r x p))
  | wandL {x y : Addr} {A : Formula} {p q : MPT} (i : y ≠ 0::x) :
      LRule b (.and x (.wk y A p) q) (.wk y A (.and x p q))
  | wandR {x y : Addr} {B : Formula} {p q : MPT} (i : y ≠ 1::x) :
      LRule b (.and x p (.wk y B q)) (.wk y B (.and x p q))
  | o3a {x : Addr} {A : Formula} {p : MPT} :
      LRule b (.un .or₂ x (.wk (0::x) A p)) (.un (.or₁ A) x p)
  | o3b {x : Addr} {B : Formula} {p : MPT} :
      LRule b (.un .or₂ x (.wk (1::x) B p)) (.un (.or₀ B) x p)
  | o3c {x : Addr} {A B : Formula} {p : MPT} :
      LRule b (.un (.or₀ B) x (.wk (0::x) A p)) (.wk x (.disj A B) p)
  | o3d {x : Addr} {A B : Formula} {p : MPT} :
      LRule b (.un (.or₁ A) x (.wk (1::x) B p)) (.wk x (.disj A B) p)
  | m2un {x : Addr} {r : URule} {p : MPT} :
      LRule b (.mark x (.un r x p)) (.un r x (marks (Inputs r x) p))
  | m2side {x y : Addr} {r : URule} {p : MPT} (n : y ≠ x) :
      LRule b (.mark y (.un r x p)) (.un r x (.mark y p))
  | m2wk {x y : Addr} {A : Formula} {p : MPT} (n : y ≠ x) :
      LRule b (.mark y (.wk x A p)) (.wk x A (.mark y p))
  | m2and {x : Addr} {p q : MPT} :
      LRule b (.mark x (.and x p q)) (.and x (.mark (0::x) p) (.mark (1::x) q))
  | m2andL {x y : Addr} {p q : MPT} (a : p.concl y ≠ none) (n : y ≠ 0::x) :
      LRule b (.mark y (.and x p q)) (.and x (.mark y p) q)
  | m2andR {x y : Addr} {p q : MPT} (a : q.concl y ≠ none) (n : y ≠ 1::x) :
      LRule b (.mark y (.and x p q)) (.and x p (.mark y q))
  | m2comm {x y : Addr} {p : MPT} : LRule b (.mark y (.mark x p)) (.mark x (.mark y p))
  | m2idem {x : Addr} {p : MPT} : LRule b (.mark x (.mark x p)) (.mark x p)
  | m1R {x : Addr} {A : Formula} {p q : MPT} :
      LRule b (.and x (.wk (0::x) A p) q) (.and x (.wk (0::x) A p) (.mark (1::x) q))
  | m1L {x : Addr} {B : Formula} {p q : MPT} :
      LRule b (.and x p (.wk (1::x) B q)) (.and x (.mark (0::x) p) (.wk (1::x) B q))
  | flip {x y : Addr} {n : ℕ} : LRule b (.mark y (.ax x y n)) (dax x y n)
  | exch {a c x y : Addr} {m n : ℕ} :
      LRule b (.wk a (.lit m false) (.wk c (.lit m true) (dax x y n)))
        (.wk x (.lit n false) (.wk y (.lit n true) (dax a c m)))
  | exchange {x y : Addr} {A B D E : Formula} {p q : MPT} :
      LRule b (.wk x (.conj A B) (K y D E p q)) (.wk y (.conj D E) (K x A B p q))
  | swap {x : Addr} {A B : Formula} {p q : MPT} : LRule b (K x A B p q) (K x A B q p)
  | drop {x a c : Addr} {A B : Formula} {n : ℕ} {p : MPT} :
      LRule b (K x A B (dax a c n) p)
        (.wk x (.conj A B) (.wk a (.lit n false) (.wk c (.lit n true) p)))
  | m3 {x : Addr} {A : Formula} {p : MPT} (i : b = false) :
      LRule b (.mark x (.wk x A p)) (.wk x A p)
  | m6R {x : Addr} {p q : MPT} (i : b = true) :
      LRule b (.and x (.mark (0::x) p) q) (.and x (.mark (0::x) p) (.mark (1::x) q))
  | m6L {x : Addr} {p q : MPT} (i : b = true) :
      LRule b (.and x p (.mark (1::x) q)) (.and x (.mark (0::x) p) (.mark (1::x) q))

lemma LRule.old (s : LRule b p q) (h : MGood p) : FreeMF.GStep p q := by
  cases s with
  | o2 i => exact .free (.rule (.o2 i) h)
  | ww => exact .free (.rule .ww h)
  | wun i => exact .free (.rule (.wun i) h)
  | wandL i => exact .free (.rule (.wandL i) h)
  | wandR i => exact .free (.rule (.wandR i) h)
  | o3a => exact .free (.rule .o3a h)
  | o3b => exact .free (.rule .o3b h)
  | o3c => exact .free (.rule .o3c h)
  | o3d => exact .free (.rule .o3d h)
  | m2un => exact .free (.rule .m2un h)
  | m2side n => exact .free (.rule (.m2side n) h)
  | m2wk n => exact .free (.rule (.m2wk n) h)
  | m2and => exact .free (.rule .m2and h)
  | m2andL a n => exact .free (.rule (.m2andL a n) h)
  | m2andR a n => exact .free (.rule (.m2andR a n) h)
  | m2comm => exact .free (.rule .m2comm h)
  | m2idem => exact .free (.rule .m2idem h)
  | m1R => exact .free (.rule .m1R h)
  | m1L => exact .free (.rule .m1L h)
  | flip => exact .free (.rule .flip h)
  | exch => exact .free (.rule .exch h)
  | exchange => exact .exchange h
  | swap => exact .swap h
  | drop => exact .absorb h
  | m3 => exact .free (.rule .m3 h)
  | m6R => exact .free (.rule .m6R h)
  | m6L => exact .free (.rule .m6L h)

lemma LRule.mixes (s : LRule b p q) : mMixes p = mMixes q := by
  cases s <;> simp [mMixes,Small.mMixes_marks,mMixes_addr,K,dax,Nat.add_comm]

/-- One rule or rotation in a marked context. -/
inductive LStep (b : Bool) : MPT → MPT → Prop where
  | rule {p q : MPT} : LRule b p q → MGood p → LStep b p q
  | perm {p q : MPT} : Rotation p q → LStep b p q
  | ctx {p q : MPT} (C : Context) : LStep b p q → LStep b (C.plug p) (C.plug q)

lemma LStep.old (s : LStep b p q) : FreeMF.GStep p q := by
  induction s with
  | rule m h => exact m.old h
  | perm m => exact .free (.perm m)
  | ctx C _ i => exact .ctx C i

lemma LStep.mixes (s : LStep b p q) : mMixes p = mMixes q := by
  induction s with
  | rule m _ => exact m.mixes
  | perm m => exact m.counts.1
  | @ctx p q C _ i => rw [(C.counts (p:=p)).1,(C.counts (p:=q)).1,i]

def Walk (b : Bool) : MPT → MPT → Prop := Relation.EqvGen (LStep b)

namespace Walk

lemma one (e : LStep b p q) : Walk b p q := .rel _ _ e
lemma refl (p : MPT) : Walk b p p := Relation.EqvGen.refl _
lemma of_eq (e : p = q) : Walk b p q := e ▸ refl p
lemma symm (e : Walk b p q) : Walk b q p := Relation.EqvGen.symm _ _ e
lemma trans (e : Walk b p q) (a : Walk b q t) : Walk b p t := Relation.EqvGen.trans _ _ _ e a

lemma old (e : Walk b p q) : FreeMF.Walk p q := by
  induction e with
  | rel _ _ h => exact .one h.old h.mixes
  | refl => exact .refl _
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j

lemma good (e : Walk b p q) (h : MGood p) : MGood q := e.old.good h
lemma concl (e : Walk b p q) : p.concl = q.concl := e.old.concl

lemma ctx (C : Context) (e : Walk b p q) : Walk b (C.plug p) (C.plug q) := by
  induction e with
  | rel a b m => exact one (.ctx C m)
  | refl => exact refl _
  | symm _ _ _ i => exact symm i
  | trans _ _ _ _ _ i j => exact trans i j

lemma wk (e : Walk b p q) : Walk b (.wk x A p) (.wk x A q) := e.ctx (.wk x A .hole)
lemma un (e : Walk b p q) : Walk b (.un r x p) (.un r x q) := e.ctx (.un r x .hole)
lemma mark (e : Walk b p q) : Walk b (.mark x p) (.mark x q) := e.ctx (.mark x .hole)
lemma andL (e : Walk b p q) : Walk b (.and x p t) (.and x q t) := e.ctx (.andL x .hole t)
lemma andR (e : Walk b p q) : Walk b (.and x t p) (.and x t q) := e.ctx (.andR x t .hole)
lemma kL (e : Walk b p q) : Walk b (K x A B p t) (K x A B q t) := e.wk.andL
lemma kR (e : Walk b p q) : Walk b (K x A B t p) (K x A B t q) := e.wk.andR
lemma perm (a : Rotation p q) : Walk b p q := one (.perm a)
lemma rule (a : LRule b p q) (h : MGood p) : Walk b p q := one (.rule a h)

end Walk

/-- Calculations requiring just well-formedness of the displayed source. -/
def Route (b : Bool) (p q : MPT) := MGood p → Walk b p q

lemma Route.trans (e : Route b p q) (a : Route b q t) : Route b p t :=
  fun h => (e h).trans (a ((e h).good h))
lemma Route.ctx (C : Context) (e : Route b p q) : Route b (C.plug p) (C.plug q) :=
  fun h => (e (Context.good h)).ctx C
lemma Route.wk (e : Route b p q) : Route b (.wk x A p) (.wk x A q) := e.ctx (.wk x A .hole)
lemma Route.un (e : Route b p q) : Route b (.un r x p) (.un r x q) := e.ctx (.un r x .hole)
lemma Route.mark (e : Route b p q) : Route b (.mark x p) (.mark x q) := e.ctx (.mark x .hole)
lemma Route.andL (e : Route b p q) : Route b (.and x p t) (.and x q t) := e.ctx (.andL x .hole t)
lemma Route.andR (e : Route b p q) : Route b (.and x t p) (.and x t q) := e.ctx (.andR x t .hole)
lemma Route.kL (e : Route b p q) : Route b (K x A B p t) (K x A B q t) := e.wk.andL
lemma Route.kR (e : Route b p q) : Route b (K x A B t p) (K x A B t q) := e.wk.andR
lemma Route.rule (a : LRule b p q) : Route b p q := fun h => Walk.rule a h
lemma Route.perm (e : MGood p → Rotation p q) : Route b p q := fun h => Walk.perm (e h)

/-- A rule read from right to left. -/
lemma Route.back (a : LRule b q p) (g : MGood p → MGood q) : Route b p q :=
  fun h => (Walk.rule a (g h)).symm

lemma Route.undrop : Route b
    (.wk x (.conj A B) (.wk a (.lit n false) (.wk c (.lit n true) p))) (K x A B (dax a c n) p) :=
  Route.back .drop drop_good

lemma Route.intoL (d : Indep y x) :
    Route b (.wk y A (.and x p q)) (.and x (.wk y A p) q) := by
  intro h
  obtain ⟨l,g₁,c,e,f,_,_⟩ := h.wk.and_facts
  have n := h.1.2
  rw [and_concl_of_ne d.ne (d.ne_cons 0) (d.ne_cons 1),Option.or_eq_none_iff] at n
  apply Walk.symm
  apply Walk.rule (.wandL (d.ne_cons 0))
  refine h.build ⟨⟨h.wk.1.1,n.1⟩,h.wk.1.2.1,?_,g₁,?_,e,?_⟩ ?_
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
    Route b (.wk y B (.and x p q)) (.and x p (.wk y B q)) := by
  intro h
  obtain ⟨l,g₁,c,e,f,_,_⟩ := h.wk.and_facts
  have n := h.1.2
  rw [and_concl_of_ne d.ne (d.ne_cons 0) (d.ne_cons 1),Option.or_eq_none_iff] at n
  apply Walk.symm
  apply Walk.rule (.wandR (d.ne_cons 1))
  refine h.build ⟨h.wk.1.1,⟨h.wk.1.2.1,n.2⟩,l,?_,c,?_,?_⟩ ?_
  · simp [MPT.concl,addRoot,(d.ne_cons 1).symm,g₁]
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
    Route b (.wk y A (.un r x p)) (.un r x (.wk y A p)) := by
  intro h
  have n := h.1.2
  simp only [MPT.concl,unOp_of_ne _ _ d.ne (d.not_mem_inputs r)] at n
  have c := r.seq_congr (x:=x) (Γ:=(MPT.wk y A p).concl) (Γ':=p.concl)
    (fun i _ => by simp [MPT.concl,addRoot,(d.ne_cons i).symm])
  apply Walk.symm
  apply Walk.rule (.wun (d.not_mem_inputs r))
  refine h.build ⟨⟨h.wk.1.1,n⟩,by rw [c]; exact h.wk.1.2.1,
    by simp [MPT.concl,addRoot,d.ne.symm,h.wk.1.2.2]⟩ ?_
  funext z
  simp only [MPT.concl] at c ⊢
  rw [c]
  by_cases k : z = y
  · subst z; rw [unOp_of_ne _ _ d.ne (d.not_mem_inputs r)]; simp [addRoot]
  simp [addRoot,unOp,k]

lemma Route.kwL (d : Indep y x) :
    Route b (K x A B (.wk y D p) q) (.wk y D (K x A B p q)) :=
  (Route.rule .ww).andL.trans (Route.rule (.wandL (d.ne_cons 0)))

lemma Route.kwR (d : Indep y x) :
    Route b (K x A B p (.wk y D q)) (.wk y D (K x A B p q)) :=
  (Route.rule .ww).andR.trans (Route.rule (.wandR (d.ne_cons 1)))

lemma Route.pushKL (d : Indep y x) :
    Route b (.wk y D (K x A B p q)) (K x A B (.wk y D p) q) :=
  (Route.intoL d).trans (Route.rule .ww).andL

lemma Route.pushKR (d : Indep y x) :
    Route b (.wk y D (K x A B p q)) (K x A B p (.wk y D q)) :=
  (Route.intoR d).trans (Route.rule .ww).andR

lemma Route.kuL (d : Indep x y) :
    Route b (K x A B (.un r y p) q) (.un r y (K x A B p q)) :=
  (Route.intoUn (deeper d (List.suffix_cons 0 _))).andL.trans (Route.perm (.andL d))

lemma Route.kuR (d : Indep x y) :
    Route b (K x A B p (.un r y q)) (.un r y (K x A B p q)) :=
  (Route.intoUn (deeper d (List.suffix_cons 1 _))).andR.trans (Route.perm (.andR d))

lemma Route.ma00 (d : Indep x y) :
    Route b (K x A B (.and y p q) t) (.and y (K x A B p t) q) :=
  (Route.intoL (deeper d (List.suffix_cons 0 _))).andL.trans
    (Route.perm (.aa00 d (by simp [MPT.concl,addRoot])))

lemma Route.ma01 (d : Indep x y) :
    Route b (K x A B (.and y p q) t) (.and y p (K x A B q t)) :=
  (Route.intoR (deeper d (List.suffix_cons 0 _))).andL.trans
    (Route.perm (.aa01 d (by simp [MPT.concl,addRoot])))

lemma Route.ma10 (d : Indep x y) :
    Route b (K x A B t (.and y p q)) (.and y (K x A B t p) q) :=
  (Route.intoL (deeper d (List.suffix_cons 1 _))).andR.trans
    (Route.perm (.aa10 d (by simp [MPT.concl,addRoot])))

lemma Route.ma11 (d : Indep x y) :
    Route b (K x A B t (.and y p q)) (.and y p (K x A B t q)) :=
  (Route.intoR (deeper d (List.suffix_cons 1 _))).andR.trans
    (Route.perm (.aa11 d (by simp [MPT.concl,addRoot])))

lemma Route.kk00 (d : Indep x y) :
    Route b (K x A B (K y D E p q) t) (K y D E (K x A B p t) q) :=
  (Route.ma00 d).trans (Route.kwL (deeper d.symm (List.suffix_cons 0 _))).andL

lemma Route.kk01 (d : Indep x y) :
    Route b (K x A B (K y D E p q) t) (K y D E p (K x A B q t)) :=
  (Route.ma01 d).trans (Route.kwL (deeper d.symm (List.suffix_cons 1 _))).andR

lemma Walk.pad (e : Walk b p q) (A B : Formula) (l : List Addr) :
    Walk b (Marked.pad A B l p) (Marked.pad A B l q) := by
  induction l with
  | nil => exact e
  | cons _ _ ih => exact ih.wk

lemma perm_pad (a : l.Perm k) : Route b (pad A B l p) (pad A B k p) := by
  induction a with
  | nil => exact fun _ => Walk.refl _
  | cons _ _ ih => exact ih.wk
  | swap => exact Route.rule .ww
  | trans _ _ i j => exact i.trans j

lemma Route.intoMark (n : y ≠ x) :
    Route b (.wk y A (.mark x p)) (.mark x (.wk y A p)) := by
  intro h
  have a : MGood (.mark x (.wk y A p)) :=
    ⟨⟨⟨h.wk.1.1,h.1.2⟩,by simp [MPT.concl,addRoot,n.symm,h.wk.1.2]⟩, h.2⟩
  exact (Walk.rule (.m2wk n.symm) a).symm

/-- Fill the missing disjunct. -/
lemma Route.fillR : Route b (.un (.or₀ B) x p) (.un .or₂ x (.wk (1::x) B p)) := by
  intro h
  have g := h.child_none h.un_seq 1
  simp [MPT.concl,unOp,URule.digits] at g
  obtain ⟨A,k⟩ := Option.ne_none_iff_exists'.mp
    (URule.input_ne_none h.1.2.1 (z:=0::x) (by simp [URule.digits]))
  apply Walk.symm
  apply Walk.rule .o3b
  refine h.build ⟨⟨h.un.1,g⟩,by simp [URule.seq,MPT.concl,addRoot,k],
    by simp [MPT.concl,addRoot,h.1.2.2]⟩ ?_
  funext y
  by_cases e : y = 1::x
  · simp [MPT.concl,e,g,unOp,URule.digits]
  simp [MPT.concl,addRoot,URule.seq,unOp,URule.digits,e,k]

lemma Route.fillL : Route b (.un (.or₁ A) x p) (.un .or₂ x (.wk (0::x) A p)) := by
  intro h
  have g := h.child_none h.un_seq 0
  simp [MPT.concl,unOp,URule.digits] at g
  obtain ⟨B,k⟩ := Option.ne_none_iff_exists'.mp
    (URule.input_ne_none h.1.2.1 (z:=1::x) (by simp [URule.digits]))
  apply Walk.symm
  apply Walk.rule .o3a
  refine h.build ⟨⟨h.un.1,g⟩,by simp [URule.seq,MPT.concl,addRoot,k],
    by simp [MPT.concl,addRoot,h.1.2.2]⟩ ?_
  funext y
  by_cases e : y = 0::x
  · simp [MPT.concl,e,g,unOp,URule.digits]
  simp [MPT.concl,addRoot,URule.seq,unOp,URule.digits,e,k]

lemma Route.fillBoth : Route b (.wk x (.disj A B) p)
    (.un .or₂ x (.wk (1::x) B (.wk (0::x) A p))) := by
  intro h
  have n := apart_none (h.apart.down 0)
  have w : MGood (.un (.or₀ B) x (.wk (0::x) A p)) := by
    refine h.build ⟨⟨h.wk.1,n⟩,by simp [URule.seq,MPT.concl,addRoot],
      by simp [MPT.concl,addRoot,h.1.2]⟩ ?_
    funext y
    by_cases e : y = 0::x
    · simp [MPT.concl,e,addRoot,unOp,URule.digits,n]
    simp [MPT.concl,addRoot,URule.seq,unOp,URule.digits,e]
  exact (Route.rule .o3c w).symm.trans (Route.fillR w)

/-! ## Weakened copies -/

/-- Contract a formula with a weakened copy of itself. -/
lemma double_wk :
    Route b (.un .ctr x (.wk (2::x) A (.wk (3::x) A p)))
      (.wk x A p) := by
  intro h
  have a := (only_copy (c:=3) (.inl ⟨rfl,rfl⟩) h).1
  have e := Route.rule (b:=b) (.o2 (c:=3) (.inl ⟨rfl,rfl⟩)) h
  have d : Apart x p.concl := by
    intro y m
    have n : y ≠ 3::x := by rintro rfl; exact m h.un.wk.1.2
    have k : (MPT.wk (3::x) A p).concl y ≠ none := by simp [MPT.concl,addRoot,n,m]
    exact ⟨fun f => n (a.only _ k f),fun f => n (h.un.wk.2 _ _ k a.main
      (f.trans (List.suffix_cons _ _)))⟩
  simp only [MPT.readdress,show dropCopy x 3 (3::x) = x from drop_append x 3 [],
    fixed_outside h.un.wk.wk d (σ:=dropCopy x 3) (fun _ a => drop_out a.1)] at e
  exact e

lemma walk_growD (h : MGood (dax a c n)) : Walk b₀ (growD a c n) (dax a c n) := by
  have g := growD_good h
  have ab : a ≠ c := h.1.1
  have ia : Indep a c := roots_indep h.2 (by simp [dax,MPT.concl,axOp])
    (by simp [dax,MPT.concl,axOp,ab.symm]) ab
  have e₁ := (Walk.rule (b:=b₀) .ww g.un.un).un (r := .ctr) (x := c)
  have g₁ := e₁.good g.un
  have e₂ := Route.rule (b:=b₀) (.o2 (.inl ⟨rfl,rfl⟩)) g₁
  have r₂ : (MPT.wk (2::a) (.lit n false) (dax (3::a) (3::c) n)).readdress (dropCopy c 3) =
      .wk (2::a) (.lit n false) (dax (3::a) c n) := by
    simp [MPT.readdress,dax,show dropCopy c 3 (3::c) = c from drop_append c 3 [],
      drop_out (deeperR ia.symm 2).1,drop_out (deeperR ia.symm 3).1]
  rw [r₂] at e₂
  have e₃ := (e₁.trans e₂).un (r := .ctr) (x := a)
  have g₃ := e₃.good g
  have e₄ := Route.rule (b:=b₀) (.o2 (.inl ⟨rfl,rfl⟩)) g₃
  have r₄ : (dax (3::a) c n).readdress (dropCopy a 3) = dax a c n := by
    simp [MPT.readdress,dax,show dropCopy a 3 (3::a) = a from drop_append a 3 [],drop_out ia.1]
  rw [r₄] at e₄
  exact e₃.trans e₄

end PWS.LKStar.Weak.Marked.Slim
