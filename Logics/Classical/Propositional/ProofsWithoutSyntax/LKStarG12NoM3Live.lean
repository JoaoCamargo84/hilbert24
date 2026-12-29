import ProofsWithoutSyntax.LKStarG11NoM3
import ProofsWithoutSyntax.LKStarG12Kept

/-! # c3: M3 is redundant, first part

The proof is the one of G11-b with a case for Mix. Marks are kept on axioms only. This file moves a
mark to the axioms without M3 (`push_live`), unless there is only a weakening above it (`expose`). -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.NoM3

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Weak (addRoot)
open PWS.LKStar.Weak.Marked PWS.LKStar.MixFree
open PWS.LKStar.Weak.Marked.Free
open PWS.LKStar.Weak.Marked.Small (kill hat kill_congr occurs_kill concl_kill)
open PWS.LKStar.Weak.Marked.Slim (Gone Hot size concl_wk_self concl_wk_ne gone_kill gone_of_absent
  gone_iff leg_ax)
open PWS.LKStar.Syn hiding Frame Schema.Step
open PWS.LKStar.Syn.Need (Nm R sch)
open PWS.LKStar.G12.Erase (Real sch_injective real_mem)

variable {p q s t u v : MPT} {x y z w : Addr} {A B C D E F : Formula} {r : URule}
  {f g : Addr → Prop} {n m d c : ℕ}

/-- The schemes without M3. -/
def rest : List Schema := linear.erase (sch .m3)

lemma rest_sub : rest ⊆ linear := List.erase_subset

/-- The rules. -/
inductive Rule : MPT → MPT → Prop where
  | o2 {x : Addr} {A : Formula} {p : MPT} {d c : ℕ} (i : Copies d c) :
      Rule (.un .ctr x (.wk (d::x) A p)) (p.readdress (dropCopy x c))
  | ww {x y : Addr} {A B : Formula} {p : MPT} :
      Rule (.wk y B (.wk x A p)) (.wk x A (.wk y B p))
  | wun {x y : Addr} {A : Formula} {r : URule} {p : MPT} (i : y ∉ Inputs r x) :
      Rule (.un r x (.wk y A p)) (.wk y A (.un r x p))
  | wandL {x y : Addr} {A : Formula} {p q : MPT} (i : y ≠ 0::x) :
      Rule (.and x (.wk y A p) q) (.wk y A (.and x p q))
  | wandR {x y : Addr} {B : Formula} {p q : MPT} (i : y ≠ 1::x) :
      Rule (.and x p (.wk y B q)) (.wk y B (.and x p q))
  | o3a {x : Addr} {A : Formula} {p : MPT} :
      Rule (.un .or₂ x (.wk (0::x) A p)) (.un (.or₁ A) x p)
  | o3b {x : Addr} {B : Formula} {p : MPT} :
      Rule (.un .or₂ x (.wk (1::x) B p)) (.un (.or₀ B) x p)
  | o3c {x : Addr} {A B : Formula} {p : MPT} :
      Rule (.un (.or₀ B) x (.wk (0::x) A p)) (.wk x (.disj A B) p)
  | o3d {x : Addr} {A B : Formula} {p : MPT} :
      Rule (.un (.or₁ A) x (.wk (1::x) B p)) (.wk x (.disj A B) p)
  | m2un {x : Addr} {r : URule} {p : MPT} :
      Rule (.mark x (.un r x p)) (.un r x (marks (Inputs r x) p))
  | m2side {x y : Addr} {r : URule} {p : MPT} (n : y ≠ x) :
      Rule (.mark y (.un r x p)) (.un r x (.mark y p))
  | m2wk {x y : Addr} {A : Formula} {p : MPT} (n : y ≠ x) :
      Rule (.mark y (.wk x A p)) (.wk x A (.mark y p))
  | m2and {x : Addr} {p q : MPT} :
      Rule (.mark x (.and x p q)) (.and x (.mark (0::x) p) (.mark (1::x) q))
  | m2andL {x y : Addr} {p q : MPT} (a : p.concl y ≠ none) (n : y ≠ 0::x) :
      Rule (.mark y (.and x p q)) (.and x (.mark y p) q)
  | m2andR {x y : Addr} {p q : MPT} (a : q.concl y ≠ none) (n : y ≠ 1::x) :
      Rule (.mark y (.and x p q)) (.and x p (.mark y q))
  | wmixL {x : Addr} {A : Formula} {p q : MPT} : Rule (.mix (.wk x A p) q) (.wk x A (.mix p q))
  | wmixR {x : Addr} {A : Formula} {p q : MPT} : Rule (.mix p (.wk x A q)) (.wk x A (.mix p q))
  | m2mixL {y : Addr} {p q : MPT} (a : p.concl y ≠ none) :
      Rule (.mark y (.mix p q)) (.mix (.mark y p) q)
  | m2mixR {y : Addr} {p q : MPT} (a : q.concl y ≠ none) :
      Rule (.mark y (.mix p q)) (.mix p (.mark y q))
  | o4 {x : Addr} {A B : Formula} {p q : MPT} : Rule (K x A B p q) (.wk x (.conj A B) (.mix p q))
  | absorb {x y : Addr} {n : ℕ} {p : MPT} :
      Rule (.mix p (dax x y n)) (.wk x (.lit n false) (.wk y (.lit n true) p))
  | m2comm {x y : Addr} {p : MPT} : Rule (.mark y (.mark x p)) (.mark x (.mark y p))
  | m2idem {x : Addr} {p : MPT} : Rule (.mark x (.mark x p)) (.mark x p)
  | m1R {x : Addr} {A : Formula} {p q : MPT} :
      Rule (.and x (.wk (0::x) A p) q) (.and x (.wk (0::x) A p) (.mark (1::x) q))
  | m1L {x : Addr} {B : Formula} {p q : MPT} :
      Rule (.and x p (.wk (1::x) B q)) (.and x (.mark (0::x) p) (.wk (1::x) B q))
  | flip {x y : Addr} {n : ℕ} : Rule (.mark y (.ax x y n)) (dax x y n)
  | m6R {x : Addr} {p q : MPT} :
      Rule (.and x (.mark (0::x) p) q) (.and x (.mark (0::x) p) (.mark (1::x) q))
  | m6L {x : Addr} {p q : MPT} :
      Rule (.and x p (.mark (1::x) q)) (.and x (.mark (0::x) p) (.mark (1::x) q))

/-- A path of schemes and rotations without M3. -/
def V (p q : MPT) : Prop := Erase.Walk rest p q

namespace V

lemma refl (p : MPT) : V p p := Erase.Walk.refl p
lemma of_eq (e : p = q) : V p q := e ▸ refl p
lemma symm (e : V p q) : V q p := Erase.Walk.symm e
lemma trans (e : V p q) (a : V q t) : V p t := Erase.Walk.trans e a
lemma good (e : V p q) (h : MGood p) : MGood q := (e.old rest_sub).good h
lemma concl (e : V p q) : p.concl = q.concl := by
  have := (Erase.Walk.old rest_sub e)
  exact this.structural.2
lemma ctx (C : Context) (e : V p q) : V (C.plug p) (C.plug q) := Erase.Walk.ctx C e
lemma wk (e : V p q) : V (.wk x A p) (.wk x A q) := e.ctx (.wk x A .hole)
lemma un (e : V p q) : V (.un r x p) (.un r x q) := e.ctx (.un r x .hole)
lemma mark (e : V p q) : V (.mark x p) (.mark x q) := e.ctx (.mark x .hole)
lemma andL (e : V p q) : V (.and x p t) (.and x q t) := e.ctx (.andL x .hole t)
lemma andR (e : V p q) : V (.and x t p) (.and x t q) := e.ctx (.andR x t .hole)
lemma mixL (e : V p q) : V (.mix p t) (.mix q t) := e.ctx (.mixL .hole t)
lemma mixR (e : V p q) : V (.mix t p) (.mix t q) := e.ctx (.mixR t .hole)
lemma perm (a : Rotation p q) : V p q := Erase.Walk.perm a

lemma scheme {n : Nm} (o : Real n) (e : n ≠ .m3) (m : R n p q) (h : MGood p) : V p q :=
  Erase.Walk.rule ((List.mem_erase_of_ne fun e' => e (sch_injective e')).mpr (real_mem o)) rest_sub m h

lemma rule (a : Rule p q) (h : MGood p) : V p q := by
  have go {n : Nm} {p q : MPT} (m : R n p q) (h : MGood p) (o : Real n := by simp [Real])
      (e : n ≠ .m3 := by simp) : V p q := scheme o e m h
  cases a with
  | o2 i => rcases i with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩; exacts [go .o2a h,go .o2b h]
  | ww => exact go .ww h
  | @wun x y A r p i =>
    cases r with
    | or₀ B => exact go (.wun_or0 i) h
    | or₁ B => exact go (.wun_or1 i) h
    | or₂ => exact go (.wun_or2 i) h
    | ctr => exact go (.wun_ctr i) h
  | wandL i => exact go (.wandL i) h
  | wandR i => exact go (.wandR i) h
  | o3a => exact go .o3a h
  | o3b => exact go .o3b h
  | o3c => exact go .o3c h
  | o3d => exact go .o3d h
  | @m2un x r p =>
    cases r with
    | or₀ B => exact go .m2un_or0 h
    | or₁ B => exact go .m2un_or1 h
    | or₂ => exact go .m2un_or2 h
    | ctr => exact go .m2un_ctr h
  | @m2side x y r p n =>
    cases r with
    | or₀ B => exact go (.m2side_or0 n) h
    | or₁ B => exact go (.m2side_or1 n) h
    | or₂ => exact go (.m2side_or2 n) h
    | ctr => exact go (.m2side_ctr n) h
  | m2wk n => exact go (.m2wk n) h
  | m2and => exact go .m2and h
  | m2andL a n => exact go (.m2andL a n) h
  | m2andR a n => exact go (.m2andR a n) h
  | wmixL => exact go .wmixL h
  | wmixR => exact go .wmixR h
  | m2mixL a => exact go (.m2mixL a) h
  | m2mixR a => exact go (.m2mixR a) h
  | o4 => exact go .o4 h
  | absorb =>
    have e := perm (.mixComm h)
    exact e.trans (go .absorb (e.good h))
  | m2comm => exact go .m2comm h
  | m2idem => exact go .m2idem h
  | m1R => exact go .m1R h
  | m1L => exact go .m1L h
  | flip => exact go .flip h
  | m6R => exact go .m6R h
  | m6L => exact go .m6L h

end V

def Go (p q : MPT) := MGood p → V p q

lemma Go.rule (a : Rule p q) : Go p q := fun h => V.rule a h

lemma Go.intoMark (n : y ≠ x) :
    Go (.wk y A (.mark x p)) (.mark x (.wk y A p)) := by
  intro h
  have a : MGood (.mark x (.wk y A p)) :=
    ⟨⟨⟨h.wk.1.1,h.1.2⟩,by simp [MPT.concl,addRoot,n.symm,h.wk.1.2]⟩, h.2⟩
  exact (V.rule (.m2wk n.symm) a).symm

/-- Fill the missing disjunct. -/
lemma Go.fillR : Go (.un (.or₀ B) x p) (.un .or₂ x (.wk (1::x) B p)) := by
  intro h
  have g := h.child_none h.un_seq 1
  simp [MPT.concl,unOp,URule.digits] at g
  obtain ⟨A,k⟩ := Option.ne_none_iff_exists'.mp
    (URule.input_ne_none h.1.2.1 (z:=0::x) (by simp [URule.digits]))
  apply V.symm
  apply V.rule .o3b
  refine h.build ⟨⟨h.un.1,g⟩,by simp [URule.seq,MPT.concl,addRoot,k],
    by simp [MPT.concl,addRoot,h.1.2.2]⟩ ?_
  funext y
  by_cases e : y = 1::x
  · simp [MPT.concl,e,g,unOp,URule.digits]
  simp [MPT.concl,addRoot,URule.seq,unOp,URule.digits,e,k]

lemma Go.fillL : Go (.un (.or₁ A) x p) (.un .or₂ x (.wk (0::x) A p)) := by
  intro h
  have g := h.child_none h.un_seq 0
  simp [MPT.concl,unOp,URule.digits] at g
  obtain ⟨B,k⟩ := Option.ne_none_iff_exists'.mp
    (URule.input_ne_none h.1.2.1 (z:=1::x) (by simp [URule.digits]))
  apply V.symm
  apply V.rule .o3a
  refine h.build ⟨⟨h.un.1,g⟩,by simp [URule.seq,MPT.concl,addRoot,k],
    by simp [MPT.concl,addRoot,h.1.2.2]⟩ ?_
  funext y
  by_cases e : y = 0::x
  · simp [MPT.concl,e,g,unOp,URule.digits]
  simp [MPT.concl,addRoot,URule.seq,unOp,URule.digits,e,k]

lemma double_wk :
    Go (.un .ctr x (.wk (2::x) A (.wk (3::x) A p)))
      (.wk x A p) := by
  intro h
  have a := (only_copy (c:=3) (.inl ⟨rfl,rfl⟩) h).1
  have e := Go.rule (.o2 (c:=3) (.inl ⟨rfl,rfl⟩)) h
  have d : Apart x p.concl := by
    intro y m
    have n : y ≠ 3::x := by rintro rfl; exact m h.un.wk.1.2
    have k : (MPT.wk (3::x) A p).concl y ≠ none := by simp [MPT.concl,addRoot,n,m]
    exact ⟨fun f => n (a.only _ k f),fun f => n (h.un.wk.2 _ _ k a.main
      (f.trans (List.suffix_cons _ _)))⟩
  simp only [MPT.readdress,show dropCopy x 3 (3::x) = x from drop_append x 3 [],
    fixed_outside h.un.wk.wk d (σ:=dropCopy x 3) (fun _ a => drop_out a.1)] at e
  exact e

/-! ## Marks on axioms only -/

inductive Nrm : MPT → Prop where
  | ax {a b : Addr} {n : ℕ} : Nrm (.ax a b n)
  | dax {a b : Addr} {n : ℕ} : Nrm (dax a b n)
  | wk {x : Addr} {A : Formula} {p : MPT} : Nrm p → Nrm (.wk x A p)
  | un {r : URule} {x : Addr} {p : MPT} : Nrm p → Nrm (.un r x p)
  | and {x : Addr} {p q : MPT} : Nrm p → Nrm q → Nrm (.and x p q)
  | mix {p q : MPT} : Nrm p → Nrm q → Nrm (.mix p q)

lemma kill_dax {a b : Addr} : kill f (dax a b n) = dax a b n := rfl

lemma Nrm.kill (k : Nrm p) : Nrm (kill f p) := by
  induction k with
  | ax => simp only [Small.kill]; split_ifs; exacts [.dax,.ax]
  | dax => exact .dax
  | wk _ i => exact .wk i
  | un _ i => exact .un i
  | and _ _ i j => exact .and i j
  | mix _ _ i j => exact .mix i j

lemma kill_kill (k : Nrm p) : kill f (kill g p) = kill (fun z => f z ∨ g z) p := by
  induction k with
  | @ax a b n =>
    by_cases c : g a ∨ g b
    · rw [show kill g (.ax a b n) = dax a b n from ite_eq_left c,kill_dax]
      exact (ite_eq_left (by tauto)).symm
    · rw [show kill g (.ax a b n) = .ax a b n from ite_eq_right c]
      simp only [kill]
      by_cases d : f a ∨ f b
      · rw [ite_eq_left d,ite_eq_left (by tauto)]
      · rw [ite_eq_right d,ite_eq_right (by tauto)]
  | dax => rfl
  | wk _ i | un _ i => simp only [kill,i]
  | and _ _ i j | mix _ _ i j => simp only [kill,i,j]

lemma kill_none (k : Nrm p) (h : ∀ z, p.Occurs z → ¬ f z) : kill f p = p := by
  rw [kill_congr (g := fun _ => False) (fun z k => by simp [h z k])]
  clear h
  induction k with
  | ax => simp [kill]
  | dax => rfl
  | wk _ i | un _ i => simp only [kill,i]
  | and _ _ i j | mix _ _ i j => simp only [kill,i,j]

lemma nrm_hat (k : p.StarFree) : Nrm (hat p) := by
  induction p with
  | ax => exact .ax
  | star => exact k.elim
  | mix _ _ i j => exact .mix (i k.1) (j k.2)
  | wk _ _ _ i => exact .wk (i k)
  | un _ _ _ i => exact .un (i k)
  | mark _ _ i => exact (i k).kill
  | and _ _ _ i j => exact .and (i k.1) (j k.2)

/-- No axiom has a leg above a root that is gone. -/
lemma kill_gone (k : Nrm p) (h : Gone y p) : kill (y <:+ ·) p = p := by
  induction k with
  | ax => simp [kill,h.1,h.2]
  | dax => rfl
  | wk _ i | un _ i => simp only [kill]; rw [i h]
  | and _ _ i j => simp only [kill]; rw [i h.2.1,j h.2.2]
  | mix _ _ i j => simp only [kill]; rw [i h.1,j h.2]

/-- Nothing in one premise of Mix is above a root of the other. -/
lemma mix_side (h : MGood (.mix p q)) (m : p.concl y ≠ none) (o : q.Occurs z) : ¬ y <:+ z :=
  Small.not_above h.mix.2 (fun c hc => roots_indep h.2 (mix_ne_none_left m) (mix_ne_none_right hc)
    (by rintro rfl; exact (h.1.2.2 _).elim m hc)) o

lemma mix_side' (h : MGood (.mix p q)) (m : q.concl y ≠ none) (o : p.Occurs z) : ¬ y <:+ z :=
  Small.not_above h.mix.1 (fun c hc => roots_indep h.2 (mix_ne_none_right m) (mix_ne_none_left hc)
    (by rintro rfl; exact (h.1.2.2 _).elim hc m)) o

/-! ## A root without axioms or conjunctions above it is a weakening -/

/-- The weakenings above a root that is gone are moved together. -/
theorem expose (k : Nrm t) (h : MGood t) (m : t.concl y ≠ none) (d : Gone y t) :
    ∃ C v, V t (.wk y C v) ∧ Nrm v ∧ size v < size t ∧ ∀ z, Gone z t → Gone z v := by
  induction N : size t using Nat.strong_induction_on generalizing t y with
  | _ N ih =>
  subst N
  cases k with
  | @ax a c n =>
    simp only [MPT.concl,axOp] at m
    split_ifs at m with e e'
    · exact (d.1 (e ▸ List.suffix_refl _)).elim
    · exact (d.2 (e' ▸ List.suffix_refl _)).elim
    · exact (m rfl).elim
  | @dax a c n =>
    simp only [dax,MPT.concl,axOp] at m
    split_ifs at m with e e'
    · exact (d.1 (e ▸ List.suffix_refl _)).elim
    · exact (d.2 (e' ▸ List.suffix_refl _)).elim
    · exact (m rfl).elim
  | @wk x A p k =>
    by_cases e : y = x
    · subst y; exact ⟨A,p,.refl _,k,by simp [size],fun _ g => g⟩
    rw [concl_wk_ne e] at m
    obtain ⟨C,v,a,kv,s,g⟩ := ih _ (by simp [size]) k h.wk m d rfl
    have a' := a.wk (x := x) (A := A)
    exact ⟨C,_,a'.trans (.rule .ww (a'.good h)),kv.wk,by simp [size]; omega,g⟩
  | @and x p q k l =>
    have n : y ≠ x := by rintro rfl; exact d.1 (List.suffix_refl _)
    have ind := roots_indep h.2 h.and_self m (Ne.symm n)
    rw [Weak.Marked.and_concl_of_ne n (ind.symm.ne_cons 0) (ind.symm.ne_cons 1)] at m
    by_cases c : p.concl y = none
    · have c' : q.concl y ≠ none := by simpa [c] using m
      obtain ⟨C,v,a,kv,s,g⟩ := ih _ (by simp only [size]; omega) l h.and.2 c' d.2.2 rfl
      have a' := a.andR (x := x) (t := p)
      exact ⟨C,_,a'.trans (.rule (.wandR (ind.symm.ne_cons 1)) (a'.good h)),k.and kv,
        by simp only [size]; omega,fun z e => ⟨e.1,e.2.1,g z e.2.2⟩⟩
    · obtain ⟨C,v,a,kv,s,g⟩ := ih _ (by simp only [size]; omega) k h.and.1 c d.2.1 rfl
      have a' := a.andL (x := x) (t := q)
      exact ⟨C,_,a'.trans (.rule (.wandL (ind.symm.ne_cons 0)) (a'.good h)),kv.and l,
        by simp [size]; omega,fun z e => ⟨e.1,g z e.2.1,e.2.2⟩⟩
  | @un r x p k =>
    by_cases n : y = x
    · subst y
      have inp (i : ℕ) (hi : i ∈ r.digits) : p.concl (i::x) ≠ none :=
        URule.input_ne_none h.1.2.1 (List.mem_map.mpr ⟨i,hi,rfl⟩)
      have go (i : ℕ) : Gone (i::x) p := Slim.Gone.up (List.suffix_cons _ _) d
      cases r with
      | or₀ B =>
        obtain ⟨C,v,a,kv,s,g⟩ := ih _ (by simp [size]) k h.un (inp 0 (by simp [URule.digits]))
          (go 0) rfl
        have a' := a.un (r := .or₀ B) (x := x)
        exact ⟨_,_,a'.trans (.rule .o3c (a'.good h)),kv,by simp [size]; omega,g⟩
      | or₁ B =>
        obtain ⟨C,v,a,kv,s,g⟩ := ih _ (by simp [size]) k h.un (inp 1 (by simp [URule.digits]))
          (go 1) rfl
        have a' := a.un (r := .or₁ B) (x := x)
        exact ⟨_,_,a'.trans (.rule .o3d (a'.good h)),kv,by simp [size]; omega,g⟩
      | or₂ =>
        obtain ⟨C,v,a,kv,s,g⟩ := ih _ (by simp [size]) k h.un (inp 0 (by simp [URule.digits]))
          (go 0) rfl
        have m₁ : v.concl (1::x) ≠ none := by
          have := inp 1 (by simp [URule.digits])
          rwa [a.concl,concl_wk_ne (by simp)] at this
        obtain ⟨C',v',a₁,kv',s',g'⟩ := ih _ (by simp [size]; omega) kv (a.good h.un).wk m₁
          (g _ (go 1)) rfl
        have a' := (a.trans a₁.wk).un (r := .or₂) (x := x)
        have h' := a'.good h
        have e := a'.trans (.rule .o3a h')
        exact ⟨_,_,e.trans (.rule .o3d (e.good h)),kv',by simp [size]; omega,
          fun z e => g' z (g z e)⟩
      | ctr =>
        obtain ⟨C,v,a,kv,s,g⟩ := ih _ (by simp [size]) k h.un (inp 2 (by simp [URule.digits]))
          (go 2) rfl
        have m₁ : v.concl (3::x) ≠ none := by
          have := inp 3 (by simp [URule.digits])
          rwa [a.concl,concl_wk_ne (by simp)] at this
        obtain ⟨C',v',a₁,kv',s',g'⟩ := ih _ (by simp [size]; omega) kv (a.good h.un).wk m₁
          (g _ (go 3)) rfl
        have a' := (a.trans a₁.wk).un (r := .ctr) (x := x)
        have h' := a'.good h
        obtain ⟨D,i,j,-⟩ := ctr_seq_ne_none h'.1.2.1
        rw [concl_wk_self] at i
        rw [concl_wk_ne (by simp),concl_wk_self] at j
        cases i; cases j
        exact ⟨_,_,a'.trans (double_wk h'),kv',by simp [size]; omega,fun z e => g' z (g z e)⟩
    · have ind := roots_indep h.2 h.un_seq m (Ne.symm n)
      have o := ind.symm.not_mem_inputs r
      have m' : p.concl y ≠ none := by
        simpa only [MPT.concl,unOp_of_ne _ _ n o] using m
      obtain ⟨C,v,a,kv,s,g⟩ := ih _ (by simp [size]) k h.un m' d rfl
      have a' := a.un (r := r) (x := x)
      exact ⟨C,_,a'.trans (.rule (.wun o) (a'.good h)),kv.un,by simp [size]; omega,g⟩
  | @mix p q k l =>
    by_cases c : p.concl y = none
    · have c' : q.concl y ≠ none := by simpa [MPT.concl,mixOp,c] using m
      obtain ⟨C,v,a,kv,s,g⟩ := ih _ (by simp only [size]; omega) l h.mix.2 c' d.2 rfl
      have a' := a.mixR (t := p)
      exact ⟨C,_,a'.trans (.rule .wmixR (a'.good h)),k.mix kv,by simp only [size]; omega,
        fun z e => ⟨e.1,g z e.2⟩⟩
    · obtain ⟨C,v,a,kv,s,g⟩ := ih _ (by simp only [size]; omega) k h.mix.1 c d.1 rfl
      have a' := a.mixL (t := q)
      exact ⟨C,_,a'.trans (.rule .wmixL (a'.good h)),kv.mix l,by simp only [size]; omega,
        fun z e => ⟨g z e.1,e.2⟩⟩

/-! ## A mark on a unary rule with a weakened input -/

lemma mark_orR (h : MGood (.mark x (.un .or₂ x p))) (e : V p (.wk (0::x) C v)) :
    V (.mark x (.un .or₂ x p)) (.un .or₂ x (.mark (1::x) p)) := by
  have a₁ := (e.un (r := .or₂) (x := x)).mark (x := x)
  have h₁ := a₁.good h
  have a₂ := (V.rule .o3a h₁.mark).mark (x := x)
  have h₂ := a₂.good h₁
  have a₃ : V _ (.un (.or₁ C) x (.mark (1::x) v)) := V.rule .m2un h₂
  have h₃ := a₃.good h₂
  have a₄ := Go.fillL h₃
  have h₄ := a₄.good h₃
  have a₅ := (Go.intoMark (by simp) h₄.un).un (r := .or₂) (x := x)
  exact a₁.trans (a₂.trans (a₃.trans (a₄.trans (a₅.trans e.symm.mark.un))))

lemma mark_orL (h : MGood (.mark x (.un .or₂ x p))) (e : V p (.wk (1::x) C v)) :
    V (.mark x (.un .or₂ x p)) (.un .or₂ x (.mark (0::x) p)) := by
  have a₁ := (e.un (r := .or₂) (x := x)).mark (x := x)
  have h₁ := a₁.good h
  have a₂ := (V.rule .o3b h₁.mark).mark (x := x)
  have h₂ := a₂.good h₁
  have a₃ : V _ (.un (.or₀ C) x (.mark (0::x) v)) := V.rule .m2un h₂
  have h₃ := a₃.good h₂
  have a₄ := Go.fillR h₃
  have h₄ := a₄.good h₃
  have a₅ := (Go.intoMark (by simp) h₄.un).un (r := .or₂) (x := x)
  exact a₁.trans (a₂.trans (a₃.trans (a₄.trans (a₅.trans e.symm.mark.un))))

lemma mark_ctr (i : Copies d c) (h : MGood (.mark x (.un .ctr x p)))
    (e : V p (.wk (d::x) C v)) :
    V (.mark x (.un .ctr x p)) (.un .ctr x (.mark (c::x) p)) := by
  have dc : d ≠ c := by rcases i with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  have a₁ := (e.un (r := .ctr) (x := x)).mark (x := x)
  have h₁ := a₁.good h
  have a₂ := (V.rule (.o2 i) h₁.mark).mark (x := x)
  have m : v.concl (c::x) ≠ none := by
    rw [(only_copy i h₁.mark).2.1]; simp
  have h₂ : MGood (.un .ctr x (.wk (d::x) C (.mark (c::x) v))) :=
    (plug_good (.un .ctr x (.wk (d::x) C .hole)) (p := v) (q := .mark (c::x) v) rfl
      (iff_of_true h₁.mark.un.wk.1 ⟨h₁.mark.un.wk.1,m⟩)).mp h₁.mark
  have a₃ := V.rule (.o2 i) h₂
  simp only [MPT.readdress,show dropCopy x c (c::x) = x from drop_append x c []] at a₃
  have a₄ := (Go.intoMark (by simpa using dc) h₂.un).un (r := .ctr) (x := x)
  exact a₁.trans (a₂.trans (a₃.symm.trans (a₄.trans e.symm.mark.un)))

lemma dax_idem {u' : Addr} (h : MGood (.mark y (dax u' w n))) (k : y = u' ∨ y = w) :
    V (.mark y (dax u' w n)) (dax u' w n) := by
  rcases k with rfl | rfl
  · exact .rule .m2idem h
  · have e := V.rule .m2comm h
    have g := e.good h
    have e₁ := (V.rule .flip g.mark).mark (x := u')
    exact e.trans (e₁.trans (.rule .m2idem (e₁.good g)))

lemma kill_two {i j : ℕ} (k : Nrm p) (h : MGood (.un r x p)) (e : Inputs r x = [i::x,j::x]) :
    kill (i::x <:+ ·) (kill (j::x <:+ ·) p) = kill (x <:+ ·) p := by
  rw [kill_kill k]
  exact kill_congr fun z o => by
    rw [Small.above_inputs h o,e]; simp

lemma kill_one {i : ℕ} (k : Nrm p) (h : MGood (.un r x p)) (e : Inputs r x = [i::x]) :
    kill (i::x <:+ ·) p = kill (x <:+ ·) p :=
  kill_congr fun z o => by rw [Small.above_inputs h o,e]; simp

/-- The marks on two inputs, one after the other. -/
lemma push_two {i j : ℕ} (k : Nrm p) (h : MGood (.un r x p)) (e : Inputs r x = [i::x,j::x])
    (g : MGood (.mark (i::x) (.mark (j::x) p)))
    (s : ∀ (f : Addr → Prop) (y : Addr), y ∈ Inputs r x → MGood (.mark y (kill f p)) →
      V (.mark y (kill f p)) (kill (y <:+ ·) (kill f p))) :
    V (.mark (i::x) (.mark (j::x) p)) (kill (x <:+ ·) p) := by
  have o : kill (fun _ => False) p = p := kill_none k (by simp)
  have a := s (fun _ => False) (j::x) (by simp [e]) (by rw [o]; exact g.mark)
  rw [o] at a
  have a' := a.mark (x := i::x)
  have c := s (j::x <:+ ·) (i::x) (by simp [e]) (a'.good g)
  rw [← kill_two k h e]
  exact a'.trans c

/-- **Without M3, a mark on a root that is not gone is pushed to the axioms.** -/
theorem push_live (k : Nrm p) (h : MGood (.mark y p)) (d : ¬ Gone y p) :
    V (.mark y p) (kill (y <:+ ·) p) := by
  suffices ∀ g : Addr → Prop, MGood (.mark y (kill g p)) →
      V (.mark y (kill g p)) (kill (y <:+ ·) (kill g p)) by
    have o : kill (fun _ => False) p = p := kill_none k (by simp)
    have a := this (fun _ => False) (by rwa [o])
    rwa [o] at a
  clear h
  induction k generalizing y with
  | @ax a c n =>
    intro g h
    have m := h.1.2
    rw [concl_kill] at m
    have e := leg_ax m
    by_cases i : g a ∨ g c
    · rw [show kill g (.ax a c n) = dax a c n from ite_eq_left i] at h ⊢
      exact dax_idem h e
    rw [show kill g (.ax a c n) = .ax a c n from ite_eq_right i] at h ⊢
    rw [show kill (y <:+ ·) (.ax a c n) = dax a c n from ite_eq_left (by
      rcases e with rfl | rfl
      · exact .inl (List.suffix_refl _)
      · exact .inr (List.suffix_refl _))]
    rcases e with rfl | rfl
    · exact .refl _
    · exact .rule .flip h
  | @dax a c n =>
    intro g h
    exact dax_idem h (leg_ax h.1.2)
  | @wk x A p k i =>
    intro g h
    by_cases e : y = x
    · subst y
      refine (d (gone_of_absent (p := p) fun z o => ?_)).elim
      have a : MGood (.wk x A (kill g p)) := h.mark
      exact Small.not_above a.wk (fun c hc => a.apart c hc) (occurs_kill.mpr o)
    · have a := V.rule (.m2wk e) h
      exact a.trans (i d g (a.good h).wk).wk
  | @un r x p k i =>
    intro g h
    by_cases e : y = x
    · subst y
      have w : MGood (.un r x (kill g p)) := h.mark
      have K := k.kill (f := g)
      have step (f : Addr → Prop) (j : ℕ) (dj : ¬ Gone (j::x) p)
          (hh : MGood (.mark (j::x) (kill f (kill g p)))) :
          V (.mark (j::x) (kill f (kill g p))) (kill (j::x <:+ ·) (kill f (kill g p))) := by
        rw [kill_kill k] at hh ⊢
        exact i dj _ hh
      have step₀ (j : ℕ) (dj : ¬ Gone (j::x) p) (hh : MGood (.mark (j::x) (kill g p))) :=
        i dj g hh
      have none_kill (j : ℕ) (gj : Gone (j::x) p) (f : Addr → Prop) :
          kill (j::x <:+ ·) (kill f (kill g p)) = kill f (kill g p) :=
        kill_gone K.kill (gone_kill.mpr (gone_kill.mpr gj))
      have inp (j : ℕ) (hj : j ∈ r.digits) : (kill g p).concl (j::x) ≠ none :=
        URule.input_ne_none w.1.2.1 (List.mem_map.mpr ⟨j,hj,rfl⟩)
      have ex (j : ℕ) (hj : j ∈ r.digits) (gj : Gone (j::x) p) :=
        expose K w.un (inp j hj) (gone_kill.mpr gj)
      change V _ (.un r x (kill (x <:+ ·) (kill g p)))
      have two {i j : ℕ} (e : Inputs r x = [i::x,j::x])
          (sL : Gone (i::x) p → V (.mark x (.un r x (kill g p)))
            (.un r x (.mark (j::x) (kill g p))))
          (sR : Gone (j::x) p → V (.mark x (.un r x (kill g p)))
            (.un r x (.mark (i::x) (kill g p)))) :
          V (.mark x (.un r x (kill g p))) (.un r x (kill (x <:+ ·) (kill g p))) := by
        by_cases gi : Gone (i::x) p
        · have gj : ¬ Gone (j::x) p := fun gj => d (gone_iff.mpr fun z o s => by
            obtain ⟨l,m,s'⟩ := (Small.above_inputs w (occurs_kill.mpr (Hot.occurs (p := p) o))).mp s
            rw [e] at m
            simp only [List.mem_cons,List.not_mem_nil,or_false] at m
            rcases m with rfl | rfl
            · exact gone_iff.mp gi z o s'
            · exact gone_iff.mp gj z o s')
          have a := sL gi
          have b := step₀ j gj (a.good h).un
          rw [← kill_two K w e]
          have nk := none_kill i gi (j::x <:+ ·)
          rw [nk]
          exact a.trans b.un
        · by_cases gj : Gone (j::x) p
          · have a := sR gj
            have b := step₀ i gi (a.good h).un
            rw [← kill_two K w e,kill_gone K (gone_kill.mpr gj)]
            exact a.trans b.un
          · have a := V.rule .m2un h
            have ga := a.good h
            rw [e] at a ga
            refine a.trans (push_two K w e ga.un fun f y m hh => ?_).un
            rw [e] at m
            simp only [List.mem_cons,List.not_mem_nil,or_false] at m
            rcases m with rfl | rfl
            · exact step f i gi hh
            · exact step f j gj hh
      have one {i : ℕ} (e : Inputs r x = [i::x]) :
          V (.mark x (.un r x (kill g p))) (.un r x (kill (x <:+ ·) (kill g p))) := by
        have gi : ¬ Gone (i::x) p := fun gi => d (gone_iff.mpr fun z o s => by
          obtain ⟨j,m,s'⟩ := (Small.above_inputs w (occurs_kill.mpr (Hot.occurs (p := p) o))).mp s
          rw [e] at m
          obtain rfl := List.mem_singleton.mp m
          exact gone_iff.mp gi z o s')
        have a := V.rule .m2un h
        have ga := a.good h
        rw [e] at a ga
        rw [← kill_one K w e]
        exact a.trans (step₀ i gi ga.un).un
      cases r with
      | or₀ B => exact one (i := 0) rfl
      | or₁ B => exact one (i := 1) rfl
      | or₂ =>
        refine two (i := 0) (j := 1) rfl (fun gi => ?_) (fun gj => ?_)
        · obtain ⟨C,v,a,-⟩ := ex 0 (by simp [URule.digits]) gi
          exact mark_orR h a
        · obtain ⟨C,v,a,-⟩ := ex 1 (by simp [URule.digits]) gj
          exact mark_orL h a
      | ctr =>
        refine two (i := 2) (j := 3) rfl (fun gi => ?_) (fun gj => ?_)
        · obtain ⟨C,v,a,-⟩ := ex 2 (by simp [URule.digits]) gi
          exact mark_ctr (.inl ⟨rfl,rfl⟩) h a
        · obtain ⟨C,v,a,-⟩ := ex 3 (by simp [URule.digits]) gj
          exact mark_ctr (.inr ⟨rfl,rfl⟩) h a
    · have a := V.rule (.m2side e) h
      exact a.trans (i d g (a.good h).un).un
  | @and x p q k l i j =>
    intro g h
    have w : MGood (.and x (kill g p) (kill g q)) := h.mark
    have K := k.kill (f := g)
    have L := l.kill (f := g)
    by_cases e : y = x
    · subst y
      have a := V.rule .m2and h
      have ga := a.good h
      change V _ (.and x (kill (x <:+ ·) (kill g p)) (kill (x <:+ ·) (kill g q)))
      rw [← kill_congr (f := (0::x <:+ ·)) (g := (x <:+ ·)) fun z o => Small.aboveL w o,
        ← kill_congr (f := (1::x <:+ ·)) (g := (x <:+ ·)) fun z o => Small.aboveR w o]
      refine a.trans ?_
      by_cases gi : Gone (0::x) p
      · rw [kill_gone K (gone_kill.mpr gi)]
        have hp : MGood (.and x (kill g p) (.mark (1::x) (kill g q))) :=
          (plug_good (.andL x .hole (.mark (1::x) (kill g q)))
            (p := .mark (0::x) (kill g p)) (q := kill g p) rfl
            (iff_of_true ga.and.1.1 ga.and.1.mark.1)).mp ga
        have a₁ := (V.rule .m6L hp).symm
        refine a₁.trans ?_
        by_cases gj : Gone (1::x) q
        · rw [kill_gone L (gone_kill.mpr gj)]
          obtain ⟨C,v,s,-⟩ := expose K w.and.1 h.mark.1.2.2.1 (gone_kill.mpr gi)
          have s₁ := s.andL (x := x) (t := kill g q)
          have s₂ := s.andL (x := x) (t := .mark (1::x) (kill g q))
          exact s₂.trans ((V.rule .m1R (s₁.good w)).symm.trans s₁.symm)
        · exact (j gj g ga.and.2).andR
      · by_cases gj : Gone (1::x) q
        · rw [kill_gone L (gone_kill.mpr gj)]
          have hp : MGood (.and x (.mark (0::x) (kill g p)) (kill g q)) :=
            (plug_good (.andR x (.mark (0::x) (kill g p)) .hole)
              (p := .mark (1::x) (kill g q)) (q := kill g q) rfl
              (iff_of_true ga.and.2.1 ga.and.2.mark.1)).mp ga
          exact (V.rule .m6R hp).symm.trans (i gi g ga.and.1).andL
        · exact (i gi g ga.and.1).andL.trans (j gj g ga.and.2).andR
    · have m : (MPT.and x (kill g p) (kill g q)).concl y ≠ none := h.1.2
      change V _ (.and x (kill (y <:+ ·) (kill g p)) (kill (y <:+ ·) (kill g q)))
      have ind := roots_indep w.2 w.and_self m (Ne.symm e)
      have c := m
      rw [Weak.Marked.and_concl_of_ne e (ind.symm.ne_cons 0) (ind.symm.ne_cons 1)] at c
      by_cases c₁ : (kill g p).concl y = none
      · have c₂ : (kill g q).concl y ≠ none := by simpa [c₁] using c
        have ab := fun z o => Small.other_side (z := z) w m e c₁
          (fun z hz => (Small.rootsL w hz).imp_right fun s => .inr s.2) w.and.1 o
        rw [kill_none K ab]
        have gq : ¬ Gone y q := fun gq => d ⟨ind.2,gone_kill.mp (gone_of_absent ab),gq⟩
        have a := V.rule (.m2andR c₂ (ind.symm.ne_cons 1)) h
        exact a.trans (j gq g (a.good h).and.2).andR
      · have c₂ := (w.1.2.2.2.2.2.2 y).resolve_left c₁
        have ab := fun z o => Small.other_side (z := z) w m e c₂
          (fun z hz => .inr ((Small.rootsR w hz).imp_right fun s => s.2)) w.and.2 o
        rw [kill_none (p := kill g q) L ab]
        have gp : ¬ Gone y p := fun gp => d ⟨ind.2,gp,gone_kill.mp (gone_of_absent ab)⟩
        have a := V.rule (.m2andL c₁ (ind.symm.ne_cons 0)) h
        exact a.trans (i gp g (a.good h).and.1).andL
  | @mix p q k l i j =>
    intro g h
    have w : MGood (.mix (kill g p) (kill g q)) := h.mark
    change V _ (.mix (kill (y <:+ ·) (kill g p)) (kill (y <:+ ·) (kill g q)))
    by_cases c : (kill g p).concl y = none
    · have c' : (kill g q).concl y ≠ none := by
        have := h.1.2; simpa [kill,MPT.concl,mixOp,c] using this
      have ab := fun z o => mix_side' (z := z) w c' o
      rw [kill_none k.kill ab]
      have gq : ¬ Gone y q := fun gq => d ⟨gone_kill.mp (gone_of_absent ab),gq⟩
      have a := V.rule (.m2mixR c') h
      exact a.trans (j gq g (a.good h).mix.2).mixR
    · have ab := fun z o => mix_side (z := z) w c o
      rw [kill_none (p := kill g q) l.kill ab]
      have gp : ¬ Gone y p := fun gp => d ⟨gp,gone_kill.mp (gone_of_absent ab)⟩
      have a := V.rule (.m2mixL c) h
      exact a.trans (i gp g (a.good h).mix.1).mixL

end PWS.LKStar.G12.NoM3
