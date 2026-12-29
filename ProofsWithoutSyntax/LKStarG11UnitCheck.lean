import ProofsWithoutSyntax.LKStarUnitDMCanon
import ProofsWithoutSyntax.LKStarUnitDF

/-! # Checking examples with units by evaluation

`good` checks that a marked proof is well formed with incomparable roots. `norm` collects dead
links by the sound local moves, and `same` compares two collected proofs. The three functions are
evaluated by the kernel. -/

namespace PWS.LKStar.Units.Structural.Syn.Need.Check

open PWS.LKStar.Units PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm
open PWS.LKStar.Units.Structural.Weak.Marked

deriving instance DecidableEq for MPT

open scoped PWS.LKStar.Units.Structural.Weak.Full

variable {p q t : MPT} {x y z : Addr} {A B : Formula} {r : URule}

/-! ## Well-formedness -/

def keys : MPT → List Addr
  | .one x => [x]
  | .ax x y _ => [x,y]
  | .star => []
  | .un r x p => x :: (keys p).filter (· ∉ Inputs r x)
  | .and x p q => x :: (keys p ++ keys q).filter fun z => z ≠ 0::x ∧ z ≠ 1::x
  | .mix p q => keys p ++ keys q
  | .wk x _ p => x :: keys p
  | .mark _ p => keys p

lemma mem_keys (h : p.concl z ≠ none) : z ∈ keys p := by
  induction p with
  | one x =>
    simp only [MPT.concl,oneOp] at h
    simp only [keys,List.mem_singleton]
    split_ifs at h with e
    · exact e
    · exact (h rfl).elim
  | ax x y n =>
    simp only [MPT.concl,axOp] at h
    simp only [keys,List.mem_cons,List.not_mem_nil,or_false]
    split_ifs at h <;> simp_all
  | star => exact (h rfl).elim
  | mark x p i => exact i h
  | wk x A p i =>
    simp only [MPT.concl,Weak.addRoot] at h
    split_ifs at h with e
    · subst e; exact .head _
    · exact .tail _ (i h)
  | un r x p i =>
    by_cases e : z = x
    · subst e; exact .head _
    simp only [MPT.concl,unOp] at h
    rw [ite_eq_right e] at h
    split_ifs at h with m
    · exact (h rfl).elim
    · exact .tail _ (List.mem_filter.mpr ⟨i h,by simpa using m⟩)
  | and x p q i j =>
    by_cases e : z = x
    · subst e; exact .head _
    simp only [MPT.concl,andOp] at h
    rw [ite_eq_right e] at h
    split_ifs at h with m m'
    · exact (h rfl).elim
    · exact (h rfl).elim
    · refine .tail _ (List.mem_filter.mpr ⟨?_,by simp [m,m']⟩)
      rw [List.mem_append]
      by_cases k : p.concl z = none
      · exact .inr (j (by simpa [k] using h))
      · exact .inl (i k)
  | mix p q i j =>
    simp only [MPT.concl,mixOp] at h
    rw [keys,List.mem_append]
    by_cases k : p.concl z = none
    · exact .inr (j (by simpa [k] using h))
    · exact .inl (i k)

def apart (p q : MPT) : Bool := (keys p).all fun z => (q.concl z).isNone

lemma apart_disj (h : apart p q = true) : Disj p.concl q.concl := by
  intro z
  by_cases k : p.concl z = none
  · exact .inl k
  · exact .inr (by simpa using List.all_eq_true.mp h z (mem_keys k))

def wf : MPT → Bool
  | .one _ => true
  | .ax x y _ => x ≠ y
  | .star => true
  | .un r x p => wf p && (r.seq x p.concl).isSome && (p.concl x).isNone
  | .and x p q => wf p && wf q && (p.concl (0::x)).isSome && (q.concl (1::x)).isSome &&
      (p.concl x).isNone && (q.concl x).isNone && apart p q
  | .mix p q => wf p && wf q && apart p q
  | .wk x _ p => wf p && (p.concl x).isNone
  | .mark x p => wf p && (p.concl x).isSome

lemma wf_spec (h : wf p = true) : p.WF := by
  have some {o : Option Formula} (h : o.isSome = true) : o ≠ none := by rintro rfl; cases h
  induction p with
  | ax => simpa [wf,MPT.WF] using h
  | one => trivial
  | star => trivial
  | un r x p i =>
    simp only [wf,Bool.and_eq_true] at h
    exact ⟨i h.1.1,some h.1.2,by simpa using h.2⟩
  | wk x A p i =>
    simp only [wf,Bool.and_eq_true] at h
    exact ⟨i h.1,by simpa using h.2⟩
  | mark x p i =>
    simp only [wf,Bool.and_eq_true] at h
    exact ⟨i h.1,some h.2⟩
  | mix p q i j =>
    simp only [wf,Bool.and_eq_true] at h
    exact ⟨i h.1.1,j h.1.2,apart_disj h.2⟩
  | and x p q i j =>
    simp only [wf,Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩ := h
    exact ⟨i a,j b,some c,some d,by simpa using e,by simpa using f,apart_disj g⟩

def good (p : MPT) : Bool :=
  wf p && (keys p).all fun y => (keys p).all fun z => !(decide (y <:+ z)) || decide (y = z)

theorem good_spec (h : good p = true) : MGood p := by
  simp only [good,Bool.and_eq_true] at h
  refine ⟨wf_spec h.1,fun y z hy hz s => ?_⟩
  have := List.all_eq_true.mp (List.all_eq_true.mp h.2 y (mem_keys hy)) z (mem_keys hz)
  simpa [s] using this

/-! ## Collection -/

def mkUn : MPT → URule → Addr → MPT
  | .wk y A p,.or₂,x =>
    if y = 0::x then mkUn p (.or₁ A) x else if y = 1::x then mkUn p (.or₀ A) x
    else .wk y A (mkUn p .or₂ x)
  | .wk y A p,.or₀ B,x => if y = 0::x then .wk x (.disj A B) p else .wk y A (mkUn p (.or₀ B) x)
  | .wk y A p,.or₁ B,x => if y = 1::x then .wk x (.disj B A) p else .wk y A (mkUn p (.or₁ B) x)
  | .wk y A p,.ctr,x =>
    if y = 2::x then p.readdress (dropCopy x 3) else
    if y = 3::x then p.readdress (dropCopy x 2) else .wk y A (mkUn p .ctr x)
  | p,r,x => .un r x p

lemma Travel.refl (p : MPT) : Travel p p := fun _ => Relation.EqvGen.refl _
lemma _root_.PWS.LKStar.Units.Structural.Weak.Marked.Travel.un (a : Travel p q) : Travel (.un r x p) (.un r x q) := a.ctx (.un r x .hole)
lemma _root_.PWS.LKStar.Units.Structural.Weak.Marked.Travel.mark (a : Travel p q) : Travel (.mark x p) (.mark x q) := a.ctx (.mark x .hole)
lemma _root_.PWS.LKStar.Units.Structural.Weak.Marked.Travel.mixL (a : Travel p q) : Travel (.mix p t) (.mix q t) := a.ctx (.mixL .hole t)
lemma _root_.PWS.LKStar.Units.Structural.Weak.Marked.Travel.mixR (a : Travel p q) : Travel (.mix t p) (.mix t q) := a.ctx (.mixR t .hole)

lemma travel_un (p : MPT) (r : URule) (x : Addr) : Travel (.un r x p) (mkUn p r x) := by
  induction p generalizing r with
  | wk y A p i =>
    cases r with
    | or₂ =>
      simp only [mkUn]
      split_ifs with a b
      · subst a; exact (Travel.single .o3a).trans (i _)
      · subst b; exact (Travel.single .o3b).trans (i _)
      · exact (Travel.single (.wun (by simp [URule.digits,Ne.symm a,Ne.symm b]))).trans (i _).wk
    | or₀ B =>
      simp only [mkUn]
      split_ifs with a
      · subst a; exact Travel.single .o3c
      · exact (Travel.single (.wun (by simp [URule.digits,Ne.symm a]))).trans (i _).wk
    | or₁ B =>
      simp only [mkUn]
      split_ifs with a
      · subst a; exact Travel.single .o3d
      · exact (Travel.single (.wun (by simp [URule.digits,Ne.symm a]))).trans (i _).wk
    | ctr =>
      simp only [mkUn]
      split_ifs with a b
      · subst a; exact Travel.single (.o2 (.inl ⟨rfl,rfl⟩))
      · subst b; exact Travel.single (.o2 (.inr ⟨rfl,rfl⟩))
      · exact (Travel.single (.wun (by simp [URule.digits,Ne.symm a,Ne.symm b]))).trans (i _).wk
  | _ => exact Travel.refl _

def mkMixR (p : MPT) : MPT → MPT
  | .star => p
  | .wk x A q => .wk x A (mkMixR p q)
  | q => .mix p q

lemma travel_mixR (p q : MPT) : Travel (.mix p q) (mkMixR p q) := by
  induction q with
  | star => exact Travel.single .m5R
  | wk x A q i => exact (Travel.single .wmixR).trans i.wk
  | _ => exact Travel.refl _

def mkMix : MPT → MPT → MPT
  | .star,q => q
  | .wk x A p,q => .wk x A (mkMix p q)
  | p,q => mkMixR p q

lemma travel_mix (p q : MPT) : Travel (.mix p q) (mkMix p q) := by
  induction p with
  | star => exact Travel.single .m5L
  | wk x A p i => exact (Travel.single .wmixL).trans i.wk
  | _ => exact travel_mixR _ _

mutual
def mkMark : ℕ → Addr → MPT → MPT
  | 0,y,p => .mark y p
  | n+1,y,.wk x A p => if y = x then .wk x A p else .wk x A (mkMark n y p)
  | n+1,y,.un r x p =>
    if y = x then mkUn (mkMarks n (Inputs r x) p) r x else mkUn (mkMark n y p) r x
  | n+1,y,.and x p q =>
    if y = x then mkAnd n x (mkMark n (0::x) p) (mkMark n (1::x) q) else
    if p.concl y ≠ none ∧ y ≠ 0::x then mkAnd n x (mkMark n y p) q else
    if q.concl y ≠ none ∧ y ≠ 1::x then mkAnd n x p (mkMark n y q) else .mark y (.and x p q)
  | n+1,y,.mix p q =>
    if p.concl y ≠ none then mkMix (mkMark n y p) q else
    if q.concl y ≠ none then mkMix p (mkMark n y q) else .mark y (.mix p q)
  | _+1,y,.one a => if y = a then .wk a .top .star else .mark y (.one a)
  | _+1,y,.ax a b n => if y = a ∨ y = b then axPad a b n else .mark y (.ax a b n)
  | _+1,y,p => .mark y p

def mkMarks : ℕ → List Addr → MPT → MPT
  | _,[],p => p
  | 0,l,p => marks l p
  | n+1,y::l,p => mkMark n y (mkMarks n l p)

def mkAnd : ℕ → Addr → MPT → MPT → MPT
  | 0,x,p,q => .and x p q
  | n+1,x,.wk y A p,.wk z B q =>
    if y ≠ 0::x then .wk y A (mkAnd n x p (.wk z B q)) else
    if z ≠ 1::x then .wk z B (mkAnd n x (.wk y A p) q) else .wk x (.conj A B) (mkMix p q)
  | n+1,x,.wk y A p,q =>
    if y ≠ 0::x then .wk y A (mkAnd n x p q) else mkAnd n x (.wk y A p) (mkMark n (1::x) q)
  | n+1,x,p,.wk z B q =>
    if z ≠ 1::x then .wk z B (mkAnd n x p q) else mkAnd n x (mkMark n (0::x) p) (.wk z B q)
  | _+1,x,p,q => .and x p q
end

theorem travel_all (n : ℕ) :
    (∀ y p, Travel (.mark y p) (mkMark n y p)) ∧
    (∀ l p, Travel (marks l p) (mkMarks n l p)) ∧
    (∀ x p q, Travel (.and x p q) (mkAnd n x p q)) := by
  induction n with
  | zero =>
    refine ⟨fun _ _ => ?_,fun l _ => ?_,fun _ _ _ => ?_⟩
    · rw [mkMark]; exact Travel.refl _
    · cases l <;> simp only [mkMarks] <;> exact Travel.refl _
    · rw [mkAnd]; exact Travel.refl _
  | succ n ih =>
    obtain ⟨hm,hs,ha⟩ := ih
    refine ⟨fun y p => ?_,fun l p => ?_,fun x p q => ?_⟩
    · cases p with
      | wk x A p =>
        rw [mkMark]
        split_ifs with e
        · subst e; exact Travel.single .m3
        · exact (Travel.single (.m2wk e)).trans (hm _ _).wk
      | un r x p =>
        rw [mkMark]
        split_ifs with e
        · subst e
          exact ((Travel.single .m2un).trans (hs _ _).un).trans (travel_un _ _ _)
        · exact ((Travel.single (.m2side e)).trans (hm _ _).un).trans (travel_un _ _ _)
      | and x p q =>
        rw [mkMark]
        split_ifs with e f g
        · subst e
          exact ((Travel.single .m2and).trans ((hm _ _).andL.trans (hm _ _).andR)).trans (ha _ _ _)
        · exact ((Travel.single (.m2andL f.1 f.2)).trans (hm _ _).andL).trans (ha _ _ _)
        · exact ((Travel.single (.m2andR g.1 g.2)).trans (hm _ _).andR).trans (ha _ _ _)
        · exact Travel.refl _
      | mix p q =>
        rw [mkMark]
        split_ifs with f g
        · exact ((Travel.single (.m2mixL f)).trans (hm _ _).mixL).trans (travel_mix _ _)
        · exact ((Travel.single (.m2mixR g)).trans (hm _ _).mixR).trans (travel_mix _ _)
        · exact Travel.refl _
      | ax a b k =>
        rw [mkMark]
        split_ifs with e
        · exact Travel.single (.m4 e)
        · exact Travel.refl _
      | one a =>
        rw [mkMark]
        split_ifs with e
        · subst e; exact Travel.single .mTruth
        · exact Travel.refl _
      | star | mark => simp only [mkMark]; exact Travel.refl _
    · cases l with
      | nil => simp only [mkMarks]; exact Travel.refl _
      | cons y l => rw [mkMarks]; exact (hs l p).mark.trans (hm _ _)
    · have R : ∀ {y : Addr} {A p q}, ¬ y ≠ 0::x →
          Travel (.and x (.wk y A p) q) (mkAnd n x (.wk y A p) (mkMark n (1::x) q)) := by
        intro y A p q e
        obtain rfl := not_not.mp e
        exact ((Travel.single .m1R).trans (hm _ _).andR).trans (ha _ _ _)
      have L : ∀ {z : Addr} {B p q}, ¬ z ≠ 1::x →
          Travel (.and x p (.wk z B q)) (mkAnd n x (mkMark n (0::x) p) (.wk z B q)) := by
        intro y A p q e
        obtain rfl := not_not.mp e
        exact ((Travel.single .m1L).trans (hm _ _).andL).trans (ha _ _ _)
      cases p <;> cases q <;> (simp only [mkAnd]; try split_ifs) <;> first
        | exact Travel.refl _
        | exact R ‹_›
        | exact L ‹_›
        | exact (Travel.single (.wandL ‹_›)).trans (ha _ _ _).wk
        | exact (Travel.single (.wandR ‹_›)).trans (ha _ _ _).wk
        | (rename_i e f
           obtain rfl := not_not.mp e
           obtain rfl := not_not.mp f
           exact (Travel.single .o4).trans (travel_mix _ _).wk)

def norm (n : ℕ) : MPT → MPT
  | .un r x p => mkUn (norm n p) r x
  | .and x p q => mkAnd n x (norm n p) (norm n q)
  | .mix p q => mkMix (norm n p) (norm n q)
  | .wk x A p => .wk x A (norm n p)
  | .mark x p => mkMark n x (norm n p)
  | .one x => .one x
  | .ax x y k => .ax x y k
  | .star => .star

theorem travel_norm (n : ℕ) (p : MPT) : Travel p (norm n p) := by
  induction p with
  | un r x p i => exact i.un.trans (travel_un _ _ _)
  | and x p q i j => exact (i.andL.trans j.andR).trans ((travel_all n).2.2 _ _ _)
  | mix p q i j => exact (i.mixL.trans j.mixR).trans (travel_mix _ _)
  | wk x A p i => exact i.wk
  | mark x p i => exact i.mark.trans ((travel_all n).1 _ _)
  | _ => exact Travel.refl _

/-- Sort the weakenings at the root. -/
def insert (x : Addr) (A : Formula) : MPT → MPT
  | .wk y B p => if x < y then .wk x A (.wk y B p) else .wk y B (insert x A p)
  | p => .wk x A p

def sort : MPT → MPT
  | .wk x A p => insert x A (sort p)
  | p => p

lemma travel_insert (p : MPT) : Travel (.wk x A p) (insert x A p) := by
  induction p with
  | wk y B p i =>
    simp only [insert]
    split_ifs
    · exact Travel.refl _
    · exact (Travel.single .ww).trans i.wk
  | _ => exact Travel.refl _

lemma travel_sort (p : MPT) : Travel p (sort p) := by
  induction p with
  | wk x A p i => exact i.wk.trans (travel_insert _)
  | _ => exact Travel.refl _

/-- Both proofs are good and collect to one proof. -/
def same (n : ℕ) (a b : Weak.WPT) : Bool :=
  good (embed a) && good (embed b) && decide (sort (norm n (embed a)) = sort (norm n (embed b)))

theorem same_spec {n : ℕ} {a b : Weak.WPT} (h : same n a b = true) :
    Weak.WProves a a.concl ∧ Weak.WProves b a.concl ∧ Weak.HubIso a b := by
  simp only [same,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨ha,hb⟩,e⟩ := h
  have ga := good_spec ha
  have gb := good_spec hb
  have wa := (embed_good _).mp ga
  have wb := (embed_good _).mp gb
  have ea := ((travel_norm n _).trans (travel_sort _)) ga
  have eb := ((travel_norm n _).trans (travel_sort _)) gb
  rw [e] at ea
  have all := ea.trans (Relation.EqvGen.symm _ _ eb)
  have c := all.structural.2
  rw [embed_concl,embed_concl] at c
  exact ⟨⟨wa.1,rfl,wa.2⟩,⟨wb.1,c.symm,wa.2⟩,(all.sound ga).ordinary wa wb⟩

end PWS.LKStar.Units.Structural.Syn.Need.Check
