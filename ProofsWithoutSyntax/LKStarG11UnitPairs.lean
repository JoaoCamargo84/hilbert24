import ProofsWithoutSyntax.LKStarG11UnitNeed

/-! # G11-b: nine pairs of proofs for the raw schemes with units

* `raw_exch_needed`, `raw_del_needed`: the exchanges and deletions are needed in `rawFamily`, with
  and without Mix.
* `raw_one_needed`: so are the two deletions of a conjunct with no other occurrence.
* `raw_wipe_or`: without Mix one of the two removals of a dead conjunction is needed.
* `raw_star_or`: with Mix one of them or one of the two units of Mix is needed. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Weak.Full.Val

open PWS.LKStar.Units PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm PWS.LKStar.Units.Structural.Syn
open PWS.LKStar.MixFree (PathIn)

variable {G : Formula → Prop} {𝓝 : List RawScheme} {mf : Bool}

/-! ## Exchange -/

/-- A conjunction needs both conjuncts. Positive literals count in axioms, `lit 0` also in
weakenings. -/
def vEx : Vl where
  both := true
  L _ b := b = true
  W n b := n = 0 ∧ b = true
  T := False
  le _ _ h := h.2

abbrev P0 : Formula := .lit 0 true
abbrev Q1 : Formula := .lit 1 true
abbrev Q2 : Formula := .lit 2 true

def exForm (s : Bool) : Formula := Raw.conjOf s P0 (.conj Q1 Q2)

open Weak.WPT in
def exA (s : Bool) : Weak.WPT :=
  if s then and [0] (wk [0,0] P0 (ax [3] [4] 3))
    (and [1,0] (ax [1] [0,1,0] 1) (ax [2] [1,1,0] 2))
  else and [0] (and [0,0] (ax [1] [0,0,0] 1) (ax [2] [1,0,0] 2)) (wk [1,0] P0 (ax [3] [4] 3))

open Weak.WPT in
def exB (s : Bool) : Weak.WPT :=
  wk [0] (exForm s) (wk [1] (.lit 1 false) (wk [2] (.lit 2 false) (ax [3] [4] 3)))

def exG (s : Bool) (A : Formula) : Prop :=
  A = exForm s ∨ A = .conj Q1 Q2 ∨ A = P0 ∨ A = Q1 ∨ A = Q2 ∨ A = .lit 1 false ∨ A = .lit 2 false ∨
    A = .lit 3 false ∨ A = .lit 3 true

lemma exG_closed (s : Bool) : Closed (exG s) := by
  constructor <;> intro A B h <;> cases s <;> simp [exG,exForm,Raw.conjOf] at h ⊢ <;> tauto

lemma exG_swap (s : Bool) : SwapOK vEx (exG s) (!s) := by
  refine .inr ⟨rfl,fun A B h => ?_⟩
  cases s <;> simp [exG,exForm,Raw.conjOf] at h <;> rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp [Vl.w,Vl.val,Vl.op,vEx]

lemma exG_del (s t β : Bool) : DelOK vEx (exG s) t β := by
  intro A B n h k
  cases s <;> cases t <;> simp [exG,exForm,Raw.conjOf] at h k <;>
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases k with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp [Vl.duo,Vl.w,Vl.val,Vl.op,vEx,Leafs]

lemma exG_one (s t : Bool) : OneOK vEx (exG s) t := by
  intro A B h
  cases s <;> cases t <;> simp [exG,exForm,Raw.conjOf] at h <;>
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp [Vl.solo,Vl.w,Vl.val,Vl.op,vEx,Leafs]

lemma keep_name {v : Vl} (n : RN) (hx : ∀ s, n = .exch s → SwapOK v G s)
    (hd : ∀ s β, n = .del s β → DelOK v G s β) (ho : ∀ s, n = .one s → OneOK v G s) : Keep v G n.schema := by
  rcases n with s | ⟨s,β⟩ | s | s | s
  · cases s
    exacts [keep_exchF (hx _ rfl),keep_exchT (hx _ rfl)]
  · cases s
    exacts [keep_delF (hd _ _ rfl),keep_delT (hd _ _ rfl)]
  · cases s
    exacts [keep_unitR,keep_unitL]
  · cases s
    exacts [keep_wipeF,keep_wipeT]
  · cases s
    exacts [keep_oneF (ho _ rfl),keep_oneT (ho _ rfl)]

/-- **Both exchanges are needed**, with and without Mix. -/
theorem raw_exch_needed (mf s : Bool) : RawNeeded mf rawFamily (RN.raw (.exch s)) := by
  intro 𝓝 sub no
  have e : Need.Check.same 12 (exA s) (exB s) = true := by cases s <;> decide +kernel
  refine not_presents e (by cases s <;> rfl) (by cases s <;> rfl) fun k => ?_
  have iG : In (exG s) (exA s).concl := by
    refine in_of [exForm s,.lit 1 false,.lit 2 false,.lit 3 false,.lit 3 true] ?_
      (by simp [exG])
    cases s <;> decide +kernel
  have := path_ev (v := vEx) (exG_closed s) sub iG (fun n l => keep_name n
    (fun t ht => ?_) (fun t β _ => exG_del s t β) fun t _ => exG_one s t) k
  · have := (congrFun this [0]).mp
    cases s <;> simp [exA,exB,ev,exForm,Raw.conjOf,Vl.op,Vl.w,Vl.val,vEx] at this
  · subst ht
    have : t = !s := by
      cases s <;> cases t <;> first | rfl | exact (no l).elim
    exact this ▸ exG_swap s

/-! ## Deletion -/

/-- One conjunct is enough, and only one literal counts, in axioms. -/
def vDel (β : Bool) : Vl where
  both := false
  L n b := n = 1 ∧ b = !β
  W _ _ := False
  T := False
  le _ _ h := h.elim

lemma vDel_loose (β : Bool) : Loose (vDel β) := ⟨rfl,fun _ _ => id⟩

abbrev lq (β : Bool) : Formula := .lit 1 (!β)
def delForm (s β : Bool) : Formula := Raw.conjOf s P0 (.disj (lq β) Q2)

/-- The axiom with `lit 1 (!β)` at `u`. -/
def axw (β : Bool) (u z : Addr) : Weak.WPT := if β then .ax u z 1 else .ax z u 1

open Weak.WPT in
def delA (s β : Bool) : Weak.WPT :=
  if s then and [0] (wk [0,0] P0 (ax [3] [4] 3)) (un (.or₀ Q2) [1,0] (axw β [0,1,0] [1]))
  else and [0] (un (.or₀ Q2) [0,0] (axw β [0,0,0] [1])) (wk [1,0] P0 (ax [3] [4] 3))

open Weak.WPT in
def delB (s β : Bool) : Weak.WPT := wk [0] (delForm s β) (wk [1] (.lit 1 β) (ax [3] [4] 3))

def delG (s β : Bool) (A : Formula) : Prop :=
  A = delForm s β ∨ A = .disj (lq β) Q2 ∨ A = P0 ∨ A = lq β ∨ A = Q2 ∨ A = .lit 1 β ∨
    A = .lit 3 false ∨ A = .lit 3 true

lemma delG_closed (s β : Bool) : Closed (delG s β) := by
  constructor <;> intro A B h <;> cases s <;> cases β <;>
    simp [delG,delForm,Raw.conjOf] at h ⊢ <;> tauto

lemma delG_del (s β t γ : Bool) (n : (t,γ) ≠ (s,β)) : DelOK (vDel β) (delG s β) t γ := by
  intro A B k h l
  cases s <;> cases t <;> simp [delG,delForm,Raw.conjOf] at h l <;>
    obtain ⟨rfl,rfl⟩ := h <;> cases β <;> cases γ <;>
    simp_all [Vl.duo,Vl.w,Vl.val,Vl.op,vDel,Leafs]

lemma delG_one (s β t : Bool) : OneOK (vDel β) (delG s β) t := by
  intro A B h
  cases s <;> cases t <;> simp [delG,delForm,Raw.conjOf] at h <;>
    obtain ⟨rfl,rfl⟩ := h <;> cases β <;>
    simp [Vl.solo,Vl.w,Vl.val,Vl.op,vDel,Leafs]

/-- **All four deletions are needed**, with and without Mix. -/
theorem raw_del_needed (mf s β : Bool) : RawNeeded mf rawFamily (RN.raw (.del s β)) := by
  intro 𝓝 sub no
  have e : Need.Check.same 12 (delA s β) (delB s β) = true := by
    cases s <;> cases β <;> decide +kernel
  refine not_presents e (by cases s <;> cases β <;> rfl) (by cases s <;> cases β <;> rfl) fun k => ?_
  have iG : In (delG s β) (delA s β).concl := by
    refine in_of [delForm s β,.lit 1 β,.lit 3 false,.lit 3 true] ?_ (by simp [delG])
    cases s <;> cases β <;> decide +kernel
  have := path_ev (v := vDel β) (delG_closed s β) sub iG (fun n l => keep_name n
    (fun t _ => .inl (vDel_loose β)) (fun t γ ht => delG_del s β t γ ?_)
    fun t _ => delG_one s β t) k
  · have := (congrFun this [0]).mp
    cases s <;> cases β <;>
      simp [delA,delB,axw,ev,delForm,Raw.conjOf,Vl.op,Vl.rv,Vl.w,Vl.val,vDel,Inputs,URule.digits] at this
  · rintro h; cases h; subst ht; exact no l

/-! ## Deletion of a conjunct with no other occurrence -/

/-- One conjunct is enough, and only ⊤ in an axiom counts. -/
def vOne : Vl where
  both := false
  L _ _ := False
  W _ _ := False
  T := True
  le _ _ h := h

def oneForm (s : Bool) : Formula := Raw.conjOf s .bot .top

open Weak.WPT in
def oneA (s : Bool) : Weak.WPT :=
  if s then and [0] (wk [0,0] .bot (one [1])) (one [1,0])
  else and [0] (one [0,0]) (wk [1,0] .bot (one [1]))

open Weak.WPT in
def oneB (s : Bool) : Weak.WPT := wk [0] (oneForm s) (one [1])

def oneG (s : Bool) (A : Formula) : Prop := A = oneForm s ∨ A = .bot ∨ A = .top

lemma oneG_closed (s : Bool) : Closed (oneG s) := by
  constructor <;> intro A B h <;> cases s <;> simp [oneG,oneForm,Raw.conjOf] at h ⊢ <;> tauto

lemma oneG_one (s : Bool) : OneOK vOne (oneG s) (!s) := by
  intro A B h
  cases s <;> simp [oneG,oneForm,Raw.conjOf] at h <;> obtain ⟨rfl,rfl⟩ := h <;>
    simp [Vl.solo,Vl.w,Vl.val,Vl.op,vOne]

/-- **Both deletions of a conjunct with no other occurrence are needed**, with and without Mix. -/
theorem raw_one_needed (mf s : Bool) : RawNeeded mf rawFamily (RN.raw (.one s)) := by
  intro 𝓝 sub no
  have e : Need.Check.same 12 (oneA s) (oneB s) = true := by cases s <;> decide +kernel
  refine not_presents e (by cases s <;> rfl) (by cases s <;> rfl) fun k => ?_
  have iG : In (oneG s) (oneA s).concl := by
    refine in_of [oneForm s,.top] ?_ (by simp [oneG])
    cases s <;> decide +kernel
  have := path_ev (v := vOne) (oneG_closed s) sub iG (fun n l => keep_name n
    (fun t _ => .inl ⟨rfl,fun _ _ => id⟩)
    (fun t γ _ A B n _ h => by cases s <;> simp [oneG,oneForm,Raw.conjOf] at h)
    (fun t ht => ?_)) k
  · have := (congrFun this [0]).mp
    have o (y : Addr) : ofW (.one y) = .one y := rfl
    cases s <;> simp [oneA,oneB,o,ev,oneForm,Raw.conjOf,Vl.op,Vl.w,Vl.val,vOne] at this
  · subst ht
    have : t = !s := by
      cases s <;> cases t <;> first | rfl | exact (no l).elim
    exact this ▸ oneG_one s

/-! ## Proofs with a star -/

abbrev taut : Formula := .disj (.lit 1 false) (.lit 1 true)
def cutForm : Formula := .conj P0 taut

open Weak.WPT in
def cutA : Weak.WPT :=
  and [0] (wk [0,0] P0 (ax [3] [4] 3)) (un .or₂ [1,0] (ax [0,1,0] [1,1,0] 1))
open Weak.WPT in
def cutB : Weak.WPT := wk [0] cutForm (ax [3] [4] 3)

def cutG (A : Formula) : Prop :=
  A = cutForm ∨ A = taut ∨ A = P0 ∨ A = .lit 1 false ∨ A = .lit 1 true ∨
    A = .lit 3 false ∨ A = .lit 3 true

lemma cutG_closed : Closed cutG := by
  constructor <;> intro A B h <;> simp [cutG,cutForm] at h ⊢ <;> tauto

theorem raw_plain (sub : 𝓝 ⊆ rawFamily)
    (K : ∀ n : RN, n.raw ∈ 𝓝 → Core n ∨ mf = true ∧ ∃ s, n = .unit s) : ¬ RawPresents mf 𝓝 := by
  have e : Need.Check.same 12 cutA cutB = true := by decide +kernel
  refine not_presents e rfl rfl fun k => ?_
  have iG : In cutG cutA.concl := in_of [cutForm,.lit 3 false,.lit 3 true] (by decide +kernel)
    (by simp [cutG])
  have := path_plain cutG_closed sub iG (fun _ => .inl (vDel_loose false)) K k
    (ofW_ordinary _)
  have := (congrFun this [0]).mp
  simp [cutA,cutB,ev,cutForm,Vl.op,Vl.rv,Vl.w,Vl.val,vDel,Inputs,URule.digits] at this

/-- **Without Mix one of the two removals of a dead conjunction is needed.** -/
theorem raw_wipe_or (sub : 𝓝 ⊆ rawFamily) (a : RN.raw (.wipe true) ∉ 𝓝)
    (b : RN.raw (.wipe false) ∉ 𝓝) : ¬ RawPresents true 𝓝 := by
  refine raw_plain sub fun n l => ?_
  rcases n with s | ⟨s,β⟩ | s | s | s
  · exact .inl trivial
  · exact .inl trivial
  · exact .inr ⟨rfl,s,rfl⟩
  · cases s
    exacts [(b l).elim,(a l).elim]
  · exact .inl trivial

/-- **With Mix one of them or one of the two units of Mix is needed.** -/
theorem raw_star_or (sub : 𝓝 ⊆ rawFamily) (a : ∀ s, RN.raw (.wipe s) ∉ 𝓝)
    (b : ∀ s, RN.raw (.unit s) ∉ 𝓝) (mf : Bool) : ¬ RawPresents mf 𝓝 := by
  refine raw_plain sub fun n l => ?_
  rcases n with s | ⟨s,β⟩ | s | s | s
  · exact .inl trivial
  · exact .inl trivial
  · exact (b s l).elim
  · exact (a s l).elim
  · exact .inl trivial

end PWS.LKStar.Units.Structural.Weak.Full.Val
