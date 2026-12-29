import ProofsWithoutSyntax.LKStarG13SizeBound

/-! # G13 A2 without units: the least size bounds are 3 and 5

A family is admissible at `s` if its schemes are linear, sound, without `∗` and bounded by `s`. With
Mix some admissible family presents at 3 and none below (`linear_size`). Without Mix this holds
for 5 (`mixless_size`). -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Syn

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Weak.Marked (MPT MGood mMixes)

/-- Admissible at `s`. The schemes are arbitrary, not taken from a known family. -/
def Admissible (s : ℕ) (𝓜 : List Schema) : Prop :=
  ∀ S ∈ 𝓜, S.Linear ∧ S.StarFree ∧ S.Sound ∧ S.Bounded s

/-- The size bounds at which some finite admissible family has the property `P`. -/
def Sizes (P : List Schema → Prop) : Set ℕ := {s | ∃ 𝓜, Admissible s 𝓜 ∧ P 𝓜}

lemma Schema.Bounded.mono {S : Schema} {s r : ℕ} (h : S.Bounded s) (l : s ≤ r) : S.Bounded r :=
  ⟨h.1.trans l,h.2.1.trans l,fun i => (h.2.2 i).trans l⟩

lemma Admissible.mono {s r : ℕ} {𝓜 : List Schema} (h : Admissible s 𝓜) (l : s ≤ r) :
    Admissible r 𝓜 :=
  fun S m => ⟨(h S m).1,(h S m).2.1,(h S m).2.2.1,(h S m).2.2.2.mono l⟩

namespace Size

open PWS.LKStar.Weak.Marked hiding Frame
open PWS.LKStar.Syn.Need (In Closed)
open PWS.LKStar.Weak (addRoot)

variable {t u p q : MPT} {Γ : ASeq} {G : Formula → Prop} {𝓜 : List Schema}

/-! ## Two proofs with one combinatorial proof -/

def P₀ : Formula := .disj (.lit 0 false) (.lit 0 true)
def A₀ : Formula := .disj P₀ P₀
def D₀ : Formula := .conj A₀ A₀

def G₀ (F : Formula) : Prop := F = D₀ ∨ F = A₀ ∨ F = P₀ ∨ ∃ n β, F = .lit n β

lemma few : Few G₀ where
  closed := by
    constructor
    · rintro A B (e | e | e | ⟨n,β,e⟩)
      · cases e; exact ⟨.inr (.inl rfl),.inr (.inl rfl)⟩
      all_goals cases e
    · rintro A B (e | e | e | ⟨n,β,e⟩)
      · cases e
      · cases e; exact ⟨.inr (.inr (.inl rfl)),.inr (.inr (.inl rfl))⟩
      · cases e; exact ⟨.inr (.inr (.inr ⟨_,_,rfl⟩)),.inr (.inr (.inr ⟨_,_,rfl⟩))⟩
      · cases e
  conj := by
    rintro A B (e | e | e | ⟨n,β,e⟩)
    · cases e; exact ⟨rfl,rfl⟩
    all_goals cases e
  top := by
    rintro A (rfl | rfl | rfl | ⟨n,β,rfl⟩) <;> simp [dis,D₀,A₀,P₀]
  half := by
    rintro A B (e | e | e | ⟨n,β,e⟩) <;> cases e <;> simp [dis,P₀]

/-- The conjunction weakened, and the conjunction of a weakened and of a proved input. -/
def left₀ : Weak.WPT := .wk [0] D₀ (.ax [1] [2] 1)
def right₀ : Weak.WPT := .and [0] (.wk [0,0] A₀ (.ax [1] [2] 1))
  (.un (.or₀ P₀) [1,0] (.un .or₂ [0,1,0] (.ax [0,0,1,0] [1,0,1,0] 0)))

private def side₀ : Weak.WPT :=
  .un (.or₀ P₀) [1,0] (.un .or₂ [0,1,0] (.ax [0,0,1,0] [1,0,1,0] 0))

private lemma side_concl : (embed side₀).concl = fun z => if z = [1,0] then some A₀ else none := by
  funext z
  by_cases a : z = [1,0]
  · subst a; simp [side₀,embed,MPT.concl,unOp,axOp,URule.seq,A₀,P₀]
  by_cases b : z = [0,1,0]
  · subst b; simp [side₀,embed,MPT.concl,unOp,URule.digits]
  by_cases c : z = [0,0,1,0]
  · subst c; simp [side₀,embed,MPT.concl,unOp,URule.digits]
  by_cases d : z = [1,0,1,0]
  · subst d; simp [side₀,embed,MPT.concl,unOp,URule.digits]
  · simp [side₀,embed,MPT.concl,unOp,axOp,URule.digits,a,b,c,d]

private lemma side_wf : (embed side₀).WF := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · intro e; simp at e
  all_goals simp [embed,MPT.concl,unOp,axOp,URule.seq,URule.digits]

private lemma main_concl : (embed (.wk [0,0] A₀ (.ax [1] [2] 1))).concl = fun z =>
    if z = [0,0] then some A₀ else if z = [1] then some (.lit 1 false) else
      if z = [2] then some (.lit 1 true) else none := by
  funext z; simp [embed,MPT.concl,addRoot,axOp]

lemma right_concl : (embed right₀).concl = fun z => if z = [0] then some D₀ else
    if z = [1] then some (.lit 1 false) else if z = [2] then some (.lit 1 true) else none := by
  have e : (embed right₀).concl = andOp [0] (andSeq [0] (embed (.wk [0,0] A₀ (.ax [1] [2] 1))).concl
      (embed side₀).concl) (embed (.wk [0,0] A₀ (.ax [1] [2] 1))).concl (embed side₀).concl := rfl
  rw [e,main_concl,side_concl]
  funext z
  by_cases a : z = [0]
  · subst a; simp [andOp,andSeq,andV,D₀]
  by_cases b : z = [0,0]
  · subst b; simp [andOp]
  by_cases c : z = [1,0]
  · subst c; simp [andOp]
  · by_cases d : z = [1]
    · subst d; simp [andOp]
    by_cases d' : z = [2]
    · subst d'; simp [andOp]
    · simp [andOp,a,b,c,d,d']

lemma right_good : MGood (embed right₀) := by
  constructor
  · refine ⟨⟨?_,?_⟩,side_wf,?_⟩
    · intro e; simp at e
    · simp [embed,MPT.concl,axOp]
    change (embed (.wk [0,0] A₀ (.ax [1] [2] 1))).concl _ ≠ none ∧ (embed side₀).concl _ ≠ none ∧
      (embed (.wk [0,0] A₀ (.ax [1] [2] 1))).concl _ = none ∧ (embed side₀).concl _ = none ∧
      Perm.Disj (embed (.wk [0,0] A₀ (.ax [1] [2] 1))).concl (embed side₀).concl
    rw [main_concl,side_concl]
    refine ⟨by simp,by simp,by simp,by simp,fun z => ?_⟩
    by_cases c : z = [1,0]
    · subst c; left; simp
    · right; simp [c]
  · rw [right_concl]
    have live : ∀ z, (if z = [0] then some D₀ else if z = [1] then some (Formula.lit 1 false) else
        if z = [2] then some (.lit 1 true) else none) ≠ none → z = [0] ∨ z = [1] ∨ z = [2] := by
      intro z h
      by_contra k
      push Not at k
      exact h (by simp [k.1,k.2.1,k.2.2])
    intro y z a b s
    rcases live y a with rfl | rfl | rfl <;> rcases live z b with rfl | rfl | rfl <;>
      first | rfl | exact absurd s (by simp [List.suffix_cons_iff])

lemma right_path : Travel (embed right₀) (embed left₀) := by
  refine (Travel.single .m1R).trans ?_
  refine (Travel.trans ?_ (Travel.single (.o4 (A := A₀) (B := A₀) (q := .star)))).trans
    (Travel.single .m5R).wk
  refine Travel.andR ?_
  refine (Travel.single .m2un).trans ?_
  refine Travel.trans ?_ (Travel.single (.o3c (A := P₀) (B := P₀)))
  refine Travel.ctx (.un (.or₀ P₀) [1,0] .hole) ?_
  refine (Travel.single .m2un).trans ?_
  refine Travel.trans ?_ (Travel.single (.o3d (A := .lit 0 false) (B := .lit 0 true)))
  refine Travel.trans ?_ (Travel.single .o3a)
  refine Travel.ctx (.un .or₂ [0,1,0] .hole) ?_
  refine Travel.trans (Travel.ctx (.mark [0,0,1,0] .hole) (Travel.single (.m4 (.inr rfl)))) ?_
  exact Travel.single .m3

/-- The sequent `A∧A, c̄, c`. -/
def Γ₀ : ASeq := (embed right₀).concl

lemma right_proves : Weak.WProves right₀ Γ₀ := embed_proves.mp ⟨right_good.1,rfl,right_good.2⟩

lemma left_proves : Weak.WProves left₀ Γ₀ := by
  have e := right_path right_good
  exact embed_proves.mp ⟨(e.good right_good).1,e.structural.2.symm,right_good.2⟩

lemma pair : Weak.HubIso right₀ left₀ :=
  (theoremC right_proves left_proves).mpr (right_path right_good).promote

lemma formulas : In G₀ Γ₀ := by
  intro z A e
  simp only [Γ₀,right_concl] at e
  split_ifs at e <;> cases e
  · exact .inl rfl
  · exact .inr (.inr (.inr ⟨_,_,rfl⟩))
  · exact .inr (.inr (.inr ⟨_,_,rfl⟩))

/-! ## Paths keep the number of conjunctions -/

lemma ands_plug (C : Context) (h : ands p = ands q) : ands (C.plug p) = ands (C.plug q) := by
  induction C <;> simp_all [Context.plug,ands]

lemma ands_rotation (h : Rotation p q) : ands p = ands q := by
  cases h <;> simp [ands,ands_readdress] <;> omega

lemma plug_mixes {C : Context} (h : mMixes (C.plug p) = 0) : mMixes p = 0 := by
  induction C <;> simp_all [Context.plug,mMixes]

lemma path_ands {ok : MPT → Prop} (e : ∀ {p q}, ok p → ok q → Edge 𝓜 p q → ands p = ands q)
    (h : MixFree.PathIn ok (Edge 𝓜) p q) : ands p = ands q := by
  obtain ⟨hp,hq,h⟩ := h
  suffices ∀ a b : Subtype ok, Relation.EqvGen (fun u v : Subtype ok => Edge 𝓜 u.val v.val) a b →
      ands a.val = ands b.val from this _ _ h
  intro a b h
  induction h with
  | rel a b s => exact e a.2 b.2 s
  | refl => rfl
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j

private lemma differ : ands (embed right₀) ≠ ands (embed left₀) := by
  simp [right₀,left₀,embed,ands]

/-- No family admissible at 2 presents. -/
theorem none_two (h : Admissible 2 𝓜) : ¬ Presents 𝓜 := by
  intro P
  refine differ (path_ands (fun {p q} a b s => ?_) ((P Γ₀ _ _ right_proves left_proves).mp pair))
  cases s with
  | perm C r => exact ands_plug C (ands_rotation r)
  | scheme m s =>
    obtain ⟨C,l,r,m',rfl,rfl⟩ := s
    obtain ⟨i,-,-,b'⟩ := h _ m
    obtain ⟨w,c,g⟩ := a.1
    exact ands_plug C (two few i b' m' (plug_in few.closed ⟨w,c ▸ g⟩ (c ▸ formulas)))

/-- No family admissible at 4 presents without Mix. -/
theorem none_four (h : Admissible 4 𝓜) : ¬ FreePresents 𝓜 := by
  intro P
  refine differ (path_ands (fun {p q} a b s => ?_)
    ((P Γ₀ _ _ right_proves left_proves rfl rfl).mp pair))
  cases s with
  | perm C r => exact ands_plug C (ands_rotation r)
  | scheme m s =>
    obtain ⟨C,l,r,m',rfl,rfl⟩ := s
    obtain ⟨i,f,o,b'⟩ := h _ m
    obtain ⟨w,c,g⟩ := a.1.1
    exact ands_plug C (four few i f o b' m' (plug_in few.closed ⟨w,c ▸ g⟩ (c ▸ formulas))
      (plug_mixes a.2) (plug_mixes b.2))

end Size

/-! ## The least size bounds -/

theorem trim_bounded : ∀ S ∈ G13.Trim.trim, S.Bounded 3 := by
  simp only [G13.Trim.trim,G13.Trim.names,List.map_cons,List.map_nil,Need.sch,List.forall_mem_cons]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,fun _ k => nomatch k⟩ <;>
    (refine ⟨by decide,by decide,fun i => ?_⟩
     simp only [s_o2b,s_wun_or2,s_wun_ctr,s_wmixL,s_wandR,s_o4,s_o3a,s_o3b,s_o3d,s_m2un_or2,
       s_m2un_ctr,s_m2side_or2,s_m2side_ctr,s_m2and,s_m2mixL,s_m2andL,s_m2andR,s_m1R,s_m1L,s_flip,
       s_absorb]
     first | exact Nat.zero_le _ | (split <;> simp))

theorem trim_admissible : Admissible 3 G13.Trim.trim := fun S m =>
  have k := G13.Trim.trim_sub m
  ⟨linear_linear S k,linear_starFree S k,linear_sound S k,trim_bounded S m⟩

theorem tiny_admissible : Admissible 5 tiny := fun S m =>
  have k := tiny_subset m
  ⟨mixless_linear S k,mixless_starFree S k,mixless_sound S k,mixless_bounded S k⟩

/-- **A2, setting L1.** With Mix the least size bound of a presenting family is 3. -/
theorem linear_size : IsLeast (Sizes Presents) 3 := by
  refine ⟨⟨_,trim_admissible,G13.Trim.trim_presents⟩,?_⟩
  rintro s ⟨𝓜,a,h⟩
  by_contra n
  exact Size.none_two (Admissible.mono a (by omega)) h

/-- **A2, setting L2.** Without Mix the least size bound of a presenting family is 5. -/
theorem mixless_size : IsLeast (Sizes FreePresents) 5 := by
  refine ⟨⟨_,tiny_admissible,tiny_free_presents⟩,?_⟩
  rintro s ⟨𝓜,a,h⟩
  by_contra n
  exact Size.none_four (Admissible.mono a (by omega)) h

end PWS.LKStar.Syn
