import ProofsWithoutSyntax.LKStarG12Act

/-! # c3: schemes that sets of active roots show to be needed

The choices and the examples are those of G11-b. Mix adds no equality between their states. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Need.Act

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Weak.Marked PWS.LKStar.Weak.Marked.Free
open PWS.LKStar.Syn hiding Frame Schema.Step
open PWS.LKStar.Syn.Need (Nm R sch Act i₀ i₁)
open PWS.LKStar.Syn.Need.Act (unS andS mem_unS mem_unS_self mem_andS mem_andS_self change on₀ con₀ leaf₀
  ctrClosed laws_o2 twice or₁Closed or₀Closed orOpen laws_o3a laws_o3b laws_o3cd lose conLose
  laws_un_or2 laws_un_ctr laws_and orPair ctrPair andPair l d half laws_flip conR conL laws_right
  laws_left side)
open Weak.WPT

lemma side_state {M : Act} (L : ∀ o, M.con False False o ↔ ¬ o) {Q : Weak.WPT} {z : Addr}
    {s : Set Addr} (l : M.leaf [1] [2] ∅) (e : (sm M).eval (embed Q) s) (n : [1,0] ∉ s)
    (m : z ∈ s) (k : z ≠ [0]) (k' : z ≠ [0,0]) :
    ∃ u, (sm M).eval (embed (side Q)) u ∧ z ∈ u := by
  refine ⟨andS [0] ∅ s False,⟨∅,s,eval_wk.mpr l,e,False,?_,rfl⟩,?_⟩
  · have a : ¬ [0,0] ∈ (∅ : Set Addr) := id
    simp only [a,n]
    exact (L _).mpr id
  · rw [mem_andS k]
    exact ⟨.inr m,k',by rintro rfl; exact n m⟩

lemma ne_of {M : Act} {a : Weak.WPT} {p : MPT} {z : Addr} (e : ∃ u, (sm M).eval (embed a) u ∧ z ∈ u)
    (h : ∀ s, (sm M).eval p s → M.leaf [1] [2] s) (k : z ≠ [1]) (k' : z ≠ [2]) :
    (sm M).eval (embed a) ≠ (sm M).eval p := by
  intro f
  obtain ⟨u,hu,m⟩ := e
  rw [f] at hu
  exact (M.sub (h u hu) m).elim k k'

/-- One of the two rules that remove a weakened copy is needed. -/
theorem o2_needed (𝓝 : List Schema) (sub : 𝓝 ⊆ linear) (a : s_o2a ∉ 𝓝) (b : s_o2b ∉ 𝓝) :
    ¬ Presents 𝓝 := by
  refine needed laws_o2 (n := 9) (a := ax [1] [2] 0) (b := twice) (by decide +kernel)
    ?_ 𝓝 sub (by rintro _ (rfl | rfl) <;> assumption)
  intro f
  have h : (sm (change ctrClosed con₀)).eval (embed (ax [1] [2] 0)) {[1],[2]} := .inr rfl
  rw [f] at h
  obtain ⟨u,-,o,k,e⟩ := h
  have : ([1] : Addr) ∈ unS .ctr [1] u o := by rw [← e]; simp
  rw [mem_unS_self] at this
  exact k.2.2 this

theorem c3_o3a : Qc3 s_o3a := by
  refine c3_single (k := .o3a) laws_o3a (n := 9)
    (a := un .or₂ [1] (wk [0,1] (.lit 5 false) (ax [1,1] [2] 0)))
    (b := un (.or₁ (.lit 5 false)) [1] (ax [1,1] [2] 0)) (by decide +kernel) ?_
  intro f
  have h : (sm (change or₁Closed con₀)).eval
      (embed (un .or₂ [1] (wk [0,1] (.lit 5 false) (ax [1,1] [2] 0)))) (unS .or₂ [1] {[1,1],[2]} True) :=
    ⟨_,eval_wk.mpr (.inr rfl),True,by simp [change,or₁Closed,on₀,i₀,i₁],rfl⟩
  rw [f] at h
  obtain ⟨u,-,o,k,e⟩ := h
  have : ([1] : Addr) ∈ unS (.or₁ (.lit 5 false)) [1] u o := by rw [← e,mem_unS_self]; trivial
  rw [mem_unS_self] at this
  exact k.2 this

theorem c3_o3b : Qc3 s_o3b := by
  refine c3_single (k := .o3b) laws_o3b (n := 9)
    (a := un .or₂ [1] (wk [1,1] (.lit 5 false) (ax [0,1] [2] 0)))
    (b := un (.or₀ (.lit 5 false)) [1] (ax [0,1] [2] 0)) (by decide +kernel) ?_
  intro f
  have h : (sm (change or₀Closed con₀)).eval
      (embed (un .or₂ [1] (wk [1,1] (.lit 5 false) (ax [0,1] [2] 0)))) (unS .or₂ [1] {[0,1],[2]} True) :=
    ⟨_,eval_wk.mpr (.inr rfl),True,by simp [change,or₀Closed,on₀,i₀,i₁],rfl⟩
  rw [f] at h
  obtain ⟨u,-,o,k,e⟩ := h
  have : ([1] : Addr) ∈ unS (.or₀ (.lit 5 false)) [1] u o := by rw [← e,mem_unS_self]; trivial
  rw [mem_unS_self] at this
  exact k.2 this

/-- One of the two rules that weaken a whole disjunction is needed. -/
theorem o3cd_needed (𝓝 : List Schema) (sub : 𝓝 ⊆ linear) (a : s_o3c ∉ 𝓝) (b : s_o3d ∉ 𝓝) :
    ¬ Presents 𝓝 := by
  refine needed laws_o3cd (n := 9)
    (a := wk [3] (.disj (.lit 5 false) (.lit 6 false)) (ax [1] [2] 0))
    (b := un (.or₀ (.lit 6 false)) [3] (wk [0,3] (.lit 5 false) (ax [1] [2] 0)))
    (by decide +kernel) ?_ 𝓝 sub (by rintro _ (rfl | rfl) <;> assumption)
  intro f
  have h : (sm (change orOpen con₀)).eval
      (embed (wk [3] (.disj (.lit 5 false) (.lit 6 false)) (ax [1] [2] 0))) ∅ :=
    eval_wk.mpr (.inl rfl)
  rw [f] at h
  obtain ⟨u,-,o,k,e⟩ := h
  have : ([3] : Addr) ∈ unS (.or₀ (.lit 6 false)) [3] u o := by
    rw [mem_unS_self]; exact k.1.mpr k.2
  rw [← e] at this
  exact this

theorem c3_m2un_or2 : Qc3 s_m2un_or2 := by
  refine c3_single (k := .m2un_or2) laws_un_or2 (n := 12) (a := orPair)
    (b := wk [0] (.conj (l 5) (.disj (d 1) (d 2))) (wk [3] (.conj (l 1) (l 2)) (ax [1] [2] 0)))
    (by decide +kernel)
    (ne_of (z := [3]) (side_state (by simp [change,con₀]) (.inl rfl)
      ⟨_,⟨_,_,.inr rfl,.inr rfl,True,by simp [change,con₀],rfl⟩,False,.inr ⟨rfl,?_⟩,rfl⟩
      ?_ ?_ (by decide) (by decide)) (fun _ h => eval_wk.mp (eval_wk.mp h)) (by decide) (by decide))
  all_goals simp [unS,andS,i₀,i₁]

theorem c3_m2un_ctr : Qc3 s_m2un_ctr := by
  refine c3_single (k := .m2un_ctr) laws_un_ctr (n := 12) (a := ctrPair)
    (b := wk [0] (.conj (l 5) (d 1)) (wk [3] (.conj (l 1) (l 1)) (ax [1] [2] 0)))
    (by decide +kernel)
    (ne_of (z := [3]) (side_state (by simp [change,con₀]) (.inl rfl)
      ⟨_,⟨_,_,.inr rfl,.inr rfl,True,by simp [change,con₀],rfl⟩,False,.inr ⟨rfl,?_⟩,rfl⟩
      ?_ ?_ (by decide) (by decide)) (fun _ h => eval_wk.mp (eval_wk.mp h)) (by decide) (by decide))
  all_goals simp [unS,andS,i₀,i₁]

theorem c3_m2and : Qc3 s_m2and := by
  refine c3_single (k := .m2and) laws_and (n := 12) (a := andPair)
    (b := wk [0] (.conj (l 5) (.conj (d 1) (d 2))) (wk [3] (l 1) (wk [4] (l 2) (ax [1] [2] 0))))
    (by decide +kernel)
    (ne_of (z := [3]) (side_state (by simp [change,conLose]) (.inl rfl)
      ⟨_,_,.inr rfl,.inr rfl,False,by simp [change,conLose],rfl⟩
      ?_ ?_ (by decide) (by decide)) (fun _ h => eval_wk.mp (eval_wk.mp (eval_wk.mp h)))
      (by decide) (by decide))
  all_goals simp [andS]

theorem c3_flip : Qc3 s_flip := by
  refine c3_single (k := .flip) laws_flip (n := 12) (a := side (ax [3] [1,0] 1))
    (b := wk [0] (.conj (l 5) (d 1)) (wk [3] (l 1) (ax [1] [2] 0)))
    (by decide +kernel) ?_
  intro f
  obtain ⟨u,h,m⟩ := side_state (M := half) (Q := ax [3] [1,0] 1) (z := [3]) (s := {[3]})
    (by simp [half,con₀]) (.inl (.inl rfl)) (.inr rfl) (by simp) rfl (by decide) (by decide)
  rw [f] at h
  exact absurd (half.sub (eval_wk.mp (eval_wk.mp h)) m) (by simp)

/-- One of the two rules that mark a right premise is needed. -/
theorem right_needed (𝓝 : List Schema) (sub : 𝓝 ⊆ linear) (a : s_m1R ∉ 𝓝) (b : s_m6R ∉ 𝓝) :
    ¬ Presents 𝓝 := by
  refine needed laws_right (n := 12) (a := side (ax [3] [1,0] 1))
    (b := wk [0] (.conj (l 5) (d 1)) (wk [3] (l 1) (ax [1] [2] 0)))
    (by decide +kernel) ?_ 𝓝 sub (by rintro _ (rfl | rfl) <;> assumption)
  refine ne_of (z := [3]) ⟨_,⟨∅,{[3],[1,0]},eval_wk.mpr (.inl rfl),.inr rfl,True,?_,rfl⟩,?_⟩
    (fun _ h => eval_wk.mp (eval_wk.mp h)) (by decide) (by decide)
  · simp [change,conR]
  · simp [andS]

/-- One of the two rules that mark a left premise is needed. -/
theorem left_needed (𝓝 : List Schema) (sub : 𝓝 ⊆ linear) (a : s_m1L ∉ 𝓝) (b : s_m6L ∉ 𝓝) :
    ¬ Presents 𝓝 := by
  refine needed laws_left (n := 12)
    (a := and [0] (ax [3] [0,0] 1) (wk [1,0] (l 5) (ax [1] [2] 0)))
    (b := wk [0] (.conj (d 1) (l 5)) (wk [3] (l 1) (ax [1] [2] 0)))
    (by decide +kernel) ?_ 𝓝 sub (by rintro _ (rfl | rfl) <;> assumption)
  refine ne_of (z := [3]) ⟨_,⟨{[3],[0,0]},∅,.inr rfl,eval_wk.mpr (.inl rfl),True,?_,rfl⟩,?_⟩
    (fun _ h => eval_wk.mp (eval_wk.mp h)) (by decide) (by decide)
  · simp [change,conL]
  · simp [andS]

end PWS.LKStar.G12.Need.Act
