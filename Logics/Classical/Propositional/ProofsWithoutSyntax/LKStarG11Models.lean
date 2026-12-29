import ProofsWithoutSyntax.LKStarG11ActInvariant
import ProofsWithoutSyntax.LKStarG11Check

/-! # Schemes that sets of active roots show to be needed

Each choice below has the laws of every scheme except those named. The kernel checks that the two
proofs of each example have the same combinatorial proof, and their states differ. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Syn.Need

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Weak.Marked PWS.LKStar.Weak.Marked.Free

namespace Act

/-- The usual behaviour of a unary rule: the root is active when an input is. -/
def on₀ : URule → Prop → Prop → Prop → Prop
  | .or₀ _,a,_,o => o ↔ a
  | .or₁ _,_,b,o => o ↔ b
  | .or₂,a,b,o | .ctr,a,b,o => o ↔ a ∨ b

def con₀ (a b o : Prop) : Prop := (a ↔ b) ∧ (o ↔ a)

/-- An axiom has no active root or two. -/
def leaf₀ (x y : Addr) (s : Set Addr) : Prop := s = ∅ ∨ s = {x,y}

lemma sub₀ {x y : Addr} {s : Set Addr} (h : leaf₀ x y s) : s ⊆ {x,y} := by
  rcases h with rfl | rfl
  · exact Set.empty_subset _
  · exact subset_rfl

lemma move₀ {x y : Addr} {s : Set Addr} (τ : Addr ≃ Addr) (h : leaf₀ x y s) :
    leaf₀ (τ x) (τ y) {z | τ.symm z ∈ s} := by
  rcases h with rfl | rfl
  · exact .inl rfl
  · refine .inr ?_
    ext z
    simp [Equiv.symm_apply_eq]

/-- The usual choice, with other unary rules and conjunctions. -/
def change (on : URule → Prop → Prop → Prop → Prop) (con : Prop → Prop → Prop → Prop) : Act where
  leaf := leaf₀
  on := on
  con := con
  sub := sub₀
  move := move₀

lemma dead₀ (x y : Addr) (s : Set Addr) : leaf₀ x y s ∧ x ∉ s ↔ s = ∅ := by
  constructor
  · rintro ⟨rfl | rfl,h⟩
    · rfl
    · simp at h
  · rintro rfl; exact ⟨.inl rfl,id⟩

lemma flip₀ (x y : Addr) (s : Set Addr) : leaf₀ x y s ∧ y ∉ s ↔ s = ∅ := by
  constructor
  · rintro ⟨rfl | rfl,h⟩
    · rfl
    · simp at h
  · rintro rfl; exact ⟨.inl rfl,id⟩

/-- A choice whose states tell two equal proofs apart. -/
theorem needed {M : Act} {out : Nm → Prop} (L : M.Laws out) {n : ℕ} {a b : Weak.WPT}
    (e : Check.same n a b = true) (ma : MixFree.wMixes a = 0) (mb : MixFree.wMixes b = 0)
    (ne : M.sem.eval (embed a) ≠ M.sem.eval (embed b)) (𝓝 : List Schema) (sub : 𝓝 ⊆ mixless)
    (no : ∀ n, out n → sch n ∉ 𝓝) : ¬ FreePresents 𝓝 := by
  obtain ⟨ha,hb,i⟩ := Check.same_spec e
  exact needed_of (invariant L fun _ => True) ⟨fun _ => ⟨trivial,trivial⟩,fun _ => ⟨trivial,trivial⟩⟩
    ha hb ma mb (fun _ _ _ => trivial) i ne 𝓝 sub no

theorem needed_single {M : Act} {k : Nm} (L : M.Laws (· = k)) {n : ℕ} {a b : Weak.WPT}
    (e : Check.same n a b = true) (ma : MixFree.wMixes a = 0) (mb : MixFree.wMixes b = 0)
    (ne : M.sem.eval (embed a) ≠ M.sem.eval (embed b)) :
    Needed FreePresents mixless (sch k) := fun 𝓝 s o =>
  needed L e ma mb ne 𝓝 s (by rintro _ rfl; exact o)

/-! ## The examples

`side Q` has the premise `Q` beside a conjunct introduced by weakening, so `Q` contributes no
link. -/

open Weak.WPT in
def side (Q : Weak.WPT) : Weak.WPT := and [0] (wk [0,0] (.lit 5 false) (ax [1] [2] 0)) Q

lemma side_state {M : Act} (L : ∀ o, M.con False False o ↔ ¬ o) {Q : Weak.WPT} {z : Addr}
    {s : Set Addr} (l : M.leaf [1] [2] ∅) (e : M.sem.eval (embed Q) s) (n : [1,0] ∉ s)
    (m : z ∈ s) (k : z ≠ [0]) (k' : z ≠ [0,0]) :
    ∃ u, M.sem.eval (embed (side Q)) u ∧ z ∈ u := by
  refine ⟨andS [0] ∅ s False,⟨∅,s,eval_wk.mpr l,e,False,?_,rfl⟩,?_⟩
  · have a : ¬ [0,0] ∈ (∅ : Set Addr) := id
    simp only [a,n]
    exact (L _).mpr id
  · rw [mem_andS k]
    exact ⟨.inr m,k',by rintro rfl; exact n m⟩

lemma ne_of {M : Act} {a : Weak.WPT} {p : MPT} {z : Addr} (e : ∃ u, M.sem.eval (embed a) u ∧ z ∈ u)
    (h : ∀ s, M.sem.eval p s → M.leaf [1] [2] s) (k : z ≠ [1]) (k' : z ≠ [2]) :
    M.sem.eval (embed a) ≠ M.sem.eval p := by
  intro f
  obtain ⟨u,hu,m⟩ := e
  rw [f] at hu
  exact (M.sub (h u hu) m).elim k k'

/-! ## Two weakenings before a contraction -/

section
open Weak.WPT

/-- No copy of a contraction is active. -/
def ctrClosed : URule → Prop → Prop → Prop → Prop
  | .ctr,a,b,o => ¬ a ∧ ¬ b ∧ ¬ o
  | r,a,b,o => on₀ r a b o

lemma laws_o2 : (change ctrClosed con₀).Laws (fun n => n = .o2a ∨ n = .o2b) := by
  constructor <;> simp only [change,ctrClosed,on₀,con₀,not_or,false_or,or_false] <;>
    first | exact dead₀ | exact fun _ => flip₀ | (intros; tauto) | skip
  all_goals first | (rintro a b c m o ⟨x,y,z⟩ ⟨u,v,w⟩; exact ⟨False,by tauto,by tauto⟩) | skip

def twice : Weak.WPT := un .ctr [1] (wk [2,1] (.lit 0 false) (ax [3,1] [2] 0))

/-- One of the two rules that remove a weakened copy is needed. -/
theorem o2_needed (𝓝 : List Schema) (sub : 𝓝 ⊆ mixless) (a : s_o2a ∉ 𝓝) (b : s_o2b ∉ 𝓝) :
    ¬ FreePresents 𝓝 := by
  refine needed laws_o2 (n := 9) (a := ax [1] [2] 0) (b := twice) (by decide +kernel) rfl rfl
    ?_ 𝓝 sub (by rintro _ (rfl | rfl) <;> assumption)
  intro f
  have h : (change ctrClosed con₀).sem.eval (embed (ax [1] [2] 0)) {[1],[2]} := .inr rfl
  rw [f] at h
  obtain ⟨u,-,o,k,e⟩ := h
  have : ([1] : Addr) ∈ unS .ctr [1] u o := by rw [← e]; simp
  rw [mem_unS_self] at this
  exact k.2.2 this

/-! ## Disjunction -/

def or₁Closed : URule → Prop → Prop → Prop → Prop
  | .or₁ _,_,b,o => ¬ b ∧ ¬ o
  | r,a,b,o => on₀ r a b o

def or₀Closed : URule → Prop → Prop → Prop → Prop
  | .or₀ _,a,_,o => ¬ a ∧ ¬ o
  | r,a,b,o => on₀ r a b o

def orOpen : URule → Prop → Prop → Prop → Prop
  | .or₀ _,a,_,o => (o ↔ a) ∧ a
  | .or₁ _,_,b,o => (o ↔ b) ∧ b
  | .or₂,a,b,o => (o ↔ a ∨ b) ∧ (a ∨ b)
  | .ctr,a,b,o => o ↔ a ∨ b

lemma assoc₀ (a b c m o : Prop) (h : m ↔ a ∨ b) (k : o ↔ m ∨ c) :
    ∃ k, (k ↔ b ∨ c) ∧ (o ↔ a ∨ k) := ⟨b ∨ c,Iff.rfl,by tauto⟩

lemma laws_o3a : (change or₁Closed con₀).Laws (· = .o3a) := by
  constructor <;> simp only [change,or₁Closed,on₀,con₀] <;>
    first | exact dead₀ | exact fun _ => flip₀ | exact assoc₀ | (intros; tauto)

lemma laws_o3b : (change or₀Closed con₀).Laws (· = .o3b) := by
  constructor <;> simp only [change,or₀Closed,on₀,con₀] <;>
    first | exact dead₀ | exact fun _ => flip₀ | exact assoc₀ | (intros; tauto)

lemma laws_o3cd : (change orOpen con₀).Laws (fun n => n = .o3c ∨ n = .o3d) := by
  constructor <;> simp only [change,orOpen,on₀,con₀] <;>
    first | exact dead₀ | exact fun _ => flip₀ | exact assoc₀ | (intros; tauto)

theorem o3a_needed : Needed FreePresents mixless s_o3a := by
  refine needed_single (k := .o3a) laws_o3a (n := 9)
    (a := un .or₂ [1] (wk [0,1] (.lit 5 false) (ax [1,1] [2] 0)))
    (b := un (.or₁ (.lit 5 false)) [1] (ax [1,1] [2] 0)) (by decide +kernel) rfl rfl ?_
  intro f
  have h : (change or₁Closed con₀).sem.eval
      (embed (un .or₂ [1] (wk [0,1] (.lit 5 false) (ax [1,1] [2] 0)))) (unS .or₂ [1] {[1,1],[2]} True) :=
    ⟨_,eval_wk.mpr (.inr rfl),True,by simp [change,or₁Closed,on₀,i₀,i₁],rfl⟩
  rw [f] at h
  obtain ⟨u,-,o,k,e⟩ := h
  have : ([1] : Addr) ∈ unS (.or₁ (.lit 5 false)) [1] u o := by rw [← e,mem_unS_self]; trivial
  rw [mem_unS_self] at this
  exact k.2 this

theorem o3b_needed : Needed FreePresents mixless s_o3b := by
  refine needed_single (k := .o3b) laws_o3b (n := 9)
    (a := un .or₂ [1] (wk [1,1] (.lit 5 false) (ax [0,1] [2] 0)))
    (b := un (.or₀ (.lit 5 false)) [1] (ax [0,1] [2] 0)) (by decide +kernel) rfl rfl ?_
  intro f
  have h : (change or₀Closed con₀).sem.eval
      (embed (un .or₂ [1] (wk [1,1] (.lit 5 false) (ax [0,1] [2] 0)))) (unS .or₂ [1] {[0,1],[2]} True) :=
    ⟨_,eval_wk.mpr (.inr rfl),True,by simp [change,or₀Closed,on₀,i₀,i₁],rfl⟩
  rw [f] at h
  obtain ⟨u,-,o,k,e⟩ := h
  have : ([1] : Addr) ∈ unS (.or₀ (.lit 5 false)) [1] u o := by rw [← e,mem_unS_self]; trivial
  rw [mem_unS_self] at this
  exact k.2 this

/-- One of the two rules that weaken a whole disjunction is needed. -/
theorem o3cd_needed (𝓝 : List Schema) (sub : 𝓝 ⊆ mixless) (a : s_o3c ∉ 𝓝) (b : s_o3d ∉ 𝓝) :
    ¬ FreePresents 𝓝 := by
  refine needed laws_o3cd (n := 9)
    (a := wk [3] (.disj (.lit 5 false) (.lit 6 false)) (ax [1] [2] 0))
    (b := un (.or₀ (.lit 6 false)) [3] (wk [0,3] (.lit 5 false) (ax [1] [2] 0)))
    (by decide +kernel) rfl rfl ?_ 𝓝 sub (by rintro _ (rfl | rfl) <;> assumption)
  intro f
  have h : (change orOpen con₀).sem.eval
      (embed (wk [3] (.disj (.lit 5 false) (.lit 6 false)) (ax [1] [2] 0))) ∅ :=
    eval_wk.mpr (.inl rfl)
  rw [f] at h
  obtain ⟨u,-,o,k,e⟩ := h
  have : ([3] : Addr) ∈ unS (.or₀ (.lit 6 false)) [3] u o := by
    rw [mem_unS_self]; exact k.1.mpr k.2
  rw [← e] at this
  exact this

/-! ## Marks on principal roots -/

/-- Two active inputs may leave the root inactive. -/
def lose (c : URule → Prop) : URule → Prop → Prop → Prop → Prop
  | r,a,b,o => on₀ r a b o ∨ c r ∧ a ∧ b ∧ ¬ o

def conLose (a b o : Prop) : Prop := (a ↔ b) ∧ (o → a)

lemma laws_un_or2 : (change (lose (· = .or₂)) con₀).Laws (· = .m2un_or2) := by
  constructor <;> simp only [change,lose,on₀,con₀] <;>
    first
      | exact dead₀ | exact fun _ => flip₀
      | (intro a b c m o h k; simp only [reduceCtorEq,false_and,or_false] at *; exact assoc₀ a b c m o h k)
      | (intros; tauto)
      | (intros; simp only [reduceCtorEq,false_and,or_false,true_and]; tauto)

lemma laws_un_ctr : (change (lose (· = .ctr)) con₀).Laws (· = .m2un_ctr) := by
  constructor <;> simp only [change,lose,on₀,con₀] <;>
    first
      | exact dead₀ | exact fun _ => flip₀
      | (intros; tauto)
      | (intros; simp only [reduceCtorEq,false_and,or_false,true_and]; tauto)
      | skip
  intro a b c m o h k
  simp only [true_and] at *
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases ho : o <;> by_cases hm : m <;>
    simp_all
  all_goals first
    | (refine ⟨False,?_⟩; simp; done)
    | (refine ⟨True,?_⟩; simp; done)

lemma laws_and : (change on₀ conLose).Laws (· = .m2and) := by
  constructor <;> simp only [change,on₀,conLose] <;>
    first | exact dead₀ | exact fun _ => flip₀ | exact assoc₀ | (intros; tauto)

def orPair : Weak.WPT := side (un .or₂ [1,0] (and [3] (ax [0,3] [0,1,0] 1) (ax [1,3] [1,1,0] 2)))
def ctrPair : Weak.WPT := side (un .ctr [1,0] (and [3] (ax [0,3] [2,1,0] 1) (ax [1,3] [3,1,0] 1)))
def andPair : Weak.WPT := side (and [1,0] (ax [3] [0,1,0] 1) (ax [4] [1,1,0] 2))

def l (n : ℕ) : Formula := .lit n false
def d (n : ℕ) : Formula := .lit n true

theorem m2un_or2_needed : Needed FreePresents mixless s_m2un_or2 := by
  refine needed_single (k := .m2un_or2) laws_un_or2 (n := 12) (a := orPair)
    (b := wk [0] (.conj (l 5) (.disj (d 1) (d 2))) (wk [3] (.conj (l 1) (l 2)) (ax [1] [2] 0)))
    (by decide +kernel) rfl rfl
    (ne_of (z := [3]) (side_state (by simp [change,con₀]) (.inl rfl)
      ⟨_,⟨_,_,.inr rfl,.inr rfl,True,by simp [change,con₀],rfl⟩,False,.inr ⟨rfl,?_⟩,rfl⟩
      ?_ ?_ (by decide) (by decide)) (fun _ h => eval_wk.mp (eval_wk.mp h)) (by decide) (by decide))
  all_goals simp [unS,andS,i₀,i₁]

theorem m2un_ctr_needed : Needed FreePresents mixless s_m2un_ctr := by
  refine needed_single (k := .m2un_ctr) laws_un_ctr (n := 12) (a := ctrPair)
    (b := wk [0] (.conj (l 5) (d 1)) (wk [3] (.conj (l 1) (l 1)) (ax [1] [2] 0)))
    (by decide +kernel) rfl rfl
    (ne_of (z := [3]) (side_state (by simp [change,con₀]) (.inl rfl)
      ⟨_,⟨_,_,.inr rfl,.inr rfl,True,by simp [change,con₀],rfl⟩,False,.inr ⟨rfl,?_⟩,rfl⟩
      ?_ ?_ (by decide) (by decide)) (fun _ h => eval_wk.mp (eval_wk.mp h)) (by decide) (by decide))
  all_goals simp [unS,andS,i₀,i₁]

theorem m2and_needed : Needed FreePresents mixless s_m2and := by
  refine needed_single (k := .m2and) laws_and (n := 12) (a := andPair)
    (b := wk [0] (.conj (l 5) (.conj (d 1) (d 2))) (wk [3] (l 1) (wk [4] (l 2) (ax [1] [2] 0))))
    (by decide +kernel) rfl rfl
    (ne_of (z := [3]) (side_state (by simp [change,conLose]) (.inl rfl)
      ⟨_,_,.inr rfl,.inr rfl,False,by simp [change,conLose],rfl⟩
      ?_ ?_ (by decide) (by decide)) (fun _ h => eval_wk.mp (eval_wk.mp (eval_wk.mp h)))
      (by decide) (by decide))
  all_goals simp [andS]

/-! ## The other end of an axiom -/

/-- The positive end of an axiom may be inactive alone. -/
def half : Act where
  leaf x y s := leaf₀ x y s ∨ s = {x}
  on := on₀
  con := con₀
  sub h := by
    rcases h with h | rfl
    · exact sub₀ h
    · simp
  move τ h := by
    rcases h with h | rfl
    · exact .inl (move₀ τ h)
    · refine .inr ?_
      ext z; simp [Equiv.symm_apply_eq]

lemma laws_flip : half.Laws (· = .flip) := by
  constructor <;> simp only [half,on₀,con₀] <;>
    first | exact assoc₀ | (intros; tauto) | skip
  · intro x y s
    constructor
    · rintro ⟨h | rfl,k⟩
      · exact (dead₀ x y s).mp ⟨h,k⟩
      · simp at k
    · rintro rfl; exact ⟨.inl (.inl rfl),id⟩

theorem flip_needed : Needed FreePresents mixless s_flip := by
  refine needed_single (k := .flip) laws_flip (n := 12) (a := side (ax [3] [1,0] 1))
    (b := wk [0] (.conj (l 5) (d 1)) (wk [3] (l 1) (ax [1] [2] 0)))
    (by decide +kernel) rfl rfl ?_
  intro f
  obtain ⟨u,h,m⟩ := side_state (M := half) (Q := ax [3] [1,0] 1) (z := [3]) (s := {[3]})
    (by simp [half,con₀]) (.inl (.inl rfl)) (.inr rfl) (by simp) rfl (by decide) (by decide)
  rw [f] at h
  exact absurd (half.sub (eval_wk.mp (eval_wk.mp h)) m) (by simp)

/-! ## Marks beside a dead conjunct -/

def conR (a b o : Prop) : Prop := (a → b) ∧ (o ↔ b)
def conL (a b o : Prop) : Prop := (b → a) ∧ (o ↔ a)

lemma laws_right : (change on₀ conR).Laws (fun n => n = .m1R ∨ n = .m6R) := by
  constructor <;> simp only [change,on₀,conR] <;>
    first | exact dead₀ | exact fun _ => flip₀ | exact assoc₀ | (intros; tauto) | (intros; simp_all)

lemma laws_left : (change on₀ conL).Laws (fun n => n = .m1L ∨ n = .m6L) := by
  constructor <;> simp only [change,on₀,conL] <;>
    first | exact dead₀ | exact fun _ => flip₀ | exact assoc₀ | (intros; tauto) | (intros; simp_all)

/-- One of the two rules that mark a right premise is needed. -/
theorem right_needed (𝓝 : List Schema) (sub : 𝓝 ⊆ mixless) (a : s_m1R ∉ 𝓝) (b : s_m6R ∉ 𝓝) :
    ¬ FreePresents 𝓝 := by
  refine needed laws_right (n := 12) (a := side (ax [3] [1,0] 1))
    (b := wk [0] (.conj (l 5) (d 1)) (wk [3] (l 1) (ax [1] [2] 0)))
    (by decide +kernel) rfl rfl ?_ 𝓝 sub (by rintro _ (rfl | rfl) <;> assumption)
  refine ne_of (z := [3]) ⟨_,⟨∅,{[3],[1,0]},eval_wk.mpr (.inl rfl),.inr rfl,True,?_,rfl⟩,?_⟩
    (fun _ h => eval_wk.mp (eval_wk.mp h)) (by decide) (by decide)
  · simp [change,conR]
  · simp [andS]

/-- One of the two rules that mark a left premise is needed. -/
theorem left_needed (𝓝 : List Schema) (sub : 𝓝 ⊆ mixless) (a : s_m1L ∉ 𝓝) (b : s_m6L ∉ 𝓝) :
    ¬ FreePresents 𝓝 := by
  refine needed laws_left (n := 12)
    (a := and [0] (ax [3] [0,0] 1) (wk [1,0] (l 5) (ax [1] [2] 0)))
    (b := wk [0] (.conj (d 1) (l 5)) (wk [3] (l 1) (ax [1] [2] 0)))
    (by decide +kernel) rfl rfl ?_ 𝓝 sub (by rintro _ (rfl | rfl) <;> assumption)
  refine ne_of (z := [3]) ⟨_,⟨{[3],[0,0]},∅,.inr rfl,eval_wk.mpr (.inl rfl),True,?_,rfl⟩,?_⟩
    (fun _ h => eval_wk.mp (eval_wk.mp h)) (by decide) (by decide)
  · simp [change,conL]
  · simp [andS]

end

end Act
end PWS.LKStar.Syn.Need
