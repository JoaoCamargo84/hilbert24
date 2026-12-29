import ProofsWithoutSyntax.LKStarG13UnitDown

/-! # G13 A1 and A2: schemes with units on sequents without constants

`restrict S` is the scheme `S` without constants, or nothing when a constant occurs in a frame or in
an explicit occurrence of a used hole. The applications of `S` between lifts are the applications of
`restrict S` (`step_down`, `step_up`). So a family that presents equality with ⊤ and ⊥ restricts to a
family that presents equality without them, with and without Mix (`presents_down`, `free_down`).
The restriction keeps the four conditions on a scheme. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.G13.Down

open PWS.LKStar.Units PWS.LKStar.Units.Structural
open PWS.LKStar.Units.UnitFree (formula)
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)
open PWS.LKStar.Units.Structural.FromFree (seq rule formula_inj weak weak_proves weak_mixes)
open PWS.LKStar.Units.Structural.Weak.Marked hiding Frame
open PWS.LKStar.Units.Structural.Syn (ATm FTm RTm Clause Cond Frame HoleSeq Schema Val Edge
  Presents FreePresents FreeVertex subst)

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [pol : Policy]

/-! ## Terms and frames without constants -/

def dnA (a : ATm) : LKStar.Syn.ATm := ⟨a.digits,a.var⟩

def dnT : FTm → Option LKStar.Syn.FTm
  | .var i => some (.var i)
  | .top | .bot => none
  | .lit n β => some (.lit n β)
  | .conj A B => (dnT A).bind fun A => (dnT B).map (.conj A)
  | .disj A B => (dnT A).bind fun A => (dnT B).map (.disj A)

def dnR : RTm → Option LKStar.Syn.RTm
  | .or₀ B => (dnT B).map .or₀
  | .or₁ A => (dnT A).map .or₁
  | .or₂ => some .or₂
  | .ctr => some .ctr

def dnC : Clause → LKStar.Syn.Clause
  | .cone s t => .cone (dnA s) (dnA t)
  | .point s t => .point (dnA s) (dnA t)

def dnK : Cond → LKStar.Syn.Cond
  | .ne s t => .ne (dnA s) (dnA t)
  | .above s t => .above (dnA s) (dnA t)

def dnF : Frame → Option LKStar.Syn.Frame
  | .hole i σ => some (.hole i (σ.map dnC))
  | .one _ => none
  | .ax a b n => some (.ax (dnA a) (dnA b) n)
  | .star => some .star
  | .un r a t => (dnR r).bind fun r => (dnF t).map (.un r (dnA a))
  | .and a t u => (dnF t).bind fun t => (dnF u).map (.and (dnA a) t)
  | .mix t u => (dnF t).bind fun t => (dnF u).map (.mix t)
  | .wk a A t => (dnT A).bind fun A => (dnF t).map (.wk (dnA a) A)
  | .mark a t => (dnF t).map (.mark (dnA a))

def dnE (e : ATm × FTm) : Option (LKStar.Syn.ATm × LKStar.Syn.FTm) := (dnT e.2).map (dnA e.1,·)

def dnH (H : HoleSeq) : LKStar.Syn.HoleSeq := ⟨H.explicit.filterMap dnE,H.ctx⟩

/-- No constant occurs in an explicit occurrence of a used hole. -/
def Free (S : Schema) : Prop := ∀ i ∈ S.lhs.uses, ∀ e ∈ (S.holes i).explicit, (dnT e.2).isSome

/-- The scheme on sequents without constants. -/
def restrict (S : Schema) : Option LKStar.Syn.Schema :=
  if Free S then (dnF S.lhs).bind fun l => (dnF S.rhs).map fun r =>
    ⟨l,r,S.conds.map dnK,fun i => dnH (S.holes i)⟩ else none

lemma restrict_eq {S : Schema} {T : LKStar.Syn.Schema} (h : restrict S = some T) :
    Free S ∧ dnF S.lhs = some T.lhs ∧ dnF S.rhs = some T.rhs ∧ T.conds = S.conds.map dnK ∧
      T.holes = fun i => dnH (S.holes i) := by
  unfold restrict at h
  split_ifs at h with f
  obtain ⟨l,a,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r,b,rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨f,a,b,rfl,rfl⟩

lemma restrict_of {S : Schema} {l r : LKStar.Syn.Frame} (f : Free S) (a : dnF S.lhs = some l)
    (b : dnF S.rhs = some r) :
    restrict S = some ⟨l,r,S.conds.map dnK,fun i => dnH (S.holes i)⟩ := by
  unfold restrict; rw [ite_eq_left f,a,b]; rfl

/-! ## Holes -/

variable {F G : Frame} {L R : LKStar.Syn.Frame} {S : Schema} {T : LKStar.Syn.Schema}

lemma dn_holes : ∀ {F : Frame} {L : LKStar.Syn.Frame}, dnF F = some L →
    L.holes = F.holes.map fun h => (h.1,h.2.map dnC)
  | .hole i σ, L, h => by cases h; rfl
  | .one _, L, h => by cases h
  | .ax .., L, h => by cases h; rfl
  | .star, L, h => by cases h; rfl
  | .un r a t, L, h => by
    obtain ⟨r',-,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t',k,rfl⟩ := Option.map_eq_some_iff.mp h
    have e := dn_holes k
    exact e
  | .wk a A t, L, h => by
    obtain ⟨r',-,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t',k,rfl⟩ := Option.map_eq_some_iff.mp h
    have e := dn_holes k
    exact e
  | .mark a t, L, h => by
    obtain ⟨t',k,rfl⟩ := Option.map_eq_some_iff.mp h
    have e := dn_holes k
    exact e
  | .and a t u, L, h => by
    obtain ⟨t',j,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u',k,rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [LKStar.Syn.Frame.holes,Frame.holes,List.map_append,dn_holes j,dn_holes k]
  | .mix t u, L, h => by
    obtain ⟨t',j,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u',k,rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [LKStar.Syn.Frame.holes,Frame.holes,List.map_append,dn_holes j,dn_holes k]

lemma dn_uses (h : dnF F = some L) : L.uses = F.uses := by
  simp only [LKStar.Syn.Frame.uses,Frame.uses,dn_holes h,List.map_map,Function.comp_def]

lemma dn_size : ∀ {F : Frame} {L : LKStar.Syn.Frame}, dnF F = some L → L.size = F.size
  | .hole i σ, L, h => by cases h; rfl
  | .one _, L, h => by cases h
  | .ax .., L, h => by cases h; rfl
  | .star, L, h => by cases h; rfl
  | .un r a t, L, h => by
    obtain ⟨r',-,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t',k,rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [LKStar.Syn.Frame.size,Frame.size,dn_size k]
  | .wk a A t, L, h => by
    obtain ⟨r',-,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t',k,rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [LKStar.Syn.Frame.size,Frame.size,dn_size k]
  | .mark a t, L, h => by
    obtain ⟨t',k,rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [LKStar.Syn.Frame.size,Frame.size,dn_size k]
  | .and a t u, L, h => by
    obtain ⟨t',j,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u',k,rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [LKStar.Syn.Frame.size,Frame.size,dn_size j,dn_size k]
  | .mix t u, L, h => by
    obtain ⟨t',j,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u',k,rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [LKStar.Syn.Frame.size,Frame.size,dn_size j,dn_size k]

lemma dn_starFree : ∀ {F : Frame} {L : LKStar.Syn.Frame}, dnF F = some L →
    (L.StarFree ↔ F.StarFree)
  | .hole i σ, L, h => by cases h; rfl
  | .one _, L, h => by cases h
  | .ax .., L, h => by cases h; rfl
  | .star, L, h => by cases h; rfl
  | .un r a t, L, h => by
    obtain ⟨r',-,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t',k,rfl⟩ := Option.map_eq_some_iff.mp h
    have e := dn_starFree k
    exact e
  | .wk a A t, L, h => by
    obtain ⟨r',-,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t',k,rfl⟩ := Option.map_eq_some_iff.mp h
    have e := dn_starFree k
    exact e
  | .mark a t, L, h => by
    obtain ⟨t',k,rfl⟩ := Option.map_eq_some_iff.mp h
    have e := dn_starFree k
    exact e
  | .and a t u, L, h => by
    obtain ⟨t',j,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u',k,rfl⟩ := Option.map_eq_some_iff.mp h
    exact and_congr (dn_starFree j) (dn_starFree k)
  | .mix t u, L, h => by
    obtain ⟨t',j,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u',k,rfl⟩ := Option.map_eq_some_iff.mp h
    exact and_congr (dn_starFree j) (dn_starFree k)

/-! ## The conditions on schemes -/

theorem restrict_linear (h : restrict S = some T) (l : S.Linear) : T.Linear := by
  obtain ⟨-,a,b,-,-⟩ := restrict_eq h
  obtain ⟨⟨n,i,s,t⟩,m,u⟩ := l
  refine ⟨⟨by rwa [dn_uses a],?_,by rwa [dn_uses a,dn_uses b],?_⟩,by rwa [dn_uses b],
    by rwa [dn_uses a,dn_uses b]⟩
  · intro g m
    rw [dn_holes a] at m
    obtain ⟨g,k,rfl⟩ := List.mem_map.mp m
    simp [i g k]
  · intro g m c d
    rw [dn_holes b] at m
    obtain ⟨g,k,rfl⟩ := List.mem_map.mp m
    obtain ⟨c,w,rfl⟩ := List.mem_map.mp d
    obtain ⟨u,v,rfl⟩ := t g k c w
    exact ⟨_,_,rfl⟩

theorem restrict_starFree (h : restrict S = some T) (l : S.StarFree) : T.StarFree := by
  obtain ⟨-,a,b,-,-⟩ := restrict_eq h
  exact ⟨(dn_starFree a).mpr l.1,(dn_starFree b).mpr l.2⟩

theorem restrict_bounded {s : ℕ} (h : restrict S = some T) (l : S.Bounded s) : T.Bounded s := by
  obtain ⟨-,a,b,-,e⟩ := restrict_eq h
  refine ⟨by rw [dn_size a]; exact l.1,by rw [dn_size b]; exact l.2.1,fun i => ?_⟩
  rw [e]
  exact (List.length_filterMap_le _ _).trans (l.2.2 i)

/-! ## Values -/

/-- The value of the variables in the calculus with units. -/
def upV (V : LKStar.Syn.Val) : Val := ⟨V.addr,fun i => formula (V.form i),V.name⟩

/-- The value without constants, where there is one. -/
def dnV (V : Val) : LKStar.Syn.Val :=
  ⟨V.addr,fun i => if h : ∃ A, V.form i = formula A then h.choose else .lit 0 false,V.name⟩

lemma subst_map {V : Val} {V' : LKStar.Syn.Val} (e : V'.addr = V.addr) (σ : List Clause) (z : Addr) :
    LKStar.Syn.subst V' (σ.map dnC) z = subst V σ z := by
  have a (s : ATm) : (dnA s).at V' = s.at V := by simp [dnA,LKStar.Syn.ATm.at,ATm.at,e]
  induction σ with
  | nil => rfl
  | cons c l i => cases c <;> simp only [List.map_cons,dnC,LKStar.Syn.subst,subst,a,i]

lemma addr_up (V : LKStar.Syn.Val) (a : ATm) : (dnA a).at V = a.at (upV V) := rfl
lemma addr_dn (V : Val) (a : ATm) : (dnA a).at (dnV V) = a.at V := rfl

lemma up_term {V : LKStar.Syn.Val} : ∀ {A : FTm} {B : LKStar.Syn.FTm}, dnT A = some B →
    A.at (upV V) = formula (B.at V)
  | .var i, B, h => by cases h; rfl
  | .top, B, h => by cases h
  | .bot, B, h => by cases h
  | .lit n β, B, h => by cases h; rfl
  | .conj A A', B, h => by
    obtain ⟨C,a,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨D,b,rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [FTm.at,LKStar.Syn.FTm.at,formula,up_term a,up_term b]
  | .disj A A', B, h => by
    obtain ⟨C,a,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨D,b,rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [FTm.at,LKStar.Syn.FTm.at,formula,up_term a,up_term b]

lemma dn_term {V : Val} : ∀ {A : FTm} {B : LKStar.Formula}, A.at V = formula B →
    ∃ C, dnT A = some C ∧ C.at (dnV V) = B
  | .var i, B, h => by
    refine ⟨.var i,rfl,?_⟩
    have e : ∃ A, V.form i = formula A := ⟨B,h⟩
    have c := e.choose_spec
    simp only [LKStar.Syn.FTm.at,dnV,dite_eq_left e]
    exact formula_inj (c.symm.trans h)
  | .top, B, h => (top_ne B h.symm).elim
  | .bot, B, h => (bot_ne B h.symm).elim
  | .lit n β, B, h => by
    refine ⟨.lit n β,rfl,?_⟩
    cases B <;> simp only [FTm.at,formula,Formula.lit.injEq,reduceCtorEq] at h
    obtain ⟨rfl,rfl⟩ := h; rfl
  | .conj A A', B, h => by
    cases B <;> simp only [FTm.at,formula,Formula.conj.injEq,reduceCtorEq] at h
    obtain ⟨C,a,rfl⟩ := dn_term h.1
    obtain ⟨D,b,rfl⟩ := dn_term h.2
    exact ⟨.conj C D,by simp [dnT,a,b],rfl⟩
  | .disj A A', B, h => by
    cases B <;> simp only [FTm.at,formula,Formula.disj.injEq,reduceCtorEq] at h
    obtain ⟨C,a,rfl⟩ := dn_term h.1
    obtain ⟨D,b,rfl⟩ := dn_term h.2
    exact ⟨.disj C D,by simp [dnT,a,b],rfl⟩

lemma up_rule {V : LKStar.Syn.Val} {r : RTm} {r' : LKStar.Syn.RTm} (h : dnR r = some r') :
    r.at (upV V) = rule (r'.at V) := by
  cases r <;> simp only [dnR,Option.map_eq_some_iff,Option.some.injEq] at h
  · obtain ⟨B,h,rfl⟩ := h; simp only [RTm.at,LKStar.Syn.RTm.at,rule,up_term h]
  · obtain ⟨B,h,rfl⟩ := h; simp only [RTm.at,LKStar.Syn.RTm.at,rule,up_term h]
  · subst h; rfl
  · subst h; rfl

lemma dn_rule {V : Val} {r : RTm} {s : LKStar.Perm.URule} (h : r.at V = rule s) :
    ∃ r', dnR r = some r' ∧ r'.at (dnV V) = s := by
  cases r <;> cases s <;> simp only [RTm.at,rule,Perm.URule.or₀.injEq,Perm.URule.or₁.injEq,
    reduceCtorEq] at h
  · obtain ⟨C,a,rfl⟩ := dn_term h; exact ⟨.or₀ C,by simp [dnR,a],rfl⟩
  · obtain ⟨C,a,rfl⟩ := dn_term h; exact ⟨.or₁ C,by simp [dnR,a],rfl⟩
  · exact ⟨.or₂,rfl,rfl⟩
  · exact ⟨.ctr,rfl,rfl⟩

/-! ## Filled frames -/

theorem up_fill {V : LKStar.Syn.Val} {θ : ℕ → LKStar.Weak.Marked.MPT} : ∀ {F : Frame}
    {L : LKStar.Syn.Frame}, dnF F = some L →
    F.fill (upV V) (fun i => lift (θ i)) = lift (L.fill V θ)
  | .hole i [], L, h => by cases h; rfl
  | .hole i (c :: l), L, h => by
    cases h
    simp only [Syn.Frame.fill,List.map_cons,LKStar.Syn.Frame.fill,lift_readdress]
    congr 1
    funext z
    exact (subst_map (V := upV V) (V' := V) rfl (c :: l) z).symm
  | .one _, L, h => by cases h
  | .ax .., L, h => by cases h; rfl
  | .star, L, h => by cases h; rfl
  | .un r a t, L, h => by
    obtain ⟨r',j,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t',k,rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Syn.Frame.fill,LKStar.Syn.Frame.fill,lift,up_rule j,up_fill k,addr_up]
  | .wk a A t, L, h => by
    obtain ⟨r',j,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t',k,rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Syn.Frame.fill,LKStar.Syn.Frame.fill,lift,up_term j,up_fill k,addr_up]
  | .mark a t, L, h => by
    obtain ⟨t',k,rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Syn.Frame.fill,LKStar.Syn.Frame.fill,lift,up_fill k,addr_up]
  | .and a t u, L, h => by
    obtain ⟨t',j,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u',k,rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Syn.Frame.fill,LKStar.Syn.Frame.fill,lift,up_fill j,up_fill k,addr_up]
  | .mix t u, L, h => by
    obtain ⟨t',j,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u',k,rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Syn.Frame.fill,LKStar.Syn.Frame.fill,lift,up_fill j,up_fill k]

/-- A filled frame without constants has a frame without constants, and so do the used holes. -/
theorem dn_fill {V : Val} {φ : ℕ → MPT} : ∀ {F : Frame} {p : LKStar.Weak.Marked.MPT},
    lift p = F.fill V φ → ∃ L, dnF F = some L ∧ (∀ i ∈ F.uses, ∃ q, φ i = lift q) ∧
      ∀ θ : ℕ → LKStar.Weak.Marked.MPT, (∀ i ∈ F.uses, φ i = lift (θ i)) → p = L.fill (dnV V) θ
  | .hole i [], p, h => ⟨.hole i [],rfl,fun j m => by
      obtain rfl : j = i := by simpa [Frame.uses,Frame.holes] using m
      exact ⟨p,h.symm⟩,fun θ k => by
      exact lift_inj (h.trans (k i (by simp [Frame.uses,Frame.holes])))⟩
  | .hole i (c :: l), p, h => by
    obtain ⟨q,e,rfl⟩ := readdress_back h
    refine ⟨_,rfl,fun j m => ?_,fun θ k => ?_⟩
    · obtain rfl : j = i := by simpa [Frame.uses,Frame.holes] using m
      exact ⟨q,e⟩
    · have a : q = θ i := lift_inj (e.symm.trans (k i (by simp [Frame.uses,Frame.holes])))
      subst a
      simp only [List.map_cons,LKStar.Syn.Frame.fill]
      congr 1
      funext z
      exact (subst_map (V := V) (V' := dnV V) rfl (c :: l) z).symm
  | .one _, p, h => by cases p <;> simp [lift,Syn.Frame.fill] at h
  | .ax a b n, p, h => by
    cases p <;> simp only [lift,Syn.Frame.fill,MPT.ax.injEq,reduceCtorEq] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    exact ⟨_,rfl,fun _ m => (nomatch m),fun _ _ => rfl⟩
  | .star, p, h => by
    cases p <;> simp only [lift,Syn.Frame.fill,reduceCtorEq] at h
    exact ⟨_,rfl,fun _ m => (nomatch m),fun _ _ => rfl⟩
  | .un r a t, p, h => by
    cases p <;> simp only [lift,Syn.Frame.fill,MPT.un.injEq,reduceCtorEq] at h
    obtain ⟨hr,rfl,h⟩ := h
    obtain ⟨r',e,rfl⟩ := dn_rule hr.symm
    obtain ⟨L,k,u,f⟩ := dn_fill h
    exact ⟨.un r' (dnA a) L,by simp [dnF,e,k],u,fun θ g => by
      rw [f θ g]; rfl⟩
  | .wk a A t, p, h => by
    cases p <;> simp only [lift,Syn.Frame.fill,MPT.wk.injEq,reduceCtorEq] at h
    obtain ⟨rfl,hA,h⟩ := h
    obtain ⟨A',e,rfl⟩ := dn_term hA.symm
    obtain ⟨L,k,u,f⟩ := dn_fill h
    exact ⟨.wk (dnA a) A' L,by simp [dnF,e,k],u,fun θ g => by rw [f θ g]; rfl⟩
  | .mark a t, p, h => by
    cases p <;> simp only [lift,Syn.Frame.fill,MPT.mark.injEq,reduceCtorEq] at h
    obtain ⟨rfl,h⟩ := h
    obtain ⟨L,k,u,f⟩ := dn_fill h
    exact ⟨.mark (dnA a) L,by simp [dnF,k],u,fun θ g => by rw [f θ g]; rfl⟩
  | .and a t u, p, h => by
    cases p <;> simp only [lift,Syn.Frame.fill,MPT.and.injEq,reduceCtorEq] at h
    obtain ⟨rfl,h,h'⟩ := h
    obtain ⟨L,k,v,f⟩ := dn_fill h
    obtain ⟨L',k',v',f'⟩ := dn_fill h'
    refine ⟨.and (dnA a) L L',by simp [dnF,k,k'],fun i m => ?_,fun θ g => ?_⟩
    · exact (Frame.uses_append.mp m).elim (v i) (v' i)
    · rw [f θ fun i m => g i (Frame.uses_append.mpr (.inl m)),
        f' θ fun i m => g i (Frame.uses_append.mpr (.inr m))]
      rfl
  | .mix t u, p, h => by
    cases p <;> simp only [lift,Syn.Frame.fill,MPT.mix.injEq,reduceCtorEq] at h
    obtain ⟨L,k,v,f⟩ := dn_fill h.1
    obtain ⟨L',k',v',f'⟩ := dn_fill h.2
    refine ⟨.mix L L',by simp [dnF,k,k'],fun i m => ?_,fun θ g => ?_⟩
    · exact (Frame.uses_append.mp m).elim (v i) (v' i)
    · rw [f θ fun i m => g i (Frame.uses_append.mpr (.inl m)),
        f' θ fun i m => g i (Frame.uses_append.mpr (.inr m))]
      rfl

/-! ## Applications -/

lemma cond_iff {V : Val} {V' : LKStar.Syn.Val} (e : V'.addr = V.addr) (c : Cond) :
    (dnK c).Holds V' ↔ c.Holds V := by
  have a (s : ATm) : (dnA s).at V' = s.at V := by simp [dnA,LKStar.Syn.ATm.at,ATm.at,e]
  cases c <;> simp only [dnK,LKStar.Syn.Cond.Holds,Cond.Holds,a]

/-- An application of the restriction is an application of the scheme. -/
theorem step_up {p q : LKStar.Weak.Marked.MPT} (h : restrict S = some T) (m : T.Step p q) :
    S.Step (lift p) (lift q) := by
  obtain ⟨free,a,b,cc,hh⟩ := restrict_eq h
  obtain ⟨C,l,r,⟨V,θ,⟨u,f⟩,rfl,rfl,ga,gb,e⟩,rfl,rfl⟩ := m
  refine ⟨context C,_,_,⟨upV V,fun i => lift (θ i),⟨?_,?_⟩,(up_fill a).symm,(up_fill b).symm,
    lift_good.mpr ga,lift_good.mpr gb,by rw [lift_concl,lift_concl,e]⟩,lift_plug _ _,lift_plug _ _⟩
  · intro c m
    exact (cond_iff (V := upV V) (V' := V) rfl c).mp (u _ (by rw [cc]; exact List.mem_map_of_mem m))
  · intro i m
    have k := f i (by rwa [dn_uses a])
    rw [hh] at k
    refine ⟨fun e n => ?_,fun c z n => ?_⟩
    · obtain ⟨A,hA⟩ := Option.isSome_iff_exists.mp (free i m e n)
      have w := k.1 (dnA e.1,A) (List.mem_filterMap.mpr ⟨e,n,by simp [dnE,hA]⟩)
      rw [lift_concl]
      change ((θ i).concl (e.1.at (upV V))).map formula = _
      rw [up_term hA]
      exact congrArg (Option.map formula) w
    · rw [lift_concl] at n
      obtain ⟨e',n',rfl⟩ := k.2 c z (seq_live.mp n)
      obtain ⟨e,n₁,o⟩ := List.mem_filterMap.mp n'
      obtain ⟨A,hA,rfl⟩ := Option.map_eq_some_iff.mp o
      exact ⟨e,n₁,rfl⟩

/-- An application of the scheme between lifts is an application of its restriction. -/
theorem step_down {p q : LKStar.Weak.Marked.MPT} (h : S.Step (lift p) (lift q))
    (u : S.rhs.uses ⊆ S.lhs.uses) : ∃ T, restrict S = some T ∧ T.Step p q := by
  obtain ⟨C,l,r,⟨V,φ,⟨u₁,f⟩,rfl,rfl,ga,gb,e⟩,a,b⟩ := h
  obtain ⟨D,l,rfl,el,rfl⟩ := plug_back a
  obtain ⟨D',r,eD,er,rfl⟩ := plug_back b
  obtain rfl := context_inj eD
  obtain ⟨L,hL,k,fL⟩ := dn_fill el.symm
  obtain ⟨R,hR,-,fR⟩ := dn_fill er.symm
  let θ : ℕ → LKStar.Weak.Marked.MPT := fun i =>
    if m : i ∈ S.lhs.uses then (k i m).choose else .star
  have hθ : ∀ i ∈ S.lhs.uses, φ i = lift (θ i) := by
    intro i m
    simp only [θ,dite_eq_left m]
    exact (k i m).choose_spec
  have free : Free S := by
    intro i m e n
    have w := (f i m).1 e n
    rw [hθ i m,lift_concl] at w
    obtain ⟨A,-,o⟩ := Option.map_eq_some_iff.mp w
    obtain ⟨B,hB,-⟩ := dn_term o.symm
    rw [hB]; rfl
  refine ⟨_,restrict_of free hL hR,D,l,r,⟨dnV V,θ,⟨?_,?_⟩,fL θ hθ,fR θ fun i m => hθ i (u m),
    ?_,?_,?_⟩,rfl,rfl⟩
  · intro c m
    obtain ⟨c,m₁,rfl⟩ := List.mem_map.mp m
    exact (cond_iff (V := V) (V' := dnV V) rfl c).mpr (u₁ c m₁)
  · intro i m'
    have m : i ∈ S.lhs.uses := by rwa [← dn_uses hL]
    have g := f i m
    rw [hθ i m,lift_concl] at g
    refine ⟨fun e n => ?_,fun c z n => ?_⟩
    · obtain ⟨e,n₁,o⟩ := List.mem_filterMap.mp n
      obtain ⟨A,hA,rfl⟩ := Option.map_eq_some_iff.mp o
      obtain ⟨B,hB,o⟩ := Option.map_eq_some_iff.mp (g.1 e n₁)
      obtain ⟨A',hA',rfl⟩ := dn_term o.symm
      rw [hA] at hA'; cases hA'
      exact hB
    · obtain ⟨e,n₁,rfl⟩ := g.2 c z (seq_live.mpr n)
      obtain ⟨A,hA⟩ := Option.isSome_iff_exists.mp (free i m e n₁)
      exact ⟨(dnA e.1,A),List.mem_filterMap.mpr ⟨e,n₁,by simp [dnE,hA]⟩,rfl⟩
  · exact lift_good.mp (el ▸ ga)
  · exact lift_good.mp (er ▸ gb)
  · exact seq_inj (by rw [← lift_concl,← lift_concl,← el,← er]; exact e)

theorem restrict_sound (h : restrict S = some T) (s : S.Sound) : T.Sound := by
  intro p q m
  have g := m
  obtain ⟨V,θ,-,-,-,a,b,-⟩ := g
  exact lift_iso.mp (s.context (step_up h ⟨.hole,p,q,m,rfl,rfl⟩) (lift_good.mpr a)
    (lift_good.mpr b))

/-! ## Rotations -/

variable {p : LKStar.Weak.Marked.MPT} {x : Addr}

lemma un_back {s : Perm.URule} {t : MPT} (h : .un s x t = lift p) :
    ∃ s' q, s = rule s' ∧ t = lift q ∧ p = .un s' x q := by
  cases p <;> simp only [lift,MPT.un.injEq,reduceCtorEq] at h
  obtain ⟨rfl,rfl,rfl⟩ := h; exact ⟨_,_,rfl,rfl,rfl⟩
lemma and_back {t u : MPT} (h : .and x t u = lift p) :
    ∃ a b, t = lift a ∧ u = lift b ∧ p = .and x a b := by
  cases p <;> simp only [lift,MPT.and.injEq,reduceCtorEq] at h
  obtain ⟨rfl,rfl,rfl⟩ := h; exact ⟨_,_,rfl,rfl,rfl⟩
lemma mix_back {t u : MPT} (h : .mix t u = lift p) :
    ∃ a b, t = lift a ∧ u = lift b ∧ p = .mix a b := by
  cases p <;> simp only [lift,MPT.mix.injEq,reduceCtorEq] at h
  obtain ⟨rfl,rfl⟩ := h; exact ⟨_,_,rfl,rfl,rfl⟩
lemma ctr_back {t : MPT} (h : .un .ctr x t = lift p) : ∃ q, t = lift q ∧ p = .un .ctr x q := by
  obtain ⟨s,q,e,a,b⟩ := un_back h
  obtain rfl := rule_inj (r := .ctr) e
  exact ⟨q,a,b⟩
lemma live_back {z : Addr} (h : (lift p).concl z ≠ none) : p.concl z ≠ none := by
  rwa [lift_concl,seq_live] at h

/-- A rotation of a lift is a rotation without constants. -/
theorem rotation_back {l r : MPT} (h : Rotation l r) (e : l = lift p) :
    ∃ q, r = lift q ∧ LKStar.Weak.Marked.Rotation p q := by
  cases h with
  | uu i g =>
    obtain ⟨_,_,rfl,a,rfl⟩ := un_back e
    obtain ⟨_,_,rfl,rfl,rfl⟩ := un_back a
    exact ⟨_,rfl,.uu i (lift_good.mp g)⟩
  | mixL g =>
    obtain ⟨_,_,a,rfl,rfl⟩ := mix_back e
    obtain ⟨_,_,rfl,rfl,rfl⟩ := un_back a
    exact ⟨_,rfl,.mixL (lift_good.mp g)⟩
  | mixR g =>
    obtain ⟨_,_,rfl,a,rfl⟩ := mix_back e
    obtain ⟨_,_,rfl,rfl,rfl⟩ := un_back a
    exact ⟨_,rfl,.mixR (lift_good.mp g)⟩
  | andL i g =>
    obtain ⟨_,_,a,rfl,rfl⟩ := and_back e
    obtain ⟨_,_,rfl,rfl,rfl⟩ := un_back a
    exact ⟨_,rfl,.andL i (lift_good.mp g)⟩
  | andR i g =>
    obtain ⟨_,_,rfl,a,rfl⟩ := and_back e
    obtain ⟨_,_,rfl,rfl,rfl⟩ := un_back a
    exact ⟨_,rfl,.andR i (lift_good.mp g)⟩
  | aa00 i c g =>
    obtain ⟨_,_,a,rfl,rfl⟩ := and_back e
    obtain ⟨_,_,rfl,rfl,rfl⟩ := and_back a
    exact ⟨_,rfl,.aa00 i (live_back c) (lift_good.mp g)⟩
  | aa01 i c g =>
    obtain ⟨_,_,a,rfl,rfl⟩ := and_back e
    obtain ⟨_,_,rfl,rfl,rfl⟩ := and_back a
    exact ⟨_,rfl,.aa01 i (live_back c) (lift_good.mp g)⟩
  | aa10 i c g =>
    obtain ⟨_,_,rfl,a,rfl⟩ := and_back e
    obtain ⟨_,_,rfl,rfl,rfl⟩ := and_back a
    exact ⟨_,rfl,.aa10 i (live_back c) (lift_good.mp g)⟩
  | aa11 i c g =>
    obtain ⟨_,_,rfl,a,rfl⟩ := and_back e
    obtain ⟨_,_,rfl,rfl,rfl⟩ := and_back a
    exact ⟨_,rfl,.aa11 i (live_back c) (lift_good.mp g)⟩
  | ma00 g =>
    obtain ⟨_,_,a,rfl,rfl⟩ := mix_back e
    obtain ⟨_,_,rfl,rfl,rfl⟩ := and_back a
    exact ⟨_,rfl,.ma00 (lift_good.mp g)⟩
  | ma01 g =>
    obtain ⟨_,_,a,rfl,rfl⟩ := mix_back e
    obtain ⟨_,_,rfl,rfl,rfl⟩ := and_back a
    exact ⟨_,rfl,.ma01 (lift_good.mp g)⟩
  | ma10 g =>
    obtain ⟨_,_,rfl,a,rfl⟩ := mix_back e
    obtain ⟨_,_,rfl,rfl,rfl⟩ := and_back a
    exact ⟨_,rfl,.ma10 (lift_good.mp g)⟩
  | ma11 g =>
    obtain ⟨_,_,rfl,a,rfl⟩ := mix_back e
    obtain ⟨_,_,rfl,rfl,rfl⟩ := and_back a
    exact ⟨_,rfl,.ma11 (lift_good.mp g)⟩
  | mixComm g =>
    obtain ⟨_,_,rfl,rfl,rfl⟩ := mix_back e
    exact ⟨_,rfl,.mixComm (lift_good.mp g)⟩
  | mixAssoc g =>
    obtain ⟨_,_,a,rfl,rfl⟩ := mix_back e
    obtain ⟨_,_,rfl,rfl,rfl⟩ := mix_back a
    exact ⟨_,rfl,.mixAssoc (lift_good.mp g)⟩
  | ctrComm g =>
    obtain ⟨_,rfl,rfl⟩ := ctr_back e
    exact ⟨_,by rw [lift,lift_readdress]; rfl,.ctrComm (lift_good.mp g)⟩
  | ctrAssoc g =>
    obtain ⟨_,a,rfl⟩ := ctr_back e
    obtain ⟨_,rfl,rfl⟩ := ctr_back a
    exact ⟨_,by rw [lift,lift,lift_readdress]; rfl,.ctrAssoc (lift_good.mp g)⟩

end PWS.LKStar.Units.Structural.G13.Down
