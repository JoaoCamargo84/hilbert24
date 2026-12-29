import ProofsWithoutSyntax.LKStarG13UnitRestrict
import ProofsWithoutSyntax.LKStarG13TrimFamily
import ProofsWithoutSyntax.LKStarG13TinyFamily

/-! # G13 A1: lower bounds with ⊤ and ⊥

A family that presents equality with ⊤ and ⊥ restricts to one that presents equality without them
(`presents_down`, `free_down`). The restriction is shorter, because some scheme must have a truth
axiom in a frame: the others keep the number of truth axioms, and two equal ordinary proofs differ
in it (`needs_constant`). With the least numbers without constants this gives 22 with Mix and 22
without it (`linear_bound`, `mixless_bound`). -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.G13.Down

open PWS.LKStar.Units PWS.LKStar.Units.Structural
open PWS.LKStar.Units.UnitFree (formula)
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Indep)
open PWS.LKStar.Units.Structural.FromFree (seq rule formula_inj weak weak_proves weak_mixes)
open PWS.LKStar.Units.Structural.Weak.Marked hiding Frame Context
open PWS.LKStar.Units.Structural.Syn (ATm FTm RTm Clause Cond Frame HoleSeq Schema Val Edge
  Presents FreePresents FreeVertex subst)
open PWS.LKStar.MixFree (PathIn)

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [pol : Policy]

variable {p q : LKStar.Weak.Marked.MPT} {Γ : LKStar.Perm.ASeq} {𝓜 : List Schema}

/-! ## Edges -/

lemma live_up {z : Addr} (h : p.concl z ≠ none) : (lift p).concl z ≠ none := by
  rwa [lift_concl,seq_live]

/-- A rotation without constants is a rotation. -/
theorem rotation_up (h : LKStar.Weak.Marked.Rotation p q) : Rotation (lift p) (lift q) := by
  cases h with
  | uu i g => exact .uu i (lift_good.mpr g)
  | mixL g => exact .mixL (lift_good.mpr g)
  | mixR g => exact .mixR (lift_good.mpr g)
  | andL i g => exact .andL i (lift_good.mpr g)
  | andR i g => exact .andR i (lift_good.mpr g)
  | aa00 i c g => exact .aa00 i (live_up c) (lift_good.mpr g)
  | aa01 i c g => exact .aa01 i (live_up c) (lift_good.mpr g)
  | aa10 i c g => exact .aa10 i (live_up c) (lift_good.mpr g)
  | aa11 i c g => exact .aa11 i (live_up c) (lift_good.mpr g)
  | ma00 g => exact .ma00 (lift_good.mpr g)
  | ma01 g => exact .ma01 (lift_good.mpr g)
  | ma10 g => exact .ma10 (lift_good.mpr g)
  | ma11 g => exact .ma11 (lift_good.mpr g)
  | mixComm g => exact .mixComm (lift_good.mpr g)
  | mixAssoc g => exact .mixAssoc (lift_good.mpr g)
  | ctrComm g =>
    have r := Rotation.ctrComm (lift_good.mpr g)
    simp only [lift,lift_readdress]; exact r
  | ctrAssoc g =>
    have r := Rotation.ctrAssoc (lift_good.mpr g)
    simp only [lift,lift_readdress]; exact r

theorem edge_up (e : LKStar.Syn.Edge (𝓜.filterMap restrict) p q) : Edge 𝓜 (lift p) (lift q) := by
  cases e with
  | scheme k m =>
    obtain ⟨S,k,h⟩ := List.mem_filterMap.mp k
    exact .scheme k (step_up h m)
  | perm C r =>
    rw [lift_plug,lift_plug]
    exact .perm _ (rotation_up r)

theorem edge_down (u : ∀ S ∈ 𝓜, S.rhs.uses ⊆ S.lhs.uses) (e : Edge 𝓜 (lift p) (lift q)) :
    LKStar.Syn.Edge (𝓜.filterMap restrict) p q := by
  generalize ea : lift p = a at e
  generalize eb : lift q = b at e
  cases e with
  | scheme k m =>
    subst ea eb
    obtain ⟨T,h,m⟩ := step_down m (u _ k)
    exact .scheme (List.mem_filterMap.mpr ⟨_,k,h⟩) m
  | perm C r =>
    obtain ⟨D,l,rfl,rfl,rfl⟩ := plug_back ea
    obtain ⟨r',rfl,k⟩ := rotation_back r rfl
    rw [← lift_plug] at eb
    obtain rfl := lift_inj eb
    exact .perm _ k

/-- Paths through lifts are lifts of paths. -/
lemma path_down {ok : MPT → Prop} {ok' : LKStar.Weak.Marked.MPT → Prop} {e : MPT → MPT → Prop}
    {e' : LKStar.Weak.Marked.MPT → LKStar.Weak.Marked.MPT → Prop}
    (back : ∀ t, ok t → ∃ p, t = lift p ∧ ok' p)
    (he : ∀ p q, e (lift p) (lift q) → e' p q) (h : PathIn ok e (lift p) (lift q)) :
    PathIn ok' e' p q := by
  obtain ⟨a,b,h⟩ := h
  suffices ∀ a b : Subtype ok, Relation.EqvGen (fun a b : Subtype ok => e a.val b.val) a b →
      ∀ p q, a.val = lift p → b.val = lift q → PathIn ok' e' p q from this _ _ h _ _ rfl rfl
  have good (a : Subtype ok) {p} (i : a.val = lift p) : ok' p := by
    obtain ⟨p',j,o⟩ := back _ a.2
    obtain rfl := lift_inj (i.symm.trans j)
    exact o
  intro a b h
  induction h with
  | rel a b m =>
    intro p q i j
    exact .single (good a i) (good b j) (he _ _ (by rw [← i,← j]; exact m))
  | refl a =>
    intro p q i j
    obtain rfl := lift_inj (i.symm.trans j)
    exact ⟨good a i,good a i,.refl _⟩
  | symm _ _ _ i => exact fun p q a b => (i q p b a).symm
  | trans _ y _ _ _ i j =>
    intro p q a b
    obtain ⟨r,c,-⟩ := back _ y.2
    exact (i p r a c).trans (j r q c b)

/-- A family with units restricts to a family without them. -/
theorem presents_down (u : ∀ S ∈ 𝓜, S.rhs.uses ⊆ S.lhs.uses) (P : Presents 𝓜) :
    LKStar.Syn.Presents (𝓜.filterMap restrict) := by
  intro Γ p q hp hq
  rw [← hub_iff hp hq,P _ _ _ (weak_proves hp) (weak_proves hq),← lift_embed,← lift_embed]
  constructor
  · refine path_down (fun t h => ?_) fun _ _ => edge_down u
    obtain ⟨p,rfl,h'⟩ := proves_back h.1
    exact ⟨p,rfl,h',lift_starFree.mp h.2⟩
  · intro h
    exact h.map lift (fun a h => ⟨lift_proves.mpr h.1,lift_starFree.mpr h.2⟩) edge_up

/-- The same for Mix-free proofs. -/
theorem free_down (u : ∀ S ∈ 𝓜, S.rhs.uses ⊆ S.lhs.uses) (P : FreePresents 𝓜) :
    LKStar.Syn.FreePresents (𝓜.filterMap restrict) := by
  intro Γ p q hp hq mp mq
  rw [← hub_iff hp hq,P _ _ _ (weak_proves hp) (weak_proves hq) (by rw [weak_mixes,mp])
    (by rw [weak_mixes,mq]),← lift_embed,← lift_embed]
  constructor
  · refine path_down (fun t h => ?_) fun _ _ => edge_down u
    obtain ⟨⟨h,s⟩,m⟩ := h
    obtain ⟨p,rfl,h'⟩ := proves_back h
    exact ⟨p,rfl,⟨h',lift_starFree.mp s⟩,by rw [← lift_mixes]; exact m⟩
  · intro h
    exact h.map lift (fun a h => ⟨⟨lift_proves.mpr h.1.1,lift_starFree.mpr h.1.2⟩,
      by rw [lift_mixes]; exact h.2⟩) edge_up

/-! ## The number of truth axioms -/

/-- The number of truth axioms. -/
def ones : MPT → ℕ
  | .one _ => 1
  | .ax .. | .star => 0
  | .un _ _ t | .wk _ _ t | .mark _ t => ones t
  | .and _ t u | .mix t u => ones t + ones u

def onesF : Frame → ℕ
  | .one _ => 1
  | .ax .. | .star | .hole .. => 0
  | .un _ _ t | .wk _ _ t | .mark _ t => onesF t
  | .and _ t u | .mix t u => onesF t + onesF u

@[simp] lemma ones_readdress (σ : Addr → Addr) (t : MPT) : ones (t.readdress σ) = ones t := by
  induction t <;> simp_all [MPT.readdress,ones]

lemma ones_fill {V : Val} {θ : ℕ → MPT} : ∀ F : Frame,
    ones (F.fill V θ) = onesF F + (F.uses.map fun i => ones (θ i)).sum
  | .hole i [] => by simp [Syn.Frame.fill,onesF,Syn.Frame.uses,Syn.Frame.holes]
  | .hole i (_ :: _) => by simp [Syn.Frame.fill,onesF,Syn.Frame.uses,Syn.Frame.holes]
  | .one _ | .ax .. | .star => by simp [Syn.Frame.fill,ones,onesF,Syn.Frame.uses,Syn.Frame.holes]
  | .un _ _ t | .wk _ _ t | .mark _ t => ones_fill t
  | .and _ t u | .mix t u => by
    have a := ones_fill (V := V) (θ := θ) t
    have b := ones_fill (V := V) (θ := θ) u
    simp only [Syn.Frame.uses] at a b
    simp only [Syn.Frame.fill,ones,onesF,Syn.Frame.uses,Syn.Frame.holes,List.map_append,
      List.sum_append,a,b]
    omega

lemma dn_ones : ∀ {F : Frame}, (dnF F).isSome → onesF F = 0
  | .hole .., _ | .ax .., _ | .star, _ => rfl
  | .one _, h => by simp [dnF] at h
  | .un r a t, h => by
    obtain ⟨L,h⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨_,-,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,k,-⟩ := Option.map_eq_some_iff.mp h
    have e := dn_ones (F := t) (by rw [k]; rfl)
    exact e
  | .wk a A t, h => by
    obtain ⟨L,h⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨_,-,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,k,-⟩ := Option.map_eq_some_iff.mp h
    have e := dn_ones (F := t) (by rw [k]; rfl)
    exact e
  | .mark a t, h => by
    obtain ⟨L,h⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨_,k,-⟩ := Option.map_eq_some_iff.mp h
    have e := dn_ones (F := t) (by rw [k]; rfl)
    exact e
  | .and a t u, h => by
    obtain ⟨L,h⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨_,j,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,k,-⟩ := Option.map_eq_some_iff.mp h
    have a := dn_ones (F := t) (by rw [j]; rfl)
    have b := dn_ones (F := u) (by rw [k]; rfl)
    simp only [onesF,a,b]
  | .mix t u, h => by
    obtain ⟨L,h⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨_,j,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,k,-⟩ := Option.map_eq_some_iff.mp h
    have a := dn_ones (F := t) (by rw [j]; rfl)
    have b := dn_ones (F := u) (by rw [k]; rfl)
    simp only [onesF,a,b]

/-- A linear scheme uses the same holes on both sides. -/
lemma uses_perm {S : Schema} (l : S.Linear) : S.lhs.uses.Perm S.rhs.uses :=
  (List.perm_ext_iff_of_nodup l.1.1 l.2.1).mpr fun _ => ⟨fun m => l.2.2 m,fun m => l.1.2.2.1 m⟩

lemma ones_plug (C : Weak.Marked.Context) {t u : MPT} (h : ones t = ones u) :
    ones (C.plug t) = ones (C.plug u) := by
  induction C <;> simp_all [Context.plug,ones]

lemma ones_rotation {t u : MPT} (h : Rotation t u) : ones t = ones u := by
  cases h <;> simp [ones] <;> omega

/-- Two equal ordinary proofs with different numbers of truth axioms. -/
theorem apart : ∃ (Γ : ASeq) (p q : Weak.WPT), Weak.WProves p Γ ∧ Weak.WProves q Γ ∧
    MixFree.wMixes p = 0 ∧ MixFree.wMixes q = 0 ∧ Weak.HubIso p q ∧
    ones (embed p) ≠ ones (embed q) := by
  let p : Weak.WPT := .and [1] (.wk [0,1] (.lit 0 true) (.one [5])) (.one [1,1])
  let q : Weak.WPT := .wk [1] (.conj (.lit 0 true) .top) (.one [5])
  have g : MGood (embed p) := by
    refine ⟨?_,?_⟩
    · refine ⟨⟨trivial,by simp [embed,MPT.concl,Perm.oneOp]⟩,trivial,?_,?_,?_,?_,?_⟩ <;>
        simp [embed,MPT.concl,Perm.oneOp,Weak.addRoot,Perm.Disj]
      intro z
      by_cases h : z = [1,1] <;> simp [h]
    · intro y z a b s
      have live : ∀ z, (embed p).concl z ≠ none → z = [1] ∨ z = [5] := by
        intro z h
        by_contra k
        push Not at k
        apply h
        by_cases u : z = [0,1] <;> by_cases w : z = [1,1] <;>
          simp [p,embed,MPT.concl,Perm.andOp,Perm.oneOp,Weak.addRoot,k.1,k.2,u,w]
      rcases live y a with rfl | rfl <;> rcases live z b with rfl | rfl
      · rfl
      · exact absurd s (by decide)
      · exact absurd s (by decide)
      · rfl
  have path : Travel (embed p) (embed q) := by
    refine (Travel.single .m1R).trans (((Travel.single .mTruth).andR).trans
      ((Travel.single .o4).trans ?_))
    exact (Travel.single .m5R).wk
  have hp : Weak.WProves p p.concl := by
    have h : MProves (embed p) (embed p).concl := ⟨g.1,rfl,g.2⟩
    rw [embed_concl] at h
    exact embed_proves.mp h
  have hq : Weak.WProves q p.concl := by
    have e := (path g).structural.2
    have h : MProves (embed q) (embed p).concl :=
      ⟨((path g).good g).1,e.symm,g.2⟩
    rw [embed_concl] at h
    exact embed_proves.mp h
  exact ⟨_,p,q,hp,hq,rfl,rfl,(theoremC hp hq).mpr (path g).promote,by decide⟩

/-- Some scheme of a linear family has a constant. -/
theorem needs_constant (l : ∀ S ∈ 𝓜, S.Linear) (P : Presents 𝓜 ∨ FreePresents 𝓜) :
    ∃ S ∈ 𝓜, restrict S = none := by
  by_contra h
  push Not at h
  have keep : ∀ {t u : MPT}, Edge 𝓜 t u → ones t = ones u := by
    intro t u e
    cases e with
    | scheme k m =>
      obtain ⟨T,r⟩ := Option.ne_none_iff_exists'.mp (h _ k)
      obtain ⟨-,a,b,-,-⟩ := restrict_eq r
      obtain ⟨C,_,_,⟨V,θ,-,rfl,rfl,-,-,-⟩,rfl,rfl⟩ := m
      refine ones_plug C ?_
      rw [ones_fill,ones_fill,dn_ones (by rw [a]; rfl),dn_ones (by rw [b]; rfl)]
      exact congrArg _ ((uses_perm (l _ k)).map _).sum_eq
    | perm C r => exact ones_plug C (ones_rotation r)
  have all : ∀ {ok : MPT → Prop} {t u : MPT}, PathIn ok (Edge 𝓜) t u → ones t = ones u := by
    intro ok t u h
    have g := h.forget
    clear h
    induction g with
    | rel _ _ m => exact keep m
    | refl => rfl
    | symm _ _ _ i => exact i.symm
    | trans _ _ _ _ _ i j => exact i.trans j
  obtain ⟨Γ,p,q,hp,hq,mp,mq,e,n⟩ := apart (pol := pol)
  rcases P with P | P
  · exact n (all ((P Γ p q hp hq).mp e))
  · exact n (all ((P Γ p q hp hq mp mq).mp e))

theorem shorter (l : ∀ S ∈ 𝓜, S.Linear) (P : Presents 𝓜 ∨ FreePresents 𝓜) :
    (𝓜.filterMap restrict).length < 𝓜.length := by
  obtain ⟨S,m,e⟩ := needs_constant l P
  refine lt_of_le_of_ne (List.length_filterMap_le _ _) fun h => ?_
  rw [List.length_filterMap_eq_countP,List.countP_eq_length] at h
  have := h S m
  rw [e] at this
  cases this

/-! ## The two lists -/

open PWS.LKStar.Units.Structural.Syn (Top.linear Top.mixless Top.linear_linear Top.mixless_linear)

lemma restrict_same {S : Schema} {T : LKStar.Syn.Schema} (f : Free S)
    (a : dnF S.lhs = some T.lhs) (b : dnF S.rhs = some T.rhs) (c : S.conds.map dnK = T.conds)
    (d : ∀ i, dnH (S.holes i) = T.holes i) : restrict S = some T := by
  rw [restrict_of f a b,c,show (fun i => dnH (S.holes i)) = T.holes from funext d]

lemma restrict_none {S : Schema} (h : dnF S.lhs = none) : restrict S = none := by
  unfold restrict; split_ifs <;> simp [h]

lemma occ_same (j : ℕ) (a : ATm) (i : ℕ) :
    dnH (Syn.Top.withOcc j a i) = LKStar.Syn.withOcc j (dnA a) i := by
  by_cases h : i = j <;> simp [LKStar.Syn.withOcc,dnH,h,dnE,dnT]

/-- The restriction of `S` lies in the family. -/
def Into (𝓝 : List LKStar.Syn.Schema) (S : Schema) : Prop := ∀ T, restrict S = some T → T ∈ 𝓝

lemma Into.same {𝓝 : List LKStar.Syn.Schema} {S : Schema} (T : LKStar.Syn.Schema)
    (h : restrict S = some T) (m : T ∈ 𝓝) : Into 𝓝 S := by
  intro U k; rw [h] at k; cases k; exact m

lemma Into.none {𝓝 : List LKStar.Syn.Schema} {S : Schema} (h : dnF S.lhs = none) : Into 𝓝 S := by
  intro U k; rw [restrict_none h] at k; cases k

lemma Into.mono {𝓝 𝓜 : List LKStar.Syn.Schema} {S : Schema} (h : Into 𝓝 S) (s : 𝓝 ⊆ 𝓜) :
    Into 𝓜 S := fun T k => s (h T k)

lemma down_s_o2a : restrict Syn.Top.s_o2a = some LKStar.Syn.s_o2a :=
  restrict_same (fun _ _ _ m => (nomatch m)) rfl rfl rfl (fun _ => rfl)
lemma down_s_o2b : restrict Syn.Top.s_o2b = some LKStar.Syn.s_o2b :=
  restrict_same (fun _ _ _ m => (nomatch m)) rfl rfl rfl (fun _ => rfl)
lemma down_s_ww : restrict Syn.Top.s_ww = some LKStar.Syn.s_ww :=
  restrict_same (fun _ _ _ m => (nomatch m)) rfl rfl rfl (fun _ => rfl)
lemma down_s_wun_or0 : restrict Syn.Top.s_wun_or0 = some LKStar.Syn.s_wun_or0 :=
  restrict_same (fun _ _ _ m => (nomatch m)) rfl rfl rfl (fun _ => rfl)
lemma down_s_wun_or1 : restrict Syn.Top.s_wun_or1 = some LKStar.Syn.s_wun_or1 :=
  restrict_same (fun _ _ _ m => (nomatch m)) rfl rfl rfl (fun _ => rfl)
lemma down_s_wun_or2 : restrict Syn.Top.s_wun_or2 = some LKStar.Syn.s_wun_or2 :=
  restrict_same (fun _ _ _ m => (nomatch m)) rfl rfl rfl (fun _ => rfl)
lemma down_s_wun_ctr : restrict Syn.Top.s_wun_ctr = some LKStar.Syn.s_wun_ctr :=
  restrict_same (fun _ _ _ m => (nomatch m)) rfl rfl rfl (fun _ => rfl)
lemma down_s_wmixL : restrict Syn.Top.s_wmixL = some LKStar.Syn.s_wmixL :=
  restrict_same (fun _ _ _ m => (nomatch m)) rfl rfl rfl (fun _ => rfl)
lemma down_s_wmixR : restrict Syn.Top.s_wmixR = some LKStar.Syn.s_wmixR :=
  restrict_same (fun _ _ _ m => (nomatch m)) rfl rfl rfl (fun _ => rfl)
lemma down_s_wandL : restrict Syn.Top.s_wandL = some LKStar.Syn.s_wandL :=
  restrict_same (fun _ _ _ m => (nomatch m)) rfl rfl rfl (fun _ => rfl)
lemma down_s_wandR : restrict Syn.Top.s_wandR = some LKStar.Syn.s_wandR :=
  restrict_same (fun _ _ _ m => (nomatch m)) rfl rfl rfl (fun _ => rfl)
lemma down_s_o4 : restrict Syn.Top.s_o4 = some LKStar.Syn.s_o4 :=
  restrict_same (fun _ _ _ m => (nomatch m)) rfl rfl rfl (fun _ => rfl)
lemma down_s_o3a : restrict Syn.Top.s_o3a = some LKStar.Syn.s_o3a :=
  restrict_same (fun _ _ _ m => (nomatch m)) rfl rfl rfl (fun _ => rfl)
lemma down_s_o3b : restrict Syn.Top.s_o3b = some LKStar.Syn.s_o3b :=
  restrict_same (fun _ _ _ m => (nomatch m)) rfl rfl rfl (fun _ => rfl)
lemma down_s_o3c : restrict Syn.Top.s_o3c = some LKStar.Syn.s_o3c :=
  restrict_same (fun _ _ _ m => (nomatch m)) rfl rfl rfl (fun _ => rfl)
lemma down_s_o3d : restrict Syn.Top.s_o3d = some LKStar.Syn.s_o3d :=
  restrict_same (fun _ _ _ m => (nomatch m)) rfl rfl rfl (fun _ => rfl)
lemma down_s_m2un_or0 : restrict Syn.Top.s_m2un_or0 = some LKStar.Syn.s_m2un_or0 :=
  restrict_same (fun _ _ _ m => (nomatch m)) rfl rfl rfl (fun _ => rfl)
lemma down_s_m2un_or1 : restrict Syn.Top.s_m2un_or1 = some LKStar.Syn.s_m2un_or1 :=
  restrict_same (fun _ _ _ m => (nomatch m)) rfl rfl rfl (fun _ => rfl)
lemma down_s_m2un_or2 : restrict Syn.Top.s_m2un_or2 = some LKStar.Syn.s_m2un_or2 :=
  restrict_same (fun _ _ _ m => (nomatch m)) rfl rfl rfl (fun _ => rfl)
lemma down_s_m2un_ctr : restrict Syn.Top.s_m2un_ctr = some LKStar.Syn.s_m2un_ctr :=
  restrict_same (fun _ _ _ m => (nomatch m)) rfl rfl rfl (fun _ => rfl)
lemma down_s_m2side_or0 : restrict Syn.Top.s_m2side_or0 = some LKStar.Syn.s_m2side_or0 :=
  restrict_same (fun _ _ _ m => (nomatch m)) rfl rfl rfl (fun _ => rfl)
lemma down_s_m2side_or1 : restrict Syn.Top.s_m2side_or1 = some LKStar.Syn.s_m2side_or1 :=
  restrict_same (fun _ _ _ m => (nomatch m)) rfl rfl rfl (fun _ => rfl)
lemma down_s_m2side_or2 : restrict Syn.Top.s_m2side_or2 = some LKStar.Syn.s_m2side_or2 :=
  restrict_same (fun _ _ _ m => (nomatch m)) rfl rfl rfl (fun _ => rfl)
lemma down_s_m2side_ctr : restrict Syn.Top.s_m2side_ctr = some LKStar.Syn.s_m2side_ctr :=
  restrict_same (fun _ _ _ m => (nomatch m)) rfl rfl rfl (fun _ => rfl)
lemma down_s_m2wk : restrict Syn.Top.s_m2wk = some LKStar.Syn.s_m2wk :=
  restrict_same (fun _ _ _ m => (nomatch m)) rfl rfl rfl (fun _ => rfl)
lemma down_s_m2and : restrict Syn.Top.s_m2and = some LKStar.Syn.s_m2and :=
  restrict_same (fun _ _ _ m => (nomatch m)) rfl rfl rfl (fun _ => rfl)
lemma down_s_m2mixL : restrict Syn.Top.s_m2mixL = some LKStar.Syn.s_m2mixL :=
  restrict_same (fun i _ e m => by simp only [Syn.Top.s_m2mixL] at m; split at m <;> simp_all [dnT]) rfl rfl rfl (occ_same _ _)
lemma down_s_m2mixR : restrict Syn.Top.s_m2mixR = some LKStar.Syn.s_m2mixR :=
  restrict_same (fun i _ e m => by simp only [Syn.Top.s_m2mixR] at m; split at m <;> simp_all [dnT]) rfl rfl rfl (occ_same _ _)
lemma down_s_m2andL : restrict Syn.Top.s_m2andL = some LKStar.Syn.s_m2andL :=
  restrict_same (fun i _ e m => by simp only [Syn.Top.s_m2andL] at m; split at m <;> simp_all [dnT]) rfl rfl rfl (occ_same _ _)
lemma down_s_m2andR : restrict Syn.Top.s_m2andR = some LKStar.Syn.s_m2andR :=
  restrict_same (fun i _ e m => by simp only [Syn.Top.s_m2andR] at m; split at m <;> simp_all [dnT]) rfl rfl rfl (occ_same _ _)
lemma down_s_m2comm : restrict Syn.Top.s_m2comm = some LKStar.Syn.s_m2comm :=
  restrict_same (fun _ _ _ m => (nomatch m)) rfl rfl rfl (fun _ => rfl)
lemma down_s_m2idem : restrict Syn.Top.s_m2idem = some LKStar.Syn.s_m2idem :=
  restrict_same (fun _ _ _ m => (nomatch m)) rfl rfl rfl (fun _ => rfl)
lemma down_s_m3 : restrict Syn.Top.s_m3 = some LKStar.Syn.s_m3 :=
  restrict_same (fun _ _ _ m => (nomatch m)) rfl rfl rfl (fun _ => rfl)
lemma down_s_m1R : restrict Syn.Top.s_m1R = some LKStar.Syn.s_m1R :=
  restrict_same (fun _ _ _ m => (nomatch m)) rfl rfl rfl (fun _ => rfl)
lemma down_s_m1L : restrict Syn.Top.s_m1L = some LKStar.Syn.s_m1L :=
  restrict_same (fun _ _ _ m => (nomatch m)) rfl rfl rfl (fun _ => rfl)
lemma down_s_flip : restrict Syn.Top.s_flip = some LKStar.Syn.s_flip :=
  restrict_same (fun _ _ _ m => (nomatch m)) rfl rfl rfl (fun _ => rfl)
lemma down_s_exch : restrict Syn.Top.s_exch = some LKStar.Syn.s_exch :=
  restrict_same (fun _ _ _ m => (nomatch m)) rfl rfl rfl (fun _ => rfl)
lemma down_s_absorb : restrict Syn.Top.s_absorb = some LKStar.Syn.s_absorb :=
  restrict_same (fun _ _ _ m => (nomatch m)) rfl rfl rfl (fun _ => rfl)
lemma down_s_m6R : restrict Syn.Top.s_m6R = some LKStar.Syn.s_m6R :=
  restrict_same (fun _ _ _ m => (nomatch m)) rfl rfl rfl (fun _ => rfl)
lemma down_s_m6L : restrict Syn.Top.s_m6L = some LKStar.Syn.s_m6L :=
  restrict_same (fun _ _ _ m => (nomatch m)) rfl rfl rfl (fun _ => rfl)
lemma down_s_exchange : restrict Syn.Top.s_exchange = some LKStar.Syn.s_exchange :=
  restrict_same (fun _ _ _ m => (nomatch m)) rfl rfl rfl (fun _ => rfl)
lemma down_s_swap : restrict Syn.Top.s_swap = some LKStar.Syn.s_swap :=
  restrict_same (fun _ _ _ m => (nomatch m)) rfl rfl rfl (fun _ => rfl)
lemma down_s_drop : restrict Syn.Top.s_drop = some LKStar.Syn.s_drop :=
  restrict_same (fun _ _ _ m => (nomatch m)) rfl rfl rfl (fun _ => rfl)

lemma into_linear : ∀ S ∈ Top.linear, Into LKStar.Syn.linear S := by
  simp only [Top.linear,List.forall_mem_cons]
  refine ⟨.same _ down_s_o2a (by simp [LKStar.Syn.linear]),
    .same _ down_s_o2b (by simp [LKStar.Syn.linear]),
    .same _ down_s_ww (by simp [LKStar.Syn.linear]),
    .same _ down_s_wun_or0 (by simp [LKStar.Syn.linear]),
    .same _ down_s_wun_or1 (by simp [LKStar.Syn.linear]),
    .same _ down_s_wun_or2 (by simp [LKStar.Syn.linear]),
    .same _ down_s_wun_ctr (by simp [LKStar.Syn.linear]),
    .same _ down_s_wmixL (by simp [LKStar.Syn.linear]),
    .same _ down_s_wmixR (by simp [LKStar.Syn.linear]),
    .same _ down_s_wandL (by simp [LKStar.Syn.linear]),
    .same _ down_s_wandR (by simp [LKStar.Syn.linear]),
    .same _ down_s_o4 (by simp [LKStar.Syn.linear]),
    .same _ down_s_o3a (by simp [LKStar.Syn.linear]),
    .same _ down_s_o3b (by simp [LKStar.Syn.linear]),
    .same _ down_s_o3c (by simp [LKStar.Syn.linear]),
    .same _ down_s_o3d (by simp [LKStar.Syn.linear]),
    .same _ down_s_m2un_or0 (by simp [LKStar.Syn.linear]),
    .same _ down_s_m2un_or1 (by simp [LKStar.Syn.linear]),
    .same _ down_s_m2un_or2 (by simp [LKStar.Syn.linear]),
    .same _ down_s_m2un_ctr (by simp [LKStar.Syn.linear]),
    .same _ down_s_m2side_or0 (by simp [LKStar.Syn.linear]),
    .same _ down_s_m2side_or1 (by simp [LKStar.Syn.linear]),
    .same _ down_s_m2side_or2 (by simp [LKStar.Syn.linear]),
    .same _ down_s_m2side_ctr (by simp [LKStar.Syn.linear]),
    .same _ down_s_m2wk (by simp [LKStar.Syn.linear]),
    .same _ down_s_m2and (by simp [LKStar.Syn.linear]),
    .same _ down_s_m2mixL (by simp [LKStar.Syn.linear]),
    .same _ down_s_m2mixR (by simp [LKStar.Syn.linear]),
    .same _ down_s_m2andL (by simp [LKStar.Syn.linear]),
    .same _ down_s_m2andR (by simp [LKStar.Syn.linear]),
    .same _ down_s_m2comm (by simp [LKStar.Syn.linear]),
    .same _ down_s_m2idem (by simp [LKStar.Syn.linear]),
    .same _ down_s_m3 (by simp [LKStar.Syn.linear]),
    .same _ down_s_m1R (by simp [LKStar.Syn.linear]),
    .same _ down_s_m1L (by simp [LKStar.Syn.linear]),
    .same _ down_s_flip (by simp [LKStar.Syn.linear]),
    .same _ down_s_exch (by simp [LKStar.Syn.linear]),
    .same _ down_s_absorb (by simp [LKStar.Syn.linear]),
    .same _ down_s_m6R (by simp [LKStar.Syn.linear]),
    .same _ down_s_m6L (by simp [LKStar.Syn.linear]),
    .none rfl,.none rfl,.none rfl,fun _ m => (nomatch m)⟩

lemma into_mixless : ∀ S ∈ Top.mixless, Into LKStar.Syn.mixless S := by
  simp only [Top.mixless,List.forall_mem_cons]
  refine ⟨.none rfl,.same _ down_s_exchange (by simp [LKStar.Syn.mixless]),
    .same _ down_s_swap (by simp [LKStar.Syn.mixless]),
    .same _ down_s_drop (by simp [LKStar.Syn.mixless]),fun S m => (into_linear S m).mono ?_⟩
  exact fun _ m => by simp [LKStar.Syn.mixless,m]

lemma filter_sub {𝓝 𝓜 : List Schema} {𝓛 : List LKStar.Syn.Schema} (s : 𝓝 ⊆ 𝓜)
    (h : ∀ S ∈ 𝓜, Into 𝓛 S) : 𝓝.filterMap restrict ⊆ 𝓛 := by
  intro T m
  obtain ⟨S,m,e⟩ := List.mem_filterMap.mp m
  exact h S (s m) T e

/-- At least 22 schemes of the family with Mix are needed. -/
theorem linear_bound {𝓝 : List Schema} (s : 𝓝 ⊆ Top.linear) (P : Presents 𝓝) :
    22 ≤ 𝓝.length := by
  have l : ∀ S ∈ 𝓝, S.Linear := fun S m => Top.linear_linear S (s m)
  have a := LKStar.G13.Trim.linear_bound (filter_sub s into_linear)
    (presents_down (fun S m => (l S m).1.2.2.1) P)
  have b := shorter l (.inl P)
  omega

/-- At least 22 schemes of the family without Mix are needed. -/
theorem mixless_bound {𝓝 : List Schema} (s : 𝓝 ⊆ Top.mixless) (P : FreePresents 𝓝) :
    22 ≤ 𝓝.length := by
  have l : ∀ S ∈ 𝓝, S.Linear := fun S m => Top.mixless_linear S (s m)
  have a := LKStar.Syn.mixless_bound (filter_sub s into_mixless)
    (free_down (fun S m => (l S m).1.2.2.1) P)
  have b := shorter l (.inr P)
  omega

end PWS.LKStar.Units.Structural.G13.Down
