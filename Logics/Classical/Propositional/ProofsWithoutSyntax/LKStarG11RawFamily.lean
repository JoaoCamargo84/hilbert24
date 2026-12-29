import ProofsWithoutSyntax.LKStarG11RawPairs

/-! # G11-b: the raw schemes that are redundant

Without Mix each unit of Mix is redundant, and each removal of a dead conjunction is redundant
beside the other. With Mix both removals are redundant, and each unit is redundant beside the
other. `raw_free_irredundant` and `raw_wide_irredundant` give families of seven schemes that still
present and lose this property when any scheme is deleted. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Full.Val

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm PWS.LKStar.Syn
open PWS.LKStar.MixFree (PathIn)
open PWS.LKStar.Weak.Full.Raw (conjOf live)

variable {𝓜 𝓝 : List RawScheme} {mf : Bool} {p q t r : FPT} {x y : Addr} {A B : Formula}
  {Γ : ASeq}

/-! ## Walks -/

/-- Moves that keep the Mix count when Mix is excluded. -/
def Hop (mf : Bool) (𝓝 : List RawScheme) (p q : FPT) : Prop :=
  RawSchemeMove 𝓝 p q ∧ (mf = true → fMixes p = fMixes q)

abbrev Walk (mf : Bool) (𝓝 : List RawScheme) := Relation.EqvGen (Hop mf 𝓝)

lemma schema_free {n : RN} {V : Syn.Val} {θ : ℕ → FPT} (f : n.schema.Fits V θ) :
    ((n.schema.lhs.toOT V).rawFill θ).MarkFree ∧ ((n.schema.rhs.toOT V).rawFill θ).MarkFree := by
  have h (i : ℕ) (m : i ∈ n.schema.lhs.uses) := (f i m).1
  rcases n with s | ⟨s,β⟩ | s | s <;> cases s
  · have := h 0 (by decide); have := h 1 (by decide); have := h 2 (by decide)
    simp_all [RN.schema,r_exchF,Frame.toOT,OT.rawFill,FPT.MarkFree,markFree_readdress]
  · have := h 0 (by decide); have := h 1 (by decide); have := h 2 (by decide)
    simp_all [RN.schema,r_exchT,Frame.toOT,OT.rawFill,FPT.MarkFree,markFree_readdress]
  all_goals
    have := h 0 (by first | decide | simp [RN.schema,r_delT,r_delF,Frame.uses,Frame.holes])
    simp_all [RN.schema,r_delT,r_delF,r_unitL,r_unitR,r_wipeT,r_wipeF,Frame.toOT,OT.rawFill,
      FPT.MarkFree]

lemma move_data (sub : 𝓝 ⊆ mixlessRaw) (m : RawSchemeMove 𝓝 p q) :
    (p.WF ↔ q.WF) ∧ p.concl = q.concl ∧ (p.MarkFree ↔ q.MarkFree) := by
  rcases m with ⟨S,l,m⟩ | m
  · obtain ⟨n,rfl⟩ := name_of (sub l)
    obtain ⟨V,θ,C,f,rfl,rfl,g,g',c⟩ := m
    refine ⟨iff_of_true g.1 g'.1,c,?_⟩
    have k := schema_free f
    rw [Context.markFree_plug,Context.markFree_plug]
    exact and_congr_right fun _ => iff_of_true k.1 k.2
  · have k := Raw.genMove_markFree m
    have w := (Raw.RawMove.gen m).structural
    exact ⟨w.1,w.2,iff_of_true k.1 k.2⟩

lemma walk_path (sub : 𝓝 ⊆ mixlessRaw) (e : Walk mf 𝓝 p q) (h : RawVert mf Γ p) :
    PathIn (RawVert mf Γ) (RawSchemeMove 𝓝) p q := by
  refine PathIn.map (PathIn.of_eqvGen (ok := RawVert mf Γ) e (fun {a b} m => ?_) h) id
    (fun _ h => h) (fun m => m.1)
  obtain ⟨w,c,k⟩ := move_data sub m.1
  exact ⟨fun ⟨⟨h₁,h₂,h₃⟩,h₄,h₅⟩ => ⟨⟨w.mp h₁,c.symm.trans h₂,h₃⟩,k.mp h₄,
      fun e => (m.2 e).symm.trans (h₅ e)⟩,
    fun ⟨⟨h₁,h₂,h₃⟩,h₄,h₅⟩ => ⟨⟨w.mpr h₁,c.trans h₂,h₃⟩,k.mpr h₄,
      fun e => (m.2 e).trans (h₅ e)⟩⟩

/-- Replace every scheme of a presenting family by walks. -/
theorem presents_of (P : RawPresents mf 𝓜) (sub : 𝓝 ⊆ mixlessRaw)
    (h : ∀ S ∈ 𝓜, ∀ p q, S.Step p q → p.MarkFree → (mf = true → fMixes p = 0 ∧ fMixes q = 0) →
      Walk mf 𝓝 p q) : RawPresents mf 𝓝 := by
  intro Γ p q hp hq op oq mp mq
  refine ⟨fun i => ?_,fun e => ?_⟩
  · obtain ⟨a,b,e⟩ := (P Γ p q hp hq op oq mp mq).mp i
    refine walk_path sub ?_ a
    suffices ∀ x y : Subtype (RawVert mf Γ), Relation.EqvGen
        (fun a b : Subtype (RawVert mf Γ) => RawSchemeMove 𝓜 a.val b.val) x y →
        Walk mf 𝓝 x.val y.val from this _ _ e
    intro x y e
    induction e with
    | rel a b m =>
      rcases m with ⟨S,l,m⟩ | m
      · exact h S l _ _ m a.2.2.1 fun e => ⟨a.2.2.2 e,b.2.2.2 e⟩
      · exact .rel _ _ ⟨.inr m,fun e => (a.2.2.2 e).trans (b.2.2.2 e).symm⟩
    | refl => exact .refl _
    | symm _ _ _ i => exact .symm _ _ i
    | trans _ _ _ _ _ i j => exact .trans _ _ _ i j
  · exact (hubIso_iff_iso hp hq op oq).mpr
      (raw_path_iso (PathIn.map e id (fun _ h => ⟨h.1,h.2.1⟩) (fun m => m)))

theorem free_presents : RawPresents true mixlessRaw := by
  intro Γ p q hp hq op oq mp mq
  refine (mixless_raw_presentation.2 Γ p q hp hq op oq (mp rfl) (mq rfl)).trans ?_
  constructor <;> refine fun e => PathIn.map e id ?_ (fun m => m)
  · exact fun _ h => ⟨h.1,h.2.1,fun _ => h.2.2⟩
  · exact fun _ h => ⟨h.1,h.2.1,h.2.2 rfl⟩

theorem wide_presents : RawPresents false rawFamily := by
  intro Γ p q hp hq op oq mp mq
  refine (raw_presentation.2 Γ p q hp hq op oq).trans ?_
  constructor <;> refine fun e => PathIn.map e id ?_ (fun m => m)
  · exact fun _ h => ⟨h.1,h.2,fun e => nomatch e⟩
  · exact fun _ h => ⟨h.1,h.2.1⟩

/-! ## Forward chains -/

/-- `q` follows from `p` by moves, in every context. -/
def Fwd (mf : Bool) (𝓝 : List RawScheme) (p q : FPT) : Prop :=
  FGood p → p.MarkFree → FGood q ∧ p.concl = q.concl ∧ q.MarkFree ∧
    ∀ C : Context, C.MarkFree → FGood (C.plug p) → Walk mf 𝓝 (C.plug p) (C.plug q)

lemma Fwd.trans (a : Fwd mf 𝓝 p q) (b : Fwd mf 𝓝 q r) : Fwd mf 𝓝 p r := by
  intro g k
  obtain ⟨g₁,c₁,k₁,w₁⟩ := a g k
  obtain ⟨g₂,c₂,k₂,w₂⟩ := b g₁ k₁
  refine ⟨g₂,c₁.trans c₂,k₂,fun C kC h => ?_⟩
  exact .trans _ _ _ (w₁ C kC h)
    (w₂ C kC ((plug_good C c₁ (iff_of_true g.1 g₁.1)).mp h))

lemma Fwd.ctx (D : Context) (kD : D.MarkFree) (a : Fwd mf 𝓝 p q) :
    Fwd mf 𝓝 (D.plug p) (D.plug q) := by
  intro g k
  obtain ⟨g₁,c₁,k₁,w₁⟩ := a (Context.good g) (Context.markFree_plug.mp k).2
  have g' := (plug_good D c₁ (iff_of_true (Context.good g).1 g₁.1)).mp g
  refine ⟨g',plug_concl D c₁,Context.markFree_plug.mpr ⟨kD,k₁⟩,fun C kC h => ?_⟩
  rw [← Raw.plug_comp] at h ⊢
  rw [← Raw.plug_comp]
  exact w₁ _ (Raw.comp_markFree.mpr ⟨kC,kD⟩) h

lemma mixes_plug (C : Context) (e : fMixes p = fMixes q) : fMixes (C.plug p) = fMixes (C.plug q) := by
  induction C <;> simp_all [Context.plug,fMixes]

lemma Fwd.garbage (m : Garbage p q) (e : mf = true → fMixes p = fMixes q) : Fwd mf 𝓝 p q := by
  intro g k
  have l := m.law g
  have gen (C : Context) (kC : C.MarkFree) : GenMove (C.plug p) (C.plug q) :=
    .garbage C m g kC k
  refine ⟨⟨l.1,by rw [l.2.1]; exact g.2⟩,l.2.1.symm,(Raw.genMove_markFree (gen .hole trivial)).2,
    fun C kC _ => .rel _ _ ⟨.inr (gen C kC),fun h => mixes_plug C (e h)⟩⟩

lemma Fwd.rot (m : Rotation p q) (e : mf = true → fMixes p = fMixes q) : Fwd mf 𝓝 p q := by
  intro g k
  have gen (C : Context) (kC : C.MarkFree) : GenMove (C.plug p) (C.plug q) := .rot C m kC k
  have w := (Raw.RawMove.gen (gen .hole trivial)).structural
  exact ⟨⟨w.1.mp g.1,w.2 ▸ g.2⟩,w.2,(Raw.genMove_markFree (gen .hole trivial)).2,
    fun C kC _ => .rel _ _ ⟨.inr (gen C kC),fun h => mixes_plug C (e h)⟩⟩

lemma Fwd.wipe (s : Bool) (l : RN.raw (.wipe s) ∈ 𝓝) :
    Fwd mf 𝓝 (Raw.dead s x A .star (.wk (live s :: x) B t)) (.wk x (conjOf s A B) t) := by
  intro g k
  have law := Raw.law_wipe g
  have ht : t.MarkFree := by cases s; exacts [k.1,k.2]
  refine ⟨⟨law.1,by rw [law.2.1]; exact g.2⟩,law.2.1.symm,ht,fun C kC h => ?_⟩
  refine .rel _ _ ⟨.inl ⟨_,l,⟨mk [x] [A,B] [],?_⟩,fun _ => t,C,?_,?_,?_,h,
    (plug_good C law.2.1.symm (iff_of_true g.1 law.1)).mp h,plug_concl C law.2.1.symm⟩,
    fun _ => mixes_plug C ?_⟩
  · cases s <;> exact fun _ k => nomatch k
  · cases s <;> exact fun _ _ => ⟨ht,fits_free⟩
  · cases s <;> rfl
  · cases s <;> rfl
  · cases s <;> simp [Raw.dead,fMixes]

lemma Fwd.unit (s : Bool) (l : RN.raw (.unit s) ∈ 𝓝) (n : mf = false) :
    Fwd mf 𝓝 (if s then .mix .star t else .mix t .star) t := by
  intro g k
  have law : Law (if s then .mix .star t else .mix t .star) t := by
    cases s
    exacts [Rule.law .m5R,Rule.law .m5L]
  have ht : t.MarkFree := by cases s; exacts [k.1,k.2]
  have law := law g
  refine ⟨⟨law.1,by rw [law.2.1]; exact g.2⟩,law.2.1.symm,ht,fun C kC h => ?_⟩
  refine .rel _ _ ⟨.inl ⟨_,l,⟨mk [] [] [],?_⟩,fun _ => t,C,?_,?_,?_,h,
    (plug_good C law.2.1.symm (iff_of_true g.1 law.1)).mp h,plug_concl C law.2.1.symm⟩,
    fun e => by simp [n] at e⟩
  · cases s <;> exact fun _ k => nomatch k
  · cases s <;> exact fun _ _ => ⟨ht,fits_free⟩
  · cases s <;> rfl
  · cases s <;> rfl

/-! ## With Mix -/

lemma Fwd.other_unit (s : Bool) (l : RN.raw (.unit s) ∈ 𝓝) :
    Fwd false 𝓝 (if !s then .mix .star t else .mix t .star) t := by
  intro g
  have h : Fwd false 𝓝 (if !s then .mix .star t else .mix t .star)
      (if s then .mix .star t else .mix t .star) := by
    cases s
    · exact Fwd.rot (.mixComm (by simpa using g)) (fun e => nomatch e)
    · exact Fwd.rot (.mixComm (by simpa using g)) (fun e => nomatch e)
  exact (h.trans (.unit s l rfl)) g

lemma Fwd.any_unit (s s' : Bool) (l : RN.raw (.unit s) ∈ 𝓝) :
    Fwd false 𝓝 (if s' then .mix .star t else .mix t .star) t := by
  by_cases e : s' = s
  · subst e; exact .unit s' l rfl
  · obtain rfl : s' = !s := by cases s <;> cases s' <;> simp_all
    exact .other_unit s l

lemma Fwd.wide_wipe (s s' : Bool) (l : RN.raw (.unit s) ∈ 𝓝) :
    Fwd false 𝓝 (Raw.dead s' x A .star (.wk (live s' :: x) B t)) (.wk x (conjOf s' A B) t) := by
  cases s'
  · exact (Fwd.garbage (mf := false) (𝓝 := 𝓝) .o4 (fun e => nomatch e)).trans
      ((any_unit s false l).ctx (.wk x _ .hole) trivial)
  · exact (Fwd.garbage (mf := false) (𝓝 := 𝓝) .o4 (fun e => nomatch e)).trans
      ((any_unit s true l).ctx (.wk x _ .hole) trivial)

/-! ## Without Mix: one removal gives the other -/

/-- Nothing in `t` lies above `x`. -/
lemma clear_of {x : Addr} {C : Formula} (g : FGood (.wk x C t)) : ∀ w, t.Occurs w → ¬ x <:+ w := by
  intro w o s
  obtain ⟨y,hy,yw⟩ := FPT.exists_root g.1.1 o
  have ny : y ≠ x := by rintro rfl; exact hy g.1.2
  have a : (FPT.wk x C t).concl y ≠ none := by simpa [FPT.concl,addRoot,ny] using hy
  have b : (FPT.wk x C t).concl x ≠ none := by simp [FPT.concl,addRoot]
  exact ny ((List.suffix_or_suffix_of_suffix yw s).elim (g.2 _ _ a b) fun k => (g.2 _ _ b a k).symm)

lemma drop_clear {c : ℕ} (k : t.MarkFree) (h : ∀ w, t.Occurs w → ¬ x <:+ w) :
    t.readdress (dropCopy x c) = t := by
  rw [readdress_occ_mf k (τ := _root_.id) fun w o => ?_,readdress_id']
  exact if_neg fun s => h w o ((List.suffix_cons _ _).trans s)

lemma drop_child (d : ℕ) (l : List ℕ) : dropCopy x d (l ++ d::x) = l ++ x := drop_append x d l

/-- The common source of both sides. -/
def peak (x : Addr) (A B : Formula) (t : FPT) : FPT :=
  .un .ctr x (.and (2::x) (.and (3::x) (.wk (0::2::x) B (.wk (0::3::x) B .star))
    (.wk (1::3::x) A .star)) (.wk (1::2::x) A t))

lemma concl_none {C : Formula} (g : FGood (.wk x C t)) (l : List ℕ) : t.concl (l ++ x) = none := by
  by_contra c
  by_cases e : l ++ x = x
  · rw [e] at c; exact c g.1.2
  · exact e (g.2 x _ (by simp [FPT.concl,addRoot]) (by simpa [FPT.concl,addRoot,e] using c)
      (List.suffix_append l x)).symm

lemma peak_good (g : FGood (.wk x (.conj B A) t)) : FGood (peak x A B t) := by
  have n (l : List ℕ) : t.concl (l ++ x) = none := concl_none g l
  have n0 := n []; have n1 (i : ℕ) := n [i]; have n2 (i j : ℕ) := n [i,j]
  simp only [List.nil_append,List.cons_append] at n0 n1 n2
  have E : (peak x A B t).concl = (FPT.wk x (.conj B A) t).concl := by
    funext z
    by_cases e : z = x
    · subst e
      simp [peak,FPT.concl,unOp,andOp,andSeq,andV,addRoot,URule.fseq]
    · by_cases s : x <:+ z
      · obtain ⟨l,rfl⟩ := s
        have := n l
        simp only [peak,FPT.concl,unOp,andOp,andSeq,andV,addRoot,URule.fseq,if_neg e,this]
        split_ifs <;> simp_all [URule.digits,Inputs]
      · have n1 (i : ℕ) : z ≠ i::x := by rintro rfl; exact s (List.suffix_cons _ _)
        have n2 (i j : ℕ) : z ≠ i::j::x := by
          rintro rfl; exact s (List.suffix_append [i,j] x)
        simp [peak,FPT.concl,unOp,andOp,andSeq,andV,addRoot,URule.fseq,e,n1,n2,Inputs,URule.digits]
  refine ⟨?_,by rw [E]; exact g.2⟩
  refine ⟨⟨⟨⟨⟨trivial,?_⟩,?_⟩,⟨trivial,?_⟩,?_,?_,?_,?_,?_⟩,⟨g.1.1,?_⟩,?_,?_,?_,?_,?_⟩,?_,?_⟩
  all_goals first
    | (simp [FPT.concl,unOp,andOp,andSeq,andV,addRoot,URule.fseq,n0,n1,n2]; done)
    | (intro z
       by_cases a : z = 1::3::x
       · subst a; exact .inl (by simp [FPT.concl,addRoot])
       · refine .inr ?_; simp [FPT.concl,addRoot,a]; done)
    | (intro z
       by_cases a : z = 1::2::x
       · subst a; exact .inl (by simp [FPT.concl,andOp,addRoot])
       · by_cases s : x <:+ z
         · obtain ⟨l,rfl⟩ := s
           exact .inr (by simp [FPT.concl,addRoot,a,n l])
         · have n1 (i : ℕ) : z ≠ i::x := by rintro rfl; exact s (List.suffix_cons _ _)
           have n2 (i j : ℕ) : z ≠ i::j::x := by
             rintro rfl; exact s (List.suffix_append [i,j] x)
           exact .inl (by simp [FPT.concl,andOp,addRoot,n1,n2]))

/-- The mirror image of `peak`. -/
def peak' (x : Addr) (A B : Formula) (t : FPT) : FPT :=
  .un .ctr x (.and (2::x) (.wk (0::2::x) A t) (.and (3::x) (.wk (0::3::x) A .star)
    (.wk (1::2::x) B (.wk (1::3::x) B .star))))

lemma peak_good' (g : FGood (.wk x (.conj A B) t)) : FGood (peak' x A B t) := by
  have n (l : List ℕ) : t.concl (l ++ x) = none := concl_none g l
  have n0 := n []; have n1 (i : ℕ) := n [i]; have n2 (i j : ℕ) := n [i,j]
  simp only [List.nil_append,List.cons_append] at n0 n1 n2
  have E : (peak' x A B t).concl = (FPT.wk x (.conj A B) t).concl := by
    funext z
    by_cases e : z = x
    · subst e
      simp [peak',FPT.concl,unOp,andOp,andSeq,andV,addRoot,URule.fseq,n1]
    · by_cases s : x <:+ z
      · obtain ⟨l,rfl⟩ := s
        have := n l
        simp only [peak',FPT.concl,unOp,andOp,andSeq,andV,addRoot,URule.fseq,if_neg e,this]
        split_ifs <;> simp_all [URule.digits,Inputs]
      · have n1 (i : ℕ) : z ≠ i::x := by rintro rfl; exact s (List.suffix_cons _ _)
        have n2 (i j : ℕ) : z ≠ i::j::x := by
          rintro rfl; exact s (List.suffix_append [i,j] x)
        simp [peak',FPT.concl,unOp,andOp,andSeq,andV,addRoot,URule.fseq,e,n1,n2,Inputs,URule.digits]
  refine ⟨?_,by rw [E]; exact g.2⟩
  refine ⟨⟨⟨g.1.1,?_⟩,⟨⟨trivial,?_⟩,⟨⟨trivial,?_⟩,?_⟩,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩,?_,?_⟩
  all_goals first
    | (simp [FPT.concl,unOp,andOp,andSeq,andV,addRoot,URule.fseq,n0,n1,n2]; done)
    | (intro z
       by_cases a : z = 0::3::x
       · subst a; exact .inr (by simp [FPT.concl,addRoot])
       · refine .inl ?_; simp [FPT.concl,addRoot,a]; done)
    | (intro z
       by_cases a : z = 0::2::x
       · subst a; exact .inr (by simp [FPT.concl,andOp,addRoot])
       · by_cases s : x <:+ z
         · obtain ⟨l,rfl⟩ := s
           exact .inl (by simp [FPT.concl,addRoot,a,n l])
         · have n1 (i : ℕ) : z ≠ i::x := by rintro rfl; exact s (List.suffix_cons _ _)
           have n2 (i j : ℕ) : z ≠ i::j::x := by
             rintro rfl; exact s (List.suffix_append [i,j] x)
           exact .inr (by simp [FPT.concl,andOp,addRoot,n1,n2]))

lemma indep23 (x : Addr) : Indep (2::x) (3::x) := by
  constructor <;> intro h <;> simpa using h.eq_of_length (by simp)

lemma drop2 (x : Addr) : dropCopy x 2 (2::x) = x := drop_append x 2 []
lemma drop3 (x : Addr) : dropCopy x 3 (3::x) = x := drop_append x 3 []
lemma drop3' (x : Addr) (d : ℕ) : dropCopy x 3 (d::3::x) = d::x := drop_append x 3 [d]

lemma fww (x y : Addr) (A B : Formula) (p : FPT) :
    Fwd mf 𝓝 (.wk y B (.wk x A p)) (.wk x A (.wk y B p)) := .garbage .ww fun _ => rfl
lemma fwL (x : Addr) {y : Addr} (h : y ≠ 0::x) (A : Formula) (p q : FPT) :
    Fwd mf 𝓝 (.and x (.wk y A p) q) (.wk y A (.and x p q)) := .garbage (.wandL h) fun _ => rfl
lemma fwR (x : Addr) {y : Addr} (h : y ≠ 1::x) (A : Formula) (p q : FPT) :
    Fwd mf 𝓝 (.and x p (.wk y A q)) (.wk y A (.and x p q)) := .garbage (.wandR h) fun _ => rfl

abbrev cu (x : Addr) : Context := .un .ctr x .hole

theorem peak_left (l : RN.raw (.wipe true) ∈ 𝓝) (g : FGood (.wk x (.conj B A) t))
    (k : t.MarkFree) : Fwd mf 𝓝 (peak x A B t) (.wk x (.conj B A) t) := by
  have e : (FPT.wk (2::x) (.conj B A) t).readdress (dropCopy x 2) = .wk x (.conj B A) t := by
    simp only [FPT.readdress,drop2,drop_clear k (clear_of g)]
  have a : Fwd mf 𝓝 (.and (3::x) (.wk (0::2::x) B (.wk (0::3::x) B .star)) (.wk (1::3::x) A .star))
      (.wk (0::2::x) B (.wk (3::x) (.conj B A) .star)) :=
    (fwL (y := 0::2::x) (3::x) (by simp) _ _ _).trans
      ((Fwd.wipe true l).ctx (.wk (0::2::x) B .hole) trivial)
  refine (a.ctx (.un .ctr x (.andL (2::x) .hole (.wk (1::2::x) A t))) ⟨trivial,k⟩).trans ?_
  refine ((fww (3::x) (0::2::x) (.conj B A) B .star).ctx
    (.un .ctr x (.andL (2::x) .hole (.wk (1::2::x) A t))) ⟨trivial,k⟩).trans ?_
  refine ((fwL (y := 3::x) (2::x) (by simp) _ _ _).ctx (cu x) trivial).trans ?_
  refine ((Fwd.wipe true l).ctx (.un .ctr x (.wk (3::x) (.conj B A) .hole)) trivial).trans ?_
  have := Fwd.garbage (mf := mf) (𝓝 := 𝓝) (.o2 (x := x) (A := .conj B A)
    (p := .wk (2::x) (.conj B A) t) (.inr ⟨rfl,rfl⟩)) (fun _ => by
      rw [e]; rfl)
  rw [e] at this
  exact this

theorem peak_right (l : RN.raw (.wipe true) ∈ 𝓝) (g : FGood (.wk x (.conj B A) t))
    (k : t.MarkFree) :
    Fwd mf 𝓝 (peak x A B t) (.and x (.wk (0::x) B t) (.wk (1::x) A .star)) := by
  have e : (FPT.and (3::x) (.wk (0::3::x) B t) (.wk (1::3::x) A .star)).readdress (dropCopy x 3) =
      .and x (.wk (0::x) B t) (.wk (1::x) A .star) := by
    simp only [FPT.readdress,drop3,drop3',drop_clear k (clear_of g)]
  intro h
  have r : Fwd mf 𝓝 (peak x A B t) (.un .ctr x (.and (3::x) (.and (2::x)
      (.wk (0::2::x) B (.wk (0::3::x) B .star)) (.wk (1::2::x) A t)) (.wk (1::3::x) A .star))) :=
    (Fwd.rot (.aa00 (indep23 x) (by simp [FPT.concl,addRoot]) h.un)
      (fun _ => by simp [fMixes])).ctx (cu x) trivial
  have a : Fwd mf 𝓝 (.and (2::x) (.wk (0::2::x) B (.wk (0::3::x) B .star)) (.wk (1::2::x) A t))
      (.wk (2::x) (.conj B A) (.wk (0::3::x) B t)) :=
    ((fww (0::3::x) (0::2::x) B B .star).ctx (.andL (2::x) .hole (.wk (1::2::x) A t)) ⟨trivial,k⟩).trans
      ((fwL (y := 0::3::x) (2::x) (by simp) _ _ _).trans
        (((Fwd.wipe true l).ctx (.wk (0::3::x) B .hole) trivial).trans
          (fww (2::x) (0::3::x) (.conj B A) B t)))
  refine (r.trans ((a.ctx (.un .ctr x (.andL (3::x) .hole (.wk (1::3::x) A .star)))
    ⟨trivial,trivial⟩).trans (((fwL (y := 2::x) (3::x) (by simp) _ _ _).ctx (cu x)
      trivial).trans ?_))) h
  have := Fwd.garbage (mf := mf) (𝓝 := 𝓝) (.o2 (x := x) (A := .conj B A)
    (p := .and (3::x) (.wk (0::3::x) B t) (.wk (1::3::x) A .star)) (.inl ⟨rfl,rfl⟩)) (fun _ => by
      rw [e]; rfl)
  rw [e] at this
  exact this

theorem peak_right' (l : RN.raw (.wipe false) ∈ 𝓝) (g : FGood (.wk x (.conj A B) t))
    (k : t.MarkFree) : Fwd mf 𝓝 (peak' x A B t) (.wk x (.conj A B) t) := by
  have e : (FPT.wk (2::x) (.conj A B) t).readdress (dropCopy x 2) = .wk x (.conj A B) t := by
    simp only [FPT.readdress,drop2,drop_clear k (clear_of g)]
  have a : Fwd mf 𝓝 (.and (3::x) (.wk (0::3::x) A .star) (.wk (1::2::x) B (.wk (1::3::x) B .star)))
      (.wk (1::2::x) B (.wk (3::x) (.conj A B) .star)) :=
    (fwR (y := 1::2::x) (3::x) (by simp) _ _ _).trans
      ((Fwd.wipe false l).ctx (.wk (1::2::x) B .hole) trivial)
  refine (a.ctx (.un .ctr x (.andR (2::x) (.wk (0::2::x) A t) .hole)) ⟨k,trivial⟩).trans ?_
  refine ((fww (3::x) (1::2::x) (.conj A B) B .star).ctx
    (.un .ctr x (.andR (2::x) (.wk (0::2::x) A t) .hole)) ⟨k,trivial⟩).trans ?_
  refine ((fwR (y := 3::x) (2::x) (by simp) _ _ _).ctx (cu x) trivial).trans ?_
  refine ((Fwd.wipe false l).ctx (.un .ctr x (.wk (3::x) (.conj A B) .hole)) trivial).trans ?_
  have := Fwd.garbage (mf := mf) (𝓝 := 𝓝) (.o2 (x := x) (A := .conj A B)
    (p := .wk (2::x) (.conj A B) t) (.inr ⟨rfl,rfl⟩)) (fun _ => by
      rw [e]; rfl)
  rw [e] at this
  exact this

theorem peak_left' (l : RN.raw (.wipe false) ∈ 𝓝) (g : FGood (.wk x (.conj A B) t))
    (k : t.MarkFree) :
    Fwd mf 𝓝 (peak' x A B t) (.and x (.wk (0::x) A .star) (.wk (1::x) B t)) := by
  have e : (FPT.and (3::x) (.wk (0::3::x) A .star) (.wk (1::3::x) B t)).readdress (dropCopy x 3) =
      .and x (.wk (0::x) A .star) (.wk (1::x) B t) := by
    simp only [FPT.readdress,drop3,drop3',drop_clear k (clear_of g)]
  intro h
  have r : Fwd mf 𝓝 (peak' x A B t) (.un .ctr x (.and (3::x) (.wk (0::3::x) A .star) (.and (2::x)
      (.wk (0::2::x) A t) (.wk (1::2::x) B (.wk (1::3::x) B .star))))) :=
    (Fwd.rot (.aa11 (indep23 x) (by simp [FPT.concl,addRoot]) h.un)
      (fun _ => by simp [fMixes])).ctx (cu x) trivial
  have a : Fwd mf 𝓝 (.and (2::x) (.wk (0::2::x) A t) (.wk (1::2::x) B (.wk (1::3::x) B .star)))
      (.wk (2::x) (.conj A B) (.wk (1::3::x) B t)) :=
    ((fww (1::3::x) (1::2::x) B B .star).ctx (.andR (2::x) (.wk (0::2::x) A t) .hole) ⟨k,trivial⟩).trans
      ((fwR (y := 1::3::x) (2::x) (by simp) _ _ _).trans
        (((Fwd.wipe false l).ctx (.wk (1::3::x) B .hole) trivial).trans
          (fww (2::x) (1::3::x) (.conj A B) B t)))
  refine (r.trans ((a.ctx (.un .ctr x (.andR (3::x) (.wk (0::3::x) A .star) .hole))
    ⟨trivial,trivial⟩).trans (((fwR (y := 2::x) (3::x) (by simp) _ _ _).ctx (cu x)
      trivial).trans ?_))) h
  have := Fwd.garbage (mf := mf) (𝓝 := 𝓝) (.o2 (x := x) (A := .conj A B)
    (p := .and (3::x) (.wk (0::3::x) A .star) (.wk (1::3::x) B t)) (.inl ⟨rfl,rfl⟩)) (fun _ => by
      rw [e]; simp [FPT.readdress,fMixes])
  rw [e] at this
  exact this

/-- Two results of one chain are joined in every context. -/
lemma Fwd.join (a : Fwd mf 𝓝 r p) (b : Fwd mf 𝓝 r q) (g : FGood r) (k : r.MarkFree)
    {C : Context} (kC : C.MarkFree) (h : FGood (C.plug p)) : Walk mf 𝓝 (C.plug p) (C.plug q) := by
  obtain ⟨g₁,c₁,-,w₁⟩ := a g k
  obtain ⟨-,-,-,w₂⟩ := b g k
  have h' := (plug_good C c₁ (iff_of_true g.1 g₁.1)).mpr h
  exact .trans _ _ _ (.symm _ _ (w₁ C kC h')) (w₂ C kC h')

/-- **Either removal of a dead conjunction gives the other**, without Mix. -/
theorem wipe_either (s s' : Bool) (l : RN.raw (.wipe s) ∈ 𝓝) (k : t.MarkFree) {C : Context}
    (kC : C.MarkFree) (h : FGood (C.plug (Raw.dead s' x A .star (.wk (live s' :: x) B t)))) :
    Walk mf 𝓝 (C.plug (Raw.dead s' x A .star (.wk (live s' :: x) B t)))
      (C.plug (.wk x (conjOf s' A B) t)) := by
  have g := Context.good h
  have law := Raw.law_wipe g
  have g' : FGood (.wk x (conjOf s' A B) t) := ⟨law.1,by rw [law.2.1]; exact g.2⟩
  have kd : (Raw.dead s' x A .star (.wk (live s' :: x) B t)).MarkFree := by
    cases s'
    exacts [⟨k,trivial⟩,⟨trivial,k⟩]
  by_cases e : s' = s
  · subst e; exact (Fwd.wipe s' l g kd).2.2.2 C kC h
  cases s <;> cases s' <;> simp only [reduceCtorEq,not_true_eq_false] at e
  · exact (peak_left' l g' k).join (peak_right' l g' k) (peak_good' g')
      ⟨k,trivial,trivial⟩ kC h
  · exact (peak_right l g' k).join (peak_left l g' k) (peak_good g')
      ⟨⟨trivial,trivial⟩,k⟩ kC h

end PWS.LKStar.Weak.Full.Val
