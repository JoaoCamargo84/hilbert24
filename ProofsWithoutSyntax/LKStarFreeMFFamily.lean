import ProofsWithoutSyntax.LKStarFreeMFCanon

/-! # A finite linear family without `∗` for Mix-free proofs

`mixless` is the family of G9a with three more linear schemes. They move conjunctions with both
principal inputs weakened. `mixless_presents`: the family presents equality of combinatorial
proofs, as G9a does. `mixless_free_presents`: for Mix-free proofs it does so by paths on which
neither Mix nor `∗` occurs.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Syn

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Weak.Marked (MPT MGood MProves mMixes)
open PWS.LKStar.Weak.Marked.FreeMF (GStep Walk)

/-- `W_x(A∧B)` passes a conjunction with weakened inputs. -/
def s_exchange : Schema :=
  ⟨.wk (v 0) (.conj (.var 0) (.var 1))
      (.and (v 1) (.wk (c 0 1) (.var 2) (.hole 0 [])) (.wk (c 1 1) (.var 3) (.hole 1 []))),
    .wk (v 1) (.conj (.var 2) (.var 3))
      (.and (v 0) (.wk (c 0 0) (.var 0) (.hole 0 [])) (.wk (c 1 0) (.var 1) (.hole 1 []))),
    [], free⟩

/-- The two premises of such a conjunction can be exchanged. -/
def s_swap : Schema :=
  ⟨.and (v 0) (.wk (c 0 0) (.var 0) (.hole 0 [])) (.wk (c 1 0) (.var 1) (.hole 1 [])),
    .and (v 0) (.wk (c 0 0) (.var 0) (.hole 1 [])) (.wk (c 1 0) (.var 1) (.hole 0 [])),
    [], free⟩

/-- A dead axiom in one premise is absorbed. -/
def s_drop : Schema :=
  ⟨.and (v 0) (.wk (c 0 0) (.var 0) (.mark (v 1) (.ax (v 1) (v 2) 0)))
      (.wk (c 1 0) (.var 1) (.hole 0 [])),
    .wk (v 0) (.conj (.var 0) (.var 1))
      (.wk (v 1) (.lit 0 false) (.wk (v 2) (.lit 0 true) (.hole 0 []))),
    [], free⟩

def mixless : List Schema := s_exchange :: s_swap :: s_drop :: linear

theorem mixless_length : mixless.length = 43 := rfl

theorem mixless_linear : ∀ S ∈ mixless, S.Linear := by
  simp only [mixless, List.forall_mem_cons]
  refine ⟨?_,?_,?_,linear_linear⟩ <;>
    (refine ⟨⟨by decide,by decide,by decide,?_⟩,by decide,by decide⟩
     intro h m e i
     simp [Frame.holes,s_exchange,s_swap,s_drop] at m
     try (rcases m with rfl | rfl)
     all_goals simp_all)

theorem mixless_starFree : ∀ S ∈ mixless, S.StarFree := by
  simp only [mixless, List.forall_mem_cons]
  refine ⟨?_,?_,?_,linear_starFree⟩ <;>
    simp [Schema.StarFree,Frame.StarFree,s_exchange,s_swap,s_drop]

theorem mixless_bounded : ∀ S ∈ mixless, S.Bounded 5 := by
  simp only [mixless, List.forall_mem_cons]
  refine ⟨?_,?_,?_,fun S k => ?_⟩
  iterate 3 exact ⟨by decide,by decide,fun _ => Nat.zero_le _⟩
  obtain ⟨a,b,d⟩ := linear_bounded S k
  exact ⟨by omega,by omega,fun i => by have := d i; omega⟩

variable {V : Val} {θ : ℕ → MPT} {p q : MPT}

theorem mixless_step : ∀ S ∈ mixless, ∀ (V : Val) (θ : ℕ → MPT), S.Legal V θ →
    MGood (S.lhs.fill V θ) → GStep (S.lhs.fill V θ) (S.rhs.fill V θ) := by
  simp only [mixless, List.forall_mem_cons]
  exact ⟨fun _ _ _ h => .exchange h,fun _ _ _ h => .swap h,fun _ _ _ h => .absorb h,
    fun S k V θ l h => .free (.rule (linear_rule S k V θ l) h)⟩

theorem mixless_sound : ∀ S ∈ mixless, S.Sound := by
  rintro S k _ _ ⟨V,θ,l,rfl,rfl,g,-,-⟩
  exact ((mixless_step S k V θ l g).law g).2.2

lemma root_mixless {S : Schema} (V : Val) (θ : ℕ → MPT) (m : S ∈ mixless) (k : S.Legal V θ)
    (g : MGood (S.lhs.fill V θ)) : Edge mixless (S.lhs.fill V θ) (S.rhs.fill V θ) := by
  have l := (mixless_step S m V θ k g).law g
  exact .scheme m ⟨.hole,_,_,⟨V,θ,k,rfl,rfl,g,⟨l.1,by rw [l.2.1]; exact g.2⟩,l.2.1.symm⟩,rfl,rfl⟩

lemma Edge.mono {𝓜 𝓝 : List Schema} (h : 𝓜 ⊆ 𝓝) (m : Edge 𝓜 p q) : Edge 𝓝 p q := by
  cases m with
  | scheme k m => exact .scheme (h k) m
  | perm C m => exact .perm C m

lemma Edge.context {𝓜 : List Schema} (C : Weak.Marked.Context) (m : Edge 𝓜 p q) :
    Edge 𝓜 (C.plug p) (C.plug q) := by
  cases m with
  | scheme k m =>
    obtain ⟨D,l,r,m,rfl,rfl⟩ := m
    refine .scheme k ⟨Weak.Marked.Raw.comp C D,l,r,m,?_,?_⟩ <;>
      exact (Weak.Marked.Raw.plug_comp _ _ _).symm
  | perm D m =>
    rw [← Weak.Marked.Raw.plug_comp,← Weak.Marked.Raw.plug_comp]; exact .perm _ m

lemma gstep_edge (m : GStep p q) : MGood p → Edge mixless p q := by
  have leg {S : Schema} {V : Val} {θ : ℕ → MPT} (a : S.conds = []) (b : S.holes = free) :
      S.Legal V θ := ⟨by simp [a],fun _ _ => by rw [b]; exact fits_free⟩
  induction m with
  | free m => exact fun h => (step_edge m h).mono fun _ k => by simp [mixless,k]
  | @exchange x y A B D E p q h =>
    exact fun _ => root_mixless (S:=s_exchange) (mk [x,y] [A,B,D,E] []) (fil [p,q])
      (by simp [mixless]) (leg rfl rfl) h
  | @swap x A B p q h =>
    exact fun _ => root_mixless (S:=s_swap) (mk [x] [A,B] []) (fil [p,q])
      (by simp [mixless]) (leg rfl rfl) h
  | @absorb x a b A B n p h =>
    exact fun _ => root_mixless (S:=s_drop) (mk [x,a,b] [A,B] [n]) (fil [p])
      (by simp [mixless]) (leg rfl rfl) h
  | ctx C _ i => exact fun h => (i (Weak.Marked.Context.good h)).context C

lemma edge_law (m : Edge mixless p q) : Weak.Marked.Law p q := by
  cases m with
  | scheme k m =>
    obtain ⟨C,_,_,⟨V,θ,l,rfl,rfl,g,-,-⟩,rfl,rfl⟩ := m
    exact ((mixless_step _ k V θ l g).law).context C
  | perm C m => exact (Weak.Marked.law_rot m).context C

/-- Paths of the family are sound, with or without Mix. -/
lemma path_sound {P : MPT → Prop} (h : ∀ t, P t → MGood t)
    (k : MixFree.PathIn P (Edge mixless) p q) : Weak.Marked.Iso p q := by
  obtain ⟨ha,hb,k⟩ := k
  suffices ∀ a b : Subtype P, Relation.EqvGen (fun a b : Subtype P => Edge mixless a.val b.val)
      a b → Weak.Marked.Iso a.val b.val from this _ _ k
  intro a b k
  induction k with
  | rel a _ m => exact (edge_law m (h _ a.2)).2.2
  | refl => exact Weak.Marked.Iso.refl _
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j

/-- The larger family still presents equality when Mix is allowed. -/
theorem mixless_presents : Presents mixless := by
  intro Γ p q hp hq
  refine ⟨fun e => ((linear_presents Γ p q hp hq).mp e).map _root_.id (fun _ h => h)
    fun m => m.mono fun _ k => by simp [mixless,k],fun k => ?_⟩
  exact (path_sound (fun _ h => h.1.good) k).ordinary hp.good hq.good

/-- A vertex without Mix and without `∗`. -/
def MixlessVertex (Γ : ASeq) (t : MPT) : Prop :=
  Weak.Marked.Free.FreeVertex Γ t ∧ mMixes t = 0

/-- The family presents equality of Mix-free proofs by Mix-free paths without `∗`. -/
def FreePresents (𝓜 : List Schema) : Prop :=
  ∀ (Γ : ASeq) (p q : Weak.WPT), Weak.WProves p Γ → Weak.WProves q Γ →
    MixFree.wMixes p = 0 → MixFree.wMixes q = 0 →
    (Weak.HubIso p q ↔ MixFree.PathIn (MixlessVertex Γ) (Edge 𝓜)
      (Weak.Marked.embed p) (Weak.Marked.embed q))

lemma walk_path {Γ : ASeq} (e : Walk p q) (h : MixlessVertex Γ p) :
    MixFree.PathIn (MixlessVertex Γ) (Edge mixless) p q := by
  have inv {a b : MPT} (s : GStep a b ∧ mMixes a = mMixes b) :
      MixlessVertex Γ a ↔ MixlessVertex Γ b := by
    obtain ⟨w,c⟩ := s.1.structural
    simp only [MixlessVertex,Weak.Marked.Free.FreeVertex,MProves,w,c,s.2,s.1.starFree]
  obtain ⟨ha,hb,k⟩ := MixFree.PathIn.of_eqvGen e (fun {_ _} s => inv s) h
  refine ⟨ha,hb,?_⟩
  generalize (⟨p,ha⟩ : Subtype (MixlessVertex Γ)) = a at k
  generalize (⟨q,hb⟩ : Subtype (MixlessVertex Γ)) = b at k
  induction k with
  | rel a _ m => exact .rel _ _ (gstep_edge m.1 a.2.1.1.good)
  | refl => exact .refl _
  | symm _ _ _ i => exact .symm _ _ i
  | trans _ _ _ _ _ i j => exact .trans _ _ _ i j

/-- **A finite linear family without `∗` presents equality of Mix-free proofs.** -/
theorem mixless_free_presents : FreePresents mixless := by
  intro Γ p q hp hq mp mq
  have a := Weak.Marked.embed_proves.mpr hp
  have b := Weak.Marked.embed_proves.mpr hq
  refine ⟨fun e => ?_,fun k => ?_⟩
  · have m := (Weak.Marked.mMixes_embed p).trans mp
    have i := ((Weak.Marked.theoremC hp hq).mp e).sound a.good
    exact walk_path (Weak.Marked.FreeMF.walk_of_iso a.good b.good (a.2.1.trans b.2.1.symm) i m
      ((Weak.Marked.mMixes_embed q).trans mq)) ⟨⟨a,Weak.Marked.embed_starFree _⟩,m⟩
  · exact (path_sound (fun _ h => h.1.1.good) k).ordinary hp.good hq.good

end PWS.LKStar.Syn
