import ProofsWithoutSyntax.LKStarG11LiveMark

/-! # G11-b: the mirror images `o2b` and `o3d`

`o2a` and commutativity of contraction give `o2b`. The schemes `o3a`, `ww`, `o3b` and `o3c` give
`o3d`. So `o2b` and `o3d` are redundant in the family of 43 schemes, one at a time or together. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Syn

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Weak.Marked
open PWS.LKStar.Weak.Marked.Free
open PWS.LKStar.Weak (addRoot)

variable {p q t : MPT} {x y z : Addr} {A B : Formula} {𝓜 𝓝 : List Schema}

/-- An edge between two good proofs of one sequent without Mix and `∗`. -/
def Tie (𝓝 : List Schema) (p q : MPT) : Prop :=
  Edge 𝓝 p q ∧ (MGood p ∧ p.StarFree ∧ mMixes p = 0) ∧
    (MGood q ∧ q.StarFree ∧ mMixes q = 0) ∧ p.concl = q.concl

lemma Tie.vertex {Γ : ASeq} (h : Tie 𝓝 p q) : MixlessVertex Γ p ↔ MixlessVertex Γ q := by
  obtain ⟨-,⟨g,s,m⟩,⟨g',s',m'⟩,c⟩ := h
  constructor
  · rintro ⟨⟨⟨-,b,i⟩,-⟩,-⟩; exact ⟨⟨⟨g'.1,c.symm.trans b,i⟩,s'⟩,m'⟩
  · rintro ⟨⟨⟨-,b,i⟩,-⟩,-⟩; exact ⟨⟨⟨g.1,c.trans b,i⟩,s⟩,m⟩

/-- A family can be replaced by one whose paths join the two sides of its steps. -/
theorem FreePresents.replace (h : FreePresents 𝓜) (l : 𝓝 ⊆ mixless)
    (k : ∀ {Γ p q}, MixlessVertex Γ p → MixlessVertex Γ q → Edge 𝓜 p q →
      Relation.EqvGen (Tie 𝓝) p q) : FreePresents 𝓝 := by
  intro Γ p q hp hq mp mq
  refine ⟨fun e => ?_,fun e => ?_⟩
  · obtain ⟨a,b,m⟩ := (h Γ p q hp hq mp mq).mp e
    refine ⟨a,b,?_⟩
    generalize (⟨_,a⟩ : Subtype (MixlessVertex Γ)) = a at m
    generalize (⟨_,b⟩ : Subtype (MixlessVertex Γ)) = b at m
    induction m with
    | refl => exact .refl _
    | symm _ _ _ i => exact .symm _ _ i
    | trans _ _ _ _ _ i j => exact .trans _ _ _ i j
    | rel a b m =>
      obtain ⟨_,_,e⟩ := (MixFree.PathIn.of_eqvGen (k a.2 b.2 m) (fun s => s.vertex) a.2).map
        _root_.id (fun _ h => h) fun s => s.1
      exact e
  · exact (path_sound (fun _ h => h.1.1.good)
      (e.map _root_.id (fun _ h => h) fun m => m.mono l)).ordinary hp.good hq.good

lemma starFree_plug {C : Context} : (C.plug p).StarFree → (q.StarFree ↔ p.StarFree) →
    (C.plug q).StarFree := by
  intro h e
  induction C <;> simp_all [Context.plug,MPT.StarFree]

lemma mixes_plug {C : Context} : mMixes p = mMixes q → mMixes (C.plug p) = mMixes (C.plug q) := by
  intro e; induction C <;> simp_all [Context.plug,mMixes]

/-- A step at the root, with what is needed to use it in a context. -/
def Root (𝓝 : List Schema) (p q : MPT) : Prop :=
  Edge 𝓝 p q ∧ MGood p ∧ MGood q ∧ p.concl = q.concl ∧ (q.StarFree ↔ p.StarFree) ∧
    mMixes p = mMixes q

lemma Root.vertex {C : Context} (h : Root 𝓝 p q) (g : MGood (C.plug p))
    (s : (C.plug p).StarFree) (m : mMixes (C.plug p) = 0) : Tie 𝓝 (C.plug p) (C.plug q) := by
  obtain ⟨e,a,b,c,d,f⟩ := h
  have k := Weak.Marked.plug_concl C c
  exact ⟨e.context C,⟨g,s,m⟩,⟨⟨(Weak.Marked.plug_wf C c (iff_of_true a.1 b.1)).mp g.1,
    by rw [← k]; exact g.2⟩,starFree_plug s d,by rw [← mixes_plug f,m]⟩,k⟩

lemma Root.ctx (C : Context) (h : Root 𝓝 p q) (g : MGood (C.plug p)) :
    Root 𝓝 (C.plug p) (C.plug q) := by
  obtain ⟨e,a,b,c,d,f⟩ := h
  have k := Weak.Marked.plug_concl C c
  refine ⟨e.context C,g,⟨(Weak.Marked.plug_wf C c (iff_of_true a.1 b.1)).mp g.1,
    by rw [← k]; exact g.2⟩,k,?_,mixes_plug f⟩
  clear g k
  induction C <;> simp_all [Context.plug,MPT.StarFree]

lemma root_mirror {S : Schema} (V : Val) (θ : ℕ → MPT) (m : S ∈ 𝓝) (n : 𝓝 ⊆ mixless)
    (k : S.Legal V θ) (g : MGood (S.lhs.fill V θ))
    (s : (S.rhs.fill V θ).StarFree ↔ (S.lhs.fill V θ).StarFree)
    (x : mMixes (S.lhs.fill V θ) = mMixes (S.rhs.fill V θ)) :
    Root 𝓝 (S.lhs.fill V θ) (S.rhs.fill V θ) := by
  have l := (mixless_step S (n m) V θ k g).law g
  have g' : MGood (S.rhs.fill V θ) := ⟨l.1,by rw [l.2.1]; exact g.2⟩
  exact ⟨.scheme m ⟨.hole,_,_,⟨V,θ,k,rfl,rfl,g,g',l.2.1.symm⟩,rfl,rfl⟩,g,g',l.2.1.symm,s,x⟩

lemma legal_free {S : Schema} {V : Val} {θ : ℕ → MPT} (a : S.conds = []) (b : S.holes = free) :
    S.Legal V θ := ⟨by simp [a],fun _ _ => by rw [b]; exact fits_free⟩

lemma mixes_readdress (σ : Addr → Addr) (t : MPT) : mMixes (t.readdress σ) = mMixes t := by
  induction t <;> simp_all [MPT.readdress,mMixes]

/-- `o2b` from `o2a` and commutativity. -/
lemma o2b_from (m : s_o2a ∈ 𝓝) (n : 𝓝 ⊆ mixless) (h : MGood (.un .ctr x (.wk (3::x) A p))) :
    ∃ t, Root 𝓝 (.un .ctr x (.wk (3::x) A p)) t ∧ Root 𝓝 t (p.readdress (dropCopy x 2)) := by
  have two : commMap x (2::x) = 3::x := by
    rw [← commMap_symm_three x,Equiv.apply_symm_apply]
  have three : commMap x (3::x) = 2::x := by
    rw [← commMap_symm_two x,Equiv.apply_symm_apply]
  have hσ : ∀ y, p.Principals y → ∀ d, commMap x (d::y) = d :: commMap x y := by
    intro y hy d
    exact (Need.comm_spec h).1 y hy d
  have R := Rotation.ctrComm h
  have g := R.good
  simp only [MPT.readdress,three] at R g
  have s := (only_copy (c:=2) (.inr ⟨rfl,rfl⟩) h).1
  have s' := (only_copy (c:=3) (.inl ⟨rfl,rfl⟩) g).1
  have k := root_mirror (S := s_o2a) (mk [x] [A] []) (fil [p.readdress (commMap x)]) m n
    (legal_free rfl rfl) g (starFree_readdress _ _) (mixes_readdress _ _).symm
  refine ⟨_,⟨.perm .hole R,h,g,R.sound.2.2.concl.symm,starFree_readdress _ _,
    (mixes_readdress _ _).symm⟩,?_⟩
  change Root 𝓝 _ ((p.readdress (commMap x)).readdress (dropCopy x 3)) at k
  rw [readdress_twice] at k
  have pri (y) (o : p.Principals y) :
      (p.readdress (commMap x)).Principals (commMap x y) := by
    clear h R g s s' k hσ
    induction p <;> simp only [MPT.readdress,MPT.Principals,Equiv.apply_eq_iff_eq] at * <;> tauto
  rw [readdress_congr h.un.wk.1 (σ := dropCopy x 3 ∘ commMap x) (τ := dropCopy x 2) ?_ (drop_children h.un.wk s) ?_] at k
  · exact k
  · intro y o j
    simp only [Function.comp_apply,hσ y o j]
    exact drop_children g.un.wk s' _ (pri y o) j
  · intro z m
    change dropCopy x 3 (commMap x z) = dropCopy x 2 z
    by_cases f : x <:+ z
    · rw [s.only z m f,two]
      exact (drop_append x 3 []).trans (drop_append x 2 []).symm
    · rw [show commMap x z = z from by
        rw [Equiv.apply_eq_iff_eq_symm_apply,commMap_symm_of_not f],drop_out f,drop_out f]

/-- `o3d` from the other three rules for a weakened disjunct. -/
lemma o3d_from (a : s_o3a ∈ 𝓝) (b : s_o3b ∈ 𝓝) (c : s_o3c ∈ 𝓝) (w : s_ww ∈ 𝓝) (n : 𝓝 ⊆ mixless)
    (h : MGood (.un (.or₁ A) x (.wk (1::x) B p))) :
    ∃ t u v, Root 𝓝 t (.un (.or₁ A) x (.wk (1::x) B p)) ∧ Root 𝓝 t u ∧ Root 𝓝 u v ∧
      Root 𝓝 v (.wk x (.disj A B) p) := by
  have gt := (Small.Route.fillL h).good h
  have r₁ := root_mirror (S := s_o3a) (mk [x] [A] []) (fil [.wk (1::x) B p]) a n
    (legal_free rfl rfl) gt Iff.rfl rfl
  have r₂ := (root_mirror (S := s_ww) (mk [1::x,0::x] [B,A] []) (fil [p]) w n
    (legal_free rfl rfl) gt.un Iff.rfl rfl).ctx (.un .or₂ x .hole) gt
  have r₃ := root_mirror (S := s_o3b) (mk [x] [B] []) (fil [.wk (0::x) A p]) b n
    (legal_free rfl rfl) r₂.2.2.1 Iff.rfl rfl
  have r₄ := root_mirror (S := s_o3c) (mk [x] [A,B] []) (fil [p]) c n
    (legal_free rfl rfl) r₃.2.2.1 Iff.rfl rfl
  exact ⟨_,_,_,r₁,r₂,r₃,r₄⟩

/-- The family with `o2a` and `o3c` in place of their mirror images. -/
def mirror : List Schema :=
  [s_drop, s_o2a, s_ww, s_wun_or2, s_wun_ctr, s_wandL, s_wandR, s_o3a, s_o3b, s_o3c,
    s_m2un_or2, s_m2un_ctr, s_m2side_or2, s_m2side_ctr, s_m2wk, s_m2and, s_m2andL, s_m2andR,
    s_m3, s_flip, s_m6R, s_m6L]

theorem mirror_length : mirror.length = 22 := rfl

theorem mirror_subset : mirror ⊆ mixless := by
  simp [mirror,mixless,linear]

/-- **The mirrored family presents the same relation.** -/
theorem mirror_free_presents : FreePresents mirror := by
  refine small_free_presents.replace mirror_subset fun {Γ p q} hp hq e => ?_
  have same {S : Schema} (m : S ∈ mirror) (k : S.Step p q) : Relation.EqvGen (Tie mirror) p q :=
    .rel _ _ ⟨.scheme m k,⟨hp.1.1.good,hp.1.2,hp.2⟩,⟨hq.1.1.good,hq.1.2,hq.2⟩,
      hp.1.1.2.1.trans hq.1.1.2.1.symm⟩
  cases e with
  | perm C m =>
    exact .rel _ _ ⟨.perm C m,⟨hp.1.1.good,hp.1.2,hp.2⟩,⟨hq.1.1.good,hq.1.2,hq.2⟩,
      hp.1.1.2.1.trans hq.1.1.2.1.symm⟩
  | @scheme _ _ S m k =>
    by_cases f : S = s_o2b
    · subst f
      obtain ⟨C,l,r,⟨V,θ,w,rfl,rfl,gl,gr,c⟩,rfl,rfl⟩ := k
      obtain ⟨t,a,b⟩ := o2b_from (𝓝 := mirror) (by simp [mirror]) mirror_subset gl
      have a' := a.vertex hp.1.1.good hp.1.2 hp.2
      exact .trans _ _ _ (.rel _ _ a') (.rel _ _ (b.vertex a'.2.2.1.1 a'.2.2.1.2.1 a'.2.2.1.2.2))
    by_cases f' : S = s_o3d
    · subst f'
      obtain ⟨C,l,r,⟨V,θ,w,rfl,rfl,gl,gr,c⟩,rfl,rfl⟩ := k
      obtain ⟨t,u,v,a,b,c',d⟩ := o3d_from (𝓝 := mirror) (by simp [mirror]) (by simp [mirror])
        (by simp [mirror]) (by simp [mirror]) mirror_subset gl
      have s₀ : (C.plug t).StarFree := starFree_plug hp.1.2 a.2.2.2.2.1.symm
      have g₀ : MGood (C.plug t) := by
        have k := Weak.Marked.plug_concl C a.2.2.2.1
        exact ⟨(Weak.Marked.plug_wf C a.2.2.2.1 (iff_of_true a.2.1.1 gl.1)).mpr hp.1.1.good.1,
          by rw [k]; exact hp.1.1.good.2⟩
      have m₀ : mMixes (C.plug t) = 0 := (mixes_plug a.2.2.2.2.2).trans hp.2
      have a' := a.vertex g₀ s₀ m₀
      have b' := b.vertex g₀ s₀ m₀
      have c'' := c'.vertex b'.2.2.1.1 b'.2.2.1.2.1 b'.2.2.1.2.2
      have d' := d.vertex c''.2.2.1.1 c''.2.2.1.2.1 c''.2.2.1.2.2
      exact .trans _ _ _ (.symm _ _ (.rel _ _ a')) (.trans _ _ _ (.rel _ _ b')
        (.trans _ _ _ (.rel _ _ c'') (.rel _ _ d')))
    refine same ?_ k
    simp only [small,mirror,List.mem_cons,List.not_mem_nil,or_false] at m ⊢
    tauto

/-- `o2b` can be left out of the 43 schemes. -/
theorem o2b_redundant : Redundant FreePresents mixless s_o2b :=
  ⟨mirror,mirror_subset,by simp [mirror,s_o2b,s_drop,s_o2a,s_ww,s_wun_or2,s_wun_ctr,s_wandL,s_wandR,
    s_o3a,s_o3b,s_o3c,s_m2un_or2,s_m2un_ctr,s_m2side_or2,s_m2side_ctr,s_m2wk,s_m2and,s_m2andL,
    s_m2andR,s_m3,s_flip,s_m6R,s_m6L],mirror_free_presents⟩

/-- `o3d` can be left out of the 43 schemes. -/
theorem o3d_redundant : Redundant FreePresents mixless s_o3d :=
  ⟨mirror,mirror_subset,by simp [mirror,s_o3d,s_drop,s_o2a,s_ww,s_wun_or2,s_wun_ctr,s_wandL,s_wandR,
    s_o3a,s_o3b,s_o3c,s_m2un_or2,s_m2un_ctr,s_m2side_or2,s_m2side_ctr,s_m2wk,s_m2and,s_m2andL,
    s_m2andR,s_m3,s_flip,s_m6R,s_m6L],mirror_free_presents⟩

end PWS.LKStar.Syn
