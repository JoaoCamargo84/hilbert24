import ProofsWithoutSyntax.LKStarG11RawSwap
import ProofsWithoutSyntax.LKStarG11Check

/-! # G11-b: the raw schemes that are needed

`RawPresents mf 𝓜` says that the schemes `𝓜` and the fixed moves `GenMove` present equality of
combinatorial proofs on ordinary full proofs. For `mf = true` the proofs and all vertices of the
paths are Mix-free. In both readings the two exchanges and the four deletions are needed in
`mixlessRaw`. A family of exchanges and deletions alone never presents, because it relates no
ordinary proof to a proof with `∗`. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Syn

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm PWS.LKStar.Weak.Full
open PWS.LKStar.MixFree (PathIn)

/-- The vertices: mark-free proofs of one sequent, without Mix for `mf = true`. -/
def RawVert (mf : Bool) (Γ : ASeq) (t : FPT) : Prop :=
  FProves t Γ ∧ t.MarkFree ∧ (mf = true → fMixes t = 0)

/-- The family and the fixed moves `GenMove` present equality of combinatorial proofs. -/
def RawPresents (mf : Bool) (𝓜 : List RawScheme) : Prop :=
  ∀ (Γ : ASeq) (p q : FPT), FProves p Γ → FProves q Γ → p.Ordinary → q.Ordinary →
    (mf = true → fMixes p = 0) → (mf = true → fMixes q = 0) →
    (HubIso p q ↔ PathIn (RawVert mf Γ) (RawSchemeMove 𝓜) p q)

/-- The ten names. -/
inductive RN where
  | exch (s : Bool)
  | del (s β : Bool)
  | unit (s : Bool)
  | wipe (s : Bool)
  deriving DecidableEq

def RN.schema : RN → Schema
  | .exch true => r_exchT
  | .exch false => r_exchF
  | .del true β => r_delT β
  | .del false β => r_delF β
  | .unit true => r_unitL
  | .unit false => r_unitR
  | .wipe true => r_wipeT
  | .wipe false => r_wipeF

lemma RN.cases (n : RN) : n.schema ∈ rawSchemas ∨ ∃ s, n = .wipe s := by
  rcases n with s | ⟨s,β⟩ | s | s
  · cases s <;> simp [schema,rawSchemas]
  · cases s <;> cases β <;> simp [schema,rawSchemas]
  · cases s <;> simp [schema,rawSchemas]
  · exact .inr ⟨s,rfl⟩

lemma RN.bounded (n : RN) : n.schema.Bounded 5 := by
  rcases n.cases with m | ⟨s,rfl⟩
  · exact rawSchemas_bounded _ m
  · cases s
    exacts [wipe_bounded false,wipe_bounded true]
lemma RN.isRaw (n : RN) : n.schema.Raw := by
  rcases n.cases with m | ⟨s,rfl⟩
  · exact rawSchemas_raw _ m
  · cases s
    exacts [wipe_raw false,wipe_raw true]
lemma RN.sound (n : RN) : n.schema.RawSound := by
  rcases n.cases with m | ⟨s,rfl⟩
  · exact rawSchemas_sound _ m
  · cases s
    exacts [wipe_sound false,wipe_sound true]

/-- The scheme with a given name. -/
def RN.raw (n : RN) : RawScheme := n.schema.toRaw 5 n.bounded n.isRaw n.sound

theorem mixlessRaw_eq : mixlessRaw = [RN.raw (.wipe true),RN.raw (.wipe false),
    RN.raw (.exch true),RN.raw (.exch false),RN.raw (.del true true),RN.raw (.del true false),
    RN.raw (.del false true),RN.raw (.del false false),RN.raw (.unit true),RN.raw (.unit false)] := rfl

theorem rawFamily_eq : rawFamily = [RN.raw (.exch true),RN.raw (.exch false),
    RN.raw (.del true true),RN.raw (.del true false),RN.raw (.del false true),
    RN.raw (.del false false),RN.raw (.unit true),RN.raw (.unit false)] := rfl

lemma mem_mixlessRaw (n : RN) : n.raw ∈ mixlessRaw := by
  rw [mixlessRaw_eq]
  rcases n with s | ⟨s,β⟩ | s | s
  · cases s <;> simp
  · cases s <;> cases β <;> simp
  · cases s <;> simp
  · cases s <;> simp

lemma name_of {S : RawScheme} (m : S ∈ mixlessRaw) : ∃ n : RN, S = n.raw := by
  rw [mixlessRaw_eq] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with e | e | e | e | e | e | e | e | e | e <;> exact ⟨_,e⟩

/-- Some part of a family without the scheme presents. -/
abbrev RawRedundant (mf : Bool) := Redundant (RawPresents mf)
/-- No part of a family without the scheme presents. -/
abbrev RawNeeded (mf : Bool) := Needed (RawPresents mf)

end PWS.LKStar.Syn

namespace PWS.LKStar.Weak.Full.Val

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm PWS.LKStar.Syn
open PWS.LKStar.MixFree (PathIn)

variable {v : Vl} {G : Formula → Prop} {p q t : FPT} {Γ : ASeq} {𝓝 : List RawScheme} {mf : Bool}

lemma keep_step {n : RN} (cl : Closed G) (k : Keep v G n.schema) (m : n.raw.Step p q)
    (i : In G p.concl) : ev v p = ev v q := by
  obtain ⟨V,θ,C,f,rfl,rfl,g,g',c⟩ := m
  exact ev_plug C (k V.1 θ V.2 f (Context.good g) (Context.good g') (i.plug cl g.1))

lemma even_exch (s : Bool) : Even (RN.exch s).schema := by
  intro V θ
  cases s <;> simp only [RN.schema,r_exchT,r_exchF,Frame.toOT,OT.rawFill,FPT.Ordinary] <;>
    simp [OT.rawFill,FPT.Ordinary,ordinary_readdress]

lemma even_del (s β : Bool) : Even (RN.del s β).schema := by
  intro V θ
  cases s <;> simp [RN.schema,r_delT,r_delF,Frame.toOT,OT.rawFill,FPT.Ordinary]

/-- **Criterion.** If every scheme of the family keeps the values, so does every path. -/
theorem path_ev (cl : Closed G) (k : Calm v G) (sub : 𝓝 ⊆ mixlessRaw) (iG : In G Γ)
    (K : ∀ n : RN, n.raw ∈ 𝓝 → Keep v G n.schema)
    (e : PathIn (RawVert mf Γ) (RawSchemeMove 𝓝) p q) : ev v p = ev v q := by
  obtain ⟨hp,hq,e⟩ := e
  suffices ∀ x y : Subtype (RawVert mf Γ), Relation.EqvGen
      (fun a b : Subtype (RawVert mf Γ) => RawSchemeMove 𝓝 a.val b.val) x y →
      ev v x.val = ev v y.val from this _ _ e
  intro x y e
  induction e with
  | rel a b m =>
    have i : In G a.1.concl := by rw [a.2.1.2.1]; exact iG
    rcases m with ⟨S,l,m⟩ | m
    · obtain ⟨n,rfl⟩ := name_of (sub l)
      exact keep_step cl (K n l) m i
    · exact ev_gen cl k m a.2.1.good i
  | refl => rfl
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j

/-- The names of the exchanges and deletions. -/
def Core : RN → Prop
  | .exch _ | .del .. => True
  | .unit _ | .wipe _ => False

/-- **Criterion for proofs without a star.** With exchanges and deletions only, no path leaves
the proofs without a star, and there no deletion applies. -/
theorem path_plain (cl : Closed G) (k : Calm v G) (sub : 𝓝 ⊆ mixlessRaw) (iG : In G Γ)
    (l : ∀ s, SwapOK v G s)
    (K : ∀ n : RN, n.raw ∈ 𝓝 → Core n ∨ mf = true ∧ ∃ s, n = .unit s)
    (e : PathIn (RawVert mf Γ) (RawSchemeMove 𝓝) p q) (o : p.Ordinary) : ev v p = ev v q := by
  obtain ⟨hp,hq,e⟩ := e
  suffices ∀ x y : Subtype (RawVert mf Γ), Relation.EqvGen
      (fun a b : Subtype (RawVert mf Γ) => RawSchemeMove 𝓝 a.val b.val) x y →
      (x.val.Ordinary ↔ y.val.Ordinary) ∧ (x.val.Ordinary → ev v x.val = ev v y.val) from
    (this _ _ e).2 o
  intro x y e
  induction e with
  | rel a b m =>
    have i : In G a.1.concl := by rw [a.2.1.2.1]; exact iG
    rcases m with ⟨S,h,m⟩ | m
    · obtain ⟨n,rfl⟩ := name_of (sub h)
      rcases K n h with c | ⟨rfl,s,rfl⟩
      · rcases n with s | ⟨s,β⟩ | s | s
        · refine ⟨?_,fun _ => keep_step cl ?_ m i⟩
          · obtain ⟨V,θ,C,f,e,e',-⟩ := m
            rw [e,e']; exact plug_ordinary (even_exch s V.1 θ)
          · cases s
            exacts [keep_exchF (l _),keep_exchT (l _)]
        · have no : ¬ a.1.Ordinary ∧ ¬ b.1.Ordinary := by
            obtain ⟨V,θ,C,f,e,e',-⟩ := m
            rw [e,e']
            have un (C : Context) {t : FPT} (h : ¬ t.Ordinary) : ¬ (C.plug t).Ordinary := by
              induction C <;> simp_all [Context.plug,FPT.Ordinary]
            constructor <;> refine un C ?_ <;> cases s <;>
              simp [RN.raw,RN.schema,Schema.toRaw,r_delT,r_delF,Frame.toOT,OT.rawFill,FPT.Ordinary]
          exact ⟨iff_of_false no.1 no.2,fun o => (no.1 o).elim⟩
        · exact c.elim
        · exact c.elim
      · exfalso
        have z := a.2.2.2 rfl
        obtain ⟨V,θ,C,f,e,e',-⟩ := m
        rw [e] at z
        have un (C : Context) {t : FPT} (h : fMixes t ≠ 0) : fMixes (C.plug t) ≠ 0 := by
          induction C <;> simp_all [Context.plug,fMixes]
        refine un C ?_ z
        cases s <;> simp [RN.raw,RN.schema,Schema.toRaw,r_unitL,r_unitR,Frame.toOT,OT.rawFill,fMixes]
    · exact ⟨gen_ordinary m,fun _ => ev_gen cl k m a.2.1.good i⟩
  | refl => exact ⟨.rfl,fun _ => rfl⟩
  | symm _ _ _ i => exact ⟨i.1.symm,fun o => (i.2 (i.1.mpr o)).symm⟩
  | trans _ _ _ _ _ i j => exact ⟨i.1.trans j.1,fun o => (i.2 o).trans (j.2 (i.1.mp o))⟩

/-! ## Two proofs checked by the kernel -/

/-- Two Mix-free proofs without weakening of `∗`, with one combinatorial proof. -/
lemma pair_iso {n : ℕ} {a b : Weak.WPT} (e : Need.Check.same n a b = true) :
    FProves (ofW a) a.concl ∧ FProves (ofW b) a.concl ∧ HubIso (ofW a) (ofW b) := by
  obtain ⟨ha,hb,i⟩ := Need.Check.same_spec e
  have f {w : Weak.WPT} {Γ : ASeq} (h : Weak.WProves w Γ) : FProves (ofW w) Γ :=
    ⟨ofW_wf h.1,(ofW_concl h.1).trans h.2.1,h.2.2⟩
  exact ⟨f ha,f hb,(hubIso_iff_normal (f ha) (f hb) ha hb (LaxEq.refl _) (LaxEq.refl _)).mpr i⟩

theorem not_presents {n : ℕ} {a b : Weak.WPT} (e : Need.Check.same n a b = true)
    (ma : fMixes (ofW a) = 0) (mb : fMixes (ofW b) = 0)
    (no : ¬ PathIn (RawVert mf a.concl) (RawSchemeMove 𝓝) (ofW a) (ofW b)) :
    ¬ RawPresents mf 𝓝 := by
  obtain ⟨ha,hb,i⟩ := pair_iso e
  exact fun P => no ((P _ _ _ ha hb (ofW_ordinary _) (ofW_ordinary _) (fun _ => ma)
    fun _ => mb).mp i)

/-- The formulas of a sequent, read off a list. -/
lemma in_of {G : Formula → Prop} {a : Weak.WPT} (l : List Formula)
    (h : ∀ z ∈ Need.Check.keys (Weak.Marked.embed a), a.concl z ∈ l.map some)
    (k : ∀ A ∈ l, G A) : In G a.concl := fun z A e => by
  have := h z (Need.Check.mem_keys (by rw [Weak.Marked.embed_concl,e]; simp))
  rw [e] at this
  obtain ⟨B,m,f⟩ := List.mem_map.mp this
  obtain rfl := Option.some.inj f
  exact k _ m

end PWS.LKStar.Weak.Full.Val
