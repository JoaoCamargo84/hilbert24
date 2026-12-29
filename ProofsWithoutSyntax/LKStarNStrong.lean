import ProofsWithoutSyntax.LKStarNInst
noncomputable section
open scoped Classical
namespace PWS.LKStar.Weak.Full
open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Graph

variable {ι κ : Type} {t p q : FPT} {Γ : ASeq} {x y z : Addr} {A B F : Formula} {r : URule}

/-!
## The source bound in the remark after N2

The two fillings are independent. A surviving occurrence of a source hole
must be the actual transport of that subproof. The target may use a
different number for that occurrence. There is no rule count on R here.
The existing two-frame relation BRep has additional bounds useful for
schemes. We give the inclusion explicitly.
-/

def OT.read (θ : ℕ → FPT) (h : ℕ × Option (Addr → Addr)) : FPT :=
  (OT.hole h.1 h.2).fill θ

lemma OT.part {θ : ℕ → FPT} {h : ℕ × Option (Addr → Addr)}
    {L : OT} (m : h ∈ L.holes) : ∃ C : Context, L.fill θ = C.plug (OT.read θ h) := by
  induction L with
  | hole i f =>
    obtain rfl := List.mem_singleton.mp m
    exact ⟨.hole,rfl⟩
  | ax | ident | star => cases m
  | un r x t ih =>
    obtain ⟨C,k⟩ := ih m
    exact ⟨.un r x C,congrArg (FPT.un r x) k⟩
  | wk x A t ih =>
    obtain ⟨C,k⟩ := ih m
    exact ⟨.wk x A C,congrArg (FPT.wk x A) k⟩
  | and x t u j k =>
    rcases List.mem_append.mp m with a|a
    · obtain ⟨C,e⟩ := j a
      exact ⟨.andL x C (u.fill θ),congrArg (FPT.and x · (u.fill θ)) e⟩
    · obtain ⟨C,e⟩ := k a
      exact ⟨.andR x (t.fill θ) C,congrArg (FPT.and x (t.fill θ)) e⟩
  | mix t u j k =>
    rcases List.mem_append.mp m with a|a
    · obtain ⟨C,e⟩ := j a
      exact ⟨.mixL C (u.fill θ),congrArg (FPT.mix · (u.fill θ)) e⟩
    · obtain ⟨C,e⟩ := k a
      exact ⟨.mixR (t.fill θ) C,congrArg (FPT.mix (t.fill θ)) e⟩

lemma OT.InPlace.good {θ : ℕ → FPT} {L : OT} (i : L.InPlace) (g : FGood (L.fill θ))
    (m : (L.fill θ).MarkFree) {j : ℕ} (a : j ∈ L.idx) :
    FGood (θ j) ∧ (θ j).MarkFree := by
  obtain ⟨⟨j,b⟩,c,rfl⟩ := List.mem_map.mp a
  have e : b = none := i.2 _ c
  subst b
  obtain ⟨C,k⟩ := OT.part (θ := θ) c
  rw [k] at g m
  exact ⟨Context.good g,(Context.markFree_plug.mp m).2⟩

/-- The actual target copy has the source tree with the root cones
transported together. Identity transport covers copies left in place. -/
def Reappears (p : FPT) (R : OT) (θ' : ℕ → FPT) : Prop :=
  ∃ h ∈ R.holes, ∃ f, TMap p.concl f ∧ OT.read θ' h = transport f p

/-- S1–S3 with a bound only on the source. Well-formedness of a context
application is imposed at path vertices. -/
def StrongStep (s : ℕ) (σ σ' : FPT) : Prop :=
  ∃ (C : Context) (L R : OT) (θ θ' : ℕ → FPT),
    σ = C.plug (L.fill θ) ∧ σ' = C.plug (R.fill θ') ∧ σ.MarkFree ∧ σ'.MarkFree ∧
    L.InPlace ∧ L.rules ≤ s ∧
    (∀ i ∈ L.idx, Reappears (θ i) R θ' ∨ (θ i).width ≤ s) ∧
    (∀ i f, (i,some f) ∈ R.holes → FGood (θ' i) ∧ (θ' i).MarkFree ∧ TMap (θ' i).concl f) ∧
    FGood (L.fill θ) ∧ FGood (R.fill θ') ∧ (L.fill θ).concl = (R.fill θ').concl ∧
    HubIso (L.fill θ) (R.fill θ')

def StrongChain (s : ℕ) (Γ : ASeq) : FPT → FPT → Prop :=
  MixFree.PathIn (fun p => FProves p Γ ∧ p.MarkFree) (StrongStep s)

variable {s : ℕ}

theorem BRep.strong (b : BRep s p q) : StrongStep s p q := by
  obtain ⟨C,L,R,θ,rfl,rfl,m,n,i,k,_,keep,_,tr,g,g',c,iso⟩ := b
  refine ⟨C,L,R,θ,θ,rfl,rfl,m,n,i,k,?_,tr,g,g',c,iso⟩
  intro j a
  rcases keep j a with w|w
  · left
    obtain ⟨⟨j,b⟩,u,rfl⟩ := List.mem_map.mp w
    refine ⟨_,u,?_⟩
    cases b with
    | none =>
      obtain ⟨gj,mj⟩ := i.good g (Context.markFree_plug.mp m).2 a
      exact ⟨_root_.id,gj.2,(transport_id gj mj).symm⟩
    | some f => exact ⟨f,(tr _ _ u).2.2,rfl⟩
  · exact .inr w

theorem StrongStep.structural (b : StrongStep s p q) :
    (p.WF ↔ q.WF) ∧ p.concl = q.concl := by
  obtain ⟨C,L,R,θ,θ',rfl,rfl,_,_,_,_,_,_,g,g',c,_⟩ := b
  exact ⟨plug_wf C c (iff_of_true g.1 g'.1),plug_concl C c⟩

theorem StrongStep.hubIso (b : StrongStep s p q) (h : FGood p) : HubIso p q := by
  have w := b.structural.1.mp h.1
  obtain ⟨C,L,R,θ,θ',rfl,rfl,m,n,_,_,_,_,g,g',c,a⟩ := b
  have i := iso_of_hubIso (Context.markFree_plug.mp m).2 (Context.markFree_plug.mp n).2 a
  obtain ⟨j,_⟩ := a
  exact hubIso_of_iso_mf h.1 w m n
    (i.context C c h ((plug_good C c (iff_of_true g.1 g'.1)).mp h)) ⟨C.mapWire j⟩

theorem StrongStep.chain (b : StrongStep s p q) (h : FProves p Γ) :
    StrongChain s Γ p q := by
  have c := b.structural
  have w : FProves q Γ := ⟨c.1.mp h.1,c.2.symm.trans h.2.1,h.2.2⟩
  have a : p.MarkFree ∧ q.MarkFree := by
    obtain ⟨_,_,_,_,_,_,_,m,n,_⟩ := b
    exact ⟨m,n⟩
  exact MixFree.PathIn.single ⟨h,a.1⟩ ⟨w,a.2⟩ b

theorem StrongChain.iso (b : StrongChain s Γ p q) : Iso p q := by
  obtain ⟨hp,hq,j⟩ := b
  suffices ∀ a b : {p : FPT // FProves p Γ ∧ p.MarkFree},
      Relation.EqvGen (fun u v => StrongStep s u.val v.val) a b → Iso a.val b.val from
    this ⟨_,hp⟩ ⟨_,hq⟩ j
  intro a b e
  induction e with
  | rel u v d => exact iso_of_hubIso u.property.2 v.property.2 (d.hubIso u.property.1.good)
  | refl => exact Iso.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ i j => exact i.trans j

theorem StrongChain.hubIso (b : StrongChain s Γ p q) (op : p.Ordinary) (oq : q.Ordinary) :
    HubIso p q := by
  have i := b.iso
  obtain ⟨a,d,_⟩ := b
  exact (hubIso_iff_iso a.1 d.1 op oq).mpr i

theorem StrongStep.mono {s' : ℕ} (a : StrongStep s p q) (b : s ≤ s') :
    StrongStep s' p q := by
  obtain ⟨C,L,R,θ,θ',l,r,m,n,ip,size,holes,other⟩ := a
  exact ⟨C,L,R,θ,θ',l,r,m,n,ip,size.trans b,
    fun i hi => (holes i hi).imp_right (fun w => w.trans b),other⟩

/-- The directed condition on the local wire types also holds through
the surrounding context, even without assuming a well-formed outside. -/
theorem StrongStep.wires (a : StrongStep s p q) : Nonempty p.Wire → Nonempty q.Wire := by
  obtain ⟨C,L,R,θ,θ',rfl,rfl,_,_,_,_,_,_,_,_,_,j,_⟩ := a
  exact Nonempty.map (C.mapWire j)

end PWS.LKStar.Weak.Full
