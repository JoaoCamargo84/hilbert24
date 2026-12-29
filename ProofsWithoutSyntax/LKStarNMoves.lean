import ProofsWithoutSyntax.LKStarNStrong
noncomputable section
open scoped Classical
namespace PWS.LKStar.Weak.Full
open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Graph

variable {ι κ : Type} {t p q : FPT} {Γ : ASeq} {x y z : Addr} {A B F : Formula}

/-!
## Generators and the two orientations of O5

The direct statements in LKStarNInst use two bounded frames, hence
give StrongStep by BRep.strong. With an empty target wire type, the
two frames of O5 can instead be used in the opposite order.
-/

/-- The wire proviso is only needed for the forward orientation.
All four forms of O5 have one unchanged hole on each side, so the
two frames can be exchanged. -/
theorem Garbage.brep_either {l r : FPT} (g : Garbage l r) (h : FGood l)
    (C : Context) (mC : C.MarkFree) (ml : l.MarkFree) :
    BRep 4 (C.plug l) (C.plug r) ∨ BRep 4 (C.plug r) (C.plug l) := by
  by_cases hw : Nonempty l.Wire → Nonempty r.Wire
  · exact .inl (g.brep h C mC ml hw)
  right
  obtain ⟨w,c,a⟩ := g.law h
  have mr : r.MarkFree := by
    cases g <;> first
      | exact (markFree_readdress _ _).mpr ml
      | (cases ‹Bool› <;> simp_all [FPT.MarkFree, axAt, idAt])
      | simp_all [FPT.MarkFree]
  have hh := h.build w c
  have law : Law r l := fun _ => ⟨h.1,c.symm,a.symm⟩
  have keep : Nonempty r.Wire → Nonempty l.Wire := fun b => (hw (fun _ => b)).elim
  cases g with
  | o2 => exact (hw fun ⟨u⟩ => ⟨(FPT.readdressWire _ _).symm u⟩).elim
  | ww | wun | o3a | o3b | o3c | o3d | wmixL | wmixR | wandL | wandR | o4 =>
    exact (hw fun ⟨u⟩ => ⟨u⟩).elim
  | @o5R x y A p b n =>
    refine BRep.of_frames C
      (.wk x (.conj A (lit n b)) (.wk y (lit n (!b)) (.hole 0 none)))
      (.and x (.wk (0::x) A (.hole 0 none)) (OT.ofFPT (axAt (1::x) y n b))) (hs [p])
      rfl (by cases b <;> rfl) mC mr ml ?_ ?_ ?_ ?_ ?_ ?_ hh law keep
    all_goals cases b <;> simp [OT.InPlace, OT.idx, OT.holes, OT.rules, OT.ofFPT, axAt]
  | @o5L x y B q b n =>
    refine BRep.of_frames C
      (.wk x (.conj (lit n b) B) (.wk y (lit n (!b)) (.hole 0 none)))
      (.and x (OT.ofFPT (axAt (0::x) y n b)) (.wk (1::x) B (.hole 0 none))) (hs [q])
      rfl (by cases b <;> rfl) mC mr ml ?_ ?_ ?_ ?_ ?_ ?_ hh law keep
    all_goals cases b <;> simp [OT.InPlace, OT.idx, OT.holes, OT.rules, OT.ofFPT, axAt]
  | @o5Rid x y A D p b =>
    refine BRep.of_frames C
      (.wk x (.conj A (cond b D.dual D)) (.wk y (cond b D D.dual) (.hole 0 none)))
      (.and x (.wk (0::x) A (.hole 0 none)) (OT.ofFPT (idAt (1::x) y D b))) (hs [p])
      rfl (by cases b <;> rfl) mC mr ml ?_ ?_ ?_ ?_ ?_ ?_ hh law keep
    all_goals cases b <;> simp [OT.InPlace, OT.idx, OT.holes, OT.rules, OT.ofFPT, idAt]
  | @o5Lid x y B D q b =>
    refine BRep.of_frames C
      (.wk x (.conj (cond b D.dual D) B) (.wk y (cond b D D.dual) (.hole 0 none)))
      (.and x (OT.ofFPT (idAt (0::x) y D b)) (.wk (1::x) B (.hole 0 none))) (hs [q])
      rfl (by cases b <;> rfl) mC mr ml ?_ ?_ ?_ ?_ ?_ ?_ hh law keep
    all_goals cases b <;> simp [OT.InPlace, OT.idx, OT.holes, OT.rules, OT.ofFPT, idAt]

/-- Every Garbage move between mark-free proofs is one edge in the
fixed-target path relation. The step can be read in either direction. -/
theorem Garbage.brep_path {l r : FPT} {Γ : ASeq} (g : Garbage l r)
    (C : Context) (m : (C.plug l).MarkFree) (p : FProves (C.plug l) Γ) :
    MixFree.PathIn (fun t => FProves t Γ) (BRep 4) (C.plug l) (C.plug r) := by
  obtain ⟨mC,ml⟩ := Context.markFree_plug.mp m
  rcases Garbage.brep_either g (Context.good p.good) C mC ml with fw|bw
  · have q : FProves (C.plug r) Γ :=
      ⟨fw.structural.1.mp p.1,fw.structural.2.symm.trans p.2.1,p.2.2⟩
    exact MixFree.PathIn.single p q fw
  · have q : FProves (C.plug r) Γ :=
      ⟨bw.structural.1.mpr p.1,bw.structural.2.trans p.2.1,p.2.2⟩
    exact (MixFree.PathIn.single (ok := fun t => FProves t Γ) q p bw).symm

theorem Garbage.strong_either {l r : FPT} (g : Garbage l r) (h : FGood l)
    (C : Context) (mC : C.MarkFree) (ml : l.MarkFree) :
    StrongStep 4 (C.plug l) (C.plug r) ∨ StrongStep 4 (C.plug r) (C.plug l) :=
  (g.brep_either h C mC ml).imp BRep.strong BRep.strong

theorem Garbage.strong_chain {l r : FPT} (g : Garbage l r)
    (C : Context) (m : (C.plug l).MarkFree) (p : FProves (C.plug l) Γ) :
    StrongChain 4 Γ (C.plug l) (C.plug r) := by
  obtain ⟨mC,ml⟩ := Context.markFree_plug.mp m
  rcases g.strong_either (Context.good p.good) C mC ml with fw|bw
  · exact fw.chain p
  · have q : FProves (C.plug r) Γ :=
      ⟨bw.structural.1.mpr p.1,bw.structural.2.trans p.2.1,p.2.2⟩
    exact MixFree.PathIn.symm (bw.chain q)

theorem Rotation.strongStep {l r : FPT} (m : Rotation l r) (C : Context) (mC : C.MarkFree)
    (ml : l.MarkFree) : StrongStep 4 (C.plug l) (C.plug r) :=
  (Rotation.brep m C mC ml).strong

theorem strongStep_eConj {p q : Addr} {A B : Formula} (h : FGood (.ident p q (.conj A B)))
    (C : Context) (mC : C.MarkFree) :
    StrongStep 4 (C.plug (.ident p q (.conj A B)))
      (C.plug (.un .or₂ q (.and p (idt (0::p) (0::q) A) (idt (1::p) (1::q) B)))) :=
  (brep_eConj h C mC).strong

theorem strongStep_eDisj {p q : Addr} {A B : Formula} (h : FGood (.ident p q (.disj A B)))
    (C : Context) (mC : C.MarkFree) :
    StrongStep 4 (C.plug (.ident p q (.disj A B)))
      (C.plug (.un .or₂ p (.and q (idt (0::p) (0::q) A) (idt (1::p) (1::q) B)))) :=
  (brep_eDisj h C mC).strong

theorem strongStep_d {x : Addr} {ρ : FPT}
    (h : FGood (.un .ctr x (.un .or₂ (2::x) (.un .or₂ (3::x) ρ)))) (C : Context)
    (mC : C.MarkFree) (mρ : ρ.MarkFree) :
    StrongStep 4 (C.plug (.un .ctr x (.un .or₂ (2::x) (.un .or₂ (3::x) ρ))))
      (C.plug (.un .or₂ x (.un .ctr (0::x) (.un .ctr (1::x) (ρ.readdress (dMap x)))))) :=
  (brep_d h C mC mρ).strong

theorem Garbage.strongStep {l r : FPT} (g : Garbage l r) (h : FGood l)
    (C : Context) (mC : C.MarkFree) (ml : l.MarkFree)
    (hw : Nonempty l.Wire → Nonempty r.Wire) : StrongStep 4 (C.plug l) (C.plug r) :=
  (g.brep h C mC ml hw).strong

/-- At the bare redex the wire condition is necessary and sufficient.
This includes compound identities and both polarities of O5. -/
theorem Garbage.strongStep_iff {l r : FPT} (g : Garbage l r)
    (h : FGood l) (ml : l.MarkFree) :
    StrongStep 4 l r ↔ (Nonempty l.Wire → Nonempty r.Wire) :=
  ⟨StrongStep.wires,fun keep => g.strongStep h .hole trivial ml keep⟩

/-- The forward failure is independent of the choice of context or
decomposition, even when the reduct has no size bound. -/
theorem o5_star_not_strongStep (s : ℕ) (x y : Addr) (A : Formula) (n : ℕ) :
    ¬ StrongStep s (.and x (.wk (0::x) A .star) (axAt (1::x) y n false))
        (.wk x (.conj A (lit n false)) (.wk y (lit n true) .star)) := by
  rintro ⟨C,L,R,θ,θ',e1,e2,_,_,_,_,_,_,_,_,_,j,_⟩
  have no : (C.plug (R.fill θ')).Wire → False := by
    rw [← e2]
    exact fun w => Empty.elim w
  have w : (C.plug (L.fill θ)).Wire := by rw [← e1]; exact Sum.inr ()
  exact no (C.mapWire j w)

namespace O5Example

def l : FPT := .and [0] (.wk [0,0] (lit 0 false) .star) (axAt [1,0] [1] 1 false)
def r : FPT := .wk [0] (.conj (lit 0 false) (lit 1 false)) (.wk [1] (lit 1 true) .star)

theorem good : FGood l := by
  have support {z : Addr} (m : l.concl z ≠ none) : z = [0] ∨ z = [1] := by
    by_contra! k
    apply m
    simp [l,axAt,FPT.concl,andOp,axOp,addRoot,k.1,k.2]
    exact fun a b => ⟨a,b⟩
  constructor
  · refine ⟨⟨trivial,rfl⟩,by change ([1,0] : Addr) ≠ [1]; decide,
      by exact Option.some_ne_none _,by exact Option.some_ne_none _,
      rfl,rfl,?_⟩
    intro z
    by_cases e : z = [0,0]
    · subst z; exact .inr rfl
    · left; simp [FPT.concl,addRoot,e]
  · intro x y hx hy suff
    rcases support hx with rfl|rfl <;> rcases support hy with rfl|rfl <;>
      first
      | rfl
      | exact False.elim <| (by decide : ¬ ([0] : Addr) <:+ [1]) suff
      | exact False.elim <| (by decide : ¬ ([1] : Addr) <:+ [0]) suff

/-- A well-formed example distinguishing the directed and undirected claims. -/
theorem counterexample :
    FGood l ∧ FGood r ∧ l.concl = r.concl ∧ l.MarkFree ∧ r.MarkFree ∧
    Garbage l r ∧ Iso l r ∧ ¬ HubIso l r ∧ HubIso r l ∧
    (∀ s, ¬ StrongStep s l r) ∧ StrongStep 4 r l ∧ StrongChain 4 l.concl l r ∧
    (∀ s, ¬ BRep s l r) ∧ BRep 4 r l ∧
    MixFree.PathIn (fun a => FProves a l.concl) (BRep 4) l r := by
  have g : Garbage l r := .o5R false 1
  have ml : l.MarkFree := ⟨trivial,trivial⟩
  have mr : r.MarkFree := trivial
  obtain ⟨w,c,i⟩ := g.law good
  have n : ∀ s, ¬ BRep s l r :=
    fun s => (o5_star_not_brep s [0] [1] (lit 0 false) 1).2
  have b : BRep 4 r l :=
    (Garbage.brep_either g good .hole trivial ml).resolve_left (n 4)
  have gr := good.build w c
  refine ⟨good,gr,c.symm,ml,mr,g,i,(o5_star_not_hubIso [0] [1] (lit 0 false) 1).2,
    b.hubIso gr,(fun s => o5_star_not_strongStep s [0] [1] (lit 0 false) 1),b.strong,
    g.strong_chain .hole ml ⟨good.1,rfl,good.2⟩,n,b,?_⟩
  apply MixFree.PathIn.symm
  exact MixFree.PathIn.single ⟨w,c,good.2⟩ ⟨good.1,rfl,good.2⟩ b

end O5Example

end PWS.LKStar.Weak.Full
