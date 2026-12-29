import ProofsWithoutSyntax.LKStarUnitEGentzenPaint
import ProofsWithoutSyntax.LKStarUnitDFExcEq
import ProofsWithoutSyntax.LKStarUnitECompoundRealize

/-! Ordinary addressed endpoints, their existing Annals translation
and the equation theory. No cut is an equation. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Gentzen

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val)
open PWS.LKStar.Units.Structural.Compound Cell
open PWS.LKStar.Units.Structural.Weak.Full (FPT FProves FGood)
open PWS.LKStar.Gentzen (Shuffle)
open PWS.LKStar.Units.Image (Annals JoinOK)
open PWS.LKStar.Units.Structural.Weak.Full (ExcPath ExcEqF HubIso Iso)
open PWS.LKStar.Units.Structural.Perm (Nice)

structure Paper (Γ : ASeq) where
  tree : FPT
  proves : FProves tree Γ
  ord : tree.Ordinary

variable {Γ Δ : ASeq} {xs ys zs : List Addr} {l m : Seq}
  {p q r : Paper Γ} {a b c : Code}

def Paper.cp (p : Paper Γ) : Annals Γ := Weak.Full.toCombinatorialProof p.proves p.ord

def Related (p q : Paper Γ) := ExcPath Γ p.tree q.tree

theorem related_hub : Related p q ↔ HubIso p.tree q.tree :=
  (Weak.Full.hubIso_iff_excPath p.proves q.proves p.ord q.ord).symm

theorem related_equations : Related p q ↔ ExcEqF p.tree q.tree :=
  related_hub.trans (Weak.Full.theoremBF p.proves q.proves p.ord q.ord)

theorem related_iff : Related p q ↔ p.cp.toData.Iso q.cp.toData :=
  related_hub.trans (Weak.Full.annalsIso_iff_hubIso p.proves q.proves p.ord q.ord).symm

theorem Related.of_iso (e : Iso p.tree q.tree) : Related p q := by
  obtain ⟨_,np,lp,a⟩ := Weak.Full.normalize_exc p.proves p.ord
  obtain ⟨_,nq,lq,b⟩ := Weak.Full.normalize_exc q.proves q.ord
  exact related_hub.mpr (Weak.Full.hubIso_of_iso p.proves q.proves np nq lp lq
    (((a.sound p.proves.good).symm.trans e).trans (b.sound q.proves.good)))

theorem Related.refl (p : Paper Γ) : Related p p := related_equations.mpr (.refl _)
theorem Related.symm (e : Related p q) : Related q p :=
  related_equations.mpr (related_equations.mp e).symm
theorem Related.trans (e : Related p q) (f : Related q r) : Related p r :=
  related_equations.mpr ((related_equations.mp e).trans (related_equations.mp f))

theorem Related.context (e : Related p q) (C : Weak.Full.Context) (o : C.Ordinary)
    (h : FProves (C.plug p.tree) Δ) :
    ∃ k : FProves (C.plug q.tree) Δ,
      Related ⟨_,h,(Weak.Full.Context.ordinary_plug o).mpr p.ord⟩
        ⟨_,k,(Weak.Full.Context.ordinary_plug o).mpr q.ord⟩ := by
  have f := (related_equations.mp e).ctx C o
  refine ⟨⟨f.structural.1.mp h.1,f.structural.2.symm.trans h.2.1,h.2.2⟩,?_⟩
  exact related_equations.mpr f

theorem Paper.joins (p : Paper Γ) : JoinOK p.cp :=
  wide_test (Weak.Full.normalForm_spec p.proves p.ord).1

/-- Reading list notation at an arbitrary specified boundary. -/
structure Boundary (Γ : ASeq) (zs : List Addr) (l : Seq) : Prop where
  nice : Nice zs
  len : zs.length = l.length
  eq : table zs l = Γ

lemma boundary (n : Nice zs) (e : zs.length = l.length) :
    Boundary (table zs l) zs l := ⟨n,e,rfl⟩

lemma Boundary.enum (h : Boundary Γ zs l) : Enumerates Γ zs :=
  h.eq ▸ table_enum h.nice.nodup h.len

lemma Boundary.inc (h : Boundary Γ zs l) : Perm.Incomp Γ :=
  h.eq ▸ table_inc h.nice h.len

lemma Boundary.map (h : Boundary Γ zs l) : zs.map Γ = l.map some :=
  h.eq ▸ table_list h.nice.nodup h.len

lemma enum_nice (i : Perm.Incomp Γ) (e : Enumerates Γ zs) : Nice zs := by
  have g : ∀ z ∈ zs, Γ z ≠ none := fun z m => (e.2 z).mp m
  have d := e.1
  clear e
  induction zs with
  | nil => exact .nil
  | cons x zs ih =>
    obtain ⟨n,d⟩ := List.nodup_cons.mp d
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp g
    refine .cons ?_ (ih b d)
    intro y m
    exact ⟨fun s => n ((i x y a (b y m) s).symm ▸ m),fun s => n ((i y x (b y m) a s) ▸ m)⟩

lemma boundary_of_fit {l : Rows} (i : Perm.Incomp Γ) (e : Enumerates Γ zs)
    (t : FitsAt Γ zs l) : Boundary Γ zs (ctx l) :=
  ⟨enum_nice i e,t.length.trans (ctx_len _).symm,table_eq e t⟩

def Boundary.print (h : Boundary Γ zs l) (w : Free a l) : Paper Γ :=
  ⟨a.write zs,h.eq ▸ w.proves h.nice h.len,w.ordinary h.nice h.len⟩

lemma map_some_inj {α : Type} {u v : List α} (h : u.map some = v.map some) : u = v := by
  induction u generalizing v with
  | nil => cases v <;> first | rfl | cases h
  | cons a u ih =>
    cases v with
    | nil => cases h
    | cons b v =>
      exact congrArg₂ List.cons (Option.some.inj (List.cons.inj h).1) (ih (List.cons.inj h).2)

theorem Boundary.unique (h : Boundary Γ zs l) (g : Boundary Γ zs m) : l = m :=
  map_some_inj (h.map.symm.trans g.map)

/-- An equation between cut-free expressions in list notation. Every
readdressing gives an ordinary path at that very sequent. -/
structure Convert (l : Seq) (a b : Code) : Prop where
  src : Free a l
  dst : Free b l
  eqn : ∀ ⦃zs : List Addr⦄, Nice zs → zs.length = l.length →
    ExcEqF (a.write zs) (b.write zs)

lemma Convert.refl (h : Free a l) : Convert l a a := ⟨h,h,fun _ _ _ => .refl _⟩
lemma Convert.symm (h : Convert l a b) : Convert l b a :=
  ⟨h.dst,h.src,fun _ n e => (h.eqn n e).symm⟩
lemma Convert.trans (h : Convert l a b) (k : Convert l b c) : Convert l a c :=
  ⟨h.src,k.dst,fun _ n e => (h.eqn n e).trans (k.eqn n e)⟩
lemma Convert.path (h : Convert l a b) (u : Boundary Γ zs l) :
    Related (u.print h.src) (u.print h.dst) := related_equations.mpr (h.eqn u.nice u.len)

end PWS.LKStar.Units.Structural.Gentzen
