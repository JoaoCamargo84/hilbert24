import ProofsWithoutSyntax.LKStarUnitEGentzenAccurate
import ProofsWithoutSyntax.LKStarUnitEGentzenPaper
import ProofsWithoutSyntax.LKStarUnitDBridge

/-! Compare list drawings to the full Annals map. Reconstruction is
used here only to prove an equality of classes at a fixed boundary. -/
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
open PWS.LKStar.Image (iso_symm)
open PWS.LKStar.Units.Structural.Image (core_restore core_strong)
open PWS.LKStar.Units.Structural.Weak.Full (lax sem)

variable {Γ : ASeq} {zs : List Addr} {l m : Rows} {p q : Paper Γ}
  {t : Code} {N : Perm.NetAt ℕ}

lemma ink_pad (u : Boundary Γ zs (ctx l)) (d : Layout zs l N) :
    Weak.pad Γ (Perm.E N) = ink zs l := by
  have e : Enumerates (Weak.pad Γ (Perm.E N)) zs := by
    refine ⟨u.enum.1,fun z => ?_⟩
    rw [u.enum.2]
    by_cases a : Γ z = none <;> simp [Weak.pad,a]
  symm
  apply table_eq e
  let v : Option (Val ℕ) → Option (Graph ℕ) := fun a => some ((a.map graph).getD Graph.empty)
  calc
    _ = (zs.map N).map v := by
      rw [List.map_map]
      apply List.map_congr_left
      intro z m
      simp only [Weak.pad,ite_eq_right ((u.enum.2 z).mp m)]
      rfl
    _ = _ := by
      rw [d.slots,List.map_map,List.map_map]
      apply List.map_congr_left
      intro x _
      cases x <;> rfl

lemma restored {r : Perm.PT} (u : Boundary Γ zs (ctx l)) (d : Layout zs l N)
    (h : Perm.Proves r (targetOf N)) {f : r.Wire → ℕ} (i : Function.Injective f)
    (a : Perm.annotate r f = N) :
    ∃ p : Paper Γ, Draws p.tree zs l ∧ View p.cp zs l := by
  have sub (z) : r.concl z = none ∨ r.concl z = Γ z := by
    rw [h.2.1,targetOf]
    cases n : N z with
    | none => exact .inl rfl
    | some v => exact .inr (d.sub u.map n).symm
  let D := {z | Γ z ≠ none ∧ r.concl z = none}
  have fin : D.Finite := (finite_of_enum u.enum).subset fun _ m => m.1
  let w := fin.toFinset.toList
  have e : ∀ z, z ∈ w ↔ Γ z ≠ none ∧ (Weak.strong r).concl z = none := by
    intro z
    simp [w,D]
  obtain ⟨hw,b,c⟩ := Weak.restore_spec w (Finset.nodup_toList _) ((Weak.strong_wf r).mpr h.1)
    (by simpa using sub) e (f ∘ Weak.strongWire r)
  let v := Weak.restore Γ w (Weak.strong r)
  have hv : Weak.WProves v Γ := ⟨hw,b,u.inc⟩
  have k : Weak.core v = r := (core_restore Γ w _).trans (core_strong h.1)
  have z : FProves (Weak.Full.ofW v) Γ :=
    ⟨Weak.Full.ofW_wf hw,(Weak.Full.ofW_concl hw).trans b,u.inc⟩
  let p : Paper Γ := ⟨_,z,Weak.Full.ofW_ordinary v⟩
  refine ⟨p,?_,?_⟩
  · let g := (f ∘ Weak.strongWire r) ∘ Weak.restoreWire Γ w (Weak.strong r)
    have inj : Function.Injective g :=
      (i.comp (Weak.strongWire r).injective).comp (Weak.restoreWire Γ w _).injective
    rw [Weak.strong_lax,Perm.direct_eq_E h.1,a,ink_pad u d] at c
    exact ⟨g ∘ Weak.Full.ofWWire v,inj.comp (Weak.Full.ofWWire v).injective,
      (Weak.Full.ofW_lax v g).trans c⟩
  · have j := Weak.Full.toCombinatorialProof_indep z p.ord hv (Weak.Full.LaxEq.refl _)
    exact ⟨u.map,N,d,(a ▸ picture_core hv k i : Picture _ N).map (iso_symm j)⟩

theorem reference (u : Boundary Γ zs (ctx l)) (s : Sound l) :
    ∃ p : Paper Γ, Draws p.tree zs l ∧ View p.cp zs l := by
  obtain ⟨N,d⟩ := Layout.exists u.enum.1 (u.len.trans (ctx_len l))
  obtain ⟨_,r⟩ := d.ready u.enum.1 (d.incomp u.map u.inc) s
  obtain ⟨_,_,h,i,a,_⟩ := sequentialize_at r
  exact restored u d h i a

def Shows (p : Paper Γ) (zs : List Addr) (l : Rows) :=
  ∃ f : p.tree.Wire → ℕ, Function.Injective f ∧ sem p.tree f = ink zs l

theorem Draws.shows (u : Boundary Γ zs (ctx l)) (s : Sound l) (d : Draws p.tree zs l) :
    Shows p zs l := by
  obtain ⟨f,i,a⟩ := d
  refine ⟨f,i,?_⟩
  rw [Weak.Full.sem_ordinary p.ord,p.proves.2.1,a,← u.eq,ink_univ s u.enum.1 (u.len.trans
    (ctx_len l)),Weak.keep_univ]

theorem Shows.view (u : Boundary Γ zs (ctx l)) (s : Sound l) (d : Shows p zs l) :
    View p.cp zs l := by
  obtain ⟨q,k,v⟩ := reference u s
  obtain ⟨f,a,c⟩ := k.shows (p:=q) u s
  obtain ⟨g,b,e⟩ := d
  have j : Related q p := .of_iso ⟨ℕ,f,g,a,b,c.trans e.symm⟩
  exact v.map (related_iff.mp j)

theorem Paint.view (h : Paint t l) (s : Sound l) (u : Boundary Γ zs (ctx l)) :
    View (u.print h.free).cp zs l :=
  Shows.view u s (Draws.shows u s (h.draws s.nd u.nice (u.len.trans (ctx_len l))))

theorem Paint.equate {a b : Code} (h : Paint a l) (k : Paint b l) (s : Sound l) :
    Convert (ctx l) a b := by
  refine ⟨h.free,k.free,fun zs n e => ?_⟩
  have u := boundary n e
  exact related_equations.mp (related_iff.mpr ((h.view s u).iso (k.view s u)))

end PWS.LKStar.Units.Structural.Gentzen
