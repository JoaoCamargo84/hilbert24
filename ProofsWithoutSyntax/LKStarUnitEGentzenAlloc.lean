import ProofsWithoutSyntax.LKStarUnitEGentzenSigned
import ProofsWithoutSyntax.LKStarUnitEGentzenGraft

/-! Identify the literal copy index set and the residual layout
pointwise, including the two potentially overlapping cut addresses. -/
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
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK Signing)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open PWS.LKStar.Gentzen (Shuffle)

namespace Graft

open PWS.LKStar.Units.Structural.Atomic (Port Wires Allowed allocate terms substitute compose Decodes)
open PWS.LKStar.Units.Structural.Perm (NetAt)
variable {L R : Port} {Ω : ASeq} {N : NetAt L.ι} {M : NetAt R.ι}
  {xs ys : List Addr} {x : Cell L.ι} {y : Cell R.ι} {l : Row L.ι} {m : Row R.ι}
  {f : Atomic.Frame L R Ω} {ok : Allowed L R}

def copy (L R : Port) (i : L.ι) (j : R.ι) : Wires L R :=
  if h : L.used i then .inr (⟨i,h⟩,j) else .inl ⟨i,h⟩

lemma terms_all (d : Decodes L.Γ L.g L.rows N) :
    terms (N L.x) = (Finset.univ.toList.map (Subtype.val : L.Hit → L.ι) : Multiset L.ι) := by
  refine (Multiset.Nodup.ext (Atomic.terms_spec d).1
    (Multiset.coe_nodup.mpr ((Finset.nodup_toList _).map Subtype.val_injective))).mpr ?_
  intro i
  rw [(Atomic.terms_spec d).2,Multiset.mem_coe,List.mem_map]
  exact ⟨fun h => ⟨⟨i,h⟩,by simp,rfl⟩,fun ⟨j,_,e⟩ => e ▸ j.property⟩

lemma copy_combine (a : Val R.ι) (s : List L.Hit) :
    Atomic.combineTrees a.1 (fun i => Tree.rename (copy L R i) a.1 a.2) (s.map Subtype.val) =
      Atomic.combineTrees a.1 (fun i => Atomic.grow (Atomic.fresh (D:=L.used) i) a.1 a.2) s := by
  have eq (i : L.Hit) :
      Atomic.grow (Atomic.fresh (D:=L.used) i) a.1 a.2 =
      Tree.rename (copy L R i.val) a.1 a.2 := by
    rw [← Atomic.grow_rename]
    congr 1
    funext j
    simp [Atomic.fresh,copy,i.property]
  induction s with
  | nil => rfl
  | cons i s ih => rw [List.map_cons,combine_cons,combine_cons,ih,eq]

lemma copy_slot (d : Decodes L.Γ L.g L.rows N) (y : Cell R.ι) :
    (duplicate (copy L R) (terms (N L.x)) y).val =
      y.val.bind (Atomic.copied (D:=L.used)) := by
  rcases y with A|⟨A,t⟩
  · rfl
  rw [duplicate,terms_all d,pool_list,copy_combine (L:=L) (R:=R) ⟨A,t⟩]
  simp only [Cell.val,Option.bind_some,Atomic.copied]
  cases Atomic.combineTrees A (fun i => Atomic.grow (Atomic.fresh (D:=L.used) i) A t)
    (Finset.univ : Finset L.Hit).toList <;> rfl

lemma duplicate_ty {ι κ μ : Type} (c : ι → κ → μ) (s : Multiset ι) (y : Cell κ) :
    (duplicate c s y).ty = y.ty := by
  rcases y with A|⟨A,t⟩
  · rfl
  rw [duplicate]
  cases pool (fun i => Tree.rename (c i) A t) s <;> rfl

lemma dye_ctx {ι μ : Type} (k : ι → Expansion μ) (l : Row ι) :
    ctx (l.map (dye k)) = ctx l := by
  simp [ctx,Function.comp_def,dye_ty]
lemma clone_ctx {ι κ μ : Type} (c : ι → κ → μ) (s : Multiset ι) (m : Row κ) :
    ctx (clones c s m) = ctx m := by
  simp [ctx,clones,Function.comp_def,duplicate_ty]

lemma rest_types (f : Atomic.Frame L R Ω) (a : Flat L.Γ (L.x::xs) N (x::l)) :
    xs.map Ω = (ctx l).map some := by
  refine Eq.trans ?_ (List.cons.inj a.types).2
  apply List.map_congr_left
  intro z m
  obtain ⟨h,k⟩ := (tail_enum a.enum z).mp m
  exact f.left h k

lemma allocated (f : Atomic.Frame L R Ω) (ok : Allowed L R)
    (d : Decodes L.Γ L.g L.rows N) (e : Decodes R.Γ R.g R.rows M)
    (a : Flat L.Γ (L.x::xs) N (x::l)) (b : Flat R.Γ (R.x::ys) M (y::m)) :
    Flat Ω (xs ++ ys) (substitute (allocate ok d e))
      (l.map (dye (allocate ok d e).replace) ++ clones (copy L R) (terms (N L.x)) m) := by
  refine ⟨(ofPorts f).enumerates a.enum b.enum,?_,?_⟩
  · rw [List.map_append,ctx_app,dye_ctx,clone_ctx,List.map_append,
      rest_types f a,rest_types f.swap b]
  rw [List.map_append,List.map_append]
  congr 1
  · calc
      _ = (xs.map N).map (Option.map (tint (allocate ok d e).replace)) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro z s
        obtain ⟨n,k⟩ := (tail_enum a.enum z).mp s
        simp only [Function.comp_apply,substitute,ite_eq_right n,
          Atomic.off_context e (f.apart n k),Option.bind_none,Option.or_none]
        rfl
      _ = _ := by
        rw [(List.cons.inj a.slots).2,List.map_map,List.map_map]
        apply List.map_congr_left
        intro x _; cases x <;> rfl
  · calc
      _ = (ys.map M).map (fun v => v.bind (Atomic.copied (D:=L.used))) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro z s
        obtain ⟨n,k⟩ := (tail_enum b.enum z).mp s
        simp only [Function.comp_apply,substitute,ite_eq_right n,
          Atomic.off_context d (f.swap.apart n k),Option.map_none,Option.none_or]
      _ = _ := by
        rw [(List.cons.inj b.slots).2,List.map_map,clones,List.map_map]
        exact List.map_congr_left fun y _ => (copy_slot d y).symm

end Graft

end PWS.LKStar.Units.Structural.Gentzen
