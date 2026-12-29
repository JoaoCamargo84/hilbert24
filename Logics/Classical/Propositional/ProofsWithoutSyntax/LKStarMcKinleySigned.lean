import ProofsWithoutSyntax.LKStarMcKinleyReach
import ProofsWithoutSyntax.LKStarGentzenAlloc

/-!
# Reading a presentation by a net at the wires of the net

An Annals proof that is presented by a list of trees is signed by the wires of these trees.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.McKinley

open PWS.LKStar.Formula PWS.LKStar.Graph
open PWS.LKStar.Image hiding ends Rows hit blanks
open PWS.LKStar.Compound (Cell Row Rows Sound live ends View FitsAt Layout Picture tag usedEquiv
  label_edge label_record)
open PWS.LKStar.Gentzen.Graft (Flat)
open Perm (Val andVal Addr ASeq NetAt)
open Weak (Edge Record)

variable {Γ : ASeq} {X : Annals Γ} {zs : List Addr} {l : Rows} {ι κ : Type}

lemma lift_row {f : ι → κ} {N : NetAt ι} {M : NetAt κ} (h : ∀ z, M z = (N z).map (Val.rename f)) :
    ∀ (zs : List Addr) (l : Row κ), zs.map M = l.map Cell.val →
      ∃ l' : Row ι, l = tag f l' ∧ zs.map N = l'.map Cell.val := by
  intro zs
  induction zs with
  | nil =>
    intro l e
    cases l with
    | nil => exact ⟨[],rfl,rfl⟩
    | cons => cases e
  | cons z zs ih =>
    intro l e
    cases l with
    | nil => cases e
    | cons c l =>
      obtain ⟨a,b⟩ := List.cons.inj e
      obtain ⟨l',rfl,k⟩ := ih l b
      rw [h] at a
      cases c with
      | gap A =>
        have : N z = none := Option.map_eq_none_iff.mp a
        exact ⟨.gap A :: l',rfl,by rw [List.map_cons,k,this]; rfl⟩
      | hit v =>
        obtain ⟨w,p,q⟩ := Option.map_eq_some_iff.mp a
        subst q
        exact ⟨.hit w :: l',rfl,by rw [List.map_cons,k,p]; rfl⟩

lemma tag_ctx (f : ι → κ) (l : Row ι) : Compound.ctx (tag f l) = Compound.ctx l := by simp

/-- The wires of a presentation sign the proof, and the trees decode it. -/
theorem signed_view (hi : Perm.Incomp Γ) (en : Enumerates Γ zs) (v : View X zs l) (s : Sound l) :
    ∃ (ι : Type) (_ : Fintype ι) (d : Signing X ι) (N : NetAt ι) (l' : Row ι) (g : ι → ℕ),
      Function.Injective g ∧ Decodes d.C d.tips N ∧ Flat Γ zs N l' ∧ l = tag g l' := by
  obtain ⟨ft,N₀,lay,e₀,adj,col,rec⟩ := v
  obtain ⟨t,g,pr,inj,ann⟩ := ready_iff.mp (lay.ready en.1 (lay.incomp ft hi) s)
  subst ann
  let N : NetAt t.Wire := Perm.annotate t id
  have hN (z) : Perm.annotate t g z = (N z).map (Val.rename g) := Perm.annotate_comp t id g z
  have ty (z) : targetOf N z = targetOf (Perm.annotate t g) z := by
    unfold targetOf
    rw [hN]
    cases N z <;> rfl
  obtain ⟨name,rd⟩ : ∃ name, Ready name N :=
    ready_iff.mpr ⟨t,id,by rw [funext ty]; exact pr,Function.injective_id,rfl⟩
  have hE (z) : Perm.E (Perm.annotate t g) z = (Perm.E N z).map (Graph.rename g) := by
    unfold Perm.E
    rw [hN]
    cases N z with
    | none => rfl
    | some a => exact congrArg some (extract_rename g a.1 a.2).symm
  let e : Token t.Wire ≃ X.W := (usedEquiv pr.1 inj).trans e₀
  have adj' (u v) : Edge (Perm.E N) u v ↔ X.C.Adj (e u) (e v) :=
    (label_edge inj hE).trans (adj (usedEquiv pr.1 inj u) (usedEquiv pr.1 inj v))
  have col' (u v : Token t.Wire) : X.colouring.r (e u) (e v) ↔ u.1 = v.1 :=
    (col (usedEquiv pr.1 inj u) (usedEquiv pr.1 inj v)).symm.trans inj.eq_iff
  have rec' (u z s) : Record (Perm.E N) u z s ↔ row X.h z (e u) s :=
    (label_record inj hE).trans (rec (usedEquiv pr.1 inj u) z s)
  have typ {z a} (h : N z = some a) : Γ z = some a.1 := by
    have : Perm.annotate t g z = some (a.rename g) := by rw [hN,h]; rfl
    exact lay.sub ft this
  have rc {z a} (h : N z = some a) (u s) : recs (graph a) u s ↔ row X.h z (e u) s := by
    rw [← rec']
    constructor
    · intro k; exact ⟨graph a,by simp only [Perm.E,h]; rfl,k⟩
    · rintro ⟨k,p,q⟩
      simp only [Perm.E,h] at p
      cases p; exact q
  have lbl (u) : (X.h (e u)).label = litLabel name u := by
    obtain ⟨k,p,q⟩ := (rec' u _ _).mpr ⟨rfl,rfl⟩
    obtain ⟨a,h,-⟩ := Option.map_eq_some_iff.mp p
    have ta := typ h
    have k := (rc h u _).mpr ⟨rfl,rfl⟩
    generalize X.h (e u) = p at ta k
    obtain ⟨z,A,live,w⟩ := p
    obtain rfl : A = a.1 := Option.some.inj (live.symm.trans ta)
    exact rd.labels _ _ h _ _ k
  let d : Signing X t.Wire := ⟨name,e,lbl,col'⟩
  obtain ⟨l',rfl,sl⟩ := lift_row hN zs l lay.slots
  refine ⟨t.Wire,Fintype.ofInjective (fun i => e (i,false))
    (fun _ _ q => congrArg Prod.fst (e.injective q)),d,N,l',g,inj,⟨?_,fun z a h => typ h,?_⟩,⟨en,?_,sl⟩,rfl⟩
  · intro z
    constructor
    · intro h
      obtain ⟨a,h⟩ := Option.ne_none_iff_exists'.mp h
      obtain ⟨u,m⟩ := extract_nonempty a.1 a.2
      obtain ⟨s,k⟩ := mem_support.mp m
      exact ⟨u,((rc h u s).mp k).1⟩
    · rintro ⟨u,h⟩ n
      obtain ⟨k,p,-⟩ := (rec' u z _).mpr ⟨h,rfl⟩
      simp only [Perm.E,n] at p
      cases p
  · intro z a h
    refine ⟨funext fun u => funext fun s => propext (rc h u s),?_,?_⟩
    · have := rd.distinct.nodup z
      rwa [Perm.toksAt_of_some h] at this
    · intro u v hu hv
      refine Iff.trans ?_ (adj' u v)
      constructor
      · intro k; exact ⟨z,graph a,by simp only [Perm.E,h]; rfl,k⟩
      · rintro ⟨y,k,p,q⟩
        obtain ⟨b,h',rfl⟩ := Option.map_eq_some_iff.mp p
        have : y = z := by
          by_contra ne
          have m := (link_mem (v:=b) q).1
          have a₁ : u ∈ Perm.toksAt N y := by rw [Perm.toksAt_of_some h']; exact m
          have a₂ : u ∈ Perm.toksAt N z := by rw [Perm.toksAt_of_some h]; exact hu
          exact Multiset.disjoint_left.mp (rd.distinct.disj _ _ ne) a₁ a₂
        subst this
        rw [h] at h'
        cases h'; exact q
  · have := ft
    unfold FitsAt at this
    rwa [tag_ctx] at this

end PWS.LKStar.McKinley
