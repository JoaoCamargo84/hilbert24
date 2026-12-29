import ProofsWithoutSyntax.LKStarUnitESingle
import ProofsWithoutSyntax.LKStarUnitECompoundCollapse
import ProofsWithoutSyntax.LKStarUnitECopyExample
import ProofsWithoutSyntax.LKStarUnitEGentzenAgreement

/-! G7e. Twins can be removed before a cut.

The weak calculation is the full one followed by the collapse of twins.
Collapsing the premises first gives exactly the same weak results. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Compound

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val NetAt)
open PWS.LKStar.Units.Image (Site Annals JoinOK UnitOK Collapse Plain Thin collapse_exists
  collapse_self)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open Cell

variable {ι κ : Type} {Γ Δ Ω : ASeq} {i j : Addr} {A B : Formula} {zs ws : List Addr}

/-! ## Joining injective renamings -/

lemma amalgam {α : Type} {f g : α → ℕ} (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ h k : ℕ → ℕ, Function.Injective h ∧ Function.Injective k ∧ h ∘ f = k ∘ g := by
  refine ⟨fun n => if w : ∃ a, f a = n then 2 * g w.choose else 2 * n + 1,fun n => 2 * n,
    ?_,?_,?_⟩
  · intro n m e
    dsimp only at e
    split at e <;> split at e
    · rename_i p q
      have := hg (show g p.choose = g q.choose by omega)
      rw [← p.choose_spec,this,q.choose_spec]
    all_goals omega
  · intro n m e
    dsimp only at e; omega
  · funext a
    have w : ∃ b, f b = f a := ⟨a,rfl⟩
    simp only [Function.comp_apply]
    rw [dite_eq_left w,hf w.choose_spec]

theorem Akin.trans {l m k : Rows} (h : Akin l m) (h' : Akin m k) : Akin l k := by
  obtain ⟨f,g,hf,hg,e⟩ := h
  obtain ⟨f',g',hf',hg',e'⟩ := h'
  obtain ⟨u,v,hu,hv,w⟩ := amalgam hg hf'
  exact ⟨u ∘ f,v ∘ g',hu.comp hf,hv.comp hg',by
    rw [← shades_shades,e,shades_shades,w,← shades_shades,e',shades_shades]⟩

/-! ## Two listings of one proof -/

/-- Two sound rows showing one proof at the same addresses differ by the
names of their wires only. -/
theorem View.names {X : Annals Γ} {l l' : Rows} (v : View X zs l) (v' : View X zs l')
    (a : Perm.Incomp Γ) (e : Enumerates Γ zs) (s : Sound l) (s' : Sound l') :
    ∃ φ ψ : ℕ → ℕ, Function.Injective φ ∧ Function.Injective ψ ∧ tag φ l = tag ψ l' := by
  obtain ⟨N,t,d,_,_,_,p,hp,g,ig,ag,q⟩ := v.decoded a e s
  obtain ⟨N',t',d',_,_,_,p',hp',g',ig',ag',q'⟩ := v'.decoded a e s'
  have hub := (Weak.annalsIso_iff_hubIso hp hp').mp (iso_trans (iso_symm q) q')
  have perm := hub.core_perm hp.good hp'.good (hp'.2.1.trans hp.2.1.symm)
  obtain ⟨w,h⟩ := Perm.permEq_netIso perm
  obtain ⟨φ,ψ,hφ,hψ,k⟩ := amalgam ig (ig'.comp w.injective)
  refine ⟨φ,ψ,hφ,hψ,?_⟩
  have at₁ (z : Addr) : N z = (Perm.EN (Weak.core p) z).map (Val.rename g) := by
    rw [← ag]; exact Perm.annotate_comp (Weak.core p) id g z
  have at₂ (z : Addr) : N' z = (Perm.EN (Weak.core p) z).map (Val.rename g' ∘ Val.rename w) := by
    rw [← ag']
    refine (Perm.annotate_comp (Weak.core p') id g' z).trans ?_
    change (Perm.EN (Weak.core p') z).map _ = _
    rw [← h z,Option.map_map]
  have one {x x' : Slot} {z : Addr} (hx : x.val = N z) (hx' : x'.val = N' z)
      (ty : x.ty = x'.ty) : x.rename φ = x'.rename ψ := by
    rw [at₁] at hx
    rw [at₂] at hx'
    cases o : Perm.EN (Weak.core p) z with
    | none =>
      rw [o] at hx hx'
      cases x with
      | hit => cases hx
      | gap A => cases x' with
        | hit => cases hx'
        | gap B => exact congrArg gap ty
    | some y =>
      rw [o] at hx hx'
      cases x with
      | gap => cases hx
      | hit x => cases x' with
        | gap => cases hx'
        | hit x' =>
          cases Option.some.inj hx
          cases Option.some.inj hx'
          change ((hit y).rename g).rename φ = (((hit y).rename w).rename g').rename ψ
          rw [rename_twice,rename_twice,rename_twice,k]; rfl
  have go : ∀ (zs : List Addr) (l l' : Rows), zs.map N = l.map Cell.val →
      zs.map N' = l'.map Cell.val → ctx l = ctx l' → tag φ l = tag ψ l' := by
    intro zs
    induction zs with
    | nil =>
      intro l l' a b _
      cases l with
      | cons => cases a
      | nil => cases l' with
        | cons => cases b
        | nil => rfl
    | cons z zs ih =>
      intro l l' a b c
      cases l with
      | nil => cases a
      | cons x l => cases l' with
        | nil => cases b
        | cons x' l' =>
          obtain ⟨a₁,a₂⟩ := List.cons.inj a
          obtain ⟨b₁,b₂⟩ := List.cons.inj b
          obtain ⟨c₁,c₂⟩ := List.cons.inj c
          exact congrArg₂ List.cons (one a₁.symm b₁.symm c₁) (ih l l' a₂ b₂ c₂)
  refine go zs l l' d.slots d'.slots ?_
  exact List.map_injective_iff.mpr (Option.some_injective _) (t.symm.trans t')

/-- Two sound rows showing one proof at the same addresses are akin. -/
theorem View.same {X : Annals Γ} {l l' : Rows} (v : View X zs l) (v' : View X zs l')
    (a : Perm.Incomp Γ) (e : Enumerates Γ zs) (s : Sound l) (s' : Sound l') : Akin l l' := by
  obtain ⟨φ,ψ,i,j,h⟩ := v.names v' a e s s'
  have k (f : ℕ → ℕ) (m : Rows) : shades f m = shades id (tag f m) := by
    rw [shades,shades,tag,List.map_map]
    exact List.map_congr_left fun x _ => (shade_rename id f x).symm
  exact ⟨φ,ψ,i,j,(k φ l).trans ((congrArg (shades id) h).trans (k ψ l').symm)⟩

/-! ## Proofs which are equal up to twins -/

/-- X and X' have a common collapse. -/
def TwinEq (X X' : Annals Γ) : Prop := ∃ Z, Collapse X Z ∧ Collapse X' Z

variable {X X' X'' Z : Annals Γ} {Y Y' : Annals Δ} {U U' W : Annals Ω} {l l' : Rows}

lemma TwinEq.symm (h : TwinEq X X') : TwinEq X' X := h.imp fun _ => And.symm

lemma TwinEq.refl (X : Annals Γ) : TwinEq X X := (collapse_exists X).imp fun _ h => ⟨h,h⟩

lemma TwinEq.trans (h : TwinEq X X') (k : TwinEq X' X'') : TwinEq X X'' := by
  obtain ⟨Z,a,b⟩ := h
  obtain ⟨W,c,d⟩ := k
  exact ⟨W,a.map (iso_refl _) (b.unique c),d⟩

lemma TwinEq.of_iso (h : X.toData.Iso X'.toData) : TwinEq X X' := by
  obtain ⟨Z,a⟩ := collapse_exists X
  exact ⟨Z,a,a.map h (iso_refl _)⟩

/-- A proof is equal to its collapse up to twins. -/
lemma TwinEq.of_collapse (h : Collapse X Z) : TwinEq X Z :=
  ⟨Z,h,(collapse_self h.2).mpr (iso_refl _)⟩

lemma TwinEq.collapse (h : TwinEq X X') : Collapse X Z ↔ Collapse X' Z := by
  obtain ⟨W,a,b⟩ := h
  exact ⟨fun k => b.map (iso_refl _) (a.unique k),fun k => a.map (iso_refl _) (b.unique k)⟩

/-- Between proofs without twins this is isomorphism. -/
theorem twinEq_plain (p : Plain X) (q : Plain X') : TwinEq X X' ↔ X.toData.Iso X'.toData := by
  refine ⟨fun ⟨W,a,b⟩ => ?_,.of_iso⟩
  exact iso_trans ((collapse_self p).mp a) (iso_symm ((collapse_self q).mp b))

/-- The collapse of a listed proof is listed by a single row with the same
shade. -/
lemma collapse_akin (a : Perm.Incomp Γ) (e : Enumerates Γ zs) (k : Collapse X Z)
    (v : View X zs l) (s : Sound l) :
    ∃ m, View Z zs m ∧ Sound m ∧ (∀ c ∈ m, c.Single) ∧ Akin l m := by
  obtain ⟨K,m,c,g,w⟩ := (collapse_forest a e v s).mp k
  obtain ⟨t,p⟩ := choose_rows c g s.nd id
  exact ⟨m,w,c.sound g s,p,id,id,Function.injective_id,Function.injective_id,t.symm⟩

/-- Equality up to twins is equality of shades up to names. -/
theorem twinEq_iff (a : Perm.Incomp Γ) (e : Enumerates Γ zs) (v : View X zs l) (s : Sound l)
    (v' : View X' zs l') (s' : Sound l') : TwinEq X X' ↔ Akin l l' := by
  constructor
  · rintro ⟨Z,h,k⟩
    obtain ⟨m,w,o,_,p⟩ := collapse_akin a e h v s
    obtain ⟨m',w',o',_,p'⟩ := collapse_akin a e k v' s'
    exact p.trans ((w.same w' a e o o').trans p'.symm)
  · intro h
    obtain ⟨Z,k⟩ := collapse_exists X
    obtain ⟨Z',k'⟩ := collapse_exists X'
    obtain ⟨m,w,o,n,p⟩ := collapse_akin a e k v s
    obtain ⟨m',w',o',n',p'⟩ := collapse_akin a e k' v' s'
    obtain ⟨f,g,hf,hg,q⟩ := (p.symm.trans (h.trans p')).names o o' n n'
    have i := (w.rename hf).iso (q ▸ w'.rename hg)
    exact ⟨Z',k.map (iso_refl _) i,k'⟩

/-! ## Cuts between proofs with twins -/

lemma wipes_keep (n : ℕ) (l : Row ι) : wipes (List.replicate n Mask.none) l = l := by
  induction l generalizing n with
  | nil => exact wipes_empty _
  | cons x l ih => cases n with
    | zero => rfl
    | succ n => exact congrArg₂ List.cons (wipe_none x) (ih n)

/-- The full results for proofs which are equal up to twins are equal up to
twins. -/
theorem reduce_twinEq (f : Frame Γ Δ Ω i j A) (a : Target Γ) (b : Target Δ) (o : Perm.Incomp Ω)
    (hx : JoinOK X) (hx' : JoinOK X') (hy : JoinOK Y) (hy' : JoinOK Y') (kx : TwinEq X X')
    (ky : TwinEq Y Y') (r : Reduce f X Y U) : ∃ U', Reduce f X' Y' U' ∧ TwinEq U U' := by
  rw [← Gentzen.large_reduce f a b o hx hy] at r
  obtain ⟨zs,ws,x,l,y,m,p,q,e,d,u,s,v,t,k,w⟩ := r
  obtain ⟨x',l',u',s'⟩ := present_head a.inc e hx'
  obtain ⟨y',m',v',t'⟩ := present_head b.inc d hy'
  have ax := (twinEq_iff a.inc e u s u' s').mp kx
  have ay := (twinEq_iff b.inc d v t v' t').mp ky
  have g : y.ty = x.ty.dual := by rw [(f.tail e u.1).1,(f.swap.tail d v.1).1]
  obtain ⟨hx,hl⟩ := f.tail e u'.1
  obtain ⟨hy,hm⟩ := f.swap.tail d v'.1
  have g' : y'.ty = x'.ty.dual := by rw [hx,hy]
  obtain ⟨p',q',k',K⟩ := calculate_faithful k g s t (List.length_replicate (a:=Mask.none))
    (List.length_replicate (a:=Mask.none)) s' t' (by rw [wipes_keep]; exact ax)
    (by rw [wipes_keep]; exact ay)
  rw [wipes_keep,wipes_keep] at K
  obtain ⟨hp,hq,r'⟩ := calculate_safe k' g' s' t'
  obtain ⟨U',w',_⟩ := realize o (f.enumerates e d) ((hl.replace hp).app (hm.replace hq)) r'
  refine ⟨U',(Gentzen.large_reduce f a b o ‹_› ‹_›).mp
    ⟨zs,ws,x',l',y',m',p',q',e,d,u',s',v',t',k',w'⟩,?_⟩
  exact (twinEq_iff o (f.enumerates e d) w (calculate_safe k g s t).2.2 w' r').mpr K

/-- Weak results do not see twins in the premises. -/
theorem weakReduce_twinEq (f : Frame Γ Δ Ω i j A) (a : Target Γ) (b : Target Δ)
    (o : Perm.Incomp Ω) (hx : JoinOK X) (hx' : JoinOK X') (hy : JoinOK Y) (hy' : JoinOK Y')
    (kx : TwinEq X X') (ky : TwinEq Y Y') : WeakReduce f X Y W ↔ WeakReduce f X' Y' W := by
  constructor
  · rintro ⟨U,r,k⟩
    obtain ⟨U',r',t⟩ := reduce_twinEq f a b o hx hx' hy hy' kx ky r
    exact ⟨U',r',t.collapse.mp k⟩
  · rintro ⟨U,r,k⟩
    obtain ⟨U',r',t⟩ := reduce_twinEq f a b o hx' hx hy' hy kx.symm ky.symm r
    exact ⟨U',r',t.collapse.mp k⟩

/-- Twins may be removed before a cut. The weak results are the same. -/
theorem collapse_first (f : Frame Γ Δ Ω i j A) (a : Target Γ) (b : Target Δ) (o : Perm.Incomp Ω)
    (hx : JoinOK X) (hy : JoinOK Y) (kx : Collapse X X') (ky : Collapse Y Y') :
    WeakReduce f X Y W ↔ WeakReduce f X' Y' W :=
  weakReduce_twinEq f a b o hx (kx.1.join hx) hy (ky.1.join hy) (.of_collapse kx)
    (.of_collapse ky)

end PWS.LKStar.Units.Structural.Compound
