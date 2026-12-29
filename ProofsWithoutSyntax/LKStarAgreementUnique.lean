import ProofsWithoutSyntax.LKStarAgreementNine

/-!
# Example 15: G8b has one result

The net with six links is a result of G8b, and every result is isomorphic to it.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.McKinley.Example15

open PWS.LKStar.Formula PWS.LKStar.Graph
open PWS.LKStar.Image hiding ends Rows hit blanks left right
open PWS.LKStar.Compound
open PWS.LKStar.McKinley.Colour (Ty Has HasS Keep Keeps Cuts Of)
open Perm (Val andVal Addr ASeq NetAt)
open Compound.Cell
open Gentzen (Shuffle)
open Compound.Examples (port board)

lemma act_rel {α β : Type} {P : α → β → Prop} (s : Shuffle) {l : List α} {m : List β}
    (h : List.Forall₂ P l m) : List.Forall₂ P (s.act l) (s.act m) := by
  induction s generalizing l m with
  | nil => exact h
  | swap =>
    cases h with
    | nil => exact .nil
    | cons a h =>
      cases h with
      | nil => exact .cons a .nil
      | cons b h => exact .cons b (.cons a h)
  | keep s ih =>
    cases h with
    | nil => exact .nil
    | cons a h => exact .cons a (ih h)
  | seq s t i j => exact j (i h)

lemma calm_L {χ : ℕ → ℕ} {x : Slot} (t : x.ty = lit 0 false) : Twin.Calm χ x := by
  refine ⟨.inl t,fun u h => ?_⟩
  cases x with
  | gap => exact (Multiset.notMem_zero _ h).elim
  | hit v =>
    obtain ⟨A,T⟩ := v
    obtain rfl : A = _ := t
    obtain ⟨_,_,rfl⟩ := toks_neg h; rfl

lemma calm_T {χ : ℕ → ℕ} {x : Slot} (t : x.ty = conj (lit 1 false) (lit 1 false)) (h : HasS χ tyT x) :
    Twin.Calm χ x := by
  cases x with
  | gap =>
    exact ⟨.inr ⟨by rw [t]; exact ⟨⟨rfl,rfl⟩,rfl,rfl⟩,fun _ h => (Multiset.notMem_zero _ h).elim⟩,
      fun _ h => (Multiset.notMem_zero _ h).elim⟩
  | hit v =>
    obtain ⟨A,T⟩ := v
    obtain rfl : A = _ := t
    refine ⟨.inr ⟨⟨⟨rfl,rfl⟩,rfl,rfl⟩,fun u m => ?_⟩,fun u m => (toks_two m).choose_spec.2.1⟩
    obtain ⟨w,n,-,e⟩ := toks_two m
    obtain ⟨_,a,b⟩ := h.has _ rfl w n
    rcases e with e|e
    · rw [a _ e]; decide
    · rw [b _ e]; decide

lemma tight_cutX : Tight (.hit (cutX 0 1 2 3 4)) := by
  refine tight_tensor (v:=inner 0 1 3 4) (w:=atom 0 true 2) ?_ (tight_atom _ _ _)
  refine ⟨fun w h => ?_,fun h => nomatch h.2⟩
  rcases Multiset.mem_add.mp h with h|h <;> cases Multiset.mem_singleton.mp h
  · exact ⟨tight_atom 0 true 0,tight_atom 1 true 3⟩
  · exact ⟨tight_atom 0 true 1,tight_atom 1 true 4⟩

lemma tight_cutY : Tight (.hit (cutY 5 6 7 8)) :=
  ⟨⟨tight_tensor (tight_atom 0 false 5) (tight_atom 0 false 6),tight_atom 1 false 7⟩,tight_atom 0 false 8⟩

lemma tight_dee : Tight (.hit (dee 5 6 7 8)) :=
  tight_tensor (v:=both (atom 0 true 5) (atom 0 true 6)) (w:=andVal (atom 1 true 7) (atom 0 true 8))
    ⟨tight_atom 0 true 5,tight_atom 0 true 6⟩ (tight_tensor (tight_atom _ _ _) (tight_atom _ _ _))

lemma half_F : Half (conj (disj (lit 0 true) (lit 0 true)) (lit 1 true)) := ⟨⟨rfl,rfl⟩,rfl⟩

/-- A root of the first net and the root that the cut makes of it. -/
def Goes (χ : ℕ → ℕ) (a b : Slot) : Prop :=
  b.ty = a.ty ∧ (∀ τ, HasS κX τ a → HasS χ τ b) ∧ (Twin.Qs a.ty → Fit a b)

/-- The cut on any presentation of the two proofs. -/
theorem coloured {l₀ l m p q : Rows} {x y : Slot}
    (hX : (Fitted (.hit (cutX 0 1 2 3 4) :: l₀) (x :: l) ∧
        List.Forall₂ (fun a b => girth b = girth a) (.hit (cutX 0 1 2 3 4) :: l₀) (x :: l)) ∧
      ∀ κ, ∃ κ', Keeps {κ} κ' (.hit (cutX 0 1 2 3 4) :: l₀) (x :: l))
    (hY : Fitted second (y :: m) ∧ ∀ κ, ∃ κ', Keeps {κ} κ' second (y :: m))
    (cl : ∀ a ∈ l₀, a = .hit (three 0 1 2) ∨ a = .hit (twin 4 3)) (e : y.ty = x.ty.dual)
    (k : Calculate forest x l y m p q) :
    ∃ χ, List.Forall₂ (Goes χ) l₀ p ∧ ∃ D, q = [D] ∧ D.ty = conj PP QP ∧ HasS χ tyD D ∧ Tight D := by
  obtain ⟨⟨fX,gX⟩,cX⟩ := hX
  have one : girth x ≤ 1 := (List.forall₂_cons.mp gX).1.le
  obtain ⟨fY,cY⟩ := hY
  obtain ⟨χX,hX⟩ := cX κX
  choose χY hY using fun b => cY (κY b)
  cases fX with | cons fx fX =>
  cases hX with | cons hx hX =>
  cases fY with | cons fy fY =>
  cases fY with | cons fd fY =>
  cases fY
  rename_i m₀
  have tx : Tight x := tight_cutX.fit fx
  have ty : Tight y := tight_cutY.fit fy
  have hxt : HasS χX tyX x := hx.2 _ fun _ h => h ▸ typed_cutX
  have ex : x.ty = F := fx.ty
  obtain ⟨χ,i,j⟩ := main_cuts _ k e {χX} (Set.range χY)
    (fun _ h => ⟨χX,rfl,Set.mem_singleton_iff.mp h ▸ hxt⟩) (by
      rintro _ ⟨b,rfl⟩
      have := hY b
      cases this with | cons h _ =>
      exact ⟨_,⟨b,rfl⟩,h.2 _ fun _ h => h ▸ typed_cutY b⟩)
  have keep := Colour.keeps_step hX i
  have R := outer_bound k (B:=conj (disj (lit 0 true) (lit 0 true)) (lit 1 true)) (n:=0) ex
    half_F e tx ty one
  have B : Rel Twin.Bound l p := by
    have hr : run forest (rank x.ty) x l y [m₀] p q := k
    cases hk : rank x.ty with
    | zero => rw [hk] at hr; exact hr.elim
    | succ r =>
    rw [hk] at hr
    cases hr with
    | erase g => cases g <;> [exact .refl _; exact rel_blanks _]
    | right _ _ g => have := g.1; rw [e,ex] at this; exact this.elim
    | left _ _ g =>
      have := Twin.sweep_twin (χ:=χX) g.2 (fine_run r) g.1 ex half_F e ty (by
        rw [stay_true,stay_quiet]
        have c : ∀ a ∈ l₀, ∀ b, Keep {κX} χX a b → Twin.Calm χX b := by
          intro a ha b h
          rcases cl a ha with rfl|rfl
          · exact calm_L h.1
          · exact calm_T h.1 (h.2 _ fun _ h => h ▸ typed_twin)
        clear * - hX c
        induction hX with
        | nil => intro x h; cases h
        | cons a _ ih =>
          exact List.forall_mem_cons.mpr ⟨c _ List.mem_cons_self _ a,
            ih fun a h => c a (List.mem_cons_of_mem _ h)⟩)
        (marks_start ⟨rfl,tx,_,_,hxt,fun _ => rfl⟩) (load_start.trans_le one)
      rwa [stay_true,stay_quiet] at this
  refine ⟨χ,?_,?_⟩
  · clear * - fX B keep
    revert keep
    induction fX generalizing p with
    | nil => cases B; exact fun _ => .nil
    | cons a _ ih =>
      intro keep
      cases B with | cons b B =>
      cases keep with | cons c keep =>
      refine .cons ⟨c.1,fun τ h => c.2 τ fun _ e => e ▸ h,fun h => a.trans (b.2 (.inr ?_))⟩ (ih B keep)
      rw [a.ty]; exact h
  · cases R with | cons r R =>
    rename_i D _
    cases R
    cases j with | cons j _ =>
    refine ⟨D,rfl,r.1.trans fd.ty,j.2 _ ?_,?_⟩
    · rintro _ ⟨b,rfl⟩
      have := hY b
      cases this with | cons _ h =>
      cases h with | cons h _ =>
      exact h.2 _ fun _ h => h ▸ typed_dee b
    · refine (tight_dee.fit fd).fit (r.2 (.inr ?_))
      rw [fd.ty]; exact fun h => nomatch h.1.1

lemma eq_singleton {vs : List Addr} (h : ∃ s : Shuffle, s.act ws = vs) : vs = ws := by
  obtain ⟨s,rfl⟩ := h
  exact List.perm_singleton.mp (s.perm ws).symm

/-- Every result of G8b on Example 15 is the net with six links. -/
theorem shows_six {X : Annals Γ} {Y : Annals Δ} {Z : Annals Ω} (vX : View X (port :: zs) first)
    (vY : View Y (port :: ws) second) (f : Compound.Frame Γ Δ Ω port port F)
    (h : Compound.Reduce f X Y Z) : ∃ t : ℕ → ℕ, Function.Injective t ∧
      View Z (zs ++ ws) (tag t six) ∧ Sound (tag t six) := by
  obtain ⟨pX,eX,-⟩ := posX.target
  obtain ⟨pY,eY,-⟩ := posY.target
  rw [Compound.forest_compatibility (vX.join pX.inc eX first_sound) (vY.join pY.inc eY second_sound)] at h
  obtain ⟨us,vs,x,l,y,m,p,q,e,d,u,s,v,t,k,w⟩ := h
  obtain ⟨σ,hσ⟩ := Derivation.tails_perm eX e
  obtain rfl := eq_singleton (Derivation.tails_perm eY d)
  subst hσ
  have vX' : View X (port :: σ.act zs) (.hit (cutX 0 1 2 3 4) :: σ.act [.hit (three 0 1 2),.hit (twin 4 3)]) :=
    Derivation.view_act vX (.keep σ)
  have sX' : Sound (.hit (cutX 0 1 2 3 4) :: σ.act [.hit (three 0 1 2),.hit (twin 4 3)]) :=
    first_sound.perm ((σ.perm _).cons _)
  have ty : y.ty = x.ty.dual := by rw [(f.tail e u.1).1,(f.swap.tail d v.1).1]
  obtain ⟨χ,g,D,rfl,tD,hD,oD⟩ := coloured (presented vX' u pX.inc e sX' s)
    (let a := presented vY v pY.inc eY second_sound t; ⟨a.1.1,a.2⟩) (fun a h => by
      have := (σ.perm ([.hit (three 0 1 2),.hit (twin 4 3)] : Rows)).mem_iff.mpr h
      simpa using this) ty k
  have so := ((Compound.run_correct _).1 k ty s t).2.2
  have g := act_rel σ.rev g
  rw [Shuffle.rev_act] at g
  have len : (σ.act zs).length = p.length := by
    have a := g.length_eq
    exact ((σ.perm zs).length_eq.symm.trans a).trans (σ.rev.perm p).length_eq.symm
  have w' := Derivation.view_act w (Derivation.beside σ.rev (σ.act zs).length .nil)
  rw [Derivation.beside_act _ _ _ _ rfl,Derivation.beside_act _ _ _ _ len.symm,Shuffle.rev_act] at w'
  have so' : Sound (σ.rev.act p ++ [D]) := so.perm ((σ.rev.perm p).append_right _)
  generalize σ.rev.act p = p' at g w' so'
  cases g with | cons a g =>
  cases g with | cons b g =>
  cases g
  obtain ⟨t,it,ht⟩ := six_of so' a.1 b.1 tD (a.2.1 _ typed_three) (b.2.1 _ typed_twin) hD
    (b.2.2 ⟨⟨rfl,rfl⟩,rfl,rfl⟩) fun v e => by subst e; exact lean_tight oD
  exact ⟨t,it,ht ▸ w',ht ▸ so'⟩

lemma live_cons {v : Val ℕ} {l : Rows} (h : Compound.AllLive l) : Compound.AllLive (.hit v :: l) :=
  List.forall_mem_cons.mpr ⟨(fun h => nomatch h),h⟩

/-- Example 15 with G8b. Both inputs are Mix-free. The results of G8b are the proofs
isomorphic to the net with six links, and this net is also a result of McKinley's strategy. -/
theorem one_result : ∃ (X : Annals Γ) (Y : Annals Δ) (Z : Annals Ω),
    View X (port :: zs) first ∧ View Y (port :: ws) second ∧ View Z (zs ++ ws) six ∧
    Atomic.StrongAt X 0 ∧ Atomic.StrongAt Y 0 ∧ Reaches port port X Y Z ∧ Nat.card Z.W = 12 ∧
    ∀ (f : Compound.Frame Γ Δ Ω port port F) (Z' : Annals Ω),
      Compound.Reduce f X Y Z' ↔ Z'.toData.Iso Z.toData := by
  obtain ⟨pX,eX,fX⟩ := posX.target
  obtain ⟨pY,eY,fY⟩ := posY.target
  obtain ⟨pZ,eZ,fZ⟩ := posZ.target
  obtain ⟨st,sZ,cZ,-⟩ := six_links
  have nil : Compound.AllLive [] := fun _ h => nomatch h
  obtain ⟨X,vX,jX⟩ := Compound.realize pX.inc eX fX first_sound
  obtain ⟨Y,vY,jY⟩ := Compound.realize pY.inc eY fY second_sound
  obtain ⟨Z,vZ,jZ⟩ := Compound.realize (l:=six) pZ.inc eZ fZ sZ
  have all (f : Compound.Frame Γ Δ Ω port port F) (Z' : Annals Ω) (h : Compound.Reduce f X Y Z') :
      Z'.toData.Iso Z.toData := by
    obtain ⟨t,it,v,-⟩ := shows_six vX vY f h
    exact v.iso (view_tag pZ.inc eZ vZ sZ it)
  refine ⟨X,Y,Z,vX,vY,vZ,strong pX eX vX first_sound jX (live_cons (live_cons (live_cons nil))) ?_,
    strong pY eY vY second_sound jY (live_cons (live_cons nil)) ?_,
    ⟨zs,ws,_,_,_,_,_,eX,eY,vX,vY,first_sound,second_sound,inputs_apart,st,vZ⟩,
    (vZ.card eZ.1 sZ).trans cZ,fun f Z' => ⟨all f Z',fun i => ?_⟩⟩
  · rw [ends_first]; rfl
  · rw [ends_second]; rfl
  · obtain ⟨V,h,-⟩ := Compound.elimination f pX pY pZ.inc jX jY
    exact h.map (iso_refl _) (iso_refl _) (iso_trans (all f V h) (iso_symm i))

end PWS.LKStar.McKinley.Example15
