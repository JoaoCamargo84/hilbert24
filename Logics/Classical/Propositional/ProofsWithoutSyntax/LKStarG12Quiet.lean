import ProofsWithoutSyntax.LKStarG12Gather
import ProofsWithoutSyntax.LKStarUnitEGentzenPaint

/-!
# b4 · Sweeps without marks, and larger ranks

A sweep without marks only renames the wires. A calculation of rank n is also one of a larger rank.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Program.Check

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar (Path Token Graph)
open PWS.LKStar.Units (Formula)
open PWS.LKStar.Units.Structural.Perm (Val)
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Compound
open PWS.LKStar.Units.Structural.Compound.Cell
open PWS.LKStar.Units.Structural.Derivation (Figure Drawn Named inks links recs tagged tagged_draw tagged_inks
  tagged_links tagged_recs same_links same_recs)

variable {l m f d p k : Rows} {A : Formula} {F : Figure ℕ} {z x y : Slot} {R R' : Cut} {w t : Marks} {h : ℕ → ℕ}

/-! ## Renaming -/

theorem drawn_tag (i : Function.Injective h) (d : Drawn F (l.map Cell.draw)) :
    Drawn F ((tag h l).map Cell.draw) := by
  obtain ⟨G,d⟩ := d
  have inj : Function.Injective (Derivation.up h) := fun a b e => Derivation.up_inj i e
  rw [tagged_draw]
  refine ⟨Derivation.up h ∘ G,inj.comp d.inj,fun u => ?_,fun a b => ?_,fun a b => ?_,fun a s r => ?_⟩
  · rw [tagged_inks]
    constructor
    · rintro ⟨v,m,rfl⟩
      obtain ⟨a,rfl⟩ := (d.range v).mp m
      exact ⟨a,rfl⟩
    · rintro ⟨a,rfl⟩
      exact ⟨_,(d.range _).mpr ⟨a,rfl⟩,rfl⟩
  · exact (d.adj a b).trans (same_links i).symm
  · exact (d.same a b).trans i.eq_iff.symm
  · exact d.spot a s ((same_recs i).mp r)

/-! ## Sweeps without marks -/

lemma quiet_route (h : ℕ → ℕ) (e : l.Perm m) : Route (quiet l) (quiet m) (tag h l) (tag h m) := by
  let T : Slot → Ticket := fun x => ((x,false),some (x.rename h))
  have one (l : Rows) : (l.map T).filterMap Prod.snd = tag h l := by
    induction l with
    | nil => rfl
    | cons x l i => exact congrArg (List.cons (x.rename h)) i
  refine ⟨l.map T,m.map T,e.map T,?_,?_,?_,one l,one m⟩
  · intro p i
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp i
    exact ⟨rfl,ty_rename h x⟩
  · rw [List.map_map]; rfl
  · rw [List.map_map]; rfl

lemma quiet_fill (l p : Rows)
    (s : Sweep forest R A z f (quiet (p ++ (live l).map hit)) (tag h (p ++ (live l).map hit)) d) :
    Sweep forest R A z f (quiet (p ++ l)) (tag h (p ++ l)) d := by
  induction l generalizing p with
  | nil => exact s
  | cons x l ih =>
    cases x with
    | gap A => exact .perm (quiet_route h List.perm_middle.symm) (.gap A (ih p s))
    | hit v =>
      rw [live_hit,List.map_cons] at s
      simpa using ih (p ++ [hit v]) (by simpa using s)

lemma tag_blanks (h : ℕ → ℕ) (L : PWS.LKStar.Units.Seq) : tag h (blanks L) = blanks L := by
  change (L.map gap).map (Cell.rename h) = L.map gap
  rw [List.map_map]; rfl

lemma fold_blanks (L : PWS.LKStar.Units.Seq) : Fold (blanks L : Rows) (blanks L) (blanks L) := by
  induction L with
  | nil => exact .nil
  | cons A L i => exact .cons (.left (gap A)) i

lemma tag_and (h : ℕ → ℕ) (a b : Val ℕ) :
    (hit (Perm.andVal a b) : Slot).rename h = hit (Perm.andVal (a.rename h) (b.rename h)) :=
  congrArg hit (congrArg (Sigma.mk _) (rename_one _ _))

lemma quiet_tensor {a b : Val ℕ} {L M : Rows} {h h₁ h₂ : ℕ → ℕ}
    (s : Sweep forest R A z f (quiet (hit a :: L)) (tag h₁ (hit a :: L)) (blanks (ctx f)))
    (t : Sweep forest R A z f (quiet (hit b :: M)) (tag h₂ (hit b :: M)) (blanks (ctx f)))
    (e₁ : tag h (hit a :: L) = tag even (tag h₁ (hit a :: L)))
    (e₂ : tag h (hit b :: M) = tag odd (tag h₂ (hit b :: M))) :
    Sweep forest R A z f (quiet (hit (Perm.andVal a b) :: (L ++ M)))
      (tag h (hit (Perm.andVal a b) :: (L ++ M))) (blanks (ctx f)) := by
  obtain ⟨a₁,l₁⟩ := List.cons.inj e₁
  obtain ⟨a₂,l₂⟩ := List.cons.inj e₂
  have q : quiet (hit (Perm.andVal a b) :: (L ++ M)) =
      (forest.join a b,false) :: (quiet L ++ quiet M) := by
    change (_,false) :: (L ++ M).map _ = _
    rw [List.map_append]; rfl
  rw [q]
  refine .tensor (x:=(hit a).rename h₁) (y:=(hit b).rename h₂) (l:=tag h₁ L) (m:=tag h₂ M) s t ?_
  refine ⟨tag even (tag h₁ L),blanks (ctx f),tag odd (tag h₂ M),blanks (ctx f),?_,by simp,by simp,
    by simp,by simp,?_,fold_blanks _⟩
  · rw [tag_blanks,tag_blanks,← a₁,← a₂,tag_and]
    exact .join _ _ _ _
  · change (L ++ M).map _ = _
    rw [List.map_append,l₁,l₂]; rfl

lemma quiet_mix {L M : Rows} {h h₁ h₂ : ℕ → ℕ}
    (s : Sweep forest R A z f (quiet L) (tag h₁ L) (blanks (ctx f)))
    (t : Sweep forest R A z f (quiet M) (tag h₂ M) (blanks (ctx f)))
    (e₁ : tag h L = tag even (tag h₁ L)) (e₂ : tag h M = tag odd (tag h₂ M)) :
    Sweep forest R A z f (quiet (L ++ M)) (tag h (L ++ M)) (blanks (ctx f)) := by
  have q : quiet (L ++ M) = quiet L ++ quiet M := List.map_append
  rw [q]
  refine .mix s t ⟨by rw [tag_app,e₁,e₂],?_⟩
  rw [tag_blanks,tag_blanks]
  exact fold_blanks _

/-- The names of a derivation. -/
lemma names (h : ℕ → ℕ) {Γ : PWS.LKStar.Units.Seq} (p : Deriv Γ) (g : p.Wire → ℕ) :
    tag h ((vals (annotate p g)).map hit) = (vals (annotate p (h ∘ g))).map hit := by
  rw [← annotate_rename,vals_map,tag,List.map_map,List.map_map]
  rfl

lemma two_names {α β : Type} (g : α ⊕ β → ℕ) (i : Function.Injective g) {h₁ h₂ : ℕ → ℕ}
    (i₁ : Function.Injective h₁) (i₂ : Function.Injective h₂) :
    ∃ h : ℕ → ℕ, Function.Injective h ∧ h ∘ (g ∘ Sum.inl) = even ∘ (h₁ ∘ (g ∘ Sum.inl)) ∧
      h ∘ (g ∘ Sum.inr) = odd ∘ (h₂ ∘ (g ∘ Sum.inr)) := by
  refine ⟨fun n => if ∃ a, g (.inl a) = n then even (h₁ n) else odd (h₂ n),?_,?_,?_⟩
  · intro a b e
    dsimp only at e
    split_ifs at e
    · exact i₁ (inj_even e)
    · unfold even odd at e; omega
    · unfold even odd at e; omega
    · exact i₂ (inj_odd e)
  · funext a
    exact if_pos ⟨a,rfl⟩
  · funext b
    refine if_neg ?_
    rintro ⟨a,e⟩
    cases i e

lemma quiet_deriv {Γ : PWS.LKStar.Units.Seq} (p : Deriv Γ) (g : p.Wire → ℕ) (i : Function.Injective g) :
    ∃ h : ℕ → ℕ, Function.Injective h ∧ Sweep forest R A z f (quiet ((vals (annotate p g)).map hit))
      (tag h ((vals (annotate p g)).map hit)) (blanks (ctx f)) := by
  induction p with
  | one => exact ⟨id,Function.injective_id,.one (g ())⟩
  | ax a => exact ⟨id,Function.injective_id,.ax a (g ())⟩
  | ex s p ih =>
    obtain ⟨h,j,s'⟩ := ih g i
    exact ⟨h,j,.perm (quiet_route h ((exchange_vals s (annotate p g)).map hit)) s'⟩
  | or₀ B p ih =>
    obtain ⟨h,j,s⟩ := ih g i
    exact ⟨h,j,.par (.perm (quiet_route h (.swap ..)) (.gap B s))⟩
  | or₁ A p ih =>
    obtain ⟨h,j,s⟩ := ih g i
    exact ⟨h,j,.par (.gap A s)⟩
  | or₂ p ih =>
    obtain ⟨h,j,s⟩ := ih g i
    exact ⟨h,j,.par s⟩
  | @and Γ Δ B C p q l r =>
    change p.Wire ⊕ q.Wire → ℕ at g
    obtain ⟨h₁,i₁,s⟩ := l (g ∘ Sum.inl) (i.comp Sum.inl_injective)
    obtain ⟨h₂,i₂,t⟩ := r (g ∘ Sum.inr) (i.comp Sum.inr_injective)
    obtain ⟨h,j,e₁,e₂⟩ := two_names g i i₁ i₂
    refine ⟨h,j,?_⟩
    have k₁ : tag h ((vals (annotate p (g ∘ Sum.inl))).map hit) =
        tag even (tag h₁ ((vals (annotate p (g ∘ Sum.inl))).map hit)) := by
      rw [names,names,names,e₁]
    have k₂ : tag h ((vals (annotate q (g ∘ Sum.inr))).map hit) =
        tag odd (tag h₂ ((vals (annotate q (g ∘ Sum.inr))).map hit)) := by
      rw [names,names,names,e₂]
    have v : (vals (annotate (.and p q) g)).map hit =
        hit (Perm.andVal ⟨B,(annotate p (g ∘ Sum.inl)).1⟩ ⟨C,(annotate q (g ∘ Sum.inr)).1⟩) ::
          (((vals (annotate p (g ∘ Sum.inl)).2).map hit) ++
            ((vals (annotate q (g ∘ Sum.inr)).2).map hit)) := by
      simp only [annotate,vals,vals_append,List.map_cons,List.map_append]
      rfl
    rw [v]
    exact quiet_tensor s t k₁ k₂
  | mix p q l r =>
    change p.Wire ⊕ q.Wire → ℕ at g
    obtain ⟨h₁,i₁,s⟩ := l (g ∘ Sum.inl) (i.comp Sum.inl_injective)
    obtain ⟨h₂,i₂,t⟩ := r (g ∘ Sum.inr) (i.comp Sum.inr_injective)
    obtain ⟨h,j,e₁,e₂⟩ := two_names g i i₁ i₂
    refine ⟨h,j,?_⟩
    have v : (vals (annotate (.mix p q) g)).map hit = (vals (annotate p (g ∘ Sum.inl))).map hit ++
        (vals (annotate q (g ∘ Sum.inr))).map hit := by
      simp only [annotate,vals_append,List.map_append]
      rfl
    rw [v]
    exact quiet_mix s t (by rw [names,names,names,e₁]) (by rw [names,names,names,e₂])
  | ctr c p ih =>
    obtain ⟨h,j,s⟩ := ih g i
    refine ⟨h,j,?_⟩
    cases c <;> exact .sum (.plus _ _ _) (Gentzen.tag_add h (.plus _ _ _)) s

/-- A sweep without marks renames the wires and leaves the other context blank. -/
theorem quiet_sweep (s : Sound l) : ∃ h : ℕ → ℕ, Function.Injective h ∧
    Sweep forest R A z f (quiet l) (tag h l) (blanks (ctx f)) := by
  obtain ⟨p,g,e⟩ := s.build
  have v : vals (annotate p g) = live l := (congrArg vals e).trans (vals_pack _)
  have i := injective_of_bag p g (by rw [v]; exact s.nd)
  obtain ⟨h,j,q⟩ := quiet_deriv (R:=R) (A:=A) (z:=z) (f:=f) p g i
  rw [v] at q
  exact ⟨h,j,quiet_fill l [] q⟩

/-! ## Larger ranks -/

lemma sweep_mono (m : ∀ x l y m p q, R x l y m p q → R' x l y m p q)
    (s : Sweep forest R A z f w p k) : Sweep forest R' A z f w p k := by
  induction s with
  | one i => exact .one i
  | ax a i => exact .ax a i
  | plugL i e => exact .plugL i e
  | plugR i e => exact .plugR i e
  | perm e _ i => exact .perm e i
  | gap B _ i => exact .gap B i
  | par _ i => exact .par i
  | sum a b _ i => exact .sum a b i
  | split a _ i => exact .split a i
  | mix _ _ g i j => exact .mix i j g
  | tensor _ _ g i j => exact .tensor i j g
  | fire e _ _ g i j =>
    refine .fire e i j ?_
    obtain ⟨u,v,p,q,a,b,c,g,h₁,h,h₂⟩ := g
    refine ⟨u,v,p,q,a,b,c,g,h₁,?_,h₂⟩
    rcases h with ⟨a,w,b,h,k,e⟩|⟨a,w,b,h,k,e⟩
    · exact .inl ⟨a,w,b,m _ _ _ _ _ _ h,m _ _ _ _ _ _ k,e⟩
    · exact .inr ⟨a,w,b,m _ _ _ _ _ _ h,m _ _ _ _ _ _ k,e⟩

lemma run_next (n : ℕ) : ∀ x l y m p q, Compound.run forest n x l y m p q →
    Compound.run forest (n+1) x l y m p q := by
  induction n with
  | zero => intro x l y m p q h; exact False.elim h
  | succ n ih =>
    intro x l y m p q h
    cases h with
    | erase g => exact .erase g
    | left a b g => exact .left a b ⟨g.1,sweep_mono ih g.2⟩
    | right a b g => exact .right a b ⟨g.1,sweep_mono ih g.2⟩

lemma run_up {n n' : ℕ} (e : n ≤ n') {x y : Slot} {l m p q : Rows} (h : Compound.run forest n x l y m p q) :
    Compound.run forest n' x l y m p q := by
  induction e with
  | refl => exact h
  | step _ ih => exact run_next _ _ _ _ _ _ _ ih

end PWS.LKStar.Units.Structural.Program.Check
