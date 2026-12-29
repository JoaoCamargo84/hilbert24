import ProofsWithoutSyntax.LKStarAgreementColour
import ProofsWithoutSyntax.LKStarElementaryPairs
import ProofsWithoutSyntax.LKStarMcKinleyArms

/-!
# A root that is not copied

The first net of Example 15 is cut on B ∧ p. The roots with only leaves q̄ keep their size:
their wires never lead to the last p, so they stay out of the part that this p brings along.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.McKinley.Twin

open PWS.LKStar.Formula PWS.LKStar.Graph
open PWS.LKStar.Image hiding ends Rows hit blanks
open PWS.LKStar.Compound
open PWS.LKStar.Hughes (asked asked_app asked_true asked_quiet route_asked)
open PWS.LKStar.McKinley.Colour (Ty Has HasS)
open Perm (Val Addr)
open Compound.Cell

variable {A B : Formula} {x y z u v : Slot} {l m p q d e f k c : Rows} {w t : Marks}
  {R : Compound.Cut} {n : ℕ} {χ : ℕ → ℕ}

/-- All leaves are q̄. -/
def Qs : Formula → Prop
  | .lit a s => a = 1 ∧ s = false
  | .conj A B => Qs A ∧ Qs B
  | .disj A B => Qs A ∧ Qs B

/-- The roots that stay: p̄, or q̄ only, where no wire has the colour 4. -/
def Calm (χ : ℕ → ℕ) (x : Slot) : Prop :=
  (x.ty = lit 0 false ∨ Qs x.ty ∧ ∀ u ∈ x.draw.support, χ u.1 ≠ 4) ∧
    ∀ u ∈ x.draw.support, u.2 = false

def Bound (x : Slot) : Prop := x = gap x.ty ∨ Qs x.ty

lemma Calm.par (h : Calm χ (par x y)) : Calm χ x ∧ Calm χ y := by
  have e : (Compound.par x y).draw.support = x.draw.support + y.draw.support := by
    have := par_ends x y []
    rw [ends_cons,ends_cons,ends_cons,← add_assoc] at this
    exact add_right_cancel this
  unfold Calm at h
  rw [par_ty,e] at h
  obtain ⟨h|⟨⟨a,b⟩,k⟩,s⟩ := h
  · cases h
  · exact ⟨⟨.inr ⟨a,fun u m => k u (Multiset.mem_add.mpr (.inl m))⟩,
      fun u m => s u (Multiset.mem_add.mpr (.inl m))⟩,.inr ⟨b,fun u m => k u (Multiset.mem_add.mpr (.inr m))⟩,
      fun u m => s u (Multiset.mem_add.mpr (.inr m))⟩

lemma Calm.add (g : AddCell x y z) (h : Calm χ z) : Calm χ x ∧ Calm χ y := by
  unfold Calm at h ⊢
  rw [g.draw,support_merge,g.types.2] at h
  rw [← g.types.1]
  obtain ⟨h,s⟩ := h
  exact ⟨⟨h.imp id fun h => ⟨h.1,fun u m => h.2 u (Multiset.mem_add.mpr (.inl m))⟩,
      fun u m => s u (Multiset.mem_add.mpr (.inl m))⟩,h.imp id fun h =>
      ⟨h.1,fun u m => h.2 u (Multiset.mem_add.mpr (.inr m))⟩,fun u m => s u (Multiset.mem_add.mpr (.inr m))⟩

lemma Calm.join {a b : Val ℕ} (h : Calm χ (hit (Perm.andVal a b))) : Calm χ (hit a) ∧ Calm χ (hit b) := by
  have e : (hit (Perm.andVal a b) : Slot).draw.support = (hit a : Slot).draw.support + (hit b : Slot).draw.support := by
    simp only [Cell.draw,graph_and,support_fork]
  unfold Calm at h
  rw [e] at h
  obtain ⟨h|⟨⟨a,b⟩,k⟩,s⟩ := h
  · cases h
  · exact ⟨⟨.inr ⟨a,fun u m => k u (Multiset.mem_add.mpr (.inl m))⟩,
      fun u m => s u (Multiset.mem_add.mpr (.inl m))⟩,.inr ⟨b,fun u m => k u (Multiset.mem_add.mpr (.inr m))⟩,
      fun u m => s u (Multiset.mem_add.mpr (.inr m))⟩

lemma Bound.par (h : Bound (par x y)) : Bound x ∧ Bound y := by
  rcases h with h|h
  · obtain ⟨a,b⟩ := void_par h
    exact ⟨.inl a,.inl b⟩
  · rw [par_ty] at h; exact ⟨.inr h.1,.inr h.2⟩

lemma Bound.add (g : AddCell x y z) (h : Bound z) : Bound x ∧ Bound y := by
  rcases h with h|h
  · obtain ⟨a,b⟩ := void_add g h
    exact ⟨.inl a,.inl b⟩
  · rw [g.types.2] at h; exact ⟨.inr h,.inr (g.types.1 ▸ h)⟩

lemma Bound.join {a b : Val ℕ} (h : Bound (hit (Perm.andVal a b))) : Bound (hit a) ∧ Bound (hit b) := by
  rcases h with h|h
  · cases h
  · exact ⟨.inr h.1,.inr h.2⟩

lemma bound_closed : Closed Bound := fun x y a h => by
  rcases a with a|a
  · exact .inl (void_closed x y a h)
  · exact .inr (h.ty ▸ a)

lemma draw_live {v : Val ℕ} : ∃ u, u ∈ (hit v : Slot).draw.support := extract_nonempty v.1 v.2

lemma stay_perm (w : Marks) : ∀ u ∈ ends (input w), u ∈ ends (stay w) ∨ u ∈ ends (asked w) := by
  induction w with
  | nil => exact fun _ h => .inl h
  | cons a w ih =>
    obtain ⟨x,b⟩ := a
    intro u m
    rw [input_cons,ends_cons] at m
    cases b
    · rw [stay_false,ends_cons]
      rcases Multiset.mem_add.mp m with m|m
      · exact .inl (Multiset.mem_add.mpr (.inl m))
      · exact (ih u m).imp (fun m => Multiset.mem_add.mpr (.inr m)) id
    · rw [stay_true,asked_true,ends_cons]
      rcases Multiset.mem_add.mp m with m|m
      · exact .inr (Multiset.mem_add.mpr (.inl m))
      · exact (ih u m).imp id (fun m => Multiset.mem_add.mpr (.inr m))

lemma mem_row {l : Rows} {u : Token ℕ} : u ∈ ends l ↔ ∃ x ∈ l, u ∈ x.draw.support := by
  induction l with
  | nil => exact iff_of_false (Multiset.notMem_zero _) (by simp)
  | cons x l ih => rw [ends_cons,Multiset.mem_add,ih]; simp

lemma stay_of {x : Slot} (m : x ∈ stay w) : x ∈ input w := by
  obtain ⟨a,b,c⟩ := List.mem_filterMap.mp m
  split at c
  · cases c
  · cases c; exact List.mem_map_of_mem b

/-- The part of the last p has nothing at the roots over q̄. -/
lemma beside {b : Val ℕ} (h : Sweep forest R A z f ((hit b,false)::t) (y::m) d) (n : load t = 0)
    (hb : ∀ u ∈ (hit b : Slot).draw.support, χ u.1 = 4) (o : ∀ x ∈ stay t, Calm χ x) :
    ∀ x ∈ stay t, Qs x.ty → x = gap x.ty := by
  intro x mx qx
  cases x with
  | gap => rfl
  | hit a =>
    exfalso
    obtain ⟨⟨i,s⟩,hu⟩ := draw_live (v:=a)
    obtain ⟨o₁,o₂⟩ := o _ mx
    obtain rfl : s = false := o₂ _ hu
    have nq : χ i ≠ 4 := by
      rcases o₁ with e|⟨-,e⟩
      · rw [e] at qx; exact absurd qx.1 (by decide)
      · exact e _ hu
    have g := Elementary.paired h (i,false) (mem_row.mpr ⟨_,List.mem_cons_of_mem _ (stay_of mx),hu⟩)
    rw [input_cons,ends_cons] at g
    rcases Multiset.mem_add.mp g with g|g
    · exact nq (hb _ g)
    · rcases stay_perm t _ g with g|g
      · obtain ⟨x',m',g⟩ := mem_row.mp g
        exact absurd ((o x' m').2 _ g) (by simp [Ports.flip])
      · have := load_zero n
        rw [ends,this] at g
        exact Multiset.notMem_zero _ g

/-- One request, with the last p in colour 4: the roots over q̄ do not grow. -/
theorem sweep_twin (h : Sweep forest R A z f w l d) (s : Fine R) (o : Positive A)
    (hA : A = conj B (lit 0 true)) (hB : Half B) (zt : z.ty = A.dual) (tz : Tight z)
    (cal : ∀ x ∈ stay w, Calm χ x)
    (ask : ∀ x ∈ asked w, x.ty = A ∧ Tight x ∧ ∃ f g, HasS χ (.tens f g) x ∧ ∀ b, g b = .lit {4})
    (cnt : load w ≤ 1) : Rel Bound (stay w) l := by
  induction h with
  | ax a i => exact .refl _
  | plugL i e => rw [hA] at e; cases e
  | plugR i e => rw [hA] at e; cases e
  | perm r _ ih =>
    have p := route_marks r
    refine route_rel r (ih ?_ (fun x m => ask x (p.mem_iff.mp m)) ?_)
    · obtain ⟨a,b,pp,-,rfl,rfl,-,-⟩ := r
      exact fun x m => cal x (((pp.map Prod.fst).filterMap _).mem_iff.mp m)
    · unfold load at cnt ⊢; rwa [(p.map girth).sum_eq]
  | gap B _ ih =>
    exact .cons ⟨rfl,fun _ => .refl _⟩ (ih (fun x m => cal x (List.mem_cons_of_mem _ m)) ask cnt)
  | @par x y a b w l d _ ih =>
    obtain ⟨c₀,cal⟩ := List.forall_mem_cons.mp cal
    have L := ih (List.forall_mem_cons.mpr ⟨c₀.par.1,List.forall_mem_cons.mpr ⟨c₀.par.2,cal⟩⟩) ask cnt
    cases L with | cons i L =>
    cases L with | cons j L =>
    refine .cons ⟨?_,fun s => (i.2 s.par.1).par (j.2 s.par.2)⟩ L
    change (par a b).ty = (par x y).ty
    rw [par_ty,par_ty,i.1,j.1]
  | @sum x y u a b c w l d g g' _ ih =>
    obtain ⟨c₀,cal⟩ := List.forall_mem_cons.mp cal
    have c₁ := Calm.add g c₀
    have L := ih (List.forall_mem_cons.mpr ⟨c₁.1,List.forall_mem_cons.mpr ⟨c₁.2,cal⟩⟩) ask cnt
    cases L with | cons i L =>
    cases L with | cons j L =>
    exact .cons ⟨g'.types.2.trans (i.1.trans g.types.2.symm),fun s =>
      (i.2 (Bound.add g s).1).add (j.2 (Bound.add g s).2) g g'⟩ L
  | @split x y u w l d g _ ih =>
    obtain ⟨⟨n₁,n₂,F,G,n₃,n₄⟩,n⟩ := List.forall_mem_cons.mp ask
    refine ih cal (List.forall_mem_cons.mpr ⟨⟨g.types.2.symm.trans n₁,(n₂.add g).1,F,G,
      ((HasS.add_iff g).mp n₃).1,n₄⟩,List.forall_mem_cons.mpr
      ⟨⟨(g.types.1.symm.trans g.types.2.symm).trans n₁,(n₂.add g).2,F,G,((HasS.add_iff g).mp n₃).2,n₄⟩,n⟩⟩) ?_
    have W := girth_add (n₁ ▸ o) g
    simp only [load,asked_true,List.map_cons,List.sum_cons] at cnt ⊢
    omega
  | @mix w t l m d e p k _ _ g i j =>
    rw [asked_app] at ask
    rw [stay_app] at cal
    rw [load_app] at cnt
    have L := i (fun v m => cal v (List.mem_append_left _ m)) (fun v m => ask v (List.mem_append_left _ m)) (by omega)
    have L' := j (fun v m => cal v (List.mem_append_right _ m)) (fun v m => ask v (List.mem_append_right _ m)) (by omega)
    obtain ⟨rfl,-⟩ := g
    rw [stay_app]
    exact List.rel_append (Rel.tagged even L) (Rel.tagged odd L')
  | @tensor b c x y u w t l m d e p k _ _ g i j =>
    change ∀ v ∈ asked (w ++ t), _ at ask
    change load (w ++ t) ≤ 1 at cnt
    change ∀ v ∈ hit (Perm.andVal b c) :: stay (w ++ t), _ at cal
    obtain ⟨c₀,cal⟩ := List.forall_mem_cons.mp cal
    rw [asked_app] at ask
    rw [stay_app] at cal
    rw [load_app] at cnt
    have L := i (List.forall_mem_cons.mpr ⟨c₀.join.1,fun v m => cal v (List.mem_append_left _ m)⟩)
      (fun v m => ask v (List.mem_append_left _ m)) (by change load w ≤ 1; omega)
    have L' := j (List.forall_mem_cons.mpr ⟨c₀.join.2,fun v m => cal v (List.mem_append_right _ m)⟩)
      (fun v m => ask v (List.mem_append_right _ m)) (by change load t ≤ 1; omega)
    cases L with | cons a L =>
    cases L' with | cons a' L' =>
    obtain ⟨_,_,_,_,rfl,F,r₁,r₂,r₃,r₄,ty,J⟩ := rejoin_fit g
    refine .cons ⟨ty.trans (congrArg₂ conj a.1 a'.1),fun s => J _ _ (a.2 s.join.1) (a'.2 s.join.2)⟩ ?_
    change Rel Bound (stay (w ++ t)) _
    rw [stay_app]
    exact List.rel_append (Rel.trans bound_closed L r₁.rel) (Rel.trans bound_closed L' r₃.rel)
  | @fire b c x y w t l m d e p k eq h h' g i j =>
    change ∀ v ∈ hit (Perm.andVal b c) :: asked (w ++ t), _ at ask
    change ∀ v ∈ stay (w ++ t), _ at cal
    obtain ⟨⟨-,n₂,F,G,n₃,n₄⟩,n⟩ := List.forall_mem_cons.mp ask
    change load ((hit (Perm.andVal b c),true) :: (w ++ t)) ≤ 1 at cnt
    have cnt' : load w = 0 ∧ load t = 0 := by
      have W := girth_pos (Perm.andVal b c)
      simp only [load,asked_true,asked_app,List.map_cons,List.sum_cons,List.map_append,
        List.sum_append] at cnt ⊢
      omega
    rw [stay_app] at cal
    have r := (sweep_none h cnt'.1).1
    have r' := (sweep_none h' cnt'.2).1
    cases r with | cons a L =>
    cases r' with | cons a' L' =>
    obtain ⟨tb,tc⟩ := n₂.join
    have tx := tb.fit a
    have ty := tc.fit a'
    obtain ⟨c₁,c₂⟩ := conj.inj (eq.trans hA)
    have hc : ∀ u ∈ (hit c : Slot).draw.support, χ u.1 = 4 := by
      obtain ⟨F',G',E,s',-,k⟩ := n₃.join
      cases E
      rw [n₄] at k
      obtain ⟨C,T⟩ := c
      obtain rfl : C = lit 0 true := c₂
      intro u hu
      have hu : u ∈ supp (lit 0 true) T := hu
      rw [supp_lit] at hu
      obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp hu
      exact k.has _ rfl i hi
    have void := beside h' cnt'.2 hc fun v m => cal v (List.mem_append_right _ m)
    obtain ⟨u,v,p,q,r,s₁,r₁,g₁,rfl,O,hp,hq,rfl,-,-⟩ := g
    obtain ⟨i',j'⟩ := split_types ((congrArg₂ conj a.ty a'.ty).trans eq) zt
    obtain ⟨tu,tv⟩ := tz.par
    have X : Fitted (l ++ d) (p ++ r) ∧ Rel Void (m ++ e) (q ++ s₁) := by
      have hx : Half x.ty := by
        rw [show x.ty = B from a.ty.trans c₁]; exact hB
      have hy : y.ty = lit 0 true := a'.ty.trans c₂
      refine ⟨?_,(s.orders_keep O i' j').2.1⟩
      rcases O with ⟨a₁,w₁,b₁,G,H,hp'⟩|⟨a₁,w₁,b₁,G,H,hp'⟩
      · obtain ⟨L,M⟩ := s.left G i' hx tx tu
        cases M with | cons i₂ M =>
        obtain ⟨N,-⟩ := parts (s.first H (i₂.1.trans j') hy ty) (chain_len (σ:=fun _ => True) L.rel hp')
        exact L.trans N
      · have M := s.first G j' hy ty
        cases M with | cons i₂ M =>
        exact (s.left H (i₂.ty.trans i') hx tx (tu.fit i₂)).1
    obtain ⟨N₁,-⟩ := parts X.1 (len_eq hp)
    obtain ⟨N₃,-⟩ := parts X.2 (len_eq hq)
    change Rel Bound (stay (w ++ t)) _
    rw [stay_app]
    refine List.rel_append (Rel.trans bound_closed (Fitted.rel L) (Fitted.rel N₁)) ?_
    have key : ∀ {t' m q : Rows}, Fitted t' m → Rel Void m q → (∀ x ∈ t', Qs x.ty → x = gap x.ty) →
        Rel Bound t' q := by
      intro t' m q h
      induction h generalizing q with
      | nil => intro k _; cases k; exact .nil
      | cons a _ ih =>
        intro k v
        cases k with | cons b k =>
        obtain ⟨v₀,v⟩ := List.forall_mem_cons.mp v
        refine .cons ⟨b.1.trans a.ty,fun s => ?_⟩ (ih k v)
        exact a.trans (b.2 (void_closed _ _ (s.elim id v₀) a))
    exact key L' N₃ void

end PWS.LKStar.McKinley.Twin
