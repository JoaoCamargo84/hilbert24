import ProofsWithoutSyntax.LKStarHughesFull

/-!
# The calculation without weakening

`full_calculate` treats Mix-free ports. Here Mix is allowed. If neither port contains a default
rule, every context root keeps a tree like its old one in every result of `Calculate`.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula Graph Compound
open Image hiding hit blanks
open Perm (Addr ASeq Val)
open Compound.Cell

variable {x y z u v : Slot} {l m p q d e f k : Rows} {w : Marks} {A : Formula} {R : Compound.Cut}

/-- Full ports keep the shape of both contexts, for any number of Mix rules. -/
def Loyal (R : Compound.Cut) : Prop := ∀ {x l y m p q}, R x l y m p q → y.ty = x.ty.dual →
  Filled x → Filled y → Compound.Sound (x :: l) → Compound.Sound (y :: m) → Likes l p ∧ Likes m q

lemma Loyal.chain (s : Loyal R) (safe : Safe R) (h : Chain R x l y m u v d p q e)
    (a : u.ty = x.ty.dual) (b : v.ty = y.ty.dual) (hx : Filled x) (hy : Filled y)
    (hu : Filled u) (hv : Filled v) (i : Compound.Sound (x :: l)) (j : Compound.Sound (y :: m))
    (k : Compound.Sound (u :: v :: d)) : Likes l p ∧ Likes m q ∧ Likes d e := by
  obtain ⟨f,w,t,g,r,hp⟩ := h
  obtain ⟨L,M⟩ := s g a hx hu i k
  cases M with | cons n M =>
  have so := (safe g a i k).2.2
  obtain ⟨N,O⟩ := s r (n.ty.trans b) hy (n.filled hv) j (so.perm List.perm_middle)
  have len : p.length = f.length := by
    rw [← L.length_eq]
    simpa [ctx] using congrArg List.length hp
  obtain ⟨O,P⟩ := O.parts len
  exact ⟨Likes.trans L O,N,Likes.trans M P⟩

lemma Loyal.orders (s : Loyal R) (safe : Safe R) (h : Orders R x l y m u v d p q e)
    (a : u.ty = x.ty.dual) (b : v.ty = y.ty.dual) (hx : Filled x) (hy : Filled y)
    (hu : Filled u) (hv : Filled v) (i : Compound.Sound (x :: l)) (j : Compound.Sound (y :: m))
    (k : Compound.Sound (u :: v :: d)) : Likes l p ∧ Likes m q ∧ Likes d e := by
  rcases h with h|h
  · exact s.chain safe h a b hx hy hu hv i j k
  · obtain ⟨L,M,N⟩ := s.chain safe h b a hy hx hv hu j i (k.perm (.swap ..))
    exact ⟨M,L,N⟩

lemma Loyal.principal (s : Loyal R) (safe : Safe R) (h : Principal R x l d y m e z f p k)
    (a : z.ty = (conj x.ty y.ty).dual) (hx : Filled x) (hy : Filled y) (hz : Filled z)
    (hd : Copies f d) (he : Copies f e) (i : Compound.Sound (x :: (l ++ d)))
    (j : Compound.Sound (y :: (m ++ e))) (t : Compound.Sound (z :: f)) :
    Likes (l ++ m) p ∧ Likes f k := by
  obtain ⟨u,v,p,q,b,c,r,g,rfl,h,hp,hq,rfl,F,G⟩ := h
  obtain ⟨hu,hv⟩ := filled_par hz
  rw [par_ty,dual] at a
  obtain ⟨a₁,a₂⟩ := disj.inj a
  obtain ⟨L,M,N⟩ := s.orders safe h a₁ a₂ hx hy hu hv i j t.openPar
  have len {l p : Rows} (h : ctx p = ctx l) : p.length = l.length := by
    simpa [ctx] using congrArg List.length h
  obtain ⟨L₁,L₂⟩ := L.parts (len hp)
  obtain ⟨M₁,M₂⟩ := M.parts (len hq)
  exact ⟨L₁.app M₁,((hd.like L₂).fold (he.like M₂) F).right N G⟩

/-- Joining two copies of a context, at least one of which is not blank unless nothing was
asked for. -/
lemma copies_join {o r : Prop} (h : o → Likes f d) (h' : ¬ o → d = blanks (ctx f))
    (k : r → Likes f e) (k' : ¬ r → e = blanks (ctx f)) (F : Fold (tag even d) (tag odd e) p)
    (q : o ∨ r) : Likes f p := by
  have cd : Copies f d := by by_cases a : o <;> [exact .inr (h a); exact .inl (h' a)]
  have ce : Copies f e := by by_cases a : r <;> [exact .inr (k a); exact .inl (k' a)]
  rcases q with q|q
  · exact Copies.left ((h q).tagged even) (ce.tagged odd) F
  · exact (cd.tagged even).right ((k q).tagged odd) F

lemma sweep_loyal (h : Sweep forest R A z f w l d) (o : Positive A) (s : Loyal R)
    (safe : Safe R) (zt : z.ty = A.dual) (zw : Filled z) (zs : Compound.Sound (z :: f))
    (n : ∀ v ∈ live (asked w), v.1 = A ∧ Filled (hit v)) :
    Likes (stay w) l ∧ (live (asked w) ≠ [] → Likes f d) := by
  have point {c i : ℕ} {r : Bool} (e : lit c (!r) = A) : Like (hit (atom c r i)) z := by
    subst e
    obtain ⟨⟨B,t⟩,rfl⟩ := zw.hit
    obtain rfl : B = lit c r := by
      have : B = (lit c (!r)).dual := zt
      rw [this,dual,Bool.not_not]
    exact .on trivial
  have quiet {w l d} (h : Sweep forest R A z f w l d) (e : ¬ live (asked w) ≠ []) :
      d = blanks (ctx f) := (sweep_quiet h (not_not.mp e)).2
  have two {w t : Marks} (h : live (asked (w ++ t)) ≠ []) :
      live (asked w) ≠ [] ∨ live (asked t) ≠ [] := by
    rw [asked_app,live_app] at h
    by_contra c
    push Not at c
    exact h (by rw [c.1,c.2]; rfl)
  induction h with
  | ax a i => exact ⟨likes_refl _,fun h => (h rfl).elim⟩
  | plugL i e => exact ⟨.cons (point e) .nil,fun _ => likes_refl _⟩
  | plugR i e => exact ⟨.cons (point e) .nil,fun _ => likes_refl _⟩
  | perm r _ ih =>
    have p := route_asked r
    obtain ⟨L,M⟩ := ih fun v m => n v (p.mem_iff.mp m)
    exact ⟨route_like r L,fun h => M fun e => h (List.Perm.eq_nil (e ▸ p.symm))⟩
  | gap B _ ih =>
    obtain ⟨L,M⟩ := ih n
    exact ⟨.cons (.off B) L,M⟩
  | par _ ih =>
    obtain ⟨L,M⟩ := ih n
    cases L with | cons i L =>
    cases L with | cons j L =>
    exact ⟨.cons (i.par j) L,M⟩
  | sum g g' _ ih =>
    obtain ⟨L,M⟩ := ih n
    cases L with | cons i L =>
    cases L with | cons j L =>
    exact ⟨.cons (i.add j g g') L,M⟩
  | @split x y u w l d g _ ih =>
    have key : (∀ v ∈ live (x :: y :: asked w), v.1 = A ∧ Filled (hit v)) ∧
        (live (u :: asked w) ≠ [] → live (x :: y :: asked w) ≠ []) := by
      change ∀ v ∈ live (u :: asked w), _ at n
      cases g with
      | left y => exact ⟨n,id⟩
      | right x => cases x <;> exact ⟨n,id⟩
      | plus B s t =>
        have k := n ⟨B,_⟩ (List.mem_cons_self ..)
        obtain rfl : B = A := k.1
        obtain ⟨a,b⟩ := filled_plus o k.2
        refine ⟨fun v m => ?_,fun _ h => by cases h⟩
        rcases List.mem_cons.mp m with rfl|m
        · exact ⟨rfl,a⟩
        rcases List.mem_cons.mp m with rfl|m
        · exact ⟨rfl,b⟩
        · exact n v (List.mem_cons_of_mem _ m)
    obtain ⟨L,M⟩ := ih key.1
    exact ⟨L,fun h => M (key.2 h)⟩
  | mix h h' g i j =>
    rw [asked_app,live_app] at n
    obtain ⟨L,M⟩ := i fun v m => n v (List.mem_append_left _ m)
    obtain ⟨L',M'⟩ := j fun v m => n v (List.mem_append_right _ m)
    obtain ⟨rfl,F⟩ := g
    refine ⟨?_,fun q => copies_join M (quiet h) M' (quiet h') F (two q)⟩
    rw [stay_app]
    exact Likes.app (Likes.tagged even L) (Likes.tagged odd L')
  | @tensor b c x y u w t l m d e p k h h' g i j =>
    change ∀ v ∈ live (asked (w ++ t)), _ at n
    rw [asked_app,live_app] at n
    obtain ⟨L,M⟩ := i fun v m => n v (List.mem_append_left _ m)
    obtain ⟨L',M'⟩ := j fun v m => n v (List.mem_append_right _ m)
    cases L with | cons a L =>
    cases L' with | cons a' L' =>
    obtain ⟨b',rfl⟩ : ∃ v, x = hit v := by cases a; exact ⟨_,rfl⟩
    obtain ⟨c',rfl⟩ : ∃ v, y = hit v := by cases a'; exact ⟨_,rfl⟩
    obtain ⟨rfl,rfl,F⟩ := rejoin_live g
    refine ⟨.cons ((a.rename even).join (a'.rename odd)) ?_,fun q => ?_⟩
    swap
    · change live (asked (w ++ t)) ≠ [] at q
      exact copies_join M (quiet h) M' (quiet h') F (two (w:=w) (t:=t) q)
    change Likes (stay (w ++ t)) _
    rw [stay_app]
    exact Likes.app (Likes.tagged even L) (Likes.tagged odd L')
  | @fire b c x y w t l m d e p k eq h h' g i j =>
    change ∀ v ∈ Perm.andVal b c :: live (asked (w ++ t)), _ at n
    obtain ⟨n₀,n⟩ := List.forall_mem_cons.mp n
    rw [asked_app,live_app] at n
    obtain ⟨L,M⟩ := i fun v m => n v (List.mem_append_left _ m)
    obtain ⟨L',M'⟩ := j fun v m => n v (List.mem_append_right _ m)
    have cd : Copies f d := by
      by_cases a : live (asked w) ≠ [] <;> [exact .inr (M a); exact .inl (quiet h a)]
    have ce : Copies f e := by
      by_cases a : live (asked t) ≠ [] <;> [exact .inr (M' a); exact .inl (quiet h' a)]
    have so := (h.safe safe zt zs).2.2
    have so' := (h'.safe safe zt zs).2.2
    cases L with | cons a L =>
    cases L' with | cons a' L' =>
    obtain ⟨fb,fc⟩ := filled_and n₀.2
    obtain ⟨N,O⟩ := s.principal safe g (by rw [zt,a.ty,a'.ty,← eq]; rfl) (a.filled fb)
      (a'.filled fc) zw cd ce so so' zs
    refine ⟨?_,fun _ => O⟩
    change Likes (stay (w ++ t)) _
    rw [stay_app]
    exact Likes.trans (Likes.app L L') N

lemma Loyal.receive (s : Loyal R) (safe : Safe R) : Loyal (Receive forest R) := by
  rintro x l y m p q ⟨o,h⟩ e hx hy _ j
  obtain ⟨v,rfl⟩ := hx.hit
  have k := sweep_loyal h o s safe e hy j
    (by
      rw [asked_true,asked_quiet]
      intro w m
      obtain rfl := List.mem_singleton.mp m
      exact ⟨rfl,hx⟩)
  rw [stay_true,stay_quiet,asked_true,asked_quiet] at k
  exact ⟨k.1,k.2 (by intro h; cases h)⟩

lemma Loyal.round (s : Loyal R) (safe : Safe R) : Loyal (Round forest R) := by
  intro x l y m p q h e hx hy i j
  cases h with
  | erase g => cases g <;> [exact hx.elim; exact hy.elim]
  | left _ _ g => exact s.receive safe g e hx hy i j
  | right _ _ g => exact (s.receive safe g (turn e) hy hx j i).symm

/-- A cut of two ports without default rules: every context root keeps a tree like the old
one. The contexts may contain default rules, and both proofs may contain Mix. -/
theorem loyal_calculate (h : Calculate forest x l y m p q) (e : y.ty = x.ty.dual)
    (hx : Filled x) (hy : Filled y) (i : Compound.Sound (x :: l)) (j : Compound.Sound (y :: m)) :
    Likes l p ∧ Likes m q := by
  have all (n : ℕ) : Loyal (run forest n) := by
    induction n with
    | zero => intro _ _ _ _ _ _ h; exact False.elim h
    | succ n ih => exact ih.round (run_correct n).1
  exact all _ h e hx hy i j

lemma Likes.filled (h : Likes l m) (k : ∀ x ∈ l, Filled x) : ∀ x ∈ m, Filled x := by
  induction h with
  | nil => exact fun _ m => by cases m
  | cons a _ ih =>
    intro z n
    rcases List.mem_cons.mp n with rfl|n
    · exact a.filled (k _ (List.mem_cons_self ..))
    · exact ih (fun x m => k x (List.mem_cons_of_mem _ m)) z n

end PWS.LKStar.Hughes
