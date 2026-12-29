import ProofsWithoutSyntax.LKStarHughesCounts
import ProofsWithoutSyntax.LKStarHughesCover0
import ProofsWithoutSyntax.LKStarHughesCover1
import ProofsWithoutSyntax.LKStarHughesRenamed

/-!
# The sample is exact

Up to isomorphism and the names of the roots, the sample has every small Mix-free compound
cut exactly once. A small cut and its representative in the sample have the same verdict.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Image (Annals strongProof)
open Perm (Addr ASeq PT)

variable {Γ Δ Ω : ASeq} {X : Annals Γ} {Y : Annals Δ} {i j : Addr} {A : Formula} {x : PT}

lemma low_disj {n : ℕ} {B C : Formula} (h : Low (n + 1) (disj B C)) : Low n B ∧ Low n C := by
  cases h with
  | disj a b => exact ⟨a,b⟩

/-- The number of rows of a table is the number of axioms. -/
lemma table_links (b : Eval.Basic x) : (Eval.table x).length = Sample.links x := by
  induction x with
  | ax => rfl
  | un r c t ih =>
    cases r with
    | or₂ | ctr =>
      refine Eq.trans ?_ (ih b)
      change (Eval.each _ (Eval.table t)).length = _
      rw [Eval.each_eq,List.length_map]
    | or₀ | or₁ => exact b.elim
  | and c t u i j =>
    change (Eval.join _ _ _ (Eval.table t) (Eval.table u)).length = Sample.links t + Sample.links u
    rw [← i b.1,← j b.2]
    unfold Eval.join Eval.assemble
    rw [Eval.each_eq,List.length_map,Eval.app_eq,List.length_append,Eval.each_eq,Eval.each_eq,
      List.length_map,List.length_map,Eval.rows_eq,Eval.rows_eq]
    simp
  | mix => exact b.elim

lemma links_card (p : Perm.Proves x Γ) (b : Eval.Basic x) :
    Fintype.card (ofAnnals (strongProof p)).ι = Sample.links x := by
  obtain ⟨e,_⟩ := Eval.strong_shows p b
  rw [← Fintype.card_congr e,Fintype.card_fin,table_links b]

namespace Sample

open Eval

lemma tidy_groups {g : Group} (m : g ∈ groups) : tidy g = true := by
  by_cases h : g.2.2.length < 100
  · exact (every_eq _ _).mp tidy_small g (List.mem_filter.mpr ⟨m,by simpa using h⟩)
  · exact (every_eq _ _).mp tidy_large g (List.mem_filter.mpr ⟨m,by simpa using h⟩)

/-- What the tests of a group say. -/
lemma group_spec {g : Group} (m : g ∈ groups) : (∀ x ∈ g.2.1, good 1 g.1 x = true) ∧
    (∀ y ∈ g.2.2, good 2 g.1.dual y = true) ∧ differ 1 g.2.1 = true ∧ differ 2 g.2.2 = true := by
  obtain ⟨a,b⟩ := cond_true_iff.mp (tidy_groups m)
  obtain ⟨a,a'⟩ := cond_true_iff.mp a
  obtain ⟨b,b'⟩ := cond_true_iff.mp b
  exact ⟨(every_eq _ _).mp a,(every_eq _ _).mp a',b,b'⟩

lemma mem_cuts {g : Group} {k : Trial} : k ∈ cutsOf g ↔
    k.A = g.1 ∧ k.x ∈ g.2.1 ∧ k.y ∈ g.2.2 ∧ links k.x + links k.y ≤ 4 := by
  unfold cutsOf
  simp only [List.mem_flatMap,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨x,a,y,⟨b,c⟩,rfl⟩
    exact ⟨rfl,a,b,c⟩
  · rintro ⟨e,a,b,c⟩
    exact ⟨k.x,a,k.y,⟨b,c⟩,by rw [← e]⟩

lemma one_low {B : Formula} (h : Low 1 B) (k : span B = 1) : ∃ s, B = lit 0 s := by
  cases h with
  | lit s => exact ⟨s,rfl⟩
  | @conj _ B C _ _ | @disj _ B C _ _ =>
    have := span_pos B
    have := span_pos C
    change span B + span C = 1 at k
    omega

/-- The coverage test holds for all cut formulas. -/
lemma complete_all {B C : Formula} (h : Low 1 B) (k : Low 1 C) :
    complete groups (disj B C) = true := by
  by_cases two : span (disj B C) = 2
  · have := span_pos B
    have := span_pos C
    change span B + span C = 2 at two
    obtain ⟨s,rfl⟩ := one_low h (by omega)
    obtain ⟨t,rfl⟩ := one_low k (by omega)
    have e := (every_eq _ _).mp whole_equal
    cases s <;> cases t
    · exact e _ (List.mem_cons_self ..)
    · exact whole_first
    · exact whole_second
    · exact e _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · refine (every_eq _ _).mp whole_rest _ ?_
    rw [sift_eq,spread_eq]
    refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨B,mem_shallow.mpr h,?_⟩,?_⟩
    · rw [each_eq]
      exact List.mem_map_of_mem (mem_shallow.mpr k)
    · rw [beq_false.mpr two]; rfl

lemma mem_having {n : ℕ} {xs : List PT} : x ∈ having n xs ↔ x ∈ xs ∧ links x = n := by
  unfold having
  rw [sift_eq,List.mem_filter,beq_iff]

lemma not_void {α : Type} {l : List α} {a : α} (h : a ∈ l) : void l = false := by
  cases l with
  | nil => exact (List.not_mem_nil h).elim
  | cons => rfl

/-- Every small cut is in the sample, up to isomorphism and the names of the roots. -/
theorem sample_complete (h : Small X Y i j A) : ∃ k ∈ sample, k.A = A ∧ ∀ c : k.Cut,
    Similar X i (strongProof c.left) [0] ∧ Similar Y j (strongProof c.right) [1] := by
  obtain ⟨tx,ty,⟨B,C,rfl⟩,sum⟩ := h
  obtain ⟨lb,lc⟩ := low_disj (tx.low i _ tx.port)
  obtain ⟨a,a'⟩ := tiny_more tx
  obtain ⟨b,_⟩ := tiny_more ty
  change (conjs B.dual + conjs C.dual).succ < _ at b
  change span B + span C ≤ _ at a'
  generalize hm : Fintype.card (ofAnnals X).ι = m at a a' sum
  generalize hn : Fintype.card (ofAnnals Y).ι = n at b sum
  have sx : m ≤ 2 ∨ m = 3 ∧ pair (disj B C) = true := .inl (by omega)
  have sy : n ≤ 2 ∨ n = 3 ∧ pair (disj B C).dual = true := by
    by_cases l : n ≤ 2
    · exact .inl l
    · refine .inr ⟨by omega,?_⟩
      have := span_pos B
      have := span_pos C
      obtain ⟨s,rfl⟩ := one_low lb (by omega)
      obtain ⟨t,rfl⟩ := one_low lc (by omega)
      rfl
  have q : (m,n) ∈ [(1,2),(1,3),(2,2)] := by
    have : m = 1 ∧ n = 2 ∨ m = 1 ∧ n = 3 ∨ m = 2 ∧ n = 2 := by omega
    rcases this with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
  have w := (every_eq _ _).mp (complete_all lb lc) _ q
  obtain ⟨s,ms,_⟩ := options_spec tx (c:=0) (d:=2) (by omega) (hm ▸ sx)
  obtain ⟨t,mt,_⟩ := options_spec ty (c:=1) (d:=2) (by omega) (hn ▸ sy)
  rw [hm] at ms
  rw [hn] at mt
  change s ∈ options 1 (disj B C) 2 m at ms
  change t ∈ options 2 (disj B C).dual 2 n at mt
  change cond (void (options 1 (disj B C) 2 m)) true (cond (void (options 2 (disj B C).dual 2 n))
    true (someOf _ groups)) = true at w
  rw [not_void ms,not_void mt,Bool.cond_false,Bool.cond_false] at w
  obtain ⟨g,mg,w⟩ := (someOf_eq _ _).mp w
  obtain ⟨e,w⟩ := cond_true_iff.mp w
  obtain ⟨u,v⟩ := cond_true_iff.mp w
  have e := eqv_iff.mp e
  obtain ⟨gx,gy,_⟩ := group_spec mg
  rw [e] at gx gy
  obtain ⟨x,mx,hx⟩ := covered_spec (c:=0) u (fun x k => gx x (mem_having.mp k).1) (by omega)
    tx hm sx
  obtain ⟨y,my,hy⟩ := covered_spec (c:=1) v (fun y k => gy y (mem_having.mp k).1) (by omega)
    ty hn sy
  obtain ⟨mx,lx⟩ := mem_having.mp mx
  obtain ⟨my,ly⟩ := mem_having.mp my
  refine ⟨⟨g.1,x,y⟩,?_,e,fun c => ⟨?_,?_⟩⟩
  · rw [sample_eq]
    exact List.mem_flatMap.mpr ⟨g,mg,mem_cuts.mpr ⟨rfl,mx,my,by
      change links x + links y ≤ 4
      omega⟩⟩
  · have := hx c.left
    rwa [show dec (2 ^ 0) = [0] from dec_code [0]] at this
  · have := hy c.right
    rwa [show dec (2 ^ 1) = [1] from dec_code [1]] at this

/-- The root of a group is a disjunction, and the roots of different groups are different. -/
lemma groups_apart : (∀ g ∈ groups, ∃ B C, g.1 = disj B C) ∧
    groups.Pairwise fun g h => g.1 ≠ h.1 := by
  have a : every (fun g : Group => Formula.casesOn g.1 (fun _ _ => false) (fun _ _ => false)
      fun _ _ => true) groups = true := by decide +kernel
  have b : List.rec (motive:=fun _ => Bool) true (fun g l r =>
      cond (someOf (fun h : Group => eqv g.1 h.1) l) false r) groups = true := by decide +kernel
  refine ⟨fun g m => ?_,?_⟩
  · have := (every_eq _ _).mp a g m
    match e : g.1 with
    | .lit .. | .conj .. => rw [e] at this; cases this
    | .disj B C => exact ⟨B,C,rfl⟩
  · generalize groups = L at b
    induction L with
    | nil => exact .nil
    | cons g l ih =>
      obtain ⟨u,v⟩ := cond_false_iff.mp b
      refine .cons (fun h m e => ?_) (ih v)
      exact Bool.false_ne_true (u.symm.trans ((someOf_eq _ _).mpr ⟨h,m,eqv_iff.mpr e⟩))

lemma good_basic {c : ℕ} (h : good c A x = true) : Basic x := by
  obtain ⟨G,e,_⟩ := good_spec h
  exact (check_spec e).2.1

/-- The cuts of the sample are small. -/
theorem sample_small : ∀ k ∈ sample, ∀ c : k.Cut,
    Small (strongProof c.left) (strongProof c.right) [0] [1] k.A := by
  intro k m c
  rw [sample_eq] at m
  obtain ⟨g,mg,m⟩ := List.mem_flatMap.mp m
  obtain ⟨e,mx,my,l⟩ := mem_cuts.mp m
  obtain ⟨gx,gy,_⟩ := group_spec mg
  have hx := gx _ mx
  have hy := gy _ my
  obtain ⟨_,_,_,_,_,tx⟩ := good_spec hx
  obtain ⟨_,_,_,_,_,ty⟩ := good_spec hy
  have tx := tx c.left
  have ty := ty c.right
  rw [show dec 1 = [0] from dec_code [0]] at tx
  rw [show dec 2 = [1] from dec_code [1]] at ty
  refine ⟨e ▸ tx,e ▸ ty,e ▸ groups_apart.1 g mg,?_⟩
  rw [links_card c.left (good_basic hx),links_card c.right (good_basic hy)]
  exact l

/-- No cut occurs twice in the sample, up to isomorphism and the names of the roots. -/
theorem sample_apart : sample.Pairwise fun k l => k.A = l.A → ∀ (c : k.Cut) (d : l.Cut),
    Similar (strongProof c.left) [0] (strongProof d.left) [0] →
      ¬ Similar (strongProof c.right) [1] (strongProof d.right) [1] := by
  rw [sample_eq]
  refine List.pairwise_flatMap.mpr ⟨fun g m => ?_,groups_apart.2.imp fun ne k a l b e => ?_⟩
  · obtain ⟨gx,gy,dx,dy⟩ := group_spec m
    have px := differ_spec dx gx
    have py := differ_spec dy gy
    rw [show dec 1 = [0] from dec_code [0]] at px
    rw [show dec 2 = [1] from dec_code [1]] at py
    unfold cutsOf
    refine List.pairwise_flatMap.mpr ⟨fun x _ => ?_,px.imp fun h k a l b _ c d s => ?_⟩
    · refine List.pairwise_map.mpr ((py.sublist List.filter_sublist).imp fun h _ c d _ => ?_)
      exact h c.right d.right
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp a
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp b
      exact (h c.left d.left s).elim
  · exact (ne ((mem_cuts.mp a).1.symm.trans (e.trans (mem_cuts.mp b).1))).elim

/-! ## The verdicts of all small cuts -/

/-- The roots of a listed derivation have addresses of length one. -/
lemma good_flat {c : ℕ} (h : good c A x = true) {z : Addr} (n : x.concl z ≠ none) :
    ∃ m, z = [m] := by
  unfold good at h
  cases k : check x with
  | none => rw [k] at h; cases h
  | some G =>
    rw [k] at h
    rw [(check_spec k).2.2] at n
    exact flat_spec (cond_true_iff.mp (cond_true_iff.mp h).2).1 n

lemma rest_incomp {k : Trial} (m : k ∈ sample) (c : k.Cut) : Perm.Incomp k.rest := by
  rw [sample_eq] at m
  obtain ⟨g,mg,m⟩ := List.mem_flatMap.mp m
  obtain ⟨_,mx,my,_⟩ := mem_cuts.mp m
  obtain ⟨gx,gy,_⟩ := group_spec mg
  have short {z : Addr} (n : k.rest z ≠ none) : ∃ m, z = [m] := by
    rcases c.frame.cover n with ⟨_,n⟩|⟨_,n⟩
    · exact good_flat (gx _ mx) n
    · exact good_flat (gy _ my) n
  intro z w n n' e
  obtain ⟨_,rfl⟩ := short n
  obtain ⟨_,rfl⟩ := short n'
  exact e.eq_of_length rfl

/-- The results of a small cut correspond to those of its representative. -/
lemma small_match (h : Small X Y i j A) (f : Compound.Frame Γ Δ Ω i j A) (o : Perm.Incomp Ω)
    {k : Trial} (m : k ∈ sample) (e : k.A = A) (c : k.Cut)
    (x : Similar X i (strongProof c.left) [0]) (y : Similar Y j (strongProof c.right) [1]) :
    ∃ ρ₁ ρ₂, Turned Γ Δ k.x.concl k.y.concl i j [0] [1] ρ₁ ρ₂ ∧
      Matches (fun (Z : Annals Ω) (Z' : Annals k.rest) =>
        (ofAnnals Z).Renames (glue Γ i ρ₁ ρ₂) (ofAnnals Z'))
        (EliminateEarly f X Y) (Compound.Reduce f X Y) (Trial.Early c) (Trial.Large c) := by
  subst e
  have small := sample_small k m c
  obtain ⟨ρ₁,a,e,x⟩ := x
  obtain ⟨ρ₂,b,d,y⟩ := y
  have compound : ∀ a s, k.A ≠ lit a s := by
    obtain ⟨B,C,q⟩ := h.disj
    intro a s e
    rw [q] at e; cases e
  exact ⟨ρ₁,ρ₂,⟨a,b,e,d⟩,results_turned ⟨a,b,e,d⟩ compound f c.frame h.left.target
    h.right.target o small.left.target small.right.target (rest_incomp m c) x y⟩

/-- At a small cut G8b has exactly one result, up to isomorphism. -/
theorem small_single (h : Small X Y i j A) (f : Compound.Frame Γ Δ Ω i j A)
    (o : Perm.Incomp Ω) : ∃ Z, Compound.Reduce f X Y Z ∧
      ∀ Z', Compound.Reduce f X Y Z' → Z'.toData.Iso Z.toData := by
  obtain ⟨k,m,e,s⟩ := sample_complete h
  obtain ⟨c,one⟩ := sample_one k m
  obtain ⟨_,_,t,r⟩ := small_match h f o m e c (s c).1 (s c).2
  obtain ⟨Z,l⟩ := Compound.reduce_total f h.left.target h.right.target o
    ((Examples.strong_links h.left.target.inc _ 0).mp h.left.free).2.1
    ((Examples.strong_links h.right.target.inc _ 0).mp h.right.free).2.1
  refine ⟨Z,l,fun Z' l' => ?_⟩
  obtain ⟨W,w⟩ := r.left Z (.inr l)
  obtain ⟨W',w'⟩ := r.left Z' (.inr l')
  have q := one W W' ((r.large w).mp l) ((r.large w').mp l')
  subst e
  exact t.glue_unique f c.frame w' (w.iso_right (ofAnnals_iso.mpr q))

/-- Every small cut has a representative in the sample. Early collection has exactly the
result of G8b, or this result and others, or only others, iff this holds for the
representative. -/
theorem small_verdict (h : Small X Y i j A) (f : Compound.Frame Γ Δ Ω i j A)
    (o : Perm.Incomp Ω) : ∃ k ∈ sample, k.A = A ∧ (∀ c : k.Cut,
      Similar X i (strongProof c.left) [0] ∧ Similar Y j (strongProof c.right) [1]) ∧
      ((∀ Z, EliminateEarly f X Y Z ↔ Compound.Reduce f X Y Z) ↔ k.Agree) ∧
      (((∃ Z, EliminateEarly f X Y Z ∧ Compound.Reduce f X Y Z) ∧
        ∃ Z, EliminateEarly f X Y Z ∧ ¬ Compound.Reduce f X Y Z) ↔ k.Partly) ∧
      ((∀ Z, EliminateEarly f X Y Z → ¬ Compound.Reduce f X Y Z) ↔ k.Apart) := by
  obtain ⟨k,m,e,s⟩ := sample_complete h
  have c := sample_counts.2.1 k m
  obtain ⟨_,_,_,r⟩ := small_match h f o m e c (s c).1 (s c).2
  exact ⟨k,m,e,s,r.all.trans ⟨fun q => ⟨c,q⟩,fun ⟨_,q⟩ => q⟩,
    (and_congr r.common r.other).trans ⟨fun q => ⟨c,q⟩,fun ⟨_,q⟩ => q⟩,
    r.apart.trans ⟨fun q => ⟨c,q⟩,fun ⟨_,q⟩ => q⟩⟩

lemma short_agree : ∀ k ∈ sample, links k.x + links k.y ≤ 3 → k.Agree := by
  have h : every (fun k => cond (Nat.ble (Nat.add (links k.x) (links k.y)) 3)
      (Option.rec false (fun v => cond v.1 (cond v.2 false true) false) (verdict k)) true) sample =
        true := by decide +kernel
  intro k m l
  have := (every_eq _ _).mp h k m
  rw [show Nat.ble (Nat.add (links k.x) (links k.y)) 3 = true from Nat.ble_eq_true_of_le l] at this
  cases e : verdict k with
  | none => rw [e] at this; cases this
  | some v =>
    rw [e] at this
    obtain ⟨_|_,_|_⟩ := v
    · cases this
    · cases this
    · exact Trial.agree e
    · cases this

/-- Small cuts with at most three links show no difference between early collection and G8b. -/
theorem small_three (h : Small X Y i j A) (f : Compound.Frame Γ Δ Ω i j A) (o : Perm.Incomp Ω)
    (n : Fintype.card (ofAnnals X).ι + Fintype.card (ofAnnals Y).ι ≤ 3) (Z : Annals Ω) :
    EliminateEarly f X Y Z ↔ Compound.Reduce f X Y Z := by
  obtain ⟨k,m,_,s,a,_⟩ := small_verdict h f o
  have c := sample_counts.2.1 k m
  obtain ⟨⟨_,_,_,⟨r,_⟩⟩,⟨_,_,_,⟨t,_⟩⟩⟩ := s c
  refine a.mpr (short_agree k m ?_) Z
  rw [sample_eq] at m
  obtain ⟨g,mg,m⟩ := List.mem_flatMap.mp m
  obtain ⟨_,mx,my,_⟩ := mem_cuts.mp m
  obtain ⟨gx,gy,_⟩ := group_spec mg
  rw [← links_card c.left (good_basic (gx _ mx)),← links_card c.right (good_basic (gy _ my)),
    ← Fintype.card_congr r.e,← Fintype.card_congr t.e]
  exact n

end Sample

end PWS.LKStar.Hughes
