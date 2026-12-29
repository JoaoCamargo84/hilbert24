import ProofsWithoutSyntax.LKStarDerivationUnitPhase

/-! # A completed phase inside a derivation with units

`Act w π p q` performs one phase at the cut π of p. The rules between the
root and π are kept literally, and so are all other subderivations. The
phase is possible at every ready cut and at no other cut. It removes the
name π and changes no other name and no other cut formula. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Derivation

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula
open PWS.LKStar.Units.Structural.Gentzen
open PWS.LKStar.Gentzen (Shuffle)

inductive Act (w : Bool) : Place → Code → Code → Prop
  | here {A : Formula} {L M : Seq} {p q r : Code} : Cutoff w A L M p q r → Act w [] (.cut A p q) r
  | ex (s : Shuffle) {π : Place} {p q : Code} : Act w π p q → Act w π (.ex s p) (.ex s q)
  | wk (A : Formula) {π : Place} {p q : Code} : Act w π p q → Act w π (.wk A p) (.wk A q)
  | par {π : Place} {p q : Code} : Act w π p q → Act w π (.par p) (.par q)
  | ctr {π : Place} {p q : Code} : Act w π p q → Act w π (.ctr p) (.ctr q)
  | mixL {n : ℕ} {π : Place} {p q r : Code} : Act w π p q →
      Act w (false::π) (.mix n p r) (.mix n q r)
  | mixR {n : ℕ} {π : Place} {p q r : Code} : Act w π q r →
      Act w (true::π) (.mix n p q) (.mix n p r)
  | tensorL {n : ℕ} {π : Place} {p q r : Code} : Act w π p q →
      Act w (false::π) (.tensor n p r) (.tensor n q r)
  | tensorR {n : ℕ} {π : Place} {p q r : Code} : Act w π q r →
      Act w (true::π) (.tensor n p q) (.tensor n p r)
  | cutL {A : Formula} {π : Place} {p q r : Code} : Act w π p q →
      Act w (false::π) (.cut A p r) (.cut A q r)
  | cutR {A : Formula} {π : Place} {p q r : Code} : Act w π q r →
      Act w (true::π) (.cut A p q) (.cut A p r)

variable {A B : Formula} {L M K : Seq} {p q r s : Code} {π ρ : Place} {n : ℕ}
  {w : Bool}

/-! ## Types and paths -/

/-- The context of the phase, with its types. The derivation before and
after the phase has the same context, literally. The directed path of
the phase runs inside this context. -/
theorem Act.context (h : Act w π p q) (t : LK p L) :
    ∃ (A : Formula) (N M : Seq) (C : Code → Code) (a b r : Code),
      Nest (N ++ M) L C ∧ p = C (.cut A a b) ∧ q = C r ∧ Cutoff w A N M a b r := by
  induction h generalizing L with
  | @here A N M a b r h =>
    cases t with
    | cut _ _ u v =>
      obtain ⟨-,e⟩ := List.cons.inj (typed_unique h.left u)
      obtain ⟨-,f⟩ := List.cons.inj (typed_unique h.right v)
      subst e; subst f
      exact ⟨_,_,_,_,_,_,_,.nil,rfl,rfl,h⟩
  | ex s _ i =>
    cases t with
    | ex _ t => obtain ⟨_,_,_,_,_,_,_,c,rfl,rfl,h⟩ := i t; exact ⟨_,_,_,_,_,_,_,c.snoc (.ex s),rfl,rfl,h⟩
  | wk A _ i =>
    cases t with
    | wk _ t => obtain ⟨_,_,_,_,_,_,_,c,rfl,rfl,h⟩ := i t; exact ⟨_,_,_,_,_,_,_,c.snoc (.wk A),rfl,rfl,h⟩
  | par _ i =>
    cases t with
    | par t => obtain ⟨_,_,_,_,_,_,_,c,rfl,rfl,h⟩ := i t; exact ⟨_,_,_,_,_,_,_,c.snoc .par,rfl,rfl,h⟩
  | ctr _ i =>
    cases t with
    | ctr t => obtain ⟨_,_,_,_,_,_,_,c,rfl,rfl,h⟩ := i t; exact ⟨_,_,_,_,_,_,_,c.snoc .ctr,rfl,rfl,h⟩
  | mixL _ i =>
    cases t with
    | mix t u =>
      obtain ⟨_,_,_,_,_,_,_,c,rfl,rfl,h⟩ := i t
      exact ⟨_,_,_,_,_,_,_,c.snoc (.mixL u),rfl,rfl,h⟩
  | mixR _ i =>
    cases t with
    | mix t u =>
      obtain ⟨_,_,_,_,_,_,_,c,rfl,rfl,h⟩ := i u
      exact ⟨_,_,_,_,_,_,_,c.snoc (.mixR t),rfl,rfl,h⟩
  | tensorL _ i =>
    cases t with
    | tensor t u =>
      obtain ⟨_,_,_,_,_,_,_,c,rfl,rfl,h⟩ := i t
      exact ⟨_,_,_,_,_,_,_,c.snoc (.tensorL u),rfl,rfl,h⟩
  | tensorR _ i =>
    cases t with
    | tensor t u =>
      obtain ⟨_,_,_,_,_,_,_,c,rfl,rfl,h⟩ := i u
      exact ⟨_,_,_,_,_,_,_,c.snoc (.tensorR t),rfl,rfl,h⟩
  | cutL _ i =>
    cases t with
    | cut _ _ t u =>
      obtain ⟨_,_,_,_,_,_,_,c,rfl,rfl,h⟩ := i t
      exact ⟨_,_,_,_,_,_,_,c.snoc (.cutL u),rfl,rfl,h⟩
  | cutR _ i =>
    cases t with
    | cut _ _ t u =>
      obtain ⟨_,_,_,_,_,_,_,c,rfl,rfl,h⟩ := i u
      exact ⟨_,_,_,_,_,_,_,c.snoc (.cutR t),rfl,rfl,h⟩

theorem Act.typed (h : Act w π p q) (t : LK p L) : LK q L := by
  obtain ⟨_,_,_,_,_,_,_,c,rfl,rfl,k⟩ := h.context t
  exact c.typed k.free.admitCuts

/-- The phase is a finite typed path from the given derivation, and it
contains a directed cut reduction. -/
theorem Act.progress (h : Act w π p q) (t : LK p L) : Directed w L p q := by
  obtain ⟨_,_,_,_,_,_,_,c,rfl,rfl,k⟩ := h.context t
  exact c.directed k.progress

/-- **A phase of LK*W stays in LK*W**, whatever rules stand around it. -/
theorem Act.slim (h : Act true π p q) (t : Slim True p L) : Slim True q L := by
  induction h generalizing L with
  | here h =>
    cases t with
    | cut _ _ u v =>
      obtain ⟨-,e⟩ := List.cons.inj (typed_unique h.left u.judges)
      obtain ⟨-,f⟩ := List.cons.inj (typed_unique h.right v.judges)
      subst e; subst f
      exact h.slim.admitCuts
  | ex s _ i => cases t with | ex _ t => exact .ex s (i t)
  | wk A _ i => cases t with | wk _ t => exact .wk A (i t)
  | par _ i => cases t with | par t => exact .par (i t)
  | ctr _ i => cases t with | ctr c t => exact .ctr c (i t)
  | mixL _ i => cases t with | mix t u => exact .mix (i t) u
  | mixR _ i => cases t with | mix t u => exact .mix t (i u)
  | tensorL _ i => cases t with | tensor t u => exact .tensor (i t) u
  | tensorR _ i => cases t with | tensor t u => exact .tensor t (i u)
  | cutL _ i => cases t with | cut _ _ t u => exact .cut _ trivial (i t) u
  | cutR _ i => cases t with | cut _ _ t u => exact .cut _ trivial t (i u)

/-! ## The names after a phase -/

lemma tags_free (h : Free p L) : tags p = [] := by
  rw [tags,sites_free h]; rfl

/-- The output has the cuts of the input except π, in the same order,
with the same names and with the same cut formulas. -/
theorem Act.tags (h : Act w π p q) : tags q = (tags p).filter fun t => t.1 ≠ π := by
  have off (b : Bool) (l : List (Place × Formula)) (ρ : Place) (h : ∀ x : Place, b::x ≠ ρ) :
      (l.map (under b)).filter (fun t => t.1 ≠ ρ) = l.map (under b) := by
    rw [List.filter_eq_self]
    intro t m
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp m
    exact decide_eq_true (h u.1)
  have on (b : Bool) (l : List (Place × Formula)) (ρ : Place) :
      (l.map (under b)).filter (fun t => t.1 ≠ b::ρ) =
        (l.filter fun t => t.1 ≠ ρ).map (under b) := by
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro t _
    simp [under]
  induction h with
  | here h =>
    simp [tags_free h.free,tags_free h.left,tags_free h.right]
  | ex | wk | par | ctr => simpa
  | mixL _ i | tensorL _ i =>
    simp only [tags_mix,tags_tensor,List.filter_append,on,i]
    rw [off true _ _ (by simp)]
  | mixR _ i | tensorR _ i =>
    simp only [tags_mix,tags_tensor,List.filter_append,on,i]
    rw [off false _ _ (by simp)]
  | cutL _ i =>
    simp only [tags_cut,i]
    rw [List.filter_cons_of_pos (by simp),List.filter_append,on,off true _ _ (by simp)]
  | cutR _ i =>
    simp only [tags_cut,i]
    rw [List.filter_cons_of_pos (by simp),List.filter_append,on,off false _ _ (by simp)]

theorem Act.places (h : Act w π p q) : places q = (places p).filter fun ρ => ρ ≠ π := by
  rw [← tags_places,← tags_places,h.tags,List.filter_map]
  rfl

/-- A cut that remains keeps its formula. -/
theorem Act.kept (h : Act w π p q) (n : ρ ≠ π) : (ρ,A) ∈ Derivation.tags q ↔ (ρ,A) ∈ Derivation.tags p := by
  rw [h.tags]; simp [n]

/-! ## A phase is possible exactly at the ready cuts -/

theorem Act.ready (h : Act w π p q) : Ready π p := by
  induction h with
  | here h => exact ready_here.mpr ⟨Judges.places h.left,Judges.places h.right⟩
  | ex _ _ i | wk _ _ i | par _ i | ctr _ i => exact i
  | mixL _ i => exact ready_mixL.mpr i
  | mixR _ i => exact ready_mixR.mpr i
  | tensorL _ i => exact ready_tensorL.mpr i
  | tensorR _ i => exact ready_tensorR.mpr i
  | cutL _ i => exact ready_cutL.mpr i
  | cutR _ i => exact ready_cutR.mpr i

theorem Ready.act (h : Ready π p) (t : LK p L) : ∃ q, Act w π p q := by
  induction t generalizing π with
  | one | ax => cases h.1
  | ex s _ i => obtain ⟨_,k⟩ := i h; exact ⟨_,k.ex s⟩
  | wk A _ i => obtain ⟨_,k⟩ := i h; exact ⟨_,k.wk A⟩
  | par _ i => obtain ⟨_,k⟩ := i h; exact ⟨_,k.par⟩
  | ctr _ i => obtain ⟨_,k⟩ := i h; exact ⟨_,k.ctr⟩
  | tensor _ _ i j =>
    match π with
    | [] => have m := h.1; simp at m
    | false::_ => obtain ⟨_,k⟩ := i (ready_tensorL.mp h); exact ⟨_,k.tensorL⟩
    | true::_ => obtain ⟨_,k⟩ := j (ready_tensorR.mp h); exact ⟨_,k.tensorR⟩
  | mix _ _ i j =>
    match π with
    | [] => have m := h.1; simp at m
    | false::_ => obtain ⟨_,k⟩ := i (ready_mixL.mp h); exact ⟨_,k.mixL⟩
    | true::_ => obtain ⟨_,k⟩ := j (ready_mixR.mp h); exact ⟨_,k.mixR⟩
  | cut A _ a b i j =>
    match π with
    | [] =>
      obtain ⟨u,v⟩ := ready_here.mp h
      obtain ⟨r,k⟩ := cutoff_total ((places_free a).mp u) ((places_free b).mp v)
      exact ⟨r,.here k⟩
    | false::_ => obtain ⟨_,k⟩ := i (ready_cutL.mp h); exact ⟨_,k.cutL⟩
    | true::_ => obtain ⟨_,k⟩ := j (ready_cutR.mp h); exact ⟨_,k.cutR⟩

/-- Totality for every permitted choice. -/
theorem act_iff_ready (t : LK p L) : (∃ q, Act w π p q) ↔ Ready π p :=
  ⟨fun ⟨_,h⟩ => h.ready,fun h => h.act t⟩

/-! ## Independent phases -/

/-- Two phases at different ready cuts of the same derivation can be
performed in both orders. The two orders use the same chosen results and
end in the same derivation. -/
theorem Act.diamond (h : Act w π p q) (g : Act w ρ p r) (n : π ≠ ρ) :
    ∃ s, Act w ρ q s ∧ Act w π r s := by
  induction h generalizing ρ r with
  | here h =>
    exact absurd (ready_here.mpr ⟨Judges.places h.left,Judges.places h.right⟩ |>.2 _ g.ready.1
      List.nil_prefix).symm n
  | ex s _ i => cases g with | ex _ g => obtain ⟨_,a,b⟩ := i g n; exact ⟨_,a.ex s,b.ex s⟩
  | wk A _ i => cases g with | wk _ g => obtain ⟨_,a,b⟩ := i g n; exact ⟨_,a.wk A,b.wk A⟩
  | par _ i => cases g with | par g => obtain ⟨_,a,b⟩ := i g n; exact ⟨_,a.par,b.par⟩
  | ctr _ i => cases g with | ctr g => obtain ⟨_,a,b⟩ := i g n; exact ⟨_,a.ctr,b.ctr⟩
  | mixL h i =>
    cases g with
    | mixL g => obtain ⟨_,a,b⟩ := i g (by simpa using n); exact ⟨_,a.mixL,b.mixL⟩
    | mixR g => exact ⟨_,.mixR g,.mixL h⟩
  | mixR h i =>
    cases g with
    | mixL g => exact ⟨_,.mixL g,.mixR h⟩
    | mixR g => obtain ⟨_,a,b⟩ := i g (by simpa using n); exact ⟨_,a.mixR,b.mixR⟩
  | tensorL h i =>
    cases g with
    | tensorL g => obtain ⟨_,a,b⟩ := i g (by simpa using n); exact ⟨_,a.tensorL,b.tensorL⟩
    | tensorR g => exact ⟨_,.tensorR g,.tensorL h⟩
  | tensorR h i =>
    cases g with
    | tensorL g => exact ⟨_,.tensorL g,.tensorR h⟩
    | tensorR g => obtain ⟨_,a,b⟩ := i g (by simpa using n); exact ⟨_,a.tensorR,b.tensorR⟩
  | cutL h i =>
    cases g with
    | here g =>
      have m := h.ready.1
      rw [Judges.places g.left] at m
      cases m
    | cutL g => obtain ⟨_,a,b⟩ := i g (by simpa using n); exact ⟨_,a.cutL,b.cutL⟩
    | cutR g => exact ⟨_,.cutR g,.cutL h⟩
  | cutR h i =>
    cases g with
    | here g =>
      have m := h.ready.1
      rw [Judges.places g.right] at m
      cases m
    | cutL g => exact ⟨_,.cutL g,.cutR h⟩
    | cutR g => obtain ⟨_,a,b⟩ := i g (by simpa using n); exact ⟨_,a.cutR,b.cutR⟩

/-- Two successive phases can be exchanged when the second cut does not
stand below the first one. The result is the same expression. -/
theorem Act.exchange (h : Act w π p q) (g : Act w ρ q r) (n : ¬ ρ <+: π) :
    ∃ s, Act w ρ p s ∧ Act w π s r := by
  induction h generalizing ρ r with
  | here h =>
    have m := g.ready.1
    rw [Judges.places h.free] at m
    cases m
  | ex s _ i => cases g with | ex _ g => obtain ⟨_,a,b⟩ := i g n; exact ⟨_,a.ex s,b.ex s⟩
  | wk A _ i => cases g with | wk _ g => obtain ⟨_,a,b⟩ := i g n; exact ⟨_,a.wk A,b.wk A⟩
  | par _ i => cases g with | par g => obtain ⟨_,a,b⟩ := i g n; exact ⟨_,a.par,b.par⟩
  | ctr _ i => cases g with | ctr g => obtain ⟨_,a,b⟩ := i g n; exact ⟨_,a.ctr,b.ctr⟩
  | mixL h i =>
    cases g with
    | mixL g => obtain ⟨_,a,b⟩ := i g (by simpa using n); exact ⟨_,a.mixL,b.mixL⟩
    | mixR g => exact ⟨_,.mixR g,.mixL h⟩
  | mixR h i =>
    cases g with
    | mixL g => exact ⟨_,.mixL g,.mixR h⟩
    | mixR g => obtain ⟨_,a,b⟩ := i g (by simpa using n); exact ⟨_,a.mixR,b.mixR⟩
  | tensorL h i =>
    cases g with
    | tensorL g => obtain ⟨_,a,b⟩ := i g (by simpa using n); exact ⟨_,a.tensorL,b.tensorL⟩
    | tensorR g => exact ⟨_,.tensorR g,.tensorL h⟩
  | tensorR h i =>
    cases g with
    | tensorL g => exact ⟨_,.tensorL g,.tensorR h⟩
    | tensorR g => obtain ⟨_,a,b⟩ := i g (by simpa using n); exact ⟨_,a.tensorR,b.tensorR⟩
  | cutL h i =>
    cases g with
    | here => exact absurd List.nil_prefix n
    | cutL g => obtain ⟨_,a,b⟩ := i g (by simpa using n); exact ⟨_,a.cutL,b.cutL⟩
    | cutR g => exact ⟨_,.cutR g,.cutL h⟩
  | cutR h i =>
    cases g with
    | here => exact absurd List.nil_prefix n
    | cutL g => exact ⟨_,.cutL g,.cutR h⟩
    | cutR g => obtain ⟨_,a,b⟩ := i g (by simpa using n); exact ⟨_,a.cutR,b.cutR⟩

end PWS.LKStar.Units.Structural.Derivation
