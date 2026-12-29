import ProofsWithoutSyntax.LKStarUnitECompoundExact

/-! G7e. The number of copies in a cut on ⊤ ∧ a.

Count the positive wires and the truth wires of a premise and subtract its
tensors. Every axiom contributes one, a tensor joins two proofs and loses
one, and Mix loses nothing. The count is therefore one exactly when there
is no Mix. In that case a ⊤ standing at a root is alone, so the premise at
⊤ of a marked tensor has nothing to erase, and every marked tensor brings
exactly one copy of the receiving context. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Compound

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val NetAt)
open Cell

/-! ## Axioms without tensors -/

section
variable {ι : Type} {x y z : Cell ι}

/-- Positive wires and truth wires, without the tensors. -/
def gain : Formula → (Path → ℕ) → ℤ
  | .lit _ s,τ => if s then 0 else (τ [] : ℤ)
  | .top,τ => (τ [] : ℤ)
  | .bot,_ => 0
  | .conj A B,τ =>
      gain A (fun π => τ (false :: π)) + gain B (fun π => τ (true :: π)) - (τ [] : ℤ)
  | .disj A B,τ => gain A (fun π => τ (false :: π)) + gain B (fun π => τ (true :: π))

lemma gain_add (A : Formula) (σ τ : Path → ℕ) :
    gain A (fun π => σ π + τ π) = gain A σ + gain A τ := by
  induction A generalizing σ τ with
  | lit a s => cases s <;> simp [gain]
  | top => simp [gain]
  | bot => simp [gain]
  | conj A B i j => simp only [gain,i,j]; push_cast; ring
  | disj A B i j => simp only [gain,i,j]; ring

lemma gain_none (A : Formula) : gain A (fun _ => 0) = 0 := by
  induction A with
  | lit a s => cases s <;> simp [gain]
  | top => simp [gain]
  | bot => rfl
  | conj A B i j => simp [gain,i,j]
  | disj A B i j => simp [gain,i,j]

def Cell.gain (x : Cell ι) : ℤ := Compound.gain x.ty x.tally

@[simp] lemma gain_gap (A : Formula) : (gap (ι:=ι) A).gain = 0 := gain_none A

lemma gain_par (x y : Cell ι) : (par x y).gain = x.gain + y.gain := by
  unfold Cell.gain
  rw [par_ty]
  simp only [Compound.gain,tally_par]

lemma gain_join (a b : Val ι) :
    (hit (Perm.andVal a b)).gain = (hit a).gain + (hit b).gain - 1 := by
  change Compound.gain (conj a.1 b.1) _ = _
  simp only [Compound.gain,tally_join]
  rfl

lemma gain_atom (a : ℕ) (s : Bool) (i : ι) :
    (hit (atom a s i)).gain = if s then 0 else 1 := by
  change Compound.gain (lit a s) _ = _
  simp only [Compound.gain,tally_atom]
  cases s <;> simp

lemma gain_truth (i : ι) : (hit (truth i)).gain = 1 := by
  change Compound.gain top _ = _
  simp only [Compound.gain,tally_truth]
  simp

lemma AddCell.gain (h : AddCell x y z) : z.gain = x.gain + y.gain := by
  unfold Cell.gain
  rw [h.types.2,← h.types.1,← gain_add]
  exact congrArg _ (funext h.tally)

lemma AddCell.dead (h : AddCell x y z) : z.val = none ↔ x.val = none ∧ y.val = none := by
  cases h <;> simp [Cell.val]

lemma par_dead (x y : Cell ι) : (par x y).val = none ↔ x.val = none ∧ y.val = none := by
  cases x <;> cases y <;> simp [par,Cell.val]

end

variable {R : Cut} {A B : Formula} {x y z u v : Slot} {l m d e f p q k : Rows} {w t : Marks}
  {n : ℕ} {a : ℕ} {s b : Bool}

def credit (w : Marks) : ℤ := (w.map fun u => u.1.gain).sum

@[simp] lemma credit_cons (u : Mark) (w : Marks) : credit (u :: w) = u.1.gain + credit w := by
  simp [credit]
lemma credit_mark (x : Slot) (b : Bool) (w : Marks) :
    credit ((x,b) :: w) = x.gain + credit w := credit_cons _ _
@[simp] lemma credit_nil : credit [] = 0 := rfl
@[simp] lemma credit_app (w t : Marks) : credit (w ++ t) = credit w + credit t := by
  simp [credit]
lemma credit_perm (h : w.Perm t) : credit w = credit t := (h.map _).sum_eq

/-- The number of live slots. -/
def alive (w : Marks) : ℕ := w.countP fun u => u.1.val.isSome

@[simp] lemma alive_cons (u : Mark) (w : Marks) :
    alive (u :: w) = alive w + if u.1.val.isSome then 1 else 0 := List.countP_cons
@[simp] lemma alive_app (w t : Marks) : alive (w ++ t) = alive w + alive t := List.countP_append
lemma alive_perm (h : w.Perm t) : alive w = alive t := h.countP_eq _

lemma alive_pos {u : Mark} (m : u ∈ w) (h : u.1.val ≠ none) : 0 < alive w :=
  List.countP_pos_iff.mpr ⟨u,m,Option.isSome_iff_ne_none.mpr h⟩

lemma alive_zero (h : alive w = 0) :
    counts (stay w) = times 0 (counts (stay w)) ∧ ∀ π, load w π = 0 := by
  induction w with
  | nil => exact ⟨rfl,fun _ => rfl⟩
  | cons u w ih =>
    rw [alive_cons] at h
    have h₁ : alive w = 0 := by omega
    have h₂ : u.1.val = none := by
      by_contra n
      rw [ite_eq_left (Option.isSome_iff_ne_none.mpr n)] at h
      omega
    obtain ⟨i,j⟩ := ih h₁
    have g := tally_zero.mpr h₂
    rcases u with ⟨x,_|_⟩
    · exact ⟨congrArg₂ List.cons (by change x.tally = 0 • x.tally; rw [g,smul_zero]) i,j⟩
    · refine ⟨i,fun π => ?_⟩
      rw [load_true,j,congrFun g π]; rfl

/-- One live ⊤ row leaves no other live row. -/
def Alone (w : Marks) : Prop := ∀ u ∈ w, u.1.ty = top → u.1.val ≠ none → alive w ≤ 1

lemma Alone.merge (h : Alone ((x,b) :: (y,b) :: w)) (g : v.val = none ↔ x.val = none ∧ y.val = none)
    (ht : v.ty = top → x.ty = top ∧ y.ty = top) : Alone ((v,b) :: w) := by
  intro u m tu lu
  have hv : (if v.val.isSome then 1 else 0) ≤
      (if x.val.isSome then 1 else 0) + (if y.val.isSome then 1 else 0) := by
    by_cases o : v.val = none
    · simp [o]
    · rw [g,not_and_or] at o
      have : (if v.val.isSome then 1 else 0) ≤ 1 := by split <;> omega
      rcases o with o|o
      · rw [ite_eq_left (c:=x.val.isSome) (Option.isSome_iff_ne_none.mpr o)]; omega
      · rw [ite_eq_left (c:=y.val.isSome) (Option.isSome_iff_ne_none.mpr o)]; omega
  have key : alive ((x,b) :: (y,b) :: w) ≤ 1 := by
    rcases List.mem_cons.mp m with rfl|m
    · obtain ⟨tx,ty⟩ := ht tu
      by_cases o : x.val = none
      · have o' : y.val ≠ none := fun o' => lu (g.mpr ⟨o,o'⟩)
        exact h (y,b) (by simp) ty o'
      · exact h (x,b) (by simp) tx o
    · exact h u (by simp [m]) tu lu
  simp only [alive_cons] at key ⊢
  omega

/-- Every traversal has an axiom to spare for each of its tensors, and one
more. If only one is left then a ⊤ at a root is the whole proof. -/
theorem Sweep.credit (h : Sweep forest R A z f w p k) : 1 ≤ Compound.credit w ∧
    (Compound.credit w = 1 → Alone w) := by
  induction h with
  | one i =>
    refine ⟨?_,fun _ u m _ _ => ?_⟩
    · rw [credit_cons,credit_nil]
      change 1 ≤ (hit (truth i)).gain + 0
      rw [gain_truth]; rfl
    · rw [alive_cons]; change 0 + _ ≤ 1; split <;> omega
  | ax a i | plugL i r | plugR i r =>
    constructor
    · rw [credit_cons,credit_cons,credit_nil]
      change 1 ≤ (hit (atom _ false i)).gain + ((hit (atom _ true i)).gain + 0)
      rw [gain_atom,gain_atom]; simp
    · intro _ u m tu
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl <;> cases tu
  | perm r _ ih =>
    rw [← credit_perm r.perm]
    refine ih.imp_right fun g c u m tu lu => ?_
    rw [← alive_perm r.perm]
    exact g c u (r.perm.mem_iff.mpr m) tu lu
  | gap B _ ih =>
    rw [credit_cons,gain_gap,zero_add]
    refine ih.imp_right fun g c u m tu lu => ?_
    rcases List.mem_cons.mp m with rfl|m
    · exact (lu rfl).elim
    · exact g c u m tu lu
  | @par x y a b w l d _ ih =>
    have e : Compound.credit ((forest.fork x y,false) :: w) =
        Compound.credit ((x,false) :: (y,false) :: w) := by
      rw [credit_cons,credit_cons,credit_cons,← add_assoc]
      exact congrArg (· + _) (gain_par x y)
    rw [e]
    refine ih.imp_right fun g c => (g c).merge (par_dead x y) fun h => ?_
    change (Compound.par x y).ty = top at h
    rw [par_ty] at h; cases h
  | @sum x y u a b c w l d r _ _ ih =>
    change AddCell x y u at r
    rw [show Compound.credit ((u,false) :: w) = Compound.credit ((x,false) :: (y,false) :: w) by
      rw [credit_cons,credit_cons,credit_cons,← add_assoc,r.gain]]
    exact ih.imp_right fun g c => (g c).merge r.dead fun h =>
      ⟨r.types.2.symm.trans h,r.types.1.symm.trans (r.types.2.symm.trans h)⟩
  | @split x y u w l d r _ ih =>
    change AddCell x y u at r
    rw [show Compound.credit ((u,true) :: w) = Compound.credit ((x,true) :: (y,true) :: w) by
      rw [credit_cons,credit_cons,credit_cons,← add_assoc,r.gain]]
    exact ih.imp_right fun g c => (g c).merge r.dead fun h =>
      ⟨r.types.2.symm.trans h,r.types.1.symm.trans (r.types.2.symm.trans h)⟩
  | mix _ _ _ i j =>
    rw [credit_app]
    have := i.1
    have := j.1
    exact ⟨by omega,fun c => by omega⟩
  | @tensor b c x y u w t l m d e p k _ _ _ i j | @fire b c x y w t l m d e p k _ _ _ _ i j =>
    obtain ⟨i₁,i₂⟩ := i
    obtain ⟨j₁,j₂⟩ := j
    have g : (forest.join b c).gain = (hit b).gain + (hit c).gain - 1 := gain_join b c
    simp only [credit_cons,credit_app] at i₁ i₂ j₁ j₂ ⊢
    rw [g]
    refine ⟨by omega,fun h u m tu lu => ?_⟩
    have hb : alive ((hit b,false) :: w) = alive w + 1 := by rw [alive_cons]; rfl
    have hc : alive ((hit c,false) :: t) = alive t + 1 := by rw [alive_cons]; rfl
    rcases List.mem_cons.mp m with rfl|m
    · cases tu
    · rcases List.mem_append.mp m with m|m
      · have := i₂ (by omega) u (by simp [m]) tu lu
        have := alive_pos m lu
        omega
      · have := j₂ (by omega) u (by simp [m]) tu lu
        have := alive_pos m lu
        omega

/-! ## Marked tensors -/

/-- A marked slot carries the cut formula. -/
theorem Sweep.marked (h : Sweep forest R A z f w p k) : ∀ u ∈ w, u.2 = true → u.1.ty = A := by
  induction h with
  | one | ax => simp
  | plugL i r =>
    intro u m h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · exact r
    · cases h
  | plugR i r =>
    intro u m h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · cases h
    · exact r
  | perm r _ ih => exact fun u m => ih u (r.perm.mem_iff.mpr m)
  | gap B _ ih => simpa using ih
  | par _ ih => simpa using ih
  | sum _ _ _ ih => simpa using ih
  | @split x y u w l d r _ ih =>
    change AddCell x y u at r
    simp only [List.mem_cons,forall_eq_or_imp,forall_const] at ih ⊢
    exact ⟨r.types.2.trans ih.1,ih.2.2⟩
  | mix _ _ _ i j =>
    exact fun u m => (List.mem_append.mp m).elim (i u) (j u)
  | tensor _ _ _ i j =>
    simp only [List.mem_cons,forall_eq_or_imp,List.mem_append] at i j ⊢
    exact ⟨fun h => (by cases h),fun u m => m.elim (i.2 u) (j.2 u)⟩
  | fire r _ _ _ i j =>
    simp only [List.mem_cons,forall_eq_or_imp,List.mem_append] at i j ⊢
    exact ⟨fun _ => r,fun u m => m.elim (i.2 u) (j.2 u)⟩

lemma tally_right (e : x.ty = conj B (lit a s)) : x.tally [] ≤ x.tally [true] := by
  rcases x with C|⟨C,t⟩
  · exact le_rfl
  · change C = _ at e
    subst C
    change Multiset.card t.terms ≤
      (t.terms.map fun w => Multiset.card (Expansion.terms (α:=ℕ) w.2)).sum
    have := Multiset.card_nsmul_le_sum
      (s:=t.terms.map fun w => Multiset.card (Expansion.terms (α:=ℕ) w.2)) (a:=1) (by
        intro n m
        obtain ⟨w,_,rfl⟩ := Multiset.mem_map.mp m
        exact Multiset.card_pos.mpr (Expansion.nonempty (α:=ℕ) w.2))
    simpa using this

lemma load_right (h : ∀ u ∈ w, u.2 = true → u.1.ty = conj B (lit a s)) :
    load w [] ≤ load w [true] := by
  induction w with
  | nil => exact le_rfl
  | cons u w ih =>
    obtain ⟨g,h'⟩ := List.forall_mem_cons.mp h
    rcases u with ⟨x,_|_⟩
    · exact ih h'
    · exact Nat.add_le_add (tally_right (g rfl)) (ih h')

lemma load_split (r : AddCell x y v) (π : Path) :
    load ((v,true) :: w) π = load ((x,true) :: (y,true) :: w) π := by
  rw [load_true,load_true,load_true,r.tally π,add_assoc]

lemma load_join (b c : Val ℕ) (w t : Marks) (π : Path) :
    load ((hit (Perm.andVal b c),true) :: (w ++ t)) π =
      (hit (Perm.andVal b c)).tally π + (load w π + load t π) := by
  rw [load_true,load_app]

/-- A premise without Mix on ⊤ ∧ a, against ⊥ ∨ ¬a. Every marked tensor
brings one copy of the receiving context, and nothing is lost. -/
theorem Sweep.guarded
    (h : Sweep forest (run forest n) (conj top (lit a s)) (Compound.par (Cell.gap bot) v) f w p k)
    (tv : v.ty = lit a (!s)) (hv : v.tally [] = 1) (single : load w [true] = load w [])
    (c : Compound.credit w = 1) :
    counts p = counts (stay w) ∧ counts k = times (load w []) (counts f) := by
  have ez : (Compound.par (Cell.gap bot) v).ty = (conj top (lit a s)).dual := by
    rw [par_ty,tv]; rfl
  induction h with
  | one | ax => exact ⟨rfl,counts_blanks _⟩
  | plugL _ r | plugR _ r => cases r
  | perm r _ ih =>
    rw [← load_perm r.perm,← load_perm r.perm] at single
    rw [← load_perm r.perm]
    exact (ih single ((credit_perm r.perm).trans c)).imp_left r.counts
  | gap B _ ih => exact (ih single (by simpa using c)).imp_left (congrArg (List.cons _))
  | @par x y a' b' w l d _ ih =>
    refine (ih single ?_).imp_left fun h => ?_
    · rw [← c,credit_cons,credit_cons,credit_cons,← add_assoc]
      exact congrArg (· + _) (gain_par x y).symm
    · obtain ⟨i,h⟩ := List.cons.inj h
      obtain ⟨j,h⟩ := List.cons.inj h
      refine congrArg₂ List.cons (funext fun π => ?_) h
      change (Compound.par _ _).tally π = (Compound.par _ _).tally π
      rw [tally_par,tally_par]
      rcases π with _|⟨_|_,π⟩ <;> [rfl; exact congrFun i π; exact congrFun j π]
  | @sum x y u a' b' c' w l d r r' _ ih =>
    change AddCell _ _ _ at r
    change AddCell _ _ _ at r'
    refine (ih single ?_).imp_left fun h => ?_
    · rw [← c,credit_cons,credit_cons,credit_cons,← add_assoc,r.gain]
    · obtain ⟨i,h⟩ := List.cons.inj h
      obtain ⟨j,h⟩ := List.cons.inj h
      refine congrArg₂ List.cons (funext fun π => ?_) h
      rw [r.tally,r'.tally,congrFun i π,congrFun j π]
  | @split x y u w l d r _ ih =>
    change AddCell _ _ _ at r
    rw [load_split r] at single ⊢
    rw [load_split r] at single
    exact ih single (by rw [← c,credit_cons,credit_cons,credit_cons,← add_assoc,r.gain])
  | mix hb hc _ _ _ =>
    rw [credit_app] at c
    have := hb.credit.1
    have := hc.credit.1
    omega
  | @tensor b c' x y u w t l m d e p k hb hc g i j =>
    have b₁ := hb.credit.1
    have c₁ := hc.credit.1
    have lb := load_right hb.marked
    have lc := load_right hc.marked
    have g₀ : (forest.join b c').gain = (hit b).gain + (hit c').gain - 1 := gain_join b c'
    simp only [credit_cons,credit_app,g₀] at c b₁ c₁
    simp only [load_false,load_app] at single lb lc ⊢
    obtain ⟨a₁,a₂⟩ := i (by simp only [load_false]; omega) (by rw [credit_mark]; omega)
    obtain ⟨d₁,d₂⟩ := j (by simp only [load_false]; omega) (by rw [credit_mark]; omega)
    obtain ⟨a₀,a₃⟩ := List.cons.inj a₁
    obtain ⟨d₀,d₃⟩ := List.cons.inj d₁
    have a₃ : counts l = counts (stay w) := a₃
    have d₃ : counts m = counts (stay t) := d₃
    obtain ⟨x,rfl⟩ := hit_of a₀
    obtain ⟨y,rfl⟩ := hit_of d₀
    obtain ⟨g₁,g₂,F⟩ := Rejoin.pieces g
    refine ⟨congrArg₂ List.cons ?_ ?_,F.times (by rw [counts_tag,a₂,load_false])
      (by rw [counts_tag,d₂,load_false])⟩
    · rw [g₁]
      change _ = (hit (Perm.andVal b c')).tally
      funext π
      rw [tally_join,tally_join]
      rcases π with _|⟨_|_,π⟩ <;> [rfl; exact congrFun a₀ π; exact congrFun d₀ π]
    · change counts p = counts (stay (w ++ t))
      rw [g₂,a₃,d₃,stay_app,counts_app]
  | @fire b c' x y w t l m d e p k r hb hc g i j =>
    obtain ⟨tb,tc⟩ := conj.inj r
    have b₁ := hb.credit
    have c₁ := hc.credit.1
    have lb := load_right hb.marked
    have lc := load_right hc.marked
    have g₀ : (forest.join b c').gain = (hit b).gain + (hit c').gain - 1 := gain_join b c'
    have o : 0 < (hit c').tally [] := by
      rcases c' with ⟨C,t'⟩
      change C = _ at tc
      subst C
      exact Multiset.card_pos.mpr (Expansion.nonempty (α:=ℕ) t')
    simp only [credit_cons,credit_app,g₀] at c b₁ c₁
    change load ((hit (Perm.andVal b c'),true) :: (w ++ t)) [true] =
      load ((hit (Perm.andVal b c'),true) :: (w ++ t)) [] at single
    rw [load_join,load_join,tally_join,tally_join] at single
    simp only [load_false] at single lb lc
    -- the premise at ⊤ has no other live row
    obtain ⟨b₁,b₂⟩ := b₁
    have dead : alive w = 0 := by
      have := b₂ (by omega) (hit b,false) (by simp) tb (by simp [Cell.val])
      rw [alive_cons] at this
      change alive w + 1 ≤ 1 at this
      omega
    obtain ⟨w₁,w₂⟩ := alive_zero dead
    obtain ⟨a₁,a₂⟩ := i (by simp only [load_false]; omega) (by rw [credit_mark]; omega)
    obtain ⟨d₁,d₂⟩ := j (by simp only [load_false]; omega) (by rw [credit_mark]; omega)
    obtain ⟨a₀,a₃⟩ := List.cons.inj a₁
    obtain ⟨d₀,d₃⟩ := List.cons.inj d₁
    have a₃ : counts l = counts (stay w) := a₃
    have d₃ : counts m = counts (stay t) := d₃
    obtain ⟨x,rfl⟩ := hit_of a₀
    have hy := hc.typed (run_typed n) ez
    simp only [stay_false,ctx_cons,List.cons.injEq] at hy
    obtain ⟨g₁,g₂⟩ := Principal.guard g (hy.1.1.trans tc) tv (by simp [Cell.val])
      ((congrFun d₀ []).trans (by change (hit c').tally [] = 1; omega)) hv
      (hb.typed (run_typed n) ez).2 (by rw [d₂,load_false])
    constructor
    · rw [g₁,a₃,d₃,stay_true,stay_app,counts_app,← w₁]
    · change counts k = times (load ((hit (Perm.andVal b c'),true) :: (w ++ t)) []) (counts f)
      rw [g₂,load_join,tally_join,w₂]
      exact congrArg (fun n => times n (counts f))
        (by change load t [] + 1 = 1 + (0 + load t []); omega)

/-- A single marked tensor brings one copy, also in the presence of Mix. -/
theorem Sweep.once
    (h : Sweep forest (run forest n) (conj top (lit a s)) (Compound.par (Cell.gap bot) v) f w p k)
    (tv : v.ty = lit a (!s)) (hv : v.tally [] = 1) (single : load w [true] = load w [])
    (c : load w [] = 1) : counts k = counts f := by
  have ez : (Compound.par (Cell.gap bot) v).ty = (conj top (lit a s)).dual := by
    rw [par_ty,tv]; rfl
  induction h with
  | one | ax => cases c
  | plugL _ r | plugR _ r => cases r
  | perm r _ ih =>
    rw [← load_perm r.perm,← load_perm r.perm] at single
    exact ih single ((load_perm r.perm _).trans c)
  | gap B _ ih => exact ih single c
  | par _ ih => exact ih single c
  | sum _ _ _ ih => exact ih single c
  | @split x y u w l d r _ ih =>
    change AddCell _ _ _ at r
    rw [load_split r,load_split r] at single
    exact ih single ((load_split r _).symm.trans c)
  | @mix w t l m d e p k hb hc g i j =>
    obtain ⟨rfl,F⟩ := g
    have lb := load_right hb.marked
    have lc := load_right hc.marked
    rw [load_app] at c
    rw [load_app,load_app] at single
    rcases (by omega : load w [] = 1 ∧ load t [] = 0 ∨ load w [] = 0 ∧ load t [] = 1) with
      ⟨o₁,o₂⟩|⟨o₁,o₂⟩
    · have := F.times (a:=1) (b:=0) (T:=counts f)
        (by rw [counts_tag,times_one]; exact i (by omega) o₁)
        (by rw [counts_tag,(hc.exact (.inr o₂)).2,o₂])
      rwa [add_zero,times_one] at this
    · have := F.times (a:=0) (b:=1) (T:=counts f)
        (by rw [counts_tag,(hb.exact (.inr o₁)).2,o₁])
        (by rw [counts_tag,times_one]; exact j (by omega) o₂)
      rwa [zero_add,times_one] at this
  | @tensor b c' x y u w t l m d e p k hb hc g i j =>
    have lb := load_right hb.marked
    have lc := load_right hc.marked
    simp only [load_false,load_app] at c single lb lc
    rcases (by omega : load w [] = 1 ∧ load t [] = 0 ∨ load w [] = 0 ∧ load t [] = 1) with
      ⟨o₁,o₂⟩|⟨o₁,o₂⟩
    · obtain ⟨d₁,d₂⟩ := hc.exact (.inr o₂)
      obtain ⟨y,rfl⟩ := hit_of (List.cons.inj d₁).1
      rw [← times_one (counts f)]
      exact Rejoin.first g (by rw [times_one]; exact i (by simp only [load_false]; omega) o₁)
        (by rw [d₂,load_false,o₂])
    · obtain ⟨d₁,d₂⟩ := hb.exact (.inr o₁)
      obtain ⟨x,rfl⟩ := hit_of (List.cons.inj d₁).1
      rw [← times_one (counts f)]
      exact Rejoin.second g (by rw [d₂,load_false,o₁])
        (by rw [times_one]; exact j (by simp only [load_false]; omega) o₂)
  | @fire b c' x y w t l m d e p k r hb hc g i j =>
    obtain ⟨tb,tc⟩ := conj.inj r
    have lb := load_right hb.marked
    have lc := load_right hc.marked
    have o : 0 < (hit c').tally [] := by
      rcases c' with ⟨C,t'⟩
      change C = _ at tc
      subst C
      exact Multiset.card_pos.mpr (Expansion.nonempty (α:=ℕ) t')
    change load ((hit (Perm.andVal b c'),true) :: (w ++ t)) [true] =
      load ((hit (Perm.andVal b c'),true) :: (w ++ t)) [] at single
    change load ((hit (Perm.andVal b c'),true) :: (w ++ t)) [] = 1 at c
    rw [load_join,load_join,tally_join,tally_join] at single
    rw [load_join,tally_join] at c
    simp only [load_false] at single lb lc c
    obtain ⟨a₁,a₂⟩ := hb.exact (.inr (by rw [load_false]; omega))
    obtain ⟨d₁,d₂⟩ := hc.exact (.inr (by rw [load_false]; omega))
    obtain ⟨x,rfl⟩ := hit_of (List.cons.inj a₁).1
    have hy := hc.typed (run_typed n) ez
    simp only [stay_false,ctx_cons,List.cons.injEq] at hy
    obtain ⟨_,g₂⟩ := Principal.guard (N:=0) g (hy.1.1.trans tc) tv (by simp [Cell.val])
      ((congrFun (List.cons.inj d₁).1 []).trans (by change (hit c').tally [] = 1; omega)) hv
      (hb.typed (run_typed n) ez).2
      (by rw [d₂,load_false]; exact congrArg (fun n => times n (counts f)) (by omega))
    rwa [zero_add,times_one] at g₂

/-! ## The whole cut -/

/-- The cut of ⊤ ∧ a against ⊥ ∨ ¬a, both live, with one wire for each
occurrence of a. -/
theorem guard_calculation (h : Calculate forest x l (par (gap bot) v) m p q)
    (tx : x.ty = conj top (lit a s)) (tv : v.ty = lit a (!s)) (hx : x.val ≠ none)
    (hv : v.tally [] = 1) (single : x.tally [true] = x.tally []) :
    (credit ((x,true) :: quiet l) = 1 →
      counts p = counts l ∧ counts q = times (x.tally []) (counts m)) ∧
    (x.tally [] = 1 → counts q = counts m) := by
  unfold Calculate at h
  generalize rank x.ty = n at h
  have hz : (par (gap bot) v).val ≠ none := fun e => by
    rw [tally_zero.mpr ((par_dead _ _).mp e).2] at hv
    cases hv
  cases n with
  | zero => exact h.elim
  | succ n =>
    generalize hu : par (gap bot) v = u at h hz
    cases h with
    | erase g => cases g with
      | left => exact (hx rfl).elim
      | right => exact (hz rfl).elim
    | left _ _ g =>
      subst hu
      have g := g.2
      rw [tx] at g
      have e (π : Path) : load ((x,true) :: quiet l) π = x.tally π := by
        rw [load_true,load_quiet,add_zero]
      constructor
      · intro c
        obtain ⟨u,v⟩ := g.guarded tv hv (by rw [e,e,single]) c
        rw [stay_true,quiet_stay] at u
        rw [e] at v
        exact ⟨u,v⟩
      · exact fun c => g.once tv hv (by rw [e,e,single]) (by rw [e,c])
    | right _ _ g =>
      subst hu
      have := g.1
      rw [par_ty] at this
      exact this.elim

end PWS.LKStar.Units.Structural.Compound
