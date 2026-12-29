import ProofsWithoutSyntax.LKStarG13UnitIdem

/-! # G13 A1, L3 and L4: unit-free steps become steps with units

`back S` maps a rotation to a rotation or to an equality (`rotation_back`). `LKStarG13UnitBackRule`
has the same statement for the schemes of `Trim.trim` and `tiny`. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.G13.Away

open PWS.LKStar.Units PWS.LKStar.Units.Structural PWS.LKStar.Units.Formula
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Incomp commMap assocMap Indep)
open PWS.LKStar.Units.Structural.Weak.Marked
open PWS.LKStar.Units.Structural.G13.Fam (W Rt U usch)
open PWS.LKStar.Units.Structural.Syn.Top (mixless)
open PWS.LKStar.Units.Structural.Syn (Schema)
open PWS.LKStar.Syn.Need (Nm R)

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [pol : Policy]

/-- The constructors without units. -/
abbrev LG (p : LP) := PWS.LKStar.Weak.Marked.MGood p

variable {Δ : LKStar.Perm.ASeq} {x y z u a b : Addr} {p q t : LP} {S S' : Addr → ℕ}
  {A B : LKStar.Formula} {σ σ' : Addr → Addr} {𝓜 : List Schema} {n : Nm}

/-! ## Readdressings at an original root -/

lemma back_low (w : t.WF) (h : Fit t.concl) (a : ∀ y, σ (y ++ [0]) = σ' y ++ [0])
    (b : ∀ z, ¬ Low z → σ z = z) : back S (t.readdress σ) = (back S t).readdress σ' :=
  back_readdress t S S w h
    (fun z _ l => by obtain ⟨y,rfl⟩ := low_iff.mp l; simpa using a y)
    (fun z _ n => by rw [b z n]; exact n) (fun u z _ _ n m => by rw [b u n,b z m])
    (fun z _ n => by rw [b z n])

lemma stem_low (g : List ℕ → List ℕ) (y : Addr) :
    LKStar.Perm.stemMap (x ++ [0]) g (y ++ [0]) = LKStar.Perm.stemMap x g y ++ [0] := by
  by_cases h : x <:+ y
  · obtain ⟨w,rfl⟩ := h
    rw [List.append_assoc,LKStar.Perm.stemMap_append,LKStar.Perm.stemMap_append,List.append_assoc]
  · rw [LKStar.Perm.stemMap_of_not g h,
      LKStar.Perm.stemMap_of_not g fun k => h (suffix_low.mp k)]

lemma stem_off (g : List ℕ → List ℕ) (l : Low x) (n : ¬ Low z) :
    LKStar.Perm.stemMap x g z = z := LKStar.Perm.stemMap_of_not g fun k => n (l.up k)

lemma drop_low (c : ℕ) (y : Addr) :
    LKStar.Weak.Marked.dropCopy (x ++ [0]) c (y ++ [0]) = dropCopy x c y ++ [0] := by
  by_cases h : c :: x <:+ y
  · obtain ⟨w,rfl⟩ := h
    have e : (w ++ c :: x) ++ [0] = w ++ c :: (x ++ [0]) := by simp
    rw [e,LKStar.Weak.Marked.drop_append,drop_append,List.append_assoc]
  · have h' : ¬ c :: (x ++ [0]) <:+ y ++ [0] := fun k => h (suffix_low.mp (by simpa using k))
    simp only [LKStar.Weak.Marked.dropCopy,dropCopy,h,h',ite_false]

lemma drop_off (c : ℕ) (l : Low x) (n : ¬ Low z) : LKStar.Weak.Marked.dropCopy x c z = z :=
  LKStar.Weak.Marked.drop_out fun k => n (l.up k)

/-! ## Readdressings at the extra root -/

/-- Disjoint cones above `x`, moved to disjoint cones above `x`. -/
structure Cones (x : Addr) (L : List (Addr × Addr)) : Prop where
  up : ∀ e ∈ L, x <:+ e.1 ∧ x <:+ e.2
  left : ∀ e ∈ L, ∀ f ∈ L, e.1 <:+ f.1 ∨ f.1 <:+ e.1 → e = f
  right : ∀ e ∈ L, ∀ f ∈ L, e.2 <:+ f.2 ∨ f.2 <:+ e.2 → e = f

def Moves (σ : Addr → Addr) (x : Addr) (L : List (Addr × Addr)) (z : Addr) : Prop :=
  (LKStar.Perm.Indep x z ∧ σ z = z) ∨ ∃ e ∈ L, ∃ w, z = w ++ e.1 ∧ σ z = w ++ e.2

lemma moves_order {L : List (Addr × Addr)} (c : Cones x L) (hu : Moves σ x L u)
    (hz : Moves σ x L z) : σ u <:+ σ z ↔ u <:+ z := by
  have apart {u a w : Addr} (i : LKStar.Perm.Indep x u) (h : x <:+ a) : ¬ u <:+ w ++ a := fun k =>
    (List.suffix_or_suffix_of_suffix k (List.suffix_append w a)).elim
      (fun m => (List.suffix_or_suffix_of_suffix m h).elim i.2 i.1) fun m => i.1 (h.trans m)
  have above {z a w : Addr} (i : LKStar.Perm.Indep x z) (h : x <:+ a) : ¬ w ++ a <:+ z :=
    fun k => i.1 (h.trans ((List.suffix_append w a).trans k))
  rcases hu with ⟨iu,eu⟩ | ⟨e,he,w,rfl,eu⟩ <;> rcases hz with ⟨iz,ez⟩ | ⟨f,hf,v,rfl,ez⟩ <;>
    rw [eu,ez]
  · exact iff_of_false (apart iu (c.up f hf).2) (apart iu (c.up f hf).1)
  · exact iff_of_false (above iz (c.up e he).2) (above iz (c.up e he).1)
  · have cancel {a w v : Addr} : w ++ a <:+ v ++ a ↔ w <:+ v := by
      constructor
      · rintro ⟨r,k⟩
        rw [← List.append_assoc] at k
        exact ⟨r,List.append_cancel_right k⟩
      · rintro ⟨r,rfl⟩; exact ⟨r,by simp⟩
    have comp {a b w v : Addr} (k : w ++ a <:+ v ++ b) : a <:+ b ∨ b <:+ a :=
      List.suffix_or_suffix_of_suffix ((List.suffix_append w a).trans k) (List.suffix_append v b)
    constructor
    · intro k
      obtain rfl := c.right e he f hf (comp k)
      exact cancel.mpr (cancel.mp k)
    · intro k
      obtain rfl := c.left e he f hf (comp k)
      exact cancel.mpr (cancel.mp k)

lemma readdress_same (p : MPT) : p.readdress _root_.id = p := by
  induction p <;> simp_all [MPT.readdress]

lemma back_side {L : List (Addr × Addr)} (w : t.WF) (h : Fit t.concl) (s : Side x)
    (c : Cones x L) (m : ∀ z, t.Occurs z → Moves σ x L z) (f : ∀ z, x <:+ z → S z = S x) :
    back S (t.readdress σ) = back S t := by
  have off {e z w : Addr} (k : x <:+ e) (hz : z = w ++ e) : ¬ Low z := fun l =>
    l.not_side ((s.up' k).up' (hz ▸ List.suffix_append w e))
  refine (back_readdress (σ' := _root_.id) t S S w h ?_ ?_ ?_ ?_).trans (readdress_same _)
  · intro z o l
    rcases m z o with ⟨-,e⟩ | ⟨e,he,v,k,-⟩
    · rw [e]; exact (low_drop l).symm
    · exact (off (c.up e he).1 k l).elim
  · intro z o n
    rcases m z o with ⟨-,e⟩ | ⟨e,he,v,-,k⟩
    · rwa [e]
    · exact off (c.up e he).2 k
  · exact fun u z o k _ _ => moves_order c (m u o) (m z k)
  · intro z o _
    rcases m z o with ⟨-,e⟩ | ⟨e,he,v,k,k'⟩
    · rw [e]
    · rw [k',f _ ((c.up e he).2.trans (List.suffix_append v _)),k,
        f _ ((c.up e he).1.trans (List.suffix_append v _))]

/-- An address above a unary rule lies beside its conclusion or above one of its inputs. -/
lemma occ_cone {r : LKStar.Perm.URule} (g : LG (.un r x t)) (o : t.Occurs z) :
    LKStar.Perm.Indep x z ∨ ∃ d ∈ r.digits, ∃ w, z = w ++ d :: x := by
  obtain ⟨y,hy,s⟩ := LKStar.Weak.Marked.MPT.exists_root g.1.1 o
  by_cases m : y ∈ r.digits.map (· :: x)
  · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp m
    obtain ⟨w,rfl⟩ := s
    exact .inr ⟨d,hd,w,rfl⟩
  · have n : y ≠ x := by rintro rfl; exact hy g.1.2.2
    have i := LKStar.Weak.Marked.roots_indep g.2 g.un_seq
      (LKStar.Weak.Marked.wconcl_un_ne_none_of hy m g.1.2.2) n.symm
    exact .inl (LKStar.Weak.Marked.deeper i.symm s).symm

lemma len_ne {a b : Addr} (h : a.length = b.length) (n : a ≠ b) : ¬ (a <:+ b ∨ b <:+ a) :=
  fun k => k.elim (fun k => n (k.eq_of_length h)) fun k => n (k.eq_of_length h.symm).symm

lemma root_flat {r : LKStar.Perm.URule} (g : LG (.un r x t))
    (f : Flat (LKStar.Weak.Marked.MPT.un r x t).concl S) (z : Addr) (s : x <:+ z) : S z = S x :=
  f x z g.un_seq s

lemma back_drop {A : LKStar.Formula} (s : Side x) (g : LG (.un .ctr x (.wk (3::x) A t)))
    (h : Fit t.concl) (f : Flat (LKStar.Weak.Marked.MPT.un .ctr x (.wk (3::x) A t)).concl S) :
    back S (t.readdress (LKStar.Weak.Marked.dropCopy x 2)) = back S t := by
  refine back_side (L := [(2::x,x)]) g.1.1.1 h s ⟨?_,?_,?_⟩ (fun z o => ?_) (root_flat g f)
  · simp
  · simp
  · simp
  rcases occ_cone g (.inr o) with i | ⟨d,hd,w,rfl⟩
  · exact .inl ⟨i,LKStar.Weak.Marked.drop_out i.1⟩
  · obtain rfl | rfl : d = 2 ∨ d = 3 := by simpa [LKStar.Perm.URule.digits] using hd
    · exact .inr ⟨_,List.mem_singleton.mpr rfl,w,rfl,LKStar.Weak.Marked.drop_append x 2 w⟩
    · exact ((g.un.apart.occ g.1.1.1 o).1 (List.suffix_append w _)).elim

lemma cons_apart {i j : ℕ} (n : i ≠ j) (x : Addr) : ¬ (i::x <:+ j::x ∨ j::x <:+ i::x) :=
  len_ne rfl fun e => n (List.cons.inj e).1

lemma back_comm (s : Side x) (g : LG (.un .ctr x t)) (h : Fit t.concl)
    (f : Flat (LKStar.Weak.Marked.MPT.un .ctr x t).concl S) :
    back S (t.readdress (LKStar.Perm.commMap x)) = back S t := by
  have a := cons_apart (show 2 ≠ 3 by decide) x
  refine back_side (L := [(2::x,3::x),(3::x,2::x)]) g.1.1 h s ⟨?_,?_,?_⟩ (fun z o => ?_)
    (root_flat g f)
  · simp
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl | rfl) _ (rfl | rfl) k
    · rfl
    · exact (a k).elim
    · exact (a k.symm).elim
    · rfl
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl | rfl) _ (rfl | rfl) k
    · rfl
    · exact (a k.symm).elim
    · exact (a k).elim
    · rfl
  rcases occ_cone g o with i | ⟨d,hd,w,rfl⟩
  · exact .inl ⟨i,LKStar.Perm.stemMap_of_not _ i.1⟩
  · have key (c : ℕ) : LKStar.Perm.commMap x (w ++ c :: x) =
        (LKStar.Perm.commR (c :: w.reverse)).reverse ++ x := by
      change LKStar.Perm.stemMap x LKStar.Perm.commR (w ++ c :: x) = _
      have := LKStar.Perm.stemMap_append x (w ++ [c]) LKStar.Perm.commR
      simpa using this
    obtain rfl | rfl : d = 2 ∨ d = 3 := by simpa [LKStar.Perm.URule.digits] using hd
    · exact .inr ⟨(2::x,3::x),by simp,w,rfl,by rw [key]; simp [LKStar.Perm.commR]⟩
    · exact .inr ⟨(3::x,2::x),by simp,w,rfl,by rw [key]; simp [LKStar.Perm.commR]⟩

lemma back_assoc (s : Side x) (g : LG (.un .ctr x (.un .ctr (2::x) t))) (h : Fit t.concl)
    (f : Flat (LKStar.Weak.Marked.MPT.un .ctr x (.un .ctr (2::x) t)).concl S) :
    back S (t.readdress (LKStar.Perm.assocMap x)) = back S t := by
  have a := cons_apart (show 2 ≠ 3 by decide) x
  have b := cons_apart (show 2 ≠ 3 by decide) (2::x)
  have c := cons_apart (show 2 ≠ 3 by decide) (3::x)
  have up {d e : ℕ} {u v : Addr} (k : d :: u <:+ v ∨ v <:+ d :: u) (l : u.length = v.length) :
      u <:+ v ∨ v <:+ u := k.elim (fun k => .inl (LKStar.Perm.suffix_of_cons_suffix k)) fun k => by
    rcases List.suffix_cons_iff.mp k with k | k
    · simp [k] at l
    · exact .inr k
  refine back_side (L := [(2::2::x,2::x),(3::2::x,2::3::x),(3::x,3::3::x)]) g.1.1.1 h s ⟨?_,?_,?_⟩
    (fun z o => ?_) (root_flat g f)
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    have k (l : List ℕ) : x <:+ l ++ x := List.suffix_append l x
    rintro _ (rfl | rfl | rfl)
    · exact ⟨k [2,2],k [2]⟩
    · exact ⟨k [3,2],k [2,3]⟩
    · exact ⟨k [3],k [3,3]⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl | rfl | rfl) _ (rfl | rfl | rfl) k
    · rfl
    · exact (b k).elim
    · exact (a (up (e := 0) k rfl)).elim
    · exact (b k.symm).elim
    · rfl
    · exact (a (up (e := 0) k rfl)).elim
    · exact (a (up (e := 0) k.symm rfl)).elim
    · exact (a (up (e := 0) k.symm rfl)).elim
    · rfl
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl | rfl | rfl) _ (rfl | rfl | rfl) k
    · rfl
    · exact (a (up (e := 0) k.symm rfl).symm).elim
    · exact (a (up (e := 0) k.symm rfl).symm).elim
    · exact (a (up (e := 0) k rfl).symm).elim
    · rfl
    · exact (c k).elim
    · exact (a (up (e := 0) k rfl).symm).elim
    · exact (c k.symm).elim
    · rfl
  have key (l : List ℕ) : LKStar.Perm.assocMap x (l ++ x) =
      (LKStar.Perm.assocR l.reverse).reverse ++ x :=
    LKStar.Perm.stemMap_append x l LKStar.Perm.assocR
  rcases occ_cone g.un o with i | ⟨d,hd,w,rfl⟩
  · rcases occ_cone g (.inr o) with i | ⟨d,hd,w,rfl⟩
    · exact .inl ⟨i,LKStar.Perm.stemMap_of_not _ i.1⟩
    · obtain rfl | rfl : d = 2 ∨ d = 3 := by simpa [LKStar.Perm.URule.digits] using hd
      · exact (i.1 (List.suffix_append w _)).elim
      · refine .inr ⟨(3::x,3::3::x),by simp,w,rfl,?_⟩
        have e := key (w ++ [3])
        have r : LKStar.Perm.assocR (3 :: w.reverse) = 3 :: 3 :: w.reverse := by
          cases w.reverse <;> simp [LKStar.Perm.assocR]
        simpa [r] using e
  · obtain rfl | rfl : d = 2 ∨ d = 3 := by simpa [LKStar.Perm.URule.digits] using hd
    · refine .inr ⟨(2::2::x,2::x),by simp,w,rfl,?_⟩
      have e := key (w ++ [2,2])
      simpa [LKStar.Perm.assocR] using e
    · refine .inr ⟨(3::2::x,2::3::x),by simp,w,rfl,?_⟩
      have e := key (w ++ [3,2])
      simpa [LKStar.Perm.assocR] using e

/-! ## Rotations -/

lemma drop_ne (lx : Low x) (ly : Low y) (n : x ≠ y) : x.dropLast ≠ y.dropLast := fun e =>
  n ((low_drop lx).symm.trans ((congrArg (· ++ [0]) e).trans (low_drop ly)))

lemma indep_drop (lx : Low x) (ly : Low y) (i : LKStar.Perm.Indep x y) :
    Indep x.dropLast y.dropLast := by
  rw [← low_drop lx,← low_drop ly] at i
  exact ⟨fun k => i.1 (suffix_low.mpr k),fun k => i.2 (suffix_low.mpr k)⟩

lemma live_back (wid : pol.wide = true) (w : p.WF) (h : Fit p.concl) (l : Low y)
    (a : p.concl y ≠ none) : (back S p).concl y.dropLast ≠ none := by
  rw [(back_concl wid p S w h).2,view,low_drop l]
  simpa using a

/-- **A rotation becomes a rotation or an equality.** -/
theorem rotation_back (wid : pol.wide = true) (m : LKStar.Weak.Marked.Rotation p q) (g : LG p)
    (h : Fit p.concl) (f : Flat p.concl S) : W 𝓜 (back S p) (back S q) := by
  have g₀ : MGood (back S p) := back_good wid g h
  cases m with
  | @uu r s x y t i _ =>
    by_cases lx : Low x <;> by_cases ly : Low y <;>
      simp only [back_un,back_un',lx,ly,not_false_eq_true] at g₀ ⊢
    · exact .perm (.uu (indep_drop lx ly i) g₀)
    all_goals exact .refl _
  | @mixL s y P Q _ =>
    by_cases ly : Low y <;> simp only [back,ly,ite_true,ite_false] at g₀ ⊢
    · exact .perm (.mixL g₀)
    · exact .refl _
  | @mixR s y P Q _ =>
    by_cases ly : Low y <;> simp only [back,ly,ite_true,ite_false] at g₀ ⊢
    · exact .perm (.mixR g₀)
    · exact .refl _
  | @andL s x y P Q i _ =>
    have lx := (h.and g.1).1
    by_cases ly : Low y <;> simp only [back,ly,ite_true,ite_false] at g₀ ⊢
    · exact .perm (.andL (indep_drop lx ly i) g₀)
    · exact .refl _
  | @andR s x y P Q i _ =>
    have lx := (h.and g.1).1
    by_cases ly : Low y <;> simp only [back,ly,ite_true,ite_false] at g₀ ⊢
    · exact .perm (.andR (indep_drop lx ly i) g₀)
    · exact .refl _
  | @aa00 x y P Q T i c _ =>
    obtain ⟨lx,hl,hr⟩ := h.and g.1
    obtain ⟨ly,hP,hQ⟩ := hl.and g.and.1.1
    have c' := live_back (S := S) wid g.and.1.and.1.1 hP (lx.cons 0) c
    rw [low_drop_cons lx] at c'
    exact .perm (.aa00 (indep_drop lx ly i) c' g₀)
  | @aa01 x y P Q T i c _ =>
    obtain ⟨lx,hl,hr⟩ := h.and g.1
    obtain ⟨ly,hP,hQ⟩ := hl.and g.and.1.1
    have c' := live_back (S := S) wid g.and.1.and.2.1 hQ (lx.cons 0) c
    rw [low_drop_cons lx] at c'
    exact .perm (.aa01 (indep_drop lx ly i) c' g₀)
  | @aa10 x y P Q T i c _ =>
    obtain ⟨lx,hl,hr⟩ := h.and g.1
    obtain ⟨ly,hP,hQ⟩ := hr.and g.and.2.1
    have c' := live_back (S := S) wid g.and.2.and.1.1 hP (lx.cons 1) c
    rw [low_drop_cons lx] at c'
    exact .perm (.aa10 (indep_drop lx ly i) c' g₀)
  | @aa11 x y P Q T i c _ =>
    obtain ⟨lx,hl,hr⟩ := h.and g.1
    obtain ⟨ly,hP,hQ⟩ := hr.and g.and.2.1
    have c' := live_back (S := S) wid g.and.2.and.2.1 hQ (lx.cons 1) c
    rw [low_drop_cons lx] at c'
    exact .perm (.aa11 (indep_drop lx ly i) c' g₀)
  | ma00 _ => exact .perm (.ma00 g₀)
  | ma01 _ => exact .perm (.ma01 g₀)
  | ma10 _ => exact .perm (.ma10 g₀)
  | ma11 _ => exact .perm (.ma11 g₀)
  | mixComm _ => exact .perm (.mixComm g₀)
  | mixAssoc _ => exact .perm (.mixAssoc g₀)
  | @ctrComm x t _ =>
    obtain ⟨ht,k⟩ := h.un g.1
    by_cases lx : Low x
    · obtain ⟨y,rfl⟩ := low_iff.mp lx
      have e := back_low (S := S) (σ := LKStar.Perm.commMap (y ++ [0])) (σ' := commMap y) g.1.1 ht
        (fun z => stem_low _ z) fun z n => stem_off _ lx n
      simp only [back_un lx,List.dropLast_concat] at g₀ ⊢
      rw [e]
      exact .perm (.ctrComm g₀)
    · have sx := (k.resolve_left fun k => lx k.1).1
      rw [back_un' lx,back_un' lx,back_comm sx g ht f]; exact .refl _
  | @ctrAssoc x t _ =>
    obtain ⟨ht,k⟩ := h.un g.1
    have ht' := (ht.un g.un.1).1
    by_cases lx : Low x
    · obtain ⟨y,rfl⟩ := low_iff.mp lx
      have e := back_low (S := S) (σ := LKStar.Perm.assocMap (y ++ [0])) (σ' := assocMap y)
        g.1.1.1 ht' (fun z => stem_low _ z) fun z n => stem_off _ lx n
      simp only [back_un lx,back_un (lx.cons 2),back_un (lx.cons 3),low_drop_cons lx,
        List.dropLast_concat] at g₀ ⊢
      rw [e]
      exact .perm (.ctrAssoc g₀)
    · have sx := (k.resolve_left fun k => lx k.1).1
      rw [back_un' lx,back_un' (sx.cons 2).not_low,back_un' lx,back_un' (sx.cons 3).not_low,
        back_assoc sx g ht' f]
      exact .refl _

end PWS.LKStar.Units.Structural.G13.Away
