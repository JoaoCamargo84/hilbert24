import ProofsWithoutSyntax.LKStarG11Barrier

/-! # The barrier under weakenings, marks and conjunctions -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Syn.Need.Barrier

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Weak.Marked PWS.LKStar.Weak.Marked.Free
open PWS.LKStar.Weak (addRoot Sole)
open Act (unS mem_unS mem_unS_self mem_unS_child unS_comm)
open Col (NoOr closed_noOr)

variable {p q t : MPT} {x y z i j k l : Addr} {A B : Formula} {Γ Δ Θ Λ : ASeq}
  {X Y : Set Addr} {c c' : Prop} {n : ℕ} {u v w s : Bs} {P Q R : Bs → Prop}

lemma Inv.na (I : Inv Γ u) (e : Γ z = none) : z ∉ u.a := fun m => I.a z m e
lemma Inv.nd (I : Inv Γ u) (e : Γ z = none) : z ∉ u.dn := fun m => I.dn z m e

/-! ## Weakenings -/

def Le (Γ Θ : ASeq) : Prop := ∀ z, Γ z ≠ none → Θ z = Γ z

/-- Introduce all roots of `Θ` that are not in `Γ`. -/
def up (Γ Θ : ASeq) (u : Bs) : Bs := add {z | Θ z ≠ none ∧ Γ z = none} (Low Γ u) u

lemma low_up (I : Inv Γ u) (l : Le Γ Θ) : Low Θ (up Γ Θ u) ↔ Low Γ u := by
  constructor
  · rintro ⟨b,n⟩
    by_contra k
    have an : Anchor Γ u := by
      by_contra m; exact k ⟨b,m⟩
    obtain ⟨r,C,D,f,g,h⟩ := an
    exact n ⟨r,C,D,(l r (by rw [f]; simp)).trans f,g,fun m => m.elim h fun m => k m.1⟩
  · intro k
    refine ⟨k.1,fun ⟨r,C,D,f,g,h⟩ => ?_⟩
    simp only [up,add,Set.mem_setOf_eq,not_or,not_and] at h
    have a : Γ r ≠ none := h.2 k (by rw [f]; simp)
    exact k.2 ⟨r,C,D,(l r a).symm.trans f,g,h.1⟩

lemma up_up (I : Inv Γ u) (l : Le Γ Δ) (m : Le Δ Θ) : up Δ Θ (up Γ Δ u) = up Γ Θ u := by
  have k := low_up I l
  refine Bs.ext rfl ?_ rfl rfl
  ext z
  change ((z ∈ u.dn ∨ Low Γ u ∧ Δ z ≠ none ∧ Γ z = none) ∨ Low Δ (up Γ Δ u) ∧ Θ z ≠ none ∧ Δ z = none) ↔
    (z ∈ u.dn ∨ Low Γ u ∧ Θ z ≠ none ∧ Γ z = none)
  rw [k]
  have a : Δ z ≠ none → Θ z ≠ none := fun h => by rwa [m z h]
  have b : Γ z ≠ none → Δ z ≠ none := fun h => by rwa [l z h]
  tauto

lemma up_congr (h : ∀ z, Θ z ≠ none ↔ Λ z ≠ none) : up Γ Θ u = up Γ Λ u := by
  unfold up; simp only [h]

lemma wk_live : (MPT.wk x A p).concl z ≠ none ↔ z = x ∨ p.concl z ≠ none := by
  simp only [MPT.concl,addRoot]; split_ifs with f <;> simp [f]

lemma le_wk (h : MGood (.wk x A p)) : Le p.concl (MPT.wk x A p).concl := by
  intro z m
  have : z ≠ x := by rintro rfl; exact m h.1.2
  simp [MPT.concl,addRoot,this]

lemma add_up (h : MGood (.wk x A p)) :
    add {x} (Low p.concl u) u = up p.concl (MPT.wk x A p).concl u := by
  have : ({x} : Set Addr) = {z | (MPT.wk x A p).concl z ≠ none ∧ p.concl z = none} := by
    ext z
    simp only [Set.mem_singleton_iff,Set.mem_setOf_eq,wk_live]
    constructor
    · rintro rfl; exact ⟨.inl rfl,h.1.2⟩
    · tauto
  unfold up; rw [← this]

lemma eval_wk (h : MGood (.wk x A p)) :
    eval (.wk x A p) s ↔ ∃ u, eval p u ∧ s = up p.concl (MPT.wk x A p).concl u := by
  simp only [eval,add_up h]

/-! ## Conjunctions with one unused input -/

lemma Concl.live (co : Concl i j x Γ Δ Θ) :
    Θ z ≠ none ↔ z = x ∨ z ≠ i ∧ Γ z ≠ none ∨ z ≠ j ∧ Δ z ≠ none := by
  refine ⟨co.back z,?_⟩
  rintro (rfl | ⟨a,b⟩ | ⟨a,b⟩)
  · obtain ⟨C,D,e⟩ := co.self; rw [e]; simp
  · rwa [co.left z b a]
  · rwa [co.right z b a]

lemma Concl.xi (co : Concl i j x Γ Δ Θ) : x ≠ i := by rintro rfl; exact co.il co.xl

lemma low_side (co : Concl i j x Γ Δ Θ) (I : Inv Γ u) (n : i ∉ u.a) :
    Low Θ (side i (fresh x j Δ) u) ↔ i ∈ u.dn := by
  constructor
  · rintro ⟨-,h⟩
    by_contra k
    obtain ⟨C,D,e⟩ := co.self
    exact h ⟨x,C,D,e,I.na co.xl,fun m => k m.1⟩
  · intro m
    have lo := I.isLow m
    refine ⟨lo.1,fun ⟨r,C,D,f,g,k⟩ => ?_⟩
    rcases co.back r (by rw [f]; simp) with rfl | ⟨a,b⟩ | ⟨a,b⟩
    · exact k ⟨m,.inr (.inl rfl)⟩
    · exact lo.2 ⟨r,C,D,(co.left r b a).symm.trans f,g,fun e => k ⟨m,.inl ⟨e,a⟩⟩⟩
    · exact k ⟨m,.inr (.inr ⟨a,b⟩)⟩

lemma side_up (co : Concl i j x (addRoot i A Γ) Δ Θ) (I : Inv Γ u) (e : Γ i = none) :
    side i (fresh x j Δ) (add {i} (Low Γ u) u) = up Γ Θ u := by
  refine Bs.ext rfl ?_ rfl rfl
  ext z
  change ((i ∈ u.dn ∨ Low Γ u ∧ i = i) ∧ ((z ∈ u.dn ∨ Low Γ u ∧ z = i) ∧ z ≠ i ∨
    (z = x ∨ z ≠ j ∧ Δ z ≠ none))) ↔ (z ∈ u.dn ∨ Low Γ u ∧ Θ z ≠ none ∧ Γ z = none)
  rw [co.live]
  have a := I.nd e
  have b := fun h : z ∈ u.dn => I.isLow h
  have c : z = i → z ∉ u.dn := by rintro rfl; exact a
  have ex : Γ x = none := by have := co.xl; simpa [addRoot,co.xi] using this
  have d : z = x → Γ z = none := by rintro rfl; exact ex
  have f : z ≠ i → addRoot i A Γ z = Γ z := fun h => by simp [addRoot,h]
  have g : Δ z ≠ none → z ≠ i ∧ Γ z = none := by
    intro h
    have k := (co.dis z).resolve_right h
    have : z ≠ i := by rintro rfl; exact co.il k
    exact ⟨this,(f this) ▸ k⟩
  by_cases zi : z = i
  · subst zi; have := co.xi.symm; tauto
  · rw [f zi]; tauto

lemma K_live (h : MGood (K x A B p q)) :
    (K x A B p q).concl z ≠ none ↔ z = x ∨ p.concl z ≠ none ∨ q.concl z ≠ none := by
  have co := concl_and h
  change (MPT.and x (.wk (0::x) A p) (.wk (1::x) B q)).concl z ≠ none ↔ _
  rw [co.live,wk_live,wk_live]
  have a : p.concl z ≠ none → z ≠ 0::x := by rintro m rfl; exact m h.and.1.1.2
  have b : q.concl z ≠ none → z ≠ 1::x := by rintro m rfl; exact m h.and.2.1.2
  tauto

lemma le_K (h : MGood (K x A B p q)) :
    Le p.concl (K x A B p q).concl ∧ Le q.concl (K x A B p q).concl := by
  have co := concl_and h
  constructor
  · intro z m
    have n : z ≠ 0::x := by rintro rfl; exact m h.and.1.1.2
    exact (co.left z (wk_live.mpr (.inr m)) n).trans (le_wk h.and.1 z m)
  · intro z m
    have n : z ≠ 1::x := by rintro rfl; exact m h.and.2.1.2
    exact (co.right z (wk_live.mpr (.inr m)) n).trans (le_wk h.and.2 z m)

lemma eval_K (h : MGood (K x A B p q)) (Ip : ∀ {u}, eval p u → Inv p.concl u)
    (Iq : ∀ {u}, eval q u → Inv q.concl u) : eval (K x A B p q) s ↔
      (∃ u, eval p u ∧ s = up p.concl (K x A B p q).concl u) ∨
      ∃ v, eval q v ∧ s = up q.concl (K x A B p q).concl v := by
  have co := concl_and h
  have a {u} (e : eval p u) := side_up co (Ip e) h.and.1.1.2
  have b {u} (e : eval q u) := side_up co.symm (Iq e) h.and.2.1.2
  constructor
  · rintro (⟨_,⟨u,e,rfl⟩,-,rfl⟩ | ⟨_,⟨u,e,rfl⟩,-,rfl⟩ | ⟨_,_,⟨u,e,rfl⟩,-,m,-⟩)
    · exact .inl ⟨u,e,a e⟩
    · exact .inr ⟨u,e,b e⟩
    · exact ((Ip e).na h.and.1.1.2 m).elim
  · rintro (⟨u,e,rfl⟩ | ⟨u,e,rfl⟩)
    · exact .inl ⟨_,⟨u,e,rfl⟩,(Ip e).na h.and.1.1.2,(a e).symm⟩
    · exact .inr (.inl ⟨_,⟨u,e,rfl⟩,(Iq e).na h.and.2.1.2,(b e).symm⟩)

lemma eval_dax : ¬ eval (dax x y n) s := by
  rintro ⟨rfl,h⟩; exact h (.inl rfl)

lemma dax_live : (dax x y n).concl z ≠ none ↔ z = x ∨ z = y := by
  simp only [dax,MPT.concl,axOp]; split_ifs <;> simp_all

/-! ## Weakenings past a conjunction -/

lemma comb_wk (co : Concl i j x Γ Δ Θ) (I : ∀ {u}, P u → Inv Γ u) (J : ∀ {u}, Q u → Inv Δ u)
    (n : y ≠ i) (e : Γ y = none) :
    Comb i j x (addRoot y A Γ) Δ (fun s => ∃ u, P u ∧ s = add {y} (Low Γ u) u) Q s ↔
      ∃ u, Comb i j x Γ Δ P Q u ∧ s = add {y} (Low Θ u) u := by
  have a {u} (h : P u) (m : i ∉ u.a) : side i (fresh x j Δ) (add {y} (Low Γ u) u) =
      add {y} (Low Θ (side i (fresh x j Δ) u)) (side i (fresh x j Δ) u) := by
    rw [low_side co (I h) m]
    refine Bs.ext rfl ?_ rfl rfl
    ext z
    change ((i ∈ u.dn ∨ Low Γ u ∧ i = y) ∧ ((z ∈ u.dn ∨ Low Γ u ∧ z = y) ∧ z ≠ i ∨ z ∈ fresh x j Δ)) ↔
      ((i ∈ u.dn ∧ (z ∈ u.dn ∧ z ≠ i ∨ z ∈ fresh x j Δ)) ∨ i ∈ u.dn ∧ z = y)
    have b := fun k : i ∈ u.dn => (I h).isLow k
    have c : z = y → z ≠ i := by rintro rfl; exact n
    have n' := n.symm
    tauto
  have b {v} (h : Q v) (m : j ∉ v.a) : side j (fresh x i (addRoot y A Γ)) v =
      add {y} (Low Θ (side j (fresh x i Γ) v)) (side j (fresh x i Γ) v) := by
    rw [low_side co.symm (J h) m]
    refine Bs.ext rfl ?_ rfl rfl
    ext z
    change (j ∈ v.dn ∧ (z ∈ v.dn ∧ z ≠ j ∨ (z = x ∨ z ≠ i ∧ addRoot y A Γ z ≠ none))) ↔
      ((j ∈ v.dn ∧ (z ∈ v.dn ∧ z ≠ j ∨ (z = x ∨ z ≠ i ∧ Γ z ≠ none))) ∨ j ∈ v.dn ∧ z = y)
    have d : addRoot y A Γ z ≠ none ↔ z = y ∨ Γ z ≠ none := by
      simp only [addRoot]; split_ifs with f <;> simp [f]
    rw [d]
    have c : z = y → z ≠ i := by rintro rfl; exact n
    tauto
  have d {u v} : join i j x (add {y} (Low Γ u) u) v =
      add {y} (Low Θ (join i j x u v)) (join i j x u v) := by
    refine Bs.ext rfl ?_ rfl rfl
    ext z
    exact ⟨fun m => m.elim,fun m => m.elim id fun m => m.1.1⟩
  constructor
  · rintro (⟨_,⟨u,h,rfl⟩,m,rfl⟩ | ⟨v,h,m,rfl⟩ | ⟨_,v,⟨u,h,rfl⟩,h',m,m',o,o',rfl⟩)
    · exact ⟨_,.inl ⟨u,h,m,rfl⟩,a h m⟩
    · exact ⟨_,.inr (.inl ⟨v,h,m,rfl⟩),b h m⟩
    · exact ⟨_,.inr (.inr ⟨u,v,h,h',m,m',o,o',rfl⟩),d⟩
  · rintro ⟨_,⟨u,h,m,rfl⟩ | ⟨v,h,m,rfl⟩ | ⟨u,v,h,h',m,m',o,o',rfl⟩,rfl⟩
    · exact .inl ⟨_,⟨u,h,rfl⟩,m,(a h m).symm⟩
    · exact .inr (.inl ⟨v,h,m,(b h m).symm⟩)
    · exact .inr (.inr ⟨_,v,⟨u,h,rfl⟩,h',m,m',o,o',d.symm⟩)

/-! ## Marks and a conjunction -/

lemma comb_mark (I : ∀ {u}, P u → Inv Γ u) (J : ∀ {u}, Q u → Inv Δ u) (n : y ≠ i) (nx : y ≠ x)
    (e : Δ y = none) : Comb i j x Γ Δ P Q s ∧ y ∉ s.a ↔
      Comb i j x Γ Δ (fun s => P s ∧ y ∉ s.a) Q s := by
  have a {u v} (h : Q v) : y ∉ (join i j x u v).a ↔ y ∉ u.a := by
    have := (J h).na e
    change ¬ (y = x ∨ (y ∈ u.a ∧ y ≠ i ∨ y ∈ v.a ∧ y ≠ j)) ↔ _
    tauto
  constructor
  · rintro ⟨⟨u,h,m,rfl⟩ | ⟨v,h,m,rfl⟩ | ⟨u,v,h,h',m,m',o,o',rfl⟩,k⟩
    · exact .inl ⟨u,⟨h,k⟩,m,rfl⟩
    · exact .inr (.inl ⟨v,h,m,rfl⟩)
    · exact .inr (.inr ⟨u,v,⟨h,(a h').mp k⟩,h',m,m',o,o',rfl⟩)
  · rintro (⟨u,⟨h,k⟩,m,rfl⟩ | ⟨v,h,m,rfl⟩ | ⟨u,v,⟨h,k⟩,h',m,m',o,o',rfl⟩)
    · exact ⟨.inl ⟨u,h,m,rfl⟩,k⟩
    · exact ⟨.inr (.inl ⟨v,h,m,rfl⟩),(J h).na e⟩
    · exact ⟨.inr (.inr ⟨u,v,h,h',m,m',o,o',rfl⟩),(a h').mpr k⟩

lemma comb_both (I : ∀ {u}, P u → Inv Γ u) (J : ∀ {u}, Q u → Inv Δ u) (e : Γ x = none)
    (e' : Δ x = none) : Comb i j x Γ Δ P Q s ∧ x ∉ s.a ↔
      Comb i j x Γ Δ (fun s => P s ∧ i ∉ s.a) (fun s => Q s ∧ j ∉ s.a) s := by
  constructor
  · rintro ⟨⟨u,h,m,rfl⟩ | ⟨v,h,m,rfl⟩ | ⟨u,v,h,h',m,m',o,o',rfl⟩,k⟩
    · exact .inl ⟨u,⟨h,m⟩,m,rfl⟩
    · exact .inr (.inl ⟨v,⟨h,m⟩,m,rfl⟩)
    · exact (k (.inl rfl)).elim
  · rintro (⟨u,⟨h,-⟩,m,rfl⟩ | ⟨v,⟨h,-⟩,m,rfl⟩ | ⟨u,v,⟨-,k⟩,-,m,-⟩)
    · exact ⟨.inl ⟨u,h,m,rfl⟩,(I h).na e⟩
    · exact ⟨.inr (.inl ⟨v,h,m,rfl⟩),(J h).na e'⟩
    · exact (k m).elim

lemma comb_other (K : ∀ {u}, P u → i ∉ u.a) : Comb i j x Γ Δ P Q s ↔
    Comb i j x Γ Δ P (fun s => Q s ∧ j ∉ s.a) s := by
  constructor
  · rintro (h | ⟨v,h,m,rfl⟩ | ⟨u,v,h,h',m,-⟩)
    · exact .inl h
    · exact .inr (.inl ⟨v,⟨h,m⟩,m,rfl⟩)
    · exact (K h m).elim
  · rintro (h | ⟨v,⟨h,-⟩,m,rfl⟩ | ⟨u,v,h,h',m,-⟩)
    · exact .inl h
    · exact .inr (.inl ⟨v,h,m,rfl⟩)
    · exact (K h m).elim

/-! ## Two conjunctions -/

set_option maxHeartbeats 2000000 in
lemma comb_comb_aux {Γ₁ Γ₂ Γ₃ Θ₁ Θ₂ : ASeq} (c₁ : Concl k l y Γ₁ Γ₂ Θ₁) (c₂ : Concl i j x Γ₁ Γ₃ Θ₂)
    (ik : i ≠ k) (xk : x ≠ k) (yi : y ≠ i) (I₁ : ∀ {u}, P u → Inv Γ₁ u) (I₂ : ∀ {u}, Q u → Inv Γ₂ u)
    (I₃ : ∀ {u}, R u → Inv Γ₃ u) (h : Comb i j x Θ₁ Γ₃ (Comb k l y Γ₁ Γ₂ P Q) R s) :
    Comb k l y Θ₂ Γ₂ (Comb i j x Γ₁ Γ₃ P R) Q s := by
  have e₃ : Γ₃ k = none := (c₂.dis k).resolve_left c₁.il
  have e₂ : Γ₂ i = none := (c₁.dis i).resolve_left c₂.il
  have ki := ik.symm
  have kx := xk.symm
  have iy := yi.symm
  rcases h with ⟨_,⟨u,h,m,rfl⟩ | ⟨w,h,m,rfl⟩ | ⟨u,w,h,h',m,m',o,o',rfl⟩,n,rfl⟩ | ⟨v,h,m,rfl⟩ |
    ⟨_,v,⟨u,h,m,rfl⟩ | ⟨w,h,m,rfl⟩ | ⟨u,w,h,h',m,m',o,o',rfl⟩,hv,n,n',f,f',rfl⟩
  · refine .inl ⟨_,.inl ⟨u,h,n,rfl⟩,m,Bs.ext rfl ?_ rfl rfl⟩
    ext z
    simp only [side,fresh,Set.mem_setOf_eq]
    have := c₁.dis z; have := c₂.dis z
    have a : z = i → Γ₁ z ≠ none := by rintro rfl; exact c₂.il
    have b : z = k → Γ₁ z ≠ none := by rintro rfl; exact c₁.il
    have d : z = x → z ≠ k := by rintro rfl; exact xk
    have d' : z = y → z ≠ i := by rintro rfl; exact yi
    simp only [ik,ki,iy,kx,e₂,e₃,ne_eq,not_true_eq_false,not_false_eq_true,and_true,and_false,
      or_false]
    grind
  · refine .inr (.inl ⟨w,h,m,Bs.ext rfl ?_ rfl rfl⟩)
    ext z
    simp only [side,fresh,Set.mem_setOf_eq,c₂.live]
    have := c₁.dis z; have := c₂.dis z
    have a : z = i → Γ₁ z ≠ none := by rintro rfl; exact c₂.il
    have b : z = k → Γ₁ z ≠ none := by rintro rfl; exact c₁.il
    have d : z = x → z ≠ k := by rintro rfl; exact xk
    have d' : z = y → z ≠ i := by rintro rfl; exact yi
    have g := (I₂ h).dn z
    have il := c₂.il
    simp only [ik,iy,il,ne_eq,not_false_eq_true,true_and,or_true,and_true,false_or]
    grind
  · have hi : i ∉ u.a := fun a => n (.inr (.inl ⟨a,ik⟩))
    refine .inr (.inr ⟨_,w,.inl ⟨u,h,hi,rfl⟩,h',m,m',o,o',Bs.ext rfl ?_ rfl rfl⟩)
    ext z; exact ⟨fun a => a.1.elim,fun a => a.elim⟩
  · refine .inl ⟨_,.inr (.inl ⟨v,h,m,rfl⟩),(I₃ h).na e₃,Bs.ext rfl ?_ rfl rfl⟩
    ext z
    simp only [side,fresh,Set.mem_setOf_eq,c₁.live]
    have := c₁.dis z; have := c₂.dis z
    have a : z = i → Γ₁ z ≠ none := by rintro rfl; exact c₂.il
    have b : z = k → Γ₁ z ≠ none := by rintro rfl; exact c₁.il
    have d : z = x → z ≠ k := by rintro rfl; exact xk
    have d' : z = y → z ≠ i := by rintro rfl; exact yi
    have g := (I₃ h).dn z
    have il := c₁.il
    simp only [ki,kx,il,ne_eq,not_false_eq_true,true_and,or_true,and_true,false_or]
    grind
  · refine .inl ⟨_,.inr (.inr ⟨u,v,h,hv,n,n',f,f',rfl⟩),?_,Bs.ext rfl ?_ rfl rfl⟩
    · rintro (a | a | a)
      exacts [kx a,m a.1,(I₃ hv).na e₃ a.1]
    · ext z; exact ⟨fun a => a.elim,fun a => a.1.elim⟩
  · exact ((I₂ h).na e₂ n).elim
  · exact (f trivial).elim

lemma comb_comb {Γ₁ Γ₂ Γ₃ Θ₁ Θ₂ : ASeq} (c₁ : Concl k l y Γ₁ Γ₂ Θ₁) (c₂ : Concl i j x Γ₁ Γ₃ Θ₂)
    (ik : i ≠ k) (xk : x ≠ k) (yi : y ≠ i) (I₁ : ∀ {u}, P u → Inv Γ₁ u) (I₂ : ∀ {u}, Q u → Inv Γ₂ u)
    (I₃ : ∀ {u}, R u → Inv Γ₃ u) : Comb i j x Θ₁ Γ₃ (Comb k l y Γ₁ Γ₂ P Q) R s ↔
    Comb k l y Θ₂ Γ₂ (Comb i j x Γ₁ Γ₃ P R) Q s :=
  ⟨comb_comb_aux c₁ c₂ ik xk yi I₁ I₂ I₃,comb_comb_aux c₂ c₁ ik.symm yi xk I₁ I₃ I₂⟩

/-! ## A contraction and a conjunction -/

set_option maxHeartbeats 2000000 in
lemma comb_un {Γ' : ASeq} (co : Concl i j x Γ Δ Θ) (I : ∀ {u}, P u → Inv Γ u)
    (J : ∀ {u}, Q u → Inv Δ u) (i₁ : i ≠ y) (i₂ : i ≠ 2::y) (i₃ : i ≠ 3::y) (x₁ : x ≠ y)
    (x₂ : x ≠ 2::y) (x₃ : x ≠ 3::y) (e₂ : Γ (2::y) ≠ none) (e : Γ (2::y) = Γ (3::y))
    (ey : Γ y = none) (d₁ : Δ y = none)
    (g : ∀ z, Γ' z ≠ none ↔ z = y ∨ z ≠ 2::y ∧ z ≠ 3::y ∧ Γ z ≠ none) :
    Comb i j x Γ' Δ (fun s => ∃ u, P u ∧ s = un .ctr y u) Q s ↔
      ∃ u, Comb i j x Γ Δ P Q u ∧ s = un .ctr y u := by
  have e₃ : Γ (3::y) ≠ none := e ▸ e₂
  have d₂ := (co.dis (2::y)).resolve_left e₂
  have d₃ := (co.dis (3::y)).resolve_left e₃
  have n₂ : (2::y : Addr) ≠ y := cons_ne_self _ _
  have n₃ : (3::y : Addr) ≠ y := cons_ne_self _ _
  have n₂₃ : (2::y : Addr) ≠ 3::y := by simp
  have mi {u : Bs} : i ∈ (un .ctr y u).a ↔ i ∈ u.a := by
    rw [mem_un_a i₁]; tauto
  have a {u} (h : P u) (m : i ∉ u.a) : side i (fresh x j Δ) (un .ctr y u) =
      un .ctr y (side i (fresh x j Δ) u) := by
    refine Bs.ext rfl ?_ rfl rfl
    ext z
    have me : Meets .ctr y (side i (fresh x j Δ) u) ↔ Meets .ctr y u := Iff.rfl
    have di : i ∈ (un .ctr y u).dn ↔ ¬ Meets .ctr y u ∧ i ∈ u.dn := by rw [mem_un_dn i₁]; tauto
    change (i ∈ (un .ctr y u).dn ∧ (z ∈ (un .ctr y u).dn ∧ z ≠ i ∨ z ∈ fresh x j Δ)) ↔ _
    rw [di]
    by_cases f : z = y
    · subst f
      rw [mem_un_dn_self,mem_un_dn_self,me]
      simp only [side,fresh,Set.mem_setOf_eq,x₁.symm,x₂.symm,x₃.symm,i₁.symm,i₂.symm,i₃.symm,
        d₁,d₂,d₃,ne_eq,not_true_eq_false,not_false_eq_true,and_true,and_false,or_false]
      tauto
    · rw [mem_un_dn f,mem_un_dn f,me]
      have z₂ : z ∈ fresh x j Δ → z ≠ 2::y := by
        rintro (h | h) rfl; exacts [x₂ h.symm,h.2 d₂]
      have z₃ : z ∈ fresh x j Δ → z ≠ 3::y := by
        rintro (h | h) rfl; exacts [x₃ h.symm,h.2 d₃]
      change _ ↔ ¬ Meets .ctr y u ∧ (i ∈ u.dn ∧ (z ∈ u.dn ∧ z ≠ i ∨ z ∈ fresh x j Δ)) ∧ _
      tauto
  have b {v} (h : Q v) (m : j ∉ v.a) : side j (fresh x i Γ') v = un .ctr y (side j (fresh x i Γ) v) := by
    have o₁ := (J h).na d₁
    have o₂ := (J h).na d₂
    have o₃ := (J h).na d₃
    have me : ¬ Meets .ctr y (side j (fresh x i Γ) v) := fun h => o₂ h.1
    refine Bs.ext ?_ ?_ rfl ?_
    · ext z
      change z ∈ v.a ↔ _
      by_cases f : z = y
      · subst f; rw [mem_un_a_self]; exact iff_of_false o₁ (by rintro (h | h); exacts [o₂ h,o₃ h])
      · rw [mem_un_a f]
        exact ⟨fun m => ⟨m,fun f => o₂ (f ▸ m),fun f => o₃ (f ▸ m)⟩,fun m => m.1⟩
    · ext z
      have p₁ := (J h).nd d₁
      have p₂ := (J h).nd d₂
      have p₃ := (J h).nd d₃
      by_cases f : z = y
      · subst f
        rw [mem_un_dn_self]
        simp only [side,fresh,Set.mem_setOf_eq,g,x₁.symm,x₂.symm,x₃.symm,i₁.symm,i₂.symm,i₃.symm,
          p₁,p₂,p₃,e₂,e₃,me,ne_eq,not_false_eq_true,true_and,false_and,false_or,true_or,and_true]
        exact ⟨fun h => ⟨me,h,h⟩,fun h => h.2.1⟩
      · rw [mem_un_dn f]
        simp only [side,fresh,Set.mem_setOf_eq,g,f,false_or]
        have q₂ : z = 2::y → z ∉ v.dn ∧ z ≠ x := by rintro rfl; exact ⟨p₂,x₂.symm⟩
        have q₃ : z = 3::y → z ∉ v.dn ∧ z ≠ x := by rintro rfl; exact ⟨p₃,x₃.symm⟩
        constructor
        · rintro ⟨a,b⟩; exact ⟨me,⟨a,by tauto⟩,by tauto,by tauto⟩
        · rintro ⟨-,⟨a,b⟩,c,d⟩; exact ⟨a,by tauto⟩
    · exact propext ⟨.inl,fun h => h.elim id fun h => (me h).elim⟩
  have d {u v} (h : P u) (h' : Q v) (o : ¬ u.two) : join i j x (un .ctr y u) v =
      un .ctr y (join i j x u v) := by
    have o₁ := (J h').na d₁
    have o₂ := (J h').na d₂
    have o₃ := (J h').na d₃
    have m₂ : 2::y ∈ (join i j x u v).a ↔ 2::y ∈ u.a := by
      change (_ = _ ∨ _) ↔ _
      simp [x₂.symm,i₂.symm,o₂]
    have m₃ : 3::y ∈ (join i j x u v).a ↔ 3::y ∈ u.a := by
      change (_ = _ ∨ _) ↔ _
      simp [x₃.symm,i₃.symm,o₃]
    have me : ¬ Meets .ctr y (join i j x u v) := fun k =>
      n₂₃ ((I h).one o _ (m₂.mp k.1) _ (m₃.mp k.2.1) e)
    refine Bs.ext ?_ ?_ rfl ?_
    · ext z
      by_cases f : z = y
      · subst f
        rw [mem_un_a_self,m₂,m₃]
        change (z = x ∨ (z ∈ (un .ctr z u).a ∧ z ≠ i ∨ z ∈ v.a ∧ z ≠ j)) ↔ _
        rw [mem_un_a_self]
        simp [x₁.symm,i₁.symm,o₁]
      · rw [mem_un_a f]
        change (z = x ∨ (z ∈ (un .ctr y u).a ∧ z ≠ i ∨ z ∈ v.a ∧ z ≠ j)) ↔
          (z = x ∨ (z ∈ u.a ∧ z ≠ i ∨ z ∈ v.a ∧ z ≠ j)) ∧ _
        rw [mem_un_a f]
        have q₂ : z = 2::y → z ∉ v.a ∧ z ≠ x := by rintro rfl; exact ⟨o₂,x₂.symm⟩
        have q₃ : z = 3::y → z ∉ v.a ∧ z ≠ x := by rintro rfl; exact ⟨o₃,x₃.symm⟩
        tauto
    · ext z
      refine iff_of_false id fun m => ?_
      by_cases f : z = y
      · subst f; exact (mem_un_dn_self.mp m).2.1
      · exact ((mem_un_dn f).mp m).2.1
    · exact propext ⟨.inl,fun h => h.elim id fun h => (me h).elim⟩
  constructor
  · rintro (⟨_,⟨u,h,rfl⟩,m,rfl⟩ | ⟨v,h,m,rfl⟩ | ⟨_,v,⟨u,h,rfl⟩,h',m,m',o,o',rfl⟩)
    · have m := fun k => m (mi.mpr k)
      exact ⟨_,.inl ⟨u,h,m,rfl⟩,a h m⟩
    · exact ⟨_,.inr (.inl ⟨v,h,m,rfl⟩),b h m⟩
    · exact ⟨_,.inr (.inr ⟨u,v,h,h',mi.mp m,m',o,o',rfl⟩),d h h' o⟩
  · rintro ⟨_,⟨u,h,m,rfl⟩ | ⟨v,h,m,rfl⟩ | ⟨u,v,h,h',m,m',o,o',rfl⟩,rfl⟩
    · exact .inl ⟨_,⟨u,h,rfl⟩,fun k => m (mi.mp k),(a h m).symm⟩
    · exact .inr (.inl ⟨v,h,m,(b h m).symm⟩)
    · exact .inr (.inr ⟨_,v,⟨u,h,rfl⟩,h',mi.mpr m,m',o,o',(d h h' o).symm⟩)

end PWS.LKStar.Syn.Need.Barrier
