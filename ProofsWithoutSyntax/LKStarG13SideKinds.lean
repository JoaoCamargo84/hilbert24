import ProofsWithoutSyntax.LKStarG13SideTraverse

/-!
# F1 · Weakening, contraction and ∨ are side moves, with units
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Compound.Side

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val NetAt)
open Cell

inductive WkT : Rows → Rows → Prop
  | mk (A : Formula) : WkT [] [gap A]
inductive AddT : Rows → Rows → Prop
  | mk {x y z : Slot} : AddCell x y z → AddT [x,y] [z]
inductive ParT : Rows → Rows → Prop
  | mk (x y : Slot) : ParT [x,y] [par x y]

/-- The inverse relation. -/
def Inv (T : Rows → Rows → Prop) : Rows → Rows → Prop := fun xs zs => T zs xs

variable {T : Rows → Rows → Prop} {l l' xs ys zs us d f : Rows} {x y z u v a b c a' b' c' : Slot}
  {R : Cut} {A B : Formula} {w : Marks} {s : Piece}

lemma fold_one (h : Fold [x] ys us) : ∃ y u, ys = [y] ∧ us = [u] ∧ AddCell x y u := by
  cases h with | cons h t => cases t; exact ⟨_,_,rfl,rfl,h⟩
lemma fold_two (h : Fold [x,y] ys us) : ∃ a b u v, ys = [a,b] ∧ us = [u,v] ∧ AddCell x a u ∧
    AddCell y b v := by
  cases h with | cons h t => cases t with | cons h' t => cases t; exact ⟨_,_,_,_,rfl,rfl,h,h'⟩
lemma one_fold (h : AddCell x y u) : Fold [x] [y] [u] := .cons h .nil
lemma two_fold (h : AddCell x a u) (h' : AddCell y b v) : Fold [x,y] [a,b] [u,v] :=
  .cons h (.cons h' .nil)
lemma slices_one {K : Set ℕ} (h : Slices K [x] us) : ∃ u, us = [u] ∧ Slice K x u := by
  cases h with | cons h t => cases t; exact ⟨_,rfl,h⟩
lemma slices_two {K : Set ℕ} (h : Slices K [x,y] us) : ∃ u v, us = [u,v] ∧ Slice K x u ∧
    Slice K y v := by
  cases h with | cons h t => cases t with | cons h' t => cases t; exact ⟨_,_,rfl,h,h'⟩
lemma one_slices {K : Set ℕ} (h : Slice K x u) : Slices K [x] [u] := .cons h .nil
lemma two_slices {K : Set ℕ} (h : Slice K x u) (h' : Slice K y v) : Slices K [x,y] [u,v] :=
  .cons h (.cons h' .nil)

lemma gap_add (h : AddCell (gap A) (gap B) u) : u = gap A := by
  cases h <;> rfl
lemma add_gaps (A : Formula) : AddCell (gap A : Slot) (gap A) (gap A) := .left (gap A)

lemma types_two (h : ctx [x,y] = ctx [a,b]) : x.ty = a.ty ∧ y.ty = b.ty := by simpa using h
lemma types_one (h : ctx [x] = ctx [a]) : x.ty = a.ty := by simpa using h

/-! ## The laws -/

theorem wk_law : Law WkT where
  blank := by rintro _ _ ⟨A⟩; exact .mk A
  tag := by rintro _ _ f ⟨A⟩; exact .mk A
  fold := by
    rintro _ _ _ _ _ ⟨A⟩ ⟨B⟩ - e F
    cases F
    obtain rfl : A = B := types_one e
    exact ⟨_,one_fold (add_gaps A),.mk A⟩
  slice := by rintro _ _ _ K ⟨A⟩ s; cases s; exact ⟨_,one_slices (.gap A),.mk A⟩
  balance := by rintro _ _ K ⟨A⟩; simp [Balanced,Cell.need]

theorem wk_inv_law : Law (Inv WkT) where
  blank := by rintro _ _ ⟨A⟩; exact .mk A
  tag := by rintro _ _ f ⟨A⟩; exact .mk A
  fold := by
    rintro _ _ _ _ _ ⟨A⟩ ⟨B⟩ e - F
    obtain ⟨_,u,e',rfl,h⟩ := fold_one F
    cases e'
    rw [gap_add h]
    exact ⟨[],.nil,.mk A⟩
  slice := by
    rintro _ _ _ K ⟨A⟩ s
    obtain ⟨u,rfl,t⟩ := slices_one s
    rw [slice_gap t]
    exact ⟨[],.nil,.mk A⟩
  balance := by rintro _ _ K ⟨A⟩; simp [Balanced,Cell.need]

theorem add_law : Law AddT where
  blank := by
    rintro _ _ ⟨h⟩
    have t := h.types
    simp only [blanks,ctx_cons,ctx_nil,List.map_cons,List.map_nil,← t.1,t.2]
    exact .mk (add_gaps _)
  tag := by rintro _ _ f ⟨h⟩; exact .mk (add_rename f h)
  fold := by
    rintro _ _ _ _ _ ⟨h⟩ ⟨k⟩ - e F
    obtain ⟨_,_,u,v,e',rfl,h₁,h₂⟩ := fold_two F
    cases e'
    obtain ⟨t,ht⟩ := AddCell.exists (types_one e)
    exact ⟨_,one_fold ht,.mk (add_medial h k ht h₁ h₂)⟩
  slice := by
    rintro _ _ _ K ⟨h⟩ s
    obtain ⟨u,v,rfl,s₁,s₂⟩ := slices_two s
    obtain ⟨t,ht⟩ := AddCell.exists ((slice_ty s₁).trans (h.types.1.trans (slice_ty s₂).symm))
    exact ⟨_,one_slices (.plus h ht s₁ s₂),.mk ht⟩
  balance := by rintro _ _ K ⟨h⟩; simp [balanced_add h]

theorem add_inv_law : Law (Inv AddT) where
  blank := by intro xs zs h; exact add_law.blank (xs:=zs) (zs:=xs) h
  tag := by intro xs zs f h; exact add_law.tag (xs:=zs) (zs:=xs) f h
  fold := by
    rintro _ _ _ _ _ ⟨h⟩ ⟨k⟩ - e F
    obtain ⟨_,u,e',rfl,ht⟩ := fold_one F
    cases e'
    obtain ⟨e₁,e₂⟩ := types_two e
    obtain ⟨p,hp⟩ := AddCell.exists e₁
    obtain ⟨q,hq⟩ := AddCell.exists e₂
    exact ⟨_,two_fold hp hq,.mk (add_medial h k ht hp hq)⟩
  slice := by
    rintro _ _ _ K ⟨h⟩ s
    obtain ⟨u,rfl,t⟩ := slices_one s
    obtain ⟨a,b,k,s₁,s₂⟩ := slice_add t h
    exact ⟨_,two_slices s₁ s₂,.mk k⟩
  balance := by intro xs zs K h; exact (add_law.balance (xs:=zs) (zs:=xs) h).symm

theorem par_law : Law ParT where
  blank := by
    rintro _ _ ⟨x,y⟩
    simp only [blanks,ctx_cons,ctx_nil,List.map_cons,List.map_nil,par_ty]
    exact .mk (gap x.ty) (gap y.ty)
  tag := by
    rintro _ _ f ⟨x,y⟩
    simp only [Compound.tag,List.map_cons,List.map_nil,par_rename]
    exact .mk _ _
  fold := by
    rintro _ _ _ _ _ ⟨x,y⟩ ⟨x',y'⟩ - e F
    obtain ⟨_,_,u,v,e',rfl,h₁,h₂⟩ := fold_two F
    cases e'
    exact ⟨_,one_fold (par_add h₁ h₂),.mk u v⟩
  slice := by
    rintro _ _ _ K ⟨x,y⟩ s
    obtain ⟨u,v,rfl,s₁,s₂⟩ := slices_two s
    exact ⟨_,one_slices (.par s₁ s₂),.mk u v⟩
  balance := by rintro _ _ K ⟨x,y⟩; simp [balanced_par]

theorem par_inv_law : Law (Inv ParT) where
  blank := by intro xs zs h; exact par_law.blank (xs:=zs) (zs:=xs) h
  tag := by intro xs zs f h; exact par_law.tag (xs:=zs) (zs:=xs) f h
  fold := by
    rintro _ _ _ _ _ ⟨x,y⟩ ⟨x',y'⟩ - e F
    obtain ⟨_,u,e',rfl,ht⟩ := fold_one F
    cases e'
    obtain ⟨e₁,e₂⟩ := types_two e
    obtain ⟨p,hp⟩ := AddCell.exists e₁
    obtain ⟨q,hq⟩ := AddCell.exists e₂
    rw [add_unique ht (par_add hp hq)]
    exact ⟨_,two_fold hp hq,.mk p q⟩
  slice := by
    rintro _ _ _ K ⟨x,y⟩ s
    obtain ⟨u,rfl,t⟩ := slices_one s
    obtain ⟨a,b,rfl,s₁,s₂⟩ := slice_par t
    exact ⟨_,two_slices s₁ s₂,.mk a b⟩
  balance := by intro xs zs K h; exact (par_law.balance (xs:=zs) (zs:=xs) h).symm

/-! ## The forward direction -/

theorem wk_gather : Gather WkT := by
  rintro _ _ xs' ⟨A⟩ e
  cases xs' with
  | cons => cases e
  | nil => exact ⟨_,.mk A,rfl,fun _ g => .gap A g⟩

lemma two_of {xs : Rows} (h : ctx xs = ctx [a,b]) : ∃ x y, xs = [x,y] ∧ x.ty = a.ty ∧ y.ty = b.ty := by
  rcases xs with _|⟨x,_|⟨y,_|⟨z,l⟩⟩⟩
  · have := congrArg List.length h; simp at this
  · have := congrArg List.length h; simp at this
  · exact ⟨x,y,rfl,types_two h⟩
  · have := congrArg List.length h; simp at this

theorem add_gather : Gather AddT := by
  rintro _ _ xs' ⟨h⟩ e
  obtain ⟨x,y,rfl,e₁,e₂⟩ := two_of e
  obtain ⟨t,ht⟩ := AddCell.exists (e₁.trans (h.types.1.trans e₂.symm))
  exact ⟨_,.mk ht,by simp [ht.types.2,h.types.2,e₁],fun _ g => .sum h ht g⟩

theorem par_gather : Gather ParT := by
  rintro _ _ xs' ⟨a,b⟩ e
  obtain ⟨x,y,rfl,e₁,e₂⟩ := two_of e
  exact ⟨_,.mk x y,by simp [par_ty,e₁,e₂],fun _ g => .par g⟩

/-! ## The inverse direction -/

lemma go_swap (h : Go R A z f ((a,false)::(b,false)::w) (a'::b'::l) d) (ha : a'.ty = a.ty)
    (hb : b'.ty = b.ty) (hl : ctx l = ctx (stay w)) :
    Go R A z f ((b,false)::(a,false)::w) (b'::a'::l) d :=
  .perm (route_front (l₁:=[a']) (w₁:=quiet [a]) (l₂:=[b']) (w₂:=quiet [b])
    (congrArg (fun A => [A]) ha) (congrArg (fun A => [A]) hb) hl) h

/-- Two rules on the four parts. -/
lemma go_pair {p q p' q' e e' : Slot}
    (C₁ : ∀ {w l}, Go R A z f ((a,false)::(b,false)::w) (a'::b'::l) d →
      Go R A z f ((p,false)::w) (p'::l) d)
    (C₂ : ∀ {w l}, Go R A z f ((c,false)::(e,false)::w) (c'::e'::l) d →
      Go R A z f ((q,false)::w) (q'::l) d)
    (ha : a'.ty = a.ty) (hb : b'.ty = b.ty) (hc : c'.ty = c.ty) (he : e'.ty = e.ty)
    (hp : p'.ty = p.ty) (hq : q'.ty = q.ty) (hl : ctx l = ctx (stay w))
    (h : Go R A z f (quiet [a,c] ++ (quiet [b,e] ++ w)) ([a',c'] ++ ([b',e'] ++ l)) d) :
    Go R A z f (quiet [p,q] ++ w) ([p',q'] ++ l) d := by
  have h₁ : Go R A z f ((a,false)::(b,false)::(c,false)::(e,false)::w) (a'::b'::c'::e'::l) d := by
    refine .perm (route_app (l:=[a']) (l':=[a']) (w:=quiet [a]) (w':=quiet [a])
      (route_refl (congrArg (fun A => [A]) ha)) (route_front (l₁:=[c']) (w₁:=quiet [c]) (l₂:=[b'])
        (w₂:=quiet [b]) (l:=e'::l) (w:=(e,false)::w) (congrArg (fun A => [A]) hc)
        (congrArg (fun A => [A]) hb) (congrArg₂ List.cons he hl))) h
  have h₂ := C₁ h₁
  have h₃ : Go R A z f ((c,false)::(e,false)::(p,false)::w) (c'::e'::p'::l) d :=
    .perm (route_front (l₁:=[p']) (w₁:=quiet [p]) (l₂:=[c',e']) (w₂:=quiet [c,e])
      (congrArg (fun A => [A]) hp) (congrArg₂ (fun A B => [A,B]) hc he) hl) h₂
  exact go_swap (C₂ h₃) hq hp hl

lemma prime_solid (h : Prime c) : Solid c := by
  rcases h with ⟨_,_,_,rfl⟩|⟨_,rfl⟩|⟨_,_,rfl⟩
  · exact solid_atom ..
  · exact solid_truth _
  · exact solid_join ..

lemma prime_par (h : Prime (par x y)) : False := by
  obtain ⟨_,_,_,h⟩|⟨_,h⟩|⟨_,_,h⟩ := h <;> cases x <;> cases y <;> cases h

lemma block_two (o : ∀ xs zs, T xs zs → ∃ c, xs = [c]) {A : Formula} {Δ : Seq}
    (h : Pt T [.block [A] Δ] [x] us) : T [x] us ∧ ctx us = Δ ∧ x.ty = A := by
  have e := h.dom
  rcases h.cases_one o with ⟨h,_⟩|⟨Δ',h,h',t⟩
  · cases h
  · obtain ⟨-,rfl⟩ := Piece.block.inj (List.cons.inj (congrArg (fun s => [s]) h)).1
    exact ⟨t,h',by simpa [Piece.dom] using e⟩

lemma wk_one : ∀ xs zs, Inv WkT xs zs → ∃ c, xs = [c] := by rintro _ _ ⟨A⟩; exact ⟨_,rfl⟩
lemma add_one : ∀ xs zs, Inv AddT xs zs → ∃ c, xs = [c] := by rintro _ _ ⟨h⟩; exact ⟨_,rfl⟩
lemma par_one : ∀ xs zs, Inv ParT xs zs → ∃ c, xs = [c] := by rintro _ _ ⟨x,y⟩; exact ⟨_,rfl⟩

lemma wk_view (h : Inv WkT [x] us) : us = [] ∧ x = gap x.ty := by
  generalize e : [x] = q at h
  cases h; cases e; exact ⟨rfl,rfl⟩
lemma add_view (h : Inv AddT [x] us) : ∃ a b, us = [a,b] ∧ AddCell a b x := by
  generalize e : [x] = q at h
  cases h with | mk h => cases e; exact ⟨_,_,rfl,h⟩
lemma par_view (h : Inv ParT [x] us) : ∃ a b, us = [a,b] ∧ x = par a b := by
  generalize e : [x] = q at h
  cases h with | mk x y => cases e; exact ⟨_,_,rfl,rfl⟩

theorem wk_reverse : Reverse (Inv WkT) where
  one := wk_one _ _
  prime := by
    intro c c' zs p h
    obtain ⟨-,h₀⟩ := wk_view h
    obtain ⟨_,_,_,rfl⟩|⟨_,rfl⟩|⟨_,_,rfl⟩ := p <;> cases h₀
  gap := by
    intro B zs h R A z f w l d g
    obtain ⟨rfl,-⟩ := wk_view h
    exact g
  par := by
    intro x y zs h
    obtain ⟨rfl,h₀⟩ := wk_view h
    obtain ⟨B,C,-,rfl,rfl⟩ := par_gap h₀
    refine ⟨.block [B] [],.block [C] [],[],[],block_one (.mk B) rfl rfl,block_one (.mk C) rfl rfl,?_⟩
    intro x' y' xs' ys' hx hy
    obtain ⟨bx,-,ex⟩ := block_two wk_one hx
    obtain ⟨cy,-,ey⟩ := block_two wk_one hy
    obtain ⟨rfl,gx⟩ := wk_view bx
    obtain ⟨rfl,gy⟩ := wk_view cy
    rw [gx,gy]
    exact ⟨[],.mk _,rfl,fun _ g => g⟩
  sum := by
    intro x y u zs a h
    obtain ⟨rfl,h₀⟩ := wk_view h
    rw [h₀] at a
    obtain ⟨rfl,rfl⟩ := add_gap a
    refine ⟨.block [_] [],.block [_] [],[],[],block_one (.mk _) rfl rfl,block_one (.mk _) rfl rfl,?_⟩
    intro x' y' u' xs' ys' a' hx hy
    obtain ⟨bx,-,ex⟩ := block_two wk_one hx
    obtain ⟨cy,-,ey⟩ := block_two wk_one hy
    obtain ⟨rfl,gx⟩ := wk_view bx
    obtain ⟨rfl,gy⟩ := wk_view cy
    rw [gx,gy] at a'
    rw [gap_add a']
    exact ⟨[],.mk _,rfl,fun _ g => g⟩

theorem add_reverse : Reverse (Inv AddT) where
  one := add_one _ _
  prime := by
    intro c c' zs p h e
    obtain ⟨a,b,rfl,h₀⟩ := add_view h
    rcases (prime_solid p).2 _ _ h₀ with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · refine ⟨[c',gap c'.ty],.mk (.right c'),by simp [e],fun hl g => ?_⟩
      rw [← e]
      exact go_swap (.gap _ g) rfl e hl
    · refine ⟨[gap c'.ty,c'],.mk (.left c'),by simp [e],fun hl g => ?_⟩
      rw [← e]
      exact .gap _ g
  gap := by
    intro B zs h R A z f w l d g
    obtain ⟨a,b,rfl,h₀⟩ := add_view h
    obtain ⟨rfl,rfl⟩ := add_gap h₀
    exact .gap _ (.gap _ g)
  par := by
    intro x y zs h
    obtain ⟨_,_,rfl,h₀⟩ := add_view h
    obtain ⟨a,b,c,e,rfl,rfl,h₁,h₂⟩ := add_par h₀
    refine ⟨.block [_] _,.block [_] _,[a,c],[b,e],block_one (.mk h₁) rfl rfl,
      block_one (.mk h₂) rfl rfl,?_⟩
    intro x' y' xs' ys' hx hy
    obtain ⟨bx,ex,-⟩ := block_two add_one hx
    obtain ⟨cy,ey,-⟩ := block_two add_one hy
    obtain ⟨a',c',rfl,k₁⟩ := add_view bx
    obtain ⟨b',e',rfl,k₂⟩ := add_view cy
    obtain ⟨ea,ec⟩ := types_two ex
    obtain ⟨eb,ee⟩ := types_two ey
    refine ⟨_,.mk (par_add k₁ k₂),by simp [par_ty,ea,eb,ec,ee],fun hl g => ?_⟩
    exact go_pair (fun h => .par h) (fun h => .par h) ea eb ec ee
      (by simp [forest,par_ty,ea,eb]) (by simp [forest,par_ty,ec,ee]) hl g
  sum := by
    intro x y u zs k h
    obtain ⟨a,b,rfl,h₀⟩ := add_view h
    obtain ⟨p,q,r,s,h₁,h₂,k₁,k₂⟩ := add_refine k h₀
    refine ⟨.block [_] _,.block [_] _,[p,q],[r,s],block_one (.mk h₁) rfl rfl,
      block_one (.mk h₂) rfl rfl,?_⟩
    intro x' y' u' xs' ys' k' hx hy
    obtain ⟨bx,ex,-⟩ := block_two add_one hx
    obtain ⟨cy,ey,-⟩ := block_two add_one hy
    obtain ⟨p',q',rfl,j₁⟩ := add_view bx
    obtain ⟨r',s',rfl,j₂⟩ := add_view cy
    obtain ⟨ep,eq⟩ := types_two ex
    obtain ⟨er,es⟩ := types_two ey
    obtain ⟨a',ha⟩ := AddCell.exists (ep.trans (k₁.types.1.trans er.symm))
    obtain ⟨b',hb⟩ := AddCell.exists (eq.trans (k₂.types.1.trans es.symm))
    have ta : a'.ty = a.ty := by rw [ha.types.2,k₁.types.2,ep]
    have tb : b'.ty = b.ty := by rw [hb.types.2,k₂.types.2,eq]
    refine ⟨_,.mk (add_medial j₁ j₂ k' ha hb),by simp [ta,tb],fun hl g => ?_⟩
    exact go_pair (fun h => .sum k₁ ha h) (fun h => .sum k₂ hb h) ep er eq es ta tb hl g

theorem par_reverse : Reverse (Inv ParT) where
  one := par_one _ _
  prime := by
    intro c c' zs p h
    obtain ⟨a,b,rfl,rfl⟩ := par_view h
    exact (prime_par p).elim
  gap := by
    intro B zs h R A z f w l d g
    obtain ⟨a,b,rfl,h₀⟩ := par_view h
    obtain ⟨_,_,-,rfl,rfl⟩ := par_gap h₀.symm
    exact .gap _ (.gap _ g)
  par := by
    intro x y zs h
    obtain ⟨a,b,rfl,h₀⟩ := par_view h
    obtain ⟨rfl,rfl⟩ := par_inj h₀
    refine ⟨_,_,_,_,keep_one x,keep_one y,?_⟩
    intro x' y' xs' ys' hx hy
    obtain ⟨_,rfl,ex,gx⟩ := Pt.head hx
    obtain ⟨_,rfl,ey,gy⟩ := Pt.head hy
    cases gx; cases gy
    exact ⟨_,.mk x' y',by simp [ex,ey],fun _ g => g⟩
  sum := by
    intro x y u zs k h
    obtain ⟨a,b,rfl,rfl⟩ := par_view h
    obtain ⟨p,q,r,s,rfl,rfl,k₁,k₂⟩ := add_par k
    refine ⟨.block [_] _,.block [_] _,[p,q],[r,s],block_one (.mk p q) rfl rfl,
      block_one (.mk r s) rfl rfl,?_⟩
    intro x' y' u' xs' ys' k' hx hy
    obtain ⟨bx,ex,-⟩ := block_two par_one hx
    obtain ⟨cy,ey,-⟩ := block_two par_one hy
    obtain ⟨p',q',rfl,rfl⟩ := par_view bx
    obtain ⟨r',s',rfl,rfl⟩ := par_view cy
    obtain ⟨ep,eq⟩ := types_two ex
    obtain ⟨er,es⟩ := types_two ey
    obtain ⟨a',ha⟩ := AddCell.exists (ep.trans (k₁.types.1.trans er.symm))
    obtain ⟨b',hb⟩ := AddCell.exists (eq.trans (k₂.types.1.trans es.symm))
    have ta : a'.ty = a.ty := by rw [ha.types.2,k₁.types.2,ep]
    have tb : b'.ty = b.ty := by rw [hb.types.2,k₂.types.2,eq]
    refine ⟨[a',b'],by rw [add_unique k' (par_add ha hb)]; exact .mk _ _,by simp [ta,tb],fun hl g => ?_⟩
    exact go_pair (fun h => .sum k₁ ha h) (fun h => .sum k₂ hb h) ep er eq es ta tb hl g

end PWS.LKStar.Units.Structural.Compound.Side
