import ProofsWithoutSyntax.LKStarG12Plug

/-!
# b4 · Literal cuts on rows

The composition of G7e gives the results of the calculation at a literal cut, so the program draws one of
these results.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Program.Check

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar (Path Token Graph)
open PWS.LKStar.Graph (mem_support)
open PWS.LKStar.Units (Formula Seq)
open PWS.LKStar.Image (iso_refl)
open PWS.LKStar.Units.Structural.Compound (Cell Rows Slot ctx blanks Sound ctx_app ctx_cons forest Calculate
  calculate_safe Reduce)
open PWS.LKStar.Units.Structural.Derivation (Figure Drawn Named Shown inks links recs shown_print some_frame
  cut_shown cutoff_rows view_drawn positions)
open PWS.LKStar.Units.Structural.Gentzen (Free factor_code Boundary)
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)
open PWS.LKStar.Units.Structural.Atomic (Port Allowed compose)

variable {g l r : Sheet} {i j : ℕ} {a₁ a₂ b₁ b₂ : Rows} {x y : Slot} {A : Figure ℕ}

/-! ## Renumbered rows -/

lemma live_draw {u : Token ℕ} (h : u ∈ x.draw.support) : x.val ≠ none := by
  cases x with
  | gap => exact absurd h (Multiset.notMem_zero _)
  | hit => exact fun e => by cases e

lemma live_link {u v : Token ℕ} (h : x.draw.Linked u v) : x.val ≠ none := by
  cases x with
  | gap => exact (h.elim (Multiset.notMem_zero _) (Multiset.notMem_zero _)).elim
  | hit => exact fun e => by cases e

/-- The rows get new numbers. Blank rows may appear or disappear. -/
theorem drawn_shift {l l' : Rows} (d : Drawn A (l.map Cell.draw)) {k : ℕ × Path → ℕ × Path}
    (a : ∀ (n : ℕ) (x : Slot), l[n]? = some x → x.val ≠ none → ∃ m : ℕ, l'[m]? = some x)
    (b : ∀ (m : ℕ) (y : Slot), l'[m]? = some y → y.val ≠ none → ∃ n : ℕ, l[n]? = some y ∧ ∀ σ, k (n,σ) = (m,σ)) :
    Drawn (A.move k) (l'.map Cell.draw) := by
  have a' {x : Slot} (m : x ∈ l) (h : x.val ≠ none) : x ∈ l' := by
    obtain ⟨n,e⟩ := List.mem_iff_getElem?.mp m
    obtain ⟨m,e⟩ := a n x e h
    exact List.mem_of_getElem? e
  have b' {x : Slot} (m : x ∈ l') (h : x.val ≠ none) : x ∈ l := by
    obtain ⟨n,e⟩ := List.mem_iff_getElem?.mp m
    obtain ⟨m,e,_⟩ := b n x e h
    exact List.mem_of_getElem? e
  refine d.change k (fun u => ⟨?_,?_⟩) (fun u v => ⟨?_,?_⟩) ?_
  · rintro ⟨G,m,i⟩
    obtain ⟨x,w,rfl⟩ := List.mem_map.mp m
    exact ⟨_,List.mem_map_of_mem (a' w (live_draw i)),i⟩
  · rintro ⟨G,m,i⟩
    obtain ⟨x,w,rfl⟩ := List.mem_map.mp m
    exact ⟨_,List.mem_map_of_mem (b' w (live_draw i)),i⟩
  · rintro ⟨G,m,i⟩
    obtain ⟨x,w,rfl⟩ := List.mem_map.mp m
    exact ⟨_,List.mem_map_of_mem (a' w (live_link i)),i⟩
  · rintro ⟨G,m,i⟩
    obtain ⟨x,w,rfl⟩ := List.mem_map.mp m
    exact ⟨_,List.mem_map_of_mem (b' w (live_link i)),i⟩
  · rintro u ⟨n,σ⟩ h
    obtain ⟨x,e,i⟩ := rec_row.mp h
    obtain ⟨m,e',f⟩ := b n x e (live_draw (mem_support.mpr ⟨_,i⟩))
    exact ⟨(m,σ),rec_row.mpr ⟨x,e',i⟩,f σ⟩

/-- Row i becomes the first one. -/
def front (i k : ℕ) : ℕ := if k = i then 0 else Sheet.slide i k + 1

lemma get_rest {m : ℕ} : (a₁ ++ a₂)[m]? = (a₁ ++ x :: a₂)[if m < a₁.length then m else m+1]? := by
  split_ifs with h
  · rw [List.getElem?_append_left h,List.getElem?_append_left h]
  · rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),
      show m + 1 - a₁.length = m - a₁.length + 1 by omega,List.getElem?_cons_succ]

theorem drawn_front (d : Drawn A ((a₁ ++ x :: a₂).map Cell.draw)) :
    Drawn (A.move fun t => (front a₁.length t.1,t.2)) ((x :: (a₁ ++ a₂)).map Cell.draw) := by
  refine drawn_shift d (fun n z e _ => ?_) fun m z e _ => ?_
  · have m := List.mem_of_getElem? e
    exact List.mem_iff_getElem?.mp (List.perm_middle.mem_iff.mp m)
  · cases m with
    | zero =>
      obtain rfl := Option.some.inj e
      exact ⟨a₁.length,by simp,fun σ => by simp [front]⟩
    | succ m =>
      rw [List.getElem?_cons_succ,get_rest (x:=x)] at e
      refine ⟨_,e,fun σ => ?_⟩
      refine Prod.ext ?_ rfl
      change front _ _ = m + 1
      unfold front Sheet.slide
      split_ifs <;> omega

/-! ## Sheets as ports -/

lemma ported_of {P : Port} {xs zs : List Addr} {a : ℕ → ℕ}
    (e : ((fig g).move fun t => (front i t.1,t.2)).Iso (Figure.read (P.x :: xs) P.X)) (nx : P.x ∉ xs)
    (mem : ∀ v, (P.X.h v).z ∈ P.x :: xs)
    (ha : ∀ z ∈ xs, ∀ k, k ≠ i → Sheet.slide i k = xs.idxOf z → a k = zs.idxOf z) :
    ∃ m, Ported g i a zs P m := by
  obtain ⟨e,adj,same,spot⟩ := e
  change {u // u ∈ g.vs} ≃ P.X.W at e
  have spot (u : {u // u ∈ g.vs}) : (P.x :: xs).idxOf (P.X.h (e u)).z = front i (g.root u.1) ∧
      (P.X.h (e u)).path = (g.site u.1).2 := Prod.mk.inj (spot u)
  have tip (u : {u // u ∈ g.vs}) (h : P.Live (P.d.e (e u))) : P.tip ⟨P.d.e (e u),h⟩ = P.X.h (e u) :=
    P.d.tip_vertex (e u)
  have rt (u : {u // u ∈ g.vs}) : g.root u.1 = i ↔ (P.X.h (e u)).z = P.x := by
    have q := (spot u).1
    constructor
    · intro o
      rw [o,show front i i = 0 by simp [front]] at q
      by_contra n
      rw [List.idxOf_cons_ne _ (Ne.symm n)] at q; omega
    · intro o
      rw [o,List.idxOf_cons_self] at q
      by_contra n
      simp [front,n] at q
  refine ⟨fun u => P.d.e (e u),fun u v h => e.injective (P.d.e.injective h),fun t h => ?_,
    fun u => (P.d.live _).mp ⟨_,rfl⟩,fun u v => ?_,fun u v => ?_,fun u => ?_,fun u h n => ?_⟩
  · obtain ⟨x,rfl⟩ := (P.d.live t).mpr h
    obtain ⟨u,rfl⟩ := e.surjective x
    exact ⟨u,rfl⟩
  · exact (adj u v).trans (P.d.adj _ _).symm
  · exact (same u v).trans (P.d.colour _ _)
  · rw [rt]
    refine ⟨fun o => ⟨(P.d.live _).mp ⟨_,rfl⟩,(congrArg _ (tip u _)).trans o⟩,fun ⟨h,o⟩ => ?_⟩
    exact (congrArg _ (tip u h)).symm.trans o
  · have o : (P.X.h (e u)).z ≠ P.x := fun o => n ⟨h,(congrArg _ (tip u h)).trans o⟩
    have m := (List.mem_cons.mp (mem (e u))).resolve_left o
    rw [tip u h]
    refine Prod.ext (ha _ m _ (fun c => o ((rt u).mp c)) ?_) (spot u).2.symm
    have q := (spot u).1
    rw [List.idxOf_cons_ne _ (Ne.symm o)] at q
    have c : g.root u.1 ≠ i := fun c => o ((rt u).mp c)
    simp only [front,if_neg c] at q; omega

lemma ported_hit {P : Port} {a : ℕ → ℕ} {zs : List Addr} {m : {u // u ∈ g.vs} → P.T}
    (h : Ported g i a zs P m) : g.hit i = true ↔ Nonempty P.Hit := by
  unfold Sheet.hit
  rw [List.any_eq_true]
  constructor
  · rintro ⟨u,n,o⟩
    exact ⟨⟨_,Port.used_of ((h.root ⟨u,n⟩).mp (by simpa using o))⟩⟩
  · rintro ⟨⟨c,o⟩⟩
    obtain ⟨u,e⟩ := h.range _ o.1
    exact ⟨u.1,u.2,by simpa using (h.root u).mpr (e ▸ o)⟩

/-! ## The literal cut -/

lemma closed_plug {a b : ℕ → ℕ} {s : List Formula} (pl : Placed l) (cr : Closed r) :
    Closed (Sheet.plug s l i a r j b) := by
  intro u m v e
  cases u with
  | base => cases e
  | side => cases e
  | old u =>
    obtain ⟨w,e',rfl⟩ := Option.map_eq_some_iff.mp e
    obtain ⟨m₁,m₂,m₃⟩ := mem_plug_old.mp m
    obtain ⟨c,d⟩ := pl.back u m₁ w e'
    refine ⟨mem_plug_old.mpr ⟨c,m₃ w e',fun x h => ?_⟩,fun h => pl.other u m₁ w e' (Name.old.inj h)⟩
    rw [d] at h
    obtain rfl := Option.some.inj h
    exact m₂
  | new h u =>
    obtain ⟨w,e',rfl⟩ := Option.map_eq_some_iff.mp e
    obtain ⟨m₁,m₂⟩ := mem_plug_new.mp m
    obtain ⟨c,d⟩ := cr u m₂ w e'
    exact ⟨mem_plug_new.mpr ⟨m₁,c⟩,fun h => d (Name.new.inj h).2⟩

theorem literal_spec {n : ℕ} {s : Bool} (copy : Bool) (dl : Draws l (a₁ ++ x :: a₂))
    (dr : Draws r (b₁ ++ y :: b₂)) (sl : Sound (a₁ ++ x :: a₂)) (sr : Sound (b₁ ++ y :: b₂))
    (e : y.ty = x.ty.dual) (tx : x.ty = .lit n s) :
    ∃ p q, Calculate forest x (a₁ ++ a₂) y (b₁ ++ b₂) p q ∧
      Draws (Sheet.literalCut copy l a₁.length r b₁.length) (p ++ q) := by
  have sl' : Sound (x :: (a₁ ++ a₂)) := sl.perm List.perm_middle
  have sr' : Sound (y :: (b₁ ++ b₂)) := sr.perm List.perm_middle
  obtain ⟨p,hp⟩ := factor_code sl'.factor
  obtain ⟨q,hq⟩ := factor_code sr'.factor
  have rp := hp.rep sl'
  have rq := hq.rep sr'
  have fp : Free p (.lit n s :: ctx (a₁ ++ a₂)) := tx ▸ rp.free
  have fq : Free q ((Formula.lit n s).dual :: ctx (b₁ ++ b₂)) := by rw [← tx,← e]; exact rq.free
  obtain ⟨i,j,xs,ys,Γ,Δ,Ω,f,u,v,o⟩ := some_frame (.lit n s) (ctx (a₁ ++ a₂)) (ctx (b₁ ++ b₂))
  have sF : Shown p _ := ⟨_,rp,drawn_front dl.drawn⟩
  have sG : Shown q _ := ⟨_,rq,drawn_front dr.drawn⟩
  have iF := sF.unique (shown_print u fp)
  have iG := sG.unique (shown_print v fq)
  have lx : l.seq.length - 1 = xs.length := by
    have := u.len
    rw [← dl.seq]
    simp only [ctx,List.length_map,List.length_append,List.length_cons] at this ⊢; omega
  have dj : ∀ z ∈ ys, z ∉ xs := fun z m m' => (List.nodup_append.mp o.nice.nodup).2.2 z m' z m rfl
  have at' := f.atom (u.print fp).cp (v.print fq).cp
  obtain ⟨m₁,hl⟩ := ported_of (P:=Port.of (u.print fp).cp f.first) (xs:=xs) (zs:=xs ++ ys)
    (a:=Sheet.slide a₁.length) iF (List.nodup_cons.mp u.nice.nodup).1 (fun t => Figure.site_mem u _)
    fun z m k _ h => by rw [h,List.idxOf_append_of_mem m]
  obtain ⟨m₂,hr⟩ := ported_of (P:=Port.of (a:=n) (s:=!s) (v.print fq).cp f.second) (xs:=ys) (zs:=xs ++ ys)
    (a:=fun k => l.seq.length - 1 + Sheet.slide b₁.length k) iG (List.nodup_cons.mp v.nice.nodup).1
    (fun t => Figure.site_mem v _) fun z m k _ h => by
      change l.seq.length - 1 + Sheet.slide _ k = _
      rw [h,lx,List.idxOf_append_of_notMem (dj z m)]
  have tl := ported_hit hl
  have tr := ported_hit hr
  have sq : ∀ p q, Calculate forest x (a₁ ++ a₂) y (b₁ ++ b₂) p q →
      ctx (p ++ q) = l.seq.eraseIdx a₁.length ++ r.seq.eraseIdx b₁.length := fun p q C => by
    obtain ⟨t₁,t₂,-⟩ := calculate_safe C e sl' sr'
    rw [ctx_app,t₁,t₂,← dl.seq,← dr.seq]
    simp only [ctx,List.map_append,List.map_cons]
    rw [List.eraseIdx_append_of_length_le (by simp),List.eraseIdx_append_of_length_le (by simp)]
    simp
  have H : ∃ Z, (fig (Sheet.literalCut copy l a₁.length r b₁.length)).Iso (Figure.read (xs ++ ys) Z) ∧
      Reduce f (u.print fp).cp (v.print fq).cp Z := by
    unfold Sheet.literalCut
    split_ifs with c₁ c₂ c₂
    · have ok : Allowed (Port.of (u.print fp).cp f.first) (Port.of (a:=n) (s:=!s) (v.print fq).cp f.second) :=
        fun h => tr.mp (by simpa [tl.mpr h] using c₂)
      exact ⟨_,plug_compose hl hr dl.closed at' ok,.inl ⟨ok,iso_refl _⟩⟩
    · have ok : Allowed (Port.of (a:=n) (s:=!s) (v.print fq).cp f.second) (Port.of (u.print fp).cp f.first) :=
        fun h => tl.mp (by simpa [tr.mpr h] using c₂)
      exact ⟨_,plug_compose hr hl dr.closed at'.swap ok,.inr ⟨ok,iso_refl _⟩⟩
    · have ok : Allowed (Port.of (u.print fp).cp f.first) (Port.of (a:=n) (s:=!s) (v.print fq).cp f.second) :=
        fun h => tr.mp (by simp [tl.mpr h] at c₂)
      exact ⟨_,plug_compose hl hr dl.closed at' ok,.inl ⟨ok,iso_refl _⟩⟩
    · have ok : Allowed (Port.of (a:=n) (s:=!s) (v.print fq).cp f.second) (Port.of (u.print fp).cp f.first) :=
        fun h => tl.mp (by simpa [tr.mpr h] using c₂)
      exact ⟨_,plug_compose hr hl dr.closed at'.swap ok,.inr ⟨ok,iso_refl _⟩⟩
  obtain ⟨Z,iH,red⟩ := H
  obtain ⟨c,cut,sh⟩ := (cut_shown (w:=false) fp fq sF sG).mp ⟨i,j,xs,ys,Γ,Δ,Ω,f,_,_,Z,u,v,o,iF,iG,red,iH⟩
  obtain ⟨l',m',C,rc⟩ := (cutoff_rows rp rq e).mp (tx.symm ▸ cut)
  have D := view_drawn (positions _) (rc.view (positions _))
  refine ⟨l',m',C,?_,?_,D.map (Shown.unique ⟨_,rc,D⟩ sh)⟩
  · rw [sq _ _ C]
    unfold Sheet.literalCut
    split_ifs <;> rfl
  · have pl := placed_of dl.closed (by have := seated_rows dl.drawn sl; rwa [dl.seq] at this)
    have pr := placed_of dr.closed (by have := seated_rows dr.drawn sr; rwa [dr.seq] at this)
    unfold Sheet.literalCut
    split_ifs
    · exact closed_plug pl dr.closed
    · exact closed_plug pr dl.closed
    · exact closed_plug pl dr.closed
    · exact closed_plug pr dl.closed

end PWS.LKStar.Units.Structural.Program.Check
