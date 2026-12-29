import ProofsWithoutSyntax.LKStarG12Quiet

/-!
# b4 · Opening a root and splitting a sheet

The rows of a sheet after a root was opened, after a copy was separated, and after some roots were
chosen.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Program.Check

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar (Path Token Graph)
open PWS.LKStar.Graph (Linked merge fork mem_support support_merge linked_merge linked_fork support_fork)
open PWS.LKStar.Units (Formula)
open PWS.LKStar.Units.Structural.Compound (Cell Rows Slot ctx ends Sound ends_app ends_cons ctx_app ctx_cons)
open PWS.LKStar.Units.Structural.Derivation (Figure Drawn Named inks links recs inks_app links_app recs_app
  recs_ink fork_record)

variable {p g : Sheet} {l m l₁ l₂ : Rows} {A : Figure ℕ} {x y s : Slot} {F : A.V → Token ℕ}

/-! ## Rows by position -/

/-- The row at position k. -/
def row (l : Rows) (k : ℕ) : Slot := l.getD k (.gap .bot)

lemma row_of {k : ℕ} (h : l[k]? = some x) : row l k = x := by
  rw [row,List.getD_eq_getElem?_getD,h]; rfl

lemma row_get {k : ℕ} (h : k < l.length) : l[k]? = some (row l k) := by
  rw [List.getElem?_eq_getElem h,row,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]; rfl

lemma row_all (l : Rows) : (List.range l.length).map (row l) = l := by
  apply List.ext_getElem (by simp)
  intro i a b
  rw [List.getElem_map,List.getElem_range]
  exact row_of (List.getElem?_eq_getElem b)

lemma rec_row {u : Token ℕ} {n : ℕ} {σ : Path} : recs (l.map Cell.draw) u (n,σ) ↔
    ∃ x, l[n]? = some x ∧ (u,σ) ∈ x.draw.vertices := by
  constructor
  · rintro ⟨G,m,k⟩
    obtain ⟨x,e,rfl⟩ := Option.map_eq_some_iff.mp ((List.getElem?_map ..).symm.trans m)
    exact ⟨x,e,k⟩
  · rintro ⟨x,e,k⟩
    exact ⟨_,by rw [List.getElem?_map,e]; rfl,k⟩

lemma draw_closed (x : Slot) {u v : Token ℕ} (h : x.draw.Linked u v) :
    u ∈ x.draw.support ∧ v ∈ x.draw.support := by
  cases x with
  | gap A => exact (h.elim (Multiset.notMem_zero _) (Multiset.notMem_zero _)).elim
  | hit a =>
    have c := extract_closed a.1 a.2
    rcases h with h|h
    · exact c h
    · exact (c h).symm

/-- Adjacent vertices lie over the same root. -/
lemma near_row (d : Named A (l.map Cell.draw) F) {a b : A.V} (h : A.adj a b) :
    (A.spot a).1 = (A.spot b).1 := by
  obtain ⟨G,m,k⟩ := (d.adj a b).mp h
  obtain ⟨x,w,rfl⟩ := List.mem_map.mp m
  obtain ⟨n,e⟩ := List.mem_iff_getElem?.mp w
  obtain ⟨i,j⟩ := draw_closed x k
  obtain ⟨σ,i⟩ := mem_support.mp i
  obtain ⟨τ,j⟩ := mem_support.mp j
  rw [d.spot a (n,σ) (rec_row.mpr ⟨x,e,i⟩),d.spot b (n,τ) (rec_row.mpr ⟨x,e,j⟩)]

lemma get_mid {n : ℕ} : (l₁ ++ s :: l₂)[n]? = if n < l₁.length then l₁[n]? else
    if n = l₁.length then some s else l₂[n - l₁.length - 1]? := by
  split_ifs with a b
  · exact List.getElem?_append_left a
  · subst b; simp
  · rw [List.getElem?_append_right (by omega)]
    obtain ⟨k,e⟩ : ∃ k, n - l₁.length = k + 1 := ⟨n - l₁.length - 1,by omega⟩
    rw [e]; simp

lemma get_two {n : ℕ} : (l₁ ++ x :: y :: l₂)[n]? = if n < l₁.length then l₁[n]? else
    if n = l₁.length then some x else if n = l₁.length + 1 then some y
    else l₂[n - l₁.length - 2]? := by
  split_ifs with a b c
  · exact List.getElem?_append_left a
  · subst b; simp
  · subst c; simp
  · rw [List.getElem?_append_right (by omega)]
    obtain ⟨k,e⟩ : ∃ k, n - l₁.length = k + 2 := ⟨n - l₁.length - 2,by omega⟩
    rw [e]; simp

/-! ## Opening a binary formula -/

lemma inks_split (h : ∀ u, u ∈ s.draw.support ↔ u ∈ x.draw.support ∨ u ∈ y.draw.support) (u : Token ℕ) :
    inks ((l₁ ++ s :: l₂).map Cell.draw) u ↔ inks ((l₁ ++ x :: y :: l₂).map Cell.draw) u := by
  simp only [List.map_append,List.map_cons,inks_app,Derivation.inks_cons,h]
  tauto

lemma seq_mid (d : ctx (l₁ ++ s :: l₂) = p.seq) : p.seq[l₁.length]? = some s.ty ∧
    p.seq.take l₁.length = ctx l₁ ∧ p.seq.drop l₁.length = s.ty :: ctx l₂ ∧
    p.seq.drop (l₁.length + 1) = ctx l₂ := by
  have e : l₁.length = (ctx l₁).length := by simp [ctx]
  rw [← d,ctx_app,ctx_cons]
  refine ⟨?_,?_,?_,?_⟩
  · rw [e,List.getElem?_append_right le_rfl]; simp
  · rw [e]; exact List.take_left' rfl
  · rw [e]; exact List.drop_left' rfl
  · rw [e,List.drop_append]; simp

theorem draws_open {b : Bool} (d : Draws p (l₁ ++ s :: l₂)) (e : s.draw = fork b x.draw y.draw)
    (t : s.ty = .conj x.ty y.ty ∨ s.ty = .disj x.ty y.ty) :
    Draws (p.openRoot l₁.length) (l₁ ++ x :: y :: l₂) := by
  obtain ⟨t₁,t₂,_,t₃⟩ := seq_mid d.seq
  refine ⟨?_,d.closed,?_⟩
  · change _ = (match p.seq[l₁.length]? with
      | some (.conj A B) => p.seq.take l₁.length ++ A :: B :: p.seq.drop (l₁.length+1)
      | some (.disj A B) => p.seq.take l₁.length ++ A :: B :: p.seq.drop (l₁.length+1)
      | _ => p.seq)
    rcases t with t|t <;> rw [t₁,t] <;> simp only [t₂,t₃,ctx_app,ctx_cons]
  obtain ⟨F,d⟩ := d.drawn
  have sp (a : (fig p).V) (r : ℕ × Path) (h : recs ((l₁ ++ x :: y :: l₂).map Cell.draw) (F a) r) :
      Sheet.openPlace l₁.length ((fig p).spot a) = r := by
    obtain ⟨n,σ⟩ := r
    obtain ⟨c,h,k⟩ := rec_row.mp h
    rw [get_two] at h
    split_ifs at h with h₁ h₂ h₃
    · rw [d.spot a (n,σ) (rec_row.mpr ⟨c,by rw [get_mid,if_pos h₁]; exact h,k⟩)]
      simp only [Sheet.openPlace,if_neg (Nat.ne_of_lt h₁),if_pos h₁]
    · obtain rfl := Option.some.inj h
      rw [d.spot a (n,false::σ) (rec_row.mpr ⟨s,by rw [get_mid,if_neg h₁,if_pos h₂],by
        rw [e]; exact Multiset.mem_add.mpr (.inl (Multiset.mem_map.mpr ⟨_,k,rfl⟩))⟩)]
      simp [Sheet.openPlace,h₂]
    · obtain rfl := Option.some.inj h
      rw [d.spot a (l₁.length,true::σ) (rec_row.mpr ⟨s,by rw [get_mid,if_neg (lt_irrefl _),if_pos rfl],by
        rw [e]; exact Multiset.mem_add.mpr (.inr (Multiset.mem_map.mpr ⟨_,k,rfl⟩))⟩)]
      simp [Sheet.openPlace,h₃]
    · rw [d.spot a (n-1,σ) (rec_row.mpr ⟨c,by
        rw [get_mid,if_neg (by omega),if_neg (by omega),← h]; congr 1; omega,k⟩)]
      simp only [Sheet.openPlace,if_neg (show ¬ n-1 = l₁.length by omega),
        if_neg (show ¬ n-1 < l₁.length by omega)]
      exact Prod.ext (by simp; omega) rfl
  have ink (u : Token ℕ) := inks_split (l₁:=l₁) (l₂:=l₂) (s:=s) (x:=x) (y:=y)
    (fun u => by rw [e,support_fork]; exact Multiset.mem_add) u
  refine ⟨F,d.inj,fun u => (ink u).symm.trans (d.range u),fun a c => ?_,d.same,sp⟩
  have lk (u v : Token ℕ) : links ((l₁ ++ s :: l₂).map Cell.draw) u v ↔
      links ((l₁ ++ x :: y :: l₂).map Cell.draw) u v ∨ (b = true ∧
        ((u ∈ x.draw.support ∧ v ∈ y.draw.support) ∨ (v ∈ x.draw.support ∧ u ∈ y.draw.support))) := by
    simp only [List.map_append,List.map_cons,links_app,Derivation.links_cons,e,linked_fork]
    tauto
  change (p.adj a.1 c.1 && _ == _) = true ↔ _
  rw [Bool.and_eq_true,beq_iff_eq]
  have at' {u : (fig p).V} {n : ℕ} {z : Slot} (i : (l₁ ++ x :: y :: l₂)[n]? = some z)
      (m : F u ∈ z.draw.support) : (Sheet.openPlace l₁.length (p.site u.1)).1 = n := by
    obtain ⟨σ,m⟩ := mem_support.mp m
    exact congrArg Prod.fst (sp u (n,σ) (rec_row.mpr ⟨z,i,m⟩))
  have i₁ : (l₁ ++ x :: y :: l₂)[l₁.length]? = some x := by rw [get_two]; simp
  have i₂ : (l₁ ++ x :: y :: l₂)[l₁.length+1]? = some y := by rw [get_two]; simp
  constructor
  · rintro ⟨h,k⟩
    rcases (lk _ _).mp ((d.adj a c).mp h) with h|⟨_,⟨h,h'⟩|⟨h,h'⟩⟩
    · exact h
    · rw [at' i₁ h,at' i₂ h'] at k; omega
    · rw [at' i₁ h,at' i₂ h'] at k; omega
  · intro h
    refine ⟨(d.adj a c).mpr ((lk _ _).mpr (.inl h)),?_⟩
    obtain ⟨G,m,k⟩ := h
    obtain ⟨z,w,rfl⟩ := List.mem_map.mp m
    obtain ⟨n,i⟩ := List.mem_iff_getElem?.mp w
    obtain ⟨k₁,k₂⟩ := draw_closed z k
    rw [at' i k₁,at' i k₂]

/-! ## Separating a copy -/

theorem draws_duplicate {F : (fig p).V → Token ℕ} (d : Draws p (l₁ ++ s :: l₂))
    (f : Named (fig p) ((l₁ ++ s :: l₂).map Cell.draw) F) (e : s.draw = x.draw.merge y.draw)
    (t : x.ty = s.ty ∧ y.ty = s.ty) (c : Name → Bool)
    (h : ∀ a : (fig p).V, (F a ∈ x.draw.support → c a.1 = true) ∧
      (F a ∈ y.draw.support → c a.1 = false)) :
    Draws (p.duplicate l₁.length s.ty c) (l₁ ++ x :: y :: l₂) := by
  obtain ⟨t₁,t₂,t₃,_⟩ := seq_mid d.seq
  refine ⟨?_,d.closed,F,f.inj,fun u => ?_,fun a b => ?_,f.same,?_⟩
  · change _ = p.seq.take l₁.length ++ s.ty :: p.seq.drop l₁.length
    rw [t₂,t₃,ctx_app,ctx_cons,ctx_cons,t.1,t.2]
  · refine Iff.trans (Iff.symm ?_) (f.range u)
    exact inks_split (fun u => by rw [e,support_merge]; exact Multiset.mem_add) u
  · refine (f.adj a b).trans ?_
    simp only [List.map_append,List.map_cons,links_app,Derivation.links_cons,e,linked_merge]
    tauto
  · intro a r h'
    obtain ⟨n,σ⟩ := r
    obtain ⟨z,h',k⟩ := rec_row.mp h'
    change Sheet.shift l₁.length ((fig p).spot a) (c a.1) = _
    rw [get_two] at h'
    split_ifs at h' with h₁ h₂ h₃
    · rw [f.spot a (n,σ) (rec_row.mpr ⟨z,by rw [get_mid,if_pos h₁]; exact h',k⟩)]
      simp [Sheet.shift,h₁]
    · obtain rfl := Option.some.inj h'
      rw [f.spot a (n,σ) (rec_row.mpr ⟨s,by rw [get_mid,if_neg h₁,if_pos h₂],by
        rw [e]; exact Multiset.mem_add.mpr (.inl k)⟩)]
      simp [Sheet.shift,h₂,(h a).1 (mem_support.mpr ⟨σ,k⟩)]
    · obtain rfl := Option.some.inj h'
      rw [f.spot a (l₁.length,σ) (rec_row.mpr ⟨s,by rw [get_mid,if_neg (lt_irrefl _),if_pos rfl],by
        rw [e]; exact Multiset.mem_add.mpr (.inr k)⟩)]
      simp [Sheet.shift,h₃,(h a).2 (mem_support.mpr ⟨σ,k⟩)]
    · rw [f.spot a (n-1,σ) (rec_row.mpr ⟨z,by
        rw [get_mid,if_neg (by omega),if_neg (by omega),← h']; congr 1; omega,k⟩)]
      have q₁ : ¬ n - 1 < l₁.length := by omega
      have q₂ : ¬ n - 1 = l₁.length := by omega
      simp only [Sheet.shift,q₁,q₂,decide_false,Bool.false_or,beq_iff_eq,Bool.false_and,Bool.and_eq_true,
        false_and,if_false]
      exact Prod.ext (by simp; omega) rfl

/-! ## The part over some roots -/

theorem draws_part (d : Draws p l) {I : List ℕ} (n : I.Nodup) (low : ∀ i ∈ I, i < l.length)
    (c : ∀ u ∈ p.vs, ∀ v, p.mate u = some v → p.root u ∈ I → p.root v ∈ I) :
    Draws (p.part I) (I.map (row l)) := by
  have mem {u : Name} : u ∈ (p.part I).vs ↔ u ∈ p.vs ∧ p.root u ∈ I := by
    change u ∈ p.vs.filter _ ↔ _
    rw [List.mem_filter,List.contains_iff_mem]
  refine ⟨?_,?_,?_⟩
  · change _ = I.filterMap fun k => p.seq[k]?
    rw [← d.seq]
    clear n c mem
    induction I with
    | nil => rfl
    | cons i I ih =>
      have e : (ctx l)[i]? = some (row l i).ty := by
        rw [ctx,List.getElem?_map,row_get (low i (by simp))]; rfl
      rw [List.filterMap_cons_some e,List.map_cons,ctx_cons,ih fun i m => low i (List.mem_cons_of_mem _ m)]
  · intro u m v e
    obtain ⟨m,k⟩ := mem.mp m
    obtain ⟨a,b⟩ := d.closed u m v e
    exact ⟨mem.mpr ⟨a,c u m v e k⟩,b⟩
  obtain ⟨F,d⟩ := d.drawn
  let up (a : (fig (p.part I)).V) : (fig p).V := ⟨a.1,(mem.mp a.2).1⟩
  have over (a : (fig p).V) {n : ℕ} {x : Slot} (e : l[n]? = some x) (m : F a ∈ x.draw.support) :
      p.root a.1 = n := by
    obtain ⟨σ,m⟩ := mem_support.mp m
    exact congrArg Prod.fst (d.spot a (n,σ) (rec_row.mpr ⟨x,e,m⟩))
  refine ⟨F ∘ up,fun a b h => ?_,fun u => ⟨?_,?_⟩,fun a b => ?_,fun a b => d.same (up a) (up b),?_⟩
  · exact Subtype.ext (congrArg (fun z : (fig p).V => z.1) (d.inj h))
  · rintro ⟨G,m,k⟩
    obtain ⟨x,w,rfl⟩ := List.mem_map.mp m
    obtain ⟨i,w',rfl⟩ := List.mem_map.mp w
    have e := row_get (low i w')
    obtain ⟨a,rfl⟩ := (d.range u).mp ⟨_,List.mem_map_of_mem (List.mem_of_getElem? e),k⟩
    exact ⟨⟨a.1,mem.mpr ⟨a.2,by rw [over a e k]; exact w'⟩⟩,rfl⟩
  · rintro ⟨a,rfl⟩
    obtain ⟨x,e,k⟩ := rec_row.mp (d.here (up a))
    refine ⟨x.draw,List.mem_map_of_mem (List.mem_map.mpr ⟨p.root a.1,(mem.mp a.2).2,row_of e⟩),?_⟩
    exact mem_support.mpr ⟨_,k⟩
  · refine (d.adj (up a) (up b)).trans ⟨?_,?_⟩
    · rintro ⟨G,m,k⟩
      obtain ⟨x,w,rfl⟩ := List.mem_map.mp m
      obtain ⟨n,e⟩ := List.mem_iff_getElem?.mp w
      refine ⟨x.draw,List.mem_map_of_mem (List.mem_map.mpr ⟨n,?_,row_of e⟩),k⟩
      rw [← over (up a) e (draw_closed x k).1]
      exact (mem.mp a.2).2
    · rintro ⟨G,m,k⟩
      obtain ⟨x,w,rfl⟩ := List.mem_map.mp m
      obtain ⟨i,w',rfl⟩ := List.mem_map.mp w
      exact ⟨_,List.mem_map_of_mem (List.mem_of_getElem? (row_get (low i w'))),k⟩
  · intro a r h
    obtain ⟨k,σ⟩ := r
    obtain ⟨x,h,q⟩ := rec_row.mp h
    obtain ⟨i,e,rfl⟩ := Option.map_eq_some_iff.mp ((List.getElem?_map ..).symm.trans h)
    have m := List.mem_of_getElem? e
    have s := d.spot (up a) (i,σ) (rec_row.mpr ⟨_,row_get (low i m),q⟩)
    change Sheet.move (fun k => (I.idxOf k,[])) (p.site a.1) = _
    rw [show p.site a.1 = (i,σ) from s]
    obtain ⟨w,rfl⟩ := List.getElem?_eq_some_iff.mp e
    exact Prod.ext (n.idxOf_getElem _ w) rfl

end PWS.LKStar.Units.Structural.Program.Check
