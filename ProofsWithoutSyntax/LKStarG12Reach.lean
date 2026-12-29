import ProofsWithoutSyntax.LKStarG12More

/-!
# b4 · The standard choice of a tensor

If no root of a premise can be opened, then the strategies of the program find a tensor whose two parts
are not linked. The correctness of the proof gives such a tensor, and the roots that are reached from its
left part all lie on the left.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Program.Check

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar (Path Token Graph Expansion)
open PWS.LKStar.Graph (Linked merge fork mem_support support_merge linked_merge linked_fork support_fork)
open PWS.LKStar.Units (Formula)
open PWS.LKStar.Units.Structural.Perm (Val andVal)
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open Ports (flip)
open PWS.LKStar.Units.Structural.Compound (Cell Rows Slot ctx ends live Sound ends_app ends_cons ctx_app
  ctx_cons AddCell live_app live_hit)
open PWS.LKStar.Units.Structural.Derivation (Figure Drawn Named inks links recs recs_ink inks_ends)

/-! ## Reached roots -/

section Reach

variable {e : List (ℕ × ℕ)} {s : List ℕ} {n M : ℕ}

lemma reach_keep : ∀ {x : ℕ}, x ∈ s → x ∈ reach e n s := by
  induction n generalizing s with
  | zero => exact fun h => h
  | succ n ih => exact fun h => ih (List.mem_append_left _ h)

lemma reach_all {P : ℕ → Prop} (hs : ∀ x ∈ s, P x) (he : ∀ p ∈ e, P p.1 → P p.2) : ∀ x ∈ reach e n s, P x := by
  induction n generalizing s with
  | zero => exact hs
  | succ n ih =>
    refine ih fun x m => ?_
    rcases List.mem_append.mp m with m|m
    · exact hs x m
    · obtain ⟨p,h,rfl⟩ := List.mem_map.mp m
      obtain ⟨h₁,h₂⟩ := List.mem_filter.mp h
      rw [Bool.and_eq_true] at h₂
      exact he p h₁ (hs _ (List.contains_iff_mem.mp h₂.1))

lemma reach_closed (hs : ∀ x ∈ s, x < M) (he : ∀ p ∈ e, p.2 < M) (f : M ≤ n + s.toFinset.card) :
    ∀ p ∈ e, p.1 ∈ reach e n s → p.2 ∈ reach e n s := by
  induction n generalizing s with
  | zero =>
    intro p m _
    have sub : s.toFinset ⊆ Finset.range M := fun x h => Finset.mem_range.mpr (hs x (List.mem_toFinset.mp h))
    have := Finset.eq_of_subset_of_card_le sub (by rw [Finset.card_range]; omega)
    exact List.mem_toFinset.mp (this ▸ Finset.mem_range.mpr (he p m))
  | succ n ih =>
    by_cases c : ∀ p ∈ e, p.1 ∈ s → p.2 ∈ s
    · intro p m h
      have h := reach_all (P:=(· ∈ s)) (fun _ h => h) c _ h
      exact reach_keep (c p m h)
    · push_neg at c
      obtain ⟨p,m,h₁,h₂⟩ := c
      refine ih (fun x m => ?_) ?_
      · rcases List.mem_append.mp m with m|m
        · exact hs x m
        · obtain ⟨p,h,rfl⟩ := List.mem_map.mp m
          exact he p (List.mem_filter.mp h).1
      · have new : p.2 ∈ (e.filter fun p => s.contains p.1 && !s.contains p.2).map Prod.snd :=
          List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨m,by simp [h₁,h₂]⟩,rfl⟩
        have lt : s.toFinset.card <
            (s ++ (e.filter fun p => s.contains p.1 && !s.contains p.2).map Prod.snd).toFinset.card := by
          refine Finset.card_lt_card ⟨fun x h => ?_,fun h => ?_⟩
          · exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp h))
          · exact h₂ (List.mem_toFinset.mp (h (List.mem_toFinset.mpr (List.mem_append_right _ new))))
        omega

end Reach

/-! ## Single copies -/

variable {p : Sheet} {l : Rows} {F : (fig p).V → Token ℕ} {name : ℕ → Option ℕ} {z n : ℕ} {ι : Type}

/-- Copies over one literal or over ⊤ can be separated. -/
lemma pieces_of {A : Formula} (c : Contractible A) (as : Tree ℕ A → Expansion ℕ) (back : Expansion ℕ → Tree ℕ A)
    (ab : ∀ t, back (as t) = t) (plus : ∀ E R, back (Expansion.plus E R) = contract c (back E) (back R))
    (one : ∀ i, Literal (⟨A,back (Expansion.one i)⟩ : Val ℕ)) (n : ℕ) :
    ∀ (E : Expansion ℕ) (m : List (Val ℕ)), Multiset.card E.terms = n → Raw name (⟨A,back E⟩ :: m) →
      ∃ k, Raw name (k ++ m) ∧ (∀ w ∈ k, Literal w) ∧ bag k = Perm.Val.toks (ι:=ℕ) ⟨A,back E⟩ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro E m hn r
    obtain ⟨i,hi⟩ := Multiset.exists_mem_of_ne_zero E.2
    by_cases o : E.terms = {i}
    · obtain rfl : E = Expansion.one i := by
        obtain ⟨T,_⟩ := E
        change T = _ at o
        subst o; rfl
      exact ⟨[⟨A,back (Expansion.one i)⟩],r,by simpa using one i,by simp⟩
    · obtain ⟨R,rfl⟩ := cut_terms E hi o
      rw [plus] at r
      have r' := (Raw.unCtr r).perm (.swap ..)
      have lt : Multiset.card R.terms < n := by
        rw [← hn]
        change _ < Multiset.card ({i} + R.terms)
        simp
      obtain ⟨k,h₁,h₂,h₃⟩ := ih _ lt R _ rfl r'
      refine ⟨k ++ [⟨A,back (Expansion.one i)⟩],by simpa using h₁,?_,?_⟩
      · intro w m
        rcases List.mem_append.mp m with m|m
        · exact h₂ w m
        · rw [List.mem_singleton.mp m]; exact one i
      · rw [bag_append,h₃,plus,toks_ctr,bag_cons,bag_nil,add_zero,add_comm]
        rfl

lemma pieces (v : Val ℕ) (h : (∃ a s, v.1 = .lit a s) ∨ v.1 = .top) (m : List (Val ℕ))
    (r : Raw name (v :: m)) : ∃ k, Raw name (k ++ m) ∧ (∀ w ∈ k, Literal w) ∧ bag k = v.toks := by
  obtain ⟨A,t⟩ := v
  rcases h with ⟨a,s,h⟩|h <;> change A = _ at h <;> subst h
  · exact pieces_of .atom id id (fun _ => rfl) (fun _ _ => rfl) (fun i => .inl ⟨a,s,i,rfl⟩) _ t m rfl r
  · exact pieces_of (.truth rfl) id id (fun _ => rfl) (fun _ _ => rfl) (fun i => .inr ⟨i,rfl⟩) _ t m rfl r

lemma not_tensor {v : Val ℕ} (h : Literal v) : ¬ Tensor v := by
  rintro ⟨a,b,e⟩
  rcases h with ⟨n,s,i,rfl⟩|⟨i,rfl⟩ <;> cases congrArg Sigma.fst e

/-- The rows of a premise in which nothing can be opened, with separated copies. -/
lemma frontier_of (l m : List (Val ℕ)) (h : ∀ v ∈ l, Tensor v ∨ (∃ a s, v.1 = .lit a s) ∨ v.1 = .top)
    (r : Raw name (l ++ m)) : ∃ k, Raw name (k ++ m) ∧ Frontier k ∧ (∀ v, Tensor v → (v ∈ k ↔ v ∈ l)) ∧
      bag k = bag l := by
  induction l generalizing m with
  | nil => exact ⟨[],r,fun _ m => (List.not_mem_nil m).elim,fun _ _ => Iff.rfl,rfl⟩
  | cons v l ih =>
    obtain ⟨hv,hl⟩ := List.forall_mem_cons.mp h
    obtain ⟨k,h₁,h₂,h₃,h₄⟩ := ih (v :: m) hl (r.perm List.perm_middle.symm)
    have r₁ : Raw name (v :: (k ++ m)) := h₁.perm List.perm_middle
    rcases hv with hv|hv
    · refine ⟨v :: k,r₁,List.forall_mem_cons.mpr ⟨.inr hv,h₂⟩,fun w t => ?_,by rw [bag_cons,bag_cons,h₄]⟩
      rw [List.mem_cons,List.mem_cons,h₃ w t]
    · obtain ⟨c,g₁,g₂,g₃⟩ := pieces v hv _ r₁
      refine ⟨c ++ k,by simpa using g₁,fun w m => ?_,fun w t => ?_,by rw [bag_append,g₃,h₄,bag_cons]⟩
      · exact (List.mem_append.mp m).elim (fun m => .inl (g₂ w m)) (h₂ w)
      · rw [List.mem_append,List.mem_cons,h₃ w t]
        refine ⟨fun o => .inr (o.resolve_left fun m => not_tensor (g₂ w m) t),fun o => .inr (o.resolve_left ?_)⟩
        rintro rfl
        obtain ⟨a,b,e⟩ := t
        have e := congrArg Sigma.fst e
        rcases hv with ⟨n,s,q⟩|q <;> rw [q] at e <;> cases e

/-! ## Rows without an opening -/

lemma closed_root (op : p.opening = none) {A : Formula} (e : p.seq[z]? = some A) : p.openAt z = none := by
  have := List.findSome?_eq_none_iff.mp op z (List.mem_range.mpr (List.getElem?_eq_some_iff.mp e).1)
  simpa using this

lemma no_disj (op : p.opening = none) {A B : Formula} (e : p.seq[z]? = some (.disj A B)) : False := by
  have := closed_root op e
  rw [Sheet.openAt,e] at this
  cases this

/-- Two vertices with mates over one literal are equal. -/
lemma one_literal (op : p.opening = none) {a : ℕ} {s : Bool} (e : p.seq[z]? = some (.lit a s)) {u v : Name}
    (hu : u ∈ p.vs) (hv : v ∈ p.vs) (ru : p.root u = z) (rv : p.root v = z) (mu : (p.mate u).isSome)
    (mv : (p.mate v).isSome) : u = v := by
  have o := closed_root op e
  rw [Sheet.openAt,e] at o
  have o : p.separate z (.lit a s) = none := o
  unfold Sheet.separate at o
  split at o
  · rename_i hn
    exact absurd (by simpa using ru) (List.find?_eq_none.mp hn u hu)
  · rename_i w hw
    split_ifs at o with g
    have key {t : Name} (ht : t ∈ p.vs) (rt : p.root t = z) (mt : (p.mate t).isSome) : t = w := by
      have := List.all_eq_true.mp g t ht
      rw [rt] at this
      have nn : (p.mate t).isNone = false := by
        rw [Option.isNone_eq_false_iff]; exact mt
      simpa [Sheet.together,nn] using this
    rw [key hu ru mu,key hv rv mv]

lemma mem_live {l : Rows} {v : Val ℕ} : v ∈ live l ↔ Cell.hit v ∈ l := by
  constructor
  · intro m
    obtain ⟨x,o,e⟩ := List.mem_filterMap.mp m
    cases x with
    | gap => cases e
    | hit w => obtain rfl := Option.some.inj e; exact o
  · exact fun m => List.mem_filterMap.mpr ⟨_,m,rfl⟩

/-- What lies over a root if nothing can be opened. -/
lemma kinds (d : Draws p l) (so : Sound l) (op : p.opening = none) :
    ∀ v ∈ live l, Tensor v ∨ (∃ a s, v.1 = .lit a s) ∨ v.1 = .top := by
  intro v m
  have m := mem_live.mp m
  obtain ⟨z,e⟩ := List.mem_iff_getElem?.mp m
  have t : p.seq[z]? = some v.1 := by rw [← d.seq,ctx,List.getElem?_map,e]; rfl
  obtain ⟨A,E⟩ := v
  change p.seq[z]? = some A at t
  cases A with
  | lit a s => exact .inr (.inl ⟨a,s,rfl⟩)
  | top => exact .inr (.inr rfl)
  | bot => cases E
  | disj => exact (no_disj op t).elim
  | conj A B =>
    obtain ⟨x,y,e',_⟩ := one_copy d so op t ((hit_row d e).mpr fun h => by cases h)
    rw [e] at e'
    exact .inl ⟨x,y,Cell.hit.inj (Option.some.inj e')⟩

lemma open_other {u v : Name} {k : ℕ} (hu : (p.openRoot z).root u = k) (hv : (p.openRoot z).root v = k)
    (h : k ≠ z) (h' : k ≠ z+1) :
    p.root u = p.root v ∧ p.root u ≠ z ∧ k = if p.root u < z then p.root u else p.root u + 1 := by
  have key (P : Place) (e : (Sheet.openPlace z P).1 = k) : P.1 ≠ z ∧ k = if P.1 < z then P.1 else P.1 + 1 := by
    unfold Sheet.openPlace at e
    split_ifs at e with c₁ c₂
    · split at e
      · exact (h e.symm).elim
      · rename_i b _ _
        cases b
        · exact (h (by simpa using e.symm)).elim
        · exact (h' (by simpa using e.symm)).elim
    · exact ⟨c₁,by rw [if_pos c₂]; exact e.symm⟩
    · exact ⟨c₁,by rw [if_neg c₂]; exact e.symm⟩
  obtain ⟨a₁,a₂⟩ := key (p.site u) hu
  obtain ⟨b₁,b₂⟩ := key (p.site v) hv
  refine ⟨?_,a₁,a₂⟩
  change (p.site u).1 = (p.site v).1
  split_ifs at a₂ b₂ <;> omega

/-- Some tensor can be split: its right part is not reached from its left part. -/
theorem split_root (d : Draws p l) (so : Sound l) (op : p.opening = none)
    (h : ∃ z A B, p.seq[z]? = some (.conj A B) ∧ p.hit z = true) :
    ∃ z A B, p.seq[z]? = some (.conj A B) ∧ p.hit z = true ∧
      ∀ n, z+1 ∉ reach (p.openRoot z).links n [z] := by
  obtain ⟨name,raw⟩ := so.raw
  obtain ⟨k,h₁,h₂,h₃,h₄⟩ := frontier_of (live l) [] (kinds d so op) (by simpa using raw)
  rw [List.append_nil] at h₁
  have ne : (tensors k).Nonempty := by
    obtain ⟨z,A,B,e,o⟩ := h
    obtain ⟨x,y,e',_⟩ := one_copy d so op e o
    have m : andVal x y ∈ live l := mem_live.mpr (List.mem_of_getElem? e')
    exact ⟨andVal x y,(h₃ _ ⟨x,y,rfl⟩).mpr m,x,y,rfl⟩
  obtain ⟨a,b,r,s,pm,ra,rb⟩ := split_tensor h₁ h₂ ne
  have mem : andVal a b ∈ live l := (h₃ _ ⟨a,b,rfl⟩).mp (pm.mem_iff.mpr (by simp))
  obtain ⟨z,e⟩ := List.mem_iff_getElem?.mp (mem_live.mp mem)
  have ez : p.seq[z]? = some (.conj a.1 b.1) := by rw [← d.seq,ctx,List.getElem?_map,e]; rfl
  refine ⟨z,a.1,b.1,ez,(hit_row d e).mpr fun h => by (cases h),fun n mz => ?_⟩
  obtain ⟨l₁,l₂,rfl,rfl⟩ := split_at e
  have dq : Draws (p.openRoot l₁.length) (l₁ ++ .hit a :: .hit b :: l₂) :=
    draws_open (b:=true) d (one_and (a.2,b.2)) (.inl rfl)
  have nk : (a.toks + bag r + (b.toks + bag s)).Nodup := by
    have := h₁.distinct
    rw [bag_perm pm,bag_cons,bag_append,toks_and] at this
    have e : a.toks + b.toks + (bag r + bag s) = a.toks + bag r + (b.toks + bag s) := by ac_rfl
    rwa [e] at this
  have apart {t : Token ℕ} (h : t ∈ bag (a :: r)) (h' : t ∈ bag (b :: s)) : False := disj_add nk h h'
  obtain ⟨F,f⟩ := dq.drawn
  have pl : Placed p := placed_of d.closed (by have := seated_rows d.drawn so; rwa [d.seq] at this)
  -- the token of a mate
  have mate {u v : (fig (p.openRoot l₁.length)).V} (m : p.mate u.1 = some v.1) : F v = flip (F u) := by
    have e₁ : (F u).1 = (F v).1 := (f.same u v).mp (.inr m)
    have ne : F u ≠ F v := fun h => pl.other u.1 u.2 v.1 m (congrArg Subtype.val (f.inj h)).symm
    refine Prod.ext e₁.symm ?_
    change (F v).2 = !(F u).2
    have : (F u).2 ≠ (F v).2 := fun h => ne (Prod.ext e₁ h)
    generalize (F u).2 = s at this
    generalize (F v).2 = t at this
    cases s <;> cases t <;> simp at this ⊢
  have all (u : (fig (p.openRoot l₁.length)).V) : F u ∈ bag (live (l₁ ++ .hit (andVal a b) :: l₂)) := by
    have := inks_ends.mp ((f.range (F u)).mpr ⟨u,rfl⟩)
    change F u ∈ bag _ at this
    rw [live_app,live_hit,live_hit,bag_append,bag_cons,bag_cons] at this
    rw [live_app,live_hit,bag_append,bag_cons,toks_and]
    simp only [Multiset.mem_add] at this ⊢
    tauto
  have nn {u v : (fig (p.openRoot l₁.length)).V} (m : p.mate u.1 = some v.1) : (name (F u).1).isSome := by
    by_contra h
    have h : name (F u).1 = none := by simpa using h
    have low {t : Token ℕ} (i : t ∈ bag (live (l₁ ++ .hit (andVal a b) :: l₂))) (h : name t.1 = none) : t.2 = false := by
      obtain ⟨w,mw,i⟩ := bag_mem.mp i
      have nw := Compound.sound_named raw (mem_live.mp mw)
      rcases Compound.named_ink nw i with o|o
      · exact absurd h (Compound.named_lit nw o)
      · exact o.2
    have h₁ := low (all u) h
    have h₂ := low (all v) (by rw [mate m]; exact h)
    rw [mate m] at h₂
    change (!(F u).2) = false at h₂
    rw [h₁] at h₂; cases h₂
  -- the rows that are reached lie on the left
  let R : ℕ → Prop := fun k => k = l₁.length ∨ ∃ u : (fig (p.openRoot l₁.length)).V, (p.mate u.1).isSome ∧
    (p.openRoot l₁.length).root u.1 = k ∧ F u ∈ bag (a :: r)
  have left {u : (fig (p.openRoot l₁.length)).V} (h : (p.openRoot l₁.length).root u.1 = l₁.length) : F u ∈ a.toks :=
    over_root (x:=.hit a) f u (by change _[(p.openRoot l₁.length).root u.1]? = _; rw [h]; simp)
  have right {u : (fig (p.openRoot l₁.length)).V} (h : (p.openRoot l₁.length).root u.1 = l₁.length+1) : F u ∈ b.toks :=
    over_root (x:=.hit b) f u (by change _[(p.openRoot l₁.length).root u.1]? = _; rw [h]; simp)
  have last : R (l₁.length + 1) := by
    refine reach_all (P:=R) (fun x m => .inl (List.mem_singleton.mp m)) (fun e m => ?_) _ mz
    obtain ⟨u,hu,m⟩ := List.mem_filterMap.mp m
    obtain ⟨v,mv,rfl⟩ := Option.map_eq_some_iff.mp m
    intro hR
    have hv := (d.closed u hu v mv).1
    have mv' : p.mate v = some u := (pl.back u hu v mv).2
    suffices k : F ⟨u,hu⟩ ∈ bag (a :: r) from
      .inr ⟨⟨v,hv⟩,by change (p.mate v).isSome; rw [mv']; rfl,rfl,by
        rw [mate (u:=⟨u,hu⟩) (v:=⟨v,hv⟩) mv]; exact ra.paired _ k (nn (u:=⟨u,hu⟩) (v:=⟨v,hv⟩) mv)⟩
    rcases hR with h|⟨u',mu',ru',k⟩
    · exact Multiset.mem_add.mpr (.inl (left (u:=⟨u,hu⟩) h))
    change _ = (p.openRoot l₁.length).root u at ru'
    by_cases c : (p.openRoot l₁.length).root u = l₁.length
    · exact Multiset.mem_add.mpr (.inl (left (u:=⟨u,hu⟩) c))
    by_cases c' : (p.openRoot l₁.length).root u = l₁.length + 1
    · exact (apart k (Multiset.mem_add.mpr (.inl (right (ru'.trans c'))))).elim
    obtain ⟨same,other,idx⟩ := open_other (p:=p) (u:=u) (v:=u'.1) rfl ru' c c'
    obtain ⟨x,ex,ix⟩ := rec_row.mp (f.here ⟨u,hu⟩)
    have ix := mem_support.mpr ⟨_,ix⟩
    have ix' : F u' ∈ x.draw.support := over_root f u' (by rw [ru']; exact ex)
    cases x with
    | gap => exact (Multiset.notMem_zero _ ix).elim
    | hit w =>
    have ew : (l₁ ++ Cell.hit (andVal a b) :: l₂)[p.root u]? = some (.hit w) := by
      change (l₁ ++ Cell.hit a :: Cell.hit b :: l₂)[(p.openRoot l₁.length).root u]? = _ at ex
      rw [idx,get_two] at ex
      rw [get_mid]
      by_cases lo : p.root u < l₁.length
      · rw [if_pos lo,if_pos lo] at ex
        rwa [if_pos lo]
      · rw [if_neg lo,if_neg (by omega),if_neg (by omega),if_neg (by omega)] at ex
        rw [if_neg lo,if_neg other,← ex]
        congr 1; omega
    have mw : w ∈ live (l₁ ++ .hit (andVal a b) :: l₂) := mem_live.mpr (List.mem_of_getElem? ew)
    have tw : p.seq[p.root u]? = some w.1 := by rw [← d.seq,ctx,List.getElem?_map,ew]; rfl
    rcases kinds d so op w mw with t|⟨n,s',t⟩|t
    · rcases List.mem_cons.mp (pm.mem_iff.mp ((h₃ w t).mpr mw)) with rfl|o
      · have ix : F ⟨u,hu⟩ ∈ (andVal a b).toks := ix
        rw [toks_and,Multiset.mem_add] at ix
        rcases ix with ix|ix
        · exact (c (root_of (x:=.hit a) f (n:=l₁.length) (by simp) ix)).elim
        · exact (c' (root_of (x:=.hit b) f (n:=l₁.length+1) (by simp) ix)).elim
      · rcases List.mem_append.mp o with o|o
        · exact Multiset.mem_add.mpr (.inr (bag_mem.mpr ⟨w,o,ix⟩))
        · exact (apart k (Multiset.mem_add.mpr (.inr (bag_mem.mpr ⟨w,o,ix'⟩)))).elim
    · have : u = u'.1 := one_literal op (tw.trans (congrArg some t)) hu u'.2 rfl same.symm
        (by have o : p.mate u = some v := mv; rw [o]; rfl) mu'
      have : (⟨u,hu⟩ : (fig (p.openRoot l₁.length)).V) = u' := Subtype.ext this
      rw [this]; exact k
    · exfalso
      have nw := Compound.sound_named raw (mem_live.mp mw)
      have nm := nn (u:=⟨u,hu⟩) (v:=⟨v,hv⟩) mv
      rcases Compound.named_ink nw ix with o|o
      · obtain ⟨A,E⟩ := w
        change A = _ at t
        subst t
        cases o
      · rw [o.1] at nm; cases nm
  rcases last with h|⟨u,_,ru,k⟩
  · omega
  · exact apart k (Multiset.mem_add.mpr (.inl (right ru)))

lemma open_low (P : Place) : (Sheet.openPlace z P).1 ≤ P.1 + 1 := by
  unfold Sheet.openPlace
  split_ifs with c₁ c₂
  · rw [c₁]
    split
    · exact Nat.le_succ z
    · rename_i b _ _
      cases b
      · exact Nat.le_succ z
      · exact le_refl _
  · change P.1 ≤ _; omega
  · exact le_refl _

/-- The standard strategies always find a tensor, and the program can split it. -/
theorem first_split (d : Draws p l) (so : Sound l) (op : p.opening = none)
    (h : ∃ z A B, p.seq[z]? = some (.conj A B) ∧ p.hit z = true) :
    ∃ z a, first p = some (.tensor z a) ∧ splits p z a = true := by
  obtain ⟨z₀,A₀,B₀,e₀,o₀,no⟩ := split_root d so op h
  have pl : Placed p := placed_of d.closed (by have := seated_rows d.drawn so; rwa [d.seq] at this)
  have len : l.length = p.seq.length := by rw [← d.seq]; simp [ctx]
  cases hf : first p with
  | none =>
    exfalso
    have := List.findSome?_eq_none_iff.mp hf z₀ (List.mem_range.mpr (List.getElem?_eq_some_iff.mp e₀).1)
    rw [e₀] at this
    simp only [o₀,Bool.true_and] at this
    split_ifs at this with c
    exact c (by simpa using no _)
  | some c =>
    obtain ⟨z,mz,hz⟩ := List.exists_of_findSome?_eq_some hf
    split at hz
    · rename_i A B e
      simp only [] at hz
      split_ifs at hz with c'
      rw [Bool.and_eq_true] at c'
      obtain rfl := Option.some.inj hz
      refine ⟨_,_,rfl,?_⟩
      have keep : z ∈ reach (p.openRoot z).links (p.seq.length+1) [z] := reach_keep (List.mem_singleton.mpr rfl)
      have low (u : Name) (m : u ∈ p.vs) : (p.openRoot z).root u < p.seq.length + 1 := by
        have h₁ := d.low m
        have h₂ := open_low (z:=z) (p.site u)
        change (p.site u).1 < _ at h₁
        change (Sheet.openPlace z (p.site u)).1 < _
        omega
      have cl := reach_closed (e:=(p.openRoot z).links) (s:=[z]) (n:=p.seq.length+1) (M:=p.seq.length+1)
        (fun x m => by
          rw [List.mem_singleton.mp m]
          have := List.mem_range.mp mz; omega)
        (fun q m => by
          obtain ⟨u,hu,m⟩ := List.mem_filterMap.mp m
          obtain ⟨v,mv,rfl⟩ := Option.map_eq_some_iff.mp m
          exact low v (d.closed u hu v mv).1) (by omega)
      have clo : (p.openRoot z).closed (reach (p.openRoot z).links (p.seq.length+1) [z]) = true := by
        refine List.all_eq_true.mpr fun q m => ?_
        have m' : (q.2,q.1) ∈ (p.openRoot z).links := by
          obtain ⟨u,hu,m⟩ := List.mem_filterMap.mp m
          obtain ⟨v,mv,rfl⟩ := Option.map_eq_some_iff.mp m
          obtain ⟨hv,mv'⟩ := pl.back u hu v mv
          have mv' : (p.openRoot z).mate v = some u := mv'
          exact List.mem_filterMap.mpr ⟨v,hv,by rw [mv']; rfl⟩
        rw [beq_iff_eq,Bool.eq_iff_iff,List.contains_iff_mem,List.contains_iff_mem]
        exact ⟨cl q m,cl _ m'⟩
      unfold splits
      rw [e]
      simp only [Bool.and_eq_true,Bool.true_and]
      exact ⟨⟨⟨c'.1,List.contains_iff_mem.mpr keep⟩,c'.2⟩,clo⟩
    · cases hz

end PWS.LKStar.Units.Structural.Program.Check
