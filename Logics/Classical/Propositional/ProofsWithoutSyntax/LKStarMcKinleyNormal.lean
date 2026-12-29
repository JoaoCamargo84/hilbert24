import ProofsWithoutSyntax.LKStarMcKinleyStrategy

/-!
# McKinley's Lemma 60 and Theorem 61

Every step of the strategy lowers the measure of the cuts of maximal rank in the region
and does not increase the number of cuts outside. If the region contains a cut,
some step is possible.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.McKinley

open PWS.LKStar.Formula PWS.LKStar.Image PWS.LKStar.Graph
open PWS.LKStar.Compound (Row ctx)
open Perm (Val andVal)

variable {R S R' : Set ℕ} {N M : State ℕ} {cs : List (Cut ℕ)} {r : Row ℕ} {k : ℕ}

/-! ## The other cuts -/

lemma cut_tens {d : Cut ℕ} (m : d ∈ cs) : Tens (State.vals ⟨cs,r⟩) (d.left.toks,d.right.toks) :=
  ⟨_,List.mem_append_left _ (List.mem_map_of_mem m),arms_and.mpr (.inl rfl)⟩

lemma fair_self (cs : List (Cut ℕ)) : ∀ d ∈ cs, Fair R R k (fun d => [d]) d := fun d _ =>
  ⟨fun e m => by rw [List.mem_singleton.mp m],fun e m => by rw [List.mem_singleton.mp m],
    fun _ => le_rfl,fun _ _ e m => by rw [List.mem_singleton.mp m]⟩

lemma put_width {x : ℕ} {T : Expansion ℕ} {v : Val ℕ} (h : isPos v.1 = true) :
    width (subV (put x true T) v) = width v := by
  refine width_sub v fun a s e y => ?_
  rw [e] at h
  obtain rfl : s = true := h
  have : ((y,true) : Token ℕ) ≠ (x,!true) := by simp
  exact congrArg (fun e : Expansion ℕ => e.terms.card) (ite_eq_right this)

lemma fair_put {x : ℕ} {T : Expansion ℕ} (ix : x ∈ R) (iT : ∀ y ∈ T.terms, y ∈ R)
    (fit : ∀ c ∈ cs, c.Fits) :
    ∀ d ∈ cs, Fair R R k (fun d => [d.map (subV (put x true T))]) d := by
  intro d md
  have ty : ∀ v : Val ℕ, (subV (put x true T) v).1 = v.1 := fun _ => rfl
  refine ⟨fun e m => ?_,fun e m => ?_,fun _ => le_rfl,fun _ _ e m => ?_⟩ <;>
    obtain rfl := List.mem_singleton.mp m
  · have e : (d.map (subV (put x true T))).val.toks = spread (put x true T) d.val.toks := by
      simp only [Cut.val,Cut.map,toks_and,toks_sub,spread_add]
    rw [e]
    constructor
    · intro h u m
      by_cases q : u = (x,!true)
      · rw [q]; exact ix
      · exact h u (mem_put.mpr (.inl ⟨m,q⟩))
    · intro h u m
      rcases mem_put.mp m with m|⟨-,-,m⟩
      · exact h u m.1
      · exact iT _ m
  · exact Cut.rank_map ty
  · rw [Cut.pos_map ty,put_width (fit d md).isPos]

/-- The copies of a cut under a contraction, with new numbers. -/
def copies (S : Set ℕ) (d : Cut ℕ) : List (Cut ℕ) := (d.dup S).map (Cut.map (subV number))

lemma toks_map_number (e : Cut (ℕ × Bool)) :
    (e.map (subV number)).val.toks = spread number e.val.toks := by
  simp only [Cut.val,Cut.map,toks_and,toks_sub,spread_add]

lemma width_number (v : Val (ℕ × Bool)) : width (subV number v) = width v :=
  width_sub v fun _ _ _ _ => Multiset.card_singleton _

lemma width_copy (b : Bool) (v : Val ℕ) : width (subV (copy b) v) = width v :=
  width_sub v fun _ _ _ _ => Multiset.card_singleton _

lemma fair_copies (SR : S ⊆ R)
    (free : ∀ d ∈ cs, Within R d.val.toks → d.rank = k → ∀ u ∈ d.pos.toks, u.1 ∉ S) :
    ∀ d ∈ cs, Fair R (half R) k (copies S) d := by
  intro d md
  have ty : ∀ v : Val (ℕ × Bool), (subV number v).1 = v.1 := fun _ => rfl
  have ty₁ (b) : ∀ v : Val ℕ, (subV (copy b) v).1 = v.1 := fun _ => rfl
  have ty₂ : ∀ v : Val ℕ, (dupV S v).1 = v.1 := fun _ => rfl
  have single (h : ¬ Within S d.val.toks) : copies S d = [(d.map (dupV S)).map (subV number)] := by
    unfold copies Cut.dup
    rw [ite_eq_right h]; rfl
  have avoid (w : Within R d.val.toks) (e : d.rank = k) : ¬ Within S d.val.toks := by
    intro h
    obtain ⟨u,hu⟩ := supp_nonempty d.pos.2
    exact free d md w e u hu (h u (by rw [← Cut.sides_toks]; exact Multiset.mem_add.mpr (.inl hu)))
  refine ⟨?_,?_,?_,?_⟩
  · intro e m
    obtain ⟨e,m₁,rfl⟩ := List.mem_map.mp m
    rw [toks_map_number,half_number]
    unfold Cut.dup at m₁
    split_ifs at m₁ with h
    · have in_ : Within R d.val.toks := fun u m => SR (h u m)
      refine iff_of_true (fun u m => ?_) in_
      obtain ⟨b,rfl⟩ : ∃ b, e = d.map (subV (copy b)) := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at m₁
        rcases m₁ with rfl|rfl
        · exact ⟨_,rfl⟩
        · exact ⟨_,rfl⟩
      have t : (d.map (subV (copy b))).val.toks = spread (copy b) d.val.toks := by
        simp only [Cut.val,Cut.map,toks_and,toks_sub,spread_add]
      rw [t] at m
      obtain ⟨⟨y,b'⟩,s⟩ := u
      exact in_ (y,s) (mem_copy.mp m).1
    · obtain rfl := List.mem_singleton.mp m₁
      have t : (d.map (dupV S)).val.toks = spread (twice S) d.val.toks := by
        simp only [Cut.val,Cut.map,toks_and,toks_dup,spread_add]
      rw [t]
      constructor
      · intro q u m
        exact q ((u.1,false),u.2) (mem_twice.mpr ⟨m,.inr rfl⟩)
      · rintro q ⟨⟨y,b⟩,s⟩ m
        exact q (y,s) (mem_twice.mp m).1
  · intro e m
    obtain ⟨e,m₁,rfl⟩ := List.mem_map.mp m
    rw [Cut.rank_map ty]
    unfold Cut.dup at m₁
    split_ifs at m₁
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at m₁
      rcases m₁ with rfl|rfl <;> exact Cut.rank_map (ty₁ _)
    · obtain rfl := List.mem_singleton.mp m₁
      exact Cut.rank_map ty₂
  · intro h
    rw [single ?_]
    · exact le_rfl
    · by_cases w : Within R d.val.toks
      · exact avoid w (h.resolve_left fun q => q w)
      · exact fun q => w fun u m => SR (q u m)
  · intro w e x m
    rw [single (avoid w e)] at m
    obtain rfl := List.mem_singleton.mp m
    rw [Cut.pos_map ty,Cut.pos_map ty₂,width_number,width_dup _ (free d md w e)]

lemma fair_prune (V : Subnet R (State.vals ⟨cs,r⟩))
    (n : ∀ P, Tens (State.vals ⟨cs,r⟩) P → Clean S P) :
    ∀ d ∈ cs, Fair R R k (fun d => (d.prune S).toList) d := by
  intro d md
  have up {P} (h : Arms d.val.1 d.val.2 P) : Tens (State.vals ⟨cs,r⟩) P :=
    ⟨_,List.mem_append_left _ (List.mem_map_of_mem md),h⟩
  have key {e : Cut ℕ} (m : e ∈ (d.prune S).toList) : d.prune S = some e := by simpa using m
  refine ⟨fun e m => ?_,fun e m => ?_,fun _ => ?_,fun _ _ e m => width_prune (Cut.pos_prune (key m))⟩
  · obtain ⟨p,q⟩ := Cut.prune_eq (key m)
    have tl := toks_pruneV (fun P h => n P (up (arms_and.mpr (.inr (.inl h))))) p
    have tr := toks_pruneV (fun P h => n P (up (arms_and.mpr (.inr (.inr h))))) q
    rw [Cut.val,Cut.val,toks_and,toks_and,tl,tr]
    constructor
    · intro h
      obtain ⟨u,hu⟩ := supp_nonempty e.left.2
      obtain ⟨v,hv⟩ := supp_nonempty e.right.2
      rw [← toks_supp,tl] at hu
      rw [← toks_supp,tr] at hv
      exact V.both (cut_tens md) (Multiset.mem_filter.mp hu).1 (Multiset.mem_filter.mp hv).1
        (h u (Multiset.mem_add.mpr (.inl hu))) (h v (Multiset.mem_add.mpr (.inr hv)))
    · intro h u m
      exact h u (Multiset.mem_of_le (add_le_add (Multiset.filter_le _ _) (Multiset.filter_le _ _)) m)
  · exact congrArg Image.rank (pruneV_type _ _ (Cut.prune_eq (key m)).1)
  · cases d.prune S <;> simp

lemma filterMap_flat {α β : Type} (f : α → Option β) (l : List α) :
    l.filterMap f = l.flatMap fun a => (f a).toList := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons,← ih]
    cases h : f a with
    | none => rw [List.filterMap_cons_none h]; rfl
    | some b => rw [List.filterMap_cons_some h]; rfl

/-! ## The measure -/

/-- What is known after a step: no larger rank, a smaller measure, no more cuts outside. -/
structure Less (R : Set ℕ) (k : ℕ) (cs : List (Cut ℕ)) (R' : Set ℕ) (ds : List (Cut ℕ)) : Prop where
  bound : ∀ c ∈ ds, Within R' c.val.toks → c.rank ≤ k
  value : value R' k ds < value R k cs
  outer : outer R' ds ≤ outer R cs

lemma less_of {Z : Cut ℕ} {hs : List (Cut ℕ)} {g : Cut ℕ → List (Cut ℕ)}
    (i : Within R Z.val.toks) (t : Top R Z cs)
    (b : ∀ c ∈ Z :: cs, Within R c.val.toks → c.rank ≤ k)
    (e : ∃ c ∈ Z :: cs, Within R c.val.toks ∧ c.rank = k)
    (F : ∀ d ∈ cs, Fair R R' Z.rank g d) (hin : ∀ h ∈ hs, Within R' h.val.toks)
    (hr : ∀ h ∈ hs, h.rank ≤ Z.rank) (hv : value R' Z.rank hs < Z.load Z.rank) :
    Less R k (Z :: cs) R' (hs ++ cs.flatMap g) := by
  obtain rfl : Z.rank = k := by
    refine le_antisymm (b Z (by simp) i) ?_
    obtain ⟨c,m,w,rfl⟩ := e
    rcases List.mem_cons.mp m with rfl|m
    · exact le_rfl
    · exact t c m w
  refine ⟨?_,?_,?_⟩
  · intro c m w
    rcases List.mem_append.mp m with m|m
    · exact hr c m
    · obtain ⟨d,md,m⟩ := List.mem_flatMap.mp m
      rw [(F d md).rank c m]
      exact t d md (((F d md).within c m).mp w)
  · have := fair_value F
    simp only [McKinley.value,List.map_append,List.sum_append,List.map_cons,List.sum_cons,
      ite_eq_left i] at this hv ⊢
    omega
  · have := fair_outer F
    have z : McKinley.outer R' hs = 0 := by
      refine List.sum_eq_zero fun x m => ?_
      obtain ⟨h,m₁,rfl⟩ := List.mem_map.mp m
      exact ite_eq_left (hin h m₁)
    simp only [McKinley.outer,List.map_append,List.sum_append,List.map_cons,List.sum_cons,
      ite_eq_left i] at this z ⊢
    omega

lemma load_pos (Z : Cut ℕ) : 0 < Z.load Z.rank := by
  have := width_pos Z.pos
  unfold Cut.load
  rw [ite_eq_left rfl]
  omega

lemma value_small {hs : List (Cut ℕ)} (h : ∀ c ∈ hs, c.rank < k) : value R k hs = 0 := by
  refine List.sum_eq_zero fun x m => ?_
  obtain ⟨c,m₁,rfl⟩ := List.mem_map.mp m
  change (if _ then (if _ then _ else _) else _) = _
  rw [ite_eq_right (h c m₁).ne]
  exact ite_self _

theorem Move.less (h : Move R N M R') (g : N.Good) (V : Subnet R N.vals)
    (b : ∀ c ∈ N.cuts, Within R c.val.toks → c.rank ≤ k)
    (e : ∃ c ∈ N.cuts, Within R c.val.toks ∧ c.rank = k) : Less R k N.cuts R' M.cuts := by
  induction h with
  | @order cs ds r _ _ p _ ih =>
    obtain ⟨x,y,z⟩ := ih ((Step.order p).good g)
      ((subnet_congr fun Q => by simp only [Tens,(perm_vals p).mem_iff]).mp V)
      (fun c m => b c (p.mem_iff.mpr m)) (e.imp fun c h => ⟨p.mem_iff.mp h.1,h.2⟩)
    exact ⟨x,by rwa [value_perm p],by rwa [outer_perm p]⟩
  | @turn x y cs r M₁ R₁ i mv ih =>
    have fit := g.fits _ List.mem_cons_self
    have tk : (Cut.val ⟨y,x⟩).toks = (Cut.val ⟨x,y⟩).toks := by rw [cut_toks,cut_toks,add_comm]
    have rk : Cut.rank ⟨y,x⟩ = Cut.rank ⟨x,y⟩ := fit.rank_turn
    have ps : Cut.pos ⟨y,x⟩ = Cut.pos ⟨x,y⟩ := fit.pos_turn
    have V' : Subnet R (State.vals ⟨⟨y,x⟩ :: cs,r⟩) := by
      refine subnet_of V fun Q h n => ?_
      rw [vals_cons,tens_cons] at h ⊢
      exact h.elim (fun h => (n (inside (tk ▸ i) h)).elim) .inr
    obtain ⟨p,q,s⟩ := ih (Step.turn.good g) V' (fun c m w => by
      rcases List.mem_cons.mp m with rfl|m
      · rw [rk]; exact b _ List.mem_cons_self i
      · exact b c (List.mem_cons_of_mem _ m) w) (by
      obtain ⟨c,m,w,h⟩ := e
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨_,List.mem_cons_self,tk ▸ i,rk.trans h⟩
      · exact ⟨c,List.mem_cons_of_mem _ m,w,h⟩)
    refine ⟨p,?_,?_⟩
    · simp only [value,List.map_cons,List.sum_cons,Cut.load,tk,rk,ps] at q ⊢
      exact q
    · simp only [outer,List.map_cons,List.sum_cons,tk] at s ⊢
      exact s
  | @logical a b₁ c d cs r i t =>
    have ii := i
    rw [cut_toks,toks_and,toks_both] at i
    have ra : Cut.rank ⟨a,c⟩ < Cut.rank ⟨andVal a b₁,both c d⟩ := by
      change rank a.1 < rank (conj a.1 b₁.1); simp only [rank]; omega
    have rb : Cut.rank ⟨b₁,d⟩ < Cut.rank ⟨andVal a b₁,both c d⟩ := by
      change rank b₁.1 < rank (conj a.1 b₁.1); simp only [rank]; omega
    have hr : ∀ h ∈ [(⟨a,c⟩ : Cut ℕ),⟨b₁,d⟩], h.rank < Cut.rank ⟨andVal a b₁,both c d⟩ := by
      intro h m
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl
      · exact ra
      · exact rb
    have := less_of (hs:=[⟨a,c⟩,⟨b₁,d⟩]) (g:=fun d => [d]) ii t b e (fair_self cs) (fun h m => ?_)
      (fun h m => (hr h m).le) (by rw [value_small hr]; exact load_pos _)
    · simpa using this
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl <;> rw [cut_toks] <;> intro u m <;> apply i <;>
        simp only [Multiset.mem_add] at m ⊢ <;> tauto
  | @yank a x T cs r i t =>
    have ii := i
    have i : Within R ({(x,true)} + (Expansion.terms T).map (·,false)) := by
      have e := toks_wire (a:=a) (s:=true) (x:=x) (T:=(T : Expansion ℕ))
      exact fun u m => i u (e.symm ▸ m)
    have := less_of (hs:=[]) (g:=fun d => [d.map (subV (put x true T))]) ii t b e
      (fair_put (i (x,true) (by simp)) (fun y m =>
        i (y,false) (Multiset.mem_add.mpr (.inr (Multiset.mem_map_of_mem _ m))))
        fun c m => g.fits c (List.mem_cons_of_mem _ m)) (by simp) (by simp) (load_pos _)
    rw [List.nil_append,← List.map_eq_flatMap] at this
    exact this
  | @contraction C p c s₁ s₂ t S cs r eS i top k' free =>
    have SR : S ⊆ R := eS ▸ kingdom_region V i
    have ii := i
    rw [cut_toks] at i
    have is : ∀ u ∈ supp C s₁ + supp C s₂, u.1 ∈ R := fun u m =>
      i u (Multiset.mem_add.mpr (.inl (by rw [toks_supp,supp_ctr]; exact m)))
    have it : ∀ u ∈ t.toks, u.1 ∈ R := fun u m => i u (Multiset.mem_add.mpr (.inr m))
    have pc : isPos C = true := (positive_iff C).mpr p
    have ps (x : Tree ℕ C) (b : Bool) : Cut.pos ((⟨subV (copy false) ⟨C,x⟩,subV (copy b) t⟩ :
        Cut (ℕ × Bool)).map (subV number)) = subV number (subV (copy false) ⟨C,x⟩) := by
      change (if isPos C then _ else _) = _
      rw [ite_eq_left pc]; rfl
    have wn (x : Tree ℕ C) (b : Bool) (hx : ∀ u ∈ supp C x, u.1 ∈ R) :
        Within (half R) ((⟨subV (copy false) ⟨C,x⟩,subV (copy b) t⟩ :
          Cut (ℕ × Bool)).map (subV number)).val.toks := by
      rw [toks_map_number,half_number,cut_toks,toks_sub,toks_sub]
      rintro ⟨⟨y,b'⟩,s⟩ m
      rcases Multiset.mem_add.mp m with m|m
      · exact hx (y,s) (mem_copy.mp m).1
      · exact it (y,s) (mem_copy.mp m).1
    have w₁ := wn s₁ false fun u m => is u (Multiset.mem_add.mpr (.inl m))
    have w₂ := wn s₂ true fun u m => is u (Multiset.mem_add.mpr (.inr m))
    have ww : width (⟨C,contract c s₁ s₂⟩ : Val ℕ) = width (⟨C,s₁⟩ : Val ℕ) + width (⟨C,s₂⟩ : Val ℕ) := by
      cases c <;> exact Multiset.card_add _ _
    have p₁ := width_pos (⟨C,s₁⟩ : Val ℕ)
    have p₂ := width_pos (⟨C,s₂⟩ : Val ℕ)
    have := less_of (hs:=[(⟨subV (copy false) ⟨C,s₁⟩,subV (copy false) t⟩ : Cut (ℕ × Bool)).map (subV number),
      (⟨subV (copy false) ⟨C,s₂⟩,subV (copy true) t⟩ : Cut (ℕ × Bool)).map (subV number)])
      (g:=copies S) ii top b e (fair_copies SR free) (fun h m => ?_) (fun h m => ?_) ?_
    · have eq : (cs.flatMap (Cut.dup S)).map (Cut.map (subV number)) = cs.flatMap (copies S) :=
        List.map_flatMap ..
      change Less R k _ _ (_ :: _ :: (cs.flatMap (Cut.dup S)).map (Cut.map (subV number)))
      rw [eq]; exact this
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl
      · exact w₁
      · exact w₂
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl <;> exact le_rfl
    · have z : Cut.pos (⟨⟨C,contract c s₁ s₂⟩,t⟩ : Cut ℕ) = ⟨C,contract c s₁ s₂⟩ := by
        change (if isPos C then _ else _) = _
        rw [ite_eq_left pc]
      have l₀ : Cut.load (⟨⟨C,contract c s₁ s₂⟩,t⟩ : Cut ℕ) (rank C) =
          2 * (width (⟨C,s₁⟩ : Val ℕ) + width (⟨C,s₂⟩ : Val ℕ)) - 1 := by
        unfold Cut.load
        rw [z,ww]; exact ite_eq_left rfl
      have l (x : Tree ℕ C) (b : Bool) : Cut.load ((⟨subV (copy false) ⟨C,x⟩,subV (copy b) t⟩ :
          Cut (ℕ × Bool)).map (subV number)) (rank C) = 2 * width (⟨C,x⟩ : Val ℕ) - 1 := by
        unfold Cut.load
        rw [ps,width_number,width_copy]; exact ite_eq_left rfl
      change value _ (rank C) _ < Cut.load _ (rank C)
      rw [l₀]
      simp only [value,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,ite_eq_left w₁,
        ite_eq_left w₂,l]
      omega
  | @weak₁ a b₁ c D S cs r i t _ _ k' n =>
    have ii := i
    rw [cut_toks,toks_and,toks_left] at i
    have hr : ∀ h ∈ [(⟨a,c⟩ : Cut ℕ)], h.rank < Cut.rank ⟨andVal a b₁,left c D⟩ := by
      intro h m
      obtain rfl := List.mem_singleton.mp m
      change rank a.1 < rank (conj a.1 b₁.1); simp only [rank]; omega
    have V' : Subnet R (State.vals ⟨cs,r⟩) := subnet_of V fun Q h _ => by
      rw [vals_cons,tens_cons]; exact .inr h
    have := less_of (hs:=[⟨a,c⟩]) (g:=fun d => (d.prune S).toList) ii t b e (fair_prune V' n)
      (fun h m => ?_) (fun h m => (hr h m).le) (by rw [value_small hr]; exact load_pos _)
    · rw [← filterMap_flat] at this; exact this
    · obtain rfl := List.mem_singleton.mp m
      rw [cut_toks]; intro u m; apply i; simp only [Multiset.mem_add] at m ⊢; tauto
  | @weak₂ a b₁ c D S cs r i t _ _ k' n =>
    have ii := i
    rw [cut_toks,toks_and,toks_right] at i
    have hr : ∀ h ∈ [(⟨b₁,c⟩ : Cut ℕ)], h.rank < Cut.rank ⟨andVal a b₁,right D c⟩ := by
      intro h m
      obtain rfl := List.mem_singleton.mp m
      change rank b₁.1 < rank (conj a.1 b₁.1); simp only [rank]; omega
    have V' : Subnet R (State.vals ⟨cs,r⟩) := subnet_of V fun Q h _ => by
      rw [vals_cons,tens_cons]; exact .inr h
    have := less_of (hs:=[⟨b₁,c⟩]) (g:=fun d => (d.prune S).toList) ii t b e (fair_prune V' n)
      (fun h m => ?_) (fun h m => (hr h m).le) (by rw [value_small hr]; exact load_pos _)
    · rw [← filterMap_flat] at this; exact this
    · obtain rfl := List.mem_singleton.mp m
      rw [cut_toks]; intro u m; apply i; simp only [Multiset.mem_add] at m ⊢; tauto

lemma Move.cut (h : Move R N M R') : ∃ c ∈ N.cuts, Within R c.val.toks := by
  induction h with
  | order p _ ih => exact ih.imp fun c h => ⟨p.mem_iff.mpr h.1,h.2⟩
  | turn i | logical i | yank i | contraction _ _ _ _ _ _ _ i | weak₁ _ _ _ _ _ i | weak₂ _ _ _ _ _ i =>
    exact ⟨_,List.mem_cons_self,i⟩

/-! ## Every run is finite -/

/-- One step of the strategy on nets with a region. -/
def Runs (b a : State ℕ × Set ℕ) : Prop := Move a.2 a.1 b.1 b.2

theorem terminates (g : N.Good) (V : Subnet R N.vals) : Acc Runs (N,R) := by
  suffices ∀ k n (N : State ℕ) (R : Set ℕ), N.Good → Subnet R N.vals →
      (∀ c ∈ N.cuts, Within R c.val.toks → c.rank ≤ k) → value R k N.cuts = n → Acc Runs (N,R) by
    obtain ⟨k,hk⟩ : ∃ k, ∀ c ∈ N.cuts, c.rank ≤ k :=
      ⟨(N.cuts.map Cut.rank).sum,fun c m => List.le_sum_of_mem (List.mem_map_of_mem m)⟩
    exact this k _ N R g V (fun c m _ => hk c m) rfl
  clear g V
  intro k
  induction k with
  | zero =>
    intro n N R _ _ b _
    refine ⟨_,fun ⟨M,R'⟩ h => ?_⟩
    obtain ⟨c,m,w⟩ := Move.cut h
    exact absurd (b c m w) (Nat.not_le.mpr (rank_pos _))
  | succ k ihk =>
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro N R g V b e
      by_cases x : ∃ c ∈ N.cuts, Within R c.val.toks ∧ c.rank = k + 1
      · refine ⟨_,fun ⟨M,R'⟩ h => ?_⟩
        have h : Move R N M R' := h
        have l := h.less g V b x
        exact ih _ (e ▸ l.value) M R' (h.good g) (h.region V) l.bound rfl
      · refine ihk _ N R g V (fun c m w => ?_) rfl
        have := b c m w
        have : c.rank ≠ k + 1 := fun e => x ⟨c,m,w,e⟩
        omega

end PWS.LKStar.McKinley
