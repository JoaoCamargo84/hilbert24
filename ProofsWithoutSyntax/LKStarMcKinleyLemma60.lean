import ProofsWithoutSyntax.LKStarMcKinleyNormal

/-!
# McKinley's Lemma 60 and Theorem 61

If a region contains a cut, a step of the strategy is possible. So every maximal run ends
without a cut in the region. For the kingdom of a minimal cut this is Lemma 60, and for
the whole net it is Theorem 61.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.McKinley

open PWS.LKStar.Formula PWS.LKStar.Image PWS.LKStar.Graph
open PWS.LKStar.Compound (Row ctx Sound)
open Perm (Val andVal)

variable {ι : Type} {R S R' : Set ℕ} {N M : State ℕ} {cs : List (Cut ℕ)} {r : Row ℕ}

/-! ## A step is possible -/

/-- The order of the two sides of a cut does not matter for subnets. -/
lemma subnet_turn {x y : Val ι} {l : List (Val ι)} {S : Set ι} (d : (bag (andVal x y :: l)).Nodup)
    (V : Subnet S (andVal x y :: l)) : Subnet S (andVal y x :: l) := by
  let σ : Arm ι → Arm ι := fun P => if P = (y.toks,x.toks) then (x.toks,y.toks) else P
  have no {P : Arm ι} (e : P = (x.toks,y.toks)) (h : Arms x.1 x.2 P ∨ Arms y.1 y.2 P ∨ Tens l P) :
      False := by
    have cx := Multiset.card_pos.mpr (supp_ne x.2)
    have cy := Multiset.card_pos.mpr (supp_ne y.2)
    subst e
    rcases h with h|h|h
    · have := Multiset.card_le_card h.le
      simp only [Multiset.card_add,toks_supp] at this
      omega
    · have := Multiset.card_le_card h.le
      simp only [Multiset.card_add,toks_supp] at this
      omega
    · obtain ⟨u,hu⟩ := supp_nonempty x.2
      rw [bag_cons,toks_and] at d
      have m : u ∈ x.toks + y.toks := Multiset.mem_add.mpr (.inl hu)
      exact add_apart d m (Multiset.mem_of_le h.le m)
  have key {P : Arm ι} {u v : Token ι} (h : Side (andVal y x :: l) P u v) :
      Side (andVal x y :: l) (σ P) u v ∧ (P = (y.toks,x.toks) ∨ P ≠ (x.toks,y.toks)) := by
    obtain ⟨t,s⟩ := h
    by_cases e : P = (y.toks,x.toks)
    · refine ⟨?_,.inl e⟩
      have : σ P = (x.toks,y.toks) := ite_eq_left e
      rw [this]
      refine ⟨by rw [tens_cons,arms_and]; exact .inl (.inl rfl),?_⟩
      rw [e] at s
      exact s.symm
    · have : σ P = P := ite_eq_right e
      rw [this]
      rw [tens_cons,arms_and] at t
      have t : Arms x.1 x.2 P ∨ Arms y.1 y.2 P ∨ Tens l P := by tauto
      exact ⟨⟨by rw [tens_cons,arms_and]; tauto,s⟩,.inr fun q => no q t⟩
  have wt (P : Arm ι) : Within S ((σ P).1 + (σ P).2) ↔ Within S (P.1 + P.2) := by
    by_cases e : P = (y.toks,x.toks)
    · have : σ P = (x.toks,y.toks) := ite_eq_left e
      rw [this,e,add_comm]
    · rw [show σ P = P from ite_eq_right e]
  rintro q g ch o ⟨e,he,ie⟩ ⟨f,hf,jf⟩
  let θ : Item (Arm ι) (Token ι) → Item (Arm ι) (Token ι) := fun e => ⟨σ e.at_,e.a,e.b⟩
  refine V (q.map θ) ⟨?_,?_⟩ ?_ ?_ ⟨θ e,by rw [List.head?_map,he]; rfl,ie⟩
    ⟨θ f,by rw [List.getLast?_map,hf]; rfl,jf⟩
  · intro z m
    obtain ⟨e,m₁,rfl⟩ := List.mem_map.mp m
    exact (key (g.1 e m₁)).1
  · rw [List.map_map]
    refine List.Nodup.map_on (fun e m f n q => ?_) (List.Nodup.of_map _ g.2)
    refine List.inj_on_of_nodup_map g.2 m n ?_
    have a := (key (g.1 e m)).2
    have b := (key (g.1 f n)).2
    change σ e.at_ = σ f.at_ at q
    by_cases x₁ : e.at_ = (y.toks,x.toks) <;> by_cases x₂ : f.at_ = (y.toks,x.toks)
    · rw [x₁,x₂]
    · rw [show σ e.at_ = _ from ite_eq_left x₁,show σ f.at_ = _ from ite_eq_right x₂] at q
      exact (b.resolve_left x₂ q.symm).elim
    · rw [show σ e.at_ = _ from ite_eq_right x₁,show σ f.at_ = _ from ite_eq_left x₂] at q
      exact (a.resolve_left x₁ q).elim
    · rwa [show σ e.at_ = _ from ite_eq_right x₁,show σ f.at_ = _ from ite_eq_right x₂] at q
  · rw [List.isChain_map]; exact ch
  · intro z m
    obtain ⟨e,m₁,rfl⟩ := List.mem_map.mp m
    exact fun h => o e m₁ ((wt _).mp h)

lemma one_or_plus {α : Type} (t : Expansion α) :
    (∃ a, t = .one a) ∨ ∃ s₁ s₂ : Expansion α, t = .plus s₁ s₂ := by
  obtain ⟨m,ne⟩ := t
  obtain ⟨a,h⟩ := Multiset.exists_mem_of_ne_zero ne
  obtain ⟨m,rfl⟩ := Multiset.exists_cons_of_mem h
  by_cases e : m = 0
  · subst e; exact .inl ⟨a,rfl⟩
  · exact .inr ⟨.one a,⟨m,e⟩,rfl⟩

lemma rest_apart {v : Val ι} {l : List (Val ι)} (d : (bag (v :: l)).Nodup) {P Q : Arm ι}
    (h : Arms v.1 v.2 P) (k : Tens l Q) : Q ≠ P ∧ Q ≠ P.swap := by
  obtain ⟨⟨u,hu⟩,-⟩ := h.ne
  have m : u ∈ v.toks := Multiset.mem_of_le h.le (by simp [hu])
  rw [bag_cons] at d
  refine ⟨?_,?_⟩ <;> rintro rfl
  · exact add_apart d m (Multiset.mem_of_le k.le (by simp [hu]))
  · exact add_apart d m (Multiset.mem_of_le k.le (by simp [hu]))

lemma progress_head {x y : Val ℕ} (g : State.Good ⟨⟨x,y⟩ :: cs,r⟩) (i : Within R (Cut.val ⟨x,y⟩).toks)
    (top : Top R ⟨x,y⟩ cs) (pos : isPos x.1 = true)
    (kx : ∀ u ∈ x.toks, u.1 ∉ kingdom (State.vals ⟨⟨x,y⟩ :: cs,r⟩) y.toks)
    (free : ∀ d ∈ cs, Within R d.val.toks → d.rank = rank x.1 →
      ∀ u ∈ d.pos.toks, u.1 ∉ kingdom (State.vals ⟨⟨x,y⟩ :: cs,r⟩) y.toks) :
    ∃ M R', Move R ⟨⟨x,y⟩ :: cs,r⟩ M R' := by
  have fit : y.1 = x.1.dual := g.fits _ List.mem_cons_self
  obtain ⟨name,raw⟩ := g.raw
  have nd := raw.distinct
  obtain ⟨A,t⟩ := x
  obtain ⟨B,u⟩ := y
  obtain rfl : B = A.dual := fit
  cases A with
  | lit a s =>
    obtain rfl : s = true := pos
    rcases one_or_plus (t : Expansion ℕ) with ⟨w,rfl⟩|⟨s₁,s₂,rfl⟩
    · exact ⟨_,_,.yank i top⟩
    · refine ⟨_,_,.contraction .atom .atom s₁ s₂ ⟨_,u⟩ _ rfl i top (fun v m => kx v ?_) free⟩
      exact (congrArg (v ∈ ·) (supp_ctr .atom s₁ s₂)).mpr m
  | disj => cases pos
  | conj C D =>
    rcases one_or_plus (t : Expansion (Tree ℕ C × Tree ℕ D)) with ⟨⟨a,b⟩,rfl⟩|⟨s₁,s₂,rfl⟩
    swap
    · refine ⟨_,_,.contraction .tensor .tensor s₁ s₂ ⟨_,u⟩ _ rfl i top (fun v m => kx v ?_) free⟩
      exact (congrArg (v ∈ ·) (supp_ctr .tensor s₁ s₂)).mpr m
    let a' : Val ℕ := ⟨C,a⟩
    let b' : Val ℕ := ⟨D,b⟩
    have cut (y : Val ℕ) : Arms (Cut.val ⟨andVal a' b',y⟩).1 (Cut.val ⟨andVal a' b',y⟩).2
        (a'.toks,b'.toks) := arms_and.mpr (.inr (.inl (arms_and.mpr (.inl rfl))))
    have top' (y : Val ℕ) : Arms (Cut.val ⟨andVal a' b',y⟩).1 (Cut.val ⟨andVal a' b',y⟩).2
        ((andVal a' b').toks,y.toks) := arms_and.mpr (.inl rfl)
    rcases u with u|u|⟨u,v⟩
    · let c : Val ℕ := ⟨C.dual,u⟩
      change (bag ((Cut.val ⟨andVal a' b',left c D.dual⟩) :: State.vals ⟨cs,r⟩)).Nodup at nd
      have raw : Raw name (State.vals ⟨⟨andVal a' b',left c D.dual⟩ :: cs,r⟩) := raw
      obtain ⟨S,V,-,h,k,n,ab⟩ := exists_delete raw (a'.toks,b'.toks)
        (.inl (by rw [vals_cons,tens_cons]; exact .inl (cut _)))
      refine ⟨_,_,.weak₁ a' b' c D.dual S i top V h ?_ fun P p => ?_⟩
      · intro v m
        rcases Multiset.mem_add.mp m with m|m
        · exact k v m
        · refine ab ((andVal a' b').toks,(left c D.dual).toks)
            (.inl (by rw [vals_cons,tens_cons]; exact .inl (top' _))) ?_ v (by rw [toks_left]; exact m)
          intro w m; rw [toks_and]; exact m
      · have := rest_apart nd (cut _) p
        exact n P (by rw [vals_cons,tens_cons]; exact .inr p) this.1 this.2
    · let c : Val ℕ := ⟨D.dual,u⟩
      change (bag ((Cut.val ⟨andVal a' b',right C.dual c⟩) :: State.vals ⟨cs,r⟩)).Nodup at nd
      have raw : Raw name (State.vals ⟨⟨andVal a' b',right C.dual c⟩ :: cs,r⟩) := raw
      obtain ⟨S,V,-,h,k,n,ab⟩ := exists_delete raw (b'.toks,a'.toks)
        (.inr (by rw [vals_cons,tens_cons]; exact .inl (cut _)))
      refine ⟨_,_,.weak₂ a' b' c C.dual S i top V h ?_ fun P p => ?_⟩
      · intro v m
        rcases Multiset.mem_add.mp m with m|m
        · exact k v m
        · refine ab ((andVal a' b').toks,(right C.dual c).toks)
            (.inl (by rw [vals_cons,tens_cons]; exact .inl (top' _))) ?_ v (by rw [toks_right]; exact m)
          intro w m; rw [toks_and,add_comm]; exact m
      · have := rest_apart nd (cut _) p
        exact n P (by rw [vals_cons,tens_cons]; exact .inr p) this.2 this.1
    · exact ⟨_,_,.logical (a:=a') (b:=b') (c:=⟨C.dual,u⟩) (d:=⟨D.dual,v⟩) i top⟩

/-- A cut of the list whose tensors meet those of another member is that member. -/
lemma cut_unique {l : List (Cut ℕ)} (nd : (bag (l.map Cut.val)).Nodup) {c d : Cut ℕ} (hc : c ∈ l)
    (hd : d ∈ l) {u : Token ℕ} (m : u ∈ c.val.toks) (n : u ∈ d.val.toks) : c.val = d.val := by
  rw [bag_bind] at nd
  exact bind_same nd (List.mem_map_of_mem hc) (List.mem_map_of_mem hd) m n

theorem progress (g : N.Good) (V : Subnet R N.vals) (e : ∃ c ∈ N.cuts, Within R c.val.toks) :
    ∃ M R', Move R N M R' := by
  obtain ⟨cs,r⟩ := N
  obtain ⟨name,raw⟩ := g.raw
  have nd : (bag (cs.map Cut.val)).Nodup := by
    have := raw.distinct
    rw [State.vals,bag_append] at this
    exact (Multiset.nodup_add.mp this).1
  -- the largest rank in the region
  obtain ⟨c₀,⟨m₀,w₀⟩,big⟩ := Set.exists_max_image {c | c ∈ cs ∧ Within R c.val.toks} Cut.rank
    ((List.finite_toSet cs).subset fun c h => h.1) e
  let T : Arm ℕ → Prop := fun P => ∃ d ∈ cs, Within R d.val.toks ∧ d.rank = c₀.rank ∧
    P = (d.pos.toks,d.neg.toks)
  have tens {d : Cut ℕ} (m : d ∈ cs) : Tens (State.vals ⟨cs,r⟩) (d.pos.toks,d.neg.toks) ∨
      Tens (State.vals ⟨cs,r⟩) (d.neg.toks,d.pos.toks) := by
    unfold Cut.pos Cut.neg
    split_ifs
    · exact .inl (cut_tens m)
    · exact .inr (cut_tens m)
  obtain ⟨_,S,⟨d,md,wd,rd,rfl⟩,VS,-,hS,all⟩ := exists_free raw T
    (by rintro _ ⟨d,m,-,-,rfl⟩; exact tens m) (by
      rintro _ ⟨d,m,-,-,rfl⟩ ⟨e,n,-,-,q⟩
      obtain ⟨a,b⟩ := Prod.mk.inj q
      obtain ⟨u,hu⟩ := supp_nonempty d.pos.2
      have hu : u ∈ d.pos.toks := hu
      have h₁ : u ∈ d.val.toks := by rw [← Cut.sides_toks]; exact Multiset.mem_add.mpr (.inl hu)
      have h₂ : u ∈ e.val.toks := by
        rw [← Cut.sides_toks]; exact Multiset.mem_add.mpr (.inr (b ▸ hu))
      have v := cut_unique nd m n h₁ h₂
      have same : d = e := by
        have t := congrArg (fun v : Val ℕ => v.1) v
        obtain ⟨⟨A,x⟩,⟨B,y⟩⟩ := d
        obtain ⟨⟨A',x'⟩,⟨B',y'⟩⟩ := e
        obtain ⟨rfl,rfl⟩ := Formula.conj.inj t
        have t := eq_of_heq (Sigma.mk.inj v).2
        have t := Multiset.singleton_inj.mp (congrArg Expansion.terms t)
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj t
        rfl
      subst same
      have dn : (d.pos.toks + d.neg.toks).Nodup := by
        rw [Cut.sides_toks]
        refine Multiset.nodup_of_le ?_ nd
        rw [bag_bind]
        exact Multiset.le_bind (f:=Perm.Val.toks) _ (List.mem_map_of_mem m)
      exact add_apart dn hu (b ▸ hu)) ⟨_,c₀,m₀,w₀,rfl,rfl⟩
  obtain ⟨p,q,rfl⟩ := List.append_of_mem md
  have pm : (p ++ d :: q).Perm (d :: (p ++ q)) := List.perm_middle
  have g' : State.Good ⟨d :: (p ++ q),r⟩ := (Step.order pm).good g
  have VS' : Subnet S (State.vals ⟨d :: (p ++ q),r⟩) :=
    (subnet_congr fun Q => by simp only [Tens,(perm_vals pm).mem_iff]).mp VS
  have fit : d.Fits := g'.fits _ List.mem_cons_self
  have old {e : Cut ℕ} (m : e ∈ p ++ q) : e ∈ p ++ d :: q := pm.mem_iff.mpr (List.mem_cons_of_mem _ m)
  have top : ∀ e ∈ p ++ q, Within R e.val.toks → e.rank ≤ d.rank := fun e m w => by
    rw [rd]; exact big e ⟨old m,w⟩
  have posS : ∀ u ∈ d.pos.toks, u.1 ∉ S := all _ ⟨d,md,wd,rd,rfl⟩
  have rest : ∀ e ∈ p ++ q, Within R e.val.toks → e.rank = d.rank → ∀ u ∈ e.pos.toks, u.1 ∉ S :=
    fun e m w k => all _ ⟨e,old m,w,k.trans rd,rfl⟩
  suffices ∃ M R', Move R ⟨d :: (p ++ q),r⟩ M R' by
    obtain ⟨M,R',h⟩ := this
    exact ⟨M,R',.order pm h⟩
  by_cases s : isPos d.left.1 = true
  · have ps : d.pos = d.left := ite_eq_left s
    have ng : d.neg = d.right := ite_eq_left s
    have le := kingdom_le VS' (M:=d.right.toks) (by rw [← ng]; exact hS)
    exact progress_head (x:=d.left) (y:=d.right) g' wd top s
      (fun u m k => posS u (by rw [ps]; exact m) (le k)) fun e m w k u n z => rest e m w k u n (le z)
  · have ps : d.pos = d.right := ite_eq_right s
    have ng : d.neg = d.left := ite_eq_right s
    have s' : isPos d.right.1 = true := by rw [fit.isPos_right]; simpa using s
    have gt : State.Good ⟨⟨d.right,d.left⟩ :: (p ++ q),r⟩ := Step.turn.good g'
    have nd' : (bag (State.vals ⟨d :: (p ++ q),r⟩)).Nodup := g'.raw.choose_spec.distinct
    have le := kingdom_le (subnet_turn nd' VS') (M:=d.left.toks) (by rw [← ng]; exact hS)
    have rk : Cut.rank ⟨d.right,d.left⟩ = d.rank := fit.rank_turn
    have wt : Within R (Cut.val ⟨d.right,d.left⟩).toks := by
      rw [cut_toks,add_comm]
      have := wd
      rwa [Cut.val,toks_and] at this
    obtain ⟨M,R',h⟩ := progress_head (x:=d.right) (y:=d.left) gt wt (fun e m w => by
      rw [rk]; exact top e m w) s' (fun u m k => posS u (by rw [ps]; exact m) (le k))
      fun e m w k u n z => rest e m w (k.trans rk) u n (le z)
    exact ⟨M,R',.turn wd h⟩

/-! ## Lemma 60 and Theorem 61 -/

/-- Any number of steps of the strategy. -/
abbrev Run (a b : State ℕ × Set ℕ) : Prop := Relation.ReflTransGen (fun a b => Runs b a) a b

lemma Run.steps {a b : State ℕ × Set ℕ} (h : Run a b) : Steps a.1 b.1 := by
  induction h with
  | refl => exact .refl
  | tail _ s ih => exact ih.trans (Move.steps s).to_reflTransGen

lemma Move.outer (h : Move R N M R') (g : N.Good) (V : Subnet R N.vals) :
    outer R' M.cuts ≤ outer R N.cuts := by
  obtain ⟨c₀,⟨m₀,w₀⟩,big⟩ := Set.exists_max_image {c | c ∈ N.cuts ∧ Within R c.val.toks} Cut.rank
    ((List.finite_toSet _).subset fun c h => h.1) h.cut
  exact (h.less g V (fun c m w => big c ⟨m,w⟩) ⟨c₀,m₀,w₀,rfl⟩).outer

lemma Run.keeps {a b : State ℕ × Set ℕ} (h : Run a b) (g : a.1.Good) (V : Subnet a.2 a.1.vals) :
    b.1.Good ∧ Subnet b.2 b.1.vals ∧ outer b.2 b.1.cuts ≤ outer a.2 a.1.cuts := by
  induction h with
  | refl => exact ⟨g,V,le_rfl⟩
  | tail _ s ih =>
    obtain ⟨g,V,o⟩ := ih
    exact ⟨Move.good s g,Move.region s V,(Move.outer s g V).trans o⟩

/-- The strategy stops exactly if the region contains no cut. -/
theorem stops_iff (g : N.Good) (V : Subnet R N.vals) :
    (¬ ∃ M R', Move R N M R') ↔ ∀ c ∈ N.cuts, ¬ Within R c.val.toks :=
  ⟨fun h c m w => h (progress g V ⟨c,m,w⟩),fun h ⟨_,_,k⟩ => by
    obtain ⟨c,m,w⟩ := k.cut
    exact h c m w⟩

lemma outer_all (h : ∀ c ∈ cs, ¬ Within R c.val.toks) : outer R cs = cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have := ih fun c m => h c (by simp [m])
    simp only [McKinley.outer,List.map_cons,List.sum_cons,ite_eq_right (h c (by simp)),List.length_cons] at this ⊢
    omega

/-- All cuts of a region can be eliminated, and no run of the strategy is infinite. The
number of cuts that remain is at most the number of cuts outside. -/
theorem empties (g : N.Good) (V : Subnet R N.vals) :
    ∃ M R', Run (N,R) (M,R') ∧ (∀ c ∈ M.cuts, ¬ Within R' c.val.toks) ∧
      M.cuts.length ≤ outer R N.cuts := by
  suffices ∀ a : State ℕ × Set ℕ, Acc Runs a → a.1.Good → Subnet a.2 a.1.vals →
      ∃ b : State ℕ × Set ℕ, Run a b ∧ ∀ c ∈ b.1.cuts, ¬ Within b.2 c.val.toks by
    obtain ⟨⟨M,R'⟩,h,k⟩ := this (N,R) (terminates g V) g V
    refine ⟨M,R',h,k,?_⟩
    rw [← outer_all k]
    exact (h.keeps g V).2.2
  intro a ac
  induction ac with
  | intro a _ ih =>
    intro g V
    by_cases x : ∃ c ∈ a.1.cuts, Within a.2 c.val.toks
    · obtain ⟨M,R',h⟩ := progress g V x
      obtain ⟨b,k,e⟩ := ih (M,R') h (h.good g) (h.region V)
      exact ⟨b,.head (show Runs (M,R') a from h) k,e⟩
    · exact ⟨a,.refl,fun c m w => x ⟨c,m,w⟩⟩

/-- A cut whose kingdom contains no other cut. -/
def Minimal (N : State ℕ) (c : Cut ℕ) : Prop :=
  ∃ ds, N.cuts.Perm (c :: ds) ∧ ∀ d ∈ ds, ¬ Within (kingdom N.vals c.val.toks) d.val.toks

theorem exists_minimal (g : N.Good) (ne : N.cuts ≠ []) : ∃ c, Minimal N c := by
  obtain ⟨cs,r⟩ := N
  obtain ⟨name,raw⟩ := g.raw
  obtain ⟨c₀,m₀⟩ := List.exists_mem_of_ne_nil _ ne
  obtain ⟨_,R,⟨c,mc,rfl⟩,V,-,w,all⟩ := exists_top raw
    (fun P => ∃ c ∈ cs, P = (c.left.toks,c.right.toks))
    (by rintro _ ⟨c,m,rfl⟩; exact cut_tens m) ⟨_,c₀,m₀,rfl⟩
  obtain ⟨p,q,rfl⟩ := List.append_of_mem mc
  have pm : (p ++ c :: q).Perm (c :: (p ++ q)) := List.perm_middle
  refine ⟨c,p ++ q,pm,fun d md h => ?_⟩
  have le : kingdom (State.vals ⟨p ++ c :: q,r⟩) c.val.toks ⊆ R := by
    refine kingdom_le V ?_
    rw [Cut.val,toks_and]; exact w
  have e := all _ ⟨d,pm.mem_iff.mpr (List.mem_cons_of_mem _ md),rfl⟩ fun u m => le (h u (by
    rw [Cut.val,toks_and]; exact m))
  have nd := raw.distinct
  rw [State.vals,bag_append,bag_perm (pm.map Cut.val)] at nd
  have nd := (Multiset.nodup_add.mp nd).1
  rw [List.map_cons,bag_cons] at nd
  obtain ⟨u,hu⟩ := supp_nonempty c.left.2
  have hd : u ∈ d.left.toks := (Prod.mk.inj e).1 ▸ hu
  refine add_apart nd (u:=u) ?_ (bag_mem.mpr ⟨d.val,List.mem_map_of_mem md,?_⟩) <;>
    rw [Cut.val,toks_and] <;> exact Multiset.mem_add.mpr (.inl (by assumption))

/-- McKinley's Lemma 60. A minimal cut can be eliminated inside its kingdom, by basic
reductions that copy no other cut. -/
theorem lemma60 (g : N.Good) {c : Cut ℕ} (h : Minimal N c) :
    ∃ M R', Run (N,kingdom N.vals c.val.toks) (M,R') ∧ Steps N M ∧ M.Good ∧
      M.type.Sublist N.type ∧ (∀ d ∈ M.cuts, ¬ Within R' d.val.toks) ∧
        M.cuts.length < N.cuts.length := by
  obtain ⟨ds,p,o⟩ := h
  have V := kingdom_subnet (l:=N.vals) c.val.toks
  obtain ⟨M,R',run,e,l⟩ := empties g V
  refine ⟨M,R',run,run.steps,run.steps.good g,run.steps.closure,e,lt_of_le_of_lt l ?_⟩
  rw [outer_perm p,p.length_eq,List.length_cons]
  have a := outer_all o
  simp only [McKinley.outer,List.map_cons,List.sum_cons,ite_eq_left (within_kingdom c.val.toks)] at a ⊢
  omega

/-- McKinley's Theorem 61. -/
theorem theorem61 (g : N.Good) : ∃ M : State ℕ, M.cuts = [] ∧ Steps N M ∧ M.Good ∧
    M.type.Sublist N.type ∧ ctx M.roots = ctx N.roots := by
  suffices ∀ n (N : State ℕ), N.cuts.length = n → N.Good → ∃ M : State ℕ, M.cuts = [] ∧ Steps N M by
    obtain ⟨M,e,s⟩ := this _ N rfl g
    exact ⟨M,e,s,s.good g,s.closure,s.conclusion⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro N e g
    by_cases x : N.cuts = []
    · exact ⟨N,x,.refl⟩
    obtain ⟨c,h⟩ := exists_minimal g x
    obtain ⟨M,R',-,s,g',-,-,l⟩ := lemma60 g h
    obtain ⟨L,z,t⟩ := ih _ (e ▸ l) M rfl g'
    exact ⟨L,z,s.trans t⟩

/-- With the whole net as region the strategy has only finite runs, and they end exactly
at the nets without cuts. -/
theorem normalizes (g : N.Good) : Acc Runs (N,Set.univ) ∧
    ∀ M R', Run (N,Set.univ) (M,R') → ((¬ ∃ L T, Move R' M L T) ↔ M.cuts = []) := by
  have V : Subnet Set.univ N.vals := subnet_all fun _ _ => trivial
  refine ⟨terminates g V,fun M R' h => ?_⟩
  have u : R' = Set.univ := by
    have mv {N M R'} (h : Move Set.univ N M R') : R' = Set.univ := by
      generalize e : (Set.univ : Set ℕ) = R at h
      induction h with
      | order _ _ ih | turn _ _ ih => exact ih
      | contraction => rw [← e]; rfl
      | _ => rfl
    have : ∀ b : State ℕ × Set ℕ, Run (N,Set.univ) b → b.2 = Set.univ := by
      intro b h
      induction h with
      | refl => rfl
      | @tail b c _ s ih =>
        have s : Move b.2 b.1 c.1 c.2 := s
        rw [ih] at s
        exact mv s
    exact this _ h
  obtain ⟨g',V',-⟩ := h.keeps g V
  rw [stops_iff g' V']
  constructor
  · intro k
    refine List.eq_nil_iff_forall_not_mem.mpr fun c m => k c m fun _ _ => ?_
    change _ ∈ R'
    rw [u]; trivial
  · intro e c m
    change c ∈ M.cuts at m
    rw [e] at m; cases m

end PWS.LKStar.McKinley
