import ProofsWithoutSyntax.LKStarHughesState

/-!
# Steps on tables

A table lists the locations and the edges of numbered links. Every reduction
step is a computation on tables, the one that `scripts/hughes_cut.py` performs.
The steps of a concrete run can therefore be checked by evaluation.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Perm (Addr ASeq)
open Graph (litLabel)

variable {Γ Δ Ω : ASeq} {κ μ : Type} {c : Addr} {x : ℕ} {s t b : Bool} {l : Loc}

/-- Locations and edges of the ends of links numbered by κ. -/
structure Table (κ : Type) where
  loc : Token κ → Loc
  adj : Token κ → Token κ → Bool

/-- The table of the links ψ m. -/
def Table.pick (T : Table κ) (ψ : μ → κ) : Table μ where
  loc := fun u => T.loc (ψ u.1,u.2)
  adj := fun u v => T.adj (ψ u.1,u.2) (ψ v.1,v.2)

namespace Linking

variable {X : Linking Γ} {Y : Linking Δ} {T : Table κ}

/-- The links of X can be numbered such that T is their table. -/
def Shows (X : Linking Γ) (T : Table κ) : Prop :=
  ∃ e : κ ≃ X.ι, (∀ u v, X.C.Adj (e u.1,u.2) (e v.1,v.2) ↔ T.adj u v = true) ∧
    ∀ u, X.loc (e u.1,u.2) = T.loc u

lemma Shows.iso (h : X.Shows T) (k : X.Iso Y) : Y.Shows T := by
  obtain ⟨e,a,b⟩ := h
  obtain ⟨f,p,q⟩ := k
  exact ⟨e.trans f,fun u v => (p (e u.1,u.2) (e v.1,v.2)).symm.trans (a u v),
    fun u => (q (e u.1,u.2)).trans (b u)⟩

/-- A table determines the coupling. -/
theorem shows_iso (h : X.Shows T) (k : Y.Shows T) : X.Iso Y := by
  obtain ⟨e,a,b⟩ := h
  obtain ⟨f,p,q⟩ := k
  refine ⟨e.symm.trans f,fun u v => ?_,fun u => ?_⟩
  · have := a (e.symm u.1,u.2) (e.symm v.1,v.2)
    simp only [Equiv.apply_symm_apply] at this
    exact this.trans (p _ _).symm
  · have := b (e.symm u.1,u.2)
    simp only [Equiv.apply_symm_apply] at this
    exact (q _).trans this.symm

lemma Shows.card [Fintype κ] (h : X.Shows T) : Fintype.card X.ι = Fintype.card κ :=
  (Fintype.card_congr h.choose).symm

/-- Links with distinct codes, numbered by the codes that occur. -/
lemma shows_codes {T : Table μ} (g : X.ι → μ) (inj : Function.Injective g) {ψ : κ → μ}
    (inj' : Function.Injective ψ) (all : ∀ q, (∃ i, g i = q) ↔ ∃ k, ψ k = q)
    (adj : ∀ u v, X.C.Adj u v ↔ T.adj (g u.1,u.2) (g v.1,v.2) = true)
    (loc : ∀ u, X.loc u = T.loc (g u.1,u.2)) : X.Shows (T.pick ψ) := by
  have key (k : κ) : ∃ i, g i = ψ k := (all _).mpr ⟨k,rfl⟩
  choose f hf using key
  have bij : Function.Bijective f := by
    constructor
    · intro k l e
      exact inj' ((hf k).symm.trans ((congrArg g e).trans (hf l)))
    · intro i
      obtain ⟨k,e⟩ := (all _).mp ⟨i,rfl⟩
      exact ⟨k,inj ((hf k).trans e)⟩
  refine ⟨Equiv.ofBijective f bij,fun u v => ?_,fun u => ?_⟩
  · change X.C.Adj (f u.1,u.2) (f v.1,v.2) ↔ T.adj (ψ u.1,u.2) (ψ v.1,v.2) = true
    rw [adj,hf,hf]
  · change X.loc (f u.1,u.2) = T.loc (ψ u.1,u.2)
    rw [loc,hf]

end Linking

/-! ## Literal steps -/

namespace Table

/-- The links after a step at the literal cut c. The host links have no end of
sign !t at c, the guest links none of sign t. inl k is a host link without an
end at c, inr (k,l) the copy of the guest l for a host k with such an end. -/
def Slot (T : Table κ) (c : Addr) (t : Bool) : κ ⊕ κ × κ → Prop
  | .inl k => (T.loc (k,t)).1 ≠ c ∧ (T.loc (k,!t)).1 ≠ c
  | .inr (k,l) => (T.loc (k,t)).1 = c ∧ (T.loc (k,!t)).1 ≠ c ∧ (T.loc (l,t)).1 ≠ c

instance (T : Table κ) (c : Addr) (t : Bool) : DecidablePred (T.Slot c t)
  | .inl _ => inferInstanceAs (Decidable (_ ∧ _))
  | .inr _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The old end that a new end stands for. -/
def source (T : Table κ) (c : Addr) : Token (κ ⊕ κ × κ) → Token κ ⊕ κ × Token κ
  | (.inl k,b) => .inl (k,b)
  | (.inr (k,l),b) => if (T.loc (l,b)).1 = c then .inl (k,b) else .inr (k,(l,b))

/-- Edges among the hosts and inside each copy. -/
def sheet [DecidableEq κ] (T : Table κ) :
    Token κ ⊕ κ × Token κ → Token κ ⊕ κ × Token κ → Bool
  | .inl u, .inl v => T.adj u v
  | .inr (k,u), .inr (l,v) => decide (k = l) && T.adj u v
  | _, _ => false

def literal [DecidableEq κ] (T : Table κ) (c : Addr) : Table (κ ⊕ κ × κ) where
  loc := fun u => Sum.elim T.loc (fun q => T.loc q.2) (T.source c u)
  adj := fun u v => T.sheet (T.source c u) (T.source c v)

end Table

lemma strip_root (c : Addr) (l : Loc) : (strip c l).1 = l.1 := by
  unfold strip
  split
  · next h => exact h.symm
  · rfl

lemma strip_off (h : l.1 ≠ c) : strip c l = l := ite_eq_right h

namespace Linking

variable {X : Linking Γ} {T : Table κ} {ψ : μ → κ ⊕ κ × κ}

lemma insert_shows [DecidableEq κ] {H : Linking Γ} {G : Linking Δ} (f : Facing Γ Δ Ω c c x t)
    (p : H.ι → κ) (q : G.ι → κ) (pi : Function.Injective p) (qi : Function.Injective q)
    (hp : ∀ k, (∃ i, p i = k) ↔ (T.loc (k,!t)).1 ≠ c)
    (hq : ∀ k, (∃ i, q i = k) ↔ (T.loc (k,t)).1 ≠ c)
    (ah : ∀ u v, H.C.Adj u v ↔ T.adj (p u.1,u.2) (p v.1,v.2) = true)
    (ag : ∀ u v, G.C.Adj u v ↔ T.adj (q u.1,u.2) (q v.1,v.2) = true)
    (rh : ∀ u, (H.loc u).1 = (T.loc (p u.1,u.2)).1)
    (rg : ∀ u, (G.loc u).1 = (T.loc (q u.1,u.2)).1)
    (lh : ∀ u, (H.loc u).1 ≠ c → H.loc u = T.loc (p u.1,u.2))
    (lg : ∀ u, (G.loc u).1 ≠ c → G.loc u = T.loc (q u.1,u.2))
    (inj : Function.Injective ψ) (all : ∀ q, T.Slot c t q ↔ ∃ m, ψ m = q) :
    (H.insert G f).Shows ((T.literal c).pick ψ) := by
  let g : (H.insert G f).ι → κ ⊕ κ × κ := Sum.map (fun k => p k.val) fun k => (p k.1.val,q k.2)
  let m : Token H.ι ⊕ H.hits c t × Token G.ι → Token κ ⊕ κ × Token κ :=
    Sum.map (fun u => (p u.1,u.2)) fun u => (p u.1.val,(q u.2.1,u.2.2))
  have off (k : H.ι) : (H.loc (k,!t)).1 ≠ c := fun e => by
    have := (H.over_literal f.first e).2
    cases t <;> simp at this
  have src (w : Token (H.insert G f).ι) :
      T.source c (g w.1,w.2) = m (origin G (H.hits c t) c w) := by
    obtain ⟨k|⟨k,l⟩,b⟩ := w
    · rfl
    · change (if (T.loc (q l,b)).1 = c then _ else _) = m (if (G.loc (l,b)).1 = c then _ else _)
      rw [rg (l,b)]
      split <;> rfl
  refine shows_codes g ?_ inj (fun z => Iff.trans ?_ (all z)) (fun u v => ?_) fun w => ?_
  · rintro (k|⟨k,l⟩) (k'|⟨k',l'⟩) e
    · exact congrArg Sum.inl (Subtype.ext (pi (Sum.inl.inj e)))
    · cases e
    · cases e
    · have e := Sum.inr.inj e
      exact congrArg Sum.inr (Prod.ext (Subtype.ext (pi (congrArg Prod.fst e)))
        (qi (congrArg Prod.snd e)))
  · constructor
    · rintro ⟨k|⟨k,l⟩,rfl⟩
      · exact ⟨fun e => k.property ((rh (k.val,t)).trans e),(hp _).mp ⟨_,rfl⟩⟩
      · exact ⟨(rh (k.val,t)).symm.trans k.property,(hp _).mp ⟨_,rfl⟩,(hq _).mp ⟨_,rfl⟩⟩
    · rcases z with k|⟨k,l⟩
      · rintro ⟨a,b⟩
        obtain ⟨i,rfl⟩ := (hp _).mpr b
        exact ⟨.inl ⟨i,fun e => a ((rh (i,t)).symm.trans e)⟩,rfl⟩
      · rintro ⟨a,b,d⟩
        obtain ⟨i,rfl⟩ := (hp _).mpr b
        obtain ⟨j,rfl⟩ := (hq _).mpr d
        exact ⟨.inr (⟨i,(rh (i,t)).trans a⟩,j),rfl⟩
  · change (sheet H G (H.hits c t)).Adj _ _ ↔ T.sheet _ _ = true
    rw [src,src]
    generalize origin G (H.hits c t) c u = a
    generalize origin G (H.hits c t) c v = b
    rcases a with a|⟨k,a⟩ <;> rcases b with b|⟨n,b⟩
    · exact ah a b
    · exact iff_of_false (fun h => h) Bool.false_ne_true
    · exact iff_of_false (fun h => h) Bool.false_ne_true
    · change k = n ∧ G.C.Adj a b ↔ (decide (p k.val = p n.val) && _) = true
      rw [Bool.and_eq_true,decide_eq_true_iff,ag a b,pi.eq_iff,Subtype.val_injective.eq_iff]
  · change Sum.elim H.loc (fun q => G.loc q.2) (origin G (H.hits c t) c w) =
      Sum.elim T.loc (fun q => T.loc q.2) (T.source c (g w.1,w.2))
    rw [src]
    obtain ⟨k|⟨k,l⟩,b⟩ := w
    · refine lh (k.val,b) ?_
      by_cases e : b = t
      · subst e; exact k.property
      · obtain rfl : b = !t := by cases b <;> cases t <;> simp_all
        exact off _
    · by_cases e : (G.loc (l,b)).1 = c
      · have o := origin_moved (v:=(l,b)) k e
        obtain rfl : b = !t := (G.over_literal f.second e).2
        exact (congrArg (Sum.elim H.loc fun w : H.hits c t × Token G.ι => G.loc w.2) o).trans
          ((lh (k.val,!t) (off _)).trans
          (congrArg (fun z => Sum.elim T.loc (fun w : κ × Token κ => T.loc w.2) (m z)) o).symm)
      · have o := origin_kept (v:=(l,b)) k e
        exact (congrArg (Sum.elim H.loc fun w : H.hits c t × Token G.ι => G.loc w.2) o).trans
          ((lg (l,b) e).trans
          (congrArg (fun z => Sum.elim T.loc (fun w : κ × Token κ => T.loc w.2) (m z)) o).symm)

/-- A link avoids one conjunct of a literal cut if its end of that sign lies
elsewhere. -/
lemma avoids_literal (X : Linking Γ) (h : Γ c = some (conj (lit x s) (lit x (!s)))) (k : X.ι) :
    k ∈ X.avoids c b ↔ (X.loc (k,cond b (!s) s)).1 ≠ c := by
  have sign {r : Bool} (e : (X.loc (k,r)).1 = c) :
      ∃ b', (X.loc (k,r)).2 = [b'] ∧ r = cond b' (!s) s := by
    obtain ⟨p,l,t⟩ := (X.leaf (k,r)).at_root h e
    obtain ⟨b',q,rfl,t⟩ := spot_conj.mp t
    rw [l]
    cases q with
    | cons => cases b' <;> exact t.elim
    | nil =>
      refine ⟨b',rfl,?_⟩
      cases b' <;> cases s <;> cases r <;> simp [Spot,litLabel] at t ⊢
  constructor
  · intro m e
    obtain ⟨b',p,r⟩ := sign e
    have : b' = b := by cases b <;> cases b' <;> cases s <;> simp at r ⊢
    exact m _ ⟨e,[],by rw [p,this]⟩
  · rintro n r ⟨e,q,f⟩
    obtain ⟨b',p,d⟩ := sign e
    have : b' = b := (List.cons.inj (p.symm.trans f)).1
    subst this
    subst d
    exact n e

/-- One literal step on tables. The side decides which sign the hosts have at c. -/
theorem Shows.literal [DecidableEq κ] (h : X.Shows T)
    (k : Γ c = some (conj (lit x s) (lit x (!s)))) (side : Bool) (inj : Function.Injective ψ)
    (all : ∀ q, T.Slot c (cond side (!s) s) q ↔ ∃ m, ψ m = q) :
    (X.literal k side).Shows ((T.literal c).pick ψ) := by
  obtain ⟨e,a,l⟩ := h
  have adj (u v) : X.C.Adj u v ↔ T.adj (e.symm u.1,u.2) (e.symm v.1,v.2) = true := by
    rw [← a,e.apply_symm_apply,e.apply_symm_apply]
  have loc (u) : X.loc u = T.loc (e.symm u.1,u.2) := by rw [← l,e.apply_symm_apply]
  have num (b : Bool) : Function.Injective fun i : (X.project k b).ι => e.symm i.val :=
    e.symm.injective.comp Subtype.val_injective
  have rng (b : Bool) (n : κ) : (∃ i : (X.project k b).ι, e.symm i.val = n) ↔
      (T.loc (n,cond (!b) (!s) s)).1 ≠ c := by
    rw [← l,← X.avoids_literal k]
    exact ⟨fun ⟨i,f⟩ => f ▸ (e.apply_symm_apply i.val).symm ▸ i.property,
      fun m => ⟨⟨e n,m⟩,e.symm_apply_apply n⟩⟩
  have root (b : Bool) (u) : ((X.project k b).loc u).1 = (T.loc (e.symm u.1.val,u.2)).1 :=
    (strip_root c _).trans (congrArg Prod.fst (loc (u.1.val,u.2)))
  have place (b : Bool) (u) (n : ((X.project k b).loc u).1 ≠ c) :
      (X.project k b).loc u = T.loc (e.symm u.1.val,u.2) :=
    (strip_off ((strip_root c _).symm.trans_ne n)).trans (loc (u.1.val,u.2))
  cases side
  · exact insert_shows facing_first _ _ (num false) (num true) (rng false) (rng true)
      (fun u v => adj (u.1.val,u.2) (v.1.val,v.2)) (fun u v => adj (u.1.val,u.2) (v.1.val,v.2))
      (root false) (root true) (place false) (place true) inj all
  · refine insert_shows facing_second _ _ (num true) (num false) ?_ (rng false)
      (fun u v => adj (u.1.val,u.2) (v.1.val,v.2)) (fun u v => adj (u.1.val,u.2) (v.1.val,v.2))
      (root true) (root false) (place true) (place false) inj all
    intro n
    rw [Bool.not_not]
    exact rng true n

end Linking

/-! ## Compound steps -/

/-- The path p leads from the root c to a part of the formula with the leaf l. -/
def Below (c : Addr) (p : Path) (l : Loc) : Prop := l.1 = c ∧ p <+: l.2

instance (c : Addr) (p : Path) : DecidablePred (Below c p) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

lemma below_under : Below c [b] l ↔ Under c b l :=
  and_congr_right fun _ => ⟨fun ⟨p,e⟩ => ⟨p,e.symm⟩,fun ⟨p,e⟩ => ⟨p,e.symm⟩⟩

/-- The new place of a leaf when c is replaced by its two children. -/
def move (c : Addr) (l : Loc) : Loc :=
  if l.1 = c then match l.2 with
    | a :: b :: p => ((if b then 1 else 0) :: c,a :: p)
    | _ => l
  else l

lemma move_at (c : Addr) (a b : Bool) (p : Path) :
    move c (c,a :: b :: p) = ((if b then 1 else 0) :: c,a :: p) := by simp [move]

lemma move_off (e : l.1 ≠ c) : move c l = l := by simp [move,e]

namespace Table

/-- The links after a step at the compound cut c, whose disjunction is the
conjunct o. The mark none stands for the projection to the disjunction and
some b for the projection to the part b of the opposite conjunction. -/
def Part (T : Table κ) (c : Addr) (o : Bool) : κ × Option Bool → Prop
  | (k,none) => ∀ r, ¬ Below c [!o] (T.loc (k,r))
  | (k,some b) => ∀ r, ¬ Below c [o] (T.loc (k,r)) ∧ ¬ Below c [!o,!b] (T.loc (k,r))

instance (T : Table κ) (c : Addr) (o : Bool) : DecidablePred (T.Part c o)
  | (_,none) => inferInstanceAs (Decidable (∀ _, _))
  | (_,some _) => inferInstanceAs (Decidable (∀ _, _))

/-- Edges inside each part, and between all ends at one of the new cuts. -/
def compound (T : Table κ) (c : Addr) : Table (κ × Option Bool) where
  loc := fun u => move c (T.loc (u.1.1,u.2))
  adj := fun u v => if u.1.2 = v.1.2 then T.adj (u.1.1,u.2) (v.1.1,v.2) else
    decide ((move c (T.loc (u.1.1,u.2))).1 = (move c (T.loc (v.1.1,v.2))).1 ∧
      ((move c (T.loc (u.1.1,u.2))).1 = 0 :: c ∨ (move c (T.loc (u.1.1,u.2))).1 = 1 :: c))

end Table

lemma plant_same (i : Addr) (b : Bool) (l : Loc) : (plant i i b l).1 = l.1 := by
  unfold plant
  split
  · next h => exact h.symm
  · rfl

/-- The root at the new cut b. -/
abbrev child (c : Addr) (b : Bool) : Addr := (if b then 1 else 0) :: c

/-- Outside the cut, and not at one of the new cuts. -/
def Away (c : Addr) (l : Loc) : Prop := l.1 ≠ c ∧ ∀ b, l.1 ≠ child c b

/-- The leaves below a compound cut are at least two steps deep. -/
def Deep (c : Addr) (l : Loc) : Prop := Away c l ∨ ∃ u v r, l = (c,u :: v :: r)

lemma deep_leaf {F : Formula} {a : Atom ℕ} (f : Fresh Γ c) (h : Γ c = some F)
    (two : ∀ p a, Spot F p a → ∃ u v r, p = u :: v :: r) (k : Leaf Γ l a) : Deep c l := by
  by_cases e : l.1 = c
  · obtain ⟨p,rfl,t⟩ := k.at_root h e
    obtain ⟨u,v,r,rfl⟩ := two p a t
    exact .inr ⟨u,v,r,rfl⟩
  · exact .inl ⟨e,fun b => by cases b; exacts [(f.off k.live).1,(f.off k.live).2]⟩

/-- Places in the projection to the disjunction, which is the conjunct o. -/
lemma open_place {o : Bool} (d : Deep c l) (n : ¬ Under c (!o) l) :
    (Away c l ∧ unpar c (strip c l) = l ∧ move c l = l) ∨
      ∃ v r, unpar c (strip c l) = (child c v,r) ∧ move c l = (child c v,o :: r) := by
  rcases d with a|⟨u,v,r,rfl⟩
  · exact .inl ⟨a,by rw [strip_off a.1,unpar_off a.1],move_off a.1⟩
  · obtain rfl : u = o := by
      by_contra e
      exact n ⟨rfl,v :: r,by cases u <;> cases o <;> simp_all⟩
    refine .inr ⟨v,r,?_,move_at _ _ _ _⟩
    rw [show strip c (c,u :: v :: r) = (c,v :: r) by simp [strip],unpar_at]

/-- Places in the projection to the part b of the opposite conjunction. -/
lemma part_place {o : Bool} (d : Deep c l) (n : ¬ Under c o l)
    (m : ¬ Under c (!b) (strip c l)) : (Away c l ∧ strip c (strip c l) = l ∧ move c l = l) ∨
      ∃ r, strip c (strip c l) = (c,r) ∧ move c l = (child c b,(!o) :: r) := by
  rcases d with a|⟨u,v,r,rfl⟩
  · exact .inl ⟨a,by rw [strip_off a.1,strip_off a.1],move_off a.1⟩
  · obtain rfl : u = !o := by
      by_contra e
      exact n ⟨rfl,v :: r,by cases u <;> cases o <;> simp_all⟩
    have k : strip c (c,(!o) :: v :: r) = (c,v :: r) := by simp [strip]
    rw [k] at m ⊢
    obtain rfl : v = b := by
      by_contra e
      exact m ⟨rfl,r,by cases v <;> cases b <;> simp_all⟩
    exact .inr ⟨r,by simp [strip],move_at _ _ _ _⟩

lemma open_root {o : Bool} (d : Deep c l) (n : ¬ Under c (!o) l) :
    (unpar c (strip c l)).1 = (move c l).1 := by
  rcases open_place d n with ⟨_,a,b⟩|⟨v,r,a,b⟩ <;> rw [a,b]

lemma open_plant {o : Bool} (d : Deep c l) (n : ¬ Under c (!o) l) :
    plant (1 :: c) (1 :: c) o (plant (0 :: c) (0 :: c) o (unpar c (strip c l))) = move c l := by
  rcases open_place d n with ⟨h,a,b⟩|⟨v,r,a,b⟩ <;> rw [a,b]
  · rw [plant_off (i:=0 :: c) (h.2 false),plant_off (i:=1 :: c) (h.2 true)]
  · cases v <;> simp [plant]

lemma part_root {o : Bool} (d : Deep c l) (n : ¬ Under c o l) (m : ¬ Under c (!b) (strip c l)) :
    ((strip c (strip c l)).1 = c ↔ (move c l).1 = child c b) ∧ (move c l).1 ≠ child c !b := by
  rcases part_place d n m with ⟨h,a,e⟩|⟨r,a,e⟩ <;> rw [a,e]
  · exact ⟨iff_of_false h.1 (h.2 b),h.2 _⟩
  · exact ⟨iff_of_true rfl rfl,by cases b <;> simp⟩

lemma part_plant {o : Bool} (d : Deep c l) (n : ¬ Under c o l) (m : ¬ Under c (!b) (strip c l)) :
    plant c (child c b) (!o) (strip c (strip c l)) = move c l := by
  rcases part_place d n m with ⟨h,a,e⟩|⟨r,a,e⟩ <;> rw [a,e]
  · rw [plant_off h.1]
  · rw [plant_at]

/-- A link belongs to that projection if it has no end below the other parts. -/
lemma below_two {o : Bool} (d : Deep c l) (n : ¬ Under c o l) :
    Under c (!b) (strip c l) ↔ Below c [!o,!b] l := by
  rcases d with a|⟨u,v,r,rfl⟩
  · rw [strip_off a.1]
    exact iff_of_false (fun h => a.1 h.1) (fun h => a.1 h.1)
  · obtain rfl : u = !o := by
      by_contra e
      exact n ⟨rfl,v :: r,by cases u <;> cases o <;> simp_all⟩
    rw [show strip c (c,(!o) :: v :: r) = (c,v :: r) by simp [strip]]
    constructor
    · rintro ⟨_,q,e⟩
      obtain ⟨rfl,rfl⟩ := List.cons.inj e
      exact ⟨rfl,r,rfl⟩
    · rintro ⟨_,q,e⟩
      exact ⟨rfl,r,by rw [(List.cons.inj (List.cons.inj e).2).1]⟩

lemma same_child {a d : Addr} (b : Bool) (n : d ≠ child c !b) :
    a = child c b ∧ d = child c b ↔ a = d ∧ (a = 0 :: c ∨ a = 1 :: c) := by
  constructor
  · rintro ⟨rfl,rfl⟩
    exact ⟨rfl,by cases b; exacts [.inl rfl,.inr rfl]⟩
  · rintro ⟨rfl,rfl|rfl⟩ <;> cases b <;> first | exact ⟨rfl,rfl⟩ | exact (n rfl).elim

namespace Linking

variable {X : Linking Γ} {T : Table κ} {ψ : μ → κ × Option Bool} {A₀ A₁ B₀ B₁ : Formula}

/-- The common part of both orders of a compound step. The links of Z are links
of X with a mark. -/
lemma compound_shows (h : X.Shows T) (d : ∀ u, Deep c (X.loc u)) {Z : Linking Ω} {o : Bool}
    (g : Z.ι → X.ι × Option Bool) (gi : Function.Injective g)
    (rng₀ : ∀ i, (∃ z, g z = (i,none)) ↔ i ∈ X.avoids c (!o))
    (rng₁ : ∀ i b, (∃ z, g z = (i,some b)) ↔
      i ∈ X.avoids c o ∧ ∀ r, ¬ Under c (!b) (strip c (X.loc (i,r))))
    (loc : ∀ u, Z.loc u = move c (X.loc ((g u.1).1,u.2)))
    (inside : ∀ u v, (g u.1).2 = (g v.1).2 →
      (Z.C.Adj u v ↔ X.C.Adj ((g u.1).1,u.2) ((g v.1).1,v.2)))
    (between : ∀ u v, (g u.1).2 ≠ (g v.1).2 → (Z.C.Adj u v ↔
      (Z.loc u).1 = (Z.loc v).1 ∧ ((Z.loc u).1 = 0 :: c ∨ (Z.loc u).1 = 1 :: c)))
    (inj : Function.Injective ψ) (all : ∀ q, T.Part c o q ↔ ∃ m, ψ m = q) :
    Z.Shows ((T.compound c).pick ψ) := by
  obtain ⟨e,adj,l⟩ := h
  have adj (u v) : X.C.Adj u v ↔ T.adj (e.symm u.1,u.2) (e.symm v.1,v.2) = true := by
    rw [← adj,e.apply_symm_apply,e.apply_symm_apply]
  have at_ (u) : X.loc u = T.loc (e.symm u.1,u.2) := by rw [← l,e.apply_symm_apply]
  have place (u : Token Z.ι) : Z.loc u = move c (T.loc (e.symm (g u.1).1,u.2)) :=
    (loc u).trans (congrArg _ (at_ _))
  refine shows_codes (fun z => (e.symm (g z).1,(g z).2)) (fun a b k => gi (Prod.ext
    (e.symm.injective (congrArg Prod.fst k)) (congrArg Prod.snd k :))) inj
    (fun q => Iff.trans ?_ (all q)) (fun u v => ?_) place
  · obtain ⟨n,m⟩ := q
    have back : (∃ z, (e.symm (g z).1,(g z).2) = (n,m)) ↔ ∃ z, g z = (e n,m) := by
      refine exists_congr fun z => ?_
      rw [Prod.ext_iff,Prod.ext_iff]
      exact and_congr_left fun _ => e.symm_apply_eq
    refine back.trans ?_
    rcases m with _|b
    · refine (rng₀ _).trans (forall_congr' fun r => not_congr ?_)
      rw [← l (n,r)]
      exact below_under.symm
    · refine (rng₁ _ b).trans ?_
      change _ ↔ ∀ r, ¬ Below c [o] (T.loc (n,r)) ∧ ¬ Below c [!o,!b] (T.loc (n,r))
      rw [forall_and]
      refine and_congr_right_iff.mpr ?_ |>.trans (and_congr_left fun _ => ?_)
      · exact fun a => forall_congr' fun r => not_congr (by
          rw [← l (n,r)]; exact below_two (d _) (a r))
      · exact forall_congr' fun r => not_congr (by rw [← l (n,r)]; exact below_under.symm)
  · change _ ↔ (if (g u.1).2 = (g v.1).2 then _ else decide _) = true
    split
    · next h => exact (inside u v h).trans (adj _ _)
    · next h =>
      rw [decide_eq_true_iff,← place,← place]
      exact between u v h

lemma cross_symm {a d : Addr} : a = d ∧ (a = 0 :: c ∨ a = 1 :: c) ↔
    d = a ∧ (d = 0 :: c ∨ d = 1 :: c) :=
  ⟨fun ⟨h,k⟩ => ⟨h.symm,h ▸ k⟩,fun ⟨h,k⟩ => ⟨h.symm,h ▸ k⟩⟩

/-- The step (A₀ ∨ A₁) ⩓ (B₀ ∧ B₁) on tables. -/
theorem Shows.reduceOr (h : X.Shows T) (f : Fresh Γ c)
    (k : Γ c = some (conj (disj A₀ A₁) (conj B₀ B₁))) (inj : Function.Injective ψ)
    (all : ∀ q, T.Part c false q ↔ ∃ m, ψ m = q) :
    (X.reduceOr f k).Shows ((T.compound c).pick ψ) := by
  have two (p : Path) (a : Atom ℕ) (t : Spot (conj (disj A₀ A₁) (conj B₀ B₁)) p a) :
      ∃ u v r, p = u :: v :: r := by
    obtain ⟨u,q,rfl,t⟩ := spot_conj.mp t
    cases u
    · obtain ⟨v,r,rfl,_⟩ := (spot_disj (A:=A₀) (B:=A₁)).mp t; exact ⟨_,_,_,rfl⟩
    · obtain ⟨v,r,rfl,_⟩ := (spot_conj (A:=B₀) (B:=B₁)).mp t; exact ⟨_,_,_,rfl⟩
  have d (u : Token X.ι) := deep_leaf f k two (X.leaf u)
  let O := X.opened f k false rfl
  let P (b : Bool) := (X.project k true).project (A:=B₀) (B:=B₁) (update_self_eq _) b
  let g : (X.reduceOr f k).ι → X.ι × Option Bool :=
    Sum.elim (Sum.elim (fun i => (i.val.val,none)) fun i => (i.val.val,some false))
      fun i => (i.val.val,some true)
  have loc (u : Token (X.reduceOr f k).ι) :
      (X.reduceOr f k).loc u = move c (X.loc ((g u.1).1,u.2)) := by
    obtain ⟨(i|i)|i,r⟩ := u
    · exact open_plant (d _) (i.val.property r)
    · have e := part_plant (b:=false) (d _) (i.val.property r) (i.property r)
      exact (plant_off fun q => (part_root (b:=false) (d _) (i.val.property r) (i.property r)).2
        ((congrArg Prod.fst e).symm.trans q)).trans e
    · exact part_plant (b:=true) (d _) (i.val.property r) (i.property r)
  have root (w : Token (O.ι ⊕ (P false).ι)) :
      ((O.conjoin (P false) (plant_low (B₀:=B₀) false)
        (plant_into (A:=A₀) (B:=B₀) f true split_low (.inl rfl) _)).loc w).1 =
        ((X.reduceOr f k).loc (.inl w.1,w.2)).1 := (plant_same _ _ _).symm
  have ports (b : Bool) (i : (P b).ι) (r : Bool) :=
    part_root (b:=b) (d _) (i.val.property r) (i.property r)
  have last (w : Token (O.ι ⊕ (P false).ι)) (j : (P true).ι) (r : Bool) :
      (X.reduceOr f k).C.Adj (.inl w.1,w.2) (.inr j,r) ↔
        ((X.reduceOr f k).loc (.inl w.1,w.2)).1 = ((X.reduceOr f k).loc (.inr j,r)).1 ∧
          (((X.reduceOr f k).loc (.inl w.1,w.2)).1 = 0 :: c ∨
            ((X.reduceOr f k).loc (.inl w.1,w.2)).1 = 1 :: c) := by
    refine Iff.trans (and_congr (iff_of_eq (congrArg (· = 1 :: c) (root w))) ?_)
      (same_child true ?_)
    · rw [loc]; exact (ports true j r).1
    · rw [loc]; exact (ports true j r).2
  have first (i : O.ι) (j : (P false).ι) (r r' : Bool) :
      (X.reduceOr f k).C.Adj (.inl (.inl i),r) (.inl (.inr j),r') ↔
        ((X.reduceOr f k).loc (.inl (.inl i),r)).1 = ((X.reduceOr f k).loc (.inl (.inr j),r')).1 ∧
          (((X.reduceOr f k).loc (.inl (.inl i),r)).1 = 0 :: c ∨
            ((X.reduceOr f k).loc (.inl (.inl i),r)).1 = 1 :: c) := by
    refine Iff.trans (and_congr (iff_of_eq (congrArg (· = 0 :: c) ?_)) ?_) (same_child false ?_)
    · rw [loc]; exact open_root (d _) (i.val.property r)
    · rw [loc]; exact (ports false j r').1
    · rw [loc]; exact (ports false j r').2
  refine compound_shows h d g ?_ ?_ ?_ loc ?_ ?_ inj all
  · rintro ((i|i)|i) ((j|j)|j) e <;> cases (congrArg Prod.snd e : _ = _) <;>
      cases Subtype.ext (Subtype.ext (congrArg Prod.fst e)) <;> rfl
  · intro i
    constructor
    · rintro ⟨(z|z)|z,e⟩ <;> cases e
      exact z.val.property
    · exact fun m => ⟨.inl (.inl ⟨⟨i,m⟩,trivial⟩),rfl⟩
  · intro i b
    constructor
    · rintro ⟨(z|z)|z,e⟩ <;> cases e
      · exact ⟨z.val.property,z.property⟩
      · exact ⟨z.val.property,z.property⟩
    · rintro ⟨m,n⟩
      cases b
      · exact ⟨.inl (.inr ⟨⟨i,m⟩,n⟩),rfl⟩
      · exact ⟨.inr ⟨⟨i,m⟩,n⟩,rfl⟩
  · rintro ⟨(i|i)|i,r⟩ ⟨(j|j)|j,r'⟩ e
    · exact Iff.rfl
    · cases e
    · cases e
    · cases e
    · exact Iff.rfl
    · cases e
    · cases e
    · cases e
    · exact Iff.rfl
  · rintro ⟨(i|i)|i,r⟩ ⟨(j|j)|j,r'⟩ e
    · exact (e rfl).elim
    · exact first i j r r'
    · exact last (.inl i,r) j r'
    · exact (SimpleGraph.adj_comm _ _ _).trans ((first j i r' r).trans cross_symm)
    · exact (e rfl).elim
    · exact last (.inr i,r) j r'
    · exact (SimpleGraph.adj_comm _ _ _).trans ((last (.inl j,r') i r).trans cross_symm)
    · exact (SimpleGraph.adj_comm _ _ _).trans ((last (.inr j,r') i r).trans cross_symm)
    · exact (e rfl).elim

/-- The step (A₀ ∧ A₁) ⩓ (B₀ ∨ B₁) on tables. -/
theorem Shows.reduceAnd (h : X.Shows T) (f : Fresh Γ c)
    (k : Γ c = some (conj (conj A₀ A₁) (disj B₀ B₁))) (inj : Function.Injective ψ)
    (all : ∀ q, T.Part c true q ↔ ∃ m, ψ m = q) :
    (X.reduceAnd f k).Shows ((T.compound c).pick ψ) := by
  have two (p : Path) (a : Atom ℕ) (t : Spot (conj (conj A₀ A₁) (disj B₀ B₁)) p a) :
      ∃ u v r, p = u :: v :: r := by
    obtain ⟨u,q,rfl,t⟩ := spot_conj.mp t
    cases u
    · obtain ⟨v,r,rfl,_⟩ := (spot_conj (A:=A₀) (B:=A₁)).mp t; exact ⟨_,_,_,rfl⟩
    · obtain ⟨v,r,rfl,_⟩ := (spot_disj (A:=B₀) (B:=B₁)).mp t; exact ⟨_,_,_,rfl⟩
  have d (u : Token X.ι) := deep_leaf f k two (X.leaf u)
  let O := X.opened f k true rfl
  let P (b : Bool) := (X.project k false).project (A:=A₀) (B:=A₁) (update_self_eq _) b
  let g : (X.reduceAnd f k).ι → X.ι × Option Bool :=
    Sum.elim (fun i => (i.val.val,some true))
      (Sum.elim (fun i => (i.val.val,some false)) fun i => (i.val.val,none))
  have loc (u : Token (X.reduceAnd f k).ι) :
      (X.reduceAnd f k).loc u = move c (X.loc ((g u.1).1,u.2)) := by
    obtain ⟨i|(i|i),r⟩ := u
    · exact part_plant (b:=true) (d _) (i.val.property r) (i.property r)
    · have e := part_plant (b:=false) (d _) (i.val.property r) (i.property r)
      exact (plant_off fun q => (part_root (b:=false) (d _) (i.val.property r) (i.property r)).2
        ((congrArg Prod.fst e).symm.trans q)).trans e
    · exact open_plant (d _) (i.val.property r)
  have root (w : Token ((P false).ι ⊕ O.ι)) :
      (((P false).conjoin O (plant_into (A:=A₀) (B:=B₀) f false split_low (.inl rfl) _)
        (plant_low (A₀:=A₀) true)).loc w).1 =
        ((X.reduceAnd f k).loc (.inr w.1,w.2)).1 := (plant_same _ _ _).symm
  have ports (b : Bool) (i : (P b).ι) (r : Bool) :=
    part_root (b:=b) (d _) (i.val.property r) (i.property r)
  have last (w : Token ((P false).ι ⊕ O.ι)) (j : (P true).ι) (r : Bool) :
      (X.reduceAnd f k).C.Adj (.inr w.1,w.2) (.inl j,r) ↔
        ((X.reduceAnd f k).loc (.inr w.1,w.2)).1 = ((X.reduceAnd f k).loc (.inl j,r)).1 ∧
          (((X.reduceAnd f k).loc (.inr w.1,w.2)).1 = 0 :: c ∨
            ((X.reduceAnd f k).loc (.inr w.1,w.2)).1 = 1 :: c) := by
    refine (and_comm (a:=((P true).loc (j,r)).1 = c)).trans (Iff.trans (and_congr (iff_of_eq
      (congrArg (· = 1 :: c) (root w))) ?_) (same_child true ?_))
    · rw [loc]; exact (ports true j r).1
    · rw [loc]; exact (ports true j r).2
  have first (i : O.ι) (j : (P false).ι) (r r' : Bool) :
      (X.reduceAnd f k).C.Adj (.inr (.inr i),r) (.inr (.inl j),r') ↔
        ((X.reduceAnd f k).loc (.inr (.inr i),r)).1 =
          ((X.reduceAnd f k).loc (.inr (.inl j),r')).1 ∧
          (((X.reduceAnd f k).loc (.inr (.inr i),r)).1 = 0 :: c ∨
            ((X.reduceAnd f k).loc (.inr (.inr i),r)).1 = 1 :: c) := by
    refine (and_comm (a:=((P false).loc (j,r')).1 = c)).trans (Iff.trans (and_congr (iff_of_eq
      (congrArg (· = 0 :: c) ?_)) ?_) (same_child false ?_))
    · rw [loc]; exact open_root (d _) (i.val.property r)
    · rw [loc]; exact (ports false j r').1
    · rw [loc]; exact (ports false j r').2
  refine compound_shows h d g ?_ ?_ ?_ loc ?_ ?_ inj all
  · rintro (i|(i|i)) (j|(j|j)) e <;> cases (congrArg Prod.snd e : _ = _) <;>
      cases Subtype.ext (Subtype.ext (congrArg Prod.fst e)) <;> rfl
  · intro i
    constructor
    · rintro ⟨z|(z|z),e⟩ <;> cases e
      exact z.val.property
    · exact fun m => ⟨.inr (.inr ⟨⟨i,m⟩,trivial⟩),rfl⟩
  · intro i b
    constructor
    · rintro ⟨z|(z|z),e⟩ <;> cases e
      · exact ⟨z.val.property,z.property⟩
      · exact ⟨z.val.property,z.property⟩
    · rintro ⟨m,n⟩
      cases b
      · exact ⟨.inr (.inl ⟨⟨i,m⟩,n⟩),rfl⟩
      · exact ⟨.inl ⟨⟨i,m⟩,n⟩,rfl⟩
  · rintro ⟨i|(i|i),r⟩ ⟨j|(j|j),r'⟩ e
    · exact Iff.rfl
    · cases e
    · cases e
    · cases e
    · exact Iff.rfl
    · cases e
    · cases e
    · cases e
    · exact Iff.rfl
  · rintro ⟨i|(i|i),r⟩ ⟨j|(j|j),r'⟩ e
    · exact (e rfl).elim
    · exact (SimpleGraph.adj_comm _ _ _).trans ((last (.inl j,r') i r).trans cross_symm)
    · exact (SimpleGraph.adj_comm _ _ _).trans ((last (.inr j,r') i r).trans cross_symm)
    · exact last (.inl i,r) j r'
    · exact (e rfl).elim
    · exact (SimpleGraph.adj_comm _ _ _).trans ((first j i r' r).trans cross_symm)
    · exact last (.inr i,r) j r'
    · exact first i j r r'
    · exact (e rfl).elim

/-- Deleting links from a table. -/
lemma Shows.keep {φ : μ → κ} (h : X.Shows T) (inj : Function.Injective φ) {K : Set X.ι}
    (all : ∀ i ∈ K, ∃ m, h.choose (φ m) = i) (sub : ∀ m, h.choose (φ m) ∈ K) :
    (X.keep K).Shows (T.pick φ) := by
  have bij : Function.Bijective fun m => (⟨h.choose (φ m),sub m⟩ : K) := by
    constructor
    · exact fun m n e => inj (h.choose.injective (congrArg Subtype.val e))
    · rintro ⟨i,k⟩
      obtain ⟨m,e⟩ := all i k
      exact ⟨m,Subtype.ext e⟩
  exact ⟨Equiv.ofBijective _ bij,fun u v => h.choose_spec.1 (φ u.1,u.2) (φ v.1,v.2),
    fun u => h.choose_spec.2 (φ u.1,u.2)⟩

end Linking

/-! ## Steps of states -/

section Steps

open Linking

variable {S S' : State} {T : Table κ} {A B : Formula}

/-- A step at a literal cut, with the possible tables for its result. -/
theorem Cut.shows_literal [DecidableEq κ] (r : Cut S c S') (h : S.X.Shows T)
    (k : S.Γ c = some (conj (lit x s) (lit x (!s)))) :
    S'.Γ = Function.update S.Γ c none ∧ S'.cuts = S.cuts.erase c ∧
      ∃ side : Bool, ∀ {μ : Type} {ψ : μ → κ ⊕ κ × κ}, Function.Injective ψ →
        (∀ q, T.Slot c (cond side (!s) s) q ↔ ∃ m, ψ m = q) →
          S'.X.Shows ((T.literal c).pick ψ) := by
  cases r with
  | orAnd A B f k' => rw [k] at k'; cases k'
  | andOr A B f k' => rw [k] at k'; cases k'
  | literal y b side k' out cuts iso =>
    have e := Option.some.inj (k.symm.trans k')
    cases e
    exact ⟨out,cuts,side,fun inj all => (h.literal k side inj all).iso iso⟩

/-- A step at a cut with the disjunction on the left. -/
theorem Cut.shows_or {ψ : μ → κ × Option Bool} (r : Cut S c S') (h : S.X.Shows T)
    (k : S.Γ c = some (conj (disj A B) (conj A.dual B.dual))) (inj : Function.Injective ψ)
    (all : ∀ q, T.Part c false q ↔ ∃ m, ψ m = q) :
    S'.Γ = split S.Γ c (conj A A.dual) (conj B B.dual) ∧
      S'.cuts = insert (0 :: c) (insert (1 :: c) (S.cuts.erase c)) ∧
        S'.X.Shows ((T.compound c).pick ψ) := by
  cases r with
  | orAnd A' B' f k' out cuts iso =>
    have e := Option.some.inj (k.symm.trans k')
    injection e with e _
    injection e with e e'
    subst e e'
    exact ⟨out,cuts,(h.reduceOr f k' inj all).iso iso⟩
  | andOr A' B' f k' => rw [k] at k'; cases k'
  | literal y b side k' => rw [k] at k'; cases k'

/-- A step at a cut with the disjunction on the right. -/
theorem Cut.shows_and {ψ : μ → κ × Option Bool} (r : Cut S c S') (h : S.X.Shows T)
    (k : S.Γ c = some (conj (conj A B) (disj A.dual B.dual))) (inj : Function.Injective ψ)
    (all : ∀ q, T.Part c true q ↔ ∃ m, ψ m = q) :
    S'.Γ = split S.Γ c (conj A A.dual) (conj B B.dual) ∧
      S'.cuts = insert (0 :: c) (insert (1 :: c) (S.cuts.erase c)) ∧
        S'.X.Shows ((T.compound c).pick ψ) := by
  cases r with
  | orAnd A' B' f k' => rw [k] at k'; cases k'
  | andOr A' B' f k' out cuts iso =>
    have e := Option.some.inj (k.symm.trans k')
    injection e with e _
    injection e with e e'
    subst e e'
    exact ⟨out,cuts,(h.reduceAnd f k' inj all).iso iso⟩
  | literal y b side k' => rw [k] at k'; cases k'

end Steps

/-! ## Garbage when all roots are literals or literal cuts -/

/-- The roots in K are literal cuts, the others literals. -/
def Plain (Γ : ASeq) (K : Finset Addr) : Prop :=
  (∀ z ∈ K, ∃ x s, Γ z = some (conj (lit x s) (lit x (!s)))) ∧
    ∀ z ∉ K, ∀ F, Γ z = some F → ∃ x s, F = lit x s

lemma cross_literals {y : ℕ} {r : Bool} {p q : Path} (h : Cross (conj (lit x s) (lit y r)) p q) :
    (p = [false] ∧ q = [true]) ∨ (p = [true] ∧ q = [false]) := by
  rcases p with _|⟨_|_,_|⟨u,p⟩⟩ <;> rcases q with _|⟨_|_,_|⟨v,q⟩⟩ <;> simp_all [Cross,Spot]

/-- Then a link fails if one of its ends at a cut has no edge. -/
theorem Linking.fails_plain {X : Linking Γ} {K : Finset Addr} (h : Plain Γ K) (i : X.ι) :
    X.Fails Set.univ i ↔ ∃ b, (X.loc (i,b)).1 ∈ K ∧ ∀ v, ¬ X.C.Adj (i,b) v := by
  have key {l y : Loc} (r : (raw Γ).Adj l y) : l.1 ∈ K ∧ ∀ w, (raw Γ).Adj l w → w = y := by
    obtain ⟨⟨_,F,e,_⟩,_⟩ := raw_leaf r
    have m : l.1 ∈ K := by
      by_contra n
      obtain ⟨x,s,rfl⟩ := h.2 _ n F e
      exact literal_isolated e rfl r
    obtain ⟨x,s,k⟩ := h.1 _ m
    refine ⟨m,fun w r' => ?_⟩
    have a := (raw_at k).mp r
    have b := (raw_at k).mp r'
    refine Prod.ext (b.1.symm.trans a.1) ?_
    rcases cross_literals a.2 with ⟨p,q⟩|⟨p,q⟩ <;> rcases cross_literals b.2 with ⟨p',q'⟩|⟨p',q'⟩
    · exact q'.trans q.symm
    · rw [p] at p'; cases p'
    · rw [p] at p'; cases p'
    · exact q'.trans q.symm
  constructor
  · rintro ⟨b,y,r,f⟩
    refine ⟨b,(key r).1,fun v e => ?_⟩
    have := (key r).2 _ (X.hom e)
    exact (raw Γ).irrefl (this ▸ f v (Set.mem_univ _) e)
  · rintro ⟨b,m,n⟩
    obtain ⟨x,s,k⟩ := h.1 _ m
    obtain ⟨p,l,w⟩ := (X.leaf (i,b)).at_root k rfl
    obtain ⟨u,q,rfl,t⟩ := spot_conj.mp w
    have : q = [] := by cases q with
      | nil => rfl
      | cons => cases u <;> exact t.elim
    subst this
    refine ⟨b,((X.loc (i,b)).1,[!u]),?_,fun v _ e => (n v e).elim⟩
    rw [l]
    refine (raw_at (l:=(_,[u])) k).mpr ⟨rfl,cross_between t
      (a':=if (!u) = s then .pos x else .neg x) ?_⟩
    cases u <;> cases s <;> exact rfl

lemma Linking.Shows.fails {X : Linking Γ} {T : Table κ} {K : Finset Addr} (h : X.Shows T)
    (p : Plain Γ K) (k : κ) : X.Fails Set.univ (h.choose k) ↔
      ∃ b, (T.loc (k,b)).1 ∈ K ∧ ∀ v, T.adj (k,b) v = false := by
  rw [X.fails_plain p]
  refine exists_congr fun b => and_congr (by rw [h.choose_spec.2 (k,b)]) ?_
  constructor
  · intro n v
    exact Bool.eq_false_iff.mpr fun e => n _ ((h.choose_spec.1 (k,b) v).mpr e)
  · intro n v e
    have := (h.choose_spec.1 (k,b) (h.choose.symm v.1,v.2)).mp (by
      rwa [h.choose.apply_symm_apply])
    rw [n] at this
    cases this

end PWS.LKStar.Hughes
