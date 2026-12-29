import ProofsWithoutSyntax.LKStarG11CutIsland
import ProofsWithoutSyntax.LKStarHughesCompare

/-!
# When the time of garbage collection matters

The cut formula is arbitrary. If neither input uses it, then every coupling of a run lifts, so
there is no garbage and the time does not matter. If exactly one input uses it, then the time
matters. Collecting first gives results with a fixed number of links. Without collection one
link at the used port survives until it is a host at a literal cut, and more links result.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Perm (Addr ASeq)
open Image (Annals)
open Linking

variable {Γ Δ Ω : ASeq} {A B : Formula} {c i j : Addr} {S S' t : State} {X : Linking Γ}

/-! ## Clauses of a formula -/

/-- One maximal set of leaves without conjunctions between them. -/
def Clause : Formula → Path → Prop
  | .conj A _, false :: p => Clause A p
  | .disj A _, false :: p => Clause A p
  | .disj _ B, true :: p => Clause B p
  | .lit .., [] => True
  | _, _ => False

lemma clause_flat : ∀ {A : Formula} {p q : Path}, Clause A p → Clause A q → ¬ Cross A p q
  | .conj A _, false :: _, false :: _, h, k => clause_flat (A:=A) h k
  | .disj A _, false :: _, false :: _, h, k => clause_flat (A:=A) h k
  | .disj _ B, true :: _, true :: _, h, k => clause_flat (A:=B) h k
  | .disj .., false :: _, true :: _, _, _ => fun h => h
  | .disj .., true :: _, false :: _, _, _ => fun h => h
  | .lit .., [], [], _, _ => fun h => h

/-- A clause meets every maximal set of pairwise crossing leaves. -/
lemma clause_hit : ∀ (A : Formula) (Q : Set Path), (∀ p ∈ Q, ∃ a, Spot A p a) →
    (∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → Cross A p q) →
    (∀ q, (∃ a, Spot A q a) → ∃ p ∈ Q, ¬ Cross A p q) → ∃ p ∈ Q, Clause A p := by
  intro A
  induction A with
  | lit x s =>
    intro Q at_ _ esc
    obtain ⟨p,m,_⟩ := esc [] ⟨_,rfl⟩
    obtain ⟨a,h⟩ := at_ p m
    cases p with
    | nil => exact ⟨[],m,trivial⟩
    | cons => exact h.elim
  | conj A B ih _ =>
    intro Q at_ all esc
    obtain ⟨p,m,h⟩ := ih {p | false :: p ∈ Q} (fun p m => at_ _ m)
      (fun p m q n e => all _ m _ n (by simpa using e)) fun q ⟨a,s⟩ => by
        obtain ⟨p,m,n⟩ := esc (false :: q) ⟨a,s⟩
        obtain ⟨a',t⟩ := at_ p m
        match p with
        | false :: p => exact ⟨p,m,n⟩
        | true :: p => exact (n ⟨⟨_,t⟩,_,s⟩).elim
    exact ⟨_,m,h⟩
  | disj A B ih ih' =>
    intro Q at_ all esc
    obtain ⟨r,a,s⟩ := spot_exists (disj A B)
    obtain ⟨p,m,_⟩ := esc r ⟨a,s⟩
    obtain ⟨_,t⟩ := at_ p m
    match p with
    | false :: p =>
      obtain ⟨p,m,h⟩ := ih {p | false :: p ∈ Q} (fun p m => at_ _ m)
        (fun p m q n e => all _ m _ n (by simpa using e)) fun q ⟨a,s⟩ => by
          obtain ⟨p',m',n⟩ := esc (false :: q) ⟨a,s⟩
          obtain ⟨a',t⟩ := at_ p' m'
          match p' with
          | false :: p' => exact ⟨p',m',n⟩
          | true :: p' => exact (all _ m _ m' (by simp)).elim
      exact ⟨_,m,h⟩
    | true :: p =>
      obtain ⟨p,m,h⟩ := ih' {p | true :: p ∈ Q} (fun p m => at_ _ m)
        (fun p m q n e => all _ m _ n (by simpa using e)) fun q ⟨a,s⟩ => by
          obtain ⟨p',m',n⟩ := esc (true :: q) ⟨a,s⟩
          obtain ⟨a',t⟩ := at_ p' m'
          match p' with
          | true :: p' => exact ⟨p',m',n⟩
          | false :: p' => exact (all _ m _ m' (by simp)).elim
      exact ⟨_,m,h⟩

/-! ## Lifting sets of links in one step -/

/-- K lifts, has no end at a pending cut, and has n links. -/
structure Unhooked (S : State) (K : Set S.X.ι) (n : ℕ) : Prop where
  lifts : S.X.Lifts K
  away : ∀ u : Token S.X.ι, u.1 ∈ K → (S.X.loc u).1 ∉ S.cuts
  card : K.ncard = n

lemma pick_all {κ : Type} (P : κ → Prop) (q : κ) :
    P q ↔ ∃ m : {q // P q}, (Subtype.val : {q // P q} → κ) m = q :=
  ⟨fun h => ⟨⟨q,h⟩,rfl⟩,fun ⟨m,e⟩ => e ▸ m.property⟩

/-- Copies of a free set in the next state. -/
lemma Unhooked.spread {α : Type} [Fintype α] {K : Set S.X.ι} {n : ℕ} (h : Unhooked S K n)
    (g : K → α → S'.X.ι) (inj : ∀ k a l b, g k a = g l b → k = l ∧ a = b)
    (loc : ∀ k a s, S'.X.loc (g k a,s) = S.X.loc (k.val,s))
    (adj : ∀ k l a s r, S.X.C.Adj (k.val,s) (l.val,r) → S'.X.C.Adj (g k a,s) (g l a,r))
    (form : ∀ u : Token S.X.ι, u.1 ∈ K → S'.Γ (S.X.loc u).1 = S.Γ (S.X.loc u).1)
    (away : ∀ u : Token S.X.ι, u.1 ∈ K → (S.X.loc u).1 ∉ S'.cuts) :
    Unhooked S' (Set.range fun x : K × α => g x.1 x.2) (n * Fintype.card α) := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨_,s⟩ ⟨⟨k,a⟩,rfl⟩ y e
    replace e : (raw S'.Γ).Adj (S'.X.loc (g k a,s)) y := e
    rw [loc] at e
    obtain ⟨v,m,r,q⟩ := h.lifts (u:=(k.val,s)) k.property
      ((raw_congr (form (k.val,s) k.property)).mp e)
    refine ⟨(g ⟨v.1,m⟩ a,v.2),⟨(⟨v.1,m⟩,a),rfl⟩,adj k ⟨v.1,m⟩ a s v.2 r,?_⟩
    rw [loc]
    exact fun z => q ((raw_congr (form v m)).mp z)
  · rintro ⟨_,s⟩ ⟨⟨k,a⟩,rfl⟩
    change (S'.X.loc (g k a,s)).1 ∉ _
    rw [loc]
    exact away (k.val,s) k.property
  · have q : Function.Injective fun x : K × α => g x.1 x.2 := fun x y e =>
      Prod.ext (inj _ _ _ _ e).1 (inj _ _ _ _ e).2
    rw [← Set.image_univ,Set.ncard_image_of_injective _ q,Set.ncard_univ,Nat.card_prod,
      Nat.card_coe_set_eq,h.card,Nat.card_eq_fintype_card]

/-- A step at a compound cut makes three copies of a free set. -/
lemma Unhooked.compound {K : Set S.X.ι} {n : ℕ} {o : Bool} (h : Unhooked S K n) (ok : S.Ok)
    (m : c ∈ S.cuts) (Γ' : S'.Γ = split S.Γ c A B)
    (cuts : S'.cuts = Insert.insert (0 :: c) (Insert.insert (1 :: c) (S.cuts.erase c)))
    (d : S'.X.Shows ((S.X.table.compound c).pick
      (Subtype.val : {q // S.X.table.Part c o q} → _))) :
    ∃ K', Unhooked S' K' (n * 3) ∧ (K = Set.univ → K' = Set.univ) := by
  have ne {u : Token S.X.ι} (k : u.1 ∈ K) : (S.X.loc u).1 ≠ c := fun e => h.away u k (e ▸ m)
  have off (u : Token S.X.ι) := (ok.fresh m).off (S.X.leaf u).live
  obtain ⟨e,adj,loc⟩ := d
  have part {k} (h : k ∈ K) (z : Option Bool) : S.X.table.Part c o (k,z) := by
    cases z with
    | none => exact fun r b => ne (u:=(k,r)) h b.1
    | some z => exact fun r => ⟨fun b => ne (u:=(k,r)) h b.1,fun b => ne (u:=(k,r)) h b.1⟩
  refine ⟨_,h.spread (α:=Option Bool) (fun k z => e ⟨(k.val,z),part k.property z⟩)
    (fun k a l b q => ?_) (fun k a s => ?_) (fun k l a s r q => ?_) (fun u k => ?_)
      (fun u k => ?_),fun q => ?_⟩
  · have := congrArg Subtype.val (e.injective q)
    exact ⟨Subtype.ext (congrArg Prod.fst this),congrArg Prod.snd this⟩
  · exact (loc (⟨(k.val,a),part k.property a⟩,s)).trans
      (move_off (ne (u:=(k.val,s)) k.property))
  · refine (adj (⟨(k.val,a),part k.property a⟩,s) (⟨(l.val,a),part l.property a⟩,r)).mpr ?_
    exact (compound_same S.X.table _ _ _ _ _).trans (decide_eq_true q)
  · rw [Γ',split_off (ne k) (off u)]
  · rw [cuts,Finset.mem_insert,Finset.mem_insert]
    rintro (n|n|n)
    · exact (off _).1 n
    · exact (off _).2 n
    · exact h.away _ k (Finset.mem_of_mem_erase n)
  · subst q
    refine Set.eq_univ_of_forall fun w => ⟨(⟨(e.symm w).val.1,trivial⟩,(e.symm w).val.2),?_⟩
    exact e.apply_symm_apply w

section Literal

variable {K : Set S.X.ι} {n : ℕ} {b : Bool}

/-- A step at a literal cut keeps a free set. -/
lemma Unhooked.fused (h : Unhooked S K n) (m : c ∈ S.cuts)
    (Γ' : S'.Γ = Function.update S.Γ c none) (cuts : S'.cuts = S.cuts.erase c)
    (d : S'.X.Shows ((S.X.table.literal c).pick
      (Subtype.val : {q // S.X.table.Slot c b q} → _))) :
    ∃ K', Unhooked S' K' (n * 1) ∧ (K = Set.univ → K' = Set.univ) := by
  have ne {u : Token S.X.ι} (k : u.1 ∈ K) : (S.X.loc u).1 ≠ c := fun e => h.away u k (e ▸ m)
  obtain ⟨e,adj,loc⟩ := d
  have slot (k : K) : S.X.table.Slot c b (.inl k.val) :=
    ⟨ne (u:=(k.val,_)) k.property,ne (u:=(k.val,_)) k.property⟩
  refine ⟨_,h.spread (α:=Unit) (fun k _ => e ⟨.inl k.val,slot k⟩)
    (fun k a l b q => ?_) (fun k a s => ?_) (fun k l a s r q => ?_) (fun u k => ?_)
      (fun u k => ?_),fun q => ?_⟩
  · exact ⟨Subtype.ext (Sum.inl.inj (congrArg Subtype.val (e.injective q))),rfl⟩
  · exact loc (⟨.inl k.val,slot k⟩,s)
  · exact (adj (⟨.inl k.val,slot k⟩,s) (⟨.inl l.val,slot l⟩,r)).mpr (decide_eq_true q)
  · rw [Γ',Function.update_of_ne (ne k)]
  · rw [cuts]
    exact fun n => h.away _ k (Finset.mem_of_mem_erase n)
  · subst q
    refine Set.eq_univ_of_forall fun w => ?_
    obtain ⟨⟨w,p⟩,rfl⟩ := e.surjective w
    rcases w with w|⟨k,l⟩
    · exact ⟨(⟨w,trivial⟩,()),rfl⟩
    · exact (ne (u:=(k,b)) trivial p.1).elim

/-- With a host the free set is doubled. -/
lemma Unhooked.hosted (h : Unhooked S K n) (m : c ∈ S.cuts)
    (Γ' : S'.Γ = Function.update S.Γ c none) (cuts : S'.cuts = S.cuts.erase c)
    (d : S'.X.Shows ((S.X.table.literal c).pick
      (Subtype.val : {q // S.X.table.Slot c b q} → _))) {i : S.X.ι}
    (one : (S.X.loc (i,b)).1 = c) (two : (S.X.loc (i,!b)).1 ≠ c) :
    ∃ K', Unhooked S' K' (n * 2) := by
  have ne {u : Token S.X.ι} (k : u.1 ∈ K) : (S.X.loc u).1 ≠ c := fun e => h.away u k (e ▸ m)
  obtain ⟨e,adj,loc⟩ := d
  let new (k : K) (a : Bool) : S.X.ι ⊕ S.X.ι × S.X.ι := cond a (.inl k.val) (.inr (i,k.val))
  have slot (k : K) (a : Bool) : S.X.table.Slot c b (new k a) := by
    cases a
    · exact ⟨one,two,ne (u:=(k.val,_)) k.property⟩
    · exact ⟨ne (u:=(k.val,_)) k.property,ne (u:=(k.val,_)) k.property⟩
  have source (k : K) (s : Bool) : S.X.table.source c (.inr (i,k.val),s) = .inr (i,(k.val,s)) :=
    ite_eq_right (ne (u:=(k.val,s)) k.property)
  refine ⟨_,h.spread (α:=Bool) (fun k a => e ⟨new k a,slot k a⟩)
    (fun k a l b q => ?_) (fun k a s => ?_) (fun k l a s r q => ?_) (fun u k => ?_)
      (fun u k => ?_)⟩
  · have := congrArg Subtype.val (e.injective q)
    change new k a = new l b at this
    cases a <;> cases b
    · exact ⟨Subtype.ext (congrArg Prod.snd (Sum.inr.inj this)),rfl⟩
    · cases this
    · cases this
    · exact ⟨Subtype.ext (Sum.inl.inj this),rfl⟩
  · refine (loc (⟨new k a,slot k a⟩,s)).trans ?_
    cases a
    · change Sum.elim _ _ (S.X.table.source c (.inr (i,k.val),s)) = _
      rw [source]; rfl
    · rfl
  · refine (adj (⟨new k a,slot k a⟩,s) (⟨new l a,slot l a⟩,r)).mpr ?_
    cases a
    · change S.X.table.sheet (S.X.table.source c (.inr (i,k.val),s))
        (S.X.table.source c (.inr (i,l.val),r)) = true
      rw [source,source]
      change (decide (i = i) && decide (S.X.C.Adj (k.val,s) (l.val,r))) = true
      simp [q]
    · exact decide_eq_true q
  · rw [Γ',Function.update_of_ne (ne k)]
  · rw [cuts]
    exact fun n => h.away _ k (Finset.mem_of_mem_erase n)

end Literal

/-! ## Runs without garbage -/

/-- Twice the number of connectives at the pending cuts, and one for each cut. -/
def Left (S : State) (n : ℕ) : Prop := S.weight = 2 * n + S.cuts.card

lemma compound_cuts (ok : S.Ok) (m : c ∈ S.cuts)
    (cuts : S'.cuts = Insert.insert (0 :: c) (Insert.insert (1 :: c) (S.cuts.erase c))) :
    S'.cuts.card = S.cuts.card + 1 := by
  have f := ok.fresh m
  have old {d} (k : d ∈ S.cuts.erase c) : d ≠ 0 :: c ∧ d ≠ 1 :: c :=
    f.off (ok.live (Finset.mem_of_mem_erase k))
  have b : (1 :: c) ∉ S.cuts.erase c := fun k => (old k).2 rfl
  have a : (0 :: c) ∉ Insert.insert (1 :: c) (S.cuts.erase c) := by
    intro k
    rcases Finset.mem_insert.mp k with e|k
    · simp at e
    · exact (old k).1 rfl
  have := Finset.card_pos.mpr ⟨c,m⟩
  rw [cuts,Finset.card_insert_of_notMem a,Finset.card_insert_of_notMem b,
    Finset.card_erase_of_mem m]
  omega

lemma literal_cuts (m : c ∈ S.cuts) (cuts : S'.cuts = S.cuts.erase c) :
    S'.cuts.card + 1 = S.cuts.card := by
  have := Finset.card_pos.mpr ⟨c,m⟩
  rw [cuts,Finset.card_erase_of_mem m]
  omega

/-- Every pending cut has positive weight. -/
lemma State.Ok.heavy (ok : S.Ok) : S.cuts.card ≤ S.weight := by
  unfold State.weight
  rw [Finset.card_eq_sum_ones]
  refine Finset.sum_le_sum fun c m => ?_
  obtain ⟨A,e⟩ := ok.cut c m
  rw [e]
  change 1 ≤ rank (conj A A.dual)
  rw [rank_cut]
  omega

/-- The factor of a free set in the remaining run does not depend on the step. -/
lemma Unhooked.reduce {K : Set S.X.ι} {n r : ℕ} (h : Unhooked S K n) (ok : S.Ok) (l : Left S r)
    (red : Reduce S S') : ∃ K' n' r', Unhooked S' K' n' ∧ Left S' r' ∧ n' * 3 ^ r' = n * 3 ^ r ∧
      (K = Set.univ → K' = Set.univ) := by
  obtain ⟨c,m,red⟩ := red
  obtain ⟨A,k⟩ := ok.cut c m
  have w := red.weight ok m
  unfold Left at l
  have ok' := (red.ok ok m).1
  have big (cuts : S'.cuts.card = S.cuts.card + 1) : ∃ r', r = r' + 1 ∧ Left S' r' := by
    have := ok'.heavy
    refine ⟨r - 1,by omega,?_⟩
    unfold Left
    omega
  cases A with
  | lit x s =>
    obtain ⟨a,b,side,d⟩ := red.shows_literal S.X.table_shows k
    obtain ⟨K',f,u⟩ := h.fused m a b (d Subtype.val_injective (pick_all _))
    have := literal_cuts m b
    exact ⟨K',_,r,f,by unfold Left; omega,by rw [mul_one],u⟩
  | disj A B =>
    obtain ⟨a,b,d⟩ := red.shows_or S.X.table_shows k Subtype.val_injective (pick_all _)
    obtain ⟨K',f,u⟩ := h.compound ok m a b d
    obtain ⟨r',rfl,l'⟩ := big (compound_cuts ok m b)
    exact ⟨K',_,r',f,l',by ring,u⟩
  | conj A B =>
    obtain ⟨a,b,d⟩ := red.shows_and S.X.table_shows k Subtype.val_injective (pick_all _)
    obtain ⟨K',f,u⟩ := h.compound ok m a b d
    obtain ⟨r',rfl,l'⟩ := big (compound_cuts ok m b)
    exact ⟨K',_,r',f,l',by ring,u⟩

/-- If everything lifts away from the cuts, then every run is eager. -/
lemma Unhooked.eager {n r : ℕ} (h : Unhooked S Set.univ n) (ok : S.Ok) (l : Left S r) (run : Run S t) :
    Relation.ReflTransGen Eager S t := by
  induction run using Relation.ReflTransGen.head_induction_on generalizing n r with
  | refl => exact .refl
  | @head S u st _ ih =>
    rcases st with st|⟨_,_,i,f,_⟩
    · obtain ⟨K',n',r',f,l',_,u⟩ := h.reduce ok l st
      rw [u rfl] at f
      exact .head (.inr ⟨h.lifts,st⟩) (ih f (Step.ok (.inl st) ok).1 l')
    · exact (lifts_iff.mp h.lifts i trivial f).elim

/-- An eager run keeps the number of links that its first hub determines, if no cut is used. -/
lemma Unhooked.count {n r : ℕ} (h : Unhooked S S.X.hub n) (ok : S.Ok) (l : Left S r)
    (run : Relation.ReflTransGen Eager S t) (fin : Final t) : Nat.card t.X.ι = n * 3 ^ r := by
  induction run using Relation.ReflTransGen.head_induction_on generalizing n r with
  | refl =>
    have c := h.card
    rw [hub_univ.mpr fin.2,Set.ncard_univ] at c
    unfold Left State.weight at l
    rw [fin.1,Finset.sum_empty,Finset.card_empty] at l
    obtain rfl : r = 0 := by omega
    rw [c,pow_zero,mul_one]
  | @head S u st _ ih =>
    rcases st with st|⟨li,st⟩
    · have w := st.count.1
      obtain ⟨Γ',cuts,X'⟩ := u
      have e := st.core
      obtain ⟨a,b,_⟩ := id st
      subst a b
      obtain ⟨e,_,loc⟩ := e
      refine ih ⟨X'.lifts_hub,fun u m => ?_,?_⟩ (Step.ok (.inr st) ok).1
        (show State.weight _ = _ from w.trans l)
      · obtain ⟨v,q⟩ := e.surjective ⟨u.1,m⟩
        have := loc (v,u.2)
        rw [q] at this
        change X'.loc u = S.X.loc (v.val,u.2) at this
        rw [this]
        exact h.away (v.val,u.2) v.property
      · have := Nat.card_congr e
        rw [← h.card,← Nat.card_coe_set_eq,← Nat.card_coe_set_eq]
        exact this.symm
    · rw [hub_univ.mpr li] at h
      obtain ⟨K',n',r',f,l',q,u⟩ := h.reduce ok l st
      rw [u rfl] at f
      rw [← q]
      exact ih (by rw [hub_univ.mpr f.lifts]; exact f) (Step.ok (.inl st) ok).1 l'

/-! ## A link that survives -/

/-- One end of link k is at the cut c on the side s, and the two ends do not cross. -/
structure Host (S : State) (c : Addr) (o : Bool) (k : S.X.ι) (s : Bool) : Prop where
  cut : c ∈ S.cuts
  loc : ∃ p, S.X.loc (k,s) = (c,o :: p)
  flat : ¬ (raw S.Γ).Adj (S.X.loc (k,s)) (S.X.loc (k,!s))

/-- The other end is elsewhere or on the same side. -/
lemma Host.mate {o s : Bool} {k : S.X.ι} (h : Host S c o k s) {F G : Formula}
    (e : S.Γ c = some (conj F G)) : (S.X.loc (k,!s)).1 ≠ c ∨ ∃ p, S.X.loc (k,!s) = (c,o :: p) := by
  by_cases m : (S.X.loc (k,!s)).1 = c
  · obtain ⟨p,q⟩ := h.loc
    refine .inr ?_
    rcases side_or e (S.X.leaf (k,!s)) m o with u|u
    · exact u.2.imp fun p v => Prod.ext m v
    · obtain ⟨p',v⟩ := u.2
      have v : S.X.loc (k,!s) = (c,(!o) :: p') := Prod.ext m v
      refine (h.flat ?_).elim
      rw [q,v]
      obtain ⟨F',a,t⟩ := S.X.leaf (k,s)
      obtain ⟨F'',a',t'⟩ := S.X.leaf (k,!s)
      rw [q] at a t
      rw [v] at a' t'
      cases Option.some.inj (e.symm.trans a)
      cases Option.some.inj (e.symm.trans a')
      refine (raw_at e).mpr ⟨rfl,?_⟩
      obtain ⟨_,_,w,x⟩ := spot_conj.mp t
      obtain ⟨_,_,w',x'⟩ := spot_conj.mp t'
      cases w; cases w'
      exact cross_between x x'
  · exact .inl m

/-- At a literal cut the other end is elsewhere. -/
lemma Host.apart {o s b : Bool} {x : ℕ} {k : S.X.ι} (h : Host S c o k s)
    (e : S.Γ c = some (conj (lit x b) (lit x !b))) : (S.X.loc (k,!s)).1 ≠ c := by
  rcases h.mate e with n|⟨p,q⟩
  · exact n
  · obtain ⟨p',q'⟩ := h.loc
    obtain ⟨F',a,t⟩ := S.X.leaf (k,s)
    obtain ⟨F'',a',t'⟩ := S.X.leaf (k,!s)
    rw [q'] at a t
    rw [q] at a' t'
    cases Option.some.inj (e.symm.trans a)
    cases Option.some.inj (e.symm.trans a')
    obtain ⟨_,_,w,x⟩ := spot_conj.mp t
    obtain ⟨_,_,w',x'⟩ := spot_conj.mp t'
    cases w; cases w'
    cases p <;> cases p' <;> cases o <;> cases s <;> cases b <;>
      simp [Spot,Graph.litLabel] at x x'

/-- The host survives a step at a compound cut c whose disjunction is the conjunct o. In the
formula of the cut, A and B are on the side o. -/
lemma Host.compound {o r s : Bool} {k : S.X.ι} (h : Host S c r k s) (ok : S.Ok)
    {F G A' B' : Formula} (e : S.Γ c = some (conj F G))
    (one : cond o G F = disj A B) (two : cond o F G = conj A' B')
    (Γ' : S'.Γ = split S.Γ c (cond o (conj A' A) (conj A A')) (cond o (conj B' B) (conj B B')))
    (cuts : S'.cuts = Insert.insert (0 :: c) (Insert.insert (1 :: c) (S.cuts.erase c)))
    (d : S'.X.Shows ((S.X.table.compound c).pick
      (Subtype.val : {q // S.X.table.Part c o q} → _))) : ∃ c' k', Host S' c' r k' s := by
  obtain ⟨p,q⟩ := h.loc
  have mate := h.mate e
  obtain ⟨F',a,t⟩ := S.X.leaf (k,s)
  rw [q] at a t
  cases Option.some.inj (e.symm.trans a)
  obtain ⟨_,_,w,t⟩ := spot_conj.mp t
  cases w
  -- the first step below the conjunct
  obtain ⟨z,p',rfl⟩ : ∃ z p', p = z :: p' := by
    cases o <;> cases r <;> simp only [Bool.cond_true,Bool.cond_false] at one two t <;> first
      | (rw [one] at t; obtain ⟨z,p',w,_⟩ := spot_disj.mp t; exact ⟨z,p',w⟩)
      | (rw [two] at t; obtain ⟨z,p',w,_⟩ := spot_conj.mp t; exact ⟨z,p',w⟩)
  obtain ⟨e',adj,loc⟩ := d
  let mark : Option Bool := if r = o then none else some z
  have flat := h.flat
  rw [q] at flat
  -- on the side of the conjunction the other end takes the same branch
  have same (n : r ≠ o) (p₂ : Path) (v : S.X.loc (k,!s) = (c,r :: p₂)) :
      ∃ p₃, p₂ = z :: p₃ := by
    obtain ⟨F',a',t'⟩ := S.X.leaf (k,!s)
    rw [v] at a' t' flat
    cases Option.some.inj (e.symm.trans a')
    obtain ⟨_,_,w,t'⟩ := spot_conj.mp t'
    cases w
    have c' : cond r G F = conj A' B' := by cases o <;> cases r <;> simp_all
    rw [c'] at t t'
    obtain ⟨_,_,w,t⟩ := spot_conj.mp t
    cases w
    obtain ⟨z',p₃,rfl,t₃⟩ := spot_conj.mp t'
    by_cases y : z' = z
    · exact ⟨p₃,by rw [y]⟩
    · obtain rfl : z' = !z := by cases z <;> cases z' <;> simp_all
      refine (flat ((raw_at e).mpr ⟨rfl,cross_inside.mpr ?_⟩)).elim
      rw [c']
      exact cross_between t t₃
  have part : S.X.table.Part c o (k,mark) := by
    have ends (u : Bool) : S.X.table.loc (k,u) = (c,r :: z :: p') ∨
        (S.X.table.loc (k,u)).1 ≠ c ∨ ∃ p₂, S.X.table.loc (k,u) = (c,r :: p₂) ∧
          (r ≠ o → ∃ p₃, p₂ = z :: p₃) := by
      by_cases x : u = s
      · exact .inl (x ▸ q)
      · obtain rfl : u = !s := by cases u <;> cases s <;> simp_all
        rcases mate with n|⟨p₂,v⟩
        · exact .inr (.inl n)
        · exact .inr (.inr ⟨p₂,v,fun n => same n p₂ v⟩)
    by_cases y : r = o
    · have : mark = none := ite_eq_left y
      rw [this]
      rintro u ⟨a,b⟩
      rcases ends u with v|v|⟨p₂,v,_⟩
      · rw [v] at b; subst y; cases r <;> simp at b
      · exact v a
      · rw [v] at b; subst y; cases r <;> simp at b
    · have : mark = some z := ite_eq_right y
      rw [this]
      obtain rfl : r = !o := by cases r <;> cases o <;> simp_all
      refine fun u => ⟨?_,?_⟩ <;> rintro ⟨a,b⟩ <;> rcases ends u with v|v|⟨p₂,v,w⟩
      · rw [v] at b; cases o <;> simp at b
      · exact v a
      · rw [v] at b; cases o <;> simp at b
      · rw [v] at b; cases o <;> cases z <;> simp at b
      · exact v a
      · obtain ⟨p₃,rfl⟩ := w y
        rw [v] at b; cases o <;> cases z <;> simp at b
  let d' : Addr := (if z then 1 else 0) :: c
  have here : S'.X.loc (e' ⟨(k,mark),part⟩,s) = (d',r :: p') := by
    refine (loc (⟨(k,mark),part⟩,s)).trans ?_
    change move c (S.X.loc (k,s)) = _
    rw [q]
    exact move_at c r z p'
  have there : S'.X.loc (e' ⟨(k,mark),part⟩,!s) = move c (S.X.loc (k,!s)) :=
    loc (⟨(k,mark),part⟩,!s)
  refine ⟨d',e' ⟨(k,mark),part⟩,?_,⟨p',here⟩,?_⟩
  · rw [cuts,Finset.mem_insert,Finset.mem_insert]
    cases z
    · exact .inl rfl
    · exact .inr (.inl rfl)
  · rw [here,there]
    rcases mate with n|⟨p₂,v⟩
    · rw [move_off n]
      intro x
      have off := (ok.fresh h.cut).off (S.X.leaf (k,!s)).live
      cases z
      · exact off.1 x.1.symm
      · exact off.2 x.1.symm
    · rw [v] at flat ⊢
      obtain ⟨F',a',t'⟩ := S.X.leaf (k,!s)
      rw [v] at a' t'
      cases Option.some.inj (e.symm.trans a')
      obtain ⟨_,_,w,t'⟩ := spot_conj.mp t'
      cases w
      obtain ⟨z',p₃,rfl⟩ : ∃ z p', p₂ = z :: p' := by
        cases o <;> cases r <;> simp only [Bool.cond_true,Bool.cond_false] at one two t' <;> first
          | (rw [one] at t'; obtain ⟨z,p',w,_⟩ := spot_disj.mp t'; exact ⟨z,p',w⟩)
          | (rw [two] at t'; obtain ⟨z,p',w,_⟩ := spot_conj.mp t'; exact ⟨z,p',w⟩)
      rw [move_at]
      intro x
      have y : z' = z := by
        have := x.1
        cases z <;> cases z' <;> simp [d'] at this ⊢
      subst y
      refine flat ((raw_at e).mpr ⟨rfl,cross_inside.mpr ?_⟩)
      have g : S'.Γ d' = some (cond z' (cond o (conj B' B) (conj B B'))
          (cond o (conj A' A) (conj A A'))) := by
        rw [Γ']
        cases z'
        · exact split_low
        · exact split_high
      have x := ((raw_at g).mp x).2
      cases o <;> cases r <;> cases z' <;>
        simp only [Bool.cond_true,Bool.cond_false] at one two x ⊢ <;>
          first | (rw [one]; exact x) | (rw [two]; exact x)

/-! ## A run without collection -/

/-- The number of copies left to come, without a host. -/
lemma Unhooked.finish {K : Set S.X.ι} {n r : ℕ} (h : Unhooked S K n) (ok : S.Ok) (l : Left S r) :
    ∃ t, Relation.ReflTransGen Reduce S t ∧ t.cuts = ∅ ∧ ∃ K', Unhooked t K' (n * 3 ^ r) := by
  induction S using reduction_terminates.induction generalizing n r with
  | _ S ih =>
  by_cases e : S.cuts = ∅
  · have : r = 0 := by
      have l := l
      unfold Left State.weight at l
      rw [e,Finset.sum_empty,Finset.card_empty] at l
      omega
    subst this
    exact ⟨S,.refl,e,K,by simpa using h⟩
  · obtain ⟨c,m⟩ := Finset.nonempty_iff_ne_empty.mpr e
    obtain ⟨t,k⟩ := progress ok m
    obtain ⟨K',n',r',f,l',q,_⟩ := h.reduce ok l ⟨c,m,k⟩
    obtain ⟨u,run,e,K'',f⟩ := ih t ⟨ok,c,m,k⟩ f (k.ok ok m).1 l'
    exact ⟨u,.head ⟨c,m,k⟩ run,e,K'',q ▸ f⟩

/-- With a host there is a run with twice as many copies. -/
lemma Host.finish {K : Set S.X.ι} {n r : ℕ} {o s : Bool} {k : S.X.ι} (host : Host S c o k s)
    (h : Unhooked S K n) (ok : S.Ok) (l : Left S r) :
    ∃ t, Relation.ReflTransGen Reduce S t ∧ t.cuts = ∅ ∧ ∃ K', Unhooked t K' (2 * (n * 3 ^ r)) := by
  induction S using reduction_terminates.induction generalizing c n r with
  | _ S ih =>
  have m := host.cut
  obtain ⟨A,e⟩ := ok.cut c m
  cases A with
  | lit x b =>
    have two := host.apart e
    obtain ⟨p,q⟩ := host.loc
    let side : Bool := if s = b then false else true
    have hs : cond side (!b) b = s := by
      by_cases y : s = b
      · simp [side,y]
      · cases s <;> cases b <;> simp_all [side]
    let S' : State := ⟨_,S.cuts.erase c,S.X.literal e side⟩
    have red : Cut S c S' := .literal x b side e rfl rfl (.refl _)
    have d := S.X.table_shows.literal e side Subtype.val_injective (pick_all _)
    rw [hs] at d
    obtain ⟨K',f⟩ := h.hosted (S':=S') m rfl rfl d (congrArg Prod.fst q) two
    have w := red.weight ok m
    have cc := literal_cuts (S':=S') m rfl
    have l' : Left S' r := by unfold Left at *; omega
    obtain ⟨t,run,e',K'',f⟩ := f.finish (red.ok ok m).1 l'
    exact ⟨t,.head ⟨c,m,red⟩ run,e',K'',by convert f using 1; ring⟩
  | disj A B =>
    obtain ⟨t,red⟩ := progress ok m
    obtain ⟨a,b,d⟩ := red.shows_or S.X.table_shows e Subtype.val_injective (pick_all _)
    obtain ⟨c',k',host'⟩ := host.compound (o:=false) ok e rfl rfl a b d
    obtain ⟨K',n',r',f,l',q,_⟩ := h.reduce ok l ⟨c,m,red⟩
    obtain ⟨u,run,e',K'',f⟩ := ih t ⟨ok,c,m,red⟩ host' f (red.ok ok m).1 l'
    exact ⟨u,.head ⟨c,m,red⟩ run,e',K'',q ▸ f⟩
  | conj A B =>
    obtain ⟨t,red⟩ := progress ok m
    obtain ⟨a,b,d⟩ := red.shows_and S.X.table_shows e Subtype.val_injective (pick_all _)
    obtain ⟨c',k',host'⟩ := host.compound (o:=true) ok e rfl rfl a b d
    obtain ⟨K',n',r',f,l',q,_⟩ := h.reduce ok l ⟨c,m,red⟩
    obtain ⟨u,run,e',K'',f⟩ := ih t ⟨ok,c,m,red⟩ host' f (red.ok ok m).1 l'
    exact ⟨u,.head ⟨c,m,red⟩ run,e',K'',q ▸ f⟩

/-! ## The ends of a link at a used root -/

/-- Some link at a used root has ends that do not cross. -/
theorem flat_link {X : Linking Γ} (l : X.Lifts Set.univ) (e : Γ i = some A)
    (used : ∃ u, (X.loc u).1 = i) : ∃ k s, (X.loc (k,s)).1 = i ∧
      ¬ (raw Γ).Adj (X.loc (k,s)) (X.loc (k,!s)) := by
  by_contra no
  push Not at no
  let M : Set X.ι := {k | ∃ s, (X.loc (k,s)).1 = i}
  have at_ (u : Token X.ι) (m : u.1 ∈ M) : (X.loc u).1 = i := by
    obtain ⟨s,m⟩ := m
    obtain ⟨k,t⟩ := u
    by_cases x : t = s
    · exact x ▸ m
    · obtain rfl : t = !s := by cases t <;> cases s <;> simp_all
      exact (no k s m).1.symm.trans m
  have lm : X.Lifts M := by
    intro u m y a
    obtain ⟨v,_,b,n⟩ := l (u:=u) trivial a
    exact ⟨v,⟨v.2,(X.hom b).1.symm.trans (at_ u m)⟩,b,n⟩
  let Y := X.keep M
  have ly : Y.Lifts Set.univ := keep_lifts.mpr lm
  haveI : Nonempty Y.ι := let ⟨u,m⟩ := used; ⟨⟨u.1,u.2,m⟩⟩
  have here (u : Token Y.ι) : (Y.loc u).1 = i := at_ (u.1.val,u.2) u.1.property
  have pick (k : Y.ι) : ∃ s, ¬ Clause A (Y.loc (k,s)).2 := by
    by_contra q
    push Not at q
    obtain ⟨s,m⟩ := k.property
    have a := no k.val s m
    have x := ((raw_at ((congrArg Γ m).trans e)).mp a).2
    exact clause_flat (q s) (q !s) x
  choose d off using pick
  obtain ⟨Q,max,sel⟩ := choice_clique Y.p4 Y.col Y.nice d
  have esc := clique_escapes Y.p4 (raw_p4 Γ) (h:=Y.loc)
    ⟨fun _ _ => Y.hom,fun u y a => by
      obtain ⟨v,_,e⟩ := ly (Set.mem_univ u.1) a
      exact ⟨v,e⟩⟩ max
  have form (u : Token Y.ι) : Γ (Y.loc u).1 = some A := (congrArg Γ (here u)).trans e
  obtain ⟨p,⟨u,m,rfl⟩,k⟩ := clause_hit A ((fun u => (Y.loc u).2) '' Q)
    (by
      rintro _ ⟨u,_,rfl⟩
      obtain ⟨F,a,t⟩ := Y.leaf u
      cases Option.some.inj ((form u).symm.trans a)
      exact ⟨_,t⟩)
    (by
      rintro _ ⟨u,m,rfl⟩ _ ⟨v,n,rfl⟩ ne
      have link : Y.C.Adj u v := by
        by_contra k
        exact (isClause_iff.mp max).1 m n ((SimpleGraph.compl_adj _ _ _).mpr
          ⟨fun x => ne (by rw [x]),k⟩)
      exact ((raw_at (form u)).mp (Y.hom link)).2)
    (by
      rintro q ⟨a,t⟩
      obtain ⟨v,m,n⟩ := esc (i,q)
      exact ⟨_,⟨v,m,rfl⟩,fun x => n ((raw_at (form v)).mpr ⟨here v,x⟩)⟩)
  have := off u.1
  rw [show (u.1,d u.1) = u from Prod.ext rfl (sel u m).symm] at this
  exact this k

/-! ## The time of collection -/

section Time

variable {f : Compound.Frame Γ Δ Ω i j A} {P : Annals Γ} {Q : Annals Δ} {Z : Annals Ω}

lemma start_left (h : Clear Ω c) {X : Linking Γ} {Y : Linking Δ} :
    Left (start f h X Y) (size A) := by
  unfold Left State.weight
  change ∑ c' ∈ {c}, cost (cutTarget Ω c A c') = _
  rw [Finset.sum_singleton,cut_at]
  exact rank_cut A

/-- If neither input uses the cut formula, then there is never any garbage. -/
theorem time_unused (hP : ¬ Meets P i) (hQ : ¬ Meets Q j) (Z : Annals Ω) :
    Eliminate f P Q Z ↔ EliminateEarly f P Q Z := by
  refine ⟨fun ⟨c,h,t,r,fin,e⟩ => ⟨c,h,t,?_,fin,e⟩,EliminateEarly.any⟩
  have a : (start f h (ofAnnals P) (ofAnnals Q)).X.Lifts Set.univ := by
    have := encode_lifts (X:=ofAnnals P) (Y:=ofAnnals Q) (f:=f) (h:=h) (K:=Set.univ) (J:=Set.univ)
    rw [both_univ] at this
    refine this.mpr ⟨ofAnnals_lifts P,ofAnnals_lifts Q,?_⟩
    rw [ofAnnals_reaches,ofAnnals_reaches]
    exact iff_of_false hP hQ
  refine Unhooked.eager (n:=_) ⟨a,fun u _ m => ?_,rfl⟩ (start_ok h) (start_left h) r
  replace m := Finset.mem_singleton.mp m
  obtain ⟨u|u,s⟩ := u
  · by_cases k : ((ofAnnals P).loc (u,s)).1 = i
    · exact misses P hP _ k
    · change (plant i c false _).1 = c at m
      rw [plant_off k] at m
      exact (plant_first f h).off k ((ofAnnals P).leaf (u,s)).live m
  · by_cases k : ((ofAnnals Q).loc (u,s)).1 = j
    · exact misses Q hQ _ k
    · change (plant j c true _).1 = c at m
      rw [plant_off k] at m
      exact (plant_second f h).off k ((ofAnnals Q).leaf (u,s)).live m

/-- The end of a link of the left input in the start state. -/
lemma start_host_left (h : Clear Ω c) {X : Linking Γ} {Y : Linking Δ} {k : X.ι} {s : Bool}
    (a : (X.loc (k,s)).1 = i) (n : ¬ (raw Γ).Adj (X.loc (k,s)) (X.loc (k,!s))) :
    Host (start f h X Y) c false (.inl k) s := by
  have e : X.loc (k,s) = (i,(X.loc (k,s)).2) := Prod.ext a rfl
  have here : (start f h X Y).X.loc (.inl k,s) = (c,false :: (X.loc (k,s)).2) := by
    change plant i c false (X.loc (k,s)) = _
    rw [e]; exact plant_at ..
  refine ⟨Finset.mem_singleton_self c,⟨_,here⟩,fun x => ?_⟩
  rw [here] at x
  change (raw (cutTarget Ω c A)).Adj _ (plant i c false (X.loc (k,!s))) at x
  by_cases b : (X.loc (k,!s)).1 = i
  · have e' : X.loc (k,!s) = (i,(X.loc (k,!s)).2) := Prod.ext b rfl
    rw [e',plant_at,raw_at (l:=(c,_)) cut_at] at x
    refine n ?_
    rw [e,e',raw_at (l:=(i,_)) f.first]
    exact ⟨rfl,x.2⟩
  · rw [plant_off b] at x
    exact (plant_first f h).off b (X.leaf (k,!s)).live x.1.symm

lemma start_host_right (h : Clear Ω c) {X : Linking Γ} {Y : Linking Δ} {k : Y.ι} {s : Bool}
    (a : (Y.loc (k,s)).1 = j) (n : ¬ (raw Δ).Adj (Y.loc (k,s)) (Y.loc (k,!s))) :
    Host (start f h X Y) c true (.inr k) s := by
  have e : Y.loc (k,s) = (j,(Y.loc (k,s)).2) := Prod.ext a rfl
  have here : (start f h X Y).X.loc (.inr k,s) = (c,true :: (Y.loc (k,s)).2) := by
    change plant j c true (Y.loc (k,s)) = _
    rw [e]; exact plant_at ..
  refine ⟨Finset.mem_singleton_self c,⟨_,here⟩,fun x => ?_⟩
  rw [here] at x
  change (raw (cutTarget Ω c A)).Adj _ (plant j c true (Y.loc (k,!s))) at x
  by_cases b : (Y.loc (k,!s)).1 = j
  · have e' : Y.loc (k,!s) = (j,(Y.loc (k,!s)).2) := Prod.ext b rfl
    rw [e',plant_at,raw_at (l:=(c,_)) cut_at] at x
    refine n ?_
    rw [e,e',raw_at (l:=(j,_)) f.second]
    exact ⟨rfl,x.2⟩
  · rw [plant_off b] at x
    exact (plant_second f h).off b (Y.leaf (k,!s)).live x.1.symm

/-- The hub avoids the cut if one input does not use it. -/
lemma start_hub (h : Clear Ω c) (n : ¬ (Meets P i ∧ Meets Q j)) :
    Unhooked (start f h (ofAnnals P) (ofAnnals Q)) (start f h (ofAnnals P) (ofAnnals Q)).X.hub
      (start f h (ofAnnals P) (ofAnnals Q)).X.hub.ncard := by
  let S := (ofAnnals P).encode (ofAnnals Q) f h
  have fine := lifts_iff.mp S.lifts_hub
  refine ⟨S.lifts_hub,fun u u' m => ?_,rfl⟩
  replace m := Finset.mem_singleton.mp m
  obtain ⟨u|u,s⟩ := u
  · by_cases k : ((ofAnnals P).loc (u,s)).1 = i
    · by_cases hQ : Meets Q j
      · exact misses P (fun hP => n ⟨hP,hQ⟩) _ k
      · exact fine (.inl u) u' (encode_fails (misses_iff.mp (misses Q hQ)) (u:=(u,s)) k)
    · change (plant i c false _).1 = c at m
      rw [plant_off k] at m
      exact (plant_first f h).off k ((ofAnnals P).leaf (u,s)).live m
  · by_cases k : ((ofAnnals Q).loc (u,s)).1 = j
    · by_cases hP : Meets P i
      · exact misses Q (fun hQ => n ⟨hP,hQ⟩) _ k
      · exact fine (.inr u) u' (encode_fails_right (misses_iff.mp (misses P hP)) (u:=(u,s)) k)
    · change (plant j c true _).1 = c at m
      rw [plant_off k] at m
      exact (plant_second f h).off k ((ofAnnals Q).leaf (u,s)).live m

/-- A host in the start state gives a late result that is not an early one. -/
lemma time_host (h : Clear Ω c) (n : ¬ (Meets P i ∧ Meets Q j)) {o s : Bool}
    {k : (start f h (ofAnnals P) (ofAnnals Q)).X.ι}
    (host : Host (start f h (ofAnnals P) (ofAnnals Q)) c o k s) :
    ∃ Z, EliminateLate f P Q Z ∧ ¬ EliminateEarly f P Q Z := by
  have ok := start_ok (f:=f) (X:=ofAnnals P) (Y:=ofAnnals Q) h
  have lax := start_lax (f:=f) h P Q
  have free := start_hub (f:=f) h n
  have pos : 0 < (start f h (ofAnnals P) (ofAnnals Q)).X.hub.ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr lax
  obtain ⟨t,r,e,K,f'⟩ := host.finish free ok (start_left h)
  obtain ⟨ok',rest,lax'⟩ := Run.sound
    (Relation.ReflTransGen.mono (p:=Step) (fun _ _ => Or.inl) _ _ r) ok lax
  replace rest := rest.trans (start_rest h)
  rw [State.rest_empty e] at rest
  obtain ⟨Γ',cuts,X⟩ := t
  have rest : Γ' = _ := rest
  subst rest
  have iso := (ofAnnals_result X lax').symm
  refine ⟨X.result lax',⟨c,h,_,r,e,iso⟩,fun early => ?_⟩
  obtain ⟨u,r',fin,iso'⟩ := (eliminateEarly_iff h).mp early
  have count := free.count ok (start_left h) r' fin
  have a := Nat.card_congr iso.choose
  have b := Nat.card_congr iso'.choose
  have big : K.ncard ≤ X.hub.ncard := Set.ncard_le_ncard f'.lifts.sub_hub (Set.toFinite _)
  rw [f'.card] at big
  have d : Nat.card X.core.ι = X.hub.ncard := Nat.card_coe_set_eq X.hub
  have : 0 < (start f h (ofAnnals P) (ofAnnals Q)).X.hub.ncard * 3 ^ size A :=
    Nat.mul_pos pos (Nat.pow_pos (by norm_num))
  omega

/-- If exactly one input uses the cut formula, then late collection has a result that early
collection does not have. The cut formula and the Annals proofs are arbitrary. -/
theorem time_one (h : Clear Ω c) (n : ¬ (Meets P i ↔ Meets Q j)) :
    ∃ Z, EliminateLate f P Q Z ∧ ¬ EliminateEarly f P Q Z := by
  have n' : ¬ (Meets P i ∧ Meets Q j) := fun k => n (iff_of_true k.1 k.2)
  by_cases hP : Meets P i
  · obtain ⟨u,_,a⟩ := (ofAnnals_reaches P i).mpr hP
    obtain ⟨k,s,a,b⟩ := flat_link (ofAnnals_lifts P) f.first ⟨u,a⟩
    exact time_host h n' (start_host_left h a b)
  · have hQ : Meets Q j := by
      by_contra hQ; exact n (iff_of_false hP hQ)
    obtain ⟨u,_,a⟩ := (ofAnnals_reaches Q j).mpr hQ
    obtain ⟨k,s,a,b⟩ := flat_link (ofAnnals_lifts Q) f.second ⟨u,a⟩
    exact time_host h n' (start_host_right h a b)

/-- **A necessary condition for every cut formula.** If the time of collection does not matter,
then both inputs use the cut formula or neither does. At a literal this is `timing_iff`. -/
theorem time_needs (h : Clear Ω c) (e : ∀ Z, Eliminate f P Q Z ↔ EliminateEarly f P Q Z) :
    Meets P i ↔ Meets Q j := by
  by_contra n
  obtain ⟨Z,a,b⟩ := time_one h n
  exact b ((e Z).mp a.any)

end Time

end PWS.LKStar.Hughes
