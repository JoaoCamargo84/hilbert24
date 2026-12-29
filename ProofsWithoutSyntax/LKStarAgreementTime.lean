import ProofsWithoutSyntax.LKStarAgreementApart
import ProofsWithoutSyntax.LKStarAgreementTrace
import ProofsWithoutSyntax.LKStarHughesRounds

/-!
# When the time of collection matters

Links with no end at a cut are copied into all three projections of a compound step. If neither
input uses the cut formula, nothing can ever be collected, and the time does not matter. If
exactly one input uses it, early collection leaves only such links and their number is known.
Without collection a link of the input that uses the cut can be led to a literal cut, where all
these links are copied once more. So the time matters.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Image (Annals)
open Perm (Addr ASeq)
open Linking State

variable {S T : State} {c : Addr}

/-- Links outside the cuts that lift by themselves. -/
structure Block (S : State) (M : Set S.X.ι) : Prop where
  out : ∀ u : Token S.X.ι, u.1 ∈ M → S.Out u
  lifts : S.X.Lifts M

/-- The number of compound steps in a run from S. -/
def pend (S : State) : ℕ := ∑ d ∈ S.cuts, bulk (S.Γ d) / 2

lemma bulk_cut (A : Formula) : bulk (some (conj A A.dual)) / 2 = size A := by
  simp only [bulk,Option.elim,size,size_dual]; omega

lemma pend_literal (m : c ∈ S.cuts) {x s} (k : S.Γ c = some (conj (lit x s) (lit x (!s))))
    (out : T.Γ = Function.update S.Γ c none) (cuts : T.cuts = S.cuts.erase c) : pend T = pend S := by
  unfold pend
  rw [cuts,out,← Finset.add_sum_erase S.cuts (fun d => bulk (S.Γ d) / 2) m,k]
  have : bulk (some (conj (lit x s) (lit x (!s)))) / 2 = 0 := by simp [bulk,size]
  rw [this,zero_add]
  exact Finset.sum_congr rfl fun d m => by rw [Function.update_of_ne (Finset.ne_of_mem_erase m)]

lemma pend_compound (ok : S.Ok) (m : c ∈ S.cuts) {A₀ A₁ B : Formula}
    (k : S.Γ c = some (conj B B.dual)) (sz : size B = size A₀ + size A₁ + 1)
    (out : T.Γ = split S.Γ c (conj A₀ A₀.dual) (conj A₁ A₁.dual))
    (cuts : T.cuts = insert (0 :: c) (insert (1 :: c) (S.cuts.erase c))) :
    pend S = pend T + 1 := by
  have fr := ok.fresh m
  have n0 : 0 :: c ∉ S.cuts := fun m => ok.live m fr.low
  have n1 : 1 :: c ∉ S.cuts := fun m => ok.live m fr.high
  unfold pend
  rw [cuts,out,Finset.sum_insert (by simp [n0]),Finset.sum_insert (by simp [n1]),split_low,
    split_high,← Finset.add_sum_erase S.cuts (fun d => bulk (S.Γ d) / 2) m,k]
  have : ∑ y ∈ S.cuts.erase c, bulk (split S.Γ c (conj A₀ A₀.dual) (conj A₁ A₁.dual) y) / 2 =
      ∑ y ∈ S.cuts.erase c, bulk (S.Γ y) / 2 := Finset.sum_congr rfl fun y m => by
    rw [split_off (Finset.ne_of_mem_erase m) (fr.off (ok.live (Finset.mem_of_mem_erase m)))]
  rw [this,bulk_cut,bulk_cut,bulk_cut,sz]
  omega

lemma raw_same {Γ Δ : ASeq} {l m : Loc} (e : Δ l.1 = Γ l.1) : (raw Δ).Adj l m ↔ (raw Γ).Adj l m := by
  change (_ ∧ _) ↔ (_ ∧ _)
  rw [e]

/-! ## Compound steps -/

lemma block_compound (ok : S.Ok) (m : c ∈ S.cuts) {A₀ A₁ : Formula} {o : Bool}
    (out : T.Γ = split S.Γ c A₀ A₁)
    (cuts : T.cuts = insert (0 :: c) (insert (1 :: c) (S.cuts.erase c)))
    (sh : T.X.Shows ((S.X.table.compound c).pick
      (Subtype.val : {q // S.X.table.Part c o q} → S.X.ι × Option Bool)))
    {M : Set S.X.ι} (b : Block S M) :
    ∃ M' : Set T.X.ι, Block T M' ∧ M'.ncard = 3 * M.ncard ∧ (M = Set.univ → M' = Set.univ) := by
  obtain ⟨e,adj,loc⟩ := sh
  have fr := ok.fresh m
  have away {u : Token S.X.ι} (h : u.1 ∈ M) : (S.X.loc u).1 ≠ c := fun e => b.out u h (e ▸ m)
  have part (k : S.X.ι) (h : k ∈ M) (x : Option Bool) : S.X.table.Part c o (k,x) := by
    cases x with
    | none => exact fun r p => away (u:=(k,r)) h p.1
    | some x => exact fun r => ⟨fun p => away (u:=(k,r)) h p.1,fun p => away (u:=(k,r)) h p.1⟩
  let F (q : M × Option Bool) : T.X.ι := e ⟨(q.1.val,q.2),part _ q.1.property _⟩
  have inj : Function.Injective F := fun q q' h => by
    have := congrArg Subtype.val (e.injective h)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst this)) (congrArg Prod.snd this :)
  have locF (q) (r : Bool) : T.X.loc (F q,r) = S.X.loc (q.1.val,r) :=
    (loc (⟨(q.1.val,q.2),part _ q.1.property _⟩,r)).trans (move_off (away (u:=(q.1.val,r)) q.1.property))
  have rootF (q : M × Option Bool) (r : Bool) : T.Γ (S.X.loc (q.1.val,r)).1 = S.Γ (S.X.loc (q.1.val,r)).1 := by
    rw [out,split_off (away (u:=(q.1.val,r)) q.1.property) (fr.off (S.X.leaf _).live)]
  refine ⟨Set.range F,⟨?_,?_⟩,?_,?_⟩
  · rintro ⟨_,r⟩ ⟨q,rfl⟩
    change (T.X.loc (F q,r)).1 ∉ _
    have n := fr.off (S.X.leaf (q.1.val,r)).live
    rw [locF,cuts]
    simp only [Finset.mem_insert,Finset.mem_erase,not_or,not_and]
    exact ⟨n.1,n.2,fun _ => b.out (q.1.val,r) q.1.property⟩
  · rintro ⟨_,r⟩ ⟨q,rfl⟩ y a
    rw [locF,raw_same (rootF q r)] at a
    obtain ⟨v,mv,ed,n⟩ := b.lifts (u:=(q.1.val,r)) q.1.property a
    refine ⟨(F (⟨v.1,mv⟩,q.2),v.2),⟨_,rfl⟩,?_,?_⟩
    · refine (adj (⟨(q.1.val,q.2),part _ q.1.property _⟩,r) (⟨(v.1,q.2),part _ mv _⟩,v.2)).mpr ?_
      change (if q.2 = q.2 then _ else _) = true
      rw [ite_eq_left rfl]
      exact decide_eq_true_iff.mpr ed
    · rw [locF,raw_same (rootF (⟨v.1,mv⟩,q.2) v.2)]; exact n
  · rw [← Set.image_univ,Set.ncard_image_of_injective _ inj,Set.ncard_univ,Nat.card_prod,
      Nat.card_eq_fintype_card (α:=Option Bool)]
    change Nat.card M * 3 = _
    rw [Nat.card_coe_set_eq,mul_comm]
  · rintro rfl
    refine Set.eq_univ_iff_forall.mpr fun z => ?_
    obtain ⟨⟨⟨k,x⟩,p⟩,rfl⟩ := e.surjective z
    exact ⟨(⟨k,trivial⟩,x),rfl⟩

/-! ## Literal steps -/

section Literal

variable {t : Bool} {M : Set S.X.ι}

/-- A block stays among the hosts. For every host at the cut there is a further copy. -/
lemma block_literal (m : c ∈ S.cuts) (out : T.Γ = Function.update S.Γ c none)
    (cuts : T.cuts = S.cuts.erase c)
    (sh : T.X.Shows ((S.X.table.literal c).pick
      (Subtype.val : {q // S.X.table.Slot c t q} → S.X.ι ⊕ S.X.ι × S.X.ι)))
    (b : Block S M) :
    (∃ M' : Set T.X.ι, Block T M' ∧ M'.ncard = M.ncard ∧ (M = Set.univ → M' = Set.univ)) ∧
      ∀ h : S.X.ι, (S.X.loc (h,t)).1 = c → (S.X.loc (h,!t)).1 ≠ c →
        ∃ M' : Set T.X.ι, Block T M' ∧ M'.ncard = 2 * M.ncard := by
  obtain ⟨e,adj,loc⟩ := sh
  have away {u : Token S.X.ι} (h : u.1 ∈ M) : (S.X.loc u).1 ≠ c := fun e => b.out u h (e ▸ m)
  -- a family of copies, marked by the host or by nothing
  have go (H : Option S.X.ι → Prop) (hosts : ∀ h, H (some h) → (S.X.loc (h,t)).1 = c ∧
      (S.X.loc (h,!t)).1 ≠ c) : ∃ F : M × {h // H h} → T.X.ι, Function.Injective F ∧
        Block T (Set.range F) ∧ ∀ q (p : S.X.table.Slot c t q),
          (∀ k (w : k ∈ M) (n : H none), q = .inl k → F (⟨k,w⟩,⟨none,n⟩) = e ⟨q,p⟩) := by
    let code (q : M × {h // H h}) : S.X.ι ⊕ S.X.ι × S.X.ι :=
      match q with
      | (k,⟨none,_⟩) => .inl k.val
      | (k,⟨some h,_⟩) => .inr (h,k.val)
    have slot (q) : S.X.table.Slot c t (code q) := by
      obtain ⟨⟨k,w⟩,⟨_|h,p⟩⟩ := q
      · exact ⟨away (u:=(k,t)) w,away (u:=(k,!t)) w⟩
      · exact ⟨(hosts h p).1,(hosts h p).2,away (u:=(k,t)) w⟩
    let F (q) := e ⟨code q,slot q⟩
    have src (q) (r : Bool) : S.X.table.source c (code q,r) =
        match q.2.val with | none => .inl (q.1.val,r) | some h => .inr (h,(q.1.val,r)) := by
      obtain ⟨⟨k,w⟩,⟨_|h,p⟩⟩ := q
      · rfl
      · exact ite_eq_right (away (u:=(k,r)) w)
    have locF (q) (r : Bool) : T.X.loc (F q,r) = S.X.loc (q.1.val,r) := by
      refine (loc (⟨code q,slot q⟩,r)).trans ?_
      change Sum.elim S.X.loc (fun p => S.X.loc p.2) (S.X.table.source c (code q,r)) = _
      rw [src]
      obtain ⟨⟨k,w⟩,⟨_|h,p⟩⟩ := q <;> rfl
    have rootF (q : M × {h // H h}) (r : Bool) :
        T.Γ (S.X.loc (q.1.val,r)).1 = S.Γ (S.X.loc (q.1.val,r)).1 := by
      rw [out,Function.update_of_ne (away (u:=(q.1.val,r)) q.1.property)]
    refine ⟨F,fun q q' h => ?_,⟨?_,?_⟩,fun q p k w n f => ?_⟩
    · have := congrArg Subtype.val (e.injective h)
      obtain ⟨⟨k,w⟩,⟨_|h,p⟩⟩ := q <;> obtain ⟨⟨k',w'⟩,⟨_|h',p'⟩⟩ := q'
      · cases Sum.inl.inj this; rfl
      · cases this
      · cases this
      · cases Sum.inr.inj this; rfl
    · rintro ⟨_,r⟩ ⟨q,rfl⟩
      change (T.X.loc (F q,r)).1 ∉ _
      rw [locF,cuts]
      exact fun x => b.out (q.1.val,r) q.1.property (Finset.mem_of_mem_erase x)
    · rintro ⟨_,r⟩ ⟨q,rfl⟩ y a
      rw [locF,raw_same (rootF q r)] at a
      obtain ⟨v,mv,ed,n⟩ := b.lifts (u:=(q.1.val,r)) q.1.property a
      refine ⟨(F (⟨v.1,mv⟩,q.2),v.2),⟨_,rfl⟩,?_,?_⟩
      · refine (adj (⟨code q,slot q⟩,r) (⟨code (⟨v.1,mv⟩,q.2),slot _⟩,v.2)).mpr ?_
        change S.X.table.sheet (S.X.table.source c (code q,r))
          (S.X.table.source c (code (⟨v.1,mv⟩,q.2),v.2)) = true
        rw [src,src]
        obtain ⟨⟨k,w⟩,⟨_|h,p⟩⟩ := q
        · exact decide_eq_true_iff.mpr ed
        · change (decide (h = h) && decide _) = true
          rw [Bool.and_eq_true,decide_eq_true_iff,decide_eq_true_iff]
          exact ⟨rfl,ed⟩
      · rw [locF,raw_same (rootF (⟨v.1,mv⟩,q.2) v.2)]; exact n
    · subst f; rfl
  have card {H : Option S.X.ι → Prop} {F : M × {h // H h} → T.X.ι} (inj : Function.Injective F) :
      (Set.range F).ncard = M.ncard * Nat.card {h // H h} := by
    rw [← Set.image_univ,Set.ncard_image_of_injective _ inj,Set.ncard_univ,Nat.card_prod,
      Nat.card_coe_set_eq]
  constructor
  · obtain ⟨F,inj,bl,on⟩ := go (fun h => h = none) (fun h e => by cases e)
    refine ⟨_,bl,?_,?_⟩
    · rw [card inj]; simp
    · rintro rfl
      refine Set.eq_univ_iff_forall.mpr fun z => ?_
      obtain ⟨⟨q,p⟩,rfl⟩ := e.surjective z
      rcases q with k|⟨h,k⟩
      · exact ⟨_,on _ p k trivial rfl rfl⟩
      · exact (away (u:=(h,t)) trivial p.1).elim
  · intro h a a'
    obtain ⟨F,inj,bl,_⟩ := go (fun x => x = none ∨ x = some h) (fun x e => by
      rcases e with e|e
      · cases e
      · cases Option.some.inj e; exact ⟨a,a'⟩)
    refine ⟨_,bl,?_⟩
    rw [card inj,mul_comm]
    congr 1
    have : ({x | x = none ∨ x = some h} : Set (Option S.X.ι)).ncard = 2 :=
      Set.ncard_pair (a:=none) (b:=some h) (by simp)
    rw [← this,← Nat.card_coe_set_eq]; rfl

end Literal

/-! ## Any step -/

/-- The number of links that a block has at the end. -/
def yield_ (S : State) (M : Set S.X.ι) : ℕ := 3 ^ pend S * M.ncard

lemma Block.cut {M : Set S.X.ι} (b : Block S M) (ok : S.Ok) (m : c ∈ S.cuts) (r : Cut S c T) :
    ∃ M' : Set T.X.ι, Block T M' ∧ yield_ T M' = yield_ S M ∧ (M = Set.univ → M' = Set.univ) := by
  have all (o : Bool) (q) : S.X.table.Part c o q ↔
      ∃ m : {q // S.X.table.Part c o q}, m.val = q := ⟨fun h => ⟨⟨q,h⟩,rfl⟩,fun ⟨m,e⟩ => e ▸ m.property⟩
  obtain ⟨B,k⟩ := ok.cut c m
  cases B with
  | lit x s =>
    obtain ⟨out,cuts,side,sh⟩ := r.shows_literal S.X.table_shows k
    have sh := sh (ψ:=(Subtype.val : {q // S.X.table.Slot c (cond side (!s) s) q} → _))
      Subtype.val_injective fun q => ⟨fun h => ⟨⟨q,h⟩,rfl⟩,fun ⟨m,e⟩ => e ▸ m.property⟩
    obtain ⟨M',b',n,u⟩ := (block_literal m out cuts sh b).1
    exact ⟨M',b',by unfold yield_; rw [n,pend_literal m k out cuts],u⟩
  | disj A₀ A₁ =>
    obtain ⟨out,cuts,sh⟩ := r.shows_or S.X.table_shows k Subtype.val_injective (all false)
    obtain ⟨M',b',n,u⟩ := block_compound ok m out cuts sh b
    exact ⟨M',b',by unfold yield_; rw [n,pend_compound ok m k rfl out cuts,pow_succ]; ring,u⟩
  | conj A₀ A₁ =>
    obtain ⟨out,cuts,sh⟩ := r.shows_and S.X.table_shows k Subtype.val_injective (all true)
    obtain ⟨M',b',n,u⟩ := block_compound ok m out cuts sh b
    exact ⟨M',b',by unfold yield_; rw [n,pend_compound ok m k rfl out cuts,pow_succ]; ring,u⟩

lemma Lifts.fine {Γ : ASeq} {X : Linking Γ} {M K : Set X.ι} (h : X.Lifts M) (s : M ⊆ K) {i : X.ι}
    (f : X.Fails K i) : i ∉ M := fun m => by
  obtain ⟨b,y,a,n⟩ := f
  obtain ⟨v,mv,e,k⟩ := h (u:=(i,b)) m a
  exact k (n v (s mv) e)

lemma Block.collect {M : Set S.X.ι} (b : Block S M) (r : Collects S T) :
    ∃ M' : Set T.X.ι, Block T M' ∧ yield_ T M' = yield_ S M := by
  obtain ⟨Θ,K,Y⟩ := T
  obtain ⟨out,cuts,i,f,iso⟩ := r
  cases out
  obtain rfl : K = S.cuts := cuts
  have off := Lifts.fine b.lifts (Set.subset_univ _) f
  obtain ⟨φ,adj,loc⟩ := iso
  let v (k : (S.X.keep {i}ᶜ).ι) : S.X.ι := k.val
  have inj : Function.Injective v := Subtype.val_injective
  let M₀ : Set (S.X.keep {i}ᶜ).ι := v ⁻¹' M
  have im : v '' M₀ = M := by
    ext k; constructor
    · rintro ⟨k,m,rfl⟩; exact m
    · exact fun m => ⟨⟨k,fun e => off (e ▸ m)⟩,m,rfl⟩
  have lift : (S.X.keep {i}ᶜ).Lifts M₀ := by
    rintro ⟨k,s⟩ m y a
    obtain ⟨w,mw,e,n⟩ := b.lifts (u:=(v k,s)) m a
    exact ⟨(⟨w.1,fun e => off (e ▸ mw)⟩,w.2),mw,e,n⟩
  refine ⟨φ '' M₀,⟨?_,(lifts_equiv adj loc).mp lift⟩,?_⟩
  · rintro ⟨_,s⟩ ⟨k,m,rfl⟩
    change (Y.loc (φ k,s)).1 ∉ _
    rw [show Y.loc (φ k,s) = _ from loc (k,s)]
    exact b.out (v k,s) m
  · change 3 ^ pend S * _ = 3 ^ pend S * _
    rw [Set.ncard_image_of_injective _ φ.injective,← Set.ncard_image_of_injective M₀ inj,im]

/-- Every result from S has at least the links that come from a block of S. -/
theorem Block.outcome {Ω : ASeq} {M : Set S.X.ι} (b : Block S M) (ok : S.Ok) {Z : Annals Ω}
    (h : Outcome S Z) : yield_ S M ≤ Fintype.card (ofAnnals Z).ι := by
  obtain ⟨T,r,⟨n,l⟩,iso⟩ := h
  have go : T.Ok ∧ ∃ M' : Set T.X.ι, Block T M' ∧ yield_ T M' = yield_ S M := by
    clear iso n l
    induction r with
    | refl => exact ⟨ok,M,b,rfl⟩
    | tail _ r ih =>
      obtain ⟨ok,M',b,e⟩ := ih
      refine ⟨(r.ok ok).1,?_⟩
      rcases r with ⟨c,m,r⟩|r
      · obtain ⟨M'',b,e',_⟩ := b.cut ok m r
        exact ⟨M'',b,e'.trans e⟩
      · obtain ⟨M'',b,e'⟩ := b.collect r
        exact ⟨M'',b,e'.trans e⟩
  obtain ⟨_,M',_,e⟩ := go
  rw [← e,← iso.card]
  unfold yield_ pend
  rw [n,Finset.sum_empty,pow_zero,one_mul,← Nat.card_eq_fintype_card,← Set.ncard_univ]
  exact Set.ncard_le_ncard (Set.subset_univ _)

/-! ## Neither input uses the cut -/

/-- Nothing can be collected, now or later. -/
lemma whole_run (ok : S.Ok) (b : Block S Set.univ) (r : Run S T) :
    Relation.ReflTransGen Eager S T ∧ T.Ok ∧ Block T Set.univ ∧
      yield_ T Set.univ = yield_ S Set.univ := by
  induction r with
  | refl => exact ⟨.refl,ok,b,rfl⟩
  | tail _ r ih =>
    obtain ⟨r',ok,b,e⟩ := ih
    refine ⟨r'.tail ?_,(r.ok ok).1,?_⟩
    · rcases r with r|r
      · exact .inr ⟨b.lifts,r⟩
      · exact .inl r
    · rcases r with ⟨c,m,r⟩|⟨_,_,i,f,_⟩
      · obtain ⟨M',b',e',u⟩ := b.cut ok m r
        cases u rfl
        exact ⟨b',e'.trans e⟩
      · exact (Lifts.fine b.lifts (Set.subset_univ _) f trivial).elim

end PWS.LKStar.Hughes
