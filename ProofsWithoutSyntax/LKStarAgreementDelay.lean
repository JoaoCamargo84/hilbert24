import ProofsWithoutSyntax.LKStarAgreementTime
import ProofsWithoutSyntax.LKStarAgreementStep

/-!
# Inputs that miss the cut formula

`missed_timing`: if at least one input does not use the cut formula, the time of collection
matters iff the other one uses it. This holds for all Annals proofs and all cut formulas.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Image (Annals)
open Perm (Addr ASeq)
open Linking State

variable {S T : State} {c : Addr} {Ω Γ Δ : ASeq} {i j : Addr} {A : Formula} {Z : Annals Ω}

/-! ## The number of links of an early result -/

lemma Block.iso {Γ : ASeq} {K : Finset Addr} {X Y : Linking Γ} (b : Block ⟨Γ,K,X⟩ Set.univ)
    (e : X.Iso Y) : Block ⟨Γ,K,Y⟩ Set.univ ∧ yield_ ⟨Γ,K,Y⟩ Set.univ = yield_ ⟨Γ,K,X⟩ Set.univ := by
  refine ⟨⟨fun u _ => ?_,e.lifts.mp b.lifts⟩,?_⟩
  · obtain ⟨φ,_,loc⟩ := e.symm
    have := b.out (φ u.1,u.2) trivial
    change (X.loc _).1 ∉ _ at this
    rwa [loc] at this
  · change 3 ^ _ * _ = 3 ^ _ * _
    rw [Set.ncard_univ,Set.ncard_univ,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,e.card]
    rfl

/-- If the hub has no end at a cut, all early results have the same number of links. -/
theorem early_card (ok : S.Ok) (b : Block ⟨S.Γ,S.cuts,S.X.core⟩ Set.univ) (h : Early S Z) :
    Fintype.card (ofAnnals Z).ι = yield_ ⟨S.Γ,S.cuts,S.X.core⟩ Set.univ := by
  obtain ⟨t,r,n,i⟩ := h.rounds
  clear h
  have go : S.Ok → Block ⟨S.Γ,S.cuts,S.X.core⟩ Set.univ →
      yield_ ⟨t.Γ,t.cuts,t.X.core⟩ Set.univ = yield_ ⟨S.Γ,S.cuts,S.X.core⟩ Set.univ := by
    clear ok b
    induction r using Relation.ReflTransGen.head_induction_on with
    | refl => exact fun _ _ => rfl
    | @head S u st _ ih =>
      intro ok b
      obtain ⟨Y,e,c,m,r⟩ := st
      obtain ⟨b',e'⟩ := b.iso e
      obtain ⟨M,b'',e'',w⟩ := b'.cut ⟨ok.cut,ok.clear⟩ m r
      cases w rfl
      obtain ⟨b₃,e₃⟩ := Block.iso b'' (core_self b''.lifts).symm
      exact (ih (r.ok ⟨ok.cut,ok.clear⟩ m).1 b₃).trans (e₃.trans (e''.trans e'))
  rw [← go ok b,← i.card]
  unfold yield_ pend
  change _ = 3 ^ (∑ d ∈ t.cuts,_) * _
  rw [n,Finset.sum_empty,pow_zero,one_mul,Set.ncard_univ,Nat.card_eq_fintype_card]

/-! ## A link that reaches a literal cut -/

lemma two_ends {κ : Type} (u : Token κ) (r : Bool) : (u.1,r) = u ∨ (u.1,r) = mate u := by
  obtain ⟨k,b⟩ := u
  cases b <;> cases r <;> simp [mate]

theorem lead : ∀ (n : ℕ) (S : State) (M : Set S.X.ι) (u : Token S.X.ι), S.Ok → Block S M →
    (S.X.loc u).1 ∈ S.cuts → (S.X.loc u).2.length = n →
      ¬ (raw S.Γ).Adj (S.X.loc u) (S.X.loc (mate u)) →
        ∃ T, Run S T ∧ ∃ M' : Set T.X.ι, Block T M' ∧ yield_ T M' = 2 * yield_ S M := by
  intro n
  induction n with
  | zero =>
    intro S M u ok b m len _
    obtain ⟨B,k⟩ := ok.cut _ m
    obtain ⟨p,l,t⟩ := (S.X.leaf u).at_root k rfl
    rw [l] at len
    obtain rfl := List.length_eq_zero_iff.mp len
    exact t.elim
  | succ n ih =>
    intro S M u ok b m len apart
    generalize hc : (S.X.loc u).1 = c at m
    obtain ⟨B,k⟩ := ok.cut c m
    by_cases lits : ∃ x s, S.Γ c = some (conj (lit x s) (lit x (!s)))
    · -- the link is a host
      obtain ⟨x,s,k'⟩ := lits
      let side : Bool := if u.2 = s then true else false
      have hside : cond side (!(!s)) (!s) = u.2 := by
        by_cases e : u.2 = s
        · simp [side,e]
        · simp only [side,e,ite_false]; cases h : u.2 <;> cases s <;> simp_all
      have hside' : ∃ side : Bool, cond side (!s) s = u.2 := by
        by_cases e : u.2 = s
        · exact ⟨false,e.symm⟩
        · exact ⟨true,by cases h : u.2 <;> cases s <;> simp_all⟩
      clear hside side
      obtain ⟨side,hs⟩ := hside'
      let T : State := ⟨_,S.cuts.erase c,S.X.literal k' side⟩
      have sh := S.X.table_shows.literal k' side
        (ψ:=(Subtype.val : {q // S.X.table.Slot c (cond side (!s) s) q} → _))
        Subtype.val_injective fun q => ⟨fun h => ⟨⟨q,h⟩,rfl⟩,fun ⟨m,e⟩ => e ▸ m.property⟩
      have far : (S.X.loc (u.1,!u.2)).1 ≠ c := by
        intro e
        -- both ends would be at the same literal
        obtain ⟨p,l,t⟩ := (S.X.leaf u).at_root k' hc
        obtain ⟨q,l',t'⟩ := (S.X.leaf (u.1,!u.2)).at_root k' e
        obtain ⟨b₁,p,rfl,w⟩ := spot_conj.mp t
        obtain ⟨b₂,q,rfl,w'⟩ := spot_conj.mp t'
        have ep : p = [] := by cases p with
          | nil => rfl
          | cons => cases b₁ <;> exact w.elim
        have eq : q = [] := by cases q with
          | nil => rfl
          | cons => cases b₂ <;> exact w'.elim
        subst ep eq
        by_cases d : b₁ = b₂
        · subst d
          have a := S.X.leaf u
          have a' := S.X.leaf (u.1,!u.2)
          rw [l] at a
          rw [l'] at a'
          have := leaf_unique a a'
          unfold Graph.litLabel at this
          cases h : u.2 <;> simp [h] at this
        · refine apart ?_
          change (raw S.Γ).Adj (S.X.loc u) (S.X.loc (u.1,!u.2))
          rw [l,l']
          refine (raw_at (l:=(c,[b₁])) k').mpr ⟨rfl,?_⟩
          obtain rfl : b₂ = !b₁ := by cases b₁ <;> cases b₂ <;> simp_all
          exact cross_between w w'
      obtain ⟨M',b',e⟩ := (block_literal (T:=T) m rfl rfl sh b).2 u.1 (by rw [hs]; exact hc)
        (by rw [hs]; exact far)
      refine ⟨T,.single (.inl ⟨c,m,.literal x s side k' rfl rfl (Linking.Iso.refl _)⟩),M',b',?_⟩
      unfold yield_
      rw [e,pend_literal (S:=S) (T:=T) m k' rfl rfl]; ring
    · push Not at lits
      obtain ⟨T,r⟩ := progress ok m
      obtain ⟨M',b',e',_⟩ := b.cut ok m r
      obtain ⟨o,op,cuts,sh⟩ := cut_halves ok m r lits
      obtain ⟨e,adj,loc⟩ := sh
      obtain ⟨s,y,p,l⟩ := op.deep (S.X.leaf u) hc
      -- the projection that keeps the link
      have twin : (S.X.loc (mate u)).1 = c → ∃ y' q, S.X.loc (mate u) = (c,s :: y' :: q) ∧
          (s = !o → y' = y) := by
        intro h
        obtain ⟨s',y',q,l'⟩ := op.deep (S.X.leaf (mate u)) h
        have es : s' = s := by
          by_contra d
          obtain rfl : s' = !s := by cases s <;> cases s' <;> simp_all
          refine apart ?_
          rw [l,l']
          have a := S.X.leaf u
          have a' := S.X.leaf (mate u)
          rw [l] at a; rw [l'] at a'
          exact op.cross a a'
        subst es
        refine ⟨y',q,l',fun h => ?_⟩
        by_contra d
        refine apart ?_
        have a := S.X.leaf u
        have a' := S.X.leaf (mate u)
        rw [l] at a ⊢; rw [l'] at a' ⊢
        exact (op.apart a a' (Ne.symm d)).mpr (.inr h)
      obtain ⟨x,px⟩ : ∃ x, S.X.table.Part c o (u.1,x) := by
        by_cases h : s = o
        · subst h
          refine ⟨none,fun r w => ?_⟩
          have : S.X.table.loc (u.1,r) = S.X.loc u ∨ S.X.table.loc (u.1,r) = S.X.loc (mate u) :=
            (two_ends u r).imp (congrArg _) (congrArg _)
          rcases this with g|g
          · rw [g,l] at w
            have := (List.cons_prefix_cons.mp w.2).1
            cases s <;> cases this
          · obtain ⟨y',q,l',_⟩ := twin (by rw [← g]; exact w.1)
            rw [g,l'] at w
            have := (List.cons_prefix_cons.mp w.2).1
            cases s <;> cases this
        · obtain rfl : s = !o := by cases s <;> cases o <;> simp_all
          refine ⟨some y,fun r => ?_⟩
          have g : ∀ r, (S.X.table.loc (u.1,r)).1 = c → ∃ q, S.X.table.loc (u.1,r) = (c,(!o) :: y :: q) := by
            intro r hr
            have : S.X.table.loc (u.1,r) = S.X.loc u ∨ S.X.table.loc (u.1,r) = S.X.loc (mate u) :=
            (two_ends u r).imp (congrArg _) (congrArg _)
            rcases this with g|g
            · exact ⟨p,g.trans l⟩
            · obtain ⟨y',q,l',z⟩ := twin (by rw [← g]; exact hr)
              cases z rfl
              exact ⟨q,g.trans l'⟩
          refine ⟨fun w => ?_,fun w => ?_⟩
          · obtain ⟨q,g⟩ := g r w.1
            rw [g] at w
            have := (List.cons_prefix_cons.mp w.2).1
            cases o <;> cases this
          · obtain ⟨q,g⟩ := g r w.1
            rw [g] at w
            have := (List.cons_prefix_cons.mp (List.cons_prefix_cons.mp w.2).2).1
            cases y <;> cases this
      let v : Token T.X.ι := (e ⟨(u.1,x),px⟩,u.2)
      have hv : T.X.loc v = (child c y,s :: p) := by
        refine (loc (⟨(u.1,x),px⟩,u.2)).trans ?_
        change Hughes.move c (S.X.loc u) = _
        rw [l]; cases y <;> exact move_at ..
      have hm : T.X.loc (mate v) = Hughes.move c (S.X.loc (mate u)) := loc (⟨(u.1,x),px⟩,!u.2)
      obtain ⟨T',r',M'',b'',e''⟩ := ih T M' v (r.ok ok m).1 b' (by
          rw [hv,cuts]; cases y <;> simp [child])
        (by rw [hv]; rw [l] at len; simpa using len) (by
          rw [hv,hm]
          intro a
          by_cases h : (S.X.loc (mate u)).1 = c
          · obtain ⟨y',q,l',_⟩ := twin h
            have at_ : Hughes.move c (c,s :: y' :: q) = (child c y',s :: q) := by
              cases y' <;> exact move_at ..
            rw [l',at_] at a
            obtain rfl := child_inj (a.1 : child c y = child c y')
            refine apart ?_
            rw [l,l']; exact op.same.mp a
          · rw [move_off h] at a
            refine (S.X.leaf (mate u)).live ?_
            rw [← (a.1 : child c y = _)]
            exact op.free)
      exact ⟨T',.head (.inl ⟨c,m,r⟩) r',M'',b'',e''.trans (by rw [e'])⟩

/-! ## The inputs -/

variable {f : Compound.Frame Γ Δ Ω i j A} {P : Annals Γ} {Q : Annals Δ}

/-- An end at the cut comes from an end of an input at the cut formula. -/
lemma encode_end (h : Clear Ω c) {u : Token ((ofAnnals P).encode (ofAnnals Q) f h).ι}
    (e : (((ofAnnals P).encode (ofAnnals Q) f h).loc u).1 = c) :
    (∃ n, u = (.inl n.1,n.2) ∧ ((ofAnnals P).loc n).1 = i) ∨
      ∃ n, u = (.inr n.1,n.2) ∧ ((ofAnnals Q).loc n).1 = j := by
  obtain ⟨n|n,s⟩ := u
  · left
    have e : (plant i c false ((ofAnnals P).loc (n,s))).1 = c := e
    refine ⟨(n,s),rfl,?_⟩
    by_contra r
    rw [plant_off r] at e
    exact (plant_first f h).off r ((ofAnnals P).leaf (n,s)).live e
  · right
    have e : (plant j c true ((ofAnnals Q).loc (n,s))).1 = c := e
    refine ⟨(n,s),rfl,?_⟩
    by_contra r
    rw [plant_off r] at e
    exact (plant_second f h).off r ((ofAnnals Q).leaf (n,s)).live e

/-- Unless both inputs use the cut formula, no link of the hub has an end at the cut. -/
lemma missed_block (h : Clear Ω c) (n : ¬ (Meets P i ∧ Meets Q j)) :
    Block (start f h (ofAnnals P) (ofAnnals Q)) (start f h (ofAnnals P) (ofAnnals Q)).X.hub := by
  refine ⟨fun u m e => n ?_,Linking.lifts_hub _⟩
  have e := Finset.mem_singleton.mp e
  obtain ⟨K,lk,m⟩ := m
  have l : ((ofAnnals P).encode (ofAnnals Q) f h).Lifts
      (both (Sum.inl ⁻¹' K) (Sum.inr ⁻¹' K)) := by
    have e : both (Sum.inl ⁻¹' K) (Sum.inr ⁻¹' K) = K := by ext (k|k) <;> exact Iff.rfl
    exact (congrArg _ e).mpr lk
  obtain ⟨_,_,r⟩ := encode_lifts.mp l
  rw [← ofAnnals_reaches,← ofAnnals_reaches]
  have both_ : (ofAnnals P).Reaches (Sum.inl ⁻¹' K) i ∧ (ofAnnals Q).Reaches (Sum.inr ⁻¹' K) j := by
    rcases encode_end (f:=f) h e with ⟨v,q,x⟩|⟨v,q,x⟩
    · have : (ofAnnals P).Reaches (Sum.inl ⁻¹' K) i := ⟨v,by rw [q] at m; exact m,x⟩
      exact ⟨this,r.mp this⟩
    · have : (ofAnnals Q).Reaches (Sum.inr ⁻¹' K) j := ⟨v,by rw [q] at m; exact m,x⟩
      exact ⟨r.mpr this,this⟩
  obtain ⟨⟨u,_,a⟩,v,_,b⟩ := both_
  exact ⟨⟨u,trivial,a⟩,v,trivial,b⟩

lemma core_block {S : State} (b : Block S S.X.hub) :
    Block ⟨S.Γ,S.cuts,S.X.core⟩ Set.univ ∧
      yield_ ⟨S.Γ,S.cuts,S.X.core⟩ Set.univ = yield_ S S.X.hub := by
  refine ⟨⟨fun u _ => b.out (u.1.val,u.2) u.1.property,S.X.core_lifts⟩,?_⟩
  change 3 ^ pend S * _ = 3 ^ pend S * _
  rw [Set.ncard_univ,← Nat.card_coe_set_eq]; rfl

/-- If neither input uses the cut formula, the time of collection does not matter. -/
theorem unused_timing (hP : ¬ Meets P i) (hQ : ¬ Meets Q j) (Z : Annals Ω) :
    Eliminate f P Q Z ↔ EliminateEarly f P Q Z := by
  refine ⟨?_,EliminateEarly.any⟩
  rintro ⟨c,h,T,r,stop,iso⟩
  have all : (start f h (ofAnnals P) (ofAnnals Q)).X.hub = Set.univ := by
    refine hub_univ.mpr ?_
    have e : (Set.univ : Set ((ofAnnals P).ι ⊕ (ofAnnals Q).ι)) = both Set.univ Set.univ := by
      ext (k|k) <;> exact Iff.rfl
    refine (congrArg _ e).mpr ((encode_lifts (f:=f) (h:=h)).mpr
      ⟨ofAnnals_lifts P,ofAnnals_lifts Q,?_⟩)
    rw [ofAnnals_reaches,ofAnnals_reaches]
    exact iff_of_false hP hQ
  have b := missed_block (P:=P) (Q:=Q) (f:=f) h (fun x => hP x.1)
  rw [all] at b
  exact ⟨c,h,T,(whole_run (start_ok h) b r).1,stop,iso⟩

/-- If exactly one input uses the cut formula, the time of collection matters. -/
theorem missed_differs (tP : Perm.Incomp Γ) (tQ : Perm.Incomp Δ) (fin : (Image.rootsOf Ω).Finite)
    (n : ¬ (Meets P i ↔ Meets Q j)) : ∃ Z, Eliminate f P Q Z ∧ ¬ EliminateEarly f P Q Z := by
  obtain ⟨c,h⟩ := exists_clear fin
  let S := start f h (ofAnnals P) (ofAnnals Q)
  have b : Block S S.X.hub := missed_block h fun x => n (iff_of_true x.1 x.2)
  have lax : S.X.Lax := start_lax h P Q
  -- a link at the cut that no conjunction separates
  obtain ⟨u,hu,ap⟩ : ∃ u : Token S.X.ι, (S.X.loc u).1 = c ∧
      ¬ (raw S.Γ).Adj (S.X.loc u) (S.X.loc (mate u)) := by
    by_cases hP : Meets P i
    · obtain ⟨u,hu,a⟩ := meets_link tP (ofAnnals_lifts P) ((ofAnnals_reaches P i).mpr hP)
      refine ⟨(.inl u.1,u.2),?_,fun r => a ?_⟩
      · change (plant i c false ((ofAnnals P).loc u)).1 = c
        unfold plant; rw [ite_eq_left hu]
      · exact ((plant_first f h).adj ((ofAnnals P).leaf _) ((ofAnnals P).leaf _)).mp r
    · have hQ : Meets Q j := by by_contra hQ; exact n (iff_of_false hP hQ)
      obtain ⟨u,hu,a⟩ := meets_link tQ (ofAnnals_lifts Q) ((ofAnnals_reaches Q j).mpr hQ)
      refine ⟨(.inr u.1,u.2),?_,fun r => a ?_⟩
      · change (plant j c true ((ofAnnals Q).loc u)).1 = c
        unfold plant; rw [ite_eq_left hu]
      · exact ((plant_second f h).adj ((ofAnnals Q).leaf _) ((ofAnnals Q).leaf _)).mp r
  obtain ⟨T,r,M,bT,e⟩ := lead _ S _ u (start_ok h) b (hu ▸ Finset.mem_singleton_self c) rfl ap
  have okT : T.Ok ∧ T.rest = S.rest ∧ T.X.Lax := by
    clear e bT M
    induction r with
    | refl => exact ⟨start_ok h,rfl,lax⟩
    | tail _ r ih => exact ⟨(r.ok ih.1).1,(r.ok ih.1).2.trans ih.2.1,r.lax ih.2.2⟩
  obtain ⟨Z,z⟩ := early_total okT.1 okT.2.2 (okT.2.1.trans (start_rest h))
  have big := bT.outcome okT.1 z.outcome
  obtain ⟨T',r',k⟩ := z.outcome
  refine ⟨Z,⟨c,h,T',r.trans r',k⟩,fun early => ?_⟩
  obtain ⟨b',e'⟩ := core_block b
  have small := early_card (start_ok h) b' ((eliminateEarly_iff h).mp early)
  rw [small] at big
  have pos : 0 < yield_ S S.X.hub :=
    Nat.mul_pos (Nat.pow_pos (by decide)) ((Set.ncard_pos (Set.toFinite _)).mpr lax)
  have e' : yield_ ⟨S.Γ,S.cuts,S.X.core⟩ Set.univ = yield_ S S.X.hub := e'
  have big : yield_ T M ≤ yield_ ⟨S.Γ,S.cuts,S.X.core⟩ Set.univ := big
  omega

/-- If the time of collection does not matter, both inputs use the cut formula or neither. -/
theorem timing_meets (tP : Perm.Incomp Γ) (tQ : Perm.Incomp Δ) (fin : (Image.rootsOf Ω).Finite)
    (h : ∀ Z, Eliminate f P Q Z ↔ EliminateEarly f P Q Z) : Meets P i ↔ Meets Q j := by
  by_contra n
  obtain ⟨Z,a,b⟩ := missed_differs (f:=f) tP tQ fin n
  exact b ((h Z).mp a)

/-- The criterion if some input misses the cut formula. -/
theorem missed_timing (tP : Perm.Incomp Γ) (tQ : Perm.Incomp Δ) (fin : (Image.rootsOf Ω).Finite)
    (n : ¬ (Meets P i ∧ Meets Q j)) :
    (∀ Z, Eliminate f P Q Z ↔ EliminateEarly f P Q Z) ↔ (Meets P i ↔ Meets Q j) := by
  refine ⟨timing_meets tP tQ fin,fun e => ?_⟩
  have hP : ¬ Meets P i := fun h => n ⟨h,e.mp h⟩
  exact unused_timing hP fun h => hP (e.mpr h)

end PWS.LKStar.Hughes
