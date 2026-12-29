import ProofsWithoutSyntax.LKStarAgreementStep

/-!
# The hub after a compound step in a good state

`compound_turn` shows that the step duplicates nothing, and `compound_good` that the next state is
good again.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Image (Annals)
open Perm (Addr ASeq)
open Linking

variable {S : State} {c : Addr} {o : Bool} {Γ' : ASeq}

/-- The leaf l of the cut c is kept by the projection m. -/
def Mine (c : Addr) (o : Bool) (l : Loc) : Option Bool → Prop
  | none => ∃ b p, l = (c,o :: b :: p)
  | some b => ∃ p, l = (c,(!o) :: b :: p)

lemma Mine.root {l : Loc} {m : Option Bool} (h : Mine c o l m) : l.1 = c := by
  cases m with
  | none => obtain ⟨_,_,rfl⟩ := h; rfl
  | some => obtain ⟨_,rfl⟩ := h; rfl

/-- The link k hangs together with an end that the projection m keeps. -/
def Own (S : State) (c : Addr) (o : Bool) (k : S.X.ι) (m : Option Bool) : Prop :=
  ∃ v, Mine c o (S.X.loc v) m ∧ Conn S c [] v.1 k

section

variable (h : Ready S c) (m : c ∈ S.cuts) (r : Opening S.Γ Γ' c o)

include r in
lemma mine_some {u : Token S.X.ι} (e : (S.X.loc u).1 = c) : ∃ i, Mine c o (S.X.loc u) i := by
  obtain ⟨s,b,p,e⟩ := r.deep (S.X.leaf u) e
  rw [e]
  by_cases k : s = o
  · subst k; exact ⟨none,b,p,rfl⟩
  · obtain rfl : s = !o := by cases s <;> cases o <;> simp_all
    exact ⟨some b,p,rfl⟩

include h m r

lemma own_exists (k : S.X.ι) : ∃ i, Own S c o k i := by
  obtain ⟨v,e,a⟩ := h.reach (w:=[]) m k
  obtain ⟨i,b⟩ := mine_some r e
  exact ⟨i,v,b,a⟩

/-- The projections share no link. -/
lemma own_unique {k : S.X.ι} {i j : Option Bool} (a : Own S c o k i) (b : Own S c o k j) :
    i = j := by
  obtain ⟨u,a,x⟩ := a
  obtain ⟨v,b,y⟩ := b
  have key {s t b b' p q} (hu : S.X.loc u = (c,s :: b :: p)) (hv : S.X.loc v = (c,t :: b' :: q)) :
      s = t ∧ (s = (!o) → b = b') := by
    obtain ⟨e,f⟩ := h.now (p:=b :: p) (q:=b' :: q) hu hv (.trans _ _ _ x (.symm _ _ y))
    refine ⟨e,fun g => ?_⟩
    refine (f rfl rfl).elim id fun n => ?_
    by_contra d
    have lu := S.X.leaf u
    have lv := S.X.leaf v
    rw [hu] at lu n
    rw [hv] at lv n
    exact n ((r.apart lu lv d).mpr (.inr g))
  cases i with
  | none =>
    obtain ⟨_,_,a⟩ := a
    cases j with
    | none => rfl
    | some => obtain ⟨_,b⟩ := b; have := (key a b).1; cases o <;> cases this
  | some =>
    obtain ⟨_,a⟩ := a
    cases j with
    | none => obtain ⟨_,_,b⟩ := b; have := (key a b).1; cases o <;> cases this
    | some => obtain ⟨_,b⟩ := b; rw [(key a b).2 rfl]

lemma own_end {u : Token S.X.ι} {i : Option Bool} (a : Own S c o u.1 i)
    (e : (S.X.loc u).1 = c) : Mine c o (S.X.loc u) i := by
  obtain ⟨j,b⟩ := mine_some r e
  rwa [own_unique h m r a ⟨u,b,.refl _⟩]

lemma own_part {k : S.X.ι} {i : Option Bool} (a : Own S c o k i) :
    S.X.table.Part c o (k,i) := by
  have key (s : Bool) (e : (S.X.loc (k,s)).1 = c) := own_end h m r (u:=(k,s)) a e
  cases i with
  | none =>
    rintro s ⟨e,q,f⟩
    obtain ⟨b,p,g⟩ := key s e
    have f : [!o] ++ q = (S.X.loc (k,s)).2 := f
    rw [g] at f
    cases o <;> cases f
  | some i =>
    intro s
    constructor
    · rintro ⟨e,q,f⟩
      obtain ⟨p,g⟩ := key s e
      have f : [o] ++ q = (S.X.loc (k,s)).2 := f
      rw [g] at f
      cases o <;> cases f
    · rintro ⟨e,q,f⟩
      obtain ⟨p,g⟩ := key s e
      have f : [!o,!i] ++ q = (S.X.loc (k,s)).2 := f
      rw [g] at f
      cases i <;> cases o <;> cases f

end

/-- An end of a link in its projection lies there if it lies at the cut. -/
lemma part_mine (r : Opening S.Γ Γ' c o) {u : Token S.X.ι} {i : Option Bool}
    (a : S.X.table.Part c o (u.1,i)) (e : (S.X.loc u).1 = c) : Mine c o (S.X.loc u) i := by
  obtain ⟨s,b,p,l⟩ := r.deep (S.X.leaf u) e
  have l' : S.X.table.loc (u.1,u.2) = (c,s :: b :: p) := l
  rw [l]
  cases i with
  | none =>
    have a := a u.2
    rw [l'] at a
    obtain rfl : s = o := by
      by_contra n
      exact a ⟨rfl,b :: p,by cases s <;> cases o <;> simp_all⟩
    exact ⟨b,p,rfl⟩
  | some i =>
    have a := a u.2
    rw [l'] at a
    obtain rfl : s = !o := by
      by_contra n
      exact a.1 ⟨rfl,b :: p,by cases s <;> cases o <;> simp_all⟩
    obtain rfl : b = i := by
      by_contra n
      exact a.2 ⟨rfl,p,by cases b <;> cases i <;> simp_all⟩
    exact ⟨p,rfl⟩

/-- The next state, with the links of S under the names θ. -/
structure Opened (S T : State) (c : Addr) (o : Bool) (θ : S.X.ι ≃ T.X.ι)
    (μ : S.X.ι → Option Bool) : Prop where
  own : ∀ k, Own S c o k (μ k)
  loc : ∀ u, T.X.loc (θ u.1,u.2) = move c (S.X.loc u)
  inside : ∀ u v, μ u.1 = μ v.1 → (T.X.C.Adj (θ u.1,u.2) (θ v.1,v.2) ↔ S.X.C.Adj u v)
  between : ∀ u v, μ u.1 ≠ μ v.1 → (T.X.C.Adj (θ u.1,u.2) (θ v.1,v.2) ↔
    (move c (S.X.loc u)).1 = (move c (S.X.loc v)).1 ∧ ∃ b, (move c (S.X.loc u)).1 = child c b)
  cuts : T.cuts = insert (0 :: c) (insert (1 :: c) (S.cuts.erase c))
  lifts : T.X.Lifts Set.univ

theorem opened_of (h : Ready S c) (m : c ∈ S.cuts) (r : Opening S.Γ Γ' c o) {Y Y' : Linking Γ'}
    (sh : Y.Shows ((S.X.table.compound c).pick
      (Subtype.val : {q // S.X.table.Part c o q} → S.X.ι × Option Bool))) (iso : Y.core.Iso Y') :
    ∃ θ μ, Opened S ⟨Γ',insert (0 :: c) (insert (1 :: c) (S.cuts.erase c)),Y'⟩ c o θ μ := by
  obtain ⟨e,adj,loc⟩ := sh
  -- roots away from the cut
  have far (u : Token S.X.ι) (n : (S.X.loc u).1 ≠ c) : ∀ b, (S.X.loc u).1 ≠ child c b := by
    intro b f
    have := (S.X.leaf u).live
    rw [f,r.free] at this
    exact this rfl
  have loc (q) (s : Bool) : Y.loc (e q,s) = move c (S.X.loc (q.val.1,s)) := loc (q,s)
  have adj (q q') (s s' : Bool) : Y.C.Adj (e q,s) (e q',s') ↔ if q.val.2 = q'.val.2 then
      S.X.C.Adj (q.val.1,s) (q'.val.1,s') else
        (move c (S.X.loc (q.val.1,s))).1 = (move c (S.X.loc (q'.val.1,s'))).1 ∧
          ∃ b, (move c (S.X.loc (q.val.1,s))).1 = child c b := by
    refine (adj (q,s) (q',s')).trans ?_
    change (if q.val.2 = q'.val.2 then decide (S.X.C.Adj _ _) else decide (_ ∧ _)) = true ↔ _
    split
    · exact decide_eq_true_iff
    · refine decide_eq_true_iff.trans (and_congr_right' ?_)
      constructor
      · rintro (e|e)
        · exact ⟨false,e⟩
        · exact ⟨true,e⟩
      · rintro ⟨_|_,e⟩
        · exact .inl e
        · exact .inr e
  -- the links that lift
  have up {q} (a : e q ∈ Y.hub) : Own S c o q.val.1 q.val.2 := by
    by_contra n
    let K : Set S.X.ι := {k | ∃ p : S.X.table.Part c o (k,q.val.2), e ⟨(k,q.val.2),p⟩ ∈ Y.hub ∧
      ¬ Own S c o k q.val.2}
    have off (u : Token S.X.ι) (a : u.1 ∈ K) : (S.X.loc u).1 ≠ c := by
      obtain ⟨p,_,n⟩ := a
      exact fun e => n ⟨u,part_mine r p e,.refl _⟩
    have := h.whole K ⟨q.val.1,q.property,a,n⟩ (by
      intro u a y w
      have out := off u a
      obtain ⟨p,b,n⟩ := a
      have l : Y.loc (e ⟨(u.1,q.val.2),p⟩,u.2) = S.X.loc u := (loc _ _).trans (move_off out)
      obtain ⟨⟨z,s⟩,b',f,g⟩ := Y.lifts_hub (u:=(e ⟨(u.1,q.val.2),p⟩,u.2)) b
        (y:=y) (by rw [l]; exact (r.away out (far u out)).mpr w)
      obtain ⟨q',rfl⟩ := e.surjective z
      have k := (adj _ _ _ _).mp f
      split_ifs at k with j
      · obtain ⟨⟨k',i⟩,p'⟩ := q'
        obtain rfl : q.val.2 = i := j
        have k : S.X.C.Adj u (k',s) := k
        have rt := (S.X.hom k).1
        have out' : (S.X.loc (k',s)).1 ≠ c := rt ▸ out
        refine ⟨(k',s),⟨p',b',?_⟩,k,?_⟩
        · rintro ⟨v,x,y⟩
          exact n ⟨v,x,.trans _ _ _ y (.symm _ _ (Firm.conn_adj out k))⟩
        · rw [loc,move_off out'] at g
          exact fun w => g ((r.away out' (far _ out')).mpr w)
      · obtain ⟨_,i,k⟩ := k
        have k : (move c (S.X.loc u)).1 = child c i := k
        rw [move_off out] at k
        exact (far u out i k).elim)
    obtain ⟨A,k⟩ := h.ok.cut c m
    obtain ⟨p,a,t⟩ := spot_exists (conj A A.dual)
    obtain ⟨v,l⟩ := h.end_at (l:=(c,p)) m ⟨_,k,t⟩
    exact off v (this ▸ Set.mem_univ _) (by rw [l])
  have down {q} (a : Own S c o q.val.1 q.val.2) : e q ∈ Y.hub := by
    refine ⟨{z | ∃ q, Own S c o q.val.1 q.val.2 ∧ e q = z},?_,q,a,rfl⟩
    rintro ⟨_,s⟩ ⟨⟨⟨k,i⟩,p⟩,a,rfl⟩ y w
    rw [loc] at w
    have a : Own S c o k i := a
    by_cases n : (S.X.loc (k,s)).1 = c
    · obtain ⟨t,b,x,l⟩ := r.deep (S.X.leaf (k,s)) n
      have w : (raw Γ').Adj (move c (S.X.loc (k,s))) y := w
      rw [l,move_at] at w
      obtain ⟨t',x',rfl⟩ := r.young w
      have w := r.same.mp w
      obtain ⟨_,_,lf⟩ := raw_leaf w
      obtain ⟨v,l'⟩ := h.end_at (l:=(c,t' :: b :: x')) m lf
      obtain ⟨j,b'⟩ := mine_some r (u:=v) (by rw [l'])
      have own : Own S c o v.1 j := ⟨v,b',.refl _⟩
      have part := own_part h m r own
      refine ⟨(e ⟨(v.1,j),part⟩,v.2),⟨_,own,rfl⟩,?_,?_⟩
      · refine (adj _ _ _ _).mpr ?_
        split_ifs
        · exact h.edge (u:=(k,s)) (by rw [n]; exact m) (by rw [l,l']; exact w)
        · change (move c (S.X.loc (k,s))).1 = (move c (S.X.loc v)).1 ∧
            ∃ b, (move c (S.X.loc (k,s))).1 = child c b
          rw [l,l',move_at,move_at]
          exact ⟨rfl,b,rfl⟩
      · rw [loc]
        change ¬ (raw Γ').Adj (move c (S.X.loc v)) _
        rw [l',move_at]
        exact (raw Γ').irrefl
    · have w : (raw Γ').Adj (move c (S.X.loc (k,s))) y := w
      rw [move_off n] at w
      obtain ⟨v,x,f,z,g⟩ := h.lifts_away (w:=[]) (u:=(k,s)) n
        ((r.away n (far _ n)).mp w)
      obtain ⟨u,b,x'⟩ := a
      have own : Own S c o v.1 i := ⟨u,b,.trans _ _ _ x' x⟩
      refine ⟨(e ⟨(v.1,i),own_part h m r own⟩,v.2),⟨_,own,rfl⟩,?_,?_⟩
      · exact (adj _ _ _ _).mpr (by rw [ite_eq_left rfl]; exact f)
      · have n' : (S.X.loc v).1 ≠ c := z ▸ n
        rw [loc]
        change ¬ (raw Γ').Adj (move c (S.X.loc v)) _
        rw [move_off n']
        exact fun w => g ((r.away n' (far _ n')).mp w)
  choose μ hμ using own_exists h m r
  obtain ⟨i,adj',loc'⟩ := iso
  let q (k : S.X.ι) : {q // S.X.table.Part c o q} := ⟨(k,μ k),own_part h m r (hμ k)⟩
  let f (k : S.X.ι) : Y.hub := ⟨e (q k),down (hμ k)⟩
  have bij : Function.Bijective f := by
    constructor
    · intro k l x
      have := e.injective (congrArg Subtype.val x)
      exact congrArg (fun q => q.val.1) this
    · rintro ⟨z,a⟩
      obtain ⟨⟨⟨k,j⟩,p⟩,rfl⟩ := e.surjective z
      have := own_unique h m r (hμ k) (up a)
      refine ⟨k,Subtype.ext (congrArg e (Subtype.ext ?_))⟩
      exact Prod.ext rfl this
  refine ⟨(Equiv.ofBijective f bij).trans i,μ,hμ,fun u => ?_,fun u v a => ?_,fun u v a => ?_,rfl,
    ?_⟩
  · exact (loc' (f u.1,u.2)).trans (loc (q u.1) u.2)
  · refine (adj' (f u.1,u.2) (f v.1,v.2)).symm.trans ((adj (q u.1) (q v.1) u.2 v.2).trans ?_)
    rw [ite_eq_left (show (q u.1).val.2 = (q v.1).val.2 from a)]
  · refine (adj' (f u.1,u.2) (f v.1,v.2)).symm.trans ((adj (q u.1) (q v.1) u.2 v.2).trans ?_)
    rw [ite_eq_right (show (q u.1).val.2 ≠ (q v.1).val.2 from a)]
  · exact (Iso.lifts ⟨i,adj',loc'⟩).mp Y.core_lifts

end PWS.LKStar.Hughes
