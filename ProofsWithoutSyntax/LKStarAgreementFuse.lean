import ProofsWithoutSyntax.LKStarAgreementLiteral
import ProofsWithoutSyntax.LKStarAgreementWhole

/-!
# The hub after a literal step in a good state

The hub has every link once, except that the two links at the cut have become one. The next
state is good again.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Image (Annals)
open Perm (Addr ASeq)
open Linking Meeting

variable {S T : State} {c : Addr} {t : Bool} {h l : S.X.ι} {θ : S.X.ι → T.X.ι}

/-- The next state, with the links of S under the names θ. -/
structure Fused (S T : State) (c : Addr) (h l : S.X.ι) (θ : S.X.ι → T.X.ι) : Prop where
  loc : ∀ u, (S.X.loc u).1 ≠ c → T.X.loc (θ u.1,u.2) = S.X.loc u
  adj : ∀ u v, (S.X.loc u).1 ≠ c → (S.X.loc v).1 ≠ c →
    (T.X.C.Adj (θ u.1,u.2) (θ v.1,v.2) ↔ (Side S c h u.1 ↔ Side S c h v.1) ∧ S.X.C.Adj u v)
  sur : Function.Surjective θ
  same : ∀ {k k'}, θ k = θ k' → k = k' ∨ k = h ∧ k' = l ∨ k = l ∧ k' = h
  glue : θ h = θ l
  roots : T.Γ = Function.update S.Γ c none
  cuts : T.cuts = S.cuts.erase c
  lifts : T.X.Lifts Set.univ

lemma raw_update {Γ : ASeq} {c : Addr} {x y : Loc} (n : x.1 ≠ c) :
    (raw (Function.update Γ c none)).Adj x y ↔ (raw Γ).Adj x y := by
  change (_ ∧ _) ↔ (_ ∧ _)
  rw [Function.update_of_ne n]

/-- Every end of the new links comes from an end that remains. -/
lemma Meeting.wake {κ : Type} {θ : S.X.ι → κ} (M : Meeting S c t h l) (f : θ h = θ l) (k : S.X.ι) (b : Bool) :
    ∃ k', θ k' = θ k ∧ (S.X.loc (k',b)).1 ≠ c := by
  by_cases n : (S.X.loc (k,b)).1 = c
  · rcases M.only _ n with e|e
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      refine ⟨l,f.symm,M.live.mpr ⟨fun e => M.ne (Prod.mk.inj e).1.symm,fun e => ?_⟩⟩
      have := (Prod.mk.inj e).2
      cases b <;> cases this
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      refine ⟨h,f,M.live.mpr ⟨fun e => ?_,fun e => M.ne (Prod.mk.inj e).1⟩⟩
      have := (Prod.mk.inj e).2
      cases t <;> cases this
  · exact ⟨k,rfl,n⟩

theorem fused_of (g : Ready S c) (M : Meeting S c t h l)
    {Y Y' : Linking (Function.update S.Γ c none)}
    (sh : Y.Shows ((S.X.table.literal c).pick
      (Subtype.val : {q // S.X.table.Slot c t q} → S.X.ι ⊕ S.X.ι × S.X.ι))) (iso : Y.core.Iso Y') :
    ∃ θ, Fused S ⟨Function.update S.Γ c none,S.cuts.erase c,Y'⟩ c h l θ := by
  obtain ⟨e,adj,loc⟩ := sh
  have adj (q q') (s s' : Bool) : Y.C.Adj (e q,s) (e q',s') ↔ S.X.table.sheet
      (S.X.table.source c (q.val,s)) (S.X.table.source c (q'.val,s')) = true := adj (q,s) (q',s')
  have loc (q) (s : Bool) : Y.loc (e q,s) = Sum.elim S.X.loc (fun p => S.X.loc p.2)
      (S.X.table.source c (q.val,s)) := loc (q,s)
  let A (k : S.X.ι) : Y.ι := e ⟨code S c h l k,M.slot k⟩
  have locA {u : Token S.X.ι} (n : (S.X.loc u).1 ≠ c) : Y.loc (A u.1,u.2) = S.X.loc u := by
    rw [loc]
    change Sum.elim _ _ (S.X.table.source c (code S c h l u.1,u.2)) = _
    rw [M.source n]
    unfold root
    split_ifs <;> rfl
  have adjA {u v : Token S.X.ι} (n : (S.X.loc u).1 ≠ c) (n' : (S.X.loc v).1 ≠ c) :
      Y.C.Adj (A u.1,u.2) (A v.1,v.2) ↔
        (Side S c h u.1 ↔ Side S c h v.1) ∧ S.X.C.Adj u v := by
    refine (adj _ _ _ _).trans ?_
    change S.X.table.sheet (S.X.table.source c (code S c h l u.1,u.2))
      (S.X.table.source c (code S c h l v.1,v.2)) = true ↔ _
    rw [M.source n,M.source n']
    exact sheet
  have glueA : A h = A l := congrArg e (Subtype.ext M.code_glue)
  have side {k k'} (a : Conn S c [] k k') : Side S c h k ↔ Side S c h k' :=
    ⟨fun b => .trans _ _ _ b a,fun b => .trans _ _ _ b (.symm _ _ a)⟩
  have down (k : S.X.ι) : A k ∈ Y.hub := by
    refine ⟨Set.range A,?_,k,rfl⟩
    rintro ⟨_,b⟩ ⟨k,rfl⟩ y w
    obtain ⟨k',f,n⟩ := M.wake (θ:=A) glueA k b
    rw [← f] at w ⊢
    rw [locA (u:=(k',b)) n,raw_update n] at w
    obtain ⟨v,x,a,z,d⟩ := g.lifts_away (w:=[]) (u:=(k',b)) n w
    have n' : (S.X.loc v).1 ≠ c := z ▸ n
    refine ⟨(A v.1,v.2),⟨v.1,rfl⟩,(adjA (u:=(k',b)) n n').mpr ⟨side x,a⟩,?_⟩
    rw [locA n',raw_update n']
    exact d
  -- nothing else lifts
  have none_ {K : Set S.X.ι} (a : K.Nonempty) (hh : h ∉ K) (lk : S.X.Lifts K) : False :=
    hh (g.whole K a lk ▸ Set.mem_univ h)
  have up {q} (a : e q ∈ Y.hub) : ∃ k, code S c h l k = q.val := by
    rcases M.slot_cases q.property with ⟨k,f,kh,kl⟩|⟨k,f,kh⟩
    · by_cases sd : Side S c h k
      · refine ⟨k,?_⟩
        rw [f]; unfold Meeting.code
        rw [ite_eq_right kh,ite_eq_left sd]
      · refine (none_ (K:={k | (k ≠ h ∧ k ≠ l) ∧ ¬ Side S c h k ∧
          ∃ p : S.X.table.Slot c t (.inl k), e ⟨.inl k,p⟩ ∈ Y.hub})
          ⟨k,⟨kh,kl⟩,sd,f ▸ q.property,by convert a; exact f.symm⟩ (fun b => b.1.1 rfl) ?_).elim
        intro u b y w
        obtain ⟨⟨uh,ul⟩,us,p,b⟩ := b
        have n : (S.X.loc u).1 ≠ c := M.live.mpr
          ⟨fun e => uh (congrArg Prod.fst e),fun e => ul (congrArg Prod.fst e)⟩
        obtain ⟨⟨z,s⟩,b',a',d⟩ := Y.lifts_hub (u:=(e ⟨.inl u.1,p⟩,u.2)) b (y:=y) (by
          rw [loc]; exact (raw_update n).mpr w)
        obtain ⟨q',rfl⟩ := e.surjective z
        have a' := (adj _ _ _ _).mp a'
        rw [loc] at d
        obtain ⟨q',p'⟩ := q'
        rcases M.slot_cases p' with ⟨k',rfl,k'h,k'l⟩|⟨k',rfl,k'h⟩
        · have a' : S.X.C.Adj u (k',s) := decide_eq_true_iff.mp a'
          have n' : (S.X.loc (k',s)).1 ≠ c := (S.X.hom a').1 ▸ n
          refine ⟨(k',s),⟨⟨k'h,k'l⟩,fun x => us ?_,p',b'⟩,a',fun x => d ((raw_update n').mpr x)⟩
          exact (side (Firm.conn_adj n a')).mpr x
        · by_cases x : (S.X.loc (k',s)).1 = c
          · have x' : S.X.table.source c (.inr (h,k'),s) = .inl (h,s) := ite_eq_left x
            rw [x'] at a'
            have a' : S.X.C.Adj u (h,s) := decide_eq_true_iff.mp a'
            exact (us ((side (Firm.conn_adj n a')).mpr (.refl _))).elim
          · have x' : S.X.table.source c (.inr (h,k'),s) = .inr (h,(k',s)) := ite_eq_right x
            rw [x'] at a'
            cases a'
    · by_cases sd : Side S c h k
      swap
      · refine ⟨k,?_⟩
        rw [f]; unfold Meeting.code
        rw [ite_eq_right kh,ite_eq_right sd]
      · refine (none_ (K:={k | k ≠ h ∧ Side S c h k ∧
          ∃ p : S.X.table.Slot c t (.inr (h,k)), e ⟨.inr (h,k),p⟩ ∈ Y.hub})
          ⟨k,kh,sd,f ▸ q.property,by convert a; exact f.symm⟩ (fun b => b.1 rfl) ?_).elim
        intro u b y w
        obtain ⟨uh,us,p,b⟩ := b
        have n : (S.X.loc u).1 ≠ c := M.live.mpr
          ⟨fun e => uh (congrArg Prod.fst e),fun e => M.guest_side
            (Eq.subst (motive:=fun k => Side S c h k) (congrArg Prod.fst e) us)⟩
        have su : S.X.table.source c (.inr (h,u.1),u.2) = .inr (h,u) := ite_eq_right n
        obtain ⟨⟨z,s⟩,b',a',d⟩ := Y.lifts_hub (u:=(e ⟨.inr (h,u.1),p⟩,u.2)) b (y:=y) (by
          rw [loc,su]; exact (raw_update n).mpr w)
        obtain ⟨q',rfl⟩ := e.surjective z
        have a' := (adj _ _ _ _).mp a'
        rw [loc] at d
        change S.X.table.sheet (S.X.table.source c (.inr (h,u.1),u.2)) _ = true at a'
        rw [su] at a'
        obtain ⟨q',p'⟩ := q'
        rcases M.slot_cases p' with ⟨k',rfl,k'h,k'l⟩|⟨k',rfl,k'h⟩
        · cases a'
        · by_cases x : (S.X.loc (k',s)).1 = c
          · have x' : S.X.table.source c (.inr (h,k'),s) = .inl (h,s) := ite_eq_left x
            rw [x'] at a'
            cases a'
          · have x' : S.X.table.source c (.inr (h,k'),s) = .inr (h,(k',s)) := ite_eq_right x
            rw [x'] at a' d
            have a' : (decide (h = h) && decide (S.X.C.Adj u (k',s))) = true := a'
            have a' : S.X.C.Adj u (k',s) := decide_eq_true_iff.mp (Bool.and_eq_true_iff.mp a').2
            exact ⟨(k',s),⟨k'h,(side (Firm.conn_adj n a')).mp us,p',b'⟩,a',
              fun y => d ((raw_update x).mpr y)⟩
  obtain ⟨i,adj',loc'⟩ := iso
  refine ⟨fun k => i ⟨A k,down k⟩,⟨fun u n => ?_,fun u v n n' => ?_,fun z => ?_,fun {k k'} f => ?_,
    ?_,rfl,rfl,(Iso.lifts ⟨i,adj',loc'⟩).mp Y.core_lifts⟩⟩
  · exact (loc' (⟨A u.1,down _⟩,u.2)).trans (locA n)
  · exact (adj' (⟨A u.1,down _⟩,u.2) (⟨A v.1,down _⟩,v.2)).symm.trans (adjA n n')
  · obtain ⟨⟨z,a⟩,rfl⟩ := i.surjective z
    obtain ⟨q,rfl⟩ := e.surjective z
    obtain ⟨k,f⟩ := up a
    exact ⟨k,congrArg i (Subtype.ext (congrArg e (Subtype.ext f)))⟩
  · have := congrArg Subtype.val (e.injective (congrArg Subtype.val (i.injective f)))
    exact code_inj this
  · exact congrArg i (Subtype.ext glueA)

namespace Fused

variable (g : Ready S c) (m : c ∈ S.cuts) (M : Meeting S c t h l) (f : Fused S T c h l θ)

include g m in
lemma far (u : Token S.X.ι) (b : Bool) : (S.X.loc u).1 ≠ child c b := by
  intro e
  have := (S.X.leaf u).live
  have fr := g.ok.fresh m
  rw [e] at this
  cases b
  · exact this fr.low
  · exact this fr.high

include g m in
lemma stale (b : Bool) : child c b ∉ S.cuts := by
  intro n
  have := g.ok.live n
  have fr := g.ok.fresh m
  cases b
  · exact this fr.low
  · exact this fr.high

variable (lt : ∃ x s, S.Γ c = some (conj (lit x s) (lit x (!s))))

include g m M f lt

lemma turn : Turn S T c (fun u => (S.X.loc u).1 = c) θ (fun u => (θ u.1,u.2)) where
  here := m
  dead := fun _ => Iff.rfl
  flat := by
    intro u e
    obtain ⟨x,s,k⟩ := lt
    obtain ⟨p,a,w⟩ := (S.X.leaf u).at_root k e
    obtain ⟨b,q,rfl,w⟩ := spot_conj.mp w
    cases q with
    | nil => exact ⟨b,a⟩
    | cons => cases b <;> exact w.elim
  link := fun _ => rfl
  inj := by
    intro u v a b e
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
    rcases f.same e₁ with e|⟨x,y⟩|⟨x,y⟩
    · exact Prod.ext e e₂
    · have a := (M.live.mp a).1
      have b := (M.live.mp b).2
      obtain ⟨u,s⟩ := u
      obtain ⟨v,s'⟩ := v
      cases x; cases y; cases e₂
      cases s <;> cases t <;> simp_all
    · have a := (M.live.mp a).2
      have b := (M.live.mp b).1
      obtain ⟨u,s⟩ := u
      obtain ⟨v,s'⟩ := v
      cases x; cases y; cases e₂
      cases s <;> cases t <;> simp_all
  sur := by
    intro w
    obtain ⟨k,e⟩ := f.sur w.1
    obtain ⟨k',e',n⟩ := M.wake f.glue k w.2
    exact ⟨(k',w.2),n,Prod.ext (e'.trans e) rfl⟩
  shape := fun {u} n => .inl ⟨n,far g m u,f.loc u n⟩
  same := by
    intro k k' e
    rcases f.same e with e|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl e
    · exact .inr ⟨_,_,rfl,rfl,M.host,M.guest⟩
    · exact .inr ⟨_,_,rfl,rfl,M.guest,M.host⟩
  glue := by
    intro u v a b
    rcases M.only u a with rfl|rfl <;> rcases M.only v b with rfl|rfl
    · rfl
    · exact f.glue
    · exact f.glue.symm
    · rfl
  adj := by
    intro u v a b n
    refine (f.adj u v a b).trans ⟨fun x => x.2,fun x => ⟨?_,x⟩⟩
    have y := Firm.conn_adj (w:=[]) a x
    exact ⟨fun b => .trans _ _ _ b y,fun b => .trans _ _ _ b (.symm _ _ y)⟩
  cuts := by
    intro d _
    rw [f.cuts,Finset.mem_erase,and_comm]
  none := by
    intro b n
    rw [f.cuts] at n
    exact (stale g m b (Finset.mem_of_mem_erase n)).elim
  back := by
    intro u v a b x
    change (raw T.Γ).Adj (T.X.loc (θ u.1,u.2)) (T.X.loc (θ v.1,v.2)) at x
    rw [f.loc u a,f.loc v b,f.roots] at x
    exact (raw_update a).mp x

omit lt in
omit g m M in
/-- Edges of S between ends that remain are edges of T. -/
lemma keep {u v : Token S.X.ι} (a : (S.X.loc u).1 ≠ c) (e : S.X.C.Adj u v) :
    T.X.C.Adj (θ u.1,u.2) (θ v.1,v.2) := by
  have b : (S.X.loc v).1 ≠ c := (S.X.hom e).1 ▸ a
  refine (f.adj u v a b).mpr ⟨?_,e⟩
  have y := Firm.conn_adj (w:=[]) a e
  exact ⟨fun b => .trans _ _ _ b y,fun b => .trans _ _ _ b (.symm _ _ y)⟩

lemma lone : ∀ d ∈ T.cuts, ∀ A, T.Γ d = some A → T.X.Lone d A := by
  have tn := f.turn g m M lt
  intro d md A k
  obtain ⟨dc,ds⟩ := Finset.mem_erase.mp (f.cuts ▸ md)
  rw [f.roots,Function.update_of_ne dc] at k
  have lo := g.lone d ds A k
  have place {w p} (e : T.X.loc w = (d,p)) : ∃ u : Token S.X.ι, w = (θ u.1,u.2) ∧
      S.X.loc u = (d,p) := by
    obtain ⟨u,n,rfl⟩ := tn.sur w
    exact ⟨u,rfl,(f.loc u n).symm.trans e⟩
  constructor
  · intro p a s
    obtain ⟨u,e⟩ := lo.all s
    exact ⟨_,(f.loc u (by rw [e]; exact dc)).trans e⟩
  · intro w w' p e e'
    obtain ⟨u,rfl,a⟩ := place e
    obtain ⟨v,rfl,b⟩ := place e'
    rw [lo.one a b]
  · intro w w' p q e e' x
    obtain ⟨u,rfl,a⟩ := place e
    obtain ⟨v,rfl,b⟩ := place e'
    exact f.keep (by rw [a]; exact dc) (lo.adj a b x)

lemma whole (K : Set T.X.ι) (n : K.Nonempty) (lk : T.X.Lifts K) : K = Set.univ := by
  have tn := f.turn g m M lt
  obtain ⟨x,hx⟩ := n
  obtain ⟨k,rfl⟩ := f.sur x
  have full := g.whole {k | θ k ∈ K} ⟨k,hx⟩ (by
    intro u a y e
    have a : θ u.1 ∈ K := a
    by_cases n : (S.X.loc u).1 = c
    · obtain ⟨_,_,ly⟩ := raw_leaf e
      have yc : y.1 = c := e.1.symm.trans n
      obtain ⟨v,rfl⟩ := g.end_at (l:=y) (yc ▸ m) ly
      refine ⟨v,?_,g.edge (n ▸ m) e,(raw S.Γ).irrefl⟩
      change θ v.1 ∈ K
      rw [← tn.glue n yc]; exact a
    · obtain ⟨w,b,a',d⟩ := lk (u:=(θ u.1,u.2)) a (y:=y) (by
        rw [f.loc u n,f.roots]; exact (raw_update n).mpr e)
      obtain ⟨v,n',rfl⟩ := tn.sur w
      refine ⟨v,b,((f.adj u v n n').mp a').2,fun e => d ?_⟩
      rw [f.loc v n',f.roots]; exact (raw_update n').mpr e)
  refine Set.eq_univ_iff_forall.mpr fun z => ?_
  obtain ⟨k,rfl⟩ := f.sur z
  exact (full ▸ Set.mem_univ k : k ∈ {k | θ k ∈ K})

/-- The next state is firm. -/
theorem firm (ok : T.Ok) : Firm T where
  ok := ok
  lift := f.lifts
  whole := f.whole g m M lt
  lone := f.lone g m M lt

end Fused

/-! ## One round -/

/-- After a reduction that duplicates nothing the hub is firm. -/
theorem firm_step {S' : State} (g : Ready S c) (m : c ∈ S.cuts) (r : Cut S c S')
    {Y : Linking S'.Γ} (iso : S'.X.core.Iso Y) :
    Firm ⟨S'.Γ,S'.cuts,Y⟩ ∧ ∃ D θ f, Turn S ⟨S'.Γ,S'.cuts,Y⟩ c D θ f := by
  have ok' := (r.ok g.ok m).1
  have ok : State.Ok ⟨S'.Γ,S'.cuts,Y⟩ := ⟨ok'.cut,ok'.clear⟩
  by_cases n : ∃ x s, S.Γ c = some (conj (lit x s) (lit x (!s)))
  · obtain ⟨x,s,k⟩ := n
    obtain ⟨a,b,side,sh⟩ := r.shows_literal (table_shows S.X) k
    obtain ⟨h,l,M⟩ := meeting g m k (cond side (!s) s)
    have sh := sh (ψ:=(Subtype.val : {q // S.X.table.Slot c (cond side (!s) s) q} → _))
      Subtype.val_injective fun q => ⟨fun h => ⟨⟨q,h⟩,rfl⟩,fun ⟨m,e⟩ => e ▸ m.property⟩
    obtain ⟨Γ',cuts',X'⟩ := S'
    cases a; cases b
    obtain ⟨θ,f⟩ := fused_of g M sh iso
    exact ⟨f.firm g m M ⟨x,s,k⟩ ok,_,_,_,f.turn g m M ⟨x,s,k⟩⟩
  · push Not at n
    obtain ⟨o,op,b,sh⟩ := cut_halves g.ok m r n
    obtain ⟨Γ',cuts',X'⟩ := S'
    cases b
    obtain ⟨θ,μ,f⟩ := opened_of g m op sh iso
    exact ⟨f.firm g m op ok,_,_,_,f.turn g m op⟩

/-- After a reduction in a good state the hub is good, and nothing was duplicated. -/
theorem good_step {S' : State} (g : Good S) (m : c ∈ S.cuts) (r : Cut S c S')
    {Y : Linking S'.Γ} (iso : S'.X.core.Iso Y) :
    Good ⟨S'.Γ,S'.cuts,Y⟩ ∧ ∃ D θ f, Turn S ⟨S'.Γ,S'.cuts,Y⟩ c D θ f := by
  obtain ⟨h,_,_,_,t⟩ := firm_step (g.ready m) m r iso
  exact ⟨⟨h,t.clean g.clean⟩,_,_,_,t⟩

end PWS.LKStar.Hughes
