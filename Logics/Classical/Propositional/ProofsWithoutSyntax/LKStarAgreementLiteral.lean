import ProofsWithoutSyntax.LKStarAgreementStep

/-!
# A literal step in a good state

The two links that meet at a literal cut become one. Every other link stays once, among the hosts
or in the copy of the guests.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Image (Annals)
open Perm (Addr ASeq)
open Linking

variable {S : State} {c : Addr} {x : ℕ} {s : Bool}

/-- The host and the guest at the literal cut c, whose ends have the signs t and !t. -/
structure Meeting (S : State) (c : Addr) (t : Bool) (h l : S.X.ι) : Prop where
  host : (S.X.loc (h,t)).1 = c
  guest : (S.X.loc (l,!t)).1 = c
  only : ∀ u, (S.X.loc u).1 = c → u = (h,t) ∨ u = (l,!t)
  cross : (raw S.Γ).Adj (S.X.loc (h,t)) (S.X.loc (l,!t))
  apart : ¬ Conn S c [] h l

lemma meeting (g : Ready S c) (m : c ∈ S.cuts) (k : S.Γ c = some (conj (lit x s) (lit x (!s))))
    (t : Bool) : ∃ h l, Meeting S c t h l := by
  -- the ends and their signs
  have spot (b : Bool) : Leaf S.Γ (c,[b]) (if cond b (!s) s then .neg x else .pos x) := by
    refine ⟨_,k,?_⟩
    cases b <;> cases s <;> exact rfl
  have end_ (b : Bool) := g.end_at (l:=(c,[b])) m (spot b)
  choose v hv using end_
  have sign (b : Bool) : (v b).2 = cond b (!s) s := by
    have a := S.X.leaf (v b)
    rw [hv] at a
    have := leaf_unique a (spot b)
    unfold Graph.litLabel at this
    generalize cond b (!s) s = f at this ⊢
    generalize (v b).2 = e at this ⊢
    cases e <;> cases f <;> first | rfl | cases this
  have only (u) (e : (S.X.loc u).1 = c) : ∃ b, u = v b := by
    obtain ⟨p,l,w⟩ := (S.X.leaf u).at_root k e
    obtain ⟨b,q,rfl,w⟩ := spot_conj.mp w
    have : q = [] := by cases q with
      | nil => rfl
      | cons => cases b <;> exact w.elim
    subst this
    exact ⟨b,g.one_at (by rw [e]; exact m) (l.trans (hv b).symm)⟩
  -- the end of sign t
  obtain ⟨b,hb⟩ : ∃ b, cond b (!s) s = t := by
    cases s <;> cases t <;> first | exact ⟨false,rfl⟩ | exact ⟨true,rfl⟩
  have hb' : cond (!b) (!s) s = !t := by rw [← hb]; cases b <;> cases s <;> rfl
  have eh : ((v b).1,t) = v b := Prod.ext rfl ((sign b).trans hb).symm
  have el : ((v !b).1,!t) = v !b := Prod.ext rfl ((sign !b).trans hb').symm
  refine ⟨(v b).1,(v !b).1,?_,?_,fun u e => ?_,?_,fun a => ?_⟩
  · rw [eh,hv]
  · rw [el,hv]
  · rw [eh,el]
    obtain ⟨b',rfl⟩ := only u e
    by_cases d : b' = b
    · exact .inl (d ▸ rfl)
    · refine .inr (congrArg v ?_)
      cases b' <;> cases b <;> simp_all
  · rw [eh,el,hv,hv]
    refine (raw_at (l:=(c,[b])) k).mpr ⟨rfl,cross_between (a:=if cond b (!s) s then .neg x else .pos x)
      (a':=if cond (!b) (!s) s then .neg x else .pos x) ?_ ?_⟩
    · cases b <;> cases s <;> exact rfl
    · cases b <;> cases s <;> exact rfl
  · have := (g.now (p:=[]) (q:=[]) (s:=b) (t:=!b) (hv b) (hv !b) a).1
    cases b <;> cases this

namespace Meeting

variable {t : Bool} {h l : S.X.ι} (M : Meeting S c t h l)

/-- The link k hangs together with the host. -/
def Side (S : State) (c : Addr) (h : S.X.ι) (k : S.X.ι) : Prop := Conn S c [] h k

/-- The new name of the link k. -/
def code (S : State) (c : Addr) (h l k : S.X.ι) : S.X.ι ⊕ S.X.ι × S.X.ι :=
  if k = h then .inr (h,l) else if Side S c h k then .inl k else .inr (h,k)

/-- The old end that the end u becomes. -/
def root (S : State) (c : Addr) (h : S.X.ι) (u : Token S.X.ι) : Token S.X.ι ⊕ S.X.ι × Token S.X.ι :=
  if Side S c h u.1 then .inl u else .inr (h,u)

include M

lemma ne : h ≠ l := fun e => M.apart (e ▸ .refl _)

lemma guest_side : ¬ Side S c h l := M.apart

lemma live {u : Token S.X.ι} : (S.X.loc u).1 ≠ c ↔ u ≠ (h,t) ∧ u ≠ (l,!t) := by
  constructor
  · intro n
    exact ⟨fun e => n (e ▸ M.host),fun e => n (e ▸ M.guest)⟩
  · rintro ⟨a,b⟩ e
    exact (M.only u e).elim a b

lemma slot (k : S.X.ι) : S.X.table.Slot c t (code S c h l k) := by
  have hh : (S.X.loc (h,!t)).1 ≠ c := by
    rw [M.live]
    refine ⟨fun e => ?_,fun e => M.ne (Prod.mk.inj e).1⟩
    have := (Prod.mk.inj e).2
    cases t <;> cases this
  have gt {k} (n : k ≠ h) : (S.X.loc (k,t)).1 ≠ c := by
    rw [M.live]
    exact ⟨fun e => n (congrArg Prod.fst e),fun e => by cases t <;> cases (congrArg Prod.snd e)⟩
  unfold code
  split_ifs with a b
  · exact ⟨M.host,hh,gt M.ne.symm⟩
  · refine ⟨gt a,?_⟩
    change (S.X.loc (k,!t)).1 ≠ c
    rw [M.live]
    refine ⟨fun e => a (congrArg Prod.fst e),fun e => M.apart ?_⟩
    rw [← (Prod.mk.inj e).1]; exact b
  · exact ⟨M.host,hh,gt a⟩

lemma slot_cases {q : S.X.ι ⊕ S.X.ι × S.X.ι} (a : S.X.table.Slot c t q) :
    (∃ k, q = .inl k ∧ k ≠ h ∧ k ≠ l) ∨ ∃ k, q = .inr (h,k) ∧ k ≠ h := by
  rcases q with k|⟨k,k'⟩
  · obtain ⟨a,b⟩ := a
    have a : (S.X.loc (k,t)).1 ≠ c := a
    have b : (S.X.loc (k,!t)).1 ≠ c := b
    exact .inl ⟨k,rfl,fun e => a (e ▸ M.host),fun e => b (e ▸ M.guest)⟩
  · obtain ⟨a,_,b⟩ := a
    have a : (S.X.loc (k,t)).1 = c := a
    have b : (S.X.loc (k',t)).1 ≠ c := b
    have : k = h := by
      rcases M.only _ a with e|e
      · exact congrArg Prod.fst e
      · cases t <;> cases (congrArg Prod.snd e)
    exact .inr ⟨k',by rw [this],fun e => b (e ▸ M.host)⟩

/-- Where an end that remains comes from. -/
lemma source {u : Token S.X.ι} (n : (S.X.loc u).1 ≠ c) :
    S.X.table.source c (code S c h l u.1,u.2) = root S c h u := by
  obtain ⟨k,b⟩ := u
  have inr (k' : S.X.ι) (b : Bool) : S.X.table.source c (.inr (h,k'),b) =
      if (S.X.loc (k',b)).1 = c then .inl (h,b) else .inr (h,(k',b)) := rfl
  unfold code root
  by_cases a : k = h
  · subst a
    have hb : b = !t := by
      by_contra d
      refine (M.live.mp n).1 (Prod.ext rfl ?_)
      cases b <;> cases t <;> simp_all
    subst hb
    rw [ite_eq_left rfl,ite_eq_left (show Side S c k k from .refl _),inr,ite_eq_left M.guest]
  · rw [ite_eq_right a]
    by_cases d : Side S c h k
    · rw [ite_eq_left d,ite_eq_left d]; rfl
    · rw [ite_eq_right d,ite_eq_right d,inr,ite_eq_right n]

omit M in
lemma code_inj {k k' : S.X.ι} (e : code S c h l k = code S c h l k') :
    k = k' ∨ k = h ∧ k' = l ∨ k = l ∧ k' = h := by
  unfold code at e
  split_ifs at e with a b a' b' a'
  · exact .inl (a.trans b.symm)
  · exact .inr (.inl ⟨a,(Prod.mk.inj (Sum.inr.inj e)).2.symm⟩)
  · exact .inl (Sum.inl.inj e)
  · exact .inr (.inr ⟨(Prod.mk.inj (Sum.inr.inj e)).2,‹_›⟩)
  · exact .inl (Prod.mk.inj (Sum.inr.inj e)).2

lemma code_glue : code S c h l h = code S c h l l := by
  unfold code
  rw [ite_eq_left rfl,ite_eq_right M.ne.symm,ite_eq_right M.guest_side]

omit M in
/-- The edges between ends that remain. -/
lemma sheet {u v : Token S.X.ι} : S.X.table.sheet (root S c h u) (root S c h v) = true ↔
    (Side S c h u.1 ↔ Side S c h v.1) ∧ S.X.C.Adj u v := by
  unfold root
  split_ifs with a b b
  · exact ⟨fun e => ⟨iff_of_true a b,decide_eq_true_iff.mp e⟩,fun e => decide_eq_true_iff.mpr e.2⟩
  · exact iff_of_false (fun e => by cases e) fun e => b (e.1.mp a)
  · exact iff_of_false (fun e => by cases e) fun e => a (e.1.mpr b)
  · change (decide (h = h) && decide _) = true ↔ _
    rw [Bool.and_eq_true,decide_eq_true_iff,decide_eq_true_iff]
    exact ⟨fun e => ⟨iff_of_false a b,e.2⟩,fun e => ⟨rfl,e.2⟩⟩

end Meeting

end PWS.LKStar.Hughes
