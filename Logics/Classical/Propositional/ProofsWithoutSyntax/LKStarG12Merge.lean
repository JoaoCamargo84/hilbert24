import ProofsWithoutSyntax.LKStarG12Inplace

/-!
# A literal step in place

The two links at a literal cut become one link and every other link stays. The result is a proof
again, whether or not Hughes's step would share a link.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Mass

open PWS.LKStar.Formula
open Perm (Addr ASeq)
open Hughes hiding Joined
open Hughes.Linking

/-- Two different signs are opposite. -/
lemma opposite {a b : Bool} (h : a ≠ b) : a = !b := by cases a <;> cases b <;> simp_all

variable {T : State} {c : Addr} {t : Bool} {h l : T.X.ι}

/-- The two links h and l at the literal cut c, whose ends there have the signs t and !t. -/
structure Two (T : State) (c : Addr) (t : Bool) (h l : T.X.ι) : Prop where
  host : (T.X.loc (h,t)).1 = c
  guest : (T.X.loc (l,!t)).1 = c
  only : ∀ u, (T.X.loc u).1 = c → u = (h,t) ∨ u = (l,!t)
  cross : (raw T.Γ).Adj (T.X.loc (h,t)) (T.X.loc (l,!t))
  edge : T.X.C.Adj (h,t) (l,!t)
  name : T.X.name h = T.X.name l
  flat : ∀ u, (T.X.loc u).1 = c → ∃ s, T.X.loc u = (c,[s])

lemma two {x : ℕ} {s : Bool} (ok : T.Ok) (m : c ∈ T.cuts)
    (lone : ∀ c ∈ T.cuts, ∀ A, T.Γ c = some A → T.X.Lone c A)
    (k : T.Γ c = some (conj (lit x s) (lit x (!s)))) (t : Bool) : ∃ h l, Two T c t h l := by
  have spot (b : Bool) : Leaf T.Γ (c,[b]) (if cond b (!s) s then .neg x else .pos x) := by
    refine ⟨_,k,?_⟩
    cases b <;> cases s <;> exact rfl
  have end_ (b : Bool) := lone_end lone (l:=(c,[b])) m (spot b)
  choose v hv using end_
  have lab (b : Bool) : (v b).2 = cond b (!s) s ∧ T.X.name (v b).1 = x := by
    have a := T.X.leaf (v b)
    rw [hv] at a
    have := leaf_unique a (spot b)
    unfold Graph.litLabel at this
    generalize cond b (!s) s = f at this ⊢
    generalize (v b).2 = e at this ⊢
    cases e <;> cases f <;> first | (cases this; done) | (injection this with this; exact ⟨rfl,this⟩)
  have flat (u) (e : (T.X.loc u).1 = c) : ∃ b, T.X.loc u = (c,[b]) := by
    obtain ⟨p,l,w⟩ := (T.X.leaf u).at_root k e
    obtain ⟨b,q,rfl,w⟩ := spot_conj.mp w
    cases q with
    | nil => exact ⟨b,l⟩
    | cons => cases b <;> exact w.elim
  have only (u) (e : (T.X.loc u).1 = c) : ∃ b, u = v b := by
    obtain ⟨b,l⟩ := flat u e
    exact ⟨b,lone_one ok lone m e (l.trans (hv b).symm)⟩
  obtain ⟨b,hb⟩ : ∃ b, cond b (!s) s = t := by
    cases s <;> cases t <;> first | exact ⟨false,rfl⟩ | exact ⟨true,rfl⟩
  have hb' : cond (!b) (!s) s = !t := by rw [← hb]; cases b <;> cases s <;> rfl
  have eh : ((v b).1,t) = v b := Prod.ext rfl ((lab b).1.trans hb).symm
  have el : ((v !b).1,!t) = v !b := Prod.ext rfl ((lab !b).1.trans hb').symm
  have cr : (raw T.Γ).Adj (T.X.loc (v b)) (T.X.loc (v !b)) := by
    rw [hv,hv]
    refine (raw_at (l:=(c,[b])) k).mpr ⟨rfl,?_⟩
    cases b
    · exact ⟨⟨_,rfl⟩,_,rfl⟩
    · exact ⟨⟨_,rfl⟩,_,rfl⟩
  refine ⟨(v b).1,(v !b).1,?_,?_,fun u e => ?_,?_,?_,(lab b).2.trans (lab !b).2.symm,flat⟩
  · rw [eh,hv]
  · rw [el,hv]
  · rw [eh,el]
    obtain ⟨b',rfl⟩ := only u e
    by_cases bb : b' = b
    · exact .inl (by rw [bb])
    · exact .inr (by rw [opposite bb])
  · rw [eh,el]; exact cr
  · rw [eh,el]; exact lone_edge ok lone m (by rw [hv]) cr

namespace Two

variable (M : Two T c t h l)
include M

lemma ne : h ≠ l := fun e => T.X.col (show h = l from e) M.edge

lemma host_away : (T.X.loc (h,!t)).1 ≠ c := fun e => by
  rcases M.only _ e with x|x
  · have := (Prod.mk.inj x).2
    cases t <;> cases this
  · exact M.ne (Prod.mk.inj x).1

lemma guest_away : (T.X.loc (l,t)).1 ≠ c := fun e => by
  rcases M.only _ e with x|x
  · exact M.ne (Prod.mk.inj x).1.symm
  · have := (Prod.mk.inj x).2
    cases t <;> cases this

end Two

/-- The end of T that an end of the new links stands for. -/
def seat (T : State) (t : Bool) (h l : T.X.ι) (w : Token {k : T.X.ι // k ≠ l}) : Token T.X.ι :=
  if w.1.1 = h ∧ w.2 = t then (l,t) else (w.1.1,w.2)

lemma seat_host (n : h ≠ l) : seat T t h l (⟨h,n⟩,t) = (l,t) := ite_eq_left ⟨rfl,rfl⟩

lemma seat_other {w : Token {k : T.X.ι // k ≠ l}} (n : ¬ (w.1.1 = h ∧ w.2 = t)) :
    seat T t h l w = (w.1.1,w.2) := ite_eq_right n

lemma seat_sign (w : Token {k : T.X.ι // k ≠ l}) : (seat T t h l w).2 = w.2 := by
  unfold seat
  split
  · next e => exact e.2.symm
  · rfl

lemma seat_inj {v w : Token {k : T.X.ι // k ≠ l}} (e : seat T t h l v = seat T t h l w) :
    v = w := by
  have s : v.2 = w.2 := by rw [← seat_sign (t:=t) (h:=h) v,e,seat_sign]
  refine Prod.ext (Subtype.ext ?_) s
  by_cases a : v.1.1 = h ∧ v.2 = t
  · by_cases b : w.1.1 = h ∧ w.2 = t
    · exact a.1.trans b.1.symm
    · rw [seat_other b] at e
      unfold seat at e
      rw [if_pos a] at e
      exact (w.1.2 (congrArg Prod.fst e).symm).elim
  · by_cases b : w.1.1 = h ∧ w.2 = t
    · rw [seat_other a] at e
      unfold seat at e
      rw [if_pos b] at e
      exact (v.1.2 (congrArg Prod.fst e)).elim
    · rw [seat_other a,seat_other b] at e
      exact congrArg Prod.fst e

section

variable (M : Two T c t h l)
include M

/-- The link of the new proof that a link of T belongs to. -/
def Two.fold (k : T.X.ι) : {k : T.X.ι // k ≠ l} := if e : k = l then ⟨h,M.ne⟩ else ⟨k,e⟩

lemma seat_away (w : Token {k : T.X.ι // k ≠ l}) : (T.X.loc (seat T t h l w)).1 ≠ c := by
  by_cases a : w.1.1 = h ∧ w.2 = t
  · unfold seat; rw [if_pos a]; exact M.guest_away
  · rw [seat_other a]
    intro e
    rcases M.only _ e with x|x
    · exact a (Prod.mk.inj x)
    · exact w.1.2 (Prod.mk.inj x).1

/-- Every end outside the cut is the seat of an end of the new links. -/
lemma seat_fold {u : Token T.X.ι} (n : (T.X.loc u).1 ≠ c) :
    seat T t h l (M.fold u.1,u.2) = u := by
  obtain ⟨k,b⟩ := u
  unfold Two.fold
  by_cases e : k = l
  · subst e
    have : b = t := by
      by_contra d
      exact n (by rw [opposite d]; exact M.guest)
    subst this
    rw [dif_pos rfl]
    exact seat_host M.ne
  · rw [dif_neg e]
    refine seat_other fun a => n ?_
    obtain ⟨rfl,rfl⟩ := a
    exact M.host

lemma seat_nice : IsNice (along T.X.C (seat T t h l)) (wireColour {k : T.X.ι // k ≠ l}) := by
  rw [nice_iff]
  intro U ne fl m
  have old := nice_iff.mp T.X.nice
  have hl := M.ne
  let H : Prop := ∃ b, ((⟨h,hl⟩,b) : Token {k : T.X.ι // k ≠ l}) ∈ U
  have both (a : H) (b : Bool) : ((⟨h,hl⟩,b) : Token {k : T.X.ι // k ≠ l}) ∈ U := by
    obtain ⟨b',a⟩ := a
    by_cases e : b = b'
    · exact e ▸ a
    · have := fl _ a
      rw [opposite e]; exact this
  let V : Set (Token T.X.ι) := {v | (∃ w ∈ U, seat T t h l w = v) ∨
    H ∧ (v = (h,t) ∨ v = (l,!t))}
  have cut_ {v} (a : v ∈ V) (n : (T.X.loc v).1 = c) : H := by
    rcases a with ⟨w,_,rfl⟩|a
    · exact (seat_away M w n).elim
    · exact a.1
  obtain ⟨w₀,hw₀⟩ := ne
  refine old V ⟨_,.inl ⟨w₀,hw₀,rfl⟩⟩ ?_ ?_
  · rintro v (⟨w,a,rfl⟩|⟨a,rfl|rfl⟩)
    · by_cases e : w.1.1 = h
      · have aH : H := ⟨w.2,by rw [← show w.1 = ⟨h,hl⟩ from Subtype.ext e]; exact a⟩
        by_cases s : w.2 = t
        · unfold seat; rw [if_pos ⟨e,s⟩]
          exact .inr ⟨aH,.inr rfl⟩
        · rw [seat_other fun a => s a.2]
          refine .inr ⟨aH,.inl (Prod.ext e ?_)⟩
          change (!w.2) = t
          rw [opposite s,Bool.not_not]
      · rw [seat_other fun a => e a.1]
        exact .inl ⟨_,fl w a,seat_other fun a => e a.1⟩
    · refine .inl ⟨_,both a (!t),seat_other fun a => ?_⟩
      have := a.2
      cases t <;> cases this
    · refine .inl ⟨_,both a t,(seat_host hl).trans (Prod.ext rfl ?_)⟩
      exact (Bool.not_not t).symm
  · rintro v (⟨w,a,rfl⟩|⟨a,rfl|rfl⟩)
    · obtain ⟨z,⟨b,e⟩,un⟩ := m w a
      refine ⟨_,⟨.inl ⟨z,b,rfl⟩,e⟩,?_⟩
      rintro y ⟨⟨z',b',rfl⟩|⟨_,x⟩,f⟩
      · rw [un z' ⟨b',f⟩]
      · have r : (T.X.loc y).1 = c := by rcases x with rfl|rfl; exacts [M.host,M.guest]
        exact (seat_away M w ((T.X.hom f).1.trans r)).elim
    · refine ⟨(l,!t),⟨.inr ⟨a,.inr rfl⟩,M.edge⟩,?_⟩
      rintro y ⟨_,f⟩
      exact (M.only y ((T.X.hom f).1.symm.trans M.host)).resolve_left fun e =>
        T.X.C.irrefl (e ▸ f)
    · refine ⟨(h,t),⟨.inr ⟨a,.inl rfl⟩,M.edge.symm⟩,?_⟩
      rintro y ⟨_,f⟩
      exact (M.only y ((T.X.hom f).1.symm.trans M.guest)).resolve_right fun e =>
        T.X.C.irrefl (e ▸ f)

lemma seat_col : IsColouring (along T.X.C (seat T t h l)) (wireColour {k : T.X.ι // k ≠ l}) := by
  intro v w e a
  have e : v.1 = w.1 := e
  have a : T.X.C.Adj (seat T t h l v) (seat T t h l w) := a
  by_cases s : v.2 = w.2
  · rw [show v = w from Prod.ext e s] at a; exact T.X.C.irrefl a
  by_cases x : v.1.1 = h
  · -- the four ends of the two links would be a matching
    have key : ∀ {v w : Token {k : T.X.ι // k ≠ l}}, v.1 = w.1 → v.1.1 = h → v.2 = t → w.2 = (!t) →
        ¬ T.X.C.Adj (seat T t h l v) (seat T t h l w) := by
      intro v w e x va wb f
      have sv : seat T t h l v = (l,t) := ite_eq_left ⟨x,va⟩
      have sw : seat T t h l w = (h,!t) := by
        have n : ¬ (w.1.1 = h ∧ w.2 = t) := fun z => by
          have := wb.symm.trans z.2
          cases t <;> cases this
        rw [seat_other n,← e,x,wb]
      rw [sv,sw] at f
      clear sv sw va wb
      have gu := M.guest_away
      have ho := M.host_away
      have at_h {y} (g : T.X.C.Adj (h,t) y) : y = (l,!t) :=
        (M.only y ((T.X.hom g).1.symm.trans M.host)).resolve_left fun e => T.X.C.irrefl (e ▸ g)
      have at_l {y} (g : T.X.C.Adj (l,!t) y) : y = (h,t) :=
        (M.only y ((T.X.hom g).1.symm.trans M.guest)).resolve_right fun e => T.X.C.irrefl (e ▸ g)
      have own {k : T.X.ι} {b b' : Bool} (g : T.X.C.Adj (k,b) (k,b')) : False :=
        T.X.col (show k = k from rfl) g
      have bool (b : Bool) : b = t ∨ b = !t := by
        by_cases bt : b = t
        · exact .inl bt
        · exact .inr (opposite bt)
      refine nice_iff.mp T.X.nice {u | u.1 = h ∨ u.1 = l} ⟨(h,t),.inl rfl⟩
        (fun u a => a) ?_
      rintro ⟨k,b⟩ kin
      have kin : k = h ∨ k = l := kin
      rcases kin with kh|kl <;> rcases bool b with bt|bt
      · rw [kh,bt]
        exact ⟨(l,!t),⟨.inr rfl,M.edge⟩,fun y ⟨_,g⟩ => at_h g⟩
      · rw [kh,bt]
        refine ⟨(l,t),⟨.inr rfl,f.symm⟩,?_⟩
        rintro ⟨k',b'⟩ ⟨kin',g⟩
        have kin' : k' = h ∨ k' = l := kin'
        rcases kin' with kh'|kl'
        · rw [kh'] at g; exact (own g).elim
        · rw [kl'] at g ⊢
          rcases bool b' with bt'|bt'
          · rw [bt']
          · rw [bt'] at g
            exact (ho ((T.X.hom g).1.trans M.guest)).elim
      · rw [kl,bt]
        refine ⟨(h,!t),⟨.inl rfl,f⟩,?_⟩
        rintro ⟨k',b'⟩ ⟨kin',g⟩
        have kin' : k' = h ∨ k' = l := kin'
        rcases kin' with kh'|kl'
        · rw [kh'] at g ⊢
          rcases bool b' with bt'|bt'
          · rw [bt'] at g
            exact (gu ((T.X.hom g).1.trans M.host)).elim
          · rw [bt']
        · rw [kl'] at g; exact (own g).elim
      · rw [kl,bt]
        exact ⟨(h,t),⟨.inl rfl,M.edge.symm⟩,fun y ⟨_,g⟩ => at_l g⟩
    by_cases vt : v.2 = t
    · exact key e x vt (by rw [← vt]; exact opposite fun e => s e.symm) a
    · have wt : w.2 = t := by
        have := opposite vt
        rw [this] at s
        cases t <;> cases hw : w.2 <;> simp_all
      exact key e.symm (e ▸ x) wt (opposite vt) a.symm
  · rw [seat_other fun a => x a.1,seat_other fun a => x (e ▸ a.1)] at a
    exact T.X.col (congrArg Subtype.val e) a

/-- The proof after the step. -/
def merge : Linking (Function.update T.Γ c none) where
  ι := {k : T.X.ι // k ≠ l}
  C := along T.X.C (seat T t h l)
  loc := fun w => T.X.loc (seat T t h l w)
  name := fun k => T.X.name k.1
  leaf := by
    intro w
    refine (leaf_congr (Function.update_of_ne (seat_away M w) ..)).mpr ?_
    have := T.X.leaf (seat T t h l w)
    convert this using 1
    unfold Graph.litLabel
    rw [seat_sign]
    have : T.X.name (seat T t h l w).1 = T.X.name w.1.1 := by
      by_cases a : w.1.1 = h ∧ w.2 = t
      · unfold seat; rw [if_pos a,a.1]; exact M.name.symm
      · rw [seat_other a]
    rw [this]
  hom := fun {u v} e => (raw_update (seat_away M u)).mpr (T.X.hom e)
  p4 := along_p4 T.X.p4 _
  col := seat_col M
  nice := seat_nice M

/-- The state after the step. -/
def merged : State := ⟨Function.update T.Γ c none,T.cuts.erase c,merge M⟩

lemma merged_loc (w : Token {k : T.X.ι // k ≠ l}) :
    (merged M).X.loc w = T.X.loc (seat T t h l w) := rfl

lemma merged_adj {v w : Token {k : T.X.ι // k ≠ l}} : (merged M).X.C.Adj v w ↔
    T.X.C.Adj (seat T t h l v) (seat T t h l w) := Iff.rfl

theorem merged_lifts (li : T.X.Lifts Set.univ) : (merged M).X.Lifts Set.univ := by
  intro (w : Token {k : T.X.ι // k ≠ l}) _ y r
  have r := (raw_update (seat_away M w)).mp r
  obtain ⟨v,_,e,n⟩ := li (Set.mem_univ _) r
  have a : (T.X.loc v).1 ≠ c := (T.X.hom e).1 ▸ seat_away M w
  have s := seat_fold M a
  refine ⟨(M.fold v.1,v.2),Set.mem_univ _,?_,?_⟩
  · change T.X.C.Adj _ (seat T t h l (M.fold v.1,v.2))
    exact s.symm ▸ e
  · intro r
    have r : (raw (Function.update T.Γ c none)).Adj (T.X.loc (seat T t h l (M.fold v.1,v.2))) y := r
    rw [s] at r
    exact n ((raw_update a).mp r)

/-- The step in place joins two links and duplicates nothing. -/
theorem merged_turn (ok : T.Ok) (m : c ∈ T.cuts) : Turn T (merged M) c
    (fun u => (T.X.loc u).1 = c) M.fold (fun u => (M.fold u.1,u.2)) where
  here := m
  dead := fun _ => Iff.rfl
  flat := fun {u} e => M.flat u e
  link := fun _ => rfl
  inj := by
    intro u v a b e
    rw [← seat_fold M a,← seat_fold M b]
    exact congrArg _ e
  sur := fun w => ⟨seat T t h l w,seat_away M w,seat_inj (seat_fold M (seat_away M w))⟩
  shape := by
    intro u n
    refine .inl ⟨n,fun b e => ?_,?_⟩
    · have := (T.X.leaf u).live
      have fr := ok.fresh m
      rw [e] at this
      cases b
      · exact this fr.low
      · exact this fr.high
    · exact congrArg T.X.loc (seat_fold M n)
  same := by
    intro k k' e
    unfold Two.fold at e
    by_cases a : k = l <;> by_cases b : k' = l
    · exact .inl (a.trans b.symm)
    · rw [dif_pos a,dif_neg b] at e
      have e : h = k' := congrArg Subtype.val e
      exact .inr ⟨(l,!t),(h,t),a.symm,e,M.guest,M.host⟩
    · rw [dif_neg a,dif_pos b] at e
      have e : k = h := congrArg Subtype.val e
      exact .inr ⟨(h,t),(l,!t),e.symm,b.symm,M.host,M.guest⟩
    · rw [dif_neg a,dif_neg b] at e
      exact .inl (congrArg Subtype.val e)
  glue := by
    have hh : M.fold h = ⟨h,M.ne⟩ := dif_neg M.ne
    have hl : M.fold l = ⟨h,M.ne⟩ := dif_pos rfl
    intro u v a b
    rcases M.only u a with rfl|rfl <;> rcases M.only v b with rfl|rfl
    · rfl
    · exact hh.trans hl.symm
    · exact hl.trans hh.symm
    · rfl
  adj := by
    intro u v a b _
    change T.X.C.Adj (seat T t h l (M.fold u.1,u.2)) (seat T t h l (M.fold v.1,v.2)) ↔ _
    rw [seat_fold M a,seat_fold M b]
  cuts := by
    intro d _
    change d ∈ T.cuts.erase c ↔ _
    rw [Finset.mem_erase,and_comm]
  none := by
    intro b n
    have n : child c b ∈ T.cuts.erase c := n
    have := ok.live (Finset.mem_of_mem_erase n)
    have fr := ok.fresh m
    cases b
    · exact (this fr.low).elim
    · exact (this fr.high).elim
  back := by
    intro u v a b x
    have x : (raw (Function.update T.Γ c none)).Adj (T.X.loc (seat T t h l (M.fold u.1,u.2)))
      (T.X.loc (seat T t h l (M.fold v.1,v.2))) := x
    rw [seat_fold M a,seat_fold M b] at x
    exact (raw_update a).mp x

/-- Every other cut stays a single copy with all edges. -/
theorem merged_lone (lone : ∀ c ∈ T.cuts, ∀ A, T.Γ c = some A → T.X.Lone c A) :
    ∀ d ∈ (merged M).cuts, ∀ A, (merged M).Γ d = some A → (merged M).X.Lone d A := by
  intro d md A k
  have md : d ∈ T.cuts.erase c := md
  have k : Function.update T.Γ c none d = some A := k
  obtain ⟨dc,ds⟩ := Finset.mem_erase.mp md
  rw [Function.update_of_ne dc] at k
  have lo := lone d ds A k
  constructor
  · intro p a s
    obtain ⟨u,e⟩ := lo.all s
    have n : (T.X.loc u).1 ≠ c := by rw [e]; exact dc
    exact ⟨(M.fold u.1,u.2),(congrArg T.X.loc (seat_fold M n)).trans e⟩
  · intro w w' p e e'
    exact seat_inj (lo.one e e')
  · intro w w' p q e e' x
    exact lo.adj (u:=seat T t h l w) (v:=seat T t h l w') e e' x

end

end PWS.LKStar.G12.Mass
