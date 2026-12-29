import ProofsWithoutSyntax.LKStarAgreementCompound

/-!
# The state after a compound step is good

The main point is that no proper part of the links lifts. A part that meets only one of the two
new cuts is completed by the links that hang together with the other half of the conjunction.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Image (Annals)
open Perm (Addr ASeq)
open Linking

variable {S T : State} {c : Addr} {o : Bool} {θ : S.X.ι ≃ T.X.ι} {μ : S.X.ι → Option Bool}

lemma other {a b : Bool} (h : a ≠ b) : (!a) = b := by cases a <;> cases b <;> simp_all

lemma other_not {a b : Bool} (h : a ≠ !b) : a = b := by cases a <;> cases b <;> simp_all

/-- A link of K has an end in the half b of the cut. -/
def Hit (c : Addr) (θ : S.X.ι ≃ T.X.ι) (K : Set T.X.ι) (b : Bool) : Prop :=
  ∃ u s p, θ u.1 ∈ K ∧ S.X.loc u = (c,s :: b :: p)

namespace Opened

variable (h : Ready S c) (m : c ∈ S.cuts) (r : Opening S.Γ T.Γ c o) (t : Opened S T c o θ μ)

include r in
lemma far (u : Token S.X.ι) (b : Bool) : (S.X.loc u).1 ≠ child c b := by
  intro f
  have := (S.X.leaf u).live
  rw [f,r.free] at this
  exact this rfl

include t in
lemma young (b : Bool) : child c b ∈ T.cuts := by
  rw [t.cuts]; cases b <;> simp [child]

include h m r t

/-- Links that hang together stay in one projection. -/
lemma mark {k l : S.X.ι} (a : Conn S c [] k l) : μ k = μ l := by
  obtain ⟨v,b,e⟩ := t.own k
  exact own_unique h m r (k:=l) ⟨v,b,.trans _ _ _ e a⟩ (t.own l)

lemma turn : Turn S T c (fun _ => False) θ (fun u => (θ u.1,u.2)) where
  here := m
  dead := fun h => h.elim
  flat := fun h => h.elim
  link := fun _ => rfl
  inj := fun _ _ e => Prod.ext (θ.injective (congrArg Prod.fst e)) (congrArg Prod.snd e :)
  sur := fun w => ⟨(θ.symm w.1,w.2),id,Prod.ext (θ.apply_symm_apply _) rfl⟩
  shape := by
    intro u _
    by_cases n : (S.X.loc u).1 = c
    · obtain ⟨s,b,p,l⟩ := r.deep (S.X.leaf u) n
      refine .inr ⟨s,b,p,l,?_,t.young b⟩
      rw [t.loc,l,move_at]
    · exact .inl ⟨n,far r u,(t.loc u).trans (move_off n)⟩
  same := fun e => .inl (θ.injective e)
  glue := fun h => h.elim
  adj := by
    intro u v _ _ n
    have out : (S.X.loc u).1 ≠ c := fun e => n (e ▸ m)
    by_cases e : μ u.1 = μ v.1
    · exact t.inside u v e
    · refine iff_of_false (fun a => ?_) fun d => e ?_
      · obtain ⟨_,b,k⟩ := (t.between u v e).mp a
        rw [move_off out] at k
        exact far r u b k
      · exact t.mark h m r (Firm.conn_adj out d)
  cuts := by
    intro d n
    rw [t.cuts]
    have a : d ≠ 0 :: c := n false
    have b : d ≠ 1 :: c := n true
    simp [a,b,and_comm]
  none := fun _ _ => id
  back := by
    intro u v _ _ a
    change (raw T.Γ).Adj (T.X.loc (θ u.1,u.2)) (T.X.loc (θ v.1,v.2)) at a
    rw [t.loc,t.loc] at a
    by_cases n : (S.X.loc u).1 = c
    · obtain ⟨s,b,p,l⟩ := r.deep (S.X.leaf u) n
      rw [l,move_at] at a
      rw [l]
      by_cases n' : (S.X.loc v).1 = c
      · obtain ⟨s',b',p',l'⟩ := r.deep (S.X.leaf v) n'
        rw [l',move_at] at a
        rw [l']
        obtain rfl := child_inj a.1
        exact r.same.mp a
      · rw [move_off n'] at a
        exact (far r v b a.1.symm).elim
    · rw [move_off n] at a
      by_cases n' : (S.X.loc v).1 = c
      · obtain ⟨s',b',p',l'⟩ := r.deep (S.X.leaf v) n'
        rw [l',move_at] at a
        exact (far r u b' a.1).elim
      · rw [move_off n'] at a
        exact (r.away n (far r u)).mp a

/-- Every new cut is a single copy with all edges. -/
lemma lone : ∀ d ∈ T.cuts, ∀ A, T.Γ d = some A → T.X.Lone d A := by
  have tn := t.turn h m r
  -- the ends of T at a cut, and the leaf of S from which they come
  have place {d w p} (md : d ∈ T.cuts) (e : T.X.loc w = (d,p)) : ∃ u l, w = (θ u.1,u.2) ∧
      S.X.loc u = l ∧ l.1 ∈ S.cuts ∧ ((d ≠ c ∧ (∀ b, d ≠ child c b) ∧ l = (d,p)) ∨
        ∃ s b q, d = child c b ∧ p = s :: q ∧ l = (c,s :: b :: q)) := by
    obtain ⟨u,_,rfl⟩ := tn.sur w
    refine ⟨u,_,rfl,rfl,?_⟩
    rcases tn.shape (u:=u) id with ⟨a,b,f⟩|⟨s,b,q,f,g,_⟩
    · have f := f.symm.trans e
      rw [f] at a b ⊢
      exact ⟨((tn.cuts b).mp md).1,.inl ⟨a,b,rfl⟩⟩
    · have g := g.symm.trans e
      rw [f]
      refine ⟨m,.inr ⟨s,b,q,(congrArg Prod.fst g).symm,(congrArg Prod.snd g).symm,rfl⟩⟩
  intro d md A k
  constructor
  · intro p a sp
    by_cases n : ∃ b, d = child c b
    · obtain ⟨b,rfl⟩ := n
      obtain ⟨s,q,rfl,l⟩ := r.spot k sp
      obtain ⟨v,e⟩ := h.end_at (l:=(c,s :: b :: q)) m l
      exact ⟨(θ v.1,v.2),by rw [t.loc,e,move_at]⟩
    · push Not at n
      obtain ⟨a₁,a₂⟩ := (tn.cuts n).mp md
      obtain ⟨v,e⟩ := h.end_at (l:=(d,p)) a₁ ⟨A,(r.old a₂ n).symm.trans k,sp⟩
      exact ⟨(θ v.1,v.2),by rw [t.loc,e,move_off a₂]⟩
  · intro w w' p e e'
    obtain ⟨u,l,rfl,f,a,g⟩ := place md e
    obtain ⟨u',l',rfl,f',a',g'⟩ := place md e'
    have : l = l' := by
      rcases g with ⟨x,y,rfl⟩|⟨s,b,q,rfl,rfl,rfl⟩ <;>
        rcases g' with ⟨x',y',rfl⟩|⟨s',b',q',z,z',rfl⟩
      · rfl
      · exact (y b' z).elim
      · exact (y' b rfl).elim
      · obtain rfl := child_inj z
        obtain ⟨rfl,rfl⟩ := List.cons.inj z'
        rfl
    rw [h.one_at (u:=u) (v:=u') (by rw [f]; exact a) (by rw [f,f',this])]
  · intro w w' p q e e' x
    obtain ⟨u,l,rfl,f,a,g⟩ := place md e
    obtain ⟨u',l',rfl,f',a',g'⟩ := place md e'
    have x : (raw T.Γ).Adj (T.X.loc (θ u.1,u.2)) (T.X.loc (θ u'.1,u'.2)) := by
      rw [e,e']; exact ⟨rfl,A,k,x⟩
    have y := tn.back (u:=u) (v:=u') id id x
    have edge := h.edge (by rw [f]; exact a) y
    by_cases n : μ u.1 = μ u'.1
    · exact (t.inside u u' n).mpr edge
    · refine (t.between u u' n).mpr ?_
      rw [← t.loc,← t.loc,e,e']
      refine ⟨rfl,?_⟩
      rcases g with ⟨x,y,rfl⟩|⟨s,b,q,z,_,_⟩
      · refine (n (t.mark h m r (Firm.conn_adj ?_ edge))).elim
        rw [f]; exact x
      · exact ⟨b,z⟩

/-- One step of lifting, for two places in the same half of the cut. -/
lemma lift {K : Set T.X.ι} (lk : T.X.Lifts K) {u : Token S.X.ι} (a : θ u.1 ∈ K) {y : Loc} (x : (raw S.Γ).Adj (S.X.loc u) y)
      (ok : ∀ s b p, S.X.loc u = (c,s :: b :: p) → ∃ s' p', y = (c,s' :: b :: p')) :
      ∃ v : Token S.X.ι, θ v.1 ∈ K ∧ S.X.C.Adj u v ∧ ¬ (raw S.Γ).Adj (S.X.loc v) y ∧
        ∀ s b p, S.X.loc u = (c,s :: b :: p) → ∃ s' p', S.X.loc v = (c,s' :: b :: p') := by
  have tn := t.turn h m r
  -- the same for the places in T
  have go {y'} (x' : (raw T.Γ).Adj (T.X.loc (θ u.1,u.2)) y')
      (bk : ∀ v : Token S.X.ι, (T.X.loc (θ v.1,v.2)).1 = (T.X.loc (θ u.1,u.2)).1 →
        (raw S.Γ).Adj (S.X.loc v) y → (raw T.Γ).Adj (T.X.loc (θ v.1,v.2)) y') :
      ∃ v : Token S.X.ι, θ v.1 ∈ K ∧ S.X.C.Adj u v ∧ ¬ (raw S.Γ).Adj (S.X.loc v) y ∧
        (T.X.loc (θ v.1,v.2)).1 = (T.X.loc (θ u.1,u.2)).1 := by
    obtain ⟨w,b,e,f⟩ := lk (u:=(θ u.1,u.2)) a x'
    obtain ⟨v,_,rfl⟩ := tn.sur w
    have root := (T.X.hom e).1.symm
    refine ⟨v,b,?_,fun g => f (bk v root g),root⟩
    by_cases i : (S.X.loc u).1 ∈ S.cuts
    · exact h.edge i (tn.back id id (T.X.hom e))
    · exact (tn.adj id id i).mp e
  by_cases i : (S.X.loc u).1 = c
  · obtain ⟨s,b,p,l⟩ := r.deep (S.X.leaf u) i
    obtain ⟨s',p',rfl⟩ := ok s b p l
    have at_ {v s b p} (l : S.X.loc v = (c,s :: b :: p)) :
        T.X.loc (θ v.1,v.2) = (child c b,s :: p) := by rw [t.loc,l,move_at]
    obtain ⟨v,a₁,a₂,a₃,a₄⟩ := go (y':=(child c b,s' :: p'))
      (by rw [at_ l]; exact r.same.mpr (l ▸ x)) (by
        intro v e z
        have j : (S.X.loc v).1 = c := z.1
        obtain ⟨s₁,b₁,p₁,l₁⟩ := r.deep (S.X.leaf v) j
        rw [at_ l,at_ l₁] at e
        obtain rfl := child_inj e
        rw [at_ l₁]
        rw [l₁] at z
        exact r.same.mpr z)
    refine ⟨v,a₁,a₂,a₃,fun s₁ b₁ p₁ l₁ => ?_⟩
    have := l.symm.trans l₁
    cases this
    have j : (S.X.loc v).1 = c := (S.X.hom a₂).1.symm.trans i
    obtain ⟨s₂,b₂,p₂,l₂⟩ := r.deep (S.X.leaf v) j
    rw [at_ l,at_ l₂] at a₄
    obtain rfl := child_inj a₄
    exact ⟨s₂,p₂,l₂⟩
  · have off {v : Token S.X.ι} (i : (S.X.loc v).1 ≠ c) : T.X.loc (θ v.1,v.2) = S.X.loc v := by
      rw [t.loc,move_off i]
    obtain ⟨v,a₁,a₂,a₃,a₄⟩ := go (y':=y) (by rw [off i]; exact (r.away i (far r u)).mpr x) (by
        intro v e z
        have j : (S.X.loc v).1 ≠ c := by
          intro j
          obtain ⟨s,b,p,l⟩ := r.deep (S.X.leaf v) j
          rw [off i,t.loc,l,move_at] at e
          exact far r u b e.symm
        rw [off j]
        exact (r.away j (far r v)).mpr z)
    exact ⟨v,a₁,a₂,a₃,fun s b p l => (i (by rw [l])).elim⟩
/-- A half that is met is met on both sides. -/
lemma both {K : Set T.X.ι} (lk : T.X.Lifts K) {b : Bool} (a : Hit c θ K b)
    (s : Bool) : ∃ u p, θ u.1 ∈ K ∧ S.X.loc u = (c,s :: b :: p) := by
  obtain ⟨u,s',p,a,l⟩ := a
  by_cases e : s' = s
  · subst e; exact ⟨u,p,a,l⟩
  · obtain rfl : s = !s' := (other e).symm
    obtain ⟨q,_,lf⟩ := r.some (!s') b
    have lu := S.X.leaf u
    rw [l] at lu
    obtain ⟨v,a₁,a₂,a₃,a₄⟩ := t.lift h m r lk a (y:=(c,(!s') :: b :: q)) (by rw [l]; exact r.cross lu lf)
      (fun _ _ _ l' => by cases l.symm.trans l'; exact ⟨_,_,rfl⟩)
    obtain ⟨s₂,p₂,l₂⟩ := a₄ _ _ _ l
    by_cases e : s₂ = s'
    · subst e
      have lv := S.X.leaf v
      rw [l₂] at lv a₃
      exact (a₃ (r.cross lv lf)).elim
    · obtain rfl : s₂ = !s' := (other fun f => e f.symm).symm
      exact ⟨v,p₂,a₁,l₂⟩
/-- It is met next to every leaf. -/
lemma next {K : Set T.X.ι} (lk : T.X.Lifts K) {b : Bool} (a : Hit c θ K b) {t' : Bool} {q : Path} {a'} (lf : Leaf S.Γ (c,t' :: b :: q) a') :
      ∃ v p, θ v.1 ∈ K ∧ S.X.loc v = (c,t' :: b :: p) ∧
        ¬ (raw S.Γ).Adj (S.X.loc v) (c,t' :: b :: q) := by
  obtain ⟨u,p,a,l⟩ := t.both h m r lk a (!t')
  have lu := S.X.leaf u
  rw [l] at lu
  have x : (raw S.Γ).Adj (c,(!t') :: b :: p) (c,t' :: b :: q) := by
    have := r.cross (s:=!t') lu (by rw [Bool.not_not]; exact lf)
    rwa [Bool.not_not] at this
  obtain ⟨v,a₁,a₂,a₃,a₄⟩ := t.lift h m r lk a (y:=(c,t' :: b :: q)) (by rw [l]; exact x)
    (fun _ _ _ l' => by cases l.symm.trans l'; exact ⟨_,_,rfl⟩)
  obtain ⟨s₂,p₂,l₂⟩ := a₄ _ _ _ l
  by_cases e : s₂ = t'
  · subst e; exact ⟨v,p₂,a₁,l₂,a₃⟩
  · obtain rfl : s₂ = !t' := (other fun f => e f.symm).symm
    have lv := S.X.leaf v
    rw [l₂] at lv a₃
    have := r.cross (s:=!t') lv (by rw [Bool.not_not]; exact lf)
    rw [Bool.not_not] at this
    exact (a₃ this).elim
/-- What hangs together with a half that is not met completes K. -/
lemma grow {K : Set T.X.ι} (lk : T.X.Lifts K) (n : ∃ b, Hit c θ K b) :
    S.X.Lifts {k | θ k ∈ K ∨ ∃ b, ¬ Hit c θ K b ∧ μ k = some b} := by
  -- a new link is not at the disjunction
  have side {u : Token S.X.ι} {s b b' p} (e : μ u.1 = some b')
      (l : S.X.loc u = (c,s :: b :: p)) : s = !o ∧ b = b' := by
    obtain ⟨q,l'⟩ := own_end h m r (i:=some b') (e ▸ t.own u.1) (by rw [l])
    cases l.symm.trans l'
    exact ⟨rfl,rfl⟩
  have mine {u : Token S.X.ι} {b p} (l : S.X.loc u = (c,(!o) :: b :: p)) : μ u.1 = some b :=
    own_unique h m r (t.own u.1) ⟨u,⟨p,l⟩,.refl _⟩
  intro u a y x
  by_cases i : (S.X.loc u).1 = c
  swap
  · rcases a with a|⟨b,hb,a⟩
    · obtain ⟨v,a₁,a₂,a₃,_⟩ := t.lift h m r lk a x (fun _ _ _ l => (i (by rw [l])).elim)
      exact ⟨v,.inl a₁,a₂,a₃⟩
    · obtain ⟨v,a₁,a₂,_,a₃⟩ := h.lifts_away (w:=[]) i x
      exact ⟨v,.inr ⟨b,hb,(t.mark h m r a₁).symm.trans a⟩,a₂,a₃⟩
  obtain ⟨s,b,p,l⟩ := r.deep (S.X.leaf u) i
  obtain ⟨⟨_,lu⟩,_,ly⟩ := raw_leaf x
  obtain ⟨s',b',q,rfl⟩ := r.deep ly (x.1.symm.trans i)
  -- the end at the leaf itself
  have exact_ {v : Token S.X.ι} (l' : S.X.loc v = (c,s' :: b' :: q))
      (a : θ v.1 ∈ K ∨ ∃ b, ¬ Hit c θ K b ∧ μ v.1 = some b) :
      ∃ v : Token S.X.ι, (θ v.1 ∈ K ∨ ∃ b, ¬ Hit c θ K b ∧ μ v.1 = some b) ∧ S.X.C.Adj u v ∧
        ¬ (raw S.Γ).Adj (S.X.loc v) (c,s' :: b' :: q) :=
    ⟨v,a,h.edge (by rw [i]; exact m) (by rw [l']; exact x),by rw [l']; exact (raw S.Γ).irrefl⟩
  obtain ⟨v₀,l₀⟩ := h.end_at (l:=(c,s' :: b' :: q)) m ly
  -- an end of K that is adjacent
  have use {v : Token S.X.ι} (a : θ v.1 ∈ K) (y : (raw S.Γ).Adj (S.X.loc u) (S.X.loc v))
      (z : ¬ (raw S.Γ).Adj (S.X.loc v) (c,s' :: b' :: q)) :
      ∃ v : Token S.X.ι, (θ v.1 ∈ K ∨ ∃ b, ¬ Hit c θ K b ∧ μ v.1 = some b) ∧ S.X.C.Adj u v ∧
        ¬ (raw S.Γ).Adj (S.X.loc v) (c,s' :: b' :: q) :=
    ⟨v,.inl a,h.edge (by rw [i]; exact m) y,z⟩
  rw [l] at lu x
  -- ends on different sides are adjacent
  have cross {v : Token S.X.ι} {t' q'} (l' : S.X.loc v = (c,t' :: q')) (d : s ≠ t') :
      (raw S.Γ).Adj (S.X.loc u) (S.X.loc v) := by
    obtain rfl : t' = !s := (other d).symm
    have lv := S.X.leaf v
    rw [l'] at lv
    rw [l,l']
    exact r.cross lu lv
  by_cases hb : Hit c θ K b'
  · by_cases ds : s = s'
    · subst ds
      by_cases db : b = b'
      · subst db
        rcases a with a|⟨b',nb,a⟩
        · obtain ⟨v,a₁,a₂,a₃,_⟩ := t.lift h m r lk a (y:=(c,s :: b :: q)) (by rw [l]; exact x)
            (fun _ _ _ l' => by cases l.symm.trans l'; exact ⟨_,_,rfl⟩)
          exact ⟨v,.inl a₁,a₂,a₃⟩
        · obtain ⟨_,rfl⟩ := side a l
          exact (nb hb).elim
      · -- the side is a conjunction
        have so : s = !o := ((r.apart lu ly db).mp x).resolve_left (fun n => n rfl)
        obtain ⟨v,p',a₁,l₁,a₂⟩ := t.next h m r lk hb ly
        refine use a₁ ?_ a₂
        have lv := S.X.leaf v
        rw [l₁] at lv
        rw [l,l₁]
        exact (r.apart lu lv db).mpr (.inr so)
    · obtain ⟨v,p',a₁,l₁,a₂⟩ := t.next h m r lk hb ly
      exact use a₁ (cross l₁ ds) a₂
  · by_cases so : s' = !o
    · subst so
      exact exact_ l₀ (.inr ⟨b',hb,mine l₀⟩)
    · obtain rfl : s' = o := other_not so
      obtain ⟨b₁,n⟩ := n
      have ne : b₁ ≠ b' := fun e => hb (e ▸ n)
      by_cases ds : s = s'
      · subst ds
        have db : b = b' := by
          by_contra db
          rcases (r.apart lu ly db).mp x with n|n
          · exact n rfl
          · cases s <;> cases n
        subst db
        rcases a with a|⟨b',nb,a⟩
        · exact (hb ⟨u,s,p,a,l⟩).elim
        · have := (side a l).1
          cases s <;> cases this
      · obtain ⟨v,p',a₁,l₁⟩ := t.both h m r lk n s'
        refine use a₁ (cross l₁ ds) ?_
        have lv := S.X.leaf v
        rw [l₁] at lv ⊢
        rw [r.apart lv ly ne]
        rintro (n|n)
        · exact n rfl
        · cases s' <;> cases n

/-- No proper part of the links lifts. -/
lemma whole (K : Set T.X.ι) (n : K.Nonempty) (lk : T.X.Lifts K) : K = Set.univ := by
  obtain ⟨x,hx⟩ := n
  have hx : θ (θ.symm x) ∈ K := by rwa [θ.apply_symm_apply]
  -- an end at the cut in the half b
  have some_ (s b : Bool) : ∃ u p, S.X.loc u = (c,s :: b :: p) := by
    obtain ⟨p,_,lf⟩ := r.some s b
    obtain ⟨u,l⟩ := h.end_at (l:=(c,s :: b :: p)) m lf
    exact ⟨u,p,l⟩
  by_cases hit : ∃ b, Hit c θ K b
  · have full := h.whole _ ⟨_,Or.inl hx⟩ (t.grow h m r lk hit)
    have all (b : Bool) : Hit c θ K b := by
      by_contra nb
      obtain ⟨u,p,l⟩ := some_ o b
      rcases (full ▸ Set.mem_univ u.1 : u.1 ∈ {k | θ k ∈ K ∨ ∃ b, ¬ Hit c θ K b ∧ μ k = some b})
        with a|⟨b',_,a⟩
      · exact nb ⟨u,o,p,a,l⟩
      · have := own_unique h m r (a ▸ t.own u.1 : Own S c o u.1 (some b'))
          (⟨u,⟨b,p,l⟩,.refl _⟩ : Own S c o u.1 none)
        cases this
    refine Set.eq_univ_iff_forall.mpr fun y => ?_
    rcases (full ▸ Set.mem_univ (θ.symm y) :
      θ.symm y ∈ {k | θ k ∈ K ∨ ∃ b, ¬ Hit c θ K b ∧ μ k = some b}) with a|⟨b,nb,_⟩
    · rwa [θ.apply_symm_apply] at a
    · exact (nb (all b)).elim
  · have off (u : Token S.X.ι) (a : θ u.1 ∈ K) : (S.X.loc u).1 ≠ c := by
      intro e
      obtain ⟨s,b,p,l⟩ := r.deep (S.X.leaf u) e
      exact hit ⟨b,u,s,p,a,l⟩
    have full := h.whole {k | θ k ∈ K} ⟨_,hx⟩ fun u a y e => by
      obtain ⟨v,a₁,a₂,a₃,_⟩ := t.lift h m r lk a e (fun _ _ _ l => (off u a (by rw [l])).elim)
      exact ⟨v,a₁,a₂,a₃⟩
    obtain ⟨u,p,l⟩ := some_ o false
    exact (off u (full ▸ Set.mem_univ u.1 : u.1 ∈ {k | θ k ∈ K}) (by rw [l])).elim

/-- The next state is firm. -/
theorem firm (ok : T.Ok) : Firm T where
  ok := ok
  lift := t.lifts
  whole := t.whole h m r
  lone := t.lone h m r

end Opened

end PWS.LKStar.Hughes
