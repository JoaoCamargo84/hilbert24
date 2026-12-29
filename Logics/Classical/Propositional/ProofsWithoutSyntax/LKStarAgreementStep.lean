import ProofsWithoutSyntax.LKStarAgreementClean

/-!
# A compound step without shared links

In a good state the links fall into three sets that hang together with the disjunction and with
the two halves of the conjunction of the cut. The hub after the step has every link once, in the
projection to which it belongs.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Image (Annals)
open Perm (Addr ASeq)
open Linking

/-! ## The roots before and after the step -/

/-- The conjunct o of the cut formula at c is a disjunction and the other one a conjunction.
Their halves become the roots of Γ' at the two children of c. -/
structure Opening (Γ Γ' : ASeq) (c : Addr) (o : Bool) : Prop where
  deep : ∀ {l a}, Leaf Γ l a → l.1 = c → ∃ s b p, l = (c,s :: b :: p)
  same : ∀ {s t b p q}, (raw Γ').Adj (child c b,s :: p) (child c b,t :: q) ↔
    (raw Γ).Adj (c,s :: b :: p) (c,t :: b :: q)
  apart : ∀ {s t b b' p q a a'}, Leaf Γ (c,s :: b :: p) a → Leaf Γ (c,t :: b' :: q) a' → b ≠ b' →
    ((raw Γ).Adj (c,s :: b :: p) (c,t :: b' :: q) ↔ s ≠ t ∨ s = !o)
  cross : ∀ {s p q a a'}, Leaf Γ (c,s :: p) a → Leaf Γ (c,(!s) :: q) a' →
    (raw Γ).Adj (c,s :: p) (c,(!s) :: q)
  away : ∀ {l m}, l.1 ≠ c → (∀ b, l.1 ≠ child c b) → ((raw Γ').Adj l m ↔ (raw Γ).Adj l m)
  free : ∀ {b}, Γ (child c b) = none
  some : ∀ s b, ∃ p a, Leaf Γ (c,s :: b :: p) a
  young : ∀ {b p y}, (raw Γ').Adj (child c b,p) y → ∃ t q, y = (child c b,t :: q)
  spot : ∀ {b A p a}, Γ' (child c b) = Option.some A → Spot A p a →
    ∃ s q, p = s :: q ∧ Leaf Γ (c,s :: b :: q) a
  old : ∀ {z}, z ≠ c → (∀ b, z ≠ child c b) → Γ' z = Γ z

lemma halves {Γ : ASeq} {c : Addr} (f : Fresh Γ c) {C : Bool → Bool → Formula} {o : Bool}
    (h : Γ c = some (conj (cond o (conj (C false false) (C false true))
        (disj (C false false) (C false true)))
      (cond o (disj (C true false) (C true true)) (conj (C true false) (C true true))))) :
    Opening Γ (split Γ c (conj (C false false) (C true false)) (conj (C false true) (C true true)))
      c o := by
  have at_ (b : Bool) : split Γ c (conj (C false false) (C true false))
      (conj (C false true) (C true true)) (child c b) = some (conj (C false b) (C true b)) := by
    cases b
    · exact split_low
    · exact split_high
  have off {z} (n : z ≠ c) (m : ∀ b, z ≠ child c b) : split Γ c (conj (C false false) (C true false))
      (conj (C false true) (C true true)) z = Γ z := split_off n ⟨m false,m true⟩
  have leaf {s b p a} : Leaf Γ (c,s :: b :: p) a ↔ Spot (C s b) p a := by
    constructor
    · rintro ⟨A,e,k⟩
      cases Option.some.inj (h.symm.trans e)
      cases o <;> cases s <;> cases b <;> exact k
    · intro k
      refine ⟨_,h,?_⟩
      cases o <;> cases s <;> cases b <;> exact k
  constructor
  · intro l a k e
    obtain ⟨p,rfl,t⟩ := k.at_root h e
    rcases p with _|⟨s,p⟩
    · exact t.elim
    · rcases p with _|⟨b,p⟩
      · cases o <;> cases s <;> exact t.elim
      · exact ⟨s,b,p,rfl⟩
  · intro s t b p q
    rw [raw_at (l:=(child c b,s :: p)) (at_ b),raw_at (l:=(c,s :: b :: p)) h]
    refine and_congr (iff_of_true rfl rfl) ?_
    cases o <;> cases s <;> cases t <;> cases b <;> exact Iff.rfl
  · intro s t b b' p q a a' k l n
    rw [raw_at (l:=(c,s :: b :: p)) h]
    have k := leaf.mp k
    have l := leaf.mp l
    cases o <;> cases s <;> cases t <;> cases b <;> cases b' <;>
      first
      | exact (n rfl).elim
      | exact iff_of_true ⟨rfl,⟨_,k⟩,_,l⟩ (by decide)
      | exact iff_of_false (fun h => h.2.elim) (by decide)
  · rintro s p q a a' ⟨A,e,k⟩ ⟨A',e',l⟩
    refine (raw_at (l:=(c,s :: p)) h).mpr ⟨rfl,?_⟩
    cases Option.some.inj (h.symm.trans e)
    cases Option.some.inj (h.symm.trans e')
    cases s
    · exact ⟨⟨_,k⟩,_,l⟩
    · exact ⟨⟨_,k⟩,_,l⟩
  · intro l m n k
    change (_ ∧ _) ↔ (_ ∧ _)
    rw [off n k]
  · intro b; cases b; exacts [f.low,f.high]
  · intro s b
    obtain ⟨p,a,k⟩ := spot_exists (C s b)
    exact ⟨p,a,leaf.mpr k⟩
  · rintro b p ⟨z,q⟩ r
    obtain ⟨e,x⟩ := (raw_at (l:=(child c b,p)) (at_ b)).mp r
    obtain rfl : child c b = z := e
    obtain ⟨_,a,k⟩ := cross_spots x
    obtain ⟨t,q,rfl,_⟩ := spot_conj.mp k
    exact ⟨t,q,rfl⟩
  · intro b A p a e k
    cases Option.some.inj ((at_ b).symm.trans e)
    obtain ⟨s,q,rfl,k⟩ := spot_conj.mp k
    refine ⟨s,q,rfl,leaf.mpr ?_⟩
    cases s <;> exact k
  · exact fun n m => off n m

/-- The links after a compound step and their table. -/
lemma cut_halves {S S' : State} {c : Addr} (o : S.Ok) (m : c ∈ S.cuts) (r : Cut S c S')
    (n : ∀ x s, S.Γ c ≠ some (conj (lit x s) (lit x (!s)))) : ∃ o : Bool, Opening S.Γ S'.Γ c o ∧
      S'.cuts = insert (0 :: c) (insert (1 :: c) (S.cuts.erase c)) ∧
        S'.X.Shows ((S.X.table.compound c).pick
          (Subtype.val : {q // S.X.table.Part c o q} → S.X.ι × Option Bool)) := by
  have all (o : Bool) (q) : S.X.table.Part c o q ↔
      ∃ m : {q // S.X.table.Part c o q}, m.val = q := ⟨fun h => ⟨⟨q,h⟩,rfl⟩,fun ⟨m,e⟩ => e ▸ m.property⟩
  obtain ⟨A,h⟩ := o.cut c m
  have f := o.fresh m
  cases A with
  | lit x s => exact (n x s h).elim
  | disj A B =>
    obtain ⟨a,b,d⟩ := r.shows_or (table_shows S.X) h Subtype.val_injective (all false)
    refine ⟨false,?_,b,d⟩
    rw [a]
    exact halves (C:=fun s b => cond s (cond b B.dual A.dual) (cond b B A)) (o:=false) f h
  | conj A B =>
    obtain ⟨a,b,d⟩ := r.shows_and (table_shows S.X) h Subtype.val_injective (all true)
    refine ⟨true,?_,b,d⟩
    rw [a]
    exact halves (C:=fun s b => cond s (cond b B.dual A.dual) (cond b B A)) (o:=true) f h

/-! ## Links away from the cut -/

namespace Firm

variable {S : State} {c : Addr} {w : Path}

/-- Lifting outside the cut c stays among links that hang together. -/
lemma lifts_away (h : Firm S) {u : Token S.X.ι} (n : (S.X.loc u).1 ≠ c) {y : Loc}
    (r : (raw S.Γ).Adj (S.X.loc u) y) : ∃ v, Conn S c w u.1 v.1 ∧ S.X.C.Adj u v ∧
      (S.X.loc v).1 = (S.X.loc u).1 ∧ ¬ (raw S.Γ).Adj (S.X.loc v) y := by
  by_cases m : (S.X.loc u).1 ∈ S.cuts
  · obtain ⟨A,k⟩ := h.ok.cut _ m
    have lone := h.lone _ m _ k
    obtain ⟨z,q⟩ := y
    obtain ⟨e,x⟩ := (raw_at k).mp r
    obtain rfl : (S.X.loc u).1 = z := e
    obtain ⟨_,a,t⟩ := cross_spots x
    obtain ⟨v,l⟩ := lone.all t
    refine ⟨v,.rel _ _ (.cut (by rw [l]) m n),lone.adj rfl l x,by rw [l],?_⟩
    rw [l]; exact (raw S.Γ).irrefl
  · obtain ⟨v,_,e,x⟩ := h.lift (Set.mem_univ u.1) r
    exact ⟨v,.rel _ _ (.edge e m),e,(S.X.hom e).1.symm,x⟩

/-- A set that is closed under hanging together, and does not meet c, is empty. -/
lemma avoid (h : Firm S) (m : c ∈ S.cuts) {K : Set S.X.ι}
    (closed : ∀ k ∈ K, ∀ l, Conn S c w k l → l ∈ K)
    (off : ∀ u : Token S.X.ι, u.1 ∈ K → (S.X.loc u).1 ≠ c) : K = ∅ := by
  by_contra n
  have := h.whole K (Set.nonempty_iff_ne_empty.mpr n) fun u k y r => by
    obtain ⟨v,a,b,_,d⟩ := h.lifts_away (w:=w) (off u k) r
    exact ⟨v,closed _ k _ a,b,d⟩
  obtain ⟨A,e⟩ := h.ok.cut c m
  obtain ⟨p,a,t⟩ := spot_exists (conj A A.dual)
  obtain ⟨v,l⟩ := (h.lone c m _ e).all t
  exact off v (this ▸ Set.mem_univ _) (by rw [l])

/-- Every link hangs together with an end at the cut. -/
lemma reach (h : Firm S) (m : c ∈ S.cuts) (k : S.X.ι) :
    ∃ v, (S.X.loc v).1 = c ∧ Conn S c w v.1 k := by
  by_contra n
  push Not at n
  have := h.avoid (w:=w) m (K:={l | Conn S c w k l}) (fun l a l' b => .trans _ _ _ a b)
    fun u a e => n u e (.symm _ _ a)
  exact (this ▸ (show k ∈ {l | Conn S c w k l} from .refl _) : k ∈ (∅ : Set S.X.ι))

/-- Edges at a cut are all present. -/
lemma edge (h : Firm S) {u v : Token S.X.ι} (m : (S.X.loc u).1 ∈ S.cuts)
    (r : (raw S.Γ).Adj (S.X.loc u) (S.X.loc v)) : S.X.C.Adj u v := by
  obtain ⟨A,k⟩ := h.ok.cut _ m
  obtain ⟨e,x⟩ := (raw_at k).mp r
  exact (h.lone _ m _ k).adj (q:=(S.X.loc v).2) rfl (Prod.ext e.symm rfl) x

/-- Every leaf of a cut has an end. -/
lemma end_at (h : Firm S) {l : Loc} (m : l.1 ∈ S.cuts) {a} (k : Leaf S.Γ l a) :
    ∃ v, S.X.loc v = l := by
  obtain ⟨A,e,t⟩ := k
  exact (h.lone _ m A e).all t

lemma one_at (h : Firm S) {u v : Token S.X.ι} (m : (S.X.loc u).1 ∈ S.cuts)
    (e : S.X.loc u = S.X.loc v) : u = v := by
  obtain ⟨A,k⟩ := h.ok.cut _ m
  exact (h.lone _ m _ k).one rfl e.symm

/-- Outside the cuts, or at another cut, neighbours hang together. -/
lemma conn_adj {u v : Token S.X.ι} (n : (S.X.loc u).1 ≠ c) (e : S.X.C.Adj u v) :
    Conn S c w u.1 v.1 := by
  by_cases m : (S.X.loc u).1 ∈ S.cuts
  · exact .rel _ _ (.cut (S.X.hom e).1 m n)
  · exact .rel _ _ (.edge e m)

end Firm

end PWS.LKStar.Hughes
