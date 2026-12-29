import ProofsWithoutSyntax.LKStarG6Steps
import Mathlib.Tactic.Ring

/-!
# A program for the component test

The input is a combinatorial proof with n vertices over a sequent with s occurrences of
subformulas. The arrays contain the table of the sequent, the number of the leaf below each
vertex, and the adjacency matrix. The program `joinTest` returns 1 iff the proof passes the test
of G6. That is proved in `LKStarG6Cost`. This file says what the program computes in terms of the
arrays (`joinTest_run`), and counts its steps (`joinTest_steps`).

For each conjunction the program does not search for the components. It assigns to every vertex a
vertex of the right side: to a vertex of the left side its last neighbour there, and to a vertex
of the right side the one that belongs to its last neighbour on the left. The conjunction passes
if every vertex over it has a neighbour on the other side, adjacent vertices have the same value,
and vertices on different sides with the same value are adjacent.
-/

namespace PWS.LKStar.Image.Cost

open Steps

/-! ## The program -/

/-- The arrays. The first line is the input, with s in `occs` and n in `verts`. -/
inductive Name where
  | occs | verts | kind | mid | fin | leaf | adj
  | f | v | w | side | near | rep | ok
  deriving DecidableEq

def var (a : Name) : Expr Name := .get a (.num 0) (.num 0)
def cell (a i : Name) : Expr Name := .get a (var i) (.num 0)
def non (x : Expr Name) : Expr Name := .pick x (.num 0) (.num 1)
def both (x y : Expr Name) : Expr Name := .pick x y (.num 0)

def sideOf : Expr Name :=
  .pick (both (.eq (cell .kind .f) (.num 2)) (.lt (var .f) (cell .leaf .v)))
    (.pick (.lt (cell .leaf .v) (cell .mid .f)) (.num 1)
      (.pick (.lt (cell .leaf .v) (cell .fin .f)) (.num 2) (.num 0)))
    (.num 0)

/-- side[v] is 1 over the left part of f, 2 over the right part, and 0 for all other vertices. It
is always 0 if f is no conjunction. -/
def sides : Code Name :=
  .loop .v (var .verts) (.put .side (var .v) (.num 0) sideOf)

/-- The edge from v to w joins the two sides. -/
def crosses : Expr Name :=
  both (both (cell .side .v) (cell .side .w))
    (both (non (.eq (cell .side .v) (cell .side .w))) (.get .adj (var .v) (var .w)))

/-- near[v] is the last neighbour of v on the other side, and n if there is none. -/
def nears : Code Name :=
  .loop .v (var .verts) (.seq (.put .near (var .v) (.num 0) (var .verts))
    (.loop .w (var .verts)
      (.put .near (var .v) (.num 0) (.pick crosses (var .w) (cell .near .v)))))

def repOf : Expr Name :=
  .pick (.eq (cell .side .v) (.num 1)) (cell .near .v)
    (.pick (.lt (cell .near .v) (var .verts)) (.get .near (cell .near .v) (.num 0)) (var .verts))

/-- rep[v] is the vertex of the right side that is assigned to v. -/
def reps : Code Name :=
  .loop .v (var .verts) (.put .rep (var .v) (.num 0) repOf)

/-- The vertex v has no neighbour on the other side, or v and w are joined and have different
values of rep, or they are on different sides, not joined, and have the same value. -/
def bad : Expr Name :=
  both (cell .side .v) (.pick (.eq (cell .near .v) (var .verts)) (.num 1)
    (both (cell .side .w) (.pick (.get .adj (var .v) (var .w))
      (non (.eq (cell .rep .v) (cell .rep .w)))
      (both (non (.eq (cell .side .v) (cell .side .w))) (.eq (cell .rep .v) (cell .rep .w))))))

/-- ok becomes 0 if there is a bad pair. -/
def checks : Code Name :=
  .loop .v (var .verts) (.loop .w (var .verts)
    (.put .ok (.num 0) (.num 0) (.pick bad (.num 0) (var .ok))))

def joinTest : Code Name :=
  .seq (.put .ok (.num 0) (.num 0) (.num 1))
    (.loop .f (var .occs) (.seq sides (.seq nears (.seq reps checks))))

/-! ## The functions that it computes -/

/-- The last number below k with the property q, and d if there is none. -/
def last (q : ℕ → Prop) [DecidablePred q] (d : ℕ) : ℕ → ℕ
  | 0 => d
  | k + 1 => if q k then k else last q d k

section Last
variable {q r : ℕ → Prop} [DecidablePred q] [DecidablePred r] {d k : ℕ}

lemma last_spec : (last q d k < k ∧ q (last q d k)) ∨ ((∀ i < k, ¬ q i) ∧ last q d k = d) := by
  induction k with
  | zero => exact .inr ⟨fun _ h => (Nat.not_lt_zero _ h).elim,rfl⟩
  | succ k ih =>
    unfold last
    split
    · exact .inl ⟨Nat.lt_succ_self k,‹_›⟩
    · rename_i n
      rcases ih with ⟨a,b⟩|⟨a,b⟩
      · exact .inl ⟨a.trans (Nat.lt_succ_self k),b⟩
      · refine .inr ⟨fun i h => ?_,b⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp h with h|rfl
        exacts [a i h,n]

lemma last_congr (h : ∀ i < k, q i ↔ r i) : last q d k = last r d k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold last
    rw [ih fun i l => h i (by omega)]
    exact ite_congr (propext (h k (by omega))) (fun _ => rfl) fun _ => rfl

end Last

/-- The input. -/
structure Data where
  occs : ℕ
  verts : ℕ
  kind : ℕ → ℕ
  mid : ℕ → ℕ
  fin : ℕ → ℕ
  leaf : ℕ → ℕ
  adj : ℕ → ℕ → ℕ

namespace Data
variable (d : Data) (f v w : ℕ)

def side : ℕ :=
  if d.kind f = 2 ∧ f < d.leaf v then
    if d.leaf v < d.mid f then 1 else if d.leaf v < d.fin f then 2 else 0
  else 0

def Crosses : Prop :=
  (d.side f v ≠ 0 ∧ d.side f w ≠ 0) ∧ d.side f v ≠ d.side f w ∧ d.adj v w ≠ 0

instance : DecidablePred (d.Crosses f v) := fun _ => by unfold Crosses; infer_instance

def near : ℕ := last (d.Crosses f v) d.verts d.verts

def rep : ℕ :=
  if d.side f v = 1 then d.near f v
  else if d.near f v < d.verts then d.near f (d.near f v) else d.verts

def Bad : Prop :=
  d.side f v ≠ 0 ∧ (d.near f v = d.verts ∨ d.side f w ≠ 0 ∧
    if d.adj v w ≠ 0 then d.rep f v ≠ d.rep f w
    else d.side f v ≠ d.side f w ∧ d.rep f v = d.rep f w)

/-- There is no bad pair for f. -/
def Good : Prop := ∀ v < d.verts, ∀ w < d.verts, ¬ d.Bad f v w

lemma side_le : d.side f v ≤ 2 := by
  unfold side
  split_ifs <;> omega

end Data

/-! ## The run -/

def read (m : Memory Name) : Data :=
  ⟨m .occs 0 0,m .verts 0 0,(m .kind · 0),(m .mid · 0),(m .fin · 0),(m .leaf · 0),m .adj⟩

/-- Only arrays in the list have changed. -/
def Only (l : List Name) (m m' : Memory Name) : Prop := ∀ b ∉ l, m' b = m b

/-- The number is the answer 1 or 0 to the question P. -/
def Says (x : ℕ) (P : Prop) : Prop := (x = 1 ∧ P) ∨ (x = 0 ∧ ¬ P)

section Run
variable {m m' n' : Memory Name} {l l' : List Name} {a : Name} {d : Data} {f : ℕ} {x : ℕ}
  {P Q : Prop} {s t u : Expr Name}

lemma Says.iff (h : Says x P) : x = 1 ↔ P := by
  rcases h with ⟨rfl,p⟩|⟨rfl,n⟩
  · exact ⟨fun _ => p,fun _ => rfl⟩
  · exact ⟨fun e => absurd e (by decide),fun p => (n p).elim⟩

lemma Says.congr (h : Says x P) (e : P ↔ Q) : Says x Q := by
  rwa [propext e] at h

lemma Only.refl (l : List Name) (m : Memory Name) : Only l m m := fun _ _ => rfl

lemma Only.trans (h : Only l m m') (k : Only l m' n') : Only l m n' :=
  fun b n => (k b n).trans (h b n)

lemma Only.mono (h : Only l m m') (s : l ⊆ l') : Only l' m m' := fun b n => h b fun k => n (s k)

lemma Only.write (h : Only l m m') (ha : a ∈ l) (i j x : ℕ) :
    Only l m (Steps.write m' a i j x) :=
  fun b n => (write_ne (show b ≠ a from fun e => n (e ▸ ha)) _ _ _).trans (h b n)

lemma put_ne {b : Name} (h : b ≠ a) (i j x : Expr Name) :
    ((Code.put a i j x).run m).1 b = m b := write_ne h _ _ _

/-- The arrays that the program assigns. -/
def work : List Name := [.f,.v,.w,.side,.near,.rep,.ok]

lemma Only.read (h : Only work m m') : read m' = read m := by
  unfold Cost.read
  rw [h .occs (by decide),h .verts (by decide),h .kind (by decide),h .mid (by decide),
    h .fin (by decide),h .leaf (by decide),h .adj (by decide)]

lemma read_write (ha : a ∈ work) (i j x : ℕ) : read (write m a i j x) = read m :=
  Only.read ((Only.refl _ _).write ha i j x)

lemma val_both : (both s t).val m ≠ 0 ↔ s.val m ≠ 0 ∧ t.val m ≠ 0 := by
  unfold both
  simp only [Expr.val]
  split <;> simp_all

lemma val_non : (non s).val m ≠ 0 ↔ ¬ s.val m ≠ 0 := by
  unfold non
  simp only [Expr.val]
  split <;> simp_all

lemma val_eq : (Expr.eq s t).val m ≠ 0 ↔ s.val m = t.val m := by
  simp only [Expr.val]
  split <;> simp_all

lemma val_lt : (Expr.lt s t).val m ≠ 0 ↔ s.val m < t.val m := by
  simp only [Expr.val]
  split <;> simp_all

lemma val_pick : (Expr.pick s t u).val m = if s.val m ≠ 0 then t.val m else u.val m := by
  simp only [Expr.val,ne_eq,ite_not]

lemma sideOf_val : sideOf.val m = (read m).side (m .f 0 0) (m .v 0 0) := by
  simp only [sideOf,val_pick,val_both,val_eq,val_lt]
  rfl

lemma crosses_val (hv : m .side (m .v 0 0) 0 = d.side f (m .v 0 0))
    (hw : m .side (m .w 0 0) 0 = d.side f (m .w 0 0)) (ha : m .adj = d.adj) :
    crosses.val m ≠ 0 ↔ d.Crosses f (m .v 0 0) (m .w 0 0) := by
  simp only [crosses,val_both,val_non,val_eq]
  unfold Data.Crosses
  rw [← hv,← hw,← ha]
  rfl

lemma repOf_val (hn : m .verts 0 0 = d.verts) (hs : m .side (m .v 0 0) 0 = d.side f (m .v 0 0))
    (h : ∀ v < d.verts, m .near v 0 = d.near f v) (hv : m .v 0 0 < d.verts) :
    repOf.val m = d.rep f (m .v 0 0) := by
  simp only [repOf,val_pick,val_eq,val_lt]
  unfold Data.rep
  rw [← hs,← h _ hv,← hn]
  refine ite_congr rfl (fun _ => rfl) fun _ => ite_congr rfl (fun k => ?_) fun _ => rfl
  exact h _ (hn ▸ k)

lemma bad_val (hn : m .verts 0 0 = d.verts) (ha : m .adj = d.adj)
    (hs : ∀ v < d.verts, m .side v 0 = d.side f v) (h : ∀ v < d.verts, m .near v 0 = d.near f v)
    (hr : ∀ v < d.verts, m .rep v 0 = d.rep f v) (hv : m .v 0 0 < d.verts)
    (hw : m .w 0 0 < d.verts) : bad.val m ≠ 0 ↔ d.Bad f (m .v 0 0) (m .w 0 0) := by
  unfold bad Data.Bad
  rw [val_both,val_pick,← hs _ hv,← hs _ hw,← h _ hv,← hr _ hv,← hr _ hw,← hn,← ha]
  refine and_congr Iff.rfl ?_
  by_cases e : m .near (m .v 0 0) 0 = m .verts 0 0
  · rw [ite_eq_left (show (Expr.eq (cell .near .v) (var .verts)).val m ≠ 0 from val_eq.mpr e)]
    exact ⟨fun _ => .inl e,fun _ => one_ne_zero⟩
  · rw [ite_eq_right (show ¬ (Expr.eq (cell .near .v) (var .verts)).val m ≠ 0 from
      fun k => e (val_eq.mp k)),val_both,val_pick,or_iff_right e]
    refine and_congr Iff.rfl ?_
    by_cases g : m .adj (m .v 0 0) (m .w 0 0) ≠ 0
    · rw [ite_eq_left g,ite_eq_left (show (Expr.get .adj (var .v) (var .w)).val m ≠ 0 from g),
        val_non,val_eq]
      rfl
    · rw [ite_eq_right g,
        ite_eq_right (show ¬ (Expr.get .adj (var .v) (var .w)).val m ≠ 0 from g),val_both,
        val_non,val_eq,val_eq]
      rfl

/-- A loop that fills an array. -/
lemma fill {E : Expr Name} {g : ℕ → ℕ} {n : ℕ} (ne : Name.v ≠ a) (hn : m .verts 0 0 = n)
    (h : ∀ m', Only [.v,a] m m' → m' .v 0 0 < n → E.val m' = g (m' .v 0 0)) :
    let r := ((Code.loop .v (var .verts) (.put a (var .v) (.num 0) E)).run m).1
    Only [.v,a] m r ∧ ∀ v < n, r a v 0 = g v := by
  refine loop_rule (fun i m' => Only [.v,a] m m' ∧ ∀ v < i, m' a v 0 = g v) hn
    ⟨.refl _ _,fun _ h => (Nat.not_lt_zero _ h).elim⟩ ?_
  rintro i hi m' ⟨o,s⟩
  have o' : Only [.v,a] m (write m' .v 0 0 i) := o.write (by simp) _ _ _
  have hv : write m' .v 0 0 i .v 0 0 = i := by simp [write]
  refine ⟨o'.write (by simp) _ _ _,fun u hu => ?_⟩
  change write _ a (write m' .v 0 0 i .v 0 0) 0 (E.val _) a u 0 = _
  rw [h _ o' (by rw [hv]; exact hi),hv,write_at]
  split
  · next e => rw [e.1]
  · next e =>
    rw [write_ne ne.symm]
    exact s u (by omega)

lemma sides_spec : Only [.v,.side] m (sides.run m).1 ∧
    ∀ v < (read m).verts, (sides.run m).1 .side v 0 = (read m).side (m .f 0 0) v := by
  refine fill (by decide) rfl fun m' o _ => ?_
  rw [sideOf_val,(o.mono (by decide)).read,o .f (by decide)]

lemma reps_spec (hd : read m = d) (hs : ∀ v < d.verts, m .side v 0 = d.side f v)
    (h : ∀ v < d.verts, m .near v 0 = d.near f v) : Only [.v,.rep] m (reps.run m).1 ∧
      ∀ v < d.verts, (reps.run m).1 .rep v 0 = d.rep f v := by
  subst hd
  refine fill (by decide) rfl fun m' o hv => ?_
  refine repOf_val ?_ ?_ ?_ hv
  · rw [o .verts (by decide)]; rfl
  · rw [o .side (by decide)]; exact hs _ hv
  · rw [o .near (by decide)]; exact h

lemma nears_spec (hd : read m = d) (hs : ∀ v < d.verts, m .side v 0 = d.side f v) :
    Only [.v,.w,.near] m (nears.run m).1 ∧
      ∀ v < d.verts, (nears.run m).1 .near v 0 = d.near f v := by
  have hn {m'} (o : Only [.v,.w,.near] m m') : m' .verts 0 0 = d.verts := by
    rw [o .verts (by decide),← hd]; rfl
  refine loop_rule (fun i m' => Only [.v,.w,.near] m m' ∧ ∀ v < i, m' .near v 0 = d.near f v)
    (hn (.refl _ _)) ⟨.refl _ _,fun _ h => (Nat.not_lt_zero _ h).elim⟩ ?_
  rintro i hi m' ⟨o,s⟩
  have o' : Only [.v,.w,.near] m (write m' .v 0 0 i) := o.write (by decide) _ _ _
  have hv : write m' .v 0 0 i .v 0 0 = i := by simp [write]
  have key : Only [.v,.w,.near] m _ ∧ _ = i ∧ (∀ v < i, _ = d.near f v) ∧
      _ = last (d.Crosses f i) d.verts d.verts := loop_rule (a:=.w) (x:=var .verts) (k:=d.verts)
    (p:=.put .near (var .v) (.num 0) (.pick crosses (var .w) (cell .near .v)))
    (m:=write (write m' .v 0 0 i) .near (write m' .v 0 0 i .v 0 0) 0 (write m' .v 0 0 i .verts 0 0))
    (fun j r => Only [.v,.w,.near] m r ∧ r .v 0 0 = i ∧ (∀ v < i, r .near v 0 = d.near f v) ∧
      r .near i 0 = last (d.Crosses f i) d.verts j) (hn (o'.write (by decide) _ _ _))
    ⟨o'.write (by decide) _ _ _,?_,fun v h => ?_,?_⟩ ?_
  · refine ⟨key.1,fun v h => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h|rfl
    exacts [key.2.2.1 v h,key.2.2.2]
  · rw [write_ne (by decide)]; exact hv
  · rw [hv,write_at,ite_eq_right (by omega),write_ne (by decide)]
    exact s v h
  · rw [hv,write_at,ite_eq_left ⟨rfl,rfl⟩]
    exact hn o'
  · rintro j hj r ⟨o,a,b,c⟩
    have q : Only [.v,.w,.near] m (write r .w 0 0 j) := o.write (by decide) _ _ _
    have qv : write r .w 0 0 j .v 0 0 = i := by rw [write_ne (by decide)]; exact a
    have qw : write r .w 0 0 j .w 0 0 = j := by simp [write]
    have qs : ∀ v < d.verts, write r .w 0 0 j .side v 0 = d.side f v := by
      rw [q .side (by decide)]; exact hs
    have qn : write r .w 0 0 j .near = r .near := write_ne (by decide) _ _ _
    have val : (Expr.pick crosses (var .w) (cell .near .v)).val (write r .w 0 0 j) =
        last (d.Crosses f i) d.verts (j + 1) := by
      rw [val_pick,last]
      refine ite_congr (propext ?_) (fun _ => qw) fun _ => ?_
      · rw [crosses_val (f:=f) (d:=d) (qs _ (by rw [qv]; exact hi)) (qs _ (by rw [qw]; exact hj))
          (by rw [q .adj (by decide),← hd]; rfl),qv,qw]
      · change write r .w 0 0 j .near (write r .w 0 0 j .v 0 0) 0 = _
        rw [qv,qn,c]
    refine ⟨q.write (by decide) _ _ _,?_,fun v h => ?_,?_⟩
    · rw [put_ne (by decide)]; exact qv
    · change write (write r .w 0 0 j) .near (write r .w 0 0 j .v 0 0) 0 _ .near v 0 = _
      rw [qv,write_at,ite_eq_right (by omega),qn]
      exact b v h
    · change write (write r .w 0 0 j) .near (write r .w 0 0 j .v 0 0) 0 _ .near i 0 = _
      rw [qv,write_at,ite_eq_left ⟨rfl,rfl⟩,val]

lemma checks_spec (hd : read m = d) (hs : ∀ v < d.verts, m .side v 0 = d.side f v)
    (h : ∀ v < d.verts, m .near v 0 = d.near f v) (hr : ∀ v < d.verts, m .rep v 0 = d.rep f v)
    (hp : Says (m .ok 0 0) P) : Only [.v,.w,.ok] m (checks.run m).1 ∧
      Says ((checks.run m).1 .ok 0 0) (P ∧ d.Good f) := by
  have hn {m'} (o : Only [.v,.w,.ok] m m') : m' .verts 0 0 = d.verts := by
    rw [o .verts (by decide),← hd]; rfl
  refine loop_rule (fun i m' => Only [.v,.w,.ok] m m' ∧
    Says (m' .ok 0 0) (P ∧ ∀ v < i, ∀ w < d.verts, ¬ d.Bad f v w)) (hn (.refl _ _))
    ⟨.refl _ _,hp.congr ⟨fun p => ⟨p,fun _ h => (Nat.not_lt_zero _ h).elim⟩,And.left⟩⟩ ?_
  rintro i hi m' ⟨o,s⟩
  have o' : Only [.v,.w,.ok] m (write m' .v 0 0 i) := o.write (by decide) _ _ _
  have key : Only [.v,.w,.ok] m _ ∧ _ = i ∧ Says _ (_ ∧ ∀ w < d.verts, ¬ d.Bad f i w) :=
    loop_rule (a:=.w) (x:=var .verts) (k:=d.verts)
    (p:=.put .ok (.num 0) (.num 0) (.pick bad (.num 0) (var .ok))) (m:=write m' .v 0 0 i)
    (fun j r => Only [.v,.w,.ok] m r ∧ r .v 0 0 = i ∧ Says (r .ok 0 0)
      ((P ∧ ∀ v < i, ∀ w < d.verts, ¬ d.Bad f v w) ∧ ∀ w < j, ¬ d.Bad f i w)) (hn o')
    ⟨o',by simp [write],?_⟩ ?_
  · refine ⟨key.1,key.2.2.congr ⟨fun ⟨⟨p,a⟩,b⟩ => ⟨p,fun v h => ?_⟩,
      fun ⟨p,a⟩ => ⟨⟨p,fun v h => a v (by omega)⟩,a i (by omega)⟩⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h|rfl
    exacts [a v h,b]
  · rw [write_ne (by decide)]
    exact s.congr ⟨fun p => ⟨p,fun _ h => (Nat.not_lt_zero _ h).elim⟩,And.left⟩
  · rintro j hj r ⟨o,a,b⟩
    have q : Only [.v,.w,.ok] m (write r .w 0 0 j) := o.write (by decide) _ _ _
    have qv : write r .w 0 0 j .v 0 0 = i := by rw [write_ne (by decide)]; exact a
    have qw : write r .w 0 0 j .w 0 0 = j := by simp [write]
    have qo : write r .w 0 0 j .ok = r .ok := write_ne (by decide) _ _ _
    have val : bad.val (write r .w 0 0 j) ≠ 0 ↔ d.Bad f i j := by
      have := bad_val (m:=write r .w 0 0 j) (d:=d) (f:=f) (hn q)
        (by rw [q .adj (by decide),← hd]; rfl) (by rw [q .side (by decide)]; exact hs)
        (by rw [q .near (by decide)]; exact h) (by rw [q .rep (by decide)]; exact hr)
        (by rw [qv]; exact hi) (by rw [qw]; exact hj)
      rwa [qv,qw] at this
    refine ⟨q.write (by decide) _ _ _,?_,?_⟩
    · rw [put_ne (by decide)]; exact qv
    · change Says (write (write r .w 0 0 j) .ok 0 0
        ((Expr.pick bad (.num 0) (var .ok)).val (write r .w 0 0 j)) .ok 0 0) _
      rw [write_at,ite_eq_left ⟨rfl,rfl⟩,val_pick]
      split
      · next e =>
        exact .inr ⟨rfl,fun g => g.2 j (Nat.lt_succ_self j) (val.mp e)⟩
      · next e =>
        change Says (write r .w 0 0 j .ok 0 0) _
        rw [qo]
        refine b.congr ⟨fun ⟨p,g⟩ => ⟨p,fun w h => ?_⟩,fun ⟨p,g⟩ => ⟨p,fun w h => g w (by omega)⟩⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp h with h|rfl
        exacts [g w h,fun c => e (val.mpr c)]

/-- One round of the outer loop. -/
lemma round_spec (hd : read m = d) (hp : Says (m .ok 0 0) P) :
    let r := ((Code.seq sides (.seq nears (.seq reps checks))).run m).1
    Only work m r ∧ Says (r .ok 0 0) (P ∧ d.Good (m .f 0 0)) := by
  obtain ⟨a,b⟩ := sides_spec (m:=m)
  rw [hd] at b
  have da := ((a.mono (l':=work) (by decide)).read).trans hd
  obtain ⟨c,g⟩ := nears_spec da b
  have dc := ((c.mono (l':=work) (by decide)).read).trans da
  have bc : ∀ v < d.verts, (nears.run (sides.run m).1).1 .side v 0 = d.side (m .f 0 0) v := by
    rw [c .side (by decide)]; exact b
  obtain ⟨h,i⟩ := reps_spec dc bc g
  have dh := ((h.mono (l':=work) (by decide)).read).trans dc
  obtain ⟨j,k⟩ := checks_spec (P:=P) dh (by rw [h .side (by decide)]; exact bc)
    (by rw [h .near (by decide)]; exact g) i
    (by rw [h .ok (by decide),c .ok (by decide),a .ok (by decide)]; exact hp)
  exact ⟨(((a.mono (by decide)).trans (c.mono (by decide))).trans (h.mono (by decide))).trans
    (j.mono (by decide)),k⟩

theorem joinTest_run (m : Memory Name) :
    Says ((joinTest.run m).1 .ok 0 0) (∀ f < (read m).occs, (read m).Good f) := by
  refine (loop_rule (fun i r => Only work m r ∧ Says (r .ok 0 0) (∀ f < i, (read m).Good f))
    (m:=write m .ok 0 0 1) (a:=.f) (x:=var .occs) (k:=(read m).occs)
    (p:=.seq sides (.seq nears (.seq reps checks))) ?_ ⟨(Only.refl _ _).write (by decide) _ _ _,?_⟩
    ?_).2
  · change write m .ok 0 0 1 .occs 0 0 = _
    rw [write_ne (by decide)]; rfl
  · rw [write_at,ite_eq_left ⟨rfl,rfl⟩]
    exact .inl ⟨rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  · rintro i hi r ⟨o,s⟩
    have o' : Only work m (write r .f 0 0 i) := o.write (by decide) _ _ _
    have e : write r .f 0 0 i .f 0 0 = i := by simp [write]
    obtain ⟨a,b⟩ := round_spec (m:=write r .f 0 0 i) (P:=∀ f < i, (read m).Good f) o'.read
      (by rw [write_ne (by decide)]; exact s)
    refine ⟨o'.trans a,b.congr ?_⟩
    rw [e]
    refine ⟨fun ⟨p,q⟩ f h => ?_,fun p => ⟨fun f h => p f (by omega),p i (by omega)⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h|rfl
    exacts [p f h,q]

/-- The number of steps depends only on s and n. -/
theorem joinTest_steps (m : Memory Name) : (joinTest.run m).2 =
    (read m).occs * (135 * (read m).verts ^ 2 + 110 * (read m).verts + 17) + 8 := by
  have keep {a : Name} (ha : a ∈ work) (r : Memory Name) (i j x : ℕ) (h : read r = read m) :
      read (write r a i j x) = read m := (read_write ha i j x).trans h
  have put {a : Name} (ha : a ∈ work) (i j x : Expr Name) := Takes.put (keep ha) i j x
  have loop {a : Name} {p : Code Name} {T : ℕ} (ha : a ∈ work)
      (h : Takes (fun r => read r = read m) p T) :=
    Takes.loop (keep ha) (x:=var .verts) (fun _ h => congrArg Data.verts h) h
  have one := loop (a:=.v) (by decide) (put (a:=.side) (by decide) (var .v) (.num 0) sideOf)
  have two := loop (a:=.v) (by decide) ((put (a:=.near) (by decide) (var .v) (.num 0)
    (var .verts)).seq (loop (a:=.w) (by decide) (put (a:=.near) (by decide) (var .v) (.num 0)
      (.pick crosses (var .w) (cell .near .v)))))
  have three := loop (a:=.v) (by decide) (put (a:=.rep) (by decide) (var .v) (.num 0) repOf)
  have four := loop (a:=.v) (by decide) (loop (a:=.w) (by decide) (put (a:=.ok) (by decide)
    (.num 0) (.num 0) (.pick bad (.num 0) (var .ok))))
  have all := (put (a:=.ok) (by decide) (.num 0) (.num 0) (.num 1)).seq (Takes.loop (a:=.f)
    (keep (by decide)) (x:=var .occs) (fun _ h => congrArg Data.occs h)
      (one.seq (two.seq (three.seq four))))
  refine (all m rfl).1.trans ?_
  simp only [Expr.steps,sideOf,crosses,repOf,bad,both,non,cell,var]
  ring

end Run

end PWS.LKStar.Image.Cost
