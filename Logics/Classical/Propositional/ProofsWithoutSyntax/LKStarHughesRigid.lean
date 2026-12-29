import ProofsWithoutSyntax.LKStarHughesCompose
import ProofsWithoutSyntax.LKStarHughesFew

/-!
# Small contexts by evaluation

The hypotheses of `few_result` and the table of its result are computed from the lists
of roots.
-/

noncomputable section

namespace PWS.LKStar.Hughes.Eval

open PWS.LKStar.Formula
open Perm (Addr ASeq PT)
open Image (Annals strongProof)
open Atomic (StrongAt)
open Linking

variable {G H : Ctx} {T : Tab} {A B : Formula} {Γ Δ Ω : ASeq} {b s : Bool} {p q : Path}

/-! ## Shapes of formulas -/

def bare : Formula → Bool
  | .lit _ _ => true
  | .conj A B => cond (bare A) (bare B) false
  | .disj _ _ => false

def layered : Formula → Bool
  | .lit _ _ => true
  | .conj A B => cond (bare A) (bare B) false
  | .disj A B => cond (layered A) (layered B) false

def thin (s : Bool) : Formula → Bool
  | .lit _ _ => true
  | .conj (.lit _ a) (.lit _ b) => cond (alike a s) (alike b s) false
  | .conj _ _ => false
  | .disj A B => cond (thin s A) (thin s B) false

def free : Formula → Bool
  | .lit _ _ => true
  | .conj _ _ => false
  | .disj A B => cond (free A) (free B) false

lemma both_of {a b : Bool} (h : cond a b false = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> simp_all

lemma bare_spec : ∀ {A : Formula}, bare A = true → Bare A
  | .lit _ _, _ => trivial
  | .conj _ _, h => ⟨bare_spec (both_of h).1,bare_spec (both_of h).2⟩
  | .disj _ _, h => (Bool.false_ne_true h).elim

lemma layered_spec : ∀ {A : Formula}, layered A = true → Layered A
  | .lit _ _, _ => trivial
  | .conj _ _, h => ⟨bare_spec (both_of h).1,bare_spec (both_of h).2⟩
  | .disj _ _, h => ⟨layered_spec (both_of h).1,layered_spec (both_of h).2⟩

lemma thin_spec : ∀ {A : Formula}, thin s A = true → Thin s A
  | .lit _ _, _ => trivial
  | .conj (.lit _ _) (.lit _ _), h => ⟨alike_iff.mp (both_of h).1,alike_iff.mp (both_of h).2⟩
  | .conj (.lit _ _) (.conj _ _), h => (Bool.false_ne_true h).elim
  | .conj (.lit _ _) (.disj _ _), h => (Bool.false_ne_true h).elim
  | .conj (.conj _ _) _, h => (Bool.false_ne_true h).elim
  | .conj (.disj _ _) _, h => (Bool.false_ne_true h).elim
  | .disj _ _, h => ⟨thin_spec (both_of h).1,thin_spec (both_of h).2⟩

lemma free_spec : ∀ {A : Formula}, free A = true → Free A
  | .lit _ _, _ => trivial
  | .conj _ _, h => (Bool.false_ne_true h).elim
  | .disj _ _, h => ⟨free_spec (both_of h).1,free_spec (both_of h).2⟩

/-- Every formula of the list satisfies f. -/
def shaped (f : Formula → Bool) (G : Ctx) : Bool := every (fun r => f r.2) G

lemma find_some {c : ℕ} (h : find c G = some A) : (c,A) ∈ G := by
  induction G with
  | nil => cases h
  | cons r G ih =>
    rw [find_cons] at h
    split_ifs at h with e
    · obtain rfl := Option.some.inj h
      subst e; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h)

lemma shaped_spec {f : Formula → Bool} (h : shaped f G = true) (z : Addr) (B : Formula)
    (k : seqOf G z = some B) : f B = true := by
  unfold shaped at h
  rw [every_eq] at h
  exact h _ (find_some k)

/-! ## Leaves -/

/-- The leaves with their signs. -/
def signs : Formula → List (Path × Bool)
  | .lit _ s => [([],s)]
  | .conj A B | .disj A B => app (each (fun r => (false :: r.1,r.2)) (signs A))
      (each (fun r => (true :: r.1,r.2)) (signs B))

lemma mem_signs : (p,b) ∈ signs A ↔ ∃ n, Spot A p (tint b n) := by
  induction A generalizing p with
  | lit x s =>
    refine List.mem_singleton.trans ⟨fun h => ?_,fun ⟨n,h⟩ => ?_⟩
    · cases h; exact ⟨x,rfl⟩
    · cases p with
      | nil => rw [tint_inj (h : tint b n = tint s x)]
      | cons => exact h.elim
  | conj A B i j | disj A B i j =>
    change (p,b) ∈ app _ _ ↔ _
    rw [app_eq,each_eq,each_eq,List.mem_append,List.mem_map,List.mem_map]
    constructor
    · rintro (⟨⟨r,c⟩,m,e⟩|⟨⟨r,c⟩,m,e⟩) <;> cases e
      · exact i.mp m
      · exact j.mp m
    · rintro ⟨n,h⟩
      rcases p with _|⟨_|_,p⟩
      · exact h.elim
      · exact .inl ⟨(p,b),i.mpr ⟨n,h⟩,rfl⟩
      · exact .inr ⟨(p,b),j.mpr ⟨n,h⟩,rfl⟩

lemma spot_tint {a : Atom ℕ} (h : Spot A p a) : ∃ b n, a = tint b n := by
  induction A generalizing p with
  | lit x s =>
    cases p with
    | nil => exact ⟨s,x,h⟩
    | cons => exact h.elim
  | conj A B i j | disj A B i j =>
    rcases p with _|⟨_|_,p⟩
    · exact h.elim
    · exact i h
    · exact j h

/-- A root and a path. -/
abbrev Place := ℕ × Path

def Place.loc (a : Place) : Loc := (dec a.1,a.2)

def End.place (e : End) : Place := (e.root,e.path)

def equal (a b : Place) : Bool := cond (Nat.beq a.1 b.1) (same a.2 b.2) false

lemma equal_iff {a b : Place} : equal a b = true ↔ a.loc = b.loc := by
  obtain ⟨c,p⟩ := a
  obtain ⟨d,q⟩ := b
  change cond (Nat.beq c d) (same p q) false = true ↔ (dec c,p) = (dec d,q)
  rw [Prod.mk.injEq,dec_inj]
  by_cases h : c = d
  · rw [beq_iff.mpr h,Bool.cond_true,same_iff]; simp [h]
  · rw [beq_false.mpr h]; simp [h]

/-- All leaves of the context with their signs. -/
def places (G : Ctx) : List (Place × Bool) :=
  spread G fun r => each (fun q => ((r.1,q.1),q.2)) (signs r.2)

/-- No root occurs twice with different formulas. -/
def proper (G : Ctx) : Bool :=
  every (fun r => Option.rec false (fun A => eqv A r.2) (find r.1 G)) G

lemma proper_spec (h : proper G = true) {r : ℕ × Formula} (m : r ∈ G) : find r.1 G = some r.2 := by
  unfold proper at h
  rw [every_eq] at h
  have := h r m
  cases e : find r.1 G with
  | none => rw [e] at this; cases this
  | some A => rw [e] at this; rw [eqv_iff.mp this]

lemma mem_places (h : proper G = true) {a : Place} :
    (a,b) ∈ places G ↔ ∃ n, Leaf (seqOf G) a.loc (tint b n) := by
  obtain ⟨c,p⟩ := a
  unfold places
  rw [spread_eq,List.mem_flatMap]
  constructor
  · rintro ⟨r,m,k⟩
    rw [each_eq] at k
    obtain ⟨⟨q,d⟩,k',e⟩ := List.mem_map.mp k
    cases e
    obtain ⟨n,l⟩ := mem_signs.mp k'
    exact ⟨n,r.2,seqOf_dec.trans (proper_spec h m),l⟩
  · rintro ⟨n,A,k,l⟩
    have k : find c G = some A := seqOf_dec.symm.trans k
    refine ⟨(c,A),find_some k,?_⟩
    rw [each_eq]
    exact List.mem_map.mpr ⟨(p,b),mem_signs.mpr ⟨n,l⟩,rfl⟩

lemma leaf_place (h : proper G = true) {l : Loc} {a : Atom ℕ} (k : Leaf (seqOf G) l a) :
    ∃ c : Place, ∃ b, c.loc = l ∧ (c,b) ∈ places G := by
  obtain ⟨z,p⟩ := l
  obtain ⟨A,e,s⟩ := k
  obtain ⟨b,n,rfl⟩ := spot_tint s
  have q : Place.loc (code z,p) = (z,p) := Prod.ext (dec_code z) rfl
  exact ⟨(code z,p),b,q,(mem_places h).mpr ⟨n,by rw [q]; exact ⟨A,e,s⟩⟩⟩

/-- Every leaf of the context is used in the table. -/
def used (G : Ctx) (T : Tab) : Bool :=
  every (fun q => someOf (fun x => equal x.2.place q.1) (seats T)) (places G)

lemma used_spec (g : proper G = true) (h : used G T = true) {X : Annals (seqOf G)}
    (s : (ofAnnals X).Shows T.table) : AllHit X := by
  intro l a k
  obtain ⟨c,b,rfl,m⟩ := leaf_place g k
  unfold used at h
  rw [every_eq] at h
  have := h _ m
  rw [someOf_eq] at this
  obtain ⟨x,n,e⟩ := this
  obtain ⟨u,rfl⟩ := mem_seats.mp n
  obtain ⟨f,_,loc⟩ := s
  exact ⟨(f u.1,u.2),(loc u).trans (equal_iff.mp e)⟩

/-! ## Rigid tables -/

/-- The two leaves cross. -/
def crossing (G : Ctx) (a b : Place) : Bool :=
  cond (Nat.beq a.1 b.1) (cross (look G a.1) a.2 b.2) false

lemma look_find {c : ℕ} (h : find c G = some A) : look G c = A := by
  induction G with
  | nil => cases h
  | cons r G ih =>
    rw [find_cons] at h
    change cond (Nat.beq r.1 c) r.2 (look G c) = A
    split_ifs at h with e
    · rw [beq_iff.mpr e]; exact Option.some.inj h
    · rw [beq_false.mpr e]; exact ih h

lemma crossing_iff {a b : Place} {x y : Atom ℕ} (ha : Leaf (seqOf G) a.loc x)
    (hb : Leaf (seqOf G) b.loc y) : (raw (seqOf G)).Adj a.loc b.loc ↔ crossing G a b = true := by
  obtain ⟨c,p⟩ := a
  obtain ⟨d,q⟩ := b
  obtain ⟨A,ha,sa⟩ := ha
  obtain ⟨B,hb,sb⟩ := hb
  rw [raw_at ha]
  have fa : find c G = some A := seqOf_dec.symm.trans ha
  have fb : find d G = some B := seqOf_dec.symm.trans hb
  change dec c = dec d ∧ Cross A p q ↔ cond (Nat.beq c d) (cross (look G c) p q) false = true
  rw [dec_inj]
  by_cases h : c = d
  · subst h
    obtain rfl := Option.some.inj (fa.symm.trans fb)
    rw [beq_iff.mpr rfl,look_find fa,cross_eq,Bool.cond_true,meet_iff (A:=A) (p:=p) (q:=q) ⟨x,sa⟩ ⟨y,sb⟩]
    simp
  · rw [beq_false.mpr h]; simp [h]

/-- One link from every leaf of sign s to the leaf m. -/
def sparse (G : Ctx) (s : Bool) (m : Place) : Tab :=
  (fun L : List (Place × Place) => each (fun d => (⟨d.1.1,d.1.2,mask (crossing G d.1) L⟩,
    ⟨d.2.1,d.2.2,mask (crossing G d.2) L⟩)) L)
    (each (fun q => cond s (m,q.1) (q.1,m)) (sift (fun q => alike q.2 s) (places G)))

/-- The sign of an end. -/
def odd (n : ℕ) : Bool := bit n 0

lemma odd_pos (k : ℕ) (b : Bool) : odd (pos k b) = b := by
  unfold odd
  rw [bit_eq,Nat.testBit_zero]
  cases b
  · change decide (2 * k % 2 = 1) = false; simp
  · change decide ((2 * k + 1) % 2 = 1) = true; simp

lemma alike_self (b : Bool) : alike b b = true := alike_iff.mpr rfl

lemma alike_not (b : Bool) : alike (!b) b = false := by cases b <;> rfl

/-- The end x lies at a leaf of sign s, and no other end of sign s lies there. -/
def ownLeaf (G : Ctx) (s : Bool) (x : ℕ × End) : Bool :=
  someOf (fun q => cond (equal x.2.place q.1) (alike q.2 s) false) (places G)

def alone (s : Bool) (T : Tab) (x : ℕ × End) : Bool :=
  every (fun y => cond (alike (odd y.1) s) (cond (equal x.2.place y.2.place)
    (Nat.beq x.1 y.1) true) true) (seats T)

def endOk (G : Ctx) (s : Bool) (m : Place) (T : Tab) (x : ℕ × End) : Bool :=
  cond (alike (odd x.1) s) (cond (ownLeaf G s x) (alone s T x) false) (equal x.2.place m)

/-- Every leaf of sign s has an end, and m is the only leaf of the other sign. -/
def reached (s : Bool) (T : Tab) (a : Place) : Bool :=
  someOf (fun x => cond (alike (odd x.1) s) (equal x.2.place a) false) (seats T)

def leafOk (s : Bool) (m : Place) (T : Tab) (q : Place × Bool) : Bool :=
  cond (alike q.2 s) (reached s T q.1) (equal q.1 m)

/-- The ends x and y are adjacent iff their leaves cross, and only y can be used to lift
from x away from y. -/
def forced (G : Ctx) (x y : ℕ × End) : Bool :=
  every (fun q => cond (crossing G x.2.place q.1) (cond (crossing G q.1 y.2.place) true
    (equal q.1 y.2.place)) true) (places G)

def pairOk (G : Ctx) (s : Bool) (x y : ℕ × End) : Bool :=
  cond (crossing G x.2.place y.2.place)
    (cond (bit x.2.near y.1) (cond (alike (odd y.1) s) (forced G x y) false) false)
    (cond (bit x.2.near y.1) false true)

def ends_ (G : Ctx) (s : Bool) (m : Place) (T : Tab) : Bool := every (endOk G s m T) (seats T)
def leaves_ (G : Ctx) (s : Bool) (m : Place) (T : Tab) : Bool := every (leafOk s m T) (places G)
def base_ (G : Ctx) (m : Place) : Bool := someOf (fun q => equal q.1 m) (places G)
def pairs_ (G : Ctx) (s : Bool) (T : Tab) : Bool :=
  every (fun x => every (pairOk G s x) (seats T)) (seats T)

/-- `Rigid` for the kernel. -/
def rigid (G : Ctx) (s : Bool) (m : Place) (T : Tab) : Bool :=
  cond (cond (ends_ G s m T) (leaves_ G s m T) false)
    (cond (base_ G m) (pairs_ G s T) false) false

/-- An end with its place in the list. -/
def seat (T : Tab) (u : Token (Fin T.length)) : ℕ × End := (pos u.1 u.2,pick T[u.1] u.2)

lemma seat_mem (u : Token (Fin T.length)) : seat T u ∈ seats T := mem_seats.mpr ⟨u,rfl⟩

lemma seat_odd (u : Token (Fin T.length)) : odd (seat T u).1 = u.2 := odd_pos _ _

lemma seat_loc (u : Token (Fin T.length)) : (seat T u).2.place.loc = T.table.loc u := rfl

lemma ends_low {m : Place} (h : ends_ G s m T = true) (k : Fin T.length) :
    ownLeaf G s (seat T (k,s)) = true ∧ alone s T (seat T (k,s)) = true := by
  have := (every_eq _ _).mp h _ (seat_mem (k,s))
  unfold endOk at this
  rw [seat_odd,alike_self] at this
  exact both_of this

lemma ends_high {m : Place} (h : ends_ G s m T = true) (k : Fin T.length) :
    T.table.loc (k,!s) = m.loc := by
  have := (every_eq _ _).mp h _ (seat_mem (k,!s))
  unfold endOk at this
  rw [seat_odd,alike_not] at this
  exact equal_iff.mp this

lemma ownLeaf_spec (g : proper G = true) {x : ℕ × End} (h : ownLeaf G s x = true) :
    ∃ n, Leaf (seqOf G) x.2.place.loc (tint s n) := by
  obtain ⟨⟨q,t⟩,i,e⟩ := (someOf_eq _ _).mp h
  obtain ⟨n,l⟩ := (mem_places g).mp i
  have f : t = s := alike_iff.mp (both_of e).2
  exact ⟨n,by rw [equal_iff.mp (both_of e).1,← f]; exact l⟩

lemma alone_spec {k k' : Fin T.length} (h : alone s T (seat T (k,s)) = true)
    (e : T.table.loc (k,s) = T.table.loc (k',s)) : k = k' := by
  have := (every_eq _ _).mp h _ (seat_mem (k',s))
  rw [seat_odd,alike_self] at this
  have q : equal (seat T (k,s)).2.place (seat T (k',s)).2.place = true := equal_iff.mpr e
  rw [q] at this
  exact Fin.ext (pos_inj (beq_iff.mp this)).1

lemma reached_spec {a : Place} (h : reached s T a = true) : ∃ k, T.table.loc (k,s) = a.loc := by
  obtain ⟨x,i,e⟩ := (someOf_eq _ _).mp h
  obtain ⟨⟨k,t⟩,rfl⟩ := mem_seats.mp i
  obtain ⟨e,f⟩ := both_of e
  have e : odd (pos k t) = s := alike_iff.mp e
  rw [odd_pos] at e
  subst e
  exact ⟨k,equal_iff.mp f⟩

lemma forced_spec (g : proper G = true) {x y : ℕ × End} (h : forced G x y = true) {a b : Atom ℕ}
    (hx : Leaf (seqOf G) x.2.place.loc a) (hy : Leaf (seqOf G) y.2.place.loc b) {l : Loc}
    (i : (raw (seqOf G)).Adj x.2.place.loc l) (j : ¬ (raw (seqOf G)).Adj l y.2.place.loc) :
    l = y.2.place.loc := by
  obtain ⟨_,z,hz⟩ := raw_leaf i
  obtain ⟨q,t,rfl,n⟩ := leaf_place g hz
  have := (every_eq _ _).mp h _ n
  have c : crossing G x.2.place q = true := (crossing_iff hx hz).mp i
  have d : crossing G q y.2.place = false :=
    Bool.eq_false_iff.mpr fun k => j ((crossing_iff hz hy).mpr k)
  change cond (crossing G x.2.place q) (cond (crossing G q y.2.place) true
    (equal q y.2.place)) true = true at this
  rw [c,d] at this
  exact equal_iff.mp this

theorem rigid_spec {m : Place} (g : proper G = true) (h : rigid G s m T = true) :
    Rigid (seqOf G) T.table s m.loc := by
  obtain ⟨h₁,h₂⟩ := both_of h
  obtain ⟨a,b⟩ := both_of h₁
  obtain ⟨c,d⟩ := both_of h₂
  have leaf (k : Fin T.length) : ∃ n, Leaf (seqOf G) (T.table.loc (k,s)) (tint s n) :=
    ownLeaf_spec g (ends_low a k).1
  have base : ∃ x, Leaf (seqOf G) m.loc x := by
    obtain ⟨⟨q,t⟩,i,e⟩ := (someOf_eq _ _).mp c
    obtain ⟨n,l⟩ := (mem_places g).mp i
    exact ⟨_,equal_iff.mp e ▸ l⟩
  have any (u : Token (Fin T.length)) : ∃ x, Leaf (seqOf G) (seat T u).2.place.loc x := by
    obtain ⟨k,t⟩ := u
    by_cases e : t = s
    · subst e; obtain ⟨n,l⟩ := leaf k; exact ⟨_,l⟩
    · obtain rfl : t = !s := by cases t <;> cases s <;> simp_all
      obtain ⟨x,l⟩ := base
      exact ⟨x,by rw [seat_loc,ends_high a]; exact l⟩
  have cr (u v : Token (Fin T.length)) : (raw (seqOf G)).Adj (T.table.loc u) (T.table.loc v) ↔
      crossing G (seat T u).2.place (seat T v).2.place = true := by
    obtain ⟨x,hx⟩ := any u
    obtain ⟨y,hy⟩ := any v
    exact crossing_iff hx hy
  have pair (u v : Token (Fin T.length)) : pairOk G s (seat T u) (seat T v) = true :=
    (every_eq _ _).mp ((every_eq _ _).mp d _ (seat_mem u)) _ (seat_mem v)
  have lookup (l : Loc) : Place.loc (code l.1,l.2) = l := Prod.ext (dec_code l.1) rfl
  refine ⟨fun k k' e => alone_spec (ends_low a k).2 e,leaf,fun l n k => ?_,fun l n k => ?_,
    ends_high a,fun u v => ?_,fun u v e => ?_⟩
  · have := (every_eq _ _).mp b _ ((mem_places g).mpr ⟨n,by rw [lookup l]; exact k⟩)
    unfold leafOk at this
    rw [alike_self] at this
    obtain ⟨k,e⟩ := reached_spec this
    exact ⟨k,e.trans (lookup l)⟩
  · have := (every_eq _ _).mp b _ ((mem_places g).mpr ⟨n,by rw [lookup l]; exact k⟩)
    unfold leafOk at this
    rw [alike_not] at this
    exact (lookup l).symm.trans (equal_iff.mp this)
  · rw [cr]
    have := pair u v
    unfold pairOk at this
    change bit (seat T u).2.near (seat T v).1 = true ↔ _
    revert this
    cases crossing G (seat T u).2.place (seat T v).2.place <;>
      cases bit (seat T u).2.near (seat T v).1 <;> simp
  · have t := pair u v
    unfold pairOk at t
    rw [(cr u v).mp e] at t
    obtain ⟨_,t⟩ := both_of t
    obtain ⟨t,w⟩ := both_of t
    rw [seat_odd] at t
    obtain ⟨x,hx⟩ := any u
    obtain ⟨y,hy⟩ := any v
    exact ⟨alike_iff.mp t,fun l i j => forced_spec g w hx hy i j⟩

/-! ## Results of G8b -/

/-- The conditions for a rigid result. -/
def scarce (G H K : Ctx) (U V : Tab) (s : Bool) (m : Place) : Bool :=
  cond (cond (proper G) (cond (proper H) (proper K) false) false)
    (cond (cond (used G U) (used H V) false)
      (cond (cond (shaped layered G) (shaped layered H) false)
        (cond (rigid K s m (sparse K s m))
          (cond (cond (shaped free K) (Nat.beq (size (sparse K s m)) 1) false) true
            (cond (shaped (thin s) K) (Nat.beq (size (sparse K s m)) 2) false)) false) false) false)
    false

/-- The computed table is the table of every result of G8b. -/
theorem scarce_result {K : Ctx} {U V : Tab} {i j : Addr} {m : Place}
    (f : Compound.Frame (seqOf G) (seqOf H) (seqOf K) i j A)
    (tx : Perm.Incomp (seqOf G)) (ty : Perm.Incomp (seqOf H)) {P : Annals (seqOf G)}
    {Q : Annals (seqOf H)} {Z : Annals (seqOf K)} (px : StrongAt P 0) (py : StrongAt Q 0)
    (p : (ofAnnals P).Shows U.table) (q : (ofAnnals Q).Shows V.table)
    (h : scarce G H K U V s m = true) (r : Compound.Large Compound.graphs i j P Q Z) :
    (ofAnnals Z).Shows (sparse K s m).table := by
  obtain ⟨a,h⟩ := both_of h
  obtain ⟨g,a⟩ := both_of a
  obtain ⟨g',k⟩ := both_of a
  obtain ⟨a,h⟩ := both_of h
  obtain ⟨u,v⟩ := both_of a
  obtain ⟨a,h⟩ := both_of h
  obtain ⟨c,d⟩ := both_of a
  obtain ⟨w,h⟩ := both_of h
  obtain ⟨hit,two,one⟩ := few_result f tx ty px py (used_spec g u p) (used_spec g' v q)
    (fun z B e => layered_spec (shaped_spec c z B e))
    (fun z B e => layered_spec (shaped_spec d z B e)) r
  refine (rigid_spec k w).shows (ofAnnals_lifts Z) ?_ hit
  rw [Fintype.card_fin,← size_eq]
  cases e : cond (shaped free K) (Nat.beq (size (sparse K s m)) 1) false with
  | true =>
    obtain ⟨a,b⟩ := both_of e
    rw [beq_iff.mp b]
    exact one fun z B e => free_spec (shaped_spec a z B e)
  | false =>
    rw [e] at h
    obtain ⟨a,b⟩ := both_of h
    rw [beq_iff.mp b]
    exact two ⟨s,fun z B e => thin_spec (shaped_spec a z B e)⟩

end PWS.LKStar.Hughes.Eval
