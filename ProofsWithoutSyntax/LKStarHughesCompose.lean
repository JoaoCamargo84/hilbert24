import ProofsWithoutSyntax.LKStarHughesCheck

/-!
# Composition by evaluation

For single copies of the cut formula, the result of G8b is computed by following the links
through the cut. Whether a port is a single copy is decided on the table.
-/

noncomputable section

namespace PWS.LKStar.Hughes.Eval

open PWS.LKStar.Formula
open Perm (Addr ASeq PT)
open Image (Annals strongProof)
open Linking

variable {T U V : Tab} {c i j n : ℕ} {e d : End} {p q : Path} {A : Formula} {Γ Δ Θ Ω : ASeq}

/-! ## Following a link -/

/-- Equality of paths. -/
def same : Path → Path → Bool :=
  List.rec (fun q => List.casesOn q true fun _ _ => false)
    fun a _ r q => List.casesOn q false fun b q => cond (alike a b) (r q) false

lemma same_iff : same p q = true ↔ p = q := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => exact iff_of_true rfl rfl
    | cons => exact ⟨fun h => (Bool.false_ne_true h).elim,fun h => nomatch h⟩
  | cons a p ih =>
    cases q with
    | nil => exact ⟨fun h => (Bool.false_ne_true h).elim,fun h => nomatch h⟩
    | cons b q =>
      change cond (alike a b) (same p q) false = true ↔ _
      rw [List.cons.injEq,← ih]
      by_cases e : a = b
      · rw [alike_iff.mpr e]; simp [e]
      · rw [Bool.eq_false_iff.mpr fun h => e (alike_iff.mp h)]; simp [e]

/-- The ends e and d meet at a leaf of the cut c. -/
def touch (c : ℕ) (e d : End) : Bool :=
  cond (Nat.beq e.root c) (cond (Nat.beq d.root c)
    (List.casesOn e.path false fun a p => List.casesOn d.path false fun b q =>
      cond (alike a b) false (same p q)) false) false

lemma touch_spec (h : touch c e d = true) :
    ∃ b p, e.loc = (dec c,b :: p) ∧ d.loc = (dec c,(!b) :: p) := by
  obtain ⟨r,p,m⟩ := e
  obtain ⟨s,q,n⟩ := d
  change cond (Nat.beq r c) (cond (Nat.beq s c) _ false) false = true at h
  by_cases a : r = c
  · by_cases b : s = c
    · subst a b
      rw [beq_iff.mpr rfl] at h
      cases p with
      | nil => cases h
      | cons x p =>
        cases q with
        | nil => cases h
        | cons y q =>
          change cond (alike x y) false (same p q) = true at h
          cases l : alike x y <;> rw [l] at h
          · obtain rfl := same_iff.mp h
            refine ⟨x,p,rfl,?_⟩
            have : x ≠ y := fun e => by rw [alike_iff.mpr e] at l; cases l
            exact Prod.ext rfl (congrArg (· :: p) (by cases x <;> cases y <;> simp_all))
          · cases h
    · rw [beq_false.mpr b] at h
      cases k : Nat.beq r c <;> rw [k] at h <;> exact (Bool.false_ne_true h).elim
  · rw [beq_false.mpr a] at h; exact (Bool.false_ne_true h).elim

/-- A numbered link. -/
abbrev Row := ℕ × End × End

def row (T : Tab) (k : Fin T.length) : Row := (k.val,T[k])

/-- Follow the link r through the cut c for at most n steps. -/
def follow (c : ℕ) (L : List Row) (n : ℕ) : Row → Row :=
  Nat.rec (fun r => r) (fun _ f r => cond (Nat.beq r.2.2.root c)
    (List.rec r (fun s _ k => cond (touch c r.2.2 s.2.1) (f s) k) L) r) n

lemma follow_spec (k : Fin T.length) (n : ℕ) : ∃ l, follow c (rows T 0) n (row T k) = row T l ∧
    Relation.ReflTransGen (fun k l => True ∧ True ∧ T.table.Next (dec c) k l) k l := by
  induction n generalizing k with
  | zero => exact ⟨k,rfl,.refl⟩
  | succ n ih =>
    change ∃ l, cond (Nat.beq (row T k).2.2.root c) (List.rec (row T k) (fun s _ r =>
      cond (touch c (row T k).2.2 s.2.1) (follow c (rows T 0) n s) r) (rows T 0)) (row T k) = _ ∧ _
    cases Nat.beq (row T k).2.2.root c with
    | false => exact ⟨k,rfl,.refl⟩
    | true =>
      have key (M : List Row) (sub : ∀ s ∈ M, ∃ l, s = row T l) :
          ∃ l, (List.rec (row T k) (fun s _ r => cond (touch c (row T k).2.2 s.2.1)
            (follow c (rows T 0) n s) r) M : Row) = row T l ∧
          Relation.ReflTransGen (fun k l => True ∧ True ∧ T.table.Next (dec c) k l) k l := by
        induction M with
        | nil => exact ⟨k,rfl,.refl⟩
        | cons s M jh =>
          obtain ⟨m,rfl⟩ := sub s (List.mem_cons_self ..)
          change ∃ l, cond (touch c (row T k).2.2 (row T m).2.1) _ _ = _ ∧ _
          cases t : touch c (row T k).2.2 (row T m).2.1 with
          | true =>
            obtain ⟨l,e,r⟩ := ih m
            obtain ⟨b,p,u,v⟩ := touch_spec t
            exact ⟨l,e,.head ⟨trivial,trivial,b,p,u,v⟩ r⟩
          | false => exact jh fun s m => sub s (List.mem_cons_of_mem _ m)
      refine key _ fun s m => ?_
      rw [rows_eq] at m
      obtain ⟨l,_,rfl⟩ := List.mem_map.mp m
      exact ⟨l,rfl⟩

/-! ## The composed table -/

/-- The links whose false end is not at the cut c. -/
def outside (c : ℕ) (T : Tab) : List Row :=
  sift (fun r => cond (Nat.beq r.2.1.root c) false true) (rows T 0)

/-- The table without the cut c. -/
def travel (c : ℕ) (T : Tab) : Tab :=
  assemble (each (fun r => both fun b => desc 0 0 (cond b (follow c (rows T 0) (size T) r) r) b)
    (outside c T))

/-- No link is lost at the cut. -/
def through (c : ℕ) (T : Tab) : Bool :=
  every (fun r => cond (Nat.beq (follow c (rows T 0) (size T) r).2.2.root c) false true)
    (outside c T)

lemma outside_eq : outside c T = ((List.finRange T.length).filter fun k =>
    cond (Nat.beq (row T k).2.1.root c) false true).map (row T) := by
  unfold outside
  rw [sift_eq,rows_eq,List.filter_map]; rfl

/-- The links in P as a list. -/
lemma same_subtype {κ : Type} {W : Table κ} {P : κ → Prop} {l : List κ} (nd : l.Nodup)
    (mem : ∀ k, k ∈ l ↔ P k) : Same (W.pick (Subtype.val : {k // P k} → κ)) (select W l) := by
  let g (k : Fin l.length) : {k // P k} := ⟨l[k],(mem _).mp (List.getElem_mem _)⟩
  refine Same.symm ⟨Equiv.ofBijective g ⟨fun a b e => ?_,fun ⟨q,h⟩ => ?_⟩,
    fun _ _ => rfl,fun _ => rfl⟩
  · exact select_injective nd (congrArg Subtype.val e)
  · obtain ⟨k,e⟩ := List.mem_iff_get.mp ((mem q).mpr h)
    exact ⟨k,Subtype.ext e⟩

theorem Joined_travel {E : Linking Θ} {Z : Linking Ω} {ν : E.ι → ℕ} {g : Token E.ι → Token Z.ι}
    (J : Joined E (dec c) Z ν g) (off : ∀ z, z ≠ dec c → Θ z = Ω z) (h : E.Shows T.table)
    (t : through c T = true) : Z.Shows (travel c T).table := by
  choose f hf using fun k : Fin T.length => follow_spec (T:=T) (c:=c) k (size T)
  let l := (List.finRange T.length).filter fun k => cond (Nat.beq (row T k).2.1.root c) false true
  have mem (k : Fin T.length) : k ∈ l ↔ True ∧ (T.table.loc (k,false)).1 ≠ dec c := by
    refine (List.mem_filter.trans (and_iff_right (List.mem_finRange k))).trans ?_
    rw [true_and]
    change _ ↔ ¬ (row T k).2.1.loc.1 = dec c
    rw [root_iff,← ne_eq,← beq_false]
    cases Nat.beq (row T k).2.1.root c <;> simp
  have ok (k : Fin T.length) (_ : True) (n : (T.table.loc (k,false)).1 ≠ dec c) : True ∧
      (T.table.loc (f k,true)).1 ≠ dec c ∧ Relation.ReflTransGen
        (fun k l => True ∧ True ∧ T.table.Next (dec c) k l) k (f k) := by
    refine ⟨trivial,?_,(hf k).2⟩
    unfold through at t
    rw [every_eq,outside_eq] at t
    have := t _ (List.mem_map.mpr ⟨k,(mem k).mpr ⟨trivial,n⟩,rfl⟩)
    rw [(hf k).1] at this
    change ¬ (row T (f k)).2.2.loc.1 = dec c
    rw [root_iff,← ne_eq,← beq_false]
    cases e : Nat.beq (row T (f k)).2.2.root c
    · rfl
    · rw [e] at this; cases this
  have z : Z.Shows ((T.table.thread f).pick Subtype.val) := J.shows off h.all f ok
  have s := z.like (same_subtype ((List.nodup_finRange _).filter _) mem)
  let D (k : Fin T.length) : Desc × Desc :=
    both fun b => desc 0 0 (cond b (row T (f k)) (row T k)) b
  have w : travel c T = assemble (l.map D) := by
    unfold travel
    rw [each_eq,outside_eq,List.map_map]
    refine congrArg assemble (List.map_congr_left fun k _ => ?_)
    change (both fun b => desc 0 0 (cond b (follow c (rows T 0) (size T) (row T k)) (row T k)) b) = _
    rw [(hf k).1]
  rw [w]
  refine s.like (same_assemble (fun k _ b => ?_) fun k _ m _ a b => ?_)
  · have : pick (D k) b = desc 0 0 (cond b (row T (f k)) (row T k)) b := pick_both _ b
    rw [this]; cases b <;> rfl
  · have (k : Fin T.length) (b : Bool) : pick (D k) b =
        desc 0 0 (cond b (row T (f k)) (row T k)) b := pick_both _ b
    rw [this,this]; cases a <;> cases b <;> rfl

/-! ## Single copies -/

/-- All ends with their places. -/
def seats (T : Tab) : List (ℕ × End) :=
  spread (rows T 0) fun r => [(pos r.1 false,r.2.1),(pos r.1 true,r.2.2)]

lemma mem_seats {x : ℕ × End} : x ∈ seats T ↔
    ∃ u : Token (Fin T.length), x = (pos u.1 u.2,pick T[u.1] u.2) := by
  unfold seats
  rw [spread_eq,rows_eq,List.mem_flatMap]
  constructor
  · rintro ⟨r,m,h⟩
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp m
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨(k,false),rfl⟩
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨(k,true),rfl⟩
  · rintro ⟨⟨k,b⟩,rfl⟩
    refine ⟨_,List.mem_map.mpr ⟨k,List.mem_finRange k,rfl⟩,?_⟩
    cases b
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_singleton_self _)

/-- Each leaf of A at c has exactly one end, and ends at crossing leaves are adjacent. -/
def lone (c : ℕ) (A : Formula) (T : Tab) : Bool :=
  cond (every (fun p => someOf (fun x => cond (Nat.beq x.2.root c) (same x.2.path p) false)
      (seats T)) (leaves A))
    (every (fun x => cond (Nat.beq x.2.root c) (every (fun y => cond (Nat.beq y.2.root c)
      (cond (same x.2.path y.2.path) (Nat.beq x.1 y.1)
        (cond (cross A x.2.path y.2.path) (bit x.2.near y.1) true)) true) (seats T)) true)
      (seats T)) false

lemma pos_inj {k l : ℕ} {a b : Bool} (h : pos k a = pos l b) : k = l ∧ a = b := by
  cases a <;> cases b <;> simp only [pos,Bool.cond_true,Bool.cond_false] at h
  · exact ⟨by change 2 * k = 2 * l at h; omega,rfl⟩
  · change 2 * k = Nat.succ (2 * l) at h; omega
  · change Nat.succ (2 * k) = 2 * l at h; omega
  · exact ⟨by change Nat.succ (2 * k) = Nat.succ (2 * l) at h; omega,rfl⟩

theorem lone_spec {X : Linking Γ} (h : X.Shows T.table) (l : lone c A T = true) :
    X.Lone (dec c) A := by
  obtain ⟨e,adj,loc⟩ := h
  have back (u : Token X.ι) : ∃ v : Token (Fin T.length), (e v.1,v.2) = u :=
    ⟨(e.symm u.1,u.2),Prod.ext (e.apply_symm_apply _) rfl⟩
  have split : every (fun p => someOf (fun x => cond (Nat.beq x.2.root c) (same x.2.path p) false)
      (seats T)) (leaves A) = true ∧ every (fun x => cond (Nat.beq x.2.root c)
      (every (fun y => cond (Nat.beq y.2.root c) (cond (same x.2.path y.2.path) (Nat.beq x.1 y.1)
        (cond (cross A x.2.path y.2.path) (bit x.2.near y.1) true)) true) (seats T)) true)
      (seats T) = true := by
    unfold lone at l
    revert l
    cases every (fun p => someOf (fun x => cond (Nat.beq x.2.root c) (same x.2.path p) false)
      (seats T)) (leaves A)
    · exact fun l => (Bool.false_ne_true l).elim
    · exact fun l => ⟨rfl,l⟩
  obtain ⟨all,two⟩ := split
  rw [every_eq] at all two
  have pair {u v : Token (Fin T.length)} {p q : Path} (hu : T.table.loc u = (dec c,p))
      (hv : T.table.loc v = (dec c,q)) : cond (same p q) (Nat.beq (pos u.1 u.2) (pos v.1 v.2))
        (cond (cross A p q) (bit (pick T[u.1] u.2).near (pos v.1 v.2)) true) = true := by
    have a := two _ (mem_seats.mpr ⟨u,rfl⟩)
    have ru : (pick T[u.1] u.2).root = c := dec_inj.mp (congrArg Prod.fst hu)
    have rv : (pick T[v.1] v.2).root = c := dec_inj.mp (congrArg Prod.fst hv)
    have pu : (pick T[u.1] u.2).path = p := congrArg Prod.snd hu
    have pv : (pick T[v.1] v.2).path = q := congrArg Prod.snd hv
    simp only [ru,pu,beq_iff.mpr rfl,Bool.cond_true] at a
    rw [every_eq] at a
    have b := a _ (mem_seats.mpr ⟨v,rfl⟩)
    simpa only [rv,pv,beq_iff.mpr rfl,Bool.cond_true] using b
  refine ⟨fun {p a} s => ?_,fun {u v p} hu hv => ?_,fun {u v p q} hu hv k => ?_⟩
  · have m : p ∈ leaves A := by rw [leaves_eq]; exact mem_spots.mpr ⟨a,s⟩
    have := all p m
    rw [someOf_eq] at this
    obtain ⟨x,m,k⟩ := this
    obtain ⟨u,rfl⟩ := mem_seats.mp m
    refine ⟨(e u.1,u.2),(loc u).trans ?_⟩
    change cond (Nat.beq (pick T[u.1] u.2).root c) _ false = true at k
    by_cases r : (pick T[u.1] u.2).root = c
    · rw [beq_iff.mpr r] at k
      exact Prod.ext (congrArg dec r) (same_iff.mp k)
    · rw [beq_false.mpr r] at k; cases k
  · obtain ⟨u,rfl⟩ := back u
    obtain ⟨v,rfl⟩ := back v
    rw [loc] at hu hv
    have := pair hu hv
    rw [same_iff.mpr rfl] at this
    obtain ⟨a,b⟩ := pos_inj (beq_iff.mp this)
    have : u = v := Prod.ext (Fin.ext a) b
    rw [this]
  · obtain ⟨u,rfl⟩ := back u
    obtain ⟨v,rfl⟩ := back v
    rw [loc] at hu hv
    have := pair hu hv
    have ne : same p q = false := by
      cases s : same p q
      · rfl
      · rw [same_iff.mp s] at k; exact (cross_irrefl k).elim
    rw [ne,cross_eq,(meet_iff (cross_spots k).1 (cross_spots k).2).mp k] at this
    exact (adj u v).mpr this

/-! ## Results of G8b -/

/-- For single copies the computed table is the table of every result of G8b. -/
theorem single_result {P : Annals Γ} {Q : Annals Δ} {Z : Annals Ω}
    (f : Compound.Frame Γ Δ Ω (dec i) (dec j) A) (h : Clear Ω (dec c))
    (p : (ofAnnals P).Shows U.table) (q : (ofAnnals Q).Shows V.table)
    (a : lone i A U = true) (b : lone j A.dual V = true)
    (t : through c (join c i j U V) = true)
    (r : Compound.Large Compound.graphs (dec i) (dec j) P Q Z) :
    (ofAnnals Z).Shows (travel c (join c i j U V)).table := by
  obtain ⟨ν,g,J⟩ := large_joined f h (single_of_lone f.first (lone_spec p a))
    (single_of_lone f.second (lone_spec q b)) r
  exact Joined_travel J (fun z n => cut_off n) ((p.encode q f h).like same_join) t

end PWS.LKStar.Hughes.Eval
