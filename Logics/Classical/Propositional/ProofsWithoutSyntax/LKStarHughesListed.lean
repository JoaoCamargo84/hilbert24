import ProofsWithoutSyntax.LKStarHughesBlocks
import ProofsWithoutSyntax.LKStarHughesVerdict

/-!
# Complete lists of results

For a small cut the kernel lists all results up to isomorphism. The list has the number of
links and the number of Mix rules of every result.
-/

noncomputable section

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Perm (Addr ASeq PT)
open Image (Annals strongProof)
open Atomic (StrongAt)
open Linking

/-- The proofs with the property Rel, up to isomorphism and without repetition. The entry
(n,k) stands for a proof with n links and exactly k Mix rules. -/
def Lists {Ω : ASeq} (Rel : Annals Ω → Prop) (l : List (ℕ × ℕ)) : Prop :=
  ∃ Zs : List (Annals Ω), Zs.Pairwise (fun X Y => ¬ X.toData.Iso Y.toData) ∧
    (∀ Z, Rel Z ↔ ∃ W ∈ Zs, Z.toData.Iso W.toData) ∧
    List.Forall₂ (fun W n => Fintype.card (ofAnnals W).ι = n.1 ∧ ∀ k, StrongAt W k ↔ k = n.2)
      Zs l

namespace Eval

variable {R C T : Tab} {K : Ctx} {z : ℕ} {p q : Path}

/-! ## Mix rules -/

/-- p is a prefix of q. -/
def starts : Path → Path → Bool :=
  List.rec (fun _ => true) fun a _ k q =>
    List.casesOn q false fun b q => cond (alike a b) (k q) false

lemma starts_iff : starts p q = true ↔ p <+: q := by
  induction p generalizing q with
  | nil => exact iff_of_true rfl (List.nil_prefix)
  | cons a p ih =>
    cases q with
    | nil => exact ⟨fun h => (Bool.false_ne_true h).elim,fun h => by simp at h⟩
    | cons b q =>
      change cond (alike a b) (starts p q) false = true ↔ _
      rw [cond_true_iff,alike_iff,ih,List.cons_prefix_cons]

/-- The ends of T below z, p. -/
def below (T : Tab) (z : ℕ) (p : Path) : List (ℕ × End) :=
  sift (fun x => cond (Nat.beq x.2.root z) (starts p x.2.path) false) (seats T)

lemma mem_below {x : ℕ × End} : x ∈ below T z p ↔
    ∃ u, Below (dec z) p (T.table.loc u) ∧ seat T u = x := by
  unfold below
  rw [sift_eq,List.mem_filter,mem_seats]
  have key (u : Token (Fin T.length)) :
      cond (Nat.beq (seat T u).2.root z) (starts p (seat T u).2.path) false = true ↔
        Below (dec z) p (T.table.loc u) := by
    rw [cond_true_iff,beq_iff,starts_iff]
    refine and_congr_left fun _ => ⟨fun h => congrArg dec h,fun h => ?_⟩
    have := congrArg code h
    rw [code_dec] at this
    exact (code_dec _).symm.trans this
  constructor
  · rintro ⟨⟨u,rfl⟩,h⟩
    exact ⟨u,(key u).mp h,rfl⟩
  · rintro ⟨u,h,rfl⟩
    exact ⟨⟨u,rfl⟩,(key u).mpr h⟩

lemma every_below {f : ℕ × End → Bool} : every f (below T z p) = true ↔
    ∀ u, Below (dec z) p (T.table.loc u) → f (seat T u) = true := by
  rw [every_eq]
  exact ⟨fun h u k => h _ (mem_below.mpr ⟨u,k,rfl⟩),fun h x m => by
    obtain ⟨u,k,rfl⟩ := mem_below.mp m; exact h u k⟩

lemma some_below {f : ℕ × End → Bool} : someOf f (below T z p) = true ↔
    ∃ u, Below (dec z) p (T.table.loc u) ∧ f (seat T u) = true := by
  rw [someOf_eq]
  exact ⟨fun ⟨x,m,h⟩ => by obtain ⟨u,k,rfl⟩ := mem_below.mp m; exact ⟨u,k,h⟩,
    fun ⟨u,k,h⟩ => ⟨_,mem_below.mpr ⟨u,k,rfl⟩,h⟩⟩

def linked (x y : ℕ × End) : Bool := bit x.2.near y.1

/-- Distance at most two inside D. -/
def close (D : List (ℕ × End)) (x y : ℕ × End) : Bool :=
  cond (Nat.beq x.1 y.1) true (cond (linked x y) true
    (someOf (fun w => cond (linked x w) (linked w y) false) D))

lemma close_iff {u v : Token (Fin T.length)} : close (below T z p) (seat T u) (seat T v) = true ↔
    T.table.Close (dec z) p u v := by
  have at_ : Nat.beq (seat T u).1 (seat T v).1 = true ↔ u = v := by
    refine beq_iff.trans ⟨fun h => ?_,fun h => h ▸ rfl⟩
    exact Prod.ext (Fin.ext (pos_inj h).1) (pos_inj h).2
  have far : someOf (fun w => cond (linked (seat T u) w) (linked w (seat T v)) false)
      (below T z p) = true ↔ ∃ w, Below (dec z) p (T.table.loc w) ∧ T.table.adj u w = true ∧
        T.table.adj w v = true := by
    rw [some_below]
    exact exists_congr fun w => and_congr_right fun _ => cond_true_iff
  unfold close Table.Close
  rw [← at_,← far]
  change _ ↔ _ ∨ linked (seat T u) (seat T v) = true ∨ _
  cases Nat.beq (seat T u).1 (seat T v).1 <;> cases linked (seat T u) (seat T v) <;> simp

/-- One end of every component. -/
def heads (D : List (ℕ × End)) : List (ℕ × End) :=
  List.rec [] (fun x _ r => cond (someOf (close D x) r) r (x :: r)) D

def scattered (D : List (ℕ × End)) : List (ℕ × End) → Bool :=
  List.rec true fun x l r => cond (someOf (close D x) l) false r

lemma scattered_iff {D l : List (ℕ × End)} : scattered D l = true ↔
    l.Pairwise fun x y => ¬ close D x y = true := by
  induction l with
  | nil => exact iff_of_true rfl .nil
  | cons x l ih =>
    change cond (someOf (close D x) l) false (scattered D l) = true ↔ _
    rw [List.pairwise_cons,← ih]
    have : (∀ y ∈ l, ¬ close D x y = true) ↔ ¬ someOf (close D x) l = true := by
      rw [someOf_eq]; push Not; rfl
    rw [this]
    cases someOf (close D x) l <;> simp

lemma heads_mem {D : List (ℕ × End)} {x : ℕ × End} (h : x ∈ heads D) : x ∈ D := by
  have key (l : List (ℕ × End)) : x ∈ (List.rec [] (fun x _ r =>
      cond (someOf (close D x) r) r (x :: r)) l : List (ℕ × End)) → x ∈ l := by
    induction l with
    | nil => exact id
    | cons y l ih =>
      intro h
      change x ∈ cond (someOf (close D y) _) _ (y :: _) at h
      cases k : someOf (close D y) (List.rec [] (fun x _ r =>
          cond (someOf (close D x) r) r (x :: r)) l : List (ℕ × End)) <;> rw [k] at h
      · exact (List.mem_cons.mp h).elim (fun e => e ▸ List.mem_cons_self ..)
          fun h => List.mem_cons_of_mem _ (ih h)
      · exact List.mem_cons_of_mem _ (ih h)
  exact key D h

/-- The test at one conjunction with the ends D, on the left L and on the right R. -/
def splits (D L R : List (ℕ × End)) : Bool :=
  cond (cond (every (fun x => someOf (linked x) R) L) (every (fun x => someOf (linked x) L) R)
      false)
    (cond (cond (every (fun x => every (fun y => cond (close D x y) (linked x y) true) R) L)
        (every (fun x => every (fun y => cond (close D x y)
          (every (fun w => cond (linked y w) (close D x w) true) D) true) D) D) false)
      (cond (scattered D (heads D)) (every (fun x => someOf (fun r => close D r x) (heads D)) D)
        false) false) false

lemma lift_seats {l : List (ℕ × End)} (h : ∀ x ∈ l, ∃ u, seat T u = x) :
    ∃ m : List (Token (Fin T.length)), m.map (seat T) = l := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons x l ih =>
    obtain ⟨u,e⟩ := h x (List.mem_cons_self ..)
    obtain ⟨m,k⟩ := ih fun y n => h y (List.mem_cons_of_mem _ n)
    exact ⟨u :: m,by rw [List.map_cons,e,k]⟩

lemma heads_seats (T : Tab) (z : ℕ) (p : Path) : ∀ x ∈ heads (below T z p), ∃ u, seat T u = x :=
  fun _ h => let ⟨u,_,e⟩ := mem_below.mp (heads_mem h); ⟨u,e⟩

/-- The chosen ends as tokens. -/
def reps (T : Tab) (z : ℕ) (p : Path) : List (Token (Fin T.length)) :=
  (lift_seats (heads_seats T z p)).choose

lemma reps_map : (reps T z p).map (seat T) = heads (below T z p) :=
  (lift_seats (heads_seats T z p)).choose_spec

lemma imp_cond {a b : Bool} : cond a b true = true ↔ (a = true → b = true) := by
  cases a <;> simp

theorem splits_spec (h : splits (below T z p) (below T z (p ++ [false])) (below T z (p ++ [true]))
    = true) : T.table.Splits (dec z) p (reps T z p) := by
  obtain ⟨h₁,h⟩ := both_of h
  obtain ⟨a,b⟩ := both_of h₁
  obtain ⟨h₂,h⟩ := both_of h
  obtain ⟨c,d⟩ := both_of h₂
  obtain ⟨e,f⟩ := both_of h
  rw [every_below] at a b c d f
  refine ⟨?_,fun u v hu hv k => ?_,fun u v w hu hv hw k l => ?_,fun r m => ?_,?_,fun u hu => ?_⟩
  · rintro (_|_) u hu
    · exact some_below.mp (a u hu)
    · exact some_below.mp (b u hu)
  · exact imp_cond.mp (every_below.mp (c u hu) v hv) (close_iff.mpr k)
  · exact close_iff.mp (imp_cond.mp (every_below.mp (imp_cond.mp (every_below.mp (d u hu) v hv)
      (close_iff.mpr k)) w hw) l)
  · have m : seat T r ∈ heads (below T z p) := reps_map ▸ List.mem_map_of_mem m
    obtain ⟨u,k,e⟩ := mem_below.mp (heads_mem m)
    have : u = r := Prod.ext (Fin.ext (pos_inj (congrArg Prod.fst e)).1)
      (pos_inj (congrArg Prod.fst e)).2
    exact this ▸ k
  · have := scattered_iff.mp e
    rw [← reps_map,List.pairwise_map] at this
    exact this.imp fun n k => n (close_iff.mpr k)
  · obtain ⟨x,m,k⟩ := (someOf_eq _ _).mp (f u hu)
    rw [← reps_map] at m
    obtain ⟨r,m',rfl⟩ := List.mem_map.mp m
    exact ⟨r,m',close_iff.mp k⟩

def plus (a b : Option ℕ) : Option ℕ :=
  Option.rec none (fun m => Option.rec none (fun n => some (Nat.add m n)) b) a

lemma plus_some {a b : Option ℕ} {n : ℕ} (h : plus a b = some n) :
    ∃ i j, a = some i ∧ b = some j ∧ i + j = n := by
  cases a with
  | none => cases h
  | some i =>
    cases b with
    | none => cases h
    | some j => exact ⟨i,j,rfl,rfl,Option.some.inj h⟩

/-- The number of components at all conjunctions of a formula at z, p. -/
def pieces (T : Tab) (z : ℕ) : Formula → Path → Option ℕ
  | .lit _ _, _ => some 0
  | .conj A B, p => cond (splits (below T z p) (below T z (app p [false]))
      (below T z (app p [true]))) (plus (some (size (heads (below T z p))))
        (plus (pieces T z A (app p [false])) (pieces T z B (app p [true])))) none
  | .disj A B, p => plus (pieces T z A (app p [false])) (pieces T z B (app p [true]))

theorem pieces_spec (A : Formula) {n : ℕ} (h : pieces T z A p = some n) :
    T.table.Grouped (dec z) (reps T z) A p ∧ groups (reps T z) A p = n := by
  induction A generalizing p n with
  | lit x s => exact ⟨trivial,Option.some.inj h⟩
  | disj A B a b =>
    unfold pieces at h
    obtain ⟨i,j,k,l,rfl⟩ := plus_some h
    rw [app_eq] at k l
    exact ⟨⟨(a k).1,(b l).1⟩,congrArg₂ (· + ·) (a k).2 (b l).2⟩
  | conj A B a b =>
    unfold pieces at h
    rw [app_eq,app_eq] at h
    cases s : splits (below T z p) (below T z (p ++ [false])) (below T z (p ++ [true])) with
    | false => rw [s] at h; cases h
    | true =>
      rw [s,Bool.cond_true] at h
      obtain ⟨i,_,k,l,rfl⟩ := plus_some h
      obtain ⟨j,m,l',o,rfl⟩ := plus_some l
      refine ⟨⟨splits_spec s,(a l').1,(b o).1⟩,?_⟩
      rw [size_eq,← reps_map,List.length_map] at k
      exact congrArg₂ (· + ·) (Option.some.inj k) (congrArg₂ (· + ·) (a l').2 (b o).2)

/-- No root occurs twice. -/
def simple (K : Ctx) : Bool :=
  List.rec true (fun q l r => cond (Option.rec true (fun _ => false) (find q.1 l)) r false) K

/-- The number of components at all conjunctions, if every root has an end. -/
def total (T : Tab) (K : Ctx) : Option ℕ :=
  List.rec (some 0) (fun q _ r => cond (someOf (fun x => Nat.beq x.2.root q.1) (seats T))
    (plus (pieces T q.1 q.2 []) r) none) K

/-- The number of Mix rules of a proof of K with the table T. -/
def mixes (K : Ctx) (T : Tab) : Option ℕ :=
  Option.rec none (fun m => cond (Nat.ble (Nat.succ m) (size T))
    (some (Nat.sub (size T) (Nat.succ m))) none) (total T K)

lemma total_spec {n : ℕ} (h : total T K = some n) :
    (∀ q ∈ K, T.table.Grouped (dec q.1) (reps T q.1) q.2 [] ∧ ∃ u, (T.table.loc u).1 = dec q.1) ∧
      (K.map fun q => groups (reps T q.1) q.2 []).sum = n := by
  induction K generalizing n with
  | nil => exact ⟨fun _ h => (List.not_mem_nil h).elim,Option.some.inj h⟩
  | cons q K ih =>
    change cond (someOf (fun x => Nat.beq x.2.root q.1) (seats T))
      (plus (pieces T q.1 q.2 []) (total T K)) none = _ at h
    cases s : someOf (fun x : ℕ × End => Nat.beq x.2.root q.1) (seats T) with
    | false => rw [s] at h; cases h
    | true =>
      rw [s] at h
      obtain ⟨i,j,k,l,rfl⟩ := plus_some h
      obtain ⟨a,b⟩ := ih l
      obtain ⟨c,d⟩ := pieces_spec _ k
      obtain ⟨x,m,e⟩ := (someOf_eq _ _).mp s
      obtain ⟨u,rfl⟩ := mem_seats.mp m
      refine ⟨fun r m => ?_,by rw [List.map_cons,List.sum_cons,b,d]⟩
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨c,u,congrArg dec (beq_iff.mp e)⟩
      · exact a r m

lemma simple_spec (h : simple K = true) :
    (K.map fun q => dec q.1).Nodup ∧ ∀ q ∈ K, seqOf K (dec q.1) = some q.2 := by
  induction K with
  | nil => exact ⟨.nil,fun _ h => (List.not_mem_nil h).elim⟩
  | cons q K ih =>
    change cond (Option.rec true (fun _ => false) (find q.1 K)) (simple K) false = true at h
    obtain ⟨a,b⟩ := both_of h
    obtain ⟨c,d⟩ := ih b
    have a : find q.1 K = none := by
      cases e : find q.1 K with
      | none => rfl
      | some => rw [e] at a; cases a
    have off (r) (m : r ∈ K) : r.1 ≠ q.1 := fun e => by
      have := d r m
      rw [e,seqOf_dec,a] at this
      cases this
    refine ⟨List.nodup_cons.mpr ⟨fun m => ?_,c⟩,fun r m => ?_⟩
    · obtain ⟨r,m,e⟩ := List.mem_map.mp m
      have := congrArg code e
      rw [code_dec,code_dec] at this
      exact off r m this
    · rw [seqOf_dec,find_cons]
      rcases List.mem_cons.mp m with rfl|m
      · exact ite_eq_left rfl
      · rw [ite_eq_right (off r m).symm,← seqOf_dec]
        exact d r m

theorem mixes_spec {W : Annals (seqOf K)} (s : (ofAnnals W).Shows T.table)
    (inc : Perm.Incomp (seqOf K)) (d : simple K = true) {n : ℕ} (h : mixes K T = some n) (k : ℕ) :
    StrongAt W k ↔ k = n := by
  classical
  unfold mixes at h
  cases t : total T K with
  | none => rw [t] at h; cases h
  | some m =>
    rw [t] at h
    change cond (Nat.ble (Nat.succ m) (size T)) (some (Nat.sub (size T) (Nat.succ m))) none = _ at h
    obtain ⟨nd,at_⟩ := simple_spec d
    obtain ⟨good,sum⟩ := total_spec t
    cases b : Nat.ble (Nat.succ m) (size T) with
    | false => rw [b] at h; cases h
    | true =>
      rw [b] at h
      have le := Nat.le_of_ble_eq_true b
      have h : size T - Nat.succ m = n := Option.some.inj h
      rw [size_eq] at le h
      let F (z : Addr) : Formula := (seqOf K z).getD (lit 0 false)
      have form (q) (m : q ∈ K) : F (dec q.1) = q.2 := by
        change (seqOf K (dec q.1)).getD _ = _
        rw [at_ q m]; rfl
      have key := s.strong inc (F:=F) (K.map fun q => dec q.1).toFinset (fun z n => ?_)
        (fun z m => ?_) (fun z => reps T (code z)) (fun z m => ?_) k
      · rw [List.sum_toFinset _ nd,List.map_map] at key
        have e : (K.map ((fun z => groups (reps T (code z)) (F z) []) ∘ fun q => dec q.1)) =
            K.map fun q => groups (reps T q.1) q.2 [] := by
          refine List.map_congr_left fun q m => ?_
          change groups (reps T (code (dec q.1))) (F (dec q.1)) [] = _
          rw [code_dec,form q m]
        rw [e,sum,Fintype.card_fin] at key
        rw [key]
        omega
      · have n : find (code z) K ≠ none := n
        obtain ⟨q,m,e⟩ := find_mem n
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨q,m,by rw [e,dec_code]⟩)
      · obtain ⟨q,m',rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
        rw [at_ q m',form q m']
      · obtain ⟨q,m',rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
        rw [form q m',code_dec]
        exact good q m'

/-! ## The list of results -/

/-- The numbers of links and of Mix rules of all tables. -/
def numbers (K : Ctx) (L : List Tab) : Option (List (ℕ × ℕ)) :=
  List.rec (some []) (fun D _ r => Option.rec none (fun l =>
    Option.rec none (fun k => some ((size D,k) :: l)) (mixes K D)) r) L

/-- The same for one table from every class, if no run was too long. -/
def survey (K : Ctx) (L : List Tab) : Option (List (ℕ × ℕ)) :=
  cond (cond (simple K) (every (fun R => cond (Nat.beq (size R) 0) false true) L) false)
    (numbers K (classes L)) none

lemma numbers_spec {Rel : Annals (seqOf K) → Prop} (inc : Perm.Incomp (seqOf K))
    (d : simple K = true) {L : List Tab} {l : List (ℕ × ℕ)} (g : numbers K L = some l)
    (apart : L.Pairwise fun R C => ¬ Same R.table C.table)
    (ex : ∀ D ∈ L, ∃ Z, Rel Z ∧ (ofAnnals Z).Shows D.table) : ∃ Zs : List (Annals (seqOf K)),
      Zs.Pairwise (fun X Y => ¬ X.toData.Iso Y.toData) ∧
      List.Forall₂ (fun W n => Fintype.card (ofAnnals W).ι = n.1 ∧ ∀ k, StrongAt W k ↔ k = n.2)
        Zs l ∧ (∀ Y ∈ Zs, Rel Y ∧ ∃ D ∈ L, (ofAnnals Y).Shows D.table) ∧
          ∀ D ∈ L, ∃ Y ∈ Zs, (ofAnnals Y).Shows D.table := by
  induction L generalizing l with
  | nil =>
    cases g
    exact ⟨[],.nil,.nil,fun _ h => (List.not_mem_nil h).elim,fun _ h => (List.not_mem_nil h).elim⟩
  | cons D L ih =>
    have step (r) (e : numbers K L = r) : numbers K (D :: L) = Option.rec none (fun l =>
        Option.rec none (fun k => some ((size D,k) :: l)) (mixes K D)) r := by rw [← e]; rfl
    cases e : numbers K L with
    | none => rw [step _ e] at g; cases g
    | some l' =>
      rw [step _ e] at g
      cases m : mixes K D with
      | none => rw [m] at g; cases g
      | some n =>
        rw [m] at g
        cases g
        obtain ⟨off,apart⟩ := List.pairwise_cons.mp apart
        obtain ⟨Zs,a,b,c,c'⟩ := ih e apart fun D m => ex D (List.mem_cons_of_mem _ m)
        obtain ⟨Z,z,s⟩ := ex D (List.mem_cons_self ..)
        refine ⟨Z :: Zs,.cons (fun Y y i => ?_) a,.cons ⟨?_,mixes_spec s inc d m⟩ b,
          fun Y y => ?_,fun D' m => ?_⟩
        · obtain ⟨_,D',m,t⟩ := c Y y
          exact off D' m (shows_same (s.iso (ofAnnals_iso.mpr i)) t)
        · rw [size_eq]
          exact s.card.trans (Fintype.card_fin _)
        · rcases List.mem_cons.mp y with rfl|y
          · exact ⟨z,D,List.mem_cons_self ..,s⟩
          · obtain ⟨r,D',m,t⟩ := c Y y
            exact ⟨r,D',List.mem_cons_of_mem _ m,t⟩
        · rcases List.mem_cons.mp m with rfl|m
          · exact ⟨Z,List.mem_cons_self ..,s⟩
          · obtain ⟨Y,y,t⟩ := c' D' m
            exact ⟨Y,List.mem_cons_of_mem _ y,t⟩

theorem survey_spec {Rel : Annals (seqOf K) → Prop} (inc : Perm.Incomp (seqOf K)) {L : List Tab}
    {l : List (ℕ × ℕ)} (h : survey K L = some l)
    (congr : ∀ {Y Z}, Y.toData.Iso Z.toData → Rel Y → Rel Z)
    (all : ∀ Z, Rel Z → ∃ R ∈ L, R = [] ∨ (ofAnnals Z).Shows R.table)
    (back : ∀ R ∈ L, R = [] ∨ ∃ Z, Rel Z ∧ (ofAnnals Z).Shows R.table) : Lists Rel l := by
  unfold survey at h
  cases c : cond (simple K) (every (fun R : Tab => cond (Nat.beq (size R) 0) false true) L) false with
  | false => rw [c] at h; cases h
  | true =>
    rw [c] at h
    obtain ⟨d,ne⟩ := both_of c
    have ne (R) (m : R ∈ L) : R ≠ [] := by
      rintro rfl
      exact Bool.false_ne_true ((every_eq _ _).mp ne _ m)
    obtain ⟨sub,cover,apart⟩ := classes_spec L
    obtain ⟨Zs,a,b,c,c'⟩ := numbers_spec (Rel:=Rel) inc d h apart fun D m =>
      (back D (sub D m)).resolve_left (ne D (sub D m))
    refine ⟨Zs,a,fun Z => ⟨fun r => ?_,fun ⟨W,m,i⟩ => ?_⟩,b⟩
    · obtain ⟨R,m,s⟩ := all Z r
      obtain ⟨D,m',k⟩ := cover R m
      obtain ⟨Y,y,t⟩ := c' D m'
      exact ⟨Y,y,ofAnnals_iso.mp (shows_iso ((s.resolve_left (ne R m)).like k) t)⟩
    · exact congr (ofAnnals_iso.mp (ofAnnals_iso.mpr i).symm) (c W m).1

/-! ## The results of a cut -/

/-- The results with garbage collection before every step, if g is the hub. If g does
nothing, those with garbage collection at the end. -/
def listing (g : (ℕ → Formula) → Tab → Tab) (k : Trial) : Option (List (ℕ × ℕ)) :=
  Option.rec none (fun s => survey (remain 1 2 s.1 s.2)
    (play k.A k.x k.y (remain 1 2 s.1 s.2) g)) (setting k)

namespace Scene

variable {G H : Ctx} {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula} {x y : PT}
  {f : Compound.Frame Γ Δ Ω i j A} {P : Annals Γ} {Q : Annals Δ} {l : List (ℕ × ℕ)}

theorem early_lists (s : Scene G H f) (p : (ofAnnals P).Shows (table x).table)
    (q : (ofAnnals Q).Shows (table y).table)
    (h : survey (remain 1 2 G H) (play A x y (remain 1 2 G H) hub) = some l) :
    Lists (EliminateEarly f P Q) l := by
  obtain ⟨all,back⟩ := s.early p q
  have inc := s.incomp
  obtain ⟨_,_,rfl,_,_⟩ := s
  exact survey_spec inc h (fun i => (eliminateEarly_congr (Image.iso_refl _)
    (Image.iso_refl _) i).mp) all back

/-- A proof with one of the tables is a result. -/
theorem early_mem (s : Scene G H f) (p : (ofAnnals P).Shows (table x).table)
    (q : (ofAnnals Q).Shows (table y).table) {Z : Annals Ω} {C : Tab}
    (z : (ofAnnals Z).Shows C.table) (h : someOf (fun R => cond (Nat.beq (size R) 0) false
      (twin R C)) (play A x y (remain 1 2 G H) hub) = true) : EliminateEarly f P Q Z := by
  obtain ⟨R,m,e⟩ := (someOf_eq _ _).mp h
  obtain ⟨W,w,k⟩ := ((s.early p q).2 R m).resolve_left (by rintro rfl; cases e)
  have t : twin R C = true := by
    cases b : Nat.beq (size R) 0 <;> rw [b] at e
    · exact e
    · cases e
  exact (eliminateEarly_congr (Image.iso_refl _) (Image.iso_refl _)
    (ofAnnals_iso.mp (shows_iso (k.like (twin_iff.mp t)) z))).mp w

theorem late_lists (s : Scene G H f) (p : (ofAnnals P).Shows (table x).table)
    (q : (ofAnnals Q).Shows (table y).table)
    (h : survey (remain 1 2 G H) (play A x y (remain 1 2 G H) fun _ T => T) = some l) :
    Lists (EliminateLate f P Q) l := by
  obtain ⟨all,back⟩ := s.late p q
  have inc := s.incomp
  obtain ⟨_,_,rfl,_,_⟩ := s
  exact survey_spec inc h (fun i => (eliminateLate_congr (Image.iso_refl _)
    (Image.iso_refl _) i).mp) all back

theorem large_lists (s : Scene G H f) (p : (ofAnnals P).Shows (table x).table)
    (q : (ofAnnals Q).Shows (table y).table) (fp : StrongAt P 0) (fq : StrongAt Q 0)
    (h : Option.rec none (fun C => survey (remain 1 2 G H) [C]) (target A G H (remain 1 2 G H)
      (table x) (table y) (join 128 1 2 (table x) (table y))) = some l) :
    Lists (Compound.Reduce f P Q) l := by
  cases t : target A G H (remain 1 2 G H) (table x) (table y)
    (join 128 1 2 (table x) (table y)) with
  | none => rw [t] at h; cases h
  | some C =>
    rw [t] at h
    have large := s.large p q fp fq t
    obtain ⟨g,k,a,_⟩ := s.parts
    obtain ⟨Z,z⟩ := Compound.reduce_total f ⟨s.first ▸ flat_incomp g,s.first ▸ seqOf_finite G⟩
      ⟨s.second ▸ flat_incomp k,s.second ▸ seqOf_finite H⟩ s.incomp
      ((Examples.strong_links (s.first ▸ flat_incomp g) _ 0).mp fp).2.1
      ((Examples.strong_links (s.second ▸ flat_incomp k) _ 0).mp fq).2.1
    have inc := s.incomp
    obtain ⟨_,_,rfl,_,_⟩ := s
    exact survey_spec inc h (fun i => (Compound.reduce_congr (Image.iso_refl _)
      (Image.iso_refl _) i).mp) (fun Z r => ⟨C,List.mem_singleton_self _,.inr ((large Z).mp r)⟩)
      fun R m => .inr ⟨Z,z,List.mem_singleton.mp m ▸ (large Z).mp z⟩

end Scene

end Eval

namespace Trial

variable {k : Trial} {l : List (ℕ × ℕ)}

theorem early_lists (h : Eval.listing Eval.hub k = some l) : ∃ c : k.Cut, Lists (Early c) l := by
  unfold Eval.listing at h
  cases i : Eval.setting k with
  | none => rw [i] at h; cases h
  | some s =>
    rw [i] at h
    obtain ⟨c,s,bx,by_⟩ := Eval.setting_spec (G:=s.1) (H:=s.2) i
    exact ⟨c,s.early_lists (Eval.strong_shows c.left bx) (Eval.strong_shows c.right by_) h⟩

theorem late_lists (h : Eval.listing (fun _ T => T) k = some l) :
    ∃ c : k.Cut, Lists (Late c) l := by
  unfold Eval.listing at h
  cases i : Eval.setting k with
  | none => rw [i] at h; cases h
  | some s =>
    rw [i] at h
    obtain ⟨c,s,bx,by_⟩ := Eval.setting_spec (G:=s.1) (H:=s.2) i
    exact ⟨c,s.late_lists (Eval.strong_shows c.left bx) (Eval.strong_shows c.right by_) h⟩

end Trial

lemma strong_iso {Ω : ASeq} {X Y : Annals Ω} (i : X.toData.Iso Y.toData) {k : ℕ}
    (h : StrongAt X k) : StrongAt Y k := by
  obtain ⟨t,p,e,j⟩ := h
  exact ⟨t,p,e,Image.iso_trans (Image.iso_symm i) j⟩

/-- Every proof with the property has an entry in the list. -/
lemma Lists.entry {Ω : ASeq} {Rel : Annals Ω → Prop} {l : List (ℕ × ℕ)} (h : Lists Rel l)
    {Z : Annals Ω} (z : Rel Z) : ∃ n ∈ l, Fintype.card (ofAnnals Z).ι = n.1 ∧
      ∀ k, StrongAt Z k ↔ k = n.2 := by
  obtain ⟨Zs,apart,all,k⟩ := h
  obtain ⟨W,m,i⟩ := (all Z).mp z
  obtain ⟨n,o,c,d⟩ : ∃ n ∈ l, Fintype.card (ofAnnals W).ι = n.1 ∧ ∀ k, StrongAt W k ↔ k = n.2 := by
    clear all apart
    induction k with
    | nil => exact (List.not_mem_nil m).elim
    | cons h _ ih =>
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨_,List.mem_cons_self ..,h⟩
      · obtain ⟨n,o,h⟩ := ih m
        exact ⟨n,List.mem_cons_of_mem _ o,h⟩
  exact ⟨n,o,(ofAnnals_iso.mpr i).card.trans c,fun k =>
    ⟨fun h => (d k).mp (strong_iso i h),fun e => strong_iso (Image.iso_symm i) ((d k).mpr e)⟩⟩

lemma Lists.perm {Ω : ASeq} {Rel : Annals Ω → Prop} {l m : List (ℕ × ℕ)} (h : Lists Rel l)
    (p : l.Perm m) : Lists Rel m := by
  obtain ⟨Zs,a,b,c⟩ := h
  have c : Relation.Comp (List.Forall₂ fun (W : Annals Ω) (n : ℕ × ℕ) =>
    Fintype.card (ofAnnals W).ι = n.1 ∧ ∀ k, StrongAt W k ↔ k = n.2) List.Perm Zs m := ⟨l,c,p⟩
  rw [List.forall₂_comp_perm_eq_perm_comp_forall₂] at c
  obtain ⟨Ws,q,c⟩ := c
  exact ⟨Ws,(q.pairwise_iff fun h k => h (Image.iso_symm k)).mp a,
    fun Z => (b Z).trans (exists_congr fun W => and_congr_left fun _ => q.mem_iff),c⟩

/-- If one entry has k Mix rules, two proofs with the property and k Mix rules agree. -/
lemma Lists.unique {Ω : ASeq} {Rel : Annals Ω → Prop} {l : List (ℕ × ℕ)} (h : Lists Rel l)
    {k : ℕ} (one : ∀ i j : Fin l.length, l[i].2 = k → l[j].2 = k → i = j) {Z W : Annals Ω}
    (z : Rel Z) (w : Rel W) (a : StrongAt Z k) (b : StrongAt W k) : Z.toData.Iso W.toData := by
  obtain ⟨Zs,_,all,c⟩ := h
  obtain ⟨len,c⟩ := List.forall₂_iff_get.mp c
  obtain ⟨_,m,y⟩ := (all Z).mp z
  obtain ⟨_,n,x⟩ := (all W).mp w
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp m
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp n
  have e := one ⟨i,len ▸ i.isLt⟩ ⟨j,len ▸ j.isLt⟩
    (((c i i.isLt (len ▸ i.isLt)).2 k).mp (strong_iso y a)).symm
    (((c j j.isLt (len ▸ j.isLt)).2 k).mp (strong_iso x b)).symm
  obtain rfl : i = j := Fin.ext (congrArg (fun q : Fin l.length => q.val) e)
  exact Image.iso_trans y (Image.iso_symm x)

/-- With a single class every proof with the property is the only one. -/
lemma Lists.only {Ω : ASeq} {Rel : Annals Ω → Prop} {n : ℕ × ℕ} (h : Lists Rel [n])
    {W : Annals Ω} (w : Rel W) (Z : Annals Ω) : Rel Z ↔ Z.toData.Iso W.toData := by
  obtain ⟨Zs,_,all,k⟩ := h
  cases k with
  | cons _ k =>
    cases k
    rw [all] at w ⊢
    obtain ⟨V,m,w⟩ := w
    obtain rfl := List.mem_singleton.mp m
    exact ⟨fun ⟨_,m,z⟩ => Image.iso_trans (List.mem_singleton.mp m ▸ z) (Image.iso_symm w),
      fun z => ⟨V,m,Image.iso_trans z w⟩⟩

end PWS.LKStar.Hughes
