import ProofsWithoutSyntax.LKStarHughesRounds

/-!
# Coded tables

Tables for evaluation in the kernel. A root is a number, and the ends adjacent to an
end are the bits of a number. All functions on lists are written with recursors, since
the kernel evaluates them faster. A new table is assembled from descriptions of its
ends, and one lemma says what the assembled table is.
-/

noncomputable section

namespace PWS.LKStar.Hughes.Eval

open PWS.LKStar.Formula
open Perm (Addr ASeq)

variable {α β γ μ : Type}

/-! ## Lists -/

def each (f : α → β) (l : List α) : List β := List.rec [] (fun a _ r => f a :: r) l

def app (l m : List α) : List α := List.rec m (fun a _ r => a :: r) l

def spread (l : List α) (f : α → List β) : List β := List.rec [] (fun a _ r => app (f a) r) l

def sift (p : α → Bool) (l : List α) : List α := List.rec [] (fun a _ r => cond (p a) (a :: r) r) l

def size (l : List α) : ℕ := List.rec 0 (fun _ _ r => Nat.succ r) l

def every (p : α → Bool) (l : List α) : Bool := List.rec true (fun a _ r => cond (p a) r false) l

def someOf (p : α → Bool) (l : List α) : Bool := List.rec false (fun a _ r => cond (p a) true r) l

/-- The entries with their numbers. -/
def rows (l : List α) : ℕ → List (ℕ × α) :=
  List.rec (fun _ => []) (fun a _ r k => (k,a) :: r (Nat.succ k)) l

@[simp] lemma each_eq (f : α → β) (l : List α) : each f l = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (f a :: ·) ih

@[simp] lemma app_eq (l m : List α) : app l m = l ++ m := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (a :: ·) ih

@[simp] lemma spread_eq (l : List α) (f : α → List β) : spread l f = l.flatMap f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change app (f a) (spread l f) = _
    rw [ih,app_eq,List.flatMap_cons]

@[simp] lemma sift_eq (p : α → Bool) (l : List α) : sift p l = l.filter p := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change cond (p a) (a :: sift p l) (sift p l) = _
    rw [ih,List.filter_cons]
    cases p a <;> rfl

@[simp] lemma size_eq (l : List α) : size l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg Nat.succ ih

@[simp] lemma every_eq (p : α → Bool) (l : List α) : every p l = true ↔ ∀ a ∈ l, p a = true := by
  induction l with
  | nil => simp [every]
  | cons a l ih =>
    change cond (p a) (every p l) false = true ↔ _
    rw [List.forall_mem_cons,← ih]
    cases p a <;> simp

@[simp] lemma someOf_eq (p : α → Bool) (l : List α) :
    someOf p l = true ↔ ∃ a ∈ l, p a = true := by
  induction l with
  | nil => simp [someOf]
  | cons a l ih =>
    change cond (p a) true (someOf p l) = true ↔ _
    rw [List.exists_mem_cons_iff,← ih]
    cases p a <;> simp

lemma rows_eq (l : List α) : rows l 0 = (List.finRange l.length).map fun k => (k.val,l[k]) := by
  have key (l : List α) (n : ℕ) :
      rows l n = (List.finRange l.length).map fun k => (n + k.val,l[k]) := by
    induction l generalizing n with
    | nil => rfl
    | cons a l ih =>
      refine Eq.trans ?_ (congrArg (List.map _) (List.finRange_succ (n:=l.length))).symm
      change (n,a) :: rows l (Nat.succ n) = _
      rw [ih,List.map_cons,List.map_map]
      refine congrArg₂ List.cons rfl (List.map_congr_left fun k _ => ?_)
      exact Prod.ext (Nat.succ_add_eq_add_succ n k) rfl
  rw [key]
  exact List.map_congr_left fun k _ => Prod.ext (Nat.zero_add _) rfl

/-! ## Bits -/

lemma beq_iff {m n : ℕ} : Nat.beq m n = true ↔ m = n :=
  ⟨Nat.eq_of_beq_eq_true,fun h => h ▸ Nat.beq_refl m⟩

lemma beq_false {m n : ℕ} : Nat.beq m n = false ↔ m ≠ n := by
  rw [← Bool.not_eq_true,beq_iff]

def bit (m n : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight m n) 1) 1

def num (b : Bool) : ℕ := cond b 1 0

lemma bit_eq (m n : ℕ) : bit m n = m.testBit n := by
  change Nat.beq ((m >>> n) &&& 1) 1 = _
  rw [Nat.testBit_eq_decide_div_mod_eq,Nat.and_one_is_mod,Nat.shiftRight_eq_div_pow,
    Bool.eq_iff_iff,beq_iff,decide_eq_true_iff]

lemma bit_zero (b : Bool) (m : ℕ) : bit (Nat.add (num b) (Nat.mul 2 m)) 0 = b := by
  change bit (num b + 2 * m) 0 = b
  rw [bit_eq,Nat.testBit_zero]
  cases b <;> simp [num]

lemma bit_succ (b : Bool) (m n : ℕ) : bit (Nat.add (num b) (Nat.mul 2 m)) (n + 1) = bit m n := by
  change bit (num b + 2 * m) (n + 1) = _
  rw [bit_eq,bit_eq,Nat.testBit_succ]
  congr 1
  cases b <;> simp only [num,Bool.cond_true,Bool.cond_false] <;> omega

lemma bit_land (m n k : ℕ) : bit (Nat.land m n) k = (bit m k && bit n k) := by
  rw [bit_eq,bit_eq,bit_eq]; exact Nat.testBit_and m n k

lemma bit_none (n : ℕ) : bit 0 n = false := by rw [bit_eq,Nat.zero_testBit]

lemma bits_exist (m : ℕ) : m ≠ 0 ↔ ∃ k, bit m k = true := by
  constructor
  · intro h
    by_contra n
    push Not at n
    exact h (Nat.eq_of_testBit_eq fun k => by
      rw [Nat.zero_testBit,← bit_eq]; exact Bool.eq_false_iff.mpr (n k))
  · rintro ⟨k,h⟩ rfl
    rw [bit_none] at h; cases h

/-- The place of an end among all ends. -/
def pos (k : ℕ) (b : Bool) : ℕ := cond b (Nat.succ (Nat.mul 2 k)) (Nat.mul 2 k)

def pick (r : α × α) (b : Bool) : α := cond b r.2 r.1

/-- The ends with property p. -/
def mask (p : α → Bool) (l : List (α × α)) : ℕ :=
  List.rec 0 (fun d _ r => Nat.add (num (p d.1)) (Nat.mul 2
    (Nat.add (num (p d.2)) (Nat.mul 2 r)))) l

lemma bit_mask (p : α → Bool) (l : List (α × α)) (k : Fin l.length) (b : Bool) :
    bit (mask p l) (pos k b) = p (pick l[k] b) := by
  induction l with
  | nil => exact k.elim0
  | cons d l ih =>
    change bit (Nat.add (num (p d.1)) (Nat.mul 2 (Nat.add (num (p d.2))
      (Nat.mul 2 (mask p l))))) (pos k b) = _
    refine Fin.cases ?_ (fun k => ?_) k
    · cases b
      · exact bit_zero _ _
      · exact (bit_succ _ _ 0).trans (bit_zero _ _)
    · have e : pos (Fin.succ k) b = pos k b + 1 + 1 := by cases b <;> simp [pos] <;> omega
      rw [e,bit_succ,bit_succ]
      exact ih k

/-- The members of a list with property p. -/
def marks (p : α → Bool) (l : List α) : ℕ :=
  List.rec 0 (fun d _ r => Nat.add (num (p d)) (Nat.mul 2 r)) l

lemma bit_marks (p : α → Bool) (l : List α) (k : ℕ) :
    bit (marks p l) k = true ↔ ∃ a, l[k]? = some a ∧ p a = true := by
  induction l generalizing k with
  | nil => simp [marks,bit_none]
  | cons d l ih =>
    change bit (Nat.add (num (p d)) (Nat.mul 2 (marks p l))) k = true ↔ _
    cases k with
    | zero => rw [bit_zero]; simp
    | succ k => rw [bit_succ,ih]; simp

/-! ## Addresses -/

/-- Every number is the code of exactly one address. -/
def code (z : Addr) : ℕ :=
  List.rec 0 (fun d _ r => Nat.mul (Nat.pow 2 d) (Nat.succ (Nat.mul 2 r))) z

lemma code_cons (d : ℕ) (z : Addr) : code (d :: z) = 2 ^ d * (2 * code z + 1) := rfl

lemma odd_part {d e m n : ℕ} (h : 2 ^ d * (2 * m + 1) = 2 ^ e * (2 * n + 1)) : d = e ∧ m = n := by
  have twice (d m : ℕ) : 2 ^ (d + 1) * (2 * m + 1) = 2 * (2 ^ d * (2 * m + 1)) := by ring
  induction d generalizing e with
  | zero =>
    cases e with
    | zero => simp only [pow_zero,one_mul] at h; exact ⟨rfl,by omega⟩
    | succ e => rw [twice,pow_zero] at h; exfalso; omega
  | succ d ih =>
    cases e with
    | zero => rw [twice,pow_zero] at h; exfalso; omega
    | succ e =>
      rw [twice,twice] at h
      obtain ⟨a,b⟩ := ih (Nat.eq_of_mul_eq_mul_left two_pos h)
      exact ⟨congrArg _ a,b⟩

lemma code_bijective : Function.Bijective code := by
  constructor
  · intro y z h
    induction y generalizing z with
    | nil =>
      cases z with
      | nil => rfl
      | cons e z =>
        rw [code_cons] at h
        exact absurd h.symm (Nat.mul_ne_zero (pow_ne_zero _ two_ne_zero) (Nat.succ_ne_zero _))
    | cons d y ih =>
      cases z with
      | nil =>
        rw [code_cons] at h
        exact absurd h (Nat.mul_ne_zero (pow_ne_zero _ two_ne_zero) (Nat.succ_ne_zero _))
      | cons e z =>
        obtain ⟨a,b⟩ := odd_part h
        exact congrArg₂ List.cons a (ih b)
  · intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      obtain ⟨m,e|e⟩ := Nat.even_or_odd' n
      · by_cases h : m = 0
        · exact ⟨[],by rw [e,h]; rfl⟩
        obtain ⟨z,k⟩ := ih m (by omega)
        cases z with
        | nil => exact absurd k.symm h
        | cons d z => exact ⟨(d + 1) :: z,by rw [e,← k,code_cons,code_cons]; ring⟩
      · obtain ⟨z,k⟩ := ih m (by omega)
        exact ⟨0 :: z,by rw [e,← k,code_cons]; ring⟩

def dec : ℕ → Addr := (Equiv.ofBijective code code_bijective).symm

@[simp] lemma dec_code (z : Addr) : dec (code z) = z :=
  (Equiv.ofBijective code code_bijective).symm_apply_apply z

@[simp] lemma code_dec (n : ℕ) : code (dec n) = n :=
  (Equiv.ofBijective code code_bijective).apply_symm_apply n

lemma dec_inj {m n : ℕ} : dec m = dec n ↔ m = n :=
  (Equiv.ofBijective code code_bijective).symm.injective.eq_iff

/-- The codes of the two cuts after a step at c. -/
def low (c : ℕ) : ℕ := Nat.succ (Nat.mul 2 c)
def high (c : ℕ) : ℕ := Nat.mul 2 (Nat.succ (Nat.mul 2 c))

lemma dec_low (c : ℕ) : dec (low c) = 0 :: dec c := by
  rw [← dec_code (0 :: dec c),code_cons,code_dec]
  congr 1
  simp [low]

lemma dec_high (c : ℕ) : dec (high c) = 1 :: dec c := by
  rw [← dec_code (1 :: dec c),code_cons,code_dec]
  congr 1

/-! ## Tables -/

/-- A root, a path, and the adjacent ends. -/
structure End where
  root : ℕ
  path : Path
  near : ℕ

/-- The ends of sign false and true of every link. -/
abbrev Tab := List (End × End)

def End.loc (e : End) : Loc := (dec e.root,e.path)

def Tab.table (T : Tab) : Table (Fin T.length) where
  loc := fun u => (pick T[u.1] u.2).loc
  adj := fun u v => bit (pick T[u.1] u.2).near (pos v.1 v.2)

/-- A new end. Ends with the same tag inherit the edges of the old ends, and the others
are adjacent if they have the same class and it is not 0. -/
structure Desc where
  root : ℕ
  path : Path
  tag : ℕ
  src : ℕ
  near : ℕ
  cls : ℕ

def Desc.loc (e : Desc) : Loc := (dec e.root,e.path)

def meets (e d : Desc) : Bool :=
  cond (Nat.beq e.tag d.tag) (bit e.near d.src) (cond (Nat.beq e.cls 0) false (Nat.beq e.cls d.cls))

def assemble (l : List (Desc × Desc)) : Tab :=
  each (fun d => (⟨d.1.root,d.1.path,mask (meets d.1) l⟩,⟨d.2.root,d.2.path,mask (meets d.2) l⟩)) l

/-- The end of link r with sign b, unchanged. -/
def desc (tag cls : ℕ) (r : ℕ × End × End) (b : Bool) : Desc :=
  ⟨(pick r.2 b).root,(pick r.2 b).path,tag,pos r.1 b,(pick r.2 b).near,cls⟩

def both (f : Bool → α) : α × α := (f false,f true)

@[simp] lemma pick_both (f : Bool → α) (b : Bool) : pick (both f) b = f b := by cases b <;> rfl

variable {κ : Type} {Γ : ASeq} {X : Linking Γ} {U : Table μ}

/-- Equal tables up to the numbers of the links. -/
def Same (U : Table κ) (V : Table μ) : Prop := ∃ e : κ ≃ μ,
  (∀ u v, U.adj u v = V.adj (e u.1,u.2) (e v.1,v.2)) ∧ ∀ u, U.loc u = V.loc (e u.1,u.2)

lemma Same.trans {V : Table κ} {W : Table γ} (h : Same V U) (k : Same U W) : Same V W := by
  obtain ⟨e,a,b⟩ := h
  obtain ⟨f,p,q⟩ := k
  exact ⟨e.trans f,fun u v => (a u v).trans (p _ _),fun u => (b u).trans (q _)⟩

lemma Same.symm {V : Table κ} (h : Same V U) : Same U V := by
  obtain ⟨e,a,b⟩ := h
  refine ⟨e.symm,fun u v => ?_,fun u => ?_⟩
  · have := a (e.symm u.1,u.2) (e.symm v.1,v.2)
    simp only [Equiv.apply_symm_apply] at this
    exact this.symm
  · have := b (e.symm u.1,u.2)
    simp only [Equiv.apply_symm_apply] at this
    exact this.symm

lemma _root_.PWS.LKStar.Hughes.Linking.Shows.like {V : Table κ} (h : X.Shows V)
    (k : Same V U) : X.Shows U := by
  obtain ⟨e,a,b⟩ := h
  obtain ⟨f,p,q⟩ := k.symm
  exact ⟨f.trans e,fun u v => (a (f u.1,u.2) (f v.1,v.2)).trans (by rw [p]),
    fun u => (b (f u.1,u.2)).trans (q u).symm⟩

/-- The links of a list. -/
abbrev select (U : Table μ) (l : List μ) : Table (Fin l.length) := U.pick fun k => l[k]

lemma select_injective {l : List μ} (nd : l.Nodup) :
    Function.Injective fun k : Fin l.length => l[k] := List.nodup_iff_injective_get.mp nd

lemma select_all {l : List μ} {P : μ → Prop} (mem : ∀ q, q ∈ l ↔ P q) (q : μ) :
    P q ↔ ∃ k : Fin l.length, l[k] = q := (mem q).symm.trans List.mem_iff_get

/-- A list with every link once. -/
lemma same_select {l : List μ} (nd : l.Nodup) (all : ∀ q, q ∈ l) : Same U (select U l) :=
  Same.symm ⟨Equiv.ofBijective _ ⟨select_injective nd,fun q => List.mem_iff_get.mp (all q)⟩,
    fun _ _ => rfl,fun _ => rfl⟩

/-- What an assembled table contains. -/
theorem same_assemble {l : List μ} {D : μ → Desc × Desc}
    (loc : ∀ q ∈ l, ∀ b, U.loc (q,b) = (pick (D q) b).loc)
    (adj : ∀ p ∈ l, ∀ q ∈ l, ∀ b c, U.adj (p,b) (q,c) = meets (pick (D p) b) (pick (D q) c)) :
    Same (select U l) (assemble (l.map D)).table := by
  have len : (assemble (l.map D)).length = l.length := by simp [assemble]
  have row (k : Fin (assemble (l.map D)).length) (b : Bool) :
      pick (assemble (l.map D))[k] b = End.mk (pick (D l[k.val]) b).root
        (pick (D l[k.val]) b).path (mask (meets (pick (D l[k.val]) b)) (l.map D)) := by
    change pick ((each _ (l.map D))[k.val]'k.isLt) b = _
    simp only [each_eq,List.getElem_map]
    cases b <;> rfl
  refine Same.symm ⟨finCongr len,fun u v => ?_,fun u => ?_⟩
  · change bit (pick (assemble (l.map D))[u.1] u.2).near (pos v.1.val v.2) =
      U.adj (l[u.1.val],u.2) (l[v.1.val],v.2)
    rw [row,adj _ (List.getElem_mem _) _ (List.getElem_mem _)]
    have := bit_mask (meets (pick (D l[u.1.val]) u.2)) (l.map D)
      ⟨v.1.val,by rw [List.length_map,← len]; exact v.1.isLt⟩ v.2
    refine this.trans ?_
    simp
  · change (pick (assemble (l.map D))[u.1] u.2).loc = U.loc (l[u.1.val],u.2)
    rw [row,loc _ (List.getElem_mem _)]
    rfl

end PWS.LKStar.Hughes.Eval
