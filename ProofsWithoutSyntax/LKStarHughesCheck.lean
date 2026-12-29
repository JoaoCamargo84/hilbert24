import ProofsWithoutSyntax.LKStarHughesDerive
import ProofsWithoutSyntax.LKStarHughesThread

/-!
# Checked derivations and cuts

`check` computes the conclusion of a derivation as a list. Contexts, frames and the
formulas at the cuts are checked on these lists.
-/

noncomputable section

namespace PWS.LKStar.Hughes.Eval

open PWS.LKStar.Formula
open Perm (Addr ASeq PT)

/-! ## Contexts as lists -/

/-- Roots by their codes. -/
abbrev Ctx := List (ℕ × Formula)

variable {G H : Ctx} {c d i j : ℕ} {A B C : Formula} {x z : Addr} {Γ Δ : ASeq}

def find (c : ℕ) (G : Ctx) : Option Formula :=
  List.rec none (fun r _ k => cond (Nat.beq r.1 c) (some r.2) k) G

def drop (c : ℕ) (G : Ctx) : Ctx := sift (fun r => cond (Nat.beq r.1 c) false true) G

def seqOf (G : Ctx) : ASeq := fun z => find (code z) G

lemma find_cons {r : ℕ × Formula} : find c (r :: G) = if r.1 = c then some r.2 else find c G := by
  change cond (Nat.beq r.1 c) _ _ = _
  by_cases h : r.1 = c
  · rw [beq_iff.mpr h,ite_eq_left h]; rfl
  · rw [beq_false.mpr h,ite_eq_right h]; rfl

lemma find_app : find c (app G H) = (find c G).or (find c H) := by
  rw [app_eq]
  induction G with
  | nil => rfl
  | cons r G ih =>
    rw [List.cons_append,find_cons,find_cons,ih]
    split_ifs <;> rfl

lemma find_drop : find d (drop c G) = if d = c then none else find d G := by
  unfold drop
  rw [sift_eq]
  induction G with
  | nil => split_ifs <;> rfl
  | cons r G ih =>
    by_cases h : r.1 = c
    · rw [List.filter_cons_of_neg (by rw [beq_iff.mpr h]; simp),ih,find_cons]
      by_cases k : d = c
      · rw [ite_eq_left k,ite_eq_left k]
      · rw [ite_eq_right k,ite_eq_right k,ite_eq_right fun e => k (e.symm.trans h)]
    · rw [List.filter_cons_of_pos (by rw [beq_false.mpr h]; rfl),find_cons,find_cons,ih]
      by_cases k : d = c
      · rw [ite_eq_left k,ite_eq_left k,ite_eq_right fun e => h (e.trans k)]
      · rw [ite_eq_right k,ite_eq_right k]

lemma find_mem (h : find c G ≠ none) : ∃ r ∈ G, r.1 = c := by
  induction G with
  | nil => exact (h rfl).elim
  | cons r G ih =>
    rw [find_cons] at h
    split_ifs at h with e
    · exact ⟨r,List.mem_cons_self ..,e⟩
    · obtain ⟨s,m,e⟩ := ih h
      exact ⟨s,List.mem_cons_of_mem _ m,e⟩

lemma seqOf_dec : seqOf G (dec c) = find c G := by unfold seqOf; rw [code_dec]

lemma code_iff : code x = code z ↔ x = z := code_bijective.injective.eq_iff

lemma code_low : low (code x) = code (0 :: x) := by
  rw [← code_dec (low (code x)),dec_low,dec_code]

lemma code_high : high (code x) = code (1 :: x) := by
  rw [← code_dec (high (code x)),dec_high,dec_code]

lemma code_two : two (code x) = code (2 :: x) := by
  rw [← code_dec (two (code x)),dec_two,dec_code]

lemma code_three : three (code x) = code (3 :: x) := by
  rw [← code_dec (three (code x)),dec_three,dec_code]

/-- Equality of formulas. -/
def eqv : Formula → Formula → Bool
  | .lit x s, .lit y t => cond (Nat.beq x y) (cond s t (cond t false true)) false
  | .conj A B, .conj C D => cond (eqv A C) (eqv B D) false
  | .disj A B, .disj C D => cond (eqv A C) (eqv B D) false
  | _, _ => false

lemma eqv_iff : eqv A B = true ↔ A = B := by
  induction A generalizing B with
  | lit x s =>
    cases B with
    | lit y t =>
      change cond (Nat.beq x y) _ _ = true ↔ _
      by_cases h : x = y
      · subst h
        rw [beq_iff.mpr rfl]
        cases s <;> cases t <;> simp
      · rw [beq_false.mpr h]; simp [h]
    | conj | disj => exact ⟨fun h => (Bool.false_ne_true h).elim,fun h => nomatch h⟩
  | conj A A' i j =>
    cases B with
    | conj B B' =>
      change cond (eqv A B) (eqv A' B') false = true ↔ _
      rw [Formula.conj.injEq,← i,← j]
      cases eqv A B <;> simp
    | lit | disj => exact ⟨fun h => (Bool.false_ne_true h).elim,fun h => nomatch h⟩
  | disj A A' i j =>
    cases B with
    | disj B B' =>
      change cond (eqv A B) (eqv A' B') false = true ↔ _
      rw [Formula.disj.injEq,← i,← j]
      cases eqv A B <;> simp
    | lit | conj => exact ⟨fun h => (Bool.false_ne_true h).elim,fun h => nomatch h⟩

/-- No root occurs in both contexts. -/
def separate (G H : Ctx) : Bool := every (fun r => (find r.1 H).isNone) G

lemma separate_spec (h : separate G H = true) (c : ℕ) : find c G = none ∨ find c H = none := by
  unfold separate at h
  rw [every_eq] at h
  by_cases k : find c G = none
  · exact .inl k
  · obtain ⟨r,m,rfl⟩ := find_mem k
    exact .inr (Option.isNone_iff_eq_none.mp (h r m))

/-! ## Derivations -/

def unary (f : Formula → Formula → Option Formula) (c i j : ℕ) (G : Ctx) : Option Ctx :=
  match find i G, find j G, find c G with
  | some A, some B, none => (f A B).map fun C => (c,C) :: drop i (drop j G)
  | _, _, _ => none

def binary (c : ℕ) (G H : Ctx) : Option Ctx :=
  match find (low c) G, find (high c) H, find c G, find c H with
  | some A, some B, none, none => cond (separate G H)
      (some ((c,conj A B) :: app (drop (low c) G) (drop (high c) H))) none
  | _, _, _, _ => none

/-- The conclusion of a derivation without Mix and default rules, if it is well-formed. -/
def check : PT → Option Ctx
  | .ax p q a => cond (Nat.beq (code p) (code q)) none
      (some [(code p,lit a false),(code q,lit a true)])
  | .un .or₂ x t => (check t).bind (unary (fun A B => some (disj A B)) (code x) (low (code x))
      (high (code x)))
  | .un .ctr x t => (check t).bind (unary (fun A B => cond (eqv B A)
      (cond (Perm.contractible A) (some A) none) none) (code x) (two (code x)) (three (code x)))
  | .and x t u => (check t).bind fun G => (check u).bind fun H => binary (code x) G H
  | _ => none

lemma unary_spec {f : Formula → Formula → Option Formula} (h : unary f c i j G = some H) :
    ∃ A B C, find i G = some A ∧ find j G = some B ∧ find c G = none ∧ f A B = some C ∧
      H = (c,C) :: drop i (drop j G) := by
  unfold unary at h
  split at h
  · obtain ⟨C,k,rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_,_,C,‹_›,‹_›,‹_›,k,rfl⟩
  · cases h

lemma binary_spec {K : Ctx} (h : binary c G H = some K) :
    ∃ A B, find (low c) G = some A ∧ find (high c) H = some B ∧ find c G = none ∧
      find c H = none ∧ separate G H = true ∧
      K = (c,conj A B) :: app (drop (low c) G) (drop (high c) H) := by
  unfold binary at h
  split at h
  · cases k : separate G H <;> rw [k] at h
    · cases h
    · exact ⟨_,_,‹_›,‹_›,‹_›,‹_›,rfl,(Option.some.inj h).symm⟩
  · cases h

lemma concl_unary {r : Perm.URule} {t : PT} {a b : ℕ} (dig : r.digits = [a,b])
    (e : t.concl = seqOf G) (s : r.seq x t.concl = some C) : (PT.un r x t).concl =
      seqOf ((code x,C) :: drop (code (a :: x)) (drop (code (b :: x)) G)) := by
  funext z
  change (if z = x then r.seq x t.concl else if z ∈ r.digits.map (· :: x) then none
    else t.concl z) = find (code z) _
  rw [s,dig,e,find_cons,find_drop,find_drop]
  simp only [code_iff,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false,
    eq_comm (a:=x)]
  by_cases zx : z = x
  · rw [ite_eq_left zx,ite_eq_left zx]
  rw [ite_eq_right zx,ite_eq_right zx]
  by_cases za : z = a :: x
  · rw [ite_eq_left (.inl za),ite_eq_left za]
  by_cases zb : z = b :: x
  · rw [ite_eq_left (.inr zb),ite_eq_right za,ite_eq_left zb]
  · rw [ite_eq_right (not_or_intro za zb),ite_eq_right za,ite_eq_right zb]; rfl

/-- A checked derivation is well-formed, and its conclusion is the computed one. -/
theorem check_spec {t : PT} (h : check t = some G) : t.WF ∧ Basic t ∧ t.concl = seqOf G := by
  induction t generalizing G with
  | ax p q a =>
    change cond (Nat.beq (code p) (code q)) _ _ = _ at h
    by_cases e : code p = code q
    · rw [beq_iff.mpr e] at h; cases h
    · rw [beq_false.mpr e] at h
      obtain rfl := Option.some.inj h
      refine ⟨fun k => e (congrArg code k),trivial,funext fun z => ?_⟩
      change (if z = p then _ else if z = q then _ else _) = find (code z) _
      rw [find_cons,find_cons]
      simp only [code_iff,eq_comm (a:=p),eq_comm (a:=q)]
      rfl
  | un r x t ih =>
    cases r with
    | or₀ | or₁ => cases h
    | or₂ =>
      obtain ⟨K,k,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨w,b,e⟩ := ih k
      obtain ⟨A,B,C,ha,hb,hc,s,rfl⟩ := unary_spec h
      obtain rfl := Option.some.inj s
      rw [code_low,code_high] at *
      have s : Perm.URule.or₂.seq x t.concl = some (disj A B) := by
        rw [e]
        have ha : seqOf K (0 :: x) = some A := ha
        have hb : seqOf K (1 :: x) = some B := hb
        simp only [Perm.URule.seq,ha,hb]
      exact ⟨⟨w,by rw [s]; simp,by rw [e]; exact hc⟩,b,concl_unary rfl e s⟩
    | ctr =>
      obtain ⟨K,k,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨w,b,e⟩ := ih k
      obtain ⟨A,B,C,ha,hb,hc,s,rfl⟩ := unary_spec h
      rw [code_two,code_three] at *
      have s : Perm.URule.ctr.seq x t.concl = some C := by
        rw [e]
        have ha : seqOf K (2 :: x) = some A := ha
        have hb : seqOf K (3 :: x) = some B := hb
        simp only [Perm.URule.seq,ha,hb]
        cases e₁ : eqv B A <;> rw [e₁] at s
        · cases s
        cases e₂ : Perm.contractible A <;> rw [e₂] at s
        · cases s
        rw [ite_eq_left ⟨eqv_iff.mp e₁,rfl⟩]
        exact s
      exact ⟨⟨w,by rw [s]; simp,by rw [e]; exact hc⟩,b,concl_unary rfl e s⟩
  | and x t u i j =>
    obtain ⟨K,k,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨L,l,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w,b,e⟩ := i k
    obtain ⟨w',b',e'⟩ := j l
    obtain ⟨A,B,ha,hb,hc,hc',s,rfl⟩ := binary_spec h
    rw [code_low,code_high] at *
    have dis : Perm.Disj (seqOf K) (seqOf L) := fun z => separate_spec s (code z)
    have ha : seqOf K (0 :: x) = some A := ha
    have hb : seqOf L (1 :: x) = some B := hb
    have na : seqOf L (0 :: x) = none := (dis _).resolve_left (by rw [ha]; simp)
    have nb : seqOf K (1 :: x) = none := (dis _).resolve_right (by rw [hb]; simp)
    refine ⟨⟨w,w',?_,?_,?_,?_,?_⟩,⟨b,b'⟩,funext fun z => ?_⟩
    · rw [e,ha]; simp
    · rw [e',hb]; simp
    · rw [e]; exact hc
    · rw [e']; exact hc'
    · rw [e,e']; exact dis
    · change (if z = x then Perm.andV conj x t.concl u.concl else if z = 0 :: x then none else
        if z = 1 :: x then none else (t.concl z).or (u.concl z)) = find (code z) _
      rw [e,e',find_cons,find_app,find_drop,find_drop]
      simp only [code_iff,eq_comm (a:=x)]
      by_cases zx : z = x
      · rw [ite_eq_left zx,ite_eq_left zx]
        simp only [Perm.andV,ha,hb]
      rw [ite_eq_right zx,ite_eq_right zx]
      by_cases za : z = 0 :: x
      · rw [ite_eq_left za,ite_eq_left za,ite_eq_right (by rw [za]; simp)]
        exact (congrArg (fun z => seqOf L z) za ▸ na).symm
      by_cases zb : z = 1 :: x
      · rw [ite_eq_right za,ite_eq_left zb,ite_eq_right za,ite_eq_left zb]
        have : find (code z) K = none := (congrArg (fun z => seqOf K z) zb).trans nb
        rw [this]; rfl
      · rw [ite_eq_right za,ite_eq_right zb,ite_eq_right za,ite_eq_right zb]; rfl
  | mix => cases h

/-! ## Contexts with short addresses -/

/-- The code of an address [n] with n < 8. -/
def digit (c : ℕ) : Bool := someOf (fun n => Nat.beq (code [n]) c) [0,1,2,3,4,5,6,7]

def flat (G : Ctx) : Bool := every (fun r => digit r.1) G

lemma flat_spec (h : flat G = true) (k : seqOf G z ≠ none) : ∃ n, z = [n] := by
  unfold flat at h
  rw [every_eq] at h
  obtain ⟨r,m,e⟩ := find_mem k
  have := h r m
  unfold digit at this
  rw [someOf_eq] at this
  obtain ⟨n,_,l⟩ := this
  exact ⟨n,(code_iff.mp ((beq_iff.mp l).trans e)).symm⟩

lemma flat_incomp (h : flat G = true) : Perm.Incomp (seqOf G) := by
  intro x y a b e
  obtain ⟨n,rfl⟩ := flat_spec h a
  obtain ⟨m,rfl⟩ := flat_spec h b
  exact e.eq_of_length rfl

lemma flat_clear {n : ℕ} (h : flat G = true) (k : find (code [n]) G = none) :
    Clear (seqOf G) (dec (code [n])) := by
  rw [dec_code]
  intro z m s
  obtain ⟨l,rfl⟩ := flat_spec h m
  obtain rfl : n = l := by simpa using s.eq_of_length rfl
  exact m k

lemma seqOf_finite (G : Ctx) : (Image.rootsOf (seqOf G)).Finite := by
  refine ((G.map fun r => dec r.1).toFinset.finite_toSet).subset fun z m => ?_
  obtain ⟨r,k,e⟩ := find_mem (c:=code z) m
  simp only [List.coe_toFinset,List.mem_map,Set.mem_ofPred_eq]
  exact ⟨r,k,by rw [e,dec_code]⟩

/-! ## The residual context -/

/-- What is left of Γ and Δ when the roots i and j are cut. -/
def residue (Γ Δ : ASeq) (i j : Addr) : ASeq := fun z =>
  (if z = i then none else Γ z).or (if z = j then none else Δ z)

lemma residue_frame {i j : Addr} (a : Γ i = some A) (b : Δ j = some A.dual)
    (d : ∀ z, z ≠ i → z ≠ j → Γ z = none ∨ Δ z = none) :
    Compound.Frame Γ Δ (residue Γ Δ i j) i j A := by
  refine ⟨a,b,fun {z} h k => ?_,fun {z} h k => ?_,fun {z} h k l m => ?_,fun {z} h => ?_⟩
  · obtain ⟨B,e⟩ := Option.ne_none_iff_exists'.mp k
    unfold residue; rw [ite_eq_right h,e]; rfl
  · have : (if z = i then none else Γ z) = none := by
      by_cases e : z = i
      · exact ite_eq_left e
      · rw [ite_eq_right e]; exact (d z e h).resolve_right k
    unfold residue; rw [this,ite_eq_right h]; rfl
  · exact (d z h l).elim k m
  · unfold residue at h
    by_cases e : z = i
    · by_cases e' : z = j
      · rw [ite_eq_left e,ite_eq_left e'] at h; exact (h rfl).elim
      · rw [ite_eq_left e,ite_eq_right e'] at h; exact .inr ⟨e',h⟩
    · by_cases k : Γ z = none
      · rw [ite_eq_right e,k] at h
        by_cases e' : z = j
        · rw [ite_eq_left e'] at h; exact (h rfl).elim
        · rw [ite_eq_right e'] at h; exact .inr ⟨e',h⟩
      · exact .inl ⟨e,k⟩

def remain (i j : ℕ) (G H : Ctx) : Ctx := app (drop i G) (drop j H)

lemma residue_eq : residue (seqOf G) (seqOf H) (dec i) (dec j) = seqOf (remain i j G H) := by
  funext z
  unfold residue remain seqOf
  rw [find_app,find_drop,find_drop]
  have k (c : ℕ) : code z = c ↔ z = dec c := by rw [← dec_inj,dec_code]
  simp only [k]

lemma remain_apart (h : separate (drop i G) (drop j H) = true) (z : Addr) (a : z ≠ dec i)
    (b : z ≠ dec j) : seqOf G z = none ∨ seqOf H z = none := by
  have := separate_spec h (code z)
  have k {c : ℕ} (n : z ≠ dec c) : code z ≠ c := fun e => n (by rw [← e,dec_code])
  rwa [find_drop,find_drop,ite_eq_right (k a),ite_eq_right (k b)] at this

/-! ## Formulas at all roots -/

/-- The formulas in the list, by code. -/
def look (L : Ctx) (c : ℕ) : Formula :=
  List.rec (lit 0 false) (fun r _ k => cond (Nat.beq r.1 c) r.2 k) L

def forms (F : ℕ → Formula) (G : Ctx) : Bool := every (fun r => eqv r.2 (F r.1)) G

lemma forms_spec {F : ℕ → Formula} (h : forms F G = true) : Forms (seqOf G) (spell F) := by
  intro z A k
  unfold forms at h
  rw [every_eq] at h
  change find (code z) G = some A at k
  change A = F (code z)
  induction G with
  | nil => cases k
  | cons r G ih =>
    rw [List.forall_mem_cons] at h
    rw [find_cons] at k
    split_ifs at k with e
    · cases k; rw [← e]; exact eqv_iff.mp h.1
    · exact ih h.2 k

/-- `Cuts` for the kernel. -/
def cuts (F : ℕ → Formula) : Formula → ℕ → Bool
  | .lit x s, c => eqv (F c) (conj (lit x s) (lit x !s))
  | .conj A B, c => cond (eqv (F c) (conj (conj A B) (disj A.dual B.dual)))
      (cond (cuts F A (low c)) (cuts F B (high c)) false) false
  | .disj A B, c => cond (eqv (F c) (conj (disj A B) (conj A.dual B.dual)))
      (cond (cuts F A (low c)) (cuts F B (high c)) false) false

lemma cuts_spec {F : ℕ → Formula} (h : cuts F A c = true) : Cuts F A c := by
  have split {a b c : Bool} (h : cond a (cond b c false) false = true) :
      a = true ∧ b = true ∧ c = true := by
    cases a <;> cases b <;> cases c <;> simp_all
  induction A generalizing c with
  | lit => exact eqv_iff.mp h
  | conj A B i j | disj A B i j =>
    obtain ⟨a,b,c⟩ := split h
    exact ⟨eqv_iff.mp a,i b,j c⟩

end PWS.LKStar.Hughes.Eval
