import ProofsWithoutSyntax.LKStarDerivationUnitPlace
import ProofsWithoutSyntax.LKStarUnitDFNorm

/-! # Ordinary full LK with units and cuts

The phases work on derivations with literal axioms, the truth axiom and
one rule for disjunction. Ordinary full LK also has an identity for
every formula, also for ⊤ and ⊥, and the two default rules, which
introduce a disjunction from one of its sides. Here is its list syntax
with cuts and its translation.

An identity is expanded one connective at a time. A default rule becomes
a weakening followed by the disjunction rule. Every such step is typed,
is allowed under every context and changes no cut. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Derivation

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula
open PWS.LKStar.Units.Structural.Gentzen
open PWS.LKStar.Gentzen (Shuffle)
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Nice URule)
open PWS.LKStar.Units.Structural.Weak.Full (FPT FProves FGood idt NWalk)

/-- Derivations of ordinary full LK with Mix and cuts. The numbers and
the exchange words have the same meaning as in `Code`. -/
inductive Raw
  | one
  | ax (a : ℕ)
  | ident (A : Formula)
  | ex (s : Shuffle) (p : Raw)
  | wk (A : Formula) (p : Raw)
  | orL (B : Formula) (p : Raw)
  | orR (A : Formula) (p : Raw)
  | par (p : Raw)
  | ctr (p : Raw)
  | tensor (n : ℕ) (p q : Raw)
  | mix (n : ℕ) (p q : Raw)
  | cut (A : Formula) (p q : Raw)

namespace Raw

/-- The rules. The formula of `orL` is the missing right side, and the
formula of `orR` the missing left side. -/
inductive Judges (allow : Prop) : Raw → Seq → Prop
  | one : Judges allow .one [top]
  | ax (a : ℕ) : Judges allow (.ax a) [lit a false,lit a true]
  | ident (A : Formula) : Judges allow (.ident A) [A,A.dual]
  | ex (s : Shuffle) {p : Raw} {l : Seq} :
      Judges allow p l → Judges allow (.ex s p) (s.act l)
  | wk (A : Formula) {p : Raw} {l : Seq} :
      Judges allow p l → Judges allow (.wk A p) (A :: l)
  | orL (B : Formula) {p : Raw} {l : Seq} {A : Formula} :
      Judges allow p (A :: l) → Judges allow (.orL B p) (disj A B :: l)
  | orR (A : Formula) {p : Raw} {l : Seq} {B : Formula} :
      Judges allow p (B :: l) → Judges allow (.orR A p) (disj A B :: l)
  | par {p : Raw} {l : Seq} {A B : Formula} :
      Judges allow p (A :: B :: l) → Judges allow (.par p) (disj A B :: l)
  | ctr {p : Raw} {l : Seq} {A : Formula} :
      Judges allow p (A :: A :: l) → Judges allow (.ctr p) (A :: l)
  | tensor {p q : Raw} {l m : Seq} {A B : Formula} :
      Judges allow p (A :: l) → Judges allow q (B :: m) →
      Judges allow (.tensor l.length p q) (conj A B :: (l ++ m))
  | mix {p q : Raw} {l m : Seq} :
      Judges allow p l → Judges allow q m → Judges allow (.mix l.length p q) (l ++ m)
  | cut {p q : Raw} {l m : Seq} (A : Formula) :
      allow → Judges allow p (A :: l) → Judges allow q (A.dual :: m) →
      Judges allow (.cut A p q) (l ++ m)

abbrev Free := Judges False
abbrev LK := Judges True

variable {A B : Formula} {L M : Seq} {p q r : Raw} {a : Prop} {n : ℕ}

/-- The tree has a cut. -/
def cuts : Raw → ℕ
  | .one | .ax _ | .ident _ => 0
  | .ex _ p | .wk _ p | .orL _ p | .orR _ p | .par p | .ctr p => p.cuts
  | .tensor _ p q | .mix _ p q => p.cuts + q.cuts
  | .cut _ p q => p.cuts + q.cuts + 1

theorem Judges.admitCuts (h : p.Free L) : p.LK L := by
  induction h with
  | one => exact .one
  | ax a => exact .ax _
  | ident A => exact .ident A
  | ex s _ i => exact .ex s i
  | wk A _ i => exact .wk A i
  | orL B _ i => exact .orL B i
  | orR A _ i => exact .orR A i
  | par _ i => exact .par i
  | ctr _ i => exact .ctr i
  | tensor _ _ i j => exact .tensor i j
  | mix _ _ i j => exact .mix i j
  | cut _ b => cases b

/-! ## The translation -/

/-- Move the first entry behind the next two. -/
def roll : Shuffle := .seq .swap (.keep .swap)

@[simp] lemma roll_act {α : Type} (x y z : α) (l : List α) :
    roll.act (x::y::z::l) = y::z::x::l := rfl

@[simp] lemma roll_rev {α : Type} (x y z : α) (l : List α) :
    roll.rev.act (y::z::x::l) = x::y::z::l := rfl

/-- The identity on A from literal axioms and truth axioms. -/
def expand : Formula → Code
  | .top => .ex .swap (.wk bot .one)
  | .bot => .wk bot .one
  | lit a false => .ax a
  | lit a true => .ex .swap (.ax a)
  | conj A B => .ex .swap (.par (.ex roll (.tensor 1 (expand A) (expand B))))
  | disj A B => .par (.ex roll (.tensor 1 (.ex .swap (expand A)) (.ex .swap (expand B))))

/-- One rule for each rule of the given derivation, apart from the
expansions. -/
def code : Raw → Code
  | .one => .one
  | .ax a => .ax a
  | .ident A => expand A
  | .ex s p => .ex s p.code
  | .wk A p => .wk A p.code
  | .orL B p => .par (.ex .swap (.wk B p.code))
  | .orR A p => .par (.wk A p.code)
  | .par p => .par p.code
  | .ctr p => .ctr p.code
  | .tensor n p q => .tensor n p.code q.code
  | .mix n p q => .mix n p.code q.code
  | .cut A p q => .cut A p.code q.code

theorem expand_typed (A : Formula) : Judges a (.ident A) [A,A.dual] ∧
    Gentzen.Judges a (expand A) [A,A.dual] := by
  refine ⟨.ident A,?_⟩
  induction A with
  | top => exact .ex .swap (.wk bot .one)
  | bot => exact .wk bot .one
  | lit c b =>
    cases b with
    | false => exact .ax c
    | true => exact .ex .swap (.ax c)
  | conj A B i j =>
    have t := Gentzen.Judges.tensor (l:=[A.dual]) (m:=[B.dual]) i j
    exact .ex .swap (.par (.ex roll t))
  | disj A B i j =>
    have t := Gentzen.Judges.tensor (l:=[A]) (m:=[B]) (.ex .swap i) (.ex .swap j)
    exact .par (.ex roll t)

/-- **The translation is typed.** It has the same sequent, and it is cut
free if the given derivation is. -/
theorem Judges.code (h : p.Judges a L) : Gentzen.Judges a p.code L := by
  induction h with
  | one => exact .one
  | ax c => exact .ax c
  | ident A => exact (expand_typed A).2
  | ex s _ i => exact .ex s i
  | wk A _ i => exact .wk A i
  | orL B _ i => exact .par (.ex .swap (.wk B i))
  | orR A _ i => exact .par (.wk A i)
  | par _ i => exact .par i
  | ctr _ i => exact .ctr i
  | tensor _ _ i j => exact .tensor i j
  | mix _ _ i j => exact .mix i j
  | cut A b _ _ i j => exact .cut A b i j

/-! ## The cuts are the same -/

/-- The cuts with their formulas, in the notation of `Derivation.tags`. -/
def tags : Raw → List (Place × Formula)
  | .one | .ax _ | .ident _ => []
  | .ex _ p | .wk _ p | .orL _ p | .orR _ p | .par p | .ctr p => p.tags
  | .tensor _ p q | .mix _ p q => p.tags.map (under false) ++ q.tags.map (under true)
  | .cut A p q => ([],A) :: (p.tags.map (under false) ++ q.tags.map (under true))

lemma expand_tags (A : Formula) : Derivation.tags (expand A) = [] := by
  induction A with
  | top | bot => rfl
  | lit c b => cases b <;> rfl
  | conj A B i j | disj A B i j => simp [expand,i,j]

/-- **The translation keeps every cut** with its name and its formula. -/
theorem tags_code (p : Raw) : Derivation.tags p.code = p.tags := by
  induction p with
  | one | ax => rfl
  | ident A => exact expand_tags A
  | ex _ _ i | wk _ _ i | orL _ _ i | orR _ _ i | par _ i | ctr _ i =>
    simpa [code,tags] using i
  | tensor _ _ _ i j | mix _ _ _ i j | cut _ _ _ i j => simp [code,tags,i,j]

lemma tags_length (p : Raw) : p.tags.length = p.cuts := by
  induction p with
  | one | ax | ident => rfl
  | ex _ _ i | wk _ _ i | orL _ _ i | orR _ _ i | par _ i | ctr _ i => exact i
  | tensor _ _ _ i j | mix _ _ _ i j | cut _ _ _ i j => simp [tags,cuts,i,j]

theorem cuts_code (p : Raw) : p.code.cuts = p.cuts := by
  rw [← tags_length,← tags_code,← places_length,← tags_places,List.length_map]

theorem Judges.free_iff (h : p.LK L) : p.Free L ↔ p.cuts = 0 := by
  constructor
  · exact fun f => (cuts_code p).symm.trans f.code.zero
  intro z
  induction h with
  | one => exact .one
  | ax a => exact .ax _
  | ident A => exact .ident A
  | ex s _ i => exact .ex s (i z)
  | wk A _ i => exact .wk A (i z)
  | orL B _ i => exact .orL B (i z)
  | orR A _ i => exact .orR A (i z)
  | par _ i => exact .par (i z)
  | ctr _ i => exact .ctr (i z)
  | tensor _ _ i j =>
    obtain ⟨u,v⟩ := Nat.add_eq_zero_iff.mp z
    exact .tensor (i u) (j v)
  | mix _ _ i j =>
    obtain ⟨u,v⟩ := Nat.add_eq_zero_iff.mp z
    exact .mix (i u) (j v)
  | cut => cases z

end Raw

/-! ## Derivations of the smaller syntax are ordinary derivations -/

/-- The inclusion of the syntax of the phases. -/
def raw : Code → Raw
  | .one => .one
  | .ax a => .ax a
  | .ex s p => .ex s (raw p)
  | .wk A p => .wk A (raw p)
  | .par p => .par (raw p)
  | .ctr p => .ctr (raw p)
  | .tensor n p q => .tensor n (raw p) (raw q)
  | .mix n p q => .mix n (raw p) (raw q)
  | .cut A p q => .cut A (raw p) (raw q)

@[simp] lemma raw_code (p : Code) : (raw p).code = p := by
  induction p with
  | one | ax => rfl
  | _ => simp only [raw,Raw.code, *]

theorem raw_judges {a : Prop} {p : Code} {L : Seq} :
    (raw p).Judges a L ↔ Judges a p L := by
  refine ⟨fun h => raw_code p ▸ h.code,fun h => ?_⟩
  induction h with
  | one => exact .one
  | ax c => exact .ax c
  | ex s _ i => exact .ex s i
  | wk A _ i => exact .wk A i
  | par _ i => exact .par i
  | ctr _ i => exact .ctr i
  | tensor _ _ i j => exact .tensor i j
  | mix _ _ i j => exact .mix i j
  | cut A b _ _ i j => exact .cut A b i j

namespace Raw

variable {A B : Formula} {L M : Seq} {p q r : Raw}

/-! ## A typed path of expansions -/

/-- One expansion at any place of a derivation of L. The premises beside
it are arbitrary derivations with cuts. -/
inductive Unfold : Seq → Raw → Raw → Prop
  | top : Unfold [Formula.top,Formula.bot] (.ident Formula.top) (.ex .swap (.wk Formula.bot .one))
  | bot : Unfold [Formula.bot,Formula.top] (.ident Formula.bot) (.wk Formula.bot .one)
  | pos (a : ℕ) : Unfold [lit a false,lit a true] (.ident (lit a false)) (.ax a)
  | neg (a : ℕ) : Unfold [lit a true,lit a false] (.ident (lit a true)) (.ex .swap (.ax a))
  | conj (A B : Formula) : Unfold [conj A B,disj A.dual B.dual] (.ident (conj A B))
      (.ex .swap (.par (.ex roll (.tensor 1 (.ident A) (.ident B)))))
  | disj (A B : Formula) : Unfold [disj A B,conj A.dual B.dual] (.ident (disj A B))
      (.par (.ex roll (.tensor 1 (.ex .swap (.ident A)) (.ex .swap (.ident B)))))
  | orL (B : Formula) {p : Raw} {A : Formula} {L : Seq} : p.LK (A::L) →
      Unfold (Formula.disj A B::L) (.orL B p) (.par (.ex .swap (.wk B p)))
  | orR (A : Formula) {p : Raw} {B : Formula} {L : Seq} : p.LK (B::L) →
      Unfold (Formula.disj A B::L) (.orR A p) (.par (.wk A p))
  | ex (s : Shuffle) {p q : Raw} {L : Seq} : Unfold L p q → Unfold (s.act L) (.ex s p) (.ex s q)
  | wk (A : Formula) {p q : Raw} {L : Seq} : Unfold L p q → Unfold (A::L) (.wk A p) (.wk A q)
  | par {p q : Raw} {A B : Formula} {L : Seq} : Unfold (A::B::L) p q →
      Unfold (Formula.disj A B::L) (.par p) (.par q)
  | ctr {p q : Raw} {A : Formula} {L : Seq} : Unfold (A::A::L) p q →
      Unfold (A::L) (.ctr p) (.ctr q)
  | tensorL {p q r : Raw} {A B : Formula} {L M : Seq} : Unfold (A::L) p q → r.LK (B::M) →
      Unfold (Formula.conj A B::(L ++ M)) (.tensor L.length p r) (.tensor L.length q r)
  | tensorR {p q r : Raw} {A B : Formula} {L M : Seq} : r.LK (A::L) → Unfold (B::M) p q →
      Unfold (Formula.conj A B::(L ++ M)) (.tensor L.length r p) (.tensor L.length r q)
  | mixL {p q r : Raw} {L M : Seq} : Unfold L p q → r.LK M →
      Unfold (L ++ M) (.mix L.length p r) (.mix L.length q r)
  | mixR {p q r : Raw} {L M : Seq} : r.LK L → Unfold M p q →
      Unfold (L ++ M) (.mix L.length r p) (.mix L.length r q)
  | cutL {p q r : Raw} {A : Formula} {L M : Seq} : Unfold (A::L) p q → r.LK (A.dual::M) →
      Unfold (L ++ M) (.cut A p r) (.cut A q r)
  | cutR {p q r : Raw} {A : Formula} {L M : Seq} : r.LK (A::L) → Unfold (A.dual::M) p q →
      Unfold (L ++ M) (.cut A r p) (.cut A r q)

/-- Both ends of an expansion are derivations of the same sequent. -/
theorem Unfold.typed (h : Unfold L p q) : p.LK L ∧ q.LK L := by
  induction h with
  | top => exact ⟨.ident _,.ex .swap (.wk _ .one)⟩
  | bot => exact ⟨.ident _,.wk _ .one⟩
  | pos a => exact ⟨.ident _,.ax a⟩
  | neg a => exact ⟨.ident _,.ex .swap (.ax a)⟩
  | conj A B =>
    have t := Judges.tensor (allow:=True) (l:=[A.dual]) (m:=[B.dual]) (.ident A) (.ident B)
    exact ⟨.ident (.conj A B),.ex .swap (.par (.ex roll t))⟩
  | disj A B =>
    have t := Judges.tensor (allow:=True) (l:=[A]) (m:=[B])
      (.ex .swap (.ident A)) (.ex .swap (.ident B))
    exact ⟨.ident (.disj A B),.par (.ex roll t)⟩
  | orL B h => exact ⟨.orL B h,.par (.ex .swap (.wk B h))⟩
  | orR A h => exact ⟨.orR A h,.par (.wk A h)⟩
  | ex s _ i => exact ⟨.ex s i.1,.ex s i.2⟩
  | wk A _ i => exact ⟨.wk A i.1,.wk A i.2⟩
  | par _ i => exact ⟨.par i.1,.par i.2⟩
  | ctr _ i => exact ⟨.ctr i.1,.ctr i.2⟩
  | tensorL _ h i => exact ⟨.tensor i.1 h,.tensor i.2 h⟩
  | tensorR h _ i => exact ⟨.tensor h i.1,.tensor h i.2⟩
  | mixL _ h i => exact ⟨.mix i.1 h,.mix i.2 h⟩
  | mixR h _ i => exact ⟨.mix h i.1,.mix h i.2⟩
  | cutL _ h i => exact ⟨.cut _ trivial i.1 h,.cut _ trivial i.2 h⟩
  | cutR h _ i => exact ⟨.cut _ trivial h i.1,.cut _ trivial h i.2⟩

/-- An expansion keeps every cut with its name and its formula. -/
theorem Unfold.tags (h : Unfold L p q) : p.tags = q.tags := by
  induction h with
  | top | bot | pos | neg | conj | disj | orL | orR => rfl
  | _ => simp only [Raw.tags, *]

/-- An expansion does not change the translation. -/
theorem Unfold.code (h : Unfold L p q) : p.code = q.code := by
  induction h with
  | top | bot | pos | neg | conj | disj | orL | orR => rfl
  | _ => simp only [Raw.code, *]

/-- Finitely many expansions. -/
abbrev Unfolds (L : Seq) := Relation.ReflTransGen (Unfold L)

lemma Unfolds.lift {f : Raw → Raw} (g : ∀ {p q}, Unfold L p q → Unfold M (f p) (f q))
    (h : Unfolds L p q) : Unfolds M (f p) (f q) := Relation.ReflTransGen.lift f (fun _ _ e => g e) _ _ h

lemma unfold_ident (A : Formula) : Unfolds [A,A.dual] (.ident A) (raw (expand A)) := by
  induction A with
  | top => exact .single .top
  | bot => exact .single .bot
  | lit a b =>
    cases b with
    | false => exact .single (.pos a)
    | true => exact .single (.neg a)
  | conj A B i j =>
    have t := raw_judges.mpr (expand_typed (a:=True) A).2
    refine .head (.conj A B) ?_
    refine Unfolds.lift (L:=[Formula.disj A.dual B.dual,Formula.conj A B]) (.ex .swap)
      (Unfolds.lift .par (Unfolds.lift (L:=Formula.conj A B::([A.dual] ++ [B.dual])) (.ex roll) ?_))
    exact (Unfolds.lift (fun h => .tensorL h (.ident B)) i).trans
      (Unfolds.lift (fun h => .tensorR t h) j)
  | disj A B i j =>
    have t := raw_judges.mpr (expand_typed (a:=True) A).2
    refine .head (.disj A B) ?_
    refine Unfolds.lift .par (Unfolds.lift
      (L:=Formula.conj A.dual B.dual::([A] ++ [B])) (.ex roll) ?_)
    have i' := Unfolds.lift (L:=[A,A.dual]) (.ex .swap) i
    have j' := Unfolds.lift (L:=[B,B.dual]) (.ex .swap) j
    exact (Unfolds.lift (fun h => .tensorL h (.ex .swap (.ident B))) i').trans
      (Unfolds.lift (fun h => .tensorR (.ex .swap t) h) j')

/-- **The given derivation reaches its translation by typed expansions**,
and all of them keep all cuts. -/
theorem unfolds (h : p.LK L) : Unfolds L p (raw p.code) := by
  induction h with
  | one | ax => exact .refl
  | ident A => exact unfold_ident A
  | ex s _ i => exact i.lift (.ex s)
  | wk A _ i => exact i.lift (.wk A)
  | orL B h i =>
    exact .head (.orL B h) (Unfolds.lift .par (Unfolds.lift (.ex .swap) (i.lift (.wk B))))
  | orR A h i => exact .head (.orR A h) (Unfolds.lift .par (i.lift (.wk A)))
  | par _ i => exact i.lift .par
  | ctr _ i => exact i.lift .ctr
  | tensor h g i j =>
    have t := raw_judges.mpr h.code
    exact (Unfolds.lift (fun e => .tensorL e g) i).trans
      (Unfolds.lift (fun e => .tensorR t e) j)
  | mix h g i j =>
    have t := raw_judges.mpr h.code
    exact (Unfolds.lift (fun e => .mixL e g) i).trans (Unfolds.lift (fun e => .mixR t e) j)
  | cut A _ h g i j =>
    have t := raw_judges.mpr h.code
    exact (Unfolds.lift (fun e => .cutL e g) i).trans (Unfolds.lift (fun e => .cutR t e) j)

end Raw

end PWS.LKStar.Units.Structural.Derivation
