import ProofsWithoutSyntax.LKStarUnitMFFull
import ProofsWithoutSyntax.LKStarUnitDFreeF
import ProofsWithoutSyntax.LKStarUnitDFAgree
import ProofsWithoutSyntax.LKStarUnitEAddress

/-!
# Finite families of ordinary schemes with units

The definitions of `LKStarNTransport`, `LKStarNStep` and `LKStarN2Schemes` for the full calculus
with ⊤ and ⊥. A scheme has no marks and its holes move by transport. The generators are the 24
permutations, the expansions of identities, binary distribution and the erasure rules, now also
at the constants.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Weak.Full

open PWS.LKStar.Units.UnitFree (formula)
open PWS.LKStar.Units PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm

def Context.MarkFree : Context → Prop
  | .hole => True
  | .wk _ _ C | .un _ _ C => C.MarkFree
  | .andL _ C q | .mixL C q => C.MarkFree ∧ q.MarkFree
  | .andR _ p C | .mixR p C => p.MarkFree ∧ C.MarkFree
  | .mark .. => False

/-! ## Open derivations -/

/-- Open derivations without marks. A hole carries its index and, for a moved copy, the map
that transports its roots. -/
inductive OT where
  | hole (i : ℕ) (f : Option (Addr → Addr))
  | one (p : Addr)
  | ax (p q : Addr) (n : ℕ)
  | ident (p q : Addr) (A : Formula)
  | un (r : URule) (x : Addr) (t : OT)
  | and (x : Addr) (t u : OT)
  | mix (t u : OT)
  | wk (x : Addr) (A : Formula) (t : OT)
  | star

namespace OT

def fill (θ : ℕ → FPT) : OT → FPT
  | .hole i none => θ i
  | .hole i (some f) => transport f (θ i)
  | .one p => .one p
  | .ax p q n => .ax p q n
  | .ident p q A => .ident p q A
  | .un r x t => .un r x (t.fill θ)
  | .and x t u => .and x (t.fill θ) (u.fill θ)
  | .mix t u => .mix (t.fill θ) (u.fill θ)
  | .wk x A t => .wk x A (t.fill θ)
  | .star => .star

/-- The number of rule instances. Holes and `∗` are not rule instances. -/
def rules : OT → ℕ
  | .hole .. | .star => 0
  | .one _ | .ax .. | .ident .. => 1
  | .un _ _ t | .wk _ _ t => t.rules + 1
  | .and _ t u | .mix t u => t.rules + u.rules + 1

def holes : OT → List (ℕ × Option (Addr → Addr))
  | .hole i f => [(i, f)]
  | .one _ | .ax .. | .ident .. | .star => []
  | .un _ _ t | .wk _ _ t => t.holes
  | .and _ t u | .mix t u => t.holes ++ u.holes

def idx (t : OT) : List ℕ := t.holes.map Prod.fst

/-- Each hole is used once, in place. -/
def InPlace (t : OT) : Prop := t.idx.Nodup ∧ ∀ h ∈ t.holes, h.2 = none

end OT

/-- The number of conclusion occurrences of a derivation. -/
def FPT.width (t : FPT) : ℕ := ((candidates t).filter (fun z => t.concl z ≠ none)).card

/-! ## Schemes -/

/-- A sound ordinary scheme with units, given by its legal instances. The fields are those of
`PWS.LKStar.Weak.Full.Scheme`. -/
structure Scheme where
  Param : Type
  size : ℕ
  lhs : Param → OT
  rhs : Param → OT
  ctxVar : Param → ℕ → Prop
  explicit : Param → ℕ → ℕ
  Fills : Param → (ℕ → FPT) → Prop
  lhs_inPlace : ∀ π, (lhs π).InPlace
  lhs_rules : ∀ π, (lhs π).rules ≤ size
  rhs_rules : ∀ π, (rhs π).rules ≤ size
  explicit_le : ∀ π i, explicit π i ≤ size
  rhs_idx : ∀ π, ∀ i ∈ (rhs π).idx, i ∈ (lhs π).idx
  linear : ∀ π, ∀ i ∈ (lhs π).idx, ctxVar π i → i ∈ (rhs π).idx
  width_fill : ∀ π θ, Fills π θ → ∀ i ∈ (lhs π).idx, ¬ ctxVar π i → (θ i).width ≤ explicit π i
  transport_map : ∀ π θ, Fills π θ → ∀ i f, (i, some f) ∈ (rhs π).holes → TMap (θ i).concl f
  sound : ∀ π θ (C : Context), C.MarkFree → Fills π θ →
    FGood (C.plug ((lhs π).fill θ)) → FGood (C.plug ((rhs π).fill θ)) →
    (C.plug ((lhs π).fill θ)).concl = (C.plug ((rhs π).fill θ)).concl →
    Iso (C.plug ((lhs π).fill θ)) (C.plug ((rhs π).fill θ))

/-- An application of a scheme in any context. -/
def Scheme.Step (S : Scheme) (σ σ' : FPT) : Prop :=
  ∃ (π : S.Param) (θ : ℕ → FPT) (C : Context), S.Fills π θ ∧
    σ = C.plug ((S.lhs π).fill θ) ∧ σ' = C.plug ((S.rhs π).fill θ) ∧
    FGood σ ∧ FGood σ' ∧ σ.concl = σ'.concl

/-! ## The generators -/

/-- An identity on a formula that is not a literal, in either direction. -/
def idAt (x y : Addr) (C : Formula) : Bool → FPT
  | true => .ident y x C
  | false => .ident x y C

/-- The erasure rules O1 to O5. In O5 the erased side is an axiom, an identity or a truth axiom.
The formula of the identity has no constants: from ⊥, ⊤ the rule would erase a live ⊤. -/
inductive Erasure : FPT → FPT → Prop where
  | o2 {x : Addr} {A : Formula} {p : FPT} {d c : ℕ} (b : Copies d c) :
      Erasure (.un .ctr x (.wk (d::x) A p)) (p.readdress (dropCopy x c))
  | ww {x y : Addr} {A B : Formula} {p : FPT} :
      Erasure (.wk y B (.wk x A p)) (.wk x A (.wk y B p))
  | wun {x y : Addr} {A : Formula} {r : URule} {p : FPT} (b : y ∉ Inputs r x) :
      Erasure (.un r x (.wk y A p)) (.wk y A (.un r x p))
  | wmixL {x : Addr} {A : Formula} {p q : FPT} :
      Erasure (.mix (.wk x A p) q) (.wk x A (.mix p q))
  | wmixR {x : Addr} {A : Formula} {p q : FPT} :
      Erasure (.mix p (.wk x A q)) (.wk x A (.mix p q))
  | wandL {x y : Addr} {A : Formula} {p q : FPT} (b : y ≠ 0::x) :
      Erasure (.and x (.wk y A p) q) (.wk y A (.and x p q))
  | wandR {x y : Addr} {B : Formula} {p q : FPT} (b : y ≠ 1::x) :
      Erasure (.and x p (.wk y B q)) (.wk y B (.and x p q))
  | o3a {x : Addr} {A : Formula} {p : FPT} :
      Erasure (.un .or₂ x (.wk (0::x) A p)) (.un (.or₁ A) x p)
  | o3b {x : Addr} {B : Formula} {p : FPT} :
      Erasure (.un .or₂ x (.wk (1::x) B p)) (.un (.or₀ B) x p)
  | o3c {x : Addr} {A B : Formula} {p : FPT} :
      Erasure (.un (.or₀ B) x (.wk (0::x) A p)) (.wk x (.disj A B) p)
  | o3d {x : Addr} {A B : Formula} {p : FPT} :
      Erasure (.un (.or₁ A) x (.wk (1::x) B p)) (.wk x (.disj A B) p)
  | o4 {x : Addr} {A B : Formula} {p q : FPT} :
      Erasure (.and x (.wk (0::x) A p) (.wk (1::x) B q)) (.wk x (.conj A B) (.mix p q))
  | o5R {x y : Addr} {A : Formula} {p : FPT} (b : Bool) (n : ℕ) :
      Erasure (.and x (.wk (0::x) A p) (axAt (1::x) y n b))
        (.wk x (.conj A (lit n b)) (.wk y (lit n (!b)) p))
  | o5L {x y : Addr} {B : Formula} {q : FPT} (b : Bool) (n : ℕ) :
      Erasure (.and x (axAt (0::x) y n b) (.wk (1::x) B q))
        (.wk x (.conj (lit n b) B) (.wk y (lit n (!b)) q))
  | o5Rid {x y : Addr} {A : Formula} {C : LKStar.Formula} {p : FPT} (b : Bool) :
      Erasure (.and x (.wk (0::x) A p) (idAt (1::x) y (formula C) b))
        (.wk x (.conj A (formula (cond b C.dual C))) (.wk y (formula (cond b C C.dual)) p))
  | o5Lid {x y : Addr} {B : Formula} {C : LKStar.Formula} {q : FPT} (b : Bool) :
      Erasure (.and x (idAt (0::x) y (formula C) b) (.wk (1::x) B q))
        (.wk x (.conj (formula (cond b C.dual C)) B) (.wk y (formula (cond b C C.dual)) q))
  | o5Rtop {x : Addr} {A : Formula} {p : FPT} :
      Erasure (.and x (.wk (0::x) A p) (.one (1::x))) (.wk x (.conj A .top) p)
  | o5Ltop {x : Addr} {B : Formula} {q : FPT} :
      Erasure (.and x (.one (0::x)) (.wk (1::x) B q)) (.wk x (.conj .top B) q)

/-- The rules at the root. -/
inductive Basic : FPT → FPT → Prop
  | rot {l r : FPT} : Rotation l r → Basic l r
  | eTop {p q : Addr} : Basic (.ident p q .top) (.wk q .bot (.one p))
  | eBot {p q : Addr} : Basic (.ident p q .bot) (.wk p .bot (.one q))
  | eConj {p q : Addr} {A B : Formula} : Basic (.ident p q (.conj A B))
      (.un .or₂ q (.and p (idt (0::p) (0::q) A) (idt (1::p) (1::q) B)))
  | eDisj {p q : Addr} {A B : Formula} : Basic (.ident p q (.disj A B))
      (.un .or₂ p (.and q (idt (0::p) (0::q) A) (idt (1::p) (1::q) B)))
  | d {x : Addr} {ρ : FPT} : Basic (.un .ctr x (.un .or₂ (2::x) (.un .or₂ (3::x) ρ)))
      (.un .or₂ x (.un .ctr (0::x) (.un .ctr (1::x) (ρ.readdress (dMap x)))))
  | erase {l r : FPT} : Erasure l r → Basic l r

/-- The generators in contexts without marks. -/
inductive GenMove : FPT → FPT → Prop
  | mk {l r : FPT} (C : Context) : Basic l r → FGood l → C.MarkFree → l.MarkFree →
      GenMove (C.plug l) (C.plug r)

/-- The moves: applications of the schemes of `𝓜` and the generators. -/
def SchemeMove (𝓜 : List Scheme) (σ σ' : FPT) : Prop :=
  (∃ S ∈ 𝓜, S.Step σ σ') ∨ GenMove σ σ'

end PWS.LKStar.Units.Structural.Weak.Full
