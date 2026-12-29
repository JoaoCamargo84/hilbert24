import ProofsWithoutSyntax.LKStarDerivationUnitContext

/-! # Ordinary derivations with units and cuts

The results for ordinary full LK, with identities on all formulas and
default rules, and for ordinary LK*W. The parameter w is false in full LK
and true in LK*W. An LK*W derivation contracts literals and conjunctions
only, and its identities are literal. Its translation is again a
derivation of LK*W. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Derivation

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open PWS.LKStar.Gentzen (Shuffle)
open PWS.LKStar.Units.Structural.Gentzen

variable {Γ : ASeq} {zs : List Addr} {A B : Formula} {L M : Seq} {p q r : Raw} {w : Bool}
  {σ : List Place} {u : Prop} {F : Figure ℕ}

namespace Raw

/-! ## LK*W -/

/-- The derivations of LK*W with Mix, default rules and cuts. -/
inductive Slim (allow : Prop) : Raw → Seq → Prop
  | one : Slim allow .one [top]
  | ax (a : ℕ) : Slim allow (.ax a) [lit a false,lit a true]
  | ex (s : Shuffle) {p : Raw} {l : Seq} : Slim allow p l → Slim allow (.ex s p) (s.act l)
  | wk (A : Formula) {p : Raw} {l : Seq} : Slim allow p l → Slim allow (.wk A p) (A::l)
  | orL (B : Formula) {p : Raw} {l : Seq} {A : Formula} :
      Slim allow p (A::l) → Slim allow (.orL B p) (disj A B::l)
  | orR (A : Formula) {p : Raw} {l : Seq} {B : Formula} :
      Slim allow p (B::l) → Slim allow (.orR A p) (disj A B::l)
  | par {p : Raw} {l : Seq} {A B : Formula} :
      Slim allow p (A::B::l) → Slim allow (.par p) (disj A B::l)
  | ctr {p : Raw} {l : Seq} {A : Formula} :
      Thick A → Slim allow p (A::A::l) → Slim allow (.ctr p) (A::l)
  | tensor {p q : Raw} {l m : Seq} {A B : Formula} :
      Slim allow p (A::l) → Slim allow q (B::m) →
      Slim allow (.tensor l.length p q) (conj A B::(l ++ m))
  | mix {p q : Raw} {l m : Seq} :
      Slim allow p l → Slim allow q m → Slim allow (.mix l.length p q) (l ++ m)
  | cut {p q : Raw} {l m : Seq} (A : Formula) :
      allow → Slim allow p (A::l) → Slim allow q (A.dual::m) → Slim allow (.cut A p q) (l ++ m)

theorem Slim.judges (h : Slim u p L) : p.Judges u L := by
  induction h with
  | one => exact .one
  | ax a => exact .ax a
  | ex s _ i => exact .ex s i
  | wk A _ i => exact .wk A i
  | orL B _ i => exact .orL B i
  | orR A _ i => exact .orR A i
  | par _ i => exact .par i
  | ctr _ _ i => exact .ctr i
  | tensor _ _ i j => exact .tensor i j
  | mix _ _ i j => exact .mix i j
  | cut A h _ _ i j => exact .cut A h i j

/-- The translation of an LK*W derivation is in LK*W. -/
theorem Slim.code (h : Slim u p L) : Derivation.Slim u p.code L := by
  induction h with
  | one => exact .one
  | ax a => exact .ax a
  | ex s _ i => exact .ex s i
  | wk A _ i => exact .wk A i
  | orL B _ i => exact .par (.ex .swap (.wk B i))
  | orR A _ i => exact .par (.wk A i)
  | par _ i => exact .par i
  | ctr c _ i => exact .ctr c i
  | tensor _ _ i j => exact .tensor i j
  | mix _ _ i j => exact .mix i j
  | cut A h _ _ i j => exact .cut A h i j

/-! ## The value of a cut-free derivation -/

/-- **On a cut-free ordinary derivation the graph evaluation is the
Annals translation.** -/
theorem value_annals (h : p.Free L) (u : Boundary Γ zs L) {Z : Annals Γ} :
    Value w p.code L (.read zs Z) ↔ (h.paper u).cp.toData.Iso Z.toData :=
  (value_print u h.code).trans
    ⟨fun e => iso_trans (h.agree u).1 e,fun e => iso_trans (iso_symm (h.agree u).1) e⟩

/-- A derivation can start from any ordinary addressed proofs. Each one
has a list form at every enumeration of its target, with the same Annals
translation. -/
theorem listed_paper (P : Paper Γ) (u : Boundary Γ zs L) :
    ∃ (p : Code) (h : Gentzen.Free p L), P.cp.toData.Iso (u.print h).cp.toData := by
  obtain ⟨a,c,r⟩ := display P u
  exact ⟨a,c.free,related_iff.mp r⟩

/-- An LK*W proof has a list form in LK*W. -/
theorem listed_slim (P : Paper Γ) (s : Strict P) (u : Boundary Γ zs L) :
    ∃ (p : Code) (h : Derivation.Slim False p L),
      P.cp.toData.Iso (u.print h.judges).cp.toData := by
  obtain ⟨a,c,r⟩ := slim_paper s u
  exact ⟨a,c,related_iff.mp r⟩

/-! ## Normalization of ordinary derivations -/

/-- **Normalization for ordinary LK with units and cuts.** The path
begins with the given derivation. First the identities and the default
rules are expanded, where the cuts are. Then the cuts are removed in the
order of an arbitrary schedule. If there is a cut the second part has a
directed cut reduction, and otherwise it is empty. -/
theorem raw_normalization (w : Bool) (h : p.LK L) (s : Legal (p.tags.map Prod.fst) σ) :
    Unfolds L p (raw p.code) ∧ ∃ q, Program w p.code σ q ∧ Gentzen.Free q L ∧
      Passage w L p.code q ∧ (p.cuts ≠ 0 → Directed w L p.code q) ∧
      (p.cuts = 0 → q = p.code) := by
  have t : places p.code = p.tags.map Prod.fst := by rw [← tags_places,tags_code]
  refine ⟨unfolds h,?_⟩
  obtain ⟨q,r,f⟩ := (schedules (w:=w) h.code).mpr (t ▸ s)
  have k : σ.length = p.cuts := by rw [← tags_length,s.all.length_eq,List.length_map]
  refine ⟨q,r,f,r.walk h.code,fun c => r.progress h.code fun e => c ?_,fun c => ?_⟩
  · rw [← k,e]; rfl
  · obtain rfl := List.length_eq_zero_iff.mp (k.trans c)
    cases r; rfl

/-- From LK*W every complete run with merges ends in LK*W. -/
theorem raw_slim (h : Slim True p L) {q : Code} (r : Program true p.code σ q)
    (f : Gentzen.Free q L) : Derivation.Slim False q L := (r.slim h.code).free f

/-- **Correspondence for ordinary LK with units and cuts.** The graph
results are the translations of the cut-free derivations that the runs
with a given schedule reach. -/
theorem raw_correspondence (h : p.LK L) (s : Legal (p.tags.map Prod.fst) σ)
    (u : Boundary Γ zs L) {Z : Annals Γ} : Value w p.code L (.read zs Z) ↔
      ∃ (q : Code) (f : Gentzen.Free q L),
        Program w p.code σ q ∧ (u.print f).cp.toData.Iso Z.toData := by
  have t : places p.code = p.tags.map Prod.fst := by rw [← tags_places,tags_code]
  exact correspondence h.code (t ▸ s) u

/-- The results of LK*W on LK*W derivations are graphs of LK*W. -/
theorem raw_units (h : Slim True p L) (u : Boundary Γ zs L) {Z : Annals Γ}
    (v : Value true p.code L (.read zs Z)) : JoinOK Z ∧ UnitOK Z := v.units h.code u

end Raw

end PWS.LKStar.Units.Structural.Derivation
