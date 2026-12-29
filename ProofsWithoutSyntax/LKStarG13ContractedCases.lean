import ProofsWithoutSyntax.LKStarG13Contracted
import ProofsWithoutSyntax.LKStarG13SeparateDecide
import ProofsWithoutSyntax.LKStarG11CutPure

/-!
# G13 E2: the earlier criteria are special cases

For inputs that use the cut formula as a single copy, `Exact` is the criterion of E1 and
`Intersect` is the order of G8k. For formulas with one connective both are the criterion of G11c,
that no port has a loop. `Plain` is an example in which both criteria hold, and the example
`Crossed` of E1 refutes `Exact`.
-/

namespace PWS.LKStar.G13

open PWS.LKStar.Formula Hughes Hughes.Linking Hughes.Eval
open PWS.LKStar.G12 (Input NoMix Agreement Contact)
open PWS.LKStar.G12.Fibres (indices)
open PWS.LKStar.G12.Probes (Exact Intersect)
open Perm (Addr ASeq)
open Image (Annals strongProof)

variable {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula} {f : Compound.Frame Γ Δ Ω i j A}
  {P : Annals Γ} {Q : Annals Δ}

/-- **E1 is a case of the first criterion.** -/
theorem e2_single (I : Input f) (N : NoMix P Q) (o : OnceEach P Q i j A) :
    Exact f P Q ↔ Separate (indices P) (indices Q) i j := (e2_same I).symm.trans (e1 f I N o)

/-- G12 a2 is a case of the second criterion. -/
theorem e2_single_common (I : Input f) (N : NoMix P Q) (o : OnceEach P Q i j A) :
    Intersect f P Q ↔ Ordered f P Q :=
  (e2_common I).symm.trans ⟨G12.a2 _ _ _ _ _ _ f P Q I N o,
    ordered_contact f I.first I.second I.out N.1 N.2 o⟩

/-- **`agreement_iff` of G11c is a case of the first criterion.** -/
theorem e2_pure (I : Input f) (pure : Hughes.Pure A) (N : NoMix P Q) (one : Single P i) (two : Single Q j) :
    Exact f P Q ↔ ¬ (ofAnnals P).Returns i ∧ ¬ (ofAnnals Q).Returns j :=
  (e2_same I).symm.trans (agreement_iff f I.first I.second I.out I.big pure N.1 N.2 one two)

/-- For these formulas the second criterion says the same as the first. -/
theorem e2_pure_common (I : Input f) (pure : Hughes.Pure A) (N : NoMix P Q) (one : Single P i)
    (two : Single Q j) :
    Intersect f P Q ↔ ¬ (ofAnnals P).Returns i ∧ ¬ (ofAnnals Q).Returns j := by
  rw [← e2_common I]
  have a := agreement_iff f I.first I.second I.out I.big pure N.1 N.2 one two
  have b := contact_iff f I.first I.second I.out I.big pure N.1 N.2 one two
  constructor
  · rintro ⟨Z,u,r⟩; exact b.mp ⟨Z,u.whenever,r⟩
  · intro h
    obtain ⟨Z,_,r⟩ := b.mpr h
    exact ⟨Z,(a.mpr h Z).mpr r,r⟩

/-! ## Examples -/

section Roots

variable {κ μ : Type} {T T' : Table κ} {U U' : Table μ} {i' j' : Addr}

/-- Only the paths and the use of the port matter, not the addresses of the roots. -/
lemma separate_roots (a : T.adj = T'.adj) (b : U.adj = U'.adj)
    (h : ∀ u, ((T.loc u).1 = i ↔ (T'.loc u).1 = i') ∧ (T.loc u).2 = (T'.loc u).2)
    (k : ∀ u, ((U.loc u).1 = j ↔ (U'.loc u).1 = j') ∧ (U.loc u).2 = (U'.loc u).2)
    (s : Separate T U i j) : Separate T' U' i' j' := by
  have seats (x : Token (κ ⊕ μ)) : seat T U i j x = seat T' U' i' j' x := by
    obtain ⟨x|x,b⟩ := x
    · simp only [seat,(h (x,b)).1,(h (x,b)).2]
    · simp only [seat,(k (x,b)).1,(k (x,b)).2]
  have ties (w : Path) (x y) (t : Tie T' U' i' j' w x y) : Tie T U i j w x y := by
    cases t with
    | left e n => exact .left (by rw [a]; exact e) (mt (h _).1.mp n)
    | right e n => exact .right (by rw [b]; exact e) (mt (k _).1.mp n)
    | port e e' m => exact .port ((seats _).trans e) ((seats _).trans e') m
  have tied {w : Path} {x y} (t : Tied T' U' i' j' w x y) : Tied T U i j w x y := eqv_mono (ties w) t
  refine ⟨fun w u v hu hp hv hq t => ?_,fun w u v hu e g t => ?_,fun w u v hu e g t => ?_⟩
  · exact s.sides w u v ((h u).1.mpr hu) (by rw [(h u).2]; exact hp) ((k v).1.mpr hv)
      (by rw [(k v).2]; exact hq) (tied t)
  · exact s.first w u v ((h u).1.mpr hu) (by rw [a]; exact e) (by rw [(h u).2,(h v).2]; exact g)
      (tied t)
  · exact s.second w u v ((k u).1.mpr hu) (by rw [b]; exact e) (by rw [(k u).2,(k v).2]; exact g)
      (tied t)

/-- The table with the codes of the roots in place of the roots. -/
noncomputable def codes (T : Tab) : Table (Fin T.length) where
  loc u := ([(pick T[u.1] u.2).root],(pick T[u.1] u.2).path)
  adj := T.table.adj

lemma separate_codes {T U : Tab} {c d : ℕ} (s : Separate (codes T) (codes U) [c] [d]) :
    Separate T.table U.table (dec c) (dec d) :=
  have key (T : Tab) (c : ℕ) (u : Token (Fin T.length)) :
      (((codes T).loc u).1 = [c] ↔ (T.table.loc u).1 = dec c) ∧ ((codes T).loc u).2 = (T.table.loc u).2 := by
    refine ⟨?_,rfl⟩
    change [(pick T[u.1] u.2).root] = [c] ↔ dec (pick T[u.1] u.2).root = dec c
    rw [List.cons.injEq,and_iff_left rfl]
    exact dec_inj.symm
  separate_roots (T:=codes T) (U:=codes U) rfl rfl (key T c) (key U d) s

end Roots

namespace Plain

/-- p ∧ q -/
def cutFormula : Formula := conj (lit 0 false) (lit 1 false)

/-- A proof of p ∧ q, p̄, q̄. -/
def left : Perm.PT := .and [0] (.ax [0,0] [2] 0) (.ax [1,0] [3] 1)

/-- A proof of p̄ ∨ q̄, p ∧ q. -/
def right : Perm.PT := .un .or₂ [1] (.and [4] (.ax [0,4] [0,1] 0) (.ax [1,4] [1,1] 1))

def trial : Trial := ⟨cutFormula,left,right⟩

lemma set : ∃ s, setting trial = some s := Option.isSome_iff_exists.mp (by decide +kernel)

lemma left_basic : Basic left := ⟨trivial,trivial⟩
lemma right_basic : Basic right := ⟨trivial,trivial⟩

lemma separate : Separate (table left).table (table right).table (dec 1) (dec 2) :=
  separate_codes (by decide +kernel)

/-- **Here both criteria hold.** -/
theorem facts : ∃ c : trial.Cut, Input c.frame ∧
    NoMix (strongProof c.left) (strongProof c.right) ∧
    OnceEach (strongProof c.left) (strongProof c.right) [0] [1] cutFormula ∧
    Separate (indices (strongProof c.left)) (indices (strongProof c.right)) [0] [1] ∧
    Exact c.frame (strongProof c.left) (strongProof c.right) ∧
    Intersect c.frame (strongProof c.left) (strongProof c.right) := by
  obtain ⟨s,e⟩ := set
  obtain ⟨c,scene,bx,by_⟩ := setting_spec (G:=s.1) (H:=s.2) e
  have x := strong_shows c.left bx
  have y := strong_shows c.right by_
  have I : Input c.frame := by
    have big : G12.Big cutFormula := fun a s h =>
      nomatch (show conj (lit 0 false) (lit 1 false) = lit a s from h)
    refine ⟨big,?_,?_,scene.incomp⟩
    · rw [scene.first]; exact ⟨flat_incomp scene.parts.1,seqOf_finite _⟩
    · rw [scene.second]; exact ⟨flat_incomp scene.parts.2.1,seqOf_finite _⟩
  have N : NoMix (strongProof c.left) (strongProof c.right) :=
    ⟨strong_free c.left bx,strong_free c.right by_⟩
  have d₁ : dec 1 = [0] := dec_code [0]
  have d₂ : dec 2 = [1] := dec_code [1]
  have o : OnceEach (strongProof c.left) (strongProof c.right) [0] [1] cutFormula :=
    ⟨d₁ ▸ lone_spec x (by decide +kernel),d₂ ▸ lone_spec y (by decide +kernel)⟩
  have t := separate
  rw [d₁,d₂] at t
  have t := (separate_table x y).mp t
  have ag := (e1 c.frame I N o).mpr t
  obtain ⟨Z,r⟩ := Compound.reduce_total c.frame I.first I.second I.out N.1.data.2.1 N.2.data.2.1
  exact ⟨c,I,N,o,t,(e2_same I).mp ag,(e2_common I).mp ⟨Z,(ag Z).mpr r,r⟩⟩

end Plain

/-- In the example of E1 the first criterion fails. -/
theorem crossed_not_exact : ∃ c : Crossed.trial.Cut, Input c.frame ∧
    ¬ Exact c.frame (strongProof c.left) (strongProof c.right) :=
  let ⟨c,I,_,_,_,_,n⟩ := Crossed.facts
  ⟨c,I,mt (e2_same I).mpr n⟩

end PWS.LKStar.G13
