import ProofsWithoutSyntax.LKStarG13Separate
import ProofsWithoutSyntax.LKStarG12Mass
import ProofsWithoutSyntax.LKStarHughesVerdict
import ProofsWithoutSyntax.LKStarHughesCompose

/-!
# G13 E1: Conjecture 1 is false

`Balanced` is the test of G11c. Take the edges at the port away. The links must fall into one part
more than the cut formula has conjunctions. The cut formula of the counterexample is
(p ∨ q) ∨ (p̄ ∧ q̄). The left input is its identity, and the right input proves the dual with two
separate axioms for p̄ and q̄ and one part for p ∨ q. Both inputs are balanced. But the two axioms of
the identity hang together around p̄ ∧ q̄, since both end in p ∨ q, and they are the two sides of this
conjunction. So early collection does not agree with G8b.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G13

open PWS.LKStar.Formula Hughes Hughes.Linking
open PWS.LKStar.G12 (Input NoMix Agreement)
open PWS.LKStar.G12.Mass (ands)
open PWS.LKStar.G12.Fibres (indices indices_spec)
open Perm (Addr ASeq)
open Image (Annals strongProof)

variable {κ μ : Type} {Γ Δ Ω : ASeq} {i j c : Addr} {A : Formula} {P P' : Annals Γ}
  {Q Q' : Annals Δ}

/-- An edge between two links at a root other than i. -/
def Beyond (T : Table κ) (i : Addr) (k l : κ) : Prop :=
  ∃ s t, T.adj (k,s) (l,t) = true ∧ (T.loc (k,s)).1 ≠ i

/-- The number of parts that hang together without the edges at i. -/
def parts (T : Table κ) (i : Addr) : ℕ := Nat.card (Quot (Beyond T i))

/-- The test of G11c. -/
def Balanced (T : Table κ) (i : Addr) (A : Formula) : Prop := parts T i = ands A + 1

/-- Conjecture 1 of G11c. -/
def Conjecture1 : Prop := ∀ (Γ Δ Ω : ASeq) (i j : Addr) (A : Formula)
  (f : Compound.Frame Γ Δ Ω i j A) (P : Annals Γ) (Q : Annals Δ), Input f → NoMix P Q →
    OnceEach P Q i j A →
      (Agreement f P Q ↔ Balanced (indices P) i A ∧ Balanced (indices Q) j A.dual)

/-! ## Tables with other names for the links -/

/-- Two tables of the same links. -/
structure Alias (T : Table κ) (U : Table μ) (e : κ ≃ μ) : Prop where
  adj : ∀ u v, U.adj (e u.1,u.2) (e v.1,v.2) = T.adj u v
  loc : ∀ u, U.loc (e u.1,u.2) = T.loc u

lemma alias_of {T : Table κ} (h : (ofAnnals P).Shows T) : ∃ e, Alias T (indices P) e := by
  obtain ⟨e,a,l⟩ := h
  refine ⟨e,fun u v => ?_,l⟩
  change decide _ = _
  rw [decide_eq_iff_eq_true_iff]
  exact a u v
where
  decide_eq_iff_eq_true_iff {p : Prop} [Decidable p] {b : Bool} : decide p = b ↔ (p ↔ b = true) := by
    cases b <;> by_cases h : p <;> simp [h]

lemma Alias.symm {T : Table κ} {U : Table μ} {e} (h : Alias T U e) : Alias U T e.symm := by
  refine ⟨fun u v => ?_,fun u => ?_⟩
  · have := h.adj (e.symm u.1,u.2) (e.symm v.1,v.2)
    simpa only [Equiv.apply_symm_apply] using this.symm
  · have := h.loc (e.symm u.1,u.2)
    simpa only [Equiv.apply_symm_apply] using this.symm

lemma Alias.parts {T : Table κ} {U : Table μ} {e} (h : Alias T U e) (i : Addr) :
    G13.parts T i = G13.parts U i := by
  refine Nat.card_congr (Quot.congr e fun k l => ?_)
  refine exists_congr fun s => exists_congr fun t => ?_
  rw [← h.adj (k,s) (l,t),← h.loc (k,s)]

section Carry

variable {κ' μ' : Type} {T : Table κ} {U : Table μ} {T' : Table κ'} {U' : Table μ'}
  {e : κ ≃ κ'} {g : μ ≃ μ'} {w : Path}

lemma seat_alias (a : Alias T T' e) (b : Alias U U' g) (x : Token (κ ⊕ μ)) :
    seat T' U' i j (Equiv.sumCongr e g x.1,x.2) = seat T U i j x := by
  obtain ⟨k|k,s⟩ := x
  · have := a.loc (k,s)
    change (if (T'.loc (e k,s)).1 = i then _ else _) = if _ then _ else _
    rw [this]
  · have := b.loc (k,s)
    change (if (U'.loc (g k,s)).1 = j then _ else _) = if _ then _ else _
    rw [this]

lemma tied_alias (a : Alias T T' e) (b : Alias U U' g) {k l} (h : Tied T U i j w k l) :
    Tied T' U' i j w (Equiv.sumCongr e g k) (Equiv.sumCongr e g l) := by
  induction h with
  | rel k l h =>
    refine .rel _ _ ?_
    rcases h with ⟨h,n⟩|⟨h,n⟩|⟨h,h',m⟩
    · rename_i u v
      exact .left (u:=(e u.1,u.2)) (v:=(e v.1,v.2)) ((a.adj u v).trans h) (by rw [a.loc]; exact n)
    · rename_i u v
      exact .right (u:=(g u.1,u.2)) (v:=(g v.1,v.2)) ((b.adj u v).trans h) (by rw [b.loc]; exact n)
    · rename_i x y p q
      exact .port (x:=(Equiv.sumCongr e g x.1,x.2)) (y:=(Equiv.sumCongr e g y.1,y.2))
        ((seat_alias a b x).trans h) ((seat_alias a b y).trans h') m
  | refl => exact .refl _
  | symm _ _ _ h => exact .symm _ _ h
  | trans _ _ _ _ _ h k => exact .trans _ _ _ h k

lemma separate_alias (a : Alias T T' e) (b : Alias U U' g) (h : Separate T' U' i j) :
    Separate T U i j where
  sides := fun w u v hu hp hv hq r => h.sides w (e u.1,u.2) (g v.1,v.2) (by rw [a.loc]; exact hu)
    (by rw [a.loc]; exact hp) (by rw [b.loc]; exact hv) (by rw [b.loc]; exact hq)
    (tied_alias a b r)
  first := fun w u v hu n f r => h.first w (e u.1,u.2) (e v.1,v.2) (by rw [a.loc]; exact hu)
    ((a.adj u v).trans n) (by rw [a.loc,a.loc]; exact f) (tied_alias a b r)
  second := fun w u v hu n f r => h.second w (g u.1,u.2) (g v.1,v.2) (by rw [b.loc]; exact hu)
    ((b.adj u v).trans n) (by rw [b.loc,b.loc]; exact f) (tied_alias a b r)

/-- The criterion can be read off any tables of the inputs. -/
theorem separate_table {T : Table κ} {U : Table μ} (hP : (ofAnnals P).Shows T)
    (hQ : (ofAnnals Q).Shows U) :
    Separate T U i j ↔ Separate (indices P) (indices Q) i j := by
  obtain ⟨e,a⟩ := alias_of hP
  obtain ⟨g,b⟩ := alias_of hQ
  exact ⟨separate_alias a.symm b.symm,separate_alias a b⟩

end Carry

/-- The parts are counted by a colouring: links that are joined have the same colour, and every link
is joined to the chosen link of its colour. -/
lemma parts_of {T : Table κ} {n : ℕ} (col : κ → Fin n) (rep : Fin n → κ)
    (sec : ∀ a, col (rep a) = a) (same : ∀ k l, Beyond T i k l → col k = col l)
    (near : ∀ k, k = rep (col k) ∨ Beyond T i k (rep (col k))) : parts T i = n := by
  have e : Quot (Beyond T i) ≃ Fin n := {
    toFun := Quot.lift col same
    invFun := fun a => Quot.mk _ (rep a)
    left_inv := by
      rintro ⟨k⟩
      rcases near k with h|h
      · exact congrArg (Quot.mk _) h.symm
      · exact (Quot.sound h).symm
    right_inv := sec }
  exact (Nat.card_congr e).trans (Nat.card_eq_fintype_card.trans (Fintype.card_fin n))

namespace Crossed

open Hughes.Eval

/-- (p ∨ q) ∨ (p̄ ∧ q̄) -/
def cutFormula : Formula := disj (disj (lit 0 false) (lit 1 false)) (conj (lit 0 true) (lit 1 true))

/-- The identity of the cut formula. -/
def left : Perm.PT := .un .or₂ [0] (.un .or₂ [0,0]
  (.and [1,0] (.ax [0,0,0] [0,1,0] 0) (.ax [1,0,0] [1,1,0] 1)))

/-- A proof of (p̄ ∧ q̄) ∧ (p ∨ q), p, q, p̄ ∧ q̄. -/
def right : Perm.PT := .and [1] (.and [0,1] (.ax [2] [0,0,1] 0) (.ax [3] [1,0,1] 1))
  (.un .or₂ [1,1] (.and [4] (.ax [0,1,1] [0,4] 0) (.ax [1,1,1] [1,4] 1)))

def trial : Trial := ⟨cutFormula,left,right⟩

lemma set : ∃ s, setting trial = some s := Option.isSome_iff_exists.mp (by decide +kernel)

lemma left_basic : Basic left := ⟨trivial,trivial⟩
lemma right_basic : Basic right := ⟨⟨trivial,trivial⟩,trivial,trivial⟩

/-- An edge outside the root with the given code. -/
def beyond (T : Tab) (c : ℕ) (k l : Fin T.length) : Prop :=
  ∃ s t, T.table.adj (k,s) (l,t) = true ∧ (pick T[k] s).root ≠ c

instance (T : Tab) (c : ℕ) (k l : Fin T.length) : Decidable (beyond T c k l) :=
  inferInstanceAs (Decidable (∃ s t, T.table.adj (k,s) (l,t) = true ∧ (pick T[k] s).root ≠ c))

lemma beyond_iff {T : Tab} {c : ℕ} {k l : Fin T.length} :
    Beyond T.table (dec c) k l ↔ beyond T c k l :=
  exists_congr fun _ => exists_congr fun _ => and_congr Iff.rfl (not_congr dec_inj)

lemma left_parts : parts (table left).table [0] = 2 := by
  rw [show ([0] : Addr) = dec 1 from (dec_code [0]).symm]
  refine parts_of (T:=(table left).table) (n:=2) (fun k => ⟨k.val,k.isLt⟩)
    (fun a => ⟨a.val,a.isLt⟩) (fun _ => rfl) (fun k l h => ?_) (fun k => .inl rfl)
  have : ∀ k l, ¬ beyond (table left) 1 k l := by decide +kernel
  exact (this k l (beyond_iff.mp h)).elim

lemma right_parts : parts (table right).table [1] = 3 := by
  rw [show ([1] : Addr) = dec 2 from (dec_code [1]).symm]
  let col : Fin (table right).length → Fin 3 := fun k => if k.val = 0 then 0 else if k.val = 1
    then 1 else 2
  let rep : Fin 3 → Fin (table right).length := fun a => ⟨a.val,by have := a.isLt; change _ < 4; omega⟩
  have same : ∀ k l, beyond (table right) 2 k l → col k = col l := by decide +kernel
  have near : ∀ k, k = rep (col k) ∨ beyond (table right) 2 k (rep (col k)) := by decide +kernel
  exact parts_of col rep (by decide +kernel) (fun k l h => same k l (beyond_iff.mp h))
    fun k => (near k).imp_right beyond_iff.mpr

/-- p and q of the identity hang together around p̄ ∧ q̄. -/
lemma not_separate {U : Table μ} : ¬ Separate (table left).table U [0] j := by
  intro h
  have d : dec 1 = [0] := dec_code [0]
  have at_ (k : Fin 2) (s : Bool) (p : Path)
      (e : (pick (table left)[(k : Fin (table left).length)] s).root = 1 ∧
        (pick (table left)[(k : Fin (table left).length)] s).path = p) :
      (table left).table.loc ((k : Fin (table left).length),s) = ([0],p) :=
    Prod.ext ((congrArg dec e.1).trans d) e.2
  have a := at_ 0 true [true,false] (by decide +kernel)
  have b := at_ 1 true [true,true] (by decide +kernel)
  have a' := at_ 0 false [false,false] (by decide +kernel)
  have b' := at_ 1 false [false,true] (by decide +kernel)
  refine h.first [true] ((0 : Fin 2),true) ((1 : Fin 2),true) (congrArg Prod.fst a)
    (by decide +kernel) ⟨false,[],[],congrArg Prod.snd a,congrArg Prod.snd b⟩ (.rel _ _ ?_)
  refine .port (x:=(.inl (0 : Fin 2),false)) (y:=(.inl (1 : Fin 2),false)) (p:=[false,false])
    (q:=[false,true]) ?_ ?_ ⟨rfl,.inl Bool.false_ne_true⟩
  · change (if ((table left).table.loc ((0 : Fin 2),false)).1 = [0] then _ else _) = _
    rw [ite_eq_left (congrArg Prod.fst a')]
    exact congrArg some (congrArg Prod.snd a')
  · change (if ((table left).table.loc ((1 : Fin 2),false)).1 = [0] then _ else _) = _
    rw [ite_eq_left (congrArg Prod.fst b')]
    exact congrArg some (congrArg Prod.snd b')

/-- **Both inputs are balanced, and early collection does not agree with G8b.** -/
theorem facts : ∃ c : trial.Cut, Input c.frame ∧
    NoMix (strongProof c.left) (strongProof c.right) ∧
    OnceEach (strongProof c.left) (strongProof c.right) [0] [1] cutFormula ∧
    Balanced (indices (strongProof c.left)) [0] cutFormula ∧
    Balanced (indices (strongProof c.right)) [1] cutFormula.dual ∧
    ¬ Agreement c.frame (strongProof c.left) (strongProof c.right) := by
  obtain ⟨s,e⟩ := set
  obtain ⟨c,scene,bx,by_⟩ := setting_spec (G:=s.1) (H:=s.2) e
  have x := strong_shows c.left bx
  have y := strong_shows c.right by_
  have I : Input c.frame := by
    have big : G12.Big cutFormula := fun a s h =>
      nomatch (show disj (disj (lit 0 false) (lit 1 false)) (conj (lit 0 true) (lit 1 true)) =
        lit a s from h)
    refine ⟨big,?_,?_,scene.incomp⟩
    · rw [scene.first]; exact ⟨flat_incomp scene.parts.1,seqOf_finite _⟩
    · rw [scene.second]; exact ⟨flat_incomp scene.parts.2.1,seqOf_finite _⟩
  have N : NoMix (strongProof c.left) (strongProof c.right) :=
    ⟨strong_free c.left bx,strong_free c.right by_⟩
  have d₁ : dec 1 = [0] := dec_code [0]
  have d₂ : dec 2 = [1] := dec_code [1]
  have o : OnceEach (strongProof c.left) (strongProof c.right) [0] [1] cutFormula :=
    ⟨d₁ ▸ lone_spec x (by decide +kernel),d₂ ▸ lone_spec y (by decide +kernel)⟩
  refine ⟨c,I,N,o,?_,?_,fun g => ?_⟩
  · obtain ⟨_,a⟩ := alias_of x
    exact (a.parts [0]).symm.trans left_parts
  · obtain ⟨_,a⟩ := alias_of y
    exact (a.parts [1]).symm.trans right_parts
  · exact not_separate ((separate_table x y).mpr ((e1 c.frame I N o).mp g))

end Crossed

/-- **Conjecture 1 of G11c is false.** -/
theorem conjecture1_false : ¬ Conjecture1 := by
  intro h
  obtain ⟨c,I,N,o,a,b,n⟩ := Crossed.facts
  exact n ((h _ _ _ _ _ _ c.frame _ _ I N o).mpr ⟨a,b⟩)

end PWS.LKStar.G13
