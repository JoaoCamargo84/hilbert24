import ProofsWithoutSyntax.LKStarDerivationUnitRotate
import ProofsWithoutSyntax.LKStarUnitEGentzenWeakRun
import ProofsWithoutSyntax.LKStarUnitENestedExample

/-! # Exchanging two adjacent cuts can change the results, with units

Take a tree with two edges and arbitrary cut-free proofs at its nodes.
One exchange of the two cuts leads from a derivation in which the first
edge is above the second to one in which it is below. So the results of
the two orders are the results of these two derivations, in full LK and
in LK*W.

Both examples of G7e apply. In the unit-free one there are four classes
before the exchange and two after it. In the other one an edge has the
formula ⊥, and there are one and two classes. If the supplied proofs are
LK*W proofs, both derivations can be taken in LK*W. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Derivation

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open PWS.LKStar.Units.Structural.Compound
open PWS.LKStar.Units.Structural.Gentzen
open PWS.LKStar.Gentzen (Shuffle)
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)
open PWS.LKStar.Units.Structural.CutTree (Diagram State)
open PWS.LKStar.Units.Structural.Elementary (rule)
open PWS.LKStar.Units.Structural.Gentzen.Schedule (pending Book Supply Assembled Placed)

variable {V E : Type} [Fintype V] {D : Diagram V E} {Γ : ASeq} {x y z : Term E Γ}
  {zs : List Addr} {L : Seq} {p q : Code} {σ τ : List Place} {es fs : List E} {c d : E} {w : Bool}

/-! ## The orders that a term allows -/

/-- The cuts can be eliminated in this order. -/
def Allows (x : Term E Γ) (es : List E) : Prop :=
  ∃ σ, Matches x σ es ∧ Legal ((names x).map Prod.fst) σ

/-- **The orders of a fixed bracketing.** The order es is possible exactly
if a complete run eliminates the cuts in this order. This does not depend
on the calculus w. -/
theorem allows_iff (h : Bare x) (n : (pending x).Nodup) (u : Boundary Γ zs L) :
    Allows x es ↔ ∃ r, Schedule.Program w x es (.leaf r) := by
  obtain ⟨p,l⟩ := listed_total h u
  constructor
  · rintro ⟨σ,m,g⟩
    obtain ⟨q,r,f⟩ := (l.places ▸ g : Legal (places p) σ).program (w:=w) l.typed
    obtain ⟨fs,y,m',s,l'⟩ := l.lift_run n r
    obtain rfl := m.left m'
    obtain ⟨r,_,rfl,_⟩ := l'.finished f
    exact ⟨r,s⟩
  · rintro ⟨r,k⟩
    obtain ⟨σ,b,m,s,l'⟩ := l.project_run n k
    cases l' with
    | leaf _ c _ => exact ⟨σ,m,l.places ▸ s.legal c.zero⟩

/-- Some order is always possible. -/
theorem some_order (h : Bare x) (n : (pending x).Nodup) (u : Boundary Γ zs L) :
    ∃ es, Allows x es ∧ (pending x).Perm es := by
  obtain ⟨p,l⟩ := listed_total h u
  obtain ⟨σ,q,r,f⟩ := some_program (w:=false) l.typed
  obtain ⟨es,y,m,s,l'⟩ := l.lift_run n r
  obtain ⟨_,_,rfl,_⟩ := l'.finished f
  exact ⟨es,⟨σ,m,l.places ▸ r.legal f.zero⟩,s.all_edges.1⟩

/-- Two orders of two cuts are never both possible. The lower cut has to
be the last one. -/
theorem one_order (n : (pending x).Nodup) (h : Allows x [c,d]) : ¬ Allows x [d,c] := by
  rintro ⟨τ,m',k⟩
  obtain ⟨σ,m,j⟩ := h
  obtain _ | ⟨m,_ | ⟨m₁,_ | _⟩⟩ := m
  obtain _ | ⟨m',_ | ⟨m₂,_ | _⟩⟩ := m'
  obtain rfl := place_unique n m m₂
  obtain rfl := place_unique n m₁ m'
  have a := (List.pairwise_cons.mp j.order).1 _ (List.mem_singleton_self _)
  have b := (List.pairwise_cons.mp k.order).1 _ (List.mem_singleton_self _)
  have r : ([] : Place) ∈ (names x).map Prod.fst := by
    cases x with
    | cut => simp [names]
    | _ => simp [names] at m
  rcases List.mem_cons.mp (j.all.mem_iff.mpr r) with e|e
  · exact a (e ▸ List.nil_prefix)
  · rw [List.mem_singleton] at e
    exact b (e ▸ List.nil_prefix)

/-- With two cuts one of the two orders is possible. -/
theorem other_order (h : Bare x) (n : (pending x).Nodup) (u : Boundary Γ zs L)
    (k : (pending x).Perm [c,d]) (g : ¬ Allows x [c,d]) : Allows x [d,c] := by
  obtain ⟨es,o,m⟩ := some_order h n u
  have m := m.symm.trans k
  match es,m with
  | [],m => exact absurd m.length_eq (by simp)
  | [_],m => exact absurd m.length_eq (by simp)
  | _::_::_::_,m => exact absurd m.length_eq (by simp)
  | [a,b],m =>
    rcases List.mem_cons.mp (m.mem_iff.mp (List.mem_cons_self ..)) with rfl|e
    · have e := List.singleton_perm_singleton.mp ((List.perm_cons _).mp m)
      subst e
      exact (g o).elim
    · rw [List.mem_singleton] at e
      subst e
      have e := List.singleton_perm_singleton.mp ((List.perm_cons _).mp (m.trans (.swap ..)))
      subst e
      exact o

/-! ## Derivations of LK*W -/

/-- If every leaf is an LK*W proof, the term has a list form in LK*W. -/
theorem listed_pure (h : Bare x) (s : x.Pure) (u : Boundary Γ zs L) :
    ∃ p, Listed x zs L p ∧ Slim True p L := by
  induction x generalizing zs L with
  | leaf p =>
    obtain ⟨a,c,r⟩ := slim_paper s u
    exact ⟨a,.leaf u c.judges r,c.admitCuts⟩
  | body => cases h
  | @cut Γ Δ Ω i j A e f o x y ih jh =>
    have fin := finite_of_enum u.enum
    have tx : Target Γ := ⟨x.boundary,(fin.insert i).subset fun z m => by
      by_cases c : z = i
      · exact .inl c
      · exact .inr (show Ω z ≠ none by rw [f.left c m]; exact m)⟩
    have ty : Target Δ := ⟨y.boundary,(fin.insert j).subset fun z m => by
      by_cases c : z = j
      · exact .inl c
      · exact .inr (show Ω z ≠ none by rw [f.right c m]; exact m)⟩
    obtain ⟨xs,ex⟩ := enumerate_first tx f.first
    obtain ⟨ys,ey⟩ := enumerate_first ty f.second
    obtain ⟨_,v⟩ := boundary_of tx.inc ex
    obtain ⟨K,rfl⟩ := boundary_head v f.first
    obtain ⟨_,w⟩ := boundary_of ty.inc ey
    obtain ⟨N,rfl⟩ := boundary_head w f.second
    have t := boundary_out f o v w
    obtain ⟨a,ha,ka⟩ := ih h.1 s.1 v
    obtain ⟨b,hb,kb⟩ := jh h.2 s.2 w
    obtain ⟨s,rfl⟩ := Shuffle.exists_of_perm ((List.perm_ext_iff_of_nodup t.enum.1 u.enum.1).mpr
      fun z => (t.enum.2 z).trans (u.enum.2 z).symm)
    obtain rfl := (boundary_act t s).unique u
    exact ⟨_,.cut s ha hb,.ex s (.cut _ trivial ka kb)⟩

/-! ## One exchange -/

variable [Fintype E] {I : D.Input} {a : Supply I}

/-- The classes over the fixed target that a derivation attains. -/
def results (w : Bool) (Γ : ASeq) (zs : List Addr) (L : Seq) (p : Code) : Set (Set (Annals Γ)) :=
  {S | ∃ Z : Annals Γ, Value w p L (.read zs Z) ∧ S = {Y | Z.toData.Iso Y.toData}}

theorem results_assembly {x : Term E D.Ω} (h : Assembled a x) (l : Listed x zs L p)
    (o : Allows x es) : results w D.Ω zs L p = Schedule.outputClasses w a es := by
  obtain ⟨σ,m,g⟩ := o
  have g : Legal (places p) σ := l.places ▸ g
  rw [Schedule.outputClasses_eq,Elementary.classes_eq]
  ext S
  constructor
  · rintro ⟨Z,v,rfl⟩
    obtain ⟨U,r,i⟩ := (fixed_assembly h l m g).mpr v
    exact ⟨U,r,Set.ext fun _ => ⟨fun j => iso_trans i j,fun j => iso_trans (iso_symm i) j⟩⟩
  · rintro ⟨Z,r,rfl⟩
    exact ⟨Z,(fixed_assembly h l m g).mp ⟨Z,r,iso_refl _⟩,rfl⟩

/-- Two bracketings of the same proofs that differ by one exchange. The
first one eliminates c before d and the second one d before c. -/
structure Pair (a : Supply I) (c d : E) (x y : Term E D.Ω) : Prop where
  first : Assembled a x
  second : Assembled a y
  turn : Turn x y
  order : Allows x [c,d]
  order' : Allows y [d,c]

/-- Every tree with two edges has such a pair, for any supplied proofs. -/
theorem some_pair (a : Supply I) (two : (Finset.univ : Finset E).toList.Perm [c,d]) :
    ∃ x y, Pair a c d x y := by
  have two' := two.trans (.swap d c [])
  obtain ⟨zs,e⟩ := enumerate D.external_target.fin
  obtain ⟨L,u⟩ := boundary_of D.external_target.inc e
  obtain ⟨_,_,_,_,_,h,_⟩ := Schedule.every_order false a two.symm
  obtain ⟨x,p,σ,_,h,l,m,g⟩ := every_schedule h u two.symm
  obtain ⟨y,q,τ,t,k,l',m',g'⟩ := every_schedule h u two'.symm
  have o : Allows x [c,d] := ⟨σ,m,l.places ▸ g⟩
  have o' : Allows y [d,c] := ⟨τ,m',l'.places ▸ g'⟩
  have n : ¬ Allows y [c,d] := one_order (assembled_nodup k) o'
  clear o' k l' m' g'
  induction t with
  | refl => exact (n o).elim
  | @tail y z t k i =>
    by_cases b : Allows y [c,d]
    · have hy := Turns.assembled t h
      have hz := k.assembled hy
      exact ⟨y,z,hy,hz,k,b,other_order (placed_bare hz.1.choose_spec.1) (assembled_nodup hz) u
        (hz.2.1.trans two) n⟩
    · exact i b

/-- **The two derivations of one exchange.** Their results are the
results of the two orders, in full LK and in LK*W. -/
theorem Pair.results {x y : Term E D.Ω} (h : Pair a c d x y) (l : Listed x zs L p)
    (l' : Listed y zs L q) :
    Derivation.results w D.Ω zs L p = Schedule.outputClasses w a [c,d] ∧
      Derivation.results w D.Ω zs L q = Schedule.outputClasses w a [d,c] :=
  ⟨results_assembly h.first l h.order,results_assembly h.second l' h.order'⟩

/-- Derivations with the same graph results have the same classes. -/
lemma Same.results (h : Same w L p q) :
    Derivation.results w Γ zs L p = Derivation.results w Γ zs L q := by
  ext S
  exact exists_congr fun Z => and_congr_left fun _ => h.all _

/-! ## The two examples -/

namespace Rebracket

open PWS.LKStar.CutTree.Example (e f)

lemma two : (Finset.univ : Finset Bool).toList.Perm [e,f] :=
  (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (by decide)).mpr fun c => by
    cases c <;> simp

/-- Two derivations of LK*W with the same cut-free proofs. They differ by
one exchange, and they have m and n classes in both calculi. -/
def Separated (m n : ℕ) : Prop :=
  ∃ (Ω : ASeq) (zs : List Addr) (L : Seq) (x y : Term Bool Ω) (p q : Code),
    Turn x y ∧ Listed x zs L p ∧ Listed y zs L q ∧ Slim True p L ∧ Slim True q L ∧
    ∀ w, (results w Ω zs L p).ncard = m ∧ (results w Ω zs L q).ncard = n

theorem separated {D : Diagram V Bool} {I : D.Input} (h : I.Weak) {m n : ℕ}
    (k : ∀ (w : Bool) (a : Supply I), (Schedule.outputClasses w a [e,f]).ncard = m ∧
      (Schedule.outputClasses w a [f,e]).ncard = n) : Separated m n := by
  obtain ⟨a,s⟩ := Schedule.supplied_pure h
  obtain ⟨x,y,c⟩ := some_pair a two
  obtain ⟨zs,o⟩ := enumerate D.external_target.fin
  obtain ⟨L,u⟩ := boundary_of D.external_target.inc o
  obtain ⟨_,g,_⟩ := c.first.1
  obtain ⟨_,g',_⟩ := c.second.1
  obtain ⟨p,l,i⟩ := listed_pure (placed_bare g) (g.pure s.pages) u
  obtain ⟨q,l',i'⟩ := listed_pure (placed_bare g') (g'.pure s.pages) u
  refine ⟨_,zs,L,x,y,p,q,c.turn,l,l',i,i',fun w => ?_⟩
  obtain ⟨r,r'⟩ := c.results (w:=w) l l'
  rw [r,r']
  exact k w a

/-- **Four classes and two**, without a constant. -/
theorem free_example : Separated 4 2 :=
  separated (CutTree.Free.input_weak PWS.LKStar.CutTree.Example.input) Schedule.free_counts

/-- The inputs of the second example have LK*W proofs. -/
lemma chain_weak {I : CutTree.Chain.diagram.Input} (h : CutTree.Chain.Inputs I) : I.Weak := by
  intro v
  refine Compound.Examples.Check.plain (h v) ?_
  rcases v with _|_|_ <;> intro a m q k
  · obtain m | m := List.mem_pair.mp (show a ∈ [_,_] from m) <;> subst m <;> exact k.elim
  · obtain m | m := List.mem_cons.mp (show a ∈ [_,_,_] from m)
    · subst m; exact Compound.Examples.guard_panels k
    obtain m | m := List.mem_pair.mp m
    · subst m; exact (congrArg Multiset.card (show q = {0} from k)).le
    · subst m; exact k.elim
  · obtain m | m := List.mem_pair.mp (show a ∈ [_,_] from m) <;> subst m <;> exact k.elim

/-- **One class and two.** The formula of the first cut is ⊥. -/
theorem constant_example : Separated 1 2 := by
  obtain ⟨I,h⟩ := CutTree.Chain.inputs
  exact separated (chain_weak h) fun w a => Schedule.constant_counts w h a

/-- **No sound rule exchanges two adjacent cuts in general**, neither in
full LK nor in LK*W. This holds for LK*W derivations. -/
theorem no_exchange (w : Bool) : ¬ ∀ (Γ : ASeq) (zs : List Addr) (L : Seq) (x y : Term Bool Γ)
    (p q : Code), Turn x y → Listed x zs L p → Listed y zs L q → Slim True p L → Slim True q L →
      Same w L p q := by
  intro s
  obtain ⟨Ω,zs,L,x,y,p,q,t,l,l',i,i',c⟩ := free_example
  obtain ⟨m,n⟩ := c w
  rw [(s _ _ _ _ _ _ _ t l l' i i').results,n] at m
  exact absurd m (by decide)

end Rebracket

end PWS.LKStar.Units.Structural.Derivation
