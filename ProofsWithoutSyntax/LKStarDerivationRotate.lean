import ProofsWithoutSyntax.LKStarDerivationConnect

/-! # Every prescribed order after conversions

All assemblies of the same supplied proofs are connected by exchanges of
adjacent cuts. So every order of the edges can be prescribed for a fixed
assembly, if it may first be converted. The conversions are typed and
keep the owner of every port.

They are not equations of proofs. In the example of G8c one conversion
changes the number of attainable graph classes from four to two. In the
second bracketing the two copied outputs always have equal multiplicity.
Each of them alone can have multiplicity one or two. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Derivation

open PWS.LKStar.Formula
open Image hiding hit blanks ends
open Compound
open Gentzen
open Perm (Addr ASeq)
open CutTree (Diagram State tag tag_eq tagged tagged_live)
open Gentzen.Schedule (pending package Book Supply Assembled Placed)
open Stepwise (Supports)

variable {V E : Type} [Fintype V] {D : Diagram V E} {Γ : ASeq} {x y z : Term E Γ}
  {P : V → Book} {vs ws : List V} {zs : List Addr} {L : Seq} {p q : Code}
  {σ τ : List Place} {es fs : List E}

/-! ## Conversions of assembled terms -/

/-- The two ports of an edge. -/
def ports (D : Diagram V E) (e : E) : Joint E := ⟨e,D.port e false,D.port e true,D.A e⟩

lemma placed_leaves (h : Placed D P x vs) : leaves x = vs.map P := by
  induction h with
  | leaf v k => rw [List.map_singleton,k]; rfl
  | join _ _ _ _ _ i j => rw [leaves,i,j,List.map_append]

lemma placed_joints (h : Placed D P x vs) : joints x = (pending x).map (ports D) := by
  induction h with
  | leaf => rfl
  | join _ _ _ _ _ i j => rw [joints,i,j,pending,List.map_cons,List.map_append]; rfl

/-- A conversion of a placed term is placed. -/
theorem Turn.placed (h : Turn x y) : ∀ {vs}, Placed D P x vs →
    ∃ ws, Placed D P y ws ∧ vs.Perm ws := by
  have swap {a b c : List V} : (a ++ b ++ c).Perm (a ++ c ++ b) := by
    simp only [List.perm_iff_count,List.count_append]; intro v; omega
  induction h with
  | first f' o₂ g' =>
    rintro _ (_|⟨_,_,_,_|⟨_,_,_,a,b⟩,c⟩)
    exact ⟨_,.join _ _ _ (.join _ _ _ a c) b,swap⟩
  | second f' o₂ g' =>
    rintro _ (_|⟨_,_,_,_|⟨_,_,_,a,b⟩,c⟩)
    exact ⟨_,.join _ _ _ a (.join _ _ _ b c),by rw [List.append_assoc]⟩
  | third f' o₂ g' =>
    rintro _ (_|⟨_,_,_,a,_|⟨_,_,_,b,c⟩⟩)
    exact ⟨_,.join _ _ _ (.join _ _ _ a b) c,by rw [List.append_assoc]⟩
  | fourth f' o₂ g' =>
    rintro _ (_|⟨_,_,_,a,_|⟨_,_,_,b,c⟩⟩)
    refine ⟨_,.join _ _ _ b (.join _ _ _ a c),?_⟩
    simp only [List.perm_iff_count,List.count_append]; intro v; omega
  | left e f o y _ i =>
    rintro _ (_|⟨_,_,_,a,b⟩)
    obtain ⟨_,a',k⟩ := i a
    exact ⟨_,.join _ _ _ a' b,k.append_right _⟩
  | right e f o x _ i =>
    rintro _ (_|⟨_,_,_,a,b⟩)
    obtain ⟨_,b',k⟩ := i b
    exact ⟨_,.join _ _ _ a b',k.append_left _⟩

variable [Fintype E] {I : D.Input} {a : Supply I} {x y : Term E D.Ω} {Z : Annals D.Ω}

omit [Fintype E] in
lemma page_live {v : V} {u : Addr} (h : (a.pages v).Γ u ≠ none) : ∃ w, tag v w = u := by
  obtain ⟨w,k,_⟩ := tagged_live (Γ:=D.Γ v) h
  exact ⟨w,k⟩

omit [Fintype E] in
lemma placed_clear {Γ : ASeq} {x : Term E Γ} (h : Placed D a.pages x vs) (n : vs.Nodup) :
    Clear x := by
  induction h with
  | leaf => trivial
  | @join _ _ _ e f o x y vs ws h g i j =>
    obtain ⟨n₁,n₂,n₃⟩ := List.nodup_append.mp n
    refine ⟨i n₁,j n₂,fun u p v q => ?_⟩
    obtain ⟨b,m,p⟩ := (dom_leaves (placed_bare h)).mp p
    obtain ⟨c,k,q⟩ := (dom_leaves (placed_bare g)).mp q
    rw [placed_leaves h] at m
    rw [placed_leaves g] at k
    obtain ⟨r,m',rfl⟩ := List.mem_map.mp m
    obtain ⟨s,k',rfl⟩ := List.mem_map.mp k
    obtain ⟨u,rfl⟩ := page_live p
    obtain ⟨v,rfl⟩ := page_live q
    have ne : tag r u ≠ tag s v := fun e => n₃ r m' s k' (tag_eq.mp e).1
    refine ⟨fun e => ne (e.eq_of_length rfl),fun e => ne (e.eq_of_length rfl).symm⟩

theorem assembled_clear (h : Assembled a x) : Clear x := by
  obtain ⟨vs,g,k⟩ := h.1
  exact placed_clear g (k.nodup_iff.mpr (Finset.nodup_toList _))

/-- **All assemblies are connected.** -/
theorem assembled_turns (h : Assembled a x) (g : Assembled a y) : Turns x y := by
  refine turns_of_same (assembled_clear h) (assembled_clear g) (Stepwise.assembled_nodup h) ?_ ?_
  · obtain ⟨vs,p,k⟩ := h.1
    obtain ⟨ws,q,l⟩ := g.1
    rw [placed_leaves p,placed_leaves q]
    exact (k.trans l.symm).map _
  · obtain ⟨vs,p,_⟩ := h.1
    obtain ⟨ws,q,_⟩ := g.1
    rw [placed_joints p,placed_joints q]
    exact (h.2.1.trans g.2.1.symm).map _

lemma Turn.cuts {E : Type} {Γ : ASeq} {x y : Term E Γ} (h : Turn x y) : x.cuts = y.cuts := by
  induction h with
  | first | second | third | fourth => simp only [Term.cuts]; omega
  | left _ _ _ _ _ i => simp only [Term.cuts,i]
  | right _ _ _ _ _ i => simp only [Term.cuts,i]

/-- A conversion of an assembly is an assembly. -/
theorem Turn.assembled (h : Turn x y) (g : Assembled a x) : Assembled a y := by
  obtain ⟨⟨vs,p,k⟩,m,n⟩ := g
  obtain ⟨ws,q,l⟩ := h.placed p
  exact ⟨⟨ws,q,l.symm.trans k⟩,h.pending.symm.trans m,h.cuts.symm.trans n⟩

theorem Turns.assembled (h : Turns x y) (g : Assembled a x) : Assembled a y := by
  induction h with
  | refl => exact g
  | tail _ k i => exact k.assembled i

/-- **Every order after conversions.** Begin with any fixed assembly. For
every order of the edges it can be converted into an assembly in which
this order is a schedule. -/
theorem every_order (h : Assembled a x) (k : es.Perm Finset.univ.toList) :
    ∃ y, Turns x y ∧ Assembled a y ∧ Supports es y := by
  obtain ⟨y,g,o⟩ := Stepwise.some_assembly a k
  exact ⟨y,assembled_turns h g,g,o⟩

/-- The same for the list derivations. -/
theorem every_schedule (h : Assembled a x) (u : Boundary D.Ω zs L)
    (k : es.Perm Finset.univ.toList) : ∃ y q σ, Turns x y ∧ Listed y zs L q ∧
      Matches y σ es ∧ Legal (places q) σ := by
  obtain ⟨y,t,g,o⟩ := every_order h k
  obtain ⟨q,l⟩ := assembled_listed g u
  obtain ⟨σ,m⟩ := assembled_matches g k
  exact ⟨y,q,σ,t,l,m,(supported_orders l (Stepwise.assembled_nodup g) m).mp
    ⟨o,k.trans g.2.1.symm⟩⟩

lemma Matches.onto {E : Type} {Γ : ASeq} {x : Term E Γ} {σ : List Place}
    (h : ∀ π ∈ σ, π ∈ (names x).map Prod.fst) : ∃ es, Matches x σ es := by
  induction σ with
  | nil => exact ⟨[],.nil⟩
  | cons π σ i =>
    obtain ⟨es,g⟩ := i fun d m => h d (List.mem_cons_of_mem _ m)
    obtain ⟨⟨_,e⟩,m,rfl⟩ := List.mem_map.mp (h π (List.mem_cons_self ..))
    exact ⟨e::es,.cons m g⟩

/-- An assembly always supports some order. -/
theorem some_order (h : Assembled a x) :
    ∃ es : List E, es.Perm Finset.univ.toList ∧ Supports es x := by
  obtain ⟨zs,e⟩ := enumerate D.external_target.fin
  obtain ⟨L,u⟩ := Stepwise.boundary_of D.external_target.inc e
  obtain ⟨p,l⟩ := assembled_listed h u
  obtain ⟨σ,g⟩ := some_legal l.typed
  obtain ⟨es,m⟩ := Matches.onto (x:=x) (σ:=σ) fun π m => l.places ▸ g.all.mem_iff.mp m
  obtain ⟨o,k⟩ := (supported_orders l (Stepwise.assembled_nodup h) m).mpr g
  exact ⟨es,k.trans h.2.1,o⟩

/-! ## Results as isomorphism classes -/

/-- The classes over the fixed target that a derivation attains. -/
def results (Γ : ASeq) (zs : List Addr) (L : Seq) (p : Code) : Set (Set (Annals Γ)) :=
  {S | ∃ Z : Annals Γ, Value p L (.read zs Z) ∧ S = {Y | Z.toData.Iso Y.toData}}

theorem results_assembly (h : Assembled a x) (l : Listed x zs L p) (o : Supports es x)
    (k : es.Perm Finset.univ.toList) :
    results D.Ω zs L p = Schedule.outputClasses a es := by
  rw [Schedule.outputClasses_eq]
  ext S
  constructor
  · rintro ⟨Z,v,rfl⟩
    obtain ⟨t,U,r,f,i⟩ := Elementary.attains_iff.mpr ((fixed_assembly h l o k).mpr v)
    exact ⟨t,U,r,f,Set.ext fun _ => ⟨fun j => iso_trans i j,fun j => iso_trans (iso_symm i) j⟩⟩
  · rintro ⟨t,Z,r,f,rfl⟩
    exact ⟨Z,(fixed_assembly h l o k).mp (Elementary.attains_iff.mp ⟨t,Z,r,f,iso_refl _⟩),rfl⟩

/-! ## The example of G8c -/

namespace Rebracket

open CutTree.Example (input diagram e f aPos bPos Negatives)
open CutTree (hits)

variable {a : Supply input} {x y : Term Bool diagram.Ω} {Z : Annals diagram.Ω}

lemma two : (Finset.univ : Finset Bool).toList.Perm [e,f] :=
  (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (by decide)).mpr fun c => by
    cases c <;> simp

lemma two' : (Finset.univ : Finset Bool).toList.Perm [f,e] := two.trans (.swap ..)

/-- Each of the two bracketings supports exactly one of the two orders. -/
theorem one_order (h : Assembled a x) : Supports [e,f] x ↔ ¬ Supports [f,e] x := by
  constructor
  · intro o o'
    obtain ⟨d,m,r⟩ := Stepwise.root_blocked (Stepwise.assembled_nodup h)
      (by rw [(h.2.1.trans two).length_eq]; decide)
    cases d
    · exact r (Stepwise.ready_of_act o.1.choose_spec)
    · exact r (Stepwise.ready_of_act o'.1.choose_spec)
  · intro n
    obtain ⟨es,k,o⟩ := some_order h
    have k := k.trans two
    match es,k with
    | [],k => exact absurd k.length_eq (by simp)
    | [_],k => exact absurd k.length_eq (by simp)
    | _::_::_::_,k => exact absurd k.length_eq (by simp)
    | [b,c],k =>
      cases b <;> cases c
      · exact absurd (k.mem_iff.mpr (show f ∈ [e,f] by simp)) (by simp [f])
      · exact o
      · exact (n o).elim
      · exact absurd (k.mem_iff.mpr (show e ∈ [e,f] by simp)) (by simp [e])

/-- The two derivations of one conversion. -/
structure Pair (a : Supply input) (zs : List Addr) (L : Seq) (p q : Code)
    (x y : Term Bool diagram.Ω) : Prop where
  first : Assembled a x
  second : Assembled a y
  turn : Turn x y
  left : Listed x zs L p
  right : Listed y zs L q
  order : Supports [e,f] x
  order' : Supports [f,e] y

/-- One conversion leads from the first bracketing to the second. -/
theorem some_pair (a : Supply input) (u : Boundary diagram.Ω zs L) :
    ∃ p q x y, Pair a zs L p q x y := by
  obtain ⟨x,h,o⟩ := Stepwise.some_assembly a two.symm
  obtain ⟨y,g,o'⟩ := Stepwise.some_assembly a two'.symm
  have t := assembled_turns h g
  have key : ∃ x y, Assembled a x ∧ Turn x y ∧ Supports [e,f] x ∧ ¬ Supports [e,f] y := by
    have n : ¬ Supports [e,f] y := fun k => (one_order g).mp k o'
    clear o' g
    induction t with
    | refl => exact (n o).elim
    | @tail y z t k i =>
      by_cases c : Supports [e,f] y
      · exact ⟨y,z,Turns.assembled t h,k,c,n⟩
      · exact i c
  obtain ⟨x,y,h,t,o,n⟩ := key
  have g := t.assembled h
  obtain ⟨p,l⟩ := assembled_listed h u
  obtain ⟨q,l'⟩ := assembled_listed g u
  exact ⟨p,q,x,y,h,g,t,l,l',o,not_not.mp fun k => n ((one_order g).mpr k)⟩

variable {p q : Code}

/-- Four classes before the conversion and two after it. -/
theorem counts (h : Pair a zs L p q x y) :
    (results diagram.Ω zs L p).ncard = 4 ∧ (results diagram.Ω zs L q).ncard = 2 := by
  rw [results_assembly h.first h.left h.order two.symm,
    results_assembly h.second h.right h.order' two'.symm]
  exact Schedule.class_counts a

lemma value_first (h : Pair a zs L p q x y) : Value p L (.read zs Z) ↔
    Negatives Z ∧ (hits Z aPos = 1 ∨ hits Z aPos = 2) ∧ (hits Z bPos = 1 ∨ hits Z bPos = 2) :=
  (fixed_assembly h.first h.left h.order two.symm).symm.trans CutTree.Example.ef_classes

/-- The conversion keeps exactly the results in which the two outputs
have the same multiplicity. -/
theorem lost (h : Pair a zs L p q x y) : Value q L (.read zs Z) ↔
    Value p L (.read zs Z) ∧ hits Z aPos = hits Z bPos := by
  rw [← fixed_assembly h.first h.left h.order two.symm,
    ← fixed_assembly h.second h.right h.order' two'.symm]
  exact CutTree.Example.fe_classes

/-- **Rebracketing is not an equation of proofs.** -/
theorem not_same (h : Pair a zs L p q x y) : ¬ Same L p q := by
  intro s
  obtain ⟨m,n⟩ := counts h
  have k : results diagram.Ω zs L p = results diagram.Ω zs L q := by
    ext S
    exact exists_congr fun Z => and_congr_left fun _ => s.all _
  rw [k,n] at m
  exact absurd m (by decide)

/-- **The outputs of one derivation are correlated.** Both multiplicities
one and two occur at each of the two outputs of the second derivation, but
only the two equal combinations occur together. Separate sets of values
for the single outputs would not describe this. -/
theorem correlated (h : Pair a zs L p q x y) :
    (∀ i, (∃ Z : Annals diagram.Ω, Value q L (.read zs Z) ∧ hits Z aPos = i) ↔ i = 1 ∨ i = 2) ∧
    (∀ i, (∃ Z : Annals diagram.Ω, Value q L (.read zs Z) ∧ hits Z bPos = i) ↔ i = 1 ∨ i = 2) ∧
    ∀ i j, (∃ Z : Annals diagram.Ω, Value q L (.read zs Z) ∧ hits Z aPos = i ∧ hits Z bPos = j) ↔
      (i = 1 ∨ i = 2) ∧ i = j := by
  have key : ∀ i j, (∃ Z : Annals diagram.Ω, Value q L (.read zs Z) ∧ hits Z aPos = i ∧ hits Z bPos = j) ↔
      (i = 1 ∨ i = 2) ∧ i = j := by
    intro i j
    constructor
    · rintro ⟨Z,v,rfl,rfl⟩
      obtain ⟨v,k⟩ := (lost h).mp v
      exact ⟨((value_first h).mp v).2.1,k⟩
    · rintro ⟨i,rfl⟩
      obtain ⟨Z,r,m,n,_⟩ := CutTree.Example.realize_fe i
      exact ⟨Z,(fixed_assembly h.second h.right h.order' two'.symm).mp ⟨Z,r,iso_refl _⟩,m,n⟩
  refine ⟨fun i => ?_,fun i => ?_,key⟩
  · constructor
    · rintro ⟨Z,v,k⟩; exact ((key i _).mp ⟨Z,v,k,rfl⟩).1
    · intro k
      obtain ⟨Z,v,m,_⟩ := (key i i).mpr ⟨k,rfl⟩
      exact ⟨Z,v,m⟩
  · constructor
    · rintro ⟨Z,v,k⟩
      obtain ⟨m,n⟩ := (key _ i).mp ⟨Z,v,rfl,k⟩
      exact n ▸ m
    · intro k
      obtain ⟨Z,v,_,m⟩ := (key i i).mpr ⟨k,rfl⟩
      exact ⟨Z,v,m⟩

/-- The example exists, with ordinary cut-free proofs at the three nodes. -/
theorem example_exists : ∃ (a : Supply input) (zs : List Addr) (L : Seq) (p q : Code)
    (x y : Term Bool diagram.Ω), Pair a zs L p q x y := by
  obtain ⟨a⟩ := Schedule.supplied input
  obtain ⟨zs,e⟩ := enumerate diagram.external_target.fin
  obtain ⟨L,u⟩ := Stepwise.boundary_of diagram.external_target.inc e
  obtain ⟨p,q,x,y,h⟩ := some_pair a u
  exact ⟨a,zs,L,p,q,x,y,h⟩

/-- No sound rule can exchange two adjacent cuts in general. -/
theorem no_exchange : ¬ ∀ (Γ : ASeq) (zs : List Addr) (L : Seq) (x y : Term Bool Γ) (p q : Code),
    Turn x y → Listed x zs L p → Listed y zs L q → Same L p q := by
  intro s
  obtain ⟨a,zs,L,p,q,x,y,h⟩ := example_exists
  exact not_same h (s _ _ _ _ _ _ _ h.turn h.left h.right)

end Rebracket

end PWS.LKStar.Derivation
