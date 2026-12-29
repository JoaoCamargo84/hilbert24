import ProofsWithoutSyntax.LKStarUnitEStepwiseJournal

/-! # The completed correspondence of G8e, again

The results of G8e are recovered from the one-move theorems. First at
one checkpoint, then for a whole schedule, with the assembly named in
every statement. A diagram with one node and no edge is included. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Stepwise

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Gentzen (Shuffle)
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK Signing Drop Plain)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Compound Cell
open PWS.LKStar.Units.Structural.Gentzen
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)
open PWS.LKStar.Units.Structural.CutTree (State Diagram Node)
open PWS.LKStar.CutTree (Touch Linked)
open PWS.LKStar.Units.Structural.Elementary (Panel Batch Box Replace Readout Nonliteral)
open PWS.LKStar.Units.Structural.Gentzen.Schedule (package Models Board Scene Act Program Placed Supply Assembled Result
  pending update_models tally CoversBlocks)

variable {V E : Type} [Fintype V] {D : Diagram V E} {s t t' : State D}
  {P : V → Schedule.Book} {Γ Δ Ω Ξ : ASeq} {e : E} {vs : List V}
  {wl : Bool} {l : Sign E} {u v : List (Sign E)} {es fs : List E} {x y z : Term E Γ} {d d' : Desk E Γ}
  {g g' : Scope D}

/-! ## One checkpoint -/

/-- The proof p stands at a leaf of the term. -/
def Leaf (p : Paper Ξ) (x : Term E Γ) : Prop := ∃ C : Hole E Ξ Γ, x = C.fill (.leaf p)

lemma placed_leaf (h : Placed D P x vs) {v : V} (m : v ∈ vs) :
    ∃ (Ξ : ASeq) (p : Paper Ξ), P v = package p ∧ Leaf p x := by
  induction h with
  | leaf w k =>
    cases List.mem_singleton.mp m
    exact ⟨_,_,k,.here,rfl⟩
  | @join _ _ _ e f o x y _ _ _ _ i j =>
    rcases List.mem_append.mp m with m|m
    · obtain ⟨_,p,k,C,rfl⟩ := i m
      exact ⟨_,p,k,.left e f o C y,rfl⟩
    · obtain ⟨_,p,k,C,rfl⟩ := j m
      exact ⟨_,p,k,.right e f o x C,rfl⟩

omit [Fintype V] in
lemma tally_pos {T : V → Prop} (h : 0 < Schedule.tally T vs) : ∃ v ∈ vs, T v := by
  induction vs with
  | nil => exact (Nat.lt_irrefl 0 h).elim
  | cons v vs i =>
    by_cases k : T v
    · exact ⟨v,List.mem_cons_self ..,k⟩
    · rw [Schedule.tally_cons,ite_eq_right k,Nat.zero_add] at h
      obtain ⟨w,m,k⟩ := i h
      exact ⟨w,List.mem_cons_of_mem _ m,k⟩

/-- Agreement at a stable pair. Every component of the tree has one
ordinary proof at a leaf of the term, and its drawing is the drawing
at the component, with the same target. -/
theorem meets_papers (h : Meets (.rest x) (.rest s)) (v : V) :
    ∃ p : Paper (s.node v).Γ, Leaf p x ∧ p.cp.toData.Iso (s.node v).X.toData := by
  cases h with
  | rest h =>
    obtain ⟨vs,g,c⟩ := h.leaves
    obtain ⟨w,m,k⟩ := tally_pos (T:=Linked D.d s.todo v) (by rw [c v]; exact Nat.one_pos)
    obtain ⟨_,p,a,b⟩ := placed_leaf g m
    rw [← h.board.same k] at a
    obtain ⟨q,j,i⟩ := h.board.models v
    rw [a] at j
    cases j
    exact ⟨_,b,i⟩

/-- An occurrence of the conclusion is an occurrence at some leaf. -/
lemma placed_port (h : Placed D P x vs) {z : Addr} {A : Formula} (a : Γ z = some A) :
    ∃ (Ξ : ASeq) (p : Paper Ξ) (v : V), P v = package p ∧ Ξ z = some A := by
  induction h with
  | leaf v k => exact ⟨_,_,v,k,a⟩
  | join d f o _ _ i j =>
    rcases f.cover (Option.ne_none_iff_exists'.mpr ⟨A,a⟩) with ⟨m,k⟩|⟨m,k⟩
    · exact i ((f.left m k).symm.trans a)
    · exact j ((f.right m k).symm.trans a)

/-- A related term has no cut if and only if the tree has no edge. -/
theorem meets_leaf (h : Meets (.rest x) (.rest s)) : (∃ p, x = .leaf p) ↔ s.todo = ∅ := by
  cases h with
  | rest h =>
    obtain ⟨vs,g,c⟩ := h.leaves
    constructor
    · rintro ⟨p,rfl⟩
      cases g with
      | leaf v g =>
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro e m
        have k (w : V) : Linked D.d s.todo w v := by
          have a := c w
          by_contra n
          simp [Schedule.tally,n] at a
        exact D.tree.separate m ((k _).trans (k _).symm)
    · intro n
      cases g with
      | leaf v g => exact ⟨_,rfl⟩
      | @join Γ₁ Γ₂ _ e f o x y _ _ a b =>
        exfalso
        obtain ⟨_,_,v,q,k⟩ := placed_port a f.first
        rw [h.board.owns q] at k
        have m := (CutTree.Diagram.scope_at.mp k).2.1 e false rfl
        rw [n] at m
        exact Finset.notMem_empty e m

/-- The value at the end of a schedule. -/
theorem meets_final {x : Term E D.Ω} (h : Meets (.rest x) (.rest t)) (k : t.todo = ∅) :
    ∃ (r : Paper D.Ω) (Z : Annals D.Ω), x = .leaf r ∧ CutTree.Final t Z ∧
      r.cp.toData.Iso Z.toData := by
  obtain ⟨r,rfl⟩ := (meets_leaf h).mpr k
  obtain ⟨Z,f⟩ := CutTree.State.final k
  cases h with
  | rest h =>
    obtain ⟨_,w,_⟩ := h.leaves
    cases w with
    | leaf v j =>
      have m := h.board.models v
      obtain ⟨_,_,d⟩ := f.2 v
      rw [j,d] at m
      obtain ⟨_,u,y⟩ := m
      cases u
      exact ⟨_,Z,rfl,f,y⟩

/-! ## Whole schedules -/

section
variable [Fintype E] {I : D.Input} {a : Supply I}

/-- Entry. The supplied proofs in any assembly are related to the
initial tree. Nothing is assumed about a calculation. -/
theorem meets_start {x : Term E D.Ω} (h : Assembled a x) :
    Meets (.rest x) (.rest (CutTree.start I)) := .rest h.scene

lemma assembled_nodup {x : Term E D.Ω} (h : Assembled a x) : (pending x).Nodup :=
  h.2.1.nodup_iff.mpr (Finset.nodup_toList _)

/-- A fixed assembly and a program of it. The tree follows with the same
names, and the relation holds at every checkpoint. -/
theorem schedule_forward {x : Term E D.Ω} {r : Paper D.Ω} (h : Assembled a x)
    (p : Program wl x es (.leaf r)) : ∃ log t Z, Journal wl x (CutTree.start I) log (.leaf r) t ∧
      log.map Prod.fst = es ∧ CutTree.Final t Z ∧ r.cp.toData.Iso Z.toData := by
  obtain ⟨log,t,j,n⟩ := journal_of_program p (meets_start h)
  obtain ⟨_,Z,e,f,i⟩ := meets_final j.finish ((meets_leaf j.finish).mp ⟨_,rfl⟩)
  cases e
  exact ⟨log,t,Z,j,n,f,i⟩

/-- A fixed trace of the tree. Every assembly that supports the order
follows it, with the same tree states at the checkpoints. -/
theorem schedule_backward {x : Term E D.Ω} {log : List (E × State D)} {Z : Annals D.Ω}
    (h : Assembled a x) (g : CutTree.Trace (Elementary.rule wl) (CutTree.start I) log t)
    (f : CutTree.Final t Z) (o : Supports wl (log.map Prod.fst) x) :
    ∃ log' r, Journal wl x (CutTree.start I) log' (.leaf r) t ∧
      log'.map (fun a => (a.1,a.2.2)) = log ∧ r.cp.toData.Iso Z.toData := by
  obtain ⟨log',y,j,n⟩ := journal_of_trace g (meets_start h) o
  obtain ⟨r,Z',rfl,f',i⟩ := meets_final j.finish f.1
  refine ⟨log',r,j,n,iso_trans i ?_⟩
  obtain ⟨v⟩ := D.tree.inhabited
  obtain ⟨_,_,e⟩ := f.2 v
  obtain ⟨_,_,e'⟩ := f'.2 v
  rw [e] at e'
  cases e'
  exact iso_refl _

/-- Every order of the edges is supported by some assembly. -/
theorem some_assembly (a : Supply I) (k : es.Perm Finset.univ.toList) :
    ∃ x, Assembled a x ∧ Supports wl es x := by
  obtain ⟨x,_,_,_,_,h,p,_⟩ := Schedule.every_order wl a k
  exact ⟨x,h,supports_of_program p (assembled_nodup h)⟩

/-- The completed theorem of G8e as a consequence of the one-move
theorems. The assembly is existential on the left. -/
theorem recovered {Z : Annals D.Ω} :
    Result wl a es Z ↔ Elementary.Attains wl (CutTree.start I) es Z := by
  constructor
  · rintro ⟨x,r,h,p,i⟩
    obtain ⟨log,t,Y,j,rfl,f,k⟩ := schedule_forward h p
    refine ⟨t,Y,⟨_,Elementary.stages_iff.mpr j.trace,?_⟩,f,iso_trans (iso_symm k) i⟩
    rw [List.map_map]; rfl
  · rintro ⟨t,Y,⟨log,g,rfl⟩,f,i⟩
    have g := Elementary.stages_iff.mp g
    have o : (log.map Prod.fst).Perm Finset.univ.toList :=
      (CutTree.trace_iff.mpr ⟨_,g,rfl⟩).order f.1
    obtain ⟨x,h,o⟩ := some_assembly a o
    obtain ⟨log',r,j,n,k⟩ := schedule_backward h g f o
    obtain ⟨y,p,q⟩ := j.program
    have e : log'.map Prod.fst = log.map Prod.fst := by
      rw [← n,List.map_map]; rfl
    rw [e] at p
    cases q with
    | leaf q => exact ⟨x,_,h,p,iso_trans (related_iff.mp q) (iso_trans k i)⟩

/-! ## No edge -/

/-- One node and no edge. The only related pair of an assembly is the
given proof against its drawing, and only equations can be applied. -/
theorem no_edge (h : (Finset.univ : Finset E) = ∅) {x : Term E D.Ω} {d : Desk E D.Ω}
    (k : Assembled a x) (m : Trek (Admit wl) u (.rest x) d) :
    ∃ r₀ r, x = .leaf r₀ ∧ d = .rest (.leaf r) ∧ Related r₀ r ∧ audible u = [] ∧
      Meets d (.rest (CutTree.start I)) := by
  have none : ∀ e : E, False := fun e => Finset.notMem_empty e (h ▸ Finset.mem_univ e)
  obtain ⟨r₀,rfl⟩ := (meets_leaf (meets_start k)).mpr h
  have key : ∀ {u : List (Sign E)} {d d' : Desk E D.Ω}, Trek (Admit wl) u d d' →
      ∀ r₀, d = .rest (.leaf r₀) → ∃ r, d' = .rest (.leaf r) ∧ Related r₀ r ∧ audible u = [] := by
    intro u d d' h
    induction h with
    | nil => exact fun r₀ e => ⟨r₀,e,.refl _,rfl⟩
    | cons g _ i =>
      rintro r₀ rfl
      obtain ⟨⟨_,g⟩,_⟩ := g
      generalize ex : (Desk.rest (.leaf r₀) : Desk E D.Ω) = z at g
      cases g with
      | eqn C h =>
        cases C with
        | here =>
          cases ex
          obtain ⟨r,e,k,n⟩ := i _ rfl
          exact ⟨r,e,h.trans k,by rw [audible_tau,n]⟩
        | left => cases ex
        | right => cases ex
      | enter κ => exact (none κ.edge).elim
      | work κ => exact (none κ.edge).elim
      | read κ | tidy κ | merge κ | leave κ => exact (none κ.edge).elim
  obtain ⟨r,rfl,q,n⟩ := key m r₀ rfl
  obtain ⟨v,g,p,o,w⟩ := forward_trek m (meets_start k)
  refine ⟨r₀,r,rfl,rfl,q,n,?_⟩
  cases p with
  | nil => exact w
  | cons p =>
    obtain ⟨p,_⟩ := p
    cases p with
    | enter => exact (none ‹E›).elim

end

end PWS.LKStar.Units.Structural.Stepwise
