import ProofsWithoutSyntax.LKStarDerivationUnitAssembled

/-! # The results of G7e for cut trees again

Fix a diagram of cuts with an ordinary cut-free proof at every node, in
full LK or in LK*W. An assembly is a derivation, and an order of the
edges that it supports is a schedule of this derivation. For such an
order the results of the graph procedure of G7e are the graph values of
the derivation. In `tree_iff` the assembly is chosen after the order, as
in G7e. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Derivation

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)
open PWS.LKStar.Units.Structural.Compound
open PWS.LKStar.Units.Structural.Gentzen
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open PWS.LKStar.Units.Structural.CutTree (State Diagram Node Move)
open PWS.LKStar.CutTree (Touch Linked)
open PWS.LKStar.Units.Structural.Elementary (rule)
open PWS.LKStar.Units.Structural.Gentzen.Schedule (pending Supply Assembled Placed Book package
  Board Scene Update Thin ContainsBoth weightAt weightAt_app weightAt_off weightAt_pair
  same_residual lift_step)

variable {V E : Type} [Fintype V] {D : Diagram V E} {Γ : ASeq} {x y : Term E Γ} {s t : State D}
  {P Q : V → Book} {vs : List V} {zs : List Addr} {L : Seq} {p a b : Code} {e : E}
  {σ : List Place} {es fs : List E} {w : Bool}

/-! ## A graph step at a ready cut -/

/-- A ready cut of the term can return every result that the graph step
of the same edge returns. Nothing else in the term is used. -/
lemma answer (h : Schedule.Act w e x y) (a : Board s P) (k : Move (rule w) s e t)
    (u : Update w s P e Q) (g : Placed D P x vs) (d : Thin s vs) :
    ∃ z ws, Schedule.Act w e x z ∧ Placed D Q z ws ∧ weightAt t ws = weightAt s vs ∧
      ContainsBoth s e vs := by
  induction h generalizing vs with
  | here =>
    cases g with
    | join _ f o l r =>
      cases l with
      | leaf v b =>
        cases r with
        | leaf v' c =>
          have j := a.locate b f.first
          have i := a.locate c f.second
          obtain ⟨_,_,_,p',q',r',f',b',c',z,q⟩ := u
          have b := b'.symm.trans ((a.same j).symm.trans b)
          have c := c'.symm.trans ((a.same i).symm.trans c)
          cases b; cases c
          obtain rfl := same_residual f' f
          exact ⟨.leaf r',_,.here z,.leaf _ (by rw [q]; exact ite_eq_left (Touch.left _ _ _)),
            weightAt_pair k j i⟩
  | left _ ih =>
    cases g with
    | join _ f o l r =>
      obtain ⟨z,ws,h,p,q,c⟩ := ih l d.left
      have b := d.apart c
      refine ⟨_,_,.left h,.join _ f o p (r.away u b),?_,fun v j => ?_⟩
      · funext v
        rw [weightAt_app,weightAt_app,q,weightAt_off k b]
      · have i := c v j
        rw [weightAt_app]
        omega
  | right _ ih =>
    cases g with
    | join _ f o l r =>
      obtain ⟨z,ws,h,p,q,c⟩ := ih r d.right
      have b := d.swap.apart c
      refine ⟨_,_,.right h,.join _ f o (l.away u b) p,?_,fun v j => ?_⟩
      · funext v
        rw [weightAt_app,weightAt_app,q,weightAt_off k b]
      · have i := c v j
        rw [weightAt_app]
        omega

/-- **One phase from the graph.** The relation of G7e at a checkpoint is
kept, for the given graph step and for a term of any bracketing in which
the cut is ready. -/
theorem checkpoint_back (h : Schedule.Act w e x y) (a : Scene s P x) (k : Move (rule w) s e t) :
    ∃ z Q, Schedule.Act w e x z ∧ Scene t Q z := by
  obtain ⟨vs,g,d⟩ := a.leaves
  obtain ⟨Q,u,b⟩ := lift_step k a.board
  obtain ⟨z,ws,h,l,q,_⟩ := answer h a.board k u g fun v => (d v).le
  exact ⟨z,Q,h,b,ws,l,fun v => (congrFun q v).trans (d v)⟩

/-- A finished term in a finished state has the graph of this state. -/
lemma scene_final {x : Term E D.Ω} {Z : Annals D.Ω} (a : Scene s P x)
    (f : CutTree.Final s Z) {r : Paper D.Ω} (h : x = .leaf r) : r.cp.toData.Iso Z.toData := by
  subst h
  obtain ⟨_,l,_⟩ := a.leaves
  cases l with
  | leaf v j =>
    have m := a.board.models v
    obtain ⟨_,_,d⟩ := f.2 v
    rw [j,d] at m
    obtain ⟨_,u,y⟩ := m
    cases u
    exact y

/-- A trace of graph steps along a schedule of the derivation is followed
by a run with the same schedule. -/
theorem trace_listed {x : Term E D.Ω} {log : List (E × State D)} {Z : Annals D.Ω}
    (a : Scene s P x) (l : Listed x zs L p) (n : (pending x).Nodup) (m : Matches x σ es)
    (g : Legal (places p) σ) (h : CutTree.Trace (rule w) s log t) (k : log.map Prod.fst = es)
    (f : CutTree.Final t Z) :
    ∃ (q : Code) (c : Free q L), Program w p σ q ∧
      (l.boundary.print c).cp.toData.Iso Z.toData := by
  induction σ generalizing s P x p es log with
  | nil =>
    cases m
    obtain rfl := List.map_eq_nil_iff.mp k
    cases h
    have c : Free p L := l.typed.free_iff.mpr (by
      rw [← places_length,← g.all.length_eq]; rfl)
    obtain ⟨r,u,e,i⟩ := l.finished c
    exact ⟨p,c,.nil,iso_trans (iso_symm (related_iff.mp i)) (scene_final a f e)⟩
  | cons π σ i =>
    cases m with
    | @cons _ e _ es m m' =>
      cases h with
      | nil => cases k
      | @cons _ s' _ _ log o h =>
        obtain ⟨rfl,k'⟩ := List.cons.inj k
        obtain ⟨b,c⟩ := Ready.act (w:=w) ((legal_cons (places_nodup p)).mp g).1 l.typed
        obtain ⟨d,y,v,c,_⟩ := l.lift c
        obtain rfl := name_unique m v
        obtain ⟨y,Q,c,a'⟩ := checkpoint_back c a o
        obtain ⟨ρ,b,v,c',l'⟩ := l.project c
        obtain rfl := place_unique n m v
        have g'' : Legal (places b) σ := (legal_step c').mp g
        have n' := (List.nodup_cons.mp (c.pending_perm.nodup_iff.mp n)).2
        have m'' : Matches y σ es := by
          have key : ∀ ρ d, ρ ∈ σ → (ρ,d) ∈ names x → (ρ,d) ∈ names y := by
            intro ρ d u v
            have u := g''.all.mem_iff.mp u
            rw [l'.places] at u
            obtain ⟨⟨ρ',d'⟩,u',e'⟩ := List.mem_map.mp u
            obtain rfl : ρ' = ρ := e'
            obtain rfl := name_unique v (names_act c u')
            exact u'
          clear i g g'' k k'
          induction m' with
          | nil => exact .nil
          | cons u _ i =>
            exact .cons (key _ _ (List.mem_cons_self ..) u)
              (i fun ρ d u => key ρ d (List.mem_cons_of_mem _ u))
        obtain ⟨q,z,j,w⟩ := i a' l' n' m'' g'' h k'
        exact ⟨q,z,.cons c' j,w⟩

/-! ## Assemblies -/

lemma placed_bare (h : Placed D P x vs) : Bare x := by
  induction h with
  | leaf => trivial
  | join _ _ _ _ _ i j => exact ⟨i,j⟩

variable [Fintype E] {I : D.Input} {u : Supply I} {x : Term E D.Ω} {Z : Annals D.Ω}

/-- Every assembly is listed by a derivation of its conclusion. -/
theorem assembled_listed (h : Assembled u x) (o : Boundary D.Ω zs L) :
    ∃ p, Listed x zs L p := listed_total (placed_bare h.1.choose_spec.1) o

lemma assembled_nodup (h : Assembled u x) : (pending x).Nodup :=
  h.2.1.nodup_iff.mpr (Finset.nodup_toList _)

/-- **One assembly and any order that it supports.** The results of the
graph procedure along this order are the graph values of the derivation,
in full LK and in LK*W. -/
theorem fixed_assembly (h : Assembled u x) (l : Listed x zs L p) (m : Matches x σ es)
    (g : Legal (places p) σ) :
    CutTree.Attains (rule w) (CutTree.start I) es Z ↔ Value w p L (.read zs Z) := by
  have n := assembled_nodup h
  rw [correspondence l.typed g l.boundary]
  constructor
  · rintro ⟨U,⟨t,r,f⟩,i⟩
    obtain ⟨log,g',e⟩ := CutTree.trace_iff.mp r
    obtain ⟨q,c,j,k⟩ := trace_listed h.scene l n m g g' e f
    exact ⟨q,c,j,iso_trans k i⟩
  · rintro ⟨q,c,j,k⟩
    obtain ⟨r,o,e⟩ := (listed_runs l n m (l.boundary.print c)).mpr ⟨q,c,j,.refl _⟩
    exact Schedule.graph_iff.mp ⟨x,r,h,o,iso_trans (related_iff.mp e) k⟩

/-- Two orders that one assembly supports have the same results. -/
theorem same_assembly {τ : List Place} (h : Assembled u x) (l : Listed x zs L p)
    (m : Matches x σ es) (m' : Matches x τ fs) (g : Legal (places p) σ)
    (g' : Legal (places p) τ) : CutTree.Attains (rule w) (CutTree.start I) es Z ↔
      CutTree.Attains (rule w) (CutTree.start I) fs Z :=
  (fixed_assembly h l m g).trans (fixed_assembly h l m' g').symm

/-- **Cut trees with units.** The results of a prescribed order of the
edges. The assembly is chosen after the order, as in G7e. -/
theorem tree_iff (u : Supply I) (o : Boundary D.Ω zs L) :
    CutTree.Attains (rule w) (CutTree.start I) es Z ↔ ∃ x p σ, Assembled u x ∧
      Listed x zs L p ∧ Matches x σ es ∧ Follows w p σ L (.read zs Z) := by
  constructor
  · intro h
    obtain ⟨x,r,s,k,i⟩ := (Schedule.graph_iff (a:=u)).mpr h
    obtain ⟨p,l⟩ := assembled_listed s o
    obtain ⟨σ,b,m,j,q⟩ := l.project_run (assembled_nodup s) k
    refine ⟨x,p,σ,s,l,m,(scheduled_correspondence o).mpr ?_⟩
    cases q with
    | leaf _ c q =>
      exact ⟨b,c,j,iso_trans (iso_symm (related_iff.mp q)) i⟩
  · rintro ⟨x,p,σ,s,l,m,f⟩
    obtain ⟨g,v⟩ := (follows_value l.typed).mp f
    exact (fixed_assembly s l m g).mpr v

/-- The same for the elementary graph rules. -/
theorem panel_iff (u : Supply I) (o : Boundary D.Ω zs L) :
    Elementary.Attains w (CutTree.start I) es Z ↔ ∃ x p σ, Assembled u x ∧
      Listed x zs L p ∧ Matches x σ es ∧ Follows w p σ L (.read zs Z) :=
  ((Schedule.simulation_iff (a:=u)).symm.trans Schedule.graph_iff).trans (tree_iff u o)

/-- The same for the completed Gentzen programs. -/
theorem program_iff (u : Supply I) (o : Boundary D.Ω zs L) :
    Schedule.Result w u es Z ↔ ∃ x p σ, Assembled u x ∧ Listed x zs L p ∧
      Matches x σ es ∧ Follows w p σ L (.read zs Z) :=
  Schedule.graph_iff.trans (tree_iff u o)

end PWS.LKStar.Units.Structural.Derivation
