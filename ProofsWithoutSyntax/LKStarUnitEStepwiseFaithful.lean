import ProofsWithoutSyntax.LKStarUnitEStepwiseRecover

/-! # Fragments stay in their phase and do genuine work

Between the opening and the closing of an edge no move touches the
active edge, the operands at the leaves, the order of the sockets or
any other cut. This holds for every fragment, so it holds for the
matching ones. A completed phase has a directed move with the same name
on both sides. -/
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
open PWS.LKStar.Units.Structural.Elementary (Panel Batch Box Replace Readout Open Nonliteral Inside)
open PWS.LKStar.Units.Structural.Gentzen.Schedule (Act Program Scene pending)

variable {V E : Type} [Fintype V] {D : Diagram V E} {s t : State D}
  {Γ : ASeq} {e : E} {l : Sign E} {u v : List (Sign E)} {c c' : Ctl} {w : List Label}
  {x y : Term E Γ} {d d' : Desk E Γ} {g g' : Scope D} {b b' : Box} {wl f : Bool}
  {κ : Core E} {C : Hole E κ.Ω Γ} {h : Fine c κ.L κ.M}

/-! ## No reset -/

omit [Fintype V] in
/-- A move of an active term changes the state inside the body, or it
reads the finished body as a proof. -/
theorem turn_stays (m : Turn wl f l (.busy κ C c h) d) :
    (∃ k c' h', Go k c c' ∧ l = seen κ.A k ∧ f = k.flag ∧ d = .busy κ C c' h') ∨
      ∃ (r : Code) (g : Free r (κ.L ++ κ.M)), c = .done r ∧ l = .read κ.edge ∧
        d = .settle κ C (κ.out.print g) := by
  cases m with
  | work _ _ h h' g => exact .inl ⟨_,_,h',g,rfl,rfl,rfl⟩
  | read _ _ h g => exact .inr ⟨_,g,rfl,rfl,rfl⟩

omit [Fintype V] in
/-- A finished phase changes the present proof by an equation or a merge, or it
closes the edge that was opened. -/
theorem settle_stays {r : Paper κ.Ω} (m : Turn wl f l (.settle κ C r) d) :
    (∃ r', Tidy wl r r' ∧ (l = .tau ∨ l = .merge) ∧ d = .settle κ C r') ∨
      (l = .leave κ.edge ∧ (wl = true → Strict r) ∧ d = .rest (C.fill (.leaf r))) := by
  cases m with
  | tidy _ _ e => exact .inl ⟨_,.inl e,.inl rfl,rfl⟩
  | merge _ _ u a b g t =>
    exact .inl ⟨_,.inr ⟨g,_,_,_,_,u,a,b,.refl _,t,.refl _⟩,.inr rfl,rfl⟩
  | leave _ _ g => exact .inr ⟨rfl,g,rfl⟩

omit [Fintype V] in
theorem settled_stays {r : Paper κ.Ω} (m : Trek (Moves wl) u (.settle κ C r) d)
    (n : ∀ e, .leave e ∉ u) :
    ∃ r', Relation.ReflTransGen (Tidy wl) r r' ∧ d = .settle κ C r' := by
  generalize eq : (Desk.settle κ C r : Desk E Γ) = a at m
  induction m generalizing r with
  | nil => exact ⟨r,.refl,eq.symm⟩
  | cons t _ i =>
    subst eq
    obtain ⟨_,t⟩ := t
    rcases settle_stays t with ⟨r',g,-,rfl⟩|⟨rfl,-⟩
    · obtain ⟨r'',q,e⟩ := i (fun e m => n e (List.mem_cons_of_mem _ m)) rfl
      exact ⟨r'',q.head g,e⟩
    · exact (n _ (List.mem_cons_self ..)).elim

omit [Fintype V] in
/-- The same for a fragment of any length. -/
theorem trek_stays (m : Trek (Moves wl) u (.busy κ C c h) d) (n : ∀ e, .leave e ∉ u) :
    (∃ w c' h', Run Go w c c' ∧ d = .busy κ C c' h') ∨
      ∃ (w : List Label) (r : Code) (g : Free r (κ.L ++ κ.M)) (r' : Paper κ.Ω),
        Run Go w c (.done r) ∧ Relation.ReflTransGen (Tidy wl) (κ.out.print g) r' ∧
          d = .settle κ C r' := by
  generalize eq : (Desk.busy κ C c h : Desk E Γ) = a at m
  induction m generalizing c with
  | nil => exact .inl ⟨[],c,h,.nil _,eq.symm⟩
  | cons t q i =>
    subst eq
    obtain ⟨_,t⟩ := t
    have n' := fun e m => n e (List.mem_cons_of_mem _ m)
    rcases turn_stays t with ⟨k,c',h',g,-,-,rfl⟩|⟨r,g,rfl,-,rfl⟩
    · rcases i n' rfl with ⟨w,c'',h'',g',e⟩|⟨w,r,o,r',g',s,e⟩
      · exact .inl ⟨_,c'',h'',.cons g g',e⟩
      · exact .inr ⟨_,r,o,r',.cons g g',s,e⟩
    · obtain ⟨r',s,e⟩ := settled_stays q n'
      exact .inr ⟨[],r,g,r',.nil _,s,e⟩

/-- A move of an active tree changes the box, or it closes the edge that
was opened and changes no component away from it. -/
theorem shift_stays (m : Shift wl l (.busy s e b) g) :
    (∃ b', Elementary.Work wl s e b b' ∧ g = .busy s e b') ∨
      ∃ (t : State D) (U : Annals (D.merged s.todo e)), l = .leave e ∧ b = .graph U ∧
        Replace s e t ∧ (t.side e false).Has U ∧ g = .rest t := by
  cases m with
  | copy m => exact .inl ⟨_,.work (.copy m),rfl⟩
  | beat m => exact .inl ⟨_,.work (.tick m.tick),rfl⟩
  | read h => exact .inl ⟨_,.read h,rfl⟩
  | merge g h => exact .inl ⟨_,.drop g h,rfl⟩
  | leave _ h k => exact .inr ⟨_,_,rfl,rfl,h,k,rfl⟩

theorem scope_stays (m : Trek (Shift wl) u (.busy s e b) g) (n : ∀ e, .leave e ∉ u) :
    ∃ b', Relation.ReflTransGen (Elementary.Work wl s e) b b' ∧ g = .busy s e b' := by
  generalize eq : (Scope.busy s e b : Scope D) = a at m
  induction m generalizing b with
  | nil => exact ⟨b,.refl,eq.symm⟩
  | cons t _ i =>
    subst eq
    rcases shift_stays t with ⟨b',k,rfl⟩|⟨_,_,rfl,_⟩
    · obtain ⟨b'',q,e⟩ := i (fun e m => n e (List.mem_cons_of_mem _ m)) rfl
      exact ⟨b'',q.head k,e⟩
    · exact (n _ (List.mem_cons_self ..)).elim

/-- The two sides of an active pair name the same edge, list the same
sockets and have the same surrounding term. -/
theorem Meets.active (m : Meets (.busy κ C c h) g) : ∃ s P, Scene s P (C.fill κ.term) ∧
    κ.At s P ∧ (g = .aim s κ.edge κ.xs κ.ys ∨ ∃ b, g = .busy s κ.edge b) := by
  cases m with
  | aim _ _ sc => exact ⟨_,_,sc,core_at sc,.inl rfl⟩
  | chart sc => exact ⟨_,_,sc,core_at sc,.inr ⟨_,rfl⟩⟩
  | copies sc => exact ⟨_,_,sc,core_at sc,.inr ⟨_,rfl⟩⟩

/-- The same in the last part of a phase. -/
theorem Meets.settled {r : Paper κ.Ω} (m : Meets (.settle κ C r) g) :
    ∃ (s : State D) (P : V → Schedule.Book) (U : Annals (D.merged s.todo κ.edge)),
      Scene s P (C.fill κ.term) ∧ κ.At s P ∧ Shows r U ∧ g = .busy s κ.edge (.graph U) := by
  cases m with
  | settle sc sh => exact ⟨_,_,_,sc,core_at sc,sh,rfl⟩

omit [Fintype V] in
/-- Closing removes one cut and keeps the others. -/
theorem close_pending {r : Paper κ.Ω} (m : Turn wl f (.leave e) (.settle κ C r) (.rest y)) :
    e = κ.edge ∧ (pending (C.fill κ.term)).Perm (e::pending y) := by
  rcases settle_stays m with ⟨_,_,o,_⟩|⟨o,_,q⟩
  · rcases o with o|o <;> cases o
  · cases o
    cases q
    obtain ⟨r',a⟩ := core_act (wl:=wl) κ C
    have p := a.pending_perm
    refine ⟨rfl,p.trans (.cons _ ?_)⟩
    have k : ∀ {Ξ Γ : ASeq} (C : Hole E Ξ Γ) (p q : Paper Ξ),
        pending (C.fill (.leaf p)) = pending (C.fill (.leaf q)) := by
      intro Ξ Γ C p q
      induction C with
      | here => rfl
      | left _ _ _ _ _ i => simp only [Hole.fill,pending,i]
      | right _ _ _ _ _ i => simp only [Hole.fill,pending,i]
    rw [k C r']

/-! ## Genuine work -/

/-- The run has a move that is directed and that both sides see. -/
def Works (u : List (Sign E)) : Prop := ∃ k, k.flag = true ∧ .work k ∈ u

lemma works_audible : Works (audible u) ↔ Works u := by
  refine exists_congr fun k => and_congr_right fun _ => ?_
  simp [audible]

lemma works_eq (h : audible u = audible v) : Works u ↔ Works v := by
  rw [← works_audible,h,works_audible]

lemma Works.cons (h : Works u) : Works (l::u) := by
  obtain ⟨k,a,b⟩ := h
  exact ⟨k,a,List.mem_cons_of_mem _ b⟩

omit [Fintype V] in
/-- In a compound phase the strategy cannot return without a directed
move. -/
lemma busy_works (m : Trek (Moves wl) u (.busy κ C c h) (.rest y)) (n : Nonliteral κ.A)
    (o : ¬ c.idle) : Works u := by
  generalize eq : (Desk.busy κ C c h : Desk E Γ) = a at m
  generalize eq' : (Desk.rest y : Desk E Γ) = z at m
  induction m generalizing c with
  | nil => subst eq; cases eq'
  | cons t _ i =>
    subst eq
    obtain ⟨_,t⟩ := t
    rcases turn_stays t with ⟨k,c',h',g,rfl,-,rfl⟩|⟨_,_,rfl,-⟩
    · by_cases d : k.flag = true
      · refine ⟨k,d,?_⟩
        rw [seen_plain n,plain,ite_eq_right (by rintro rfl; cases d)]
        exact List.mem_cons_self ..
      · exact (i (fun q => o ((g.idle (by simpa using d)).mp q)) rfl eq').cons
    · exact (o trivial).elim

/-- A literal box is only closed when no link is pending, so a pending
link has to be installed. -/
lemma copies_work {b : Batch} {r : Finset b.L.Hit}
    (m : Trek (Shift wl) u (.busy s e (.copies b r)) (.rest t)) (n : r ≠ ∅) : Works u := by
  generalize eq : (Scope.busy s e (.copies b r) : Scope D) = a at m
  generalize eq' : (Scope.rest t : Scope D) = z at m
  cases m with
  | nil => subst eq; cases eq'
  | cons k _ =>
    subst eq
    cases k with
    | copy => exact ⟨.plug,rfl,List.mem_cons_self ..⟩
    | read k => exact (n (readout_empty k)).elim

/-- From a stable related term, for a compound edge. -/
lemma compound_works (p : Trek (Admit wl) u d (.rest y)) (m : Meets d g) (eq : d = .rest x)
    (n : entered u = [e]) (o : Nonliteral (D.A e)) : Works u := by
  generalize eq' : (Desk.rest y : Desk E Γ) = z at p
  induction p generalizing g x with
  | nil => cases n
  | @cons l u _ _ _ k q i =>
    obtain ⟨g₁,-,m₁⟩ := forward_tree k m
    obtain ⟨⟨_,k⟩,_⟩ := k
    cases k with
    | eqn => exact (i m₁ rfl (by simpa using n) eq').cons
    | enter κ C ha hb =>
      rw [entered_enter] at n
      obtain ⟨_,_,_,a,_⟩ := m₁.active
      have a := a.A
      rw [(List.cons.inj n).1] at a
      subst eq'
      exact (busy_works q.forget (a ▸ o) id).cons
    | work | read | tidy | merge | leave => cases eq

/-- From a stable tree, for a literal edge. -/
lemma literal_works (p : Trek (Shift wl) v (.rest s) (.rest t)) (n : entered v = [e])
    (o : ¬ Nonliteral (D.A e)) : Works v := by
  generalize eq : (Scope.rest s : Scope D) = a at p
  generalize eq' : (Scope.rest t : Scope D) = z at p
  cases p with
  | nil => cases n
  | cons k p =>
    cases k with
    | @enter s' e' xs ys =>
      cases eq
      obtain rfl : e' = e := (List.cons.inj n).1
      refine Works.cons ?_
      cases p with
      | nil => cases eq'
      | cons k p =>
        cases k with
        | @literal _ _ _ _ side b h =>
          by_cases z : (Finset.univ : Finset b.L.Hit) = ∅
          · refine ⟨.drop,rfl,?_⟩
            rw [firstMove,ite_eq_left z]
            exact List.mem_cons_self ..
          · subst eq'
            exact (copies_work p z).cons
        | compound h => cases h with | compound n => exact (o n).elim
    | _ => cases eq

/-- A completed phase contains a directed move, and the same one is in
the matching run. Stuttering is confined to moves without a name. -/
theorem phase_works (m : Meets (.rest x) (.rest s)) (p : Trek (Admit wl) u (.rest x) (.rest y))
    (q : Trek (Allow wl) v (.rest s) (.rest t)) (o : audible u = audible v) (n : entered u = [e]) :
    ∃ k, k.flag = true ∧ .work k ∈ u ∧ .work k ∈ v := by
  have key : Works u := by
    by_cases a : Nonliteral (D.A e)
    · exact compound_works p m rfl n a
    · exact (works_eq o).mpr (literal_works q.allow ((entered_eq o).symm.trans n) a)
  obtain ⟨k,f,h⟩ := key
  refine ⟨k,f,h,?_⟩
  have a : Sign.work k ∈ audible u := List.mem_filter.mpr ⟨h,by simp⟩
  rw [o] at a
  exact (List.mem_filter.mp a).1

variable {log : List (E × Term E Γ × State D)} {z : Term E Γ} {t' : State D}

/-- So every piece of a journal does genuine work on both sides. -/
theorem journal_works (j : Journal wl x s log z t') : ∀ i ∈ log, ∃ (x' : Term E Γ) (s' : State D)
    (u v : List (Sign E)), Trek (Admit wl) u (.rest x') (.rest i.2.1) ∧
      Trek (Allow wl) v (.rest s') (.rest i.2.2) ∧ audible u = audible v ∧ entered u = [i.1] ∧
      (∃ k, k.flag = true ∧ .work k ∈ u ∧ .work k ∈ v) ∧ CutTree.Move (Elementary.rule wl) s' i.1 i.2.2 := by
  induction j with
  | nil => exact fun _ h => by cases h
  | cons m p q o n _ k _ i =>
    intro a h
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨_,_,_,_,p,q,o,n,phase_works m p q o n,k⟩
    · exact i a h

end PWS.LKStar.Units.Structural.Stepwise
