import ProofsWithoutSyntax.LKStarUnitEStepwiseNest

/-! # A move of the state is a move of the G8e expression

Subject reduction for the states, and the erasure theorem. A move
either is one `Gentzen.Step` in the present context with the flag of
its label, or changes only the control data. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Stepwise

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Gentzen (Shuffle)
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK Signing)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm
open PWS.LKStar.Units.Structural.Gentzen
open PWS.LKStar.Units.Structural.Elementary (joinOrder)

variable {L M D E K H : Seq} {A B X Y : Formula} {p q r Q : Code} {w t : Mask}
  {c c' : Ctl} {k : Label} {u : Prop}

lemma nest_ex (s : Shuffle) (w : Mask) (D : Seq) :
    Nest (rest w ++ D) (rest (s.act w) ++ D) (.ex (route s w)) :=
  (Nest.nil.ex (route s w)).cast (route_act s w D)

theorem Fine.typed (h : Fine c L D) : LK c.code (L ++ D) := by
  induction h with
  | done h => exact h.admitCuts
  | cut h g => exact .cut _ trivial h.admitCuts g.admitCuts
  | send c h g e => subst e; exact packet_typed c h g
  | ex e f _ i =>
    subst e f
    exact (nest_ex _ _ _).typed i
  | wk _ i => exact .wk _ i
  | par _ i => exact .par i
  | ctr _ i => exact .ctr i
  | mix a b c e _ _ i j => subst a b c e; exact i.fuse j
  | tensor a b c e _ _ i j => subst a b c e; exact Judges.rebuild i j
  | fire a e g _ _ i j =>
    subst a e
    exact (focus_left j g.admitCuts).typed i
  | turn a b _ i => subst a b; exact i.swap
  | wait a e f g _ i =>
    subst a e f
    refine judges_seam ?_
    exact .cut _ trivial g.admitCuts (by simpa using i.pivot)
  | «seal» a e f _ i =>
    subst a e f
    exact judges_seam i

lemma clean_ex {s : Shuffle} (h : Clean (.ex s p) (source (s.act w))) : Clean p (source w) := by
  obtain ⟨v,h⟩ := h
  rw [src_ex] at h
  generalize e : s.act (source w) = l at h
  cases h with
  | @ex _ _ l' _ g =>
    have := congrArg s.rev.act e
    rw [Shuffle.rev_act,Shuffle.rev_act] at this
    exact ⟨_,this ▸ g⟩

lemma clean_wk (h : Clean (.wk B p) (B::L)) : Clean p L := by
  obtain ⟨_,h⟩ := h
  cases h with | wk _ g => exact ⟨_,g⟩

lemma clean_par (h : Clean (.par p) (disj X Y::L)) : Clean p (X::Y::L) := by
  obtain ⟨_,h⟩ := h
  cases h with | par g => exact ⟨_,g⟩

lemma clean_ctr (h : Clean (.ctr p) (X::L)) : Clean p (X::X::L) := by
  obtain ⟨_,h⟩ := h
  cases h with | ctr g => exact ⟨_,g⟩

lemma clean_mix (h : Clean (.mix w.length p q) (source (w ++ t))) :
    Clean p (source w) ∧ Clean q (source t) := by
  obtain ⟨_,h⟩ := h
  rw [src_app] at h
  generalize e : source w ++ source t = l at h
  generalize n : w.length = m at h
  cases h with
  | mix a b =>
    obtain ⟨x,y⟩ := List.append_inj e (by simpa using n)
    exact ⟨⟨_,x ▸ a⟩,⟨_,y ▸ b⟩⟩

lemma clean_tensor {j : Bool} (h : Clean (.tensor w.length p q) (source ((conj X Y,j)::(w ++ t)))) :
    Clean p (X::source w) ∧ Clean q (Y::source t) := by
  obtain ⟨_,h⟩ := h
  rw [src_cons,src_app] at h
  generalize e : source w ++ source t = l at h
  generalize n : w.length = m at h
  cases h with
  | tensor a b =>
    obtain ⟨x,y⟩ := List.append_inj e (by simpa using n)
    exact ⟨⟨_,x ▸ a⟩,⟨_,y ▸ b⟩⟩

/-- Every move preserves the two banks of the interface. -/
theorem Go.fine (h : Go k c c') (f : Fine c L D) : Fine c' L D := by
  induction h generalizing L D with
  | exposeL e => cases f with | cut a b => exact .cut e.dst b
  | exposeR e => cases f with | cut a b => exact .cut a e.dst
  | receive e => cases f with | send a b c d => exact .send a e.dst c d
  | reveal e =>
    cases f with | fire a b c d f => subst a; exact .fire rfl b e.dst d f
  | dropL e => cases f with | cut a b => exact .done (e.free.fill _)
  | dropR e => cases f with | cut a b => exact .done (e.free.pad _)
  | left e i d =>
    cases f with
    | cut a b => exact .send (by simp [port,Charged]) (by simpa using a) b (by simp)
  | right e i d =>
    cases f with
    | cut a b => exact .turn rfl rfl (.send (by simp [port,Charged]) (by simpa using b)
        (by simpa using a) (by simp))
  | one =>
    cases f with
    | send c h g e => subst e; exact .done ((Judges.one (allow:=False)).fill _)
  | ax a =>
    cases f with
    | send c h g e => subst e; exact .done ((Judges.ax (allow:=False) a).fill _)
  | plugL e =>
    cases f with | send c h g d => subst_vars; exact .done g
  | plugR e =>
    cases f with | send c h g d => subst_vars; exact .done g
  | @ex A D Q s w p e =>
    cases f with
    | send c h g d =>
      have i := h.undoEx
      rw [src_ex,Shuffle.rev_act] at i
      exact .ex d rfl (.send (charged_ex s |>.mp c) i g rfl)
  | wk e =>
    cases f with
    | send c h g d =>
      subst d
      exact .wk (.send (charged_false.mp c) (clean_wk e).free g rfl)
  | par e =>
    cases f with
    | send c h g d =>
      subst d
      exact .par (.send (charged_false.mpr (charged_false.mpr (charged_false.mp c)))
        (clean_par e).free g rfl)
  | ctr e =>
    cases f with
    | send c h g d =>
      subst d
      exact .ctr (.send (charged_false.mpr c) (clean_ctr e).free g rfl)
  | split e =>
    cases f with
    | send c h g d =>
      subst d
      exact .send (charged_true.mpr ⟨rfl,c⟩) (clean_ctr e).free g rfl
  | mix e =>
    cases f with
    | send c h g d =>
      subst d
      obtain ⟨a,b⟩ := charged_app.mp c
      obtain ⟨i,j⟩ := clean_mix e
      exact .mix rfl rfl rfl rest_app (.send a i.free g rfl) (.send b j.free g rfl)
  | tensor e =>
    cases f with
    | send c h g d =>
      subst d
      obtain ⟨a,b⟩ := charged_app.mp (charged_false.mp c)
      obtain ⟨i,j⟩ := clean_tensor e
      exact .tensor rfl rfl rfl rest_app (.send (charged_false.mpr a) i.free g rfl)
        (.send (charged_false.mpr b) j.free g rfl)
  | meet o e =>
    cases f with
    | send c h g d =>
      subst d o
      obtain ⟨a,b⟩ := charged_app.mp (charged_true.mp c).2
      obtain ⟨i,j⟩ := clean_tensor e
      exact .fire rfl rest_app g (.send (charged_false.mpr a) i.free g rfl)
        (.send (charged_false.mpr b) j.free g rfl)
  | first e =>
    cases f with
    | fire a b c d f =>
      cases a
      cases d with | done d => cases f with | done f =>
        exact .wait b rfl rfl f (.cut d (clean_par e).free)
  | second e =>
    cases f with
    | fire a b c d f =>
      cases a
      cases d with | done d => cases f with | done f =>
        exact .wait b rfl rfl d (.cut f ((clean_par e).free.ex .swap))
  | resume =>
    cases f with
    | wait a e f g i =>
      subst e f
      cases i with | done i =>
        exact .seal a rfl rfl (.cut g (by simpa using i.pivot))
  | closeEx =>
    cases f with
    | ex e f i =>
      subst e f
      cases i with | done i =>
        exact .done (by rw [← route_act]; exact i.ex _)
  | closeWk => cases f with | wk i => cases i with | done i => exact .done (i.wk _)
  | closePar => cases f with | par i => cases i with | done i => exact .done i.par
  | closeCtr => cases f with | ctr i => cases i with | done i => exact .done i.ctr
  | closeMix =>
    cases f with
    | mix a b c e i j =>
      subst a b c e
      cases i with | done i => cases j with | done j => exact .done (i.fuse j)
  | closeTensor =>
    cases f with
    | tensor a b c e i j =>
      subst a b c e
      cases i with | done i => cases j with | done j => exact .done (Judges.rebuild i j)
  | closeTurn =>
    cases f with
    | turn a b i => subst a b; cases i with | done i => exact .done i.swap
  | closeSeal =>
    cases f with
    | «seal» a e f i => subst a e f; cases i with | done i => exact .done (judges_seam i)
  | underEx _ i => cases f with | ex a b f => exact .ex a b (i f)
  | underWk _ i => cases f with | wk f => exact .wk (i f)
  | underPar _ i => cases f with | par f => exact .par (i f)
  | underCtr _ i => cases f with | ctr f => exact .ctr (i f)
  | mixL _ i => cases f with | mix a b c d f g => exact .mix a b c d (i f) g
  | mixR _ i => cases f with | mix a b c d f g => exact .mix a b c d f (i g)
  | tensorL _ i => cases f with | tensor a b c d f g => exact .tensor a b c d (i f) g
  | tensorR _ i => cases f with | tensor a b c d f g => exact .tensor a b c d f (i g)
  | fireL _ i => cases f with | fire a b c f g => exact .fire a b c (i f) g
  | fireR _ i => cases f with | fire a b c f g => exact .fire a b c f (i g)
  | underTurn _ i => cases f with | turn a b f => exact .turn a b (i f)
  | underWait _ i => cases f with | wait a b c d f => exact .wait a b c d (i f)
  | underSeal _ i => cases f with | «seal» a b c f => exact .seal a b c (i f)

/-- The old move performed by a new one. Closing a frame, choosing the
receiver that is already on the left and binding the second principal
cut change no expression. -/
def Implements (k : Label) (L : Seq) (p q : Code) : Prop :=
  Step k.flag L p q ∨ (k.flag = false ∧ q = p)

lemma Implements.under {N : Seq} {C : Code → Code} (h : Implements k N p q)
    (c : Nest N L C) : Implements k L (C p) (C q) :=
  h.imp c.step (fun ⟨a,b⟩ => ⟨a,congrArg C b⟩)

theorem Go.implements (h : Go k c c') (f : Fine c L D) :
    Implements k (L ++ D) c.code c'.code := by
  have f' := h.fine f
  induction h generalizing L D with
  | exposeL e =>
    cases f with | cut a b => exact .inl (.under (.cutL b.admitCuts) (.eqn e))
  | exposeR e =>
    cases f with | cut a b => exact .inl (.under (.cutR a.admitCuts) (.eqn e))
  | receive e =>
    cases f with | send a b c d => subst d; exact .inl ((packet_nest a c).step (.eqn e))
  | reveal e =>
    cases f with
    | fire a b c d f =>
      subst a b
      exact .inl ((focus_main d.typed f.typed).step (.eqn e))
  | dropL e => cases f with | cut a b => exact .inl (.dropL e.free b)
  | dropR e => cases f with | cut a b => exact .inl (.dropR a e.free)
  | left => exact .inr ⟨rfl,by simp [Ctl.code]⟩
  | right =>
    cases f with
    | cut a b =>
      refine .inl ?_
      simpa [Ctl.code] using! Step.turn a.admitCuts b.admitCuts
  | one =>
    cases f with | send c h g d => subst d; exact .inl (Layer.one.step c h g)
  | ax a =>
    cases f with | send c h g d => subst d; exact .inl ((Layer.ax a).step c h g)
  | plugL e =>
    cases f with | send c h g d => subst d; exact .inl ((Layer.plugL _ e).step c h g)
  | plugR e =>
    cases f with | send c h g d => subst d; exact .inl ((Layer.plugR _ e).step c h g)
  | ex e => cases f with | send c h g d => subst d; exact .inl ((Layer.ex _ _ _).step c h g)
  | wk e => cases f with | send c h g d => subst d; exact .inl ((Layer.wk _ _ _).step c h g)
  | par e =>
    cases f with | send c h g d => subst d; exact .inl ((Layer.par _ _ _ _).step c h g)
  | ctr e => cases f with | send c h g d => subst d; exact .inl ((Layer.ctr _ _ _).step c h g)
  | split e => cases f with | send c h g d => subst d; exact .inl ((Layer.split _ _).step c h g)
  | mix e => cases f with | send c h g d => subst d; exact .inl ((Layer.mix _ _ _ _).step c h g)
  | tensor e =>
    cases f with | send c h g d => subst d; exact .inl ((Layer.tensor _ _ _ _ _ _).step c h g)
  | meet o e =>
    cases f with | send c h g d => subst d; exact .inl ((Layer.focus _ _ _ _ _ _ o).step c h g)
  | first e =>
    cases f with
    | fire a b c d f =>
      cases a; subst b
      cases d with | done d => cases f with | done f =>
        refine .inl (Nest.step ?_ (.first d f (clean_par e).free))
        exact (Nest.nil.cast (by simp)).triple
  | second e =>
    cases f with
    | fire a b c d f =>
      cases a; subst b
      cases d with | done d => cases f with | done f =>
        refine .inl (Nest.step ?_ (.second d f (clean_par e).free))
        exact (Nest.nil.cast (by simp)).triple
  | resume | closeEx | closeWk | closePar | closeCtr | closeMix | closeTensor | closeTurn
  | closeSeal => exact .inr ⟨rfl,rfl⟩
  | underEx h i =>
    cases f with
    | ex a b f => subst a b; exact (i f (h.fine f)).under (nest_ex _ _ _)
  | underWk h i => cases f with | wk f => exact (i f (h.fine f)).under (.one (.wk _))
  | underPar h i => cases f with | par f => exact (i f (h.fine f)).under (.one .par)
  | underCtr h i => cases f with | ctr f => exact (i f (h.fine f)).under (.one .ctr)
  | mixL h i =>
    cases f with
    | mix a b c d f g => subst a b c d; exact (i f (h.fine f)).under (fuse_left g.typed)
  | mixR h i =>
    cases f with
    | mix a b c d f g => subst a b c d; exact (i g (h.fine g)).under (fuse_right f.typed)
  | tensorL h i =>
    cases f with
    | tensor a b c d f g => subst a b c d; exact (i f (h.fine f)).under (rebuild_left g.typed)
  | tensorR h i =>
    cases f with
    | tensor a b c d f g => subst a b c d; exact (i g (h.fine g)).under (rebuild_right f.typed)
  | fireL h i =>
    cases f with
    | fire a b c f g =>
      subst a b; exact (i f (h.fine f)).under (focus_left g.typed c.admitCuts)
  | fireR h i =>
    cases f with
    | fire a b c f g =>
      subst a b; exact (i g (h.fine g)).under (focus_right f.typed c.admitCuts)
  | underTurn h i =>
    cases f with
    | turn a b f => subst a b; exact (i f (h.fine f)).under Nest.nil.swap
  | @underWait _ r B K H D q _ _ h i =>
    cases f with
    | wait a b c d f =>
      subst a b c
      refine (i f (h.fine f)).under
        (C:=fun p => seam r K H D (.cut B q (p.pivot (K ++ D).length))) (Nest.seam ?_)
      exact (Nest.nil.pivot.snoc (.cutR d.admitCuts)).cast (by simp)
  | underSeal h i =>
    cases f with
    | «seal» a b c f => subst a b c; exact (i f (h.fine f)).under Nest.nil.seam

end PWS.LKStar.Units.Structural.Stepwise
