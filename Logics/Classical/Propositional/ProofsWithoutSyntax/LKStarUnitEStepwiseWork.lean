import ProofsWithoutSyntax.LKStarUnitEStepwiseExit
import ProofsWithoutSyntax.LKStarUnitEElementaryPrincipal

/-! # Progress and genuine work

A related pair returns exactly when no mark sits on a blank socket. A
state that has not returned can always make a visible move. A run that
removes the active cut contains a directed move on both sides. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Stepwise

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Gentzen (Shuffle)
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK Signing)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Compound Cell
open PWS.LKStar.Units.Structural.Gentzen
open PWS.LKStar.Units.Structural.Elementary (Panel Link Branch Redex Tick Steps Typed Fresh SimpleRow Reads joinOrder expose)

variable {A B X Y : Formula} {L M D : Seq} {p q r Q : Code} {n : ℕ} {x y z : Slot}
  {l m d e f k s : Rows} {U V S T : Mask} {c c' : Ctl} {a b : Panel} {α β γ : Marks} {w t : Mask}
  {j : Label} {u v : List Label}

/-! ## A proper pair returns -/

lemma steps_typed (h : Steps a b) (t : Typed a L D) : Typed b L D := by
  induction h with
  | refl => exact t
  | tail _ e i => exact e.typed i

lemma value_typed (h : Typed (.val l k) L D) : ctx l = L ∧ ctx k = D := by
  cases h with | val => exact ⟨rfl,rfl⟩

lemma one_step (h : Redex a b) : Steps a b := .single (.root h)

lemma book_returns (o : Book a) (r : Reads a s k) : Returns a := by
  obtain ⟨_,_,q⟩ := book_steps o r
  exact ⟨_,_,q.run.steps⟩

/-- A cut on two represented operands. -/
lemma returns_cut (h : Rep p (x::l)) (g : Rep q (y::m)) (e : x.ty = A) (e' : y.ty = A.dual)
    (b : rank A ≤ n) : Returns (.cut n x l y m) := by
  subst e
  obtain ⟨s,k,t⟩ := (run_correct n).2 (Nat.lt_succ_of_le b) e' h.sound g.sound
  exact ⟨s,k,Elementary.run_steps n t⟩

/-- What a returned premise is, on both sides. -/
lemma returned (h : Match c a U V) (g : Returns a) :
    ∃ l k r, Steps a (.val l k) ∧ Rep r (l ++ k) ∧ ctx l = source U ∧ ctx k = source V := by
  obtain ⟨l,k,g⟩ := g
  obtain ⟨u,g'⟩ := run_of_steps g
  obtain ⟨_,r,_,_,t⟩ := complete_right g' h
  exact ⟨l,k,r,g,t,value_typed (steps_typed g h.panel)⟩

lemma returns_seal {r : Bool} (h : Match c a (T ++ V) (S ++ V ++ V)) (g : Returns a) :
    Returns (.one (.seal r (source S) (source V) (source T) (source V)) a) := by
  obtain ⟨l,k,_,g,-,o,c⟩ := returned h g
  rw [source_app] at o
  rw [source_app,source_app] at c
  obtain ⟨m,e,rfl,hm,he⟩ := split_ctx o
  obtain ⟨p,c,rfl,hp,hc⟩ := split_ctx c
  have hp' := hp
  obtain ⟨p,d,rfl,hp,hd⟩ := split_ctx hp
  refine Returns.back ?_ ((Elementary.under _ g).trans (one_step (.seal hp hm hp')))
  obtain ⟨i,F⟩ : ∃ i, Fold (if r then e else d) (if r then d else e) i := by
    cases r
    exacts [Fold.exists (hd.trans he.symm),Fold.exists (he.trans hd.symm)]
  have hi : ctx i = source V := by
    refine F.types.1.trans ?_
    cases r
    exacts [hd,he]
  obtain ⟨k,G⟩ := Fold.exists (hi.trans hc.symm)
  exact book_returns (s:=joinOrder r p m) (k:=k) ⟨trivial,trivial⟩ ⟨_,_,⟨rfl,F⟩,rfl,G⟩

theorem Match.returns (h : Match c a U V) (ok : a.proper) : Returns a := by
  induction h with
  | done o r => exact book_returns o r
  | cut hp hq hx hy hr => exact returns_cut hp hq hx hy hr
  | send hp e hc hq hz o hr =>
    exact (Elementary.send_returns_iff hz hq.sound hp.sound hr ((face_iff _).mp o)).mpr ok
  | @ex s w c α β a U V e d w' u h i =>
    subst e
    obtain ⟨l,k,r,g,-,t,-⟩ := returned h (i ok)
    obtain ⟨m,o⟩ := Route.exists (s.perm α) (t.trans source_look)
    exact Returns.back ⟨_,_,one_step (.returnRoute o)⟩ (Elementary.under _ g)
  | wk e h i =>
    obtain ⟨l,k,r,g,-⟩ := returned h (i ok)
    exact Returns.back ⟨_,_,one_step .returnPad⟩ (Elementary.under _ g)
  | par e h i =>
    obtain ⟨l,k,r,g,-,t,-⟩ := returned h (i ok)
    obtain ⟨x,l,rfl,_,t⟩ := cons_ctx t
    obtain ⟨y,l,rfl,_,t⟩ := cons_ctx t
    exact Returns.back ⟨_,_,one_step .returnPar⟩ (Elementary.under _ g)
  | ctr e h i =>
    obtain ⟨l,k,r,g,-,t,-⟩ := returned h (i ok)
    obtain ⟨x,l,rfl,hx,t⟩ := cons_ctx t
    obtain ⟨y,l,rfl,hy,t⟩ := cons_ctx t
    obtain ⟨z,o⟩ := AddCell.exists (hx.trans hy.symm)
    exact Returns.back ⟨_,_,one_step (.returnAdd o)⟩ (Elementary.under _ g)
  | mix hn hm hd e h h' i i' =>
    obtain ⟨l,k,r,g,-,-,t⟩ := returned h (i ok.1)
    obtain ⟨m,k',r',g',-,-,t'⟩ := returned h' (i' ok.2)
    obtain ⟨P,K,o⟩ := Parallel.total l m (t.trans t'.symm)
    exact (book_returns (a:=.zip _ _ _) trivial o).back
      ((Elementary.both _ g g').trans (one_step .combine))
  | tensor hn hm hd e h h' i i' =>
    obtain ⟨l,k,r,g,-,o,t⟩ := returned h (i ok.1)
    obtain ⟨m,k',r',g',-,o',t'⟩ := returned h' (i' ok.2)
    obtain ⟨x,l,rfl,_,_⟩ := cons_ctx o
    obtain ⟨y,m,rfl,_,_⟩ := cons_ctx o'
    obtain ⟨z,P,K,o⟩ := Rejoin.total x y l m (t.trans t'.symm)
    exact Returns.back ⟨_,_,Elementary.rejoin_steps o⟩ (Elementary.both _ g g')
  | fire hA hL hM hD hU hQ hz hr v h h' i i' =>
    obtain ⟨l,k,r,g,t,o,c⟩ := returned h (i ok.1)
    obtain ⟨m,k',r',g',t',o',c'⟩ := returned h' (i' ok.2)
    obtain ⟨x,l,rfl,hx,_⟩ := cons_ctx o
    obtain ⟨y,m,rfl,hy,_⟩ := cons_ctx o'
    have safe := fun n => run_correct n
    subst hx hy hA
    obtain ⟨P,K,o⟩ := Principal.total (safe _).1 (safe _).2 (Nat.lt_succ_of_le hr) hz
      (c.trans v.types.symm) (c'.trans v.types.symm) t.sound t'.sound hQ.sound
    exact Returns.back ⟨_,_,Elementary.principal_steps (Elementary.run_steps _) o⟩
      (Elementary.both _ g g')
  | turn e d h i =>
    obtain ⟨l,k,r,g,-⟩ := returned h (i ok)
    exact Returns.back ⟨_,_,one_step .swap⟩ (Elementary.under _ g)
  | wait hK hH hD hU hq hy hr u h i =>
    subst hK hH hD hU
    obtain ⟨l,k,g⟩ := i ok
    obtain ⟨_,g'⟩ := run_of_steps g
    obtain ⟨_,_,_,-,h⟩ := reflect_run (kept_iff.mpr g') h
    obtain ⟨r,rfl,t,v,w⟩ := h.val
    cases w with
    | cons a w =>
      exact (returns_seal (match_second hq t hy a.1 hr u v w)
        (returns_cut hq t.pivot hy a.1 hr)).back
          ((Elementary.under _ g).trans (one_step .second))
  | «seal» hK hH hD hU h i =>
    subst hK hH hD
    exact returns_seal h (i ok)

/-- Return is decided by the marks that are present now. -/
theorem returns_iff (h : Match c a U V) : Returns a ↔ a.proper :=
  ⟨Returns.proper,h.returns⟩

theorem ends_iff (h : Match c a U V) : Ends c ↔ a.proper :=
  (returns_together h).trans (returns_iff h)

/-! ## Progress -/

section
variable {τ : Type} {R : Label → τ → τ → Prop} {i₁ i₂ i₃ : τ}

/-- The first visible move of a run, after a block of silent moves. -/
lemma first_visible (h : Run R u i₁ i₂) (ne : visible u ≠ []) :
    ∃ n k t t' v, Quiet R n i₁ t ∧ k ≠ .silent ∧ R k t t' ∧ Run R v t' i₂ ∧
      visible u = k::visible v := by
  induction h with
  | nil => exact (ne rfl).elim
  | @cons k v a b c e g i =>
    by_cases o : k = .silent
    · subst o
      rw [visible_quiet] at ne ⊢
      obtain ⟨n,k,t,t',v',q,o,e',g,w⟩ := i ne
      exact ⟨n+1,k,t,t',v',.cons e q,o,e',g,w⟩
    · exact ⟨0,k,a,b,v,.nil _,o,e,g,by rw [visible_cons]; simp [visible,o]⟩

lemma no_visible (h : Run R u i₁ i₂) (e : visible u = []) : ∃ n, Quiet R n i₁ i₂ := by
  induction h with
  | nil => exact ⟨0,.nil _⟩
  | @cons k v a b c g h i =>
    by_cases o : k = .silent
    · subst o
      rw [visible_quiet] at e
      obtain ⟨n,q⟩ := i e
      exact ⟨n+1,.cons g q⟩
    · rw [visible_cons] at e
      simp [visible,o] at e
end

/-- Bookkeeping happens inside a frame whose proof is finished. The
state is not touched. -/
theorem quiet_keeps (g : Beat j a b) (e : j = .silent) (h : Match c a U V) : Match c b U V := by
  induction h generalizing b with
  | done o r hr u v =>
    obtain ⟨-,o',r'⟩ := g.book o r
    exact .done o' r' hr u v
  | cut => cases g with | root g => cases g <;> cases e
  | send =>
    cases g with
    | root g => cases g <;> cases e
  | ex e' d w u h i =>
    cases g with
    | root g => cases g; cases e
    | one g => exact .ex e' d w u (i g)
  | wk e' h i =>
    cases g with
    | root g => cases g; cases e
    | one g => exact .wk e' (i g)
  | par e' h i =>
    cases g with
    | root g => cases g; cases e
    | one g => exact .par e' (i g)
  | ctr e' h i =>
    cases g with
    | root g => cases g; cases e
    | one g => exact .ctr e' (i g)
  | mix hn hm hd e' h h' i i' =>
    cases g with
    | root g => cases g; cases e
    | left g => exact .mix hn hm hd e' (i g) h'
    | right g => exact .mix hn hm hd e' h (i' g)
  | tensor hn hm hd e' h h' i i' =>
    cases g with
    | root g => cases g; cases e
    | left g => exact .tensor hn hm hd e' (i g) h'
    | right g => exact .tensor hn hm hd e' h (i' g)
  | fire hA hL hM hD hU hQ hz hr v h h' i i' =>
    cases g with
    | root g => cases g <;> cases e
    | left g => exact .fire hA hL hM hD hU hQ hz hr v (i g) h'
    | right g => exact .fire hA hL hM hD hU hQ hz hr v h (i' g)
  | turn e' d h i =>
    cases g with
    | root g => cases g; cases e
    | one g => exact .turn e' d (i g)
  | wait hK hH hD hU hq hy hr u h i =>
    cases g with
    | root g => cases g; cases e
    | one g => exact .wait hK hH hD hU hq hy hr u (i g)
  | «seal» hK hH hD hU h i =>
    cases g with
    | root g => cases g; cases e
    | one g => exact .seal hK hH hD hU (i g)

lemma quiet_match (g : Quiet Beat n a b) (h : Match c a U V) : Match c b U V := by
  induction g with
  | nil => exact h
  | cons e _ i => exact i (quiet_keeps e rfl h)

/-- A proper pair has returned or can make a visible move to another
proper pair. The syntax needs at most two equations for it. -/
theorem progress (h : Match c a U V) (ok : a.proper) : (∃ r, c = .done r) ∨
    ∃ k n i c' b, k ≠ .silent ∧ n ≤ debt a ∧ i ≤ 2 ∧ Answer Beat k n a b ∧
      Answer Go k i c c' ∧ Match c' b U V ∧ b.proper := by
  obtain ⟨l,k,g⟩ := h.returns ok
  obtain ⟨u,g⟩ := run_of_steps g
  by_cases ne : visible u = []
  · obtain ⟨n,q⟩ := no_visible g ne
    obtain ⟨r,e,-⟩ := exit_right (quiet_match q h)
    exact .inl ⟨r,e⟩
  · obtain ⟨n,j,a',b,v,q,o,e,t,-⟩ := first_visible g ne
    have rt : Returns b := ⟨l,k,t.steps⟩
    obtain ⟨i,c',s,w,h⟩ := reflect e (quiet_match q h) rt.lively
    exact .inr ⟨j,n,i,c',b,o,(Nat.le_add_right _ _).trans q.bound,s,.move q e,w,h,rt.proper⟩

/-! ## A completed phase does directed work -/

/-- No part of the state still has to meet the cut formula. -/
def Ctl.idle : Ctl → Prop
  | .done _ => True
  | .send _ _ _ w _ => busy w = false
  | .ex _ _ c | .wk _ c | .par c | .ctr c | .turn _ _ c | .seal _ _ _ _ c => c.idle
  | .mix _ _ _ a b | .tensor _ _ _ a b => a.idle ∧ b.idle
  | .cut .. | .fire .. | .wait .. => False

lemma busy_act (s : Shuffle) (w : Mask) : busy (s.act w) = busy w :=
  ((s.perm w).any_eq).symm

@[simp] lemma busy_false (A : Formula) (w : Mask) : busy ((A,false)::w) = busy w := rfl
@[simp] lemma busy_true (A : Formula) (w : Mask) : busy ((A,true)::w) = true := rfl

/-- An administrative move does not finish the work on a cut, and does
not start any. -/
theorem Go.idle (h : Go j c c') (e : j.flag = false) : c'.idle ↔ c.idle := by
  induction h with
  | ex => simp only [Ctl.idle,busy_act]
  | mix => simp only [Ctl.idle,busy_app,Bool.or_eq_false_iff]
  | tensor => simp only [Ctl.idle,busy_false,busy_app,Bool.or_eq_false_iff]
  | left | right => simp [Ctl.idle,port]
  | one | ax => simp only [Ctl.idle]; exact ⟨fun _ => rfl,fun _ => trivial⟩
  | _ => first
    | exact Iff.rfl
    | (simp_all only [Ctl.idle,and_self,busy_false]; done)
    | exact absurd e (by decide)

/-- A run that starts with an active cut and ends without one makes a
directed move. -/
theorem genuine (h : Run Go u c c') (a : ¬ c.idle) (b : c'.idle) : ∃ k ∈ u, k.flag = true := by
  by_contra o
  push Not at o
  have key : c'.idle ↔ c.idle := by
    clear a b
    induction h with
    | nil => exact Iff.rfl
    | @cons k v _ _ _ e _ i =>
      exact (i fun k m => o k (List.mem_cons_of_mem _ m)).trans
        (e.idle (by simpa using o k (List.mem_cons_self ..)))
  exact a (key.mp b)

/-- Both sides of a completed phase make the same directed moves, and
there is at least one. -/
theorem genuine_phase (g : Run Go u (.cut A L M p q) (.done r))
    (h : Match (.cut A L M p q) a U V) : ∃ v l k, Run Beat v a (.val l k) ∧
      visible v = visible u ∧ Rep r (l ++ k) ∧ (∃ i ∈ u, i.flag = true) ∧
      ∃ i ∈ v, i.flag = true := by
  obtain ⟨v,l,k,o,e,t⟩ := complete_left g h
  obtain ⟨i,m,f⟩ := genuine g id trivial
  have m' : i ∈ visible v := by
    rw [e]
    exact mem_visible.mpr ⟨m,by rintro rfl; cases f⟩
  exact ⟨v,l,k,o,e,t,⟨i,m,f⟩,i,(mem_visible.mp m').1,f⟩

end PWS.LKStar.Units.Structural.Stepwise
