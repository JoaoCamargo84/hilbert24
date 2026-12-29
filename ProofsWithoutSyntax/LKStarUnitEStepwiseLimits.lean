import ProofsWithoutSyntax.LKStarUnitEStepwiseWork
import ProofsWithoutSyntax.LKStarUnitEElementaryLimits

/-! # What unrestricted reflection would require

The clauses are stated for an arbitrary relation on states and panels.
Answers may have any finite length. The only condition on them is that
an administrative move is not answered by directed work. The relation
`Match` satisfies the clauses for the moves whose target keeps a hit on
every send link. For all moves of G8d no relation satisfies them that
contains the entry of the sample phase below. The live-mark check of G8d
does not change this. -/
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
open PWS.LKStar.Units.Structural.Elementary (Panel Link Branch Redex Tick Steps Paired)

variable {A B X Y : Formula} {L M D : Seq} {p q r Q : Code} {n : ℕ} {x y z : Slot}
  {l m d e f k s : Rows} {U V S T : Mask} {c c' : Ctl} {a b : Panel} {α β γ : Marks} {w t : Mask}
  {j : Label} {u v : List Label} {R : Ctl → Panel → Prop} {l' : Panel}

/-! ## Which moves keep the possibility to return -/

/-- The two heads of every cut inside have dual types. -/
def Fit : Panel → Prop
  | .cut _ x _ y _ => y.ty = x.ty.dual
  | .one _ a => Fit a
  | .two _ a b => Fit a ∧ Fit b
  | _ => True

lemma Book.fit {a : Panel} (o : Book a) : Fit a := by
  induction a with
  | one _ _ i => exact i o.2
  | two => exact o.elim
  | cut => exact o.elim
  | _ => trivial

theorem Match.fit (h : Match c a U V) : Fit a := by
  induction h with
  | done o => exact Book.fit o
  | cut _ _ p q => exact q.trans (congrArg _ p.symm)
  | send => trivial
  | mix _ _ _ _ _ _ i j | tensor _ _ _ _ _ _ i j => exact ⟨i,j⟩
  | fire _ _ _ _ _ _ _ _ _ _ _ i j => exact ⟨i,j⟩
  | _ => assumption

/-- A receiver of type truth has a blank partner, so it is never sent
with a mark. This is where the types of the two heads are used. -/
theorem Redex.proper (h : Redex a b) (e : event a b ≠ .split) (f : Fit a) (o : a.proper) :
    b.proper := by
  cases h with
  | split => exact (e rfl).elim
  | @left n x y _ _ h k =>
    refine ⟨by simp [Proper,quiet,h],fun t => (k ?_).elim⟩
    rw [bot_gap (x:=y) (Eq.trans f (congrArg _ t))]; rfl
  | @right n x y _ _ k h =>
    refine ⟨by simp [Proper,quiet,h],fun t => (k ?_).elim⟩
    have g : x.ty = top.dual := by rw [← t,show y.ty = _ from f,dual_dual]
    rw [bot_gap g]; rfl
  | route g => exact ⟨fun x m => o.1 x (g.mem_iff.mp m),fun t x m => o.2 t x (g.mem_iff.mp m)⟩
  | pad | par | add => simpa [Panel.proper,Elementary.Productive] using o
  | mix =>
    exact ⟨⟨(proper_app.mp o.1).1,fun t x m => o.2 t x (List.mem_append_left _ m)⟩,
      (proper_app.mp o.1).2,fun t x m => o.2 t x (List.mem_append_right _ m)⟩
  | tensor =>
    have g := proper_app.mp (proper_false.mp o.1)
    refine ⟨⟨proper_false.mpr g.1,fun t x m => o.2 t x ?_⟩,
      proper_false.mpr g.2,fun t x m => o.2 t x ?_⟩
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (by simpa using m))
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (by simpa using m))
  | fire g =>
    have g' := proper_app.mp (proper_true.mp o.1).2
    exact ⟨⟨proper_false.mpr g'.1,fun t => by cases g.trans t⟩,
      proper_false.mpr g'.2,fun t => by cases g.trans t⟩
  | firstL | firstR => exact trivial
  | _ => trivial

/-- Only the move that copies a mark can put it on a blank socket. -/
theorem Beat.proper (h : Beat j a b) (e : j ≠ .split) (f : Fit a) (o : a.proper) : b.proper := by
  induction h with
  | root h => exact Redex.proper h e f o
  | one _ i => exact i e f o
  | left _ i => exact ⟨i e f.1 o.1,o.2⟩
  | right _ i => exact ⟨o.1,i e f.2 o.2⟩

lemma Quiet.proper {n : ℕ} (h : Quiet Beat n a b) (m : Match c a U V) (o : a.proper) :
    b.proper ∧ Match c b U V := by
  induction h with
  | nil => exact ⟨o,m⟩
  | cons e _ i => exact i (quiet_keeps e rfl m) (Beat.proper e (by decide) m.fit o)

lemma Answer.proper {n : ℕ} (h : Answer Beat j n a b) (m : Match c a U V) (e : j ≠ .split)
    (o : a.proper) : b.proper := by
  cases h with
  | idle => exact o
  | move q g =>
    have k := q.proper m o
    exact Beat.proper g e k.2.fit k.1

/-- A related state keeps the possibility to return under every move
of the strategy other than the copy of a mark. -/
theorem Go.keeps (g : Go j c c') (e : j ≠ .split) (h : Match c a U V) (o : Ends c) :
    Ends c' := by
  obtain ⟨_,b,t,h'⟩ := forward g h
  exact (ends_iff h').mpr (t.proper h e ((ends_iff h).mp o))

lemma flag_split (h : j.flag = false) : j ≠ .split := by rintro rfl; cases h

lemma run_keeps (g : Run Go u c c') (e : ∀ j ∈ u, j.flag = false) (h : Match c a U V)
    (o : Ends c) : Ends c' := by
  induction g generalizing a with
  | nil => exact o
  | cons k _ i =>
    obtain ⟨_,b,-,h'⟩ := forward k h
    exact i (fun j m => e j (List.mem_cons_of_mem _ m)) h'
      (Go.keeps k (flag_split (e _ (List.mem_cons_self ..))) h o)

/-! ## The check on send rows fails in one way only -/

lemma live_nil : live l = [] ↔ l.any bit = false := by
  rw [← not_iff_not,← ne_eq,live_iff,Bool.not_eq_false]

lemma any_bit_perm (g : α.Perm β) : (input α).any bit = (input β).any bit := (g.map _).any_eq

/-- A redex from a panel with live send rows to one without is a mix
with a hitless part. -/
theorem Redex.lost (h : Redex a b) (o : Lively a) (e : ¬ Lively b) :
    ∃ n A z f w t, a = .send n A z f (w ++ t) ∧
      b = .two .mix (.send n A z f w) (.send n A z f t) ∧
      (live (input w) = [] ∨ live (input t) = []) := by
  cases h with
  | @mix n z f A t w =>
    refine ⟨n,A,z,f,w,t,rfl,rfl,?_⟩
    by_contra k
    exact e ⟨fun i => k (.inl i),fun i => k (.inr i)⟩
  | @left n x y _ _ h =>
    refine (e ?_).elim
    cases x with
    | gap => exact (h rfl).elim
    | hit => exact live_iff.mpr rfl
  | @right n x y _ _ _ h =>
    refine (e ?_).elim
    cases y with
    | gap => exact (h rfl).elim
    | hit => exact live_iff.mpr rfl
  | route g =>
    refine (e ?_).elim
    change live _ ≠ [] at o
    change live _ ≠ []
    rw [live_iff] at o ⊢
    rwa [any_bit_perm g]
  | pad => exact (e o).elim
  | @par n x y z f A w =>
    refine (e ?_).elim
    change live _ ≠ [] at o
    change live _ ≠ []
    rw [live_iff] at o ⊢
    simpa [bit_par,or_assoc] using o
  | add g =>
    refine (e ?_).elim
    change live _ ≠ [] at o
    change live _ ≠ []
    rw [live_iff] at o ⊢
    simpa [bit_add g,or_assoc] using o
  | split g =>
    refine (e ?_).elim
    change live _ ≠ [] at o
    change live _ ≠ []
    rw [live_iff] at o ⊢
    simpa [bit_add g,or_assoc] using o
  | tensor | fire => exact (e ⟨live_iff.mpr rfl,live_iff.mpr rfl⟩).elim
  | _ => exact (e trivial).elim

theorem Beat.lost (h : Beat j a b) (o : Lively a) (e : ¬ Lively b) :
    ∃ i, j = .cross .mix i := by
  induction h with
  | root h =>
    obtain ⟨_,_,_,_,_,_,rfl,rfl,-⟩ := Redex.lost h o e
    exact ⟨_,rfl⟩
  | one _ i => exact i o e
  | left _ i => exact i o.1 fun k => e ⟨k,o.2⟩
  | right _ i => exact i o.2 fun k => e ⟨o.1,k⟩

/-! ## The clauses -/

/-- What a correspondence would have to satisfy when the panels move by
the relation G. An answer is any finite run. An administrative move is
answered by administrative moves. The last two clauses are the exits. -/
structure Exact (G : Label → Panel → Panel → Prop) (R : Ctl → Panel → Prop) : Prop where
  forward : ∀ {j c c' a}, R c a → Go j c c' → ∃ v b, Run G v a b ∧
    (j.flag = false → ∀ k ∈ v, k.flag = false) ∧ R c' b
  reflect : ∀ {j c a b}, R c a → G j a b → ∃ v c', Run Go v c c' ∧
    (j.flag = false → ∀ k ∈ v, k.flag = false) ∧ R c' b
  left : ∀ {r a}, R (.done r) a → Returns a
  right : ∀ {c l k}, R c (.val l k) → Ends c

section
variable {τ : Type} {G : Label → τ → τ → Prop} {i₁ i₂ : τ}

lemma answer_flags {n : ℕ} (h : Answer G j n i₁ i₂) : ∃ v, Run G v i₁ i₂ ∧
    (j.flag = false → ∀ k ∈ v, k.flag = false) := by
  cases h with
  | idle => exact ⟨[],.nil _,fun _ _ m => by cases m⟩
  | @move _ m _ _ _ q g =>
    refine ⟨_,q.run.trans (.cons g (.nil _)),fun e k h => ?_⟩
    rcases List.mem_append.mp h with h | h
    · rw [(List.mem_replicate.mp h).2]; rfl
    · rw [List.mem_singleton.mp h]; exact e
end

lemma quiet_kept {n : ℕ} (q : Quiet Beat n a b) (h : Match c a U V) : Quiet Kept n a b := by
  induction q with
  | nil => exact .nil _
  | cons e _ i =>
    have h' := quiet_keeps e rfl h
    exact .cons ⟨e,h'.lively⟩ (i h')

/-- Every panel in an answer passes the check on send rows. -/
lemma answer_kept {n : ℕ} (t : Answer Beat j n a b) (h : Match c a U V)
    (h' : Match c' b U V) : Answer Kept j n a b := by
  cases t with
  | idle => exact .idle _
  | move q g => exact .move (quiet_kept q h) ⟨g,h'.lively⟩

/-- The relation of G8f satisfies every clause for the checked moves. -/
theorem match_exact : Exact Kept (fun c a => ∃ U V, Match c a U V) where
  forward := by
    rintro j c c' a ⟨U,V,h⟩ g
    obtain ⟨n,b,t,h'⟩ := Stepwise.forward g h
    obtain ⟨v,o,e⟩ := answer_flags (answer_kept t h h')
    exact ⟨v,b,o,e,U,V,h'⟩
  reflect := by
    rintro j c a b ⟨U,V,h⟩ ⟨g,o⟩
    obtain ⟨i,c',-,t,h'⟩ := Stepwise.reflect g h o
    obtain ⟨v,o,e⟩ := answer_flags t
    exact ⟨v,c',o,e,U,V,h'⟩
  left := by
    rintro r a ⟨U,V,h⟩
    exact (returns_together h).mp ⟨[],r,.nil _⟩
  right := by
    rintro c l k ⟨U,V,h⟩
    exact (returns_together h).mpr ⟨l,k,.refl⟩

/-! ## An obstruction for all moves -/

lemma exact_run {G : Label → Panel → Panel → Prop} (E : Exact G R) (g : Run G u a b)
    (h : R c a) : ∃ v c', Run Go v c c' ∧ R c' b := by
  induction g generalizing c with
  | nil => exact ⟨[],c,.nil _,h⟩
  | cons e _ i =>
    obtain ⟨v,c',o,-,h⟩ := E.reflect h e
    obtain ⟨w,c'',o',h⟩ := i h
    exact ⟨v ++ w,c'',o.trans o',h⟩

lemma exact_go {G : Label → Panel → Panel → Prop} (E : Exact G R) (g : Run Go u c c')
    (h : R c a) : ∃ v b, Run G v a b ∧ R c' b := by
  induction g generalizing a with
  | nil => exact ⟨[],a,.nil _,h⟩
  | cons e _ i =>
    obtain ⟨v,b,o,-,h⟩ := E.forward h e
    obtain ⟨w,d,o',h⟩ := i h
    exact ⟨v ++ w,d,o.trans o',h⟩

/-- Moves whose target can return are enough for every returning run. -/
lemma run_between {G : Label → Panel → Panel → Prop}
    (lo : ∀ {i a b}, Beat i a b → Returns b → G i a b) (g : Run Beat u a b) (r : Returns b) :
    Run G u a b := by
  induction g with
  | nil => exact .nil _
  | cons e g i => exact .cons (lo e (r.back g.steps)) (i r)

/-- Let G have every move whose target can return, and only moves of
G8d. Then the clauses imply that administrative moves of G keep the
possibility to return. The state may be any state that the strategy
reaches from a related entry, as recorded by Match. -/
theorem Exact.between {G : Label → Panel → Panel → Prop} (E : Exact G R)
    (lo : ∀ {i a b}, Beat i a b → Returns b → G i a b) (hi : ∀ {i a b}, G i a b → Beat i a b)
    (m : Match c l' U V) (h : R c a) (o : Returns a) (g : G j a b) (e : j.flag = false) :
    Returns b := by
  have o' : Ends c := by
    obtain ⟨l,k,s⟩ := o
    obtain ⟨u,s⟩ := run_of_steps s
    obtain ⟨v,c',g',h'⟩ := exact_run E (run_between lo s ⟨_,_,.refl⟩) h
    obtain ⟨w,r,g''⟩ := E.right h'
    exact ⟨_,r,g'.trans g''⟩
  obtain ⟨v,c',t,f,h'⟩ := E.reflect h g
  obtain ⟨w,r,t'⟩ := run_keeps t (f e) m o'
  obtain ⟨z,d,q,h''⟩ := exact_go E t' h'
  exact (E.left h'').back (Run.map (S:=Beat) id (fun g => hi g) q).steps

/-- In particular this holds for all moves of G8d. -/
theorem Exact.returns (E : Exact Beat R) (m : Match c l' U V) (h : R c a) (o : Returns a)
    (g : Beat j a b) (e : j.flag = false) : Returns b :=
  E.between (fun h _ => h) id m h o g e

/-- The same along a run from the entry. -/
theorem Exact.closed (E : Exact Beat R) {a₀ : Panel} (m : Match c l' U V) (h : R c a₀)
    (s : Run Beat u a₀ a) (o : Returns a) (g : Beat j a b) (e : j.flag = false) :
    Returns b := by
  obtain ⟨v,c',t,h'⟩ := exact_run E s h
  obtain ⟨_,_,-,-,m'⟩ := forward_run t m
  exact E.returns m' h' o g e

/-- A mix with an empty part. It is administrative when no mark is
left on the row, and neither premise order nor marks can repair it. -/
theorem empty_part (o : Paired (input α)) :
    Beat (.cross .mix (busy (pattern α))) (.send n A z f α)
      (.two .mix (.send n A z f α) (.send n A z f [])) ∧
    ¬ Returns (.two .mix (.send n A z f α) (.send n A z f [])) := by
  constructor
  · have g : Redex (.send n A z f (α ++ [])) (.two .mix (.send n A z f α) (.send n A z f [])) :=
      .mix o (fun x m => absurd m (Multiset.notMem_zero x))
    rw [List.append_nil] at g
    exact .root g
  · intro h
    exact h.lively.2 rfl

/-! ## A concrete entry -/

namespace Sample

open PWS.LKStar.Units.Structural.Compound.Examples (PQ pn qn pp qp full supply pq_sound full_sound)

abbrev goal := conj Compound.Examples.P Compound.Examples.Q
abbrev level := rank goal - 1

/-- A principal cut on a conjunction. The left operand is a tensor of
two axioms and the right operand a mix of two axioms. -/
abbrev start : Panel := .cut (level + 1) (PQ 0 1) [pn 0,qn 1] full supply

abbrev taken : Panel :=
  .send level goal full supply [(PQ 0 1,true),(pn 0,false),(qn 1,false)]

/-- The principal conjunction has been met. No premise has a mark. -/
abbrev met : Panel := .two (.fire level full supply)
  (.send level goal full supply [(pp 0,false),(pn 0,false)])
  (.send level goal full supply [(qp 1,false),(qn 1,false)])

/-- An empty part is split off from the first premise. -/
abbrev stuck : Panel := .two (.fire level full supply)
  (.two .mix (.send level goal full supply [(pp 0,false),(pn 0,false)])
    (.send level goal full supply []))
  (.send level goal full supply [(qp 1,false),(qn 1,false)])

lemma take : Redex start taken :=
  .left (n:=level) (x:=PQ 0 1) (y:=full) (by simp [Cell.val]) (by simp [par,Cell.val]) trivial

lemma meet : Redex taken met :=
  .fire (j:=atom 0 false 0) (h:=atom 1 false 1) (w:=[(pn 0,false)]) (t:=[(qn 1,false)])
    rfl (Paired.ax 0 0) (Paired.ax 1 1)

lemma entry : ∃ c U V, Match c start U V := by
  obtain ⟨p,s⟩ := factor_code (pq_sound 0 1 (by decide)).factor
  obtain ⟨q,t⟩ := factor_code full_sound.factor
  exact ⟨_,_,_,.entry (s.rep (pq_sound 0 1 (by decide))) (t.rep full_sound) rfl⟩

lemma run : Run Beat [.take true,.meet] start met :=
  .cons (.root take) (.cons (.root meet) (.nil _))

/-- A row without marks passes the check. -/
lemma unmarked {w : Marks} (h : ∀ x, (x,true) ∉ w) : Elementary.Productive goal w :=
  ⟨fun x m => (h x m).elim,fun _ => h⟩

lemma met_returns : Returns met := by
  obtain ⟨c,U,V,m⟩ := entry
  have k : Run Kept [.take true,.meet] start met :=
    .cons ⟨.root take,live_iff.mpr rfl⟩
      (.cons ⟨.root meet,live_iff.mpr rfl,live_iff.mpr rfl⟩ (.nil _))
  obtain ⟨_,c',-,-,m'⟩ := reflect_run k m
  exact m'.returns ⟨unmarked (by simp),unmarked (by simp)⟩

lemma split : Beat (.cross .mix false) met stuck :=
  .left (empty_part (α:=[(pp 0,false),(pn 0,false)]) (Paired.ax 0 0)).1

lemma stuck_fails : ¬ Returns stuck := fun h => h.lively.1.2 rfl

/-- No mark is at a blank socket here. -/
lemma stuck_proper : stuck.proper := by
  exact ⟨⟨unmarked (by simp),unmarked (by simp)⟩,unmarked (by simp)⟩

/-- The last of the three moves is administrative. It leaves a panel
without a return, although the panel before it has one. -/
theorem facts : Run Beat [.take true,.meet] start met ∧ Returns met ∧
    Beat (.cross .mix false) met stuck ∧ ¬ Returns stuck :=
  ⟨run,met_returns,split,stuck_fails⟩

end Sample

/-- No relation satisfies the clauses for every move of G8d at this
entry. Its syntactic side may be any state related by Match. -/
theorem no_exact (m : Match c Sample.start U V) (E : Exact Beat R) : ¬ R c Sample.start :=
  fun h => Sample.stuck_fails (E.closed m h Sample.run Sample.met_returns Sample.split rfl)

/-- The hypothesis of the previous theorem is met by supplied proofs. -/
theorem no_exact_entry : ∃ c U V, Match c Sample.start U V ∧
    ∀ R, Exact Beat R → ¬ R c Sample.start := by
  obtain ⟨c,U,V,m⟩ := Sample.entry
  exact ⟨c,U,V,m,fun _ E => no_exact m E⟩

/-- A system of graph moves that keeps the completed runs has to refuse
the step from met to stuck. Otherwise the clauses fail at the entry. -/
theorem no_exact_between {G : Label → Panel → Panel → Prop} (E : Exact G R)
    (lo : ∀ {i a b}, Beat i a b → Returns b → G i a b) (hi : ∀ {i a b}, G i a b → Beat i a b)
    (s : G (.cross .mix false) Sample.met Sample.stuck) (m : Match c Sample.start U V) :
    ¬ R c Sample.start := by
  intro h
  obtain ⟨_,_,t,h'⟩ := exact_run E (run_between lo Sample.run Sample.met_returns) h
  obtain ⟨_,_,-,-,m'⟩ := forward_run t m
  exact Sample.stuck_fails (E.between lo hi m' h' Sample.met_returns s rfl)

/-- The live-mark check of G8d. Every mark of the target is at a hit. -/
def Held (j : Label) (a b : Panel) : Prop := Beat j a b ∧ b.proper

/-- It keeps every completed run. -/
theorem held_iff : Run Held u a (.val s k) ↔ Run Beat u a (.val s k) :=
  ⟨fun h => h.map id And.left,fun h => run_between (fun g r => ⟨g,r.proper⟩) h ⟨_,_,.refl⟩⟩

/-- It is not enough for the clauses, because the empty part of the
step has no mark. -/
theorem no_exact_held : ∃ c U V, Match c Sample.start U V ∧
    ∀ R, Exact Held R → ¬ R c Sample.start := by
  obtain ⟨c,U,V,m⟩ := Sample.entry
  exact ⟨c,U,V,m,fun _ E => no_exact_between E (fun g r => ⟨g,r.proper⟩) And.left
    ⟨Sample.split,Sample.stuck_proper⟩ m⟩

/-! ## Routing never has to stop -/

/-- An exchange by the identity is a redex at every send link. The
panels stay proper and keep their hits, so neither check bounds the
number of crossings. -/
theorem endless (n : ℕ) (A : Formula) (z : Slot) (f : Rows) (α : Marks) :
    ∃ g : ℕ → Panel, g 0 = .send n A z f α ∧
      (∀ i, Beat (.cross .ex (busy (pattern α))) (g i) (g (i+1))) ∧
      (∀ i, (g i).proper ↔ Elementary.Productive A α) ∧ ∀ i, Lively (g i) ↔ live (input α) ≠ [] := by
  let g : ℕ → Panel := fun i => (Panel.one (.route α α))^[i] (.send n A z f α)
  have next (i : ℕ) : g (i+1) = .one (.route α α) (g i) := Function.iterate_succ_apply' ..
  refine ⟨g,rfl,fun i => ?_,fun i => ?_,fun i => ?_⟩
  · induction i with
    | zero => exact .root (.route (.refl _))
    | succ i ih => rw [next (i+1)]; nth_rw 1 [next i]; exact .one ih
  · induction i with
    | zero => exact Iff.rfl
    | succ i ih => rw [next i]; exact ih
  · induction i with
    | zero => exact Iff.rfl
    | succ i ih => rw [next i]; exact ih

end PWS.LKStar.Units.Structural.Stepwise
