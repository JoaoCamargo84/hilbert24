import ProofsWithoutSyntax.LKStarUnitEGentzenStrict
import ProofsWithoutSyntax.LKStarUnitEGentzenSingle
import ProofsWithoutSyntax.LKStarUnitEElementaryRuns

/-! Completed eliminations in both calculi. Full LK stops after the cut. LK*W
then merges truth axioms and ends in a literal LK*W proof. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Gentzen

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val)
open PWS.LKStar.Units.Structural.Compound Cell
open PWS.LKStar.Units.Structural.Weak.Full (FPT FProves FGood)
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK Drop Plain Collapse)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open PWS.LKStar.Gentzen (Shuffle)
open Elementary (rule Settle rule_iff rule_lawful forestRule rule_agrees)
open Relation (ReflTransGen)

variable {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula} {Z Z' : Annals Ω}
  {f : Frame Γ Δ Ω i j A} {p p' : Paper Γ} {q q' : Paper Δ} {r r' s u : Paper Ω}
  {E : Type} {e : E} {w : Bool}

/-- Every graph in the full image is the graph of an ordinary proof. -/
theorem paper_exists {X : Annals Γ} (t : Target Γ) (h : JoinOK X) :
    ∃ p : Paper Γ, p.cp.toData.Iso X.toData := by
  obtain ⟨p,a,o,i⟩ := (PWS.LKStar.Units.Structural.Image.full_image_iff t.inc t.fin X).mpr h
  exact ⟨⟨p,a,o⟩,iso_symm i⟩

lemma thin_join {X Z : Annals Γ} (h : PWS.LKStar.Units.Image.Thin X Z) : JoinOK Z ↔ JoinOK X := by
  obtain ⟨W,c⟩ := PWS.LKStar.Units.Image.collapse_exists Z
  have k : Collapse X W := ⟨h.trans c.1,c.2⟩
  exact c.joinOK.symm.trans k.joinOK

/-! ## Settling an ordinary proof -/

/-- One equation, or one merge of truth axioms when the calculus is LK*W. -/
def Tidy (w : Bool) (u r : Paper Ω) : Prop := Related u r ∨ w = true ∧ Merge u r

/-- The end of a phase. The weak result is a proof of LK*W. -/
def Settled (w : Bool) (u r : Paper Ω) : Prop :=
  ReflTransGen (Tidy w) u r ∧ (w = true → Strict r)

lemma Related.source {u v : Paper Ω} (h : ReflTransGen (Tidy w) v r) (e : Related u v) :
    ReflTransGen (Tidy w) u r := .head (.inl e) h

/-- Every merge is one dropped vertex, and the equations are isomorphisms. -/
theorem tidy_drops : ReflTransGen (Tidy w) u r ↔
    ∃ V, u.cp.toData.Iso V.toData ∧
      ReflTransGen (fun U Z : Annals Ω => w = true ∧ Drop U Z) V r.cp := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨_,iso_refl _,.refl⟩
    | tail _ k ih =>
      obtain ⟨V,e,p⟩ := ih
      rcases k with k|⟨g,k⟩
      · have k := related_iff.mp k
        rcases Relation.ReflTransGen.cases_tail p with c|⟨W,p,g,d⟩
        · exact ⟨_,iso_trans e (iso_trans (c ▸ iso_refl _) k),.refl⟩
        · exact ⟨V,e,p.tail ⟨g,Elementary.drop_map d k⟩⟩
      · exact ⟨V,e,p.tail ⟨g,merge_iff.mp k⟩⟩
  · rintro ⟨V,e,p⟩
    -- name every graph on the way by an ordinary proof
    suffices k : ∀ {V W : Annals Ω}, ReflTransGen (fun U Z : Annals Ω => w = true ∧ Drop U Z) V W →
        ∀ u r : Paper Ω, u.cp.toData.Iso V.toData → W.toData.Iso r.cp.toData →
          ReflTransGen (Tidy w) u r from k p u r e (iso_refl _)
    intro V W p
    induction p with
    | refl => exact fun u r e k => .single (.inl (related_iff.mpr (iso_trans e k)))
    | @tail V' W _ d ih =>
      intro u r e k
      -- the larger graph has a proof, because it has one more twin
      have d' := Elementary.drop_map d.2 k
      have ok : JoinOK V' := (thin_join d'.thin).mp r.joins
      obtain ⟨v,hv⟩ := paper_exists r.target ok
      exact (ih u v e (iso_symm hv)).tail
        (.inr ⟨d.1,merge_iff.mpr (d'.source (iso_symm hv))⟩)

lemma Strict.plain (h : Strict r) : Plain r.cp := r.unit_plain.mp h.unit

/-- Settling a proof is settling its graph. The weak result is chosen among
the LK*W proofs of that graph. -/
theorem settled_iff : Settled w u r ↔
    (∃ V, u.cp.toData.Iso V.toData ∧ Settle w V r.cp) ∧ (w = true → Strict r) := by
  unfold Settled Settle
  rw [tidy_drops]
  constructor
  · rintro ⟨⟨V,e,p⟩,n⟩; exact ⟨⟨V,e,p,fun h => (n h).plain⟩,n⟩
  · rintro ⟨⟨V,e,p,_⟩,n⟩; exact ⟨⟨V,e,p⟩,n⟩

/-- In full LK only the equations remain. -/
theorem settled_full : Settled false u r ↔ Related u r := by
  rw [settled_iff,related_iff]
  constructor
  · rintro ⟨⟨V,e,h⟩,_⟩
    obtain rfl := Elementary.settle_full.mp h
    exact e
  · exact fun h => ⟨⟨_,h,Elementary.settle_full.mpr rfl⟩,fun h => by cases h⟩

/-- In LK*W settling computes the collapse of twins. -/
theorem settled_weak : Settled true u r ↔ Collapse u.cp r.cp ∧ Strict r := by
  rw [settled_iff,Elementary.settle_weak]
  exact and_congr_right fun _ => ⟨fun h => h rfl,fun h _ => h⟩

lemma Settled.start (h : Settled w u r) (x : Related u s) : Settled w s r :=
  ⟨Related.source h.1 x.symm,h.2⟩

lemma Settled.result (h : Settled w u r) (y : Related r r') (k : w = true → Strict r') :
    Settled w u r' := ⟨h.1.tail (.inl y),k⟩

/-! ## The outcome of one eliminated cut -/

/-- One complete phase on two ordinary proofs, in full LK or in LK*W. The
weak outcome is itself an LK*W proof. -/
def Outcome (w : Bool) (f : Frame Γ Δ Ω i j A) (p : Paper Γ) (q : Paper Δ) (r : Paper Ω) : Prop :=
  ∃ u, Elim f p q u ∧ Settled w u r

theorem outcome_full : Outcome false f p q r ↔ Elim f p q r := by
  constructor
  · rintro ⟨u,h,k⟩
    exact h.change (.refl _) (.refl _) (settled_full.mp k)
  · exact fun h => ⟨r,h,settled_full.mpr (.refl _)⟩

theorem outcome_weak : Outcome true f p q r ↔
    (∃ u, Elim f p q u ∧ Collapse u.cp r.cp) ∧ Strict r := by
  constructor
  · rintro ⟨u,h,k⟩
    have k := settled_weak.mp k
    exact ⟨⟨u,h,k.1⟩,k.2⟩
  · rintro ⟨⟨u,h,k⟩,g⟩
    exact ⟨u,h,settled_weak.mpr ⟨k,g⟩⟩

lemma Outcome.strict (h : Outcome true f p q r) : Strict r := (outcome_weak.mp h).2

theorem Outcome.weak (h : Outcome true f p q r) : UnitOK r.cp := h.strict.unit

/-- The inputs matter only up to the equations. -/
theorem Outcome.change (h : Outcome w f p q r) (x : Related p p') (y : Related q q') :
    Outcome w f p' q' r := by
  obtain ⟨u,a,b⟩ := h
  exact ⟨u,a.change x y (.refl _),b⟩

theorem Outcome.result (h : Outcome w f p q r) (z : Related r r') (k : w = true → Strict r') :
    Outcome w f p q r' := by
  obtain ⟨u,a,b⟩ := h
  exact ⟨u,a,b.result z k⟩

/-- An outcome projects to the graph operation of its calculus. -/
theorem Outcome.project (h : Outcome w f p q r) : rule w f p.cp q.cp r.cp := by
  obtain ⟨u,a,b⟩ := h
  obtain ⟨⟨V,e,k⟩,_⟩ := settled_iff.mp b
  exact (rule_iff f).mpr ⟨V,a.project.map (iso_refl _) (iso_refl _) e,k⟩

lemma settle_map {U : Annals Ω} (h : Settle w U Z) (e : Z.toData.Iso Z'.toData) :
    ∃ V, U.toData.Iso V.toData ∧ Settle w V Z' := by
  cases w
  · obtain rfl := Elementary.settle_full.mp h
    exact ⟨Z',e,Elementary.settle_full.mpr rfl⟩
  · exact Elementary.settle_weak.mpr
      ((Elementary.settle_weak.mp ⟨U,iso_refl _,h⟩).map (iso_refl _) e)

/-- The proofs that a calculus returns, one for every graph of its image. -/
lemma returned {U : Annals Ω} (k : Target Ω) (j : JoinOK Z) (h : Settle w U Z) :
    ∃ r : Paper Ω, r.cp.toData.Iso Z.toData ∧ (w = true → Strict r) := by
  cases w
  · obtain ⟨r,i⟩ := paper_exists k j
    exact ⟨r,i,fun h => by cases h⟩
  · obtain ⟨r,s,i⟩ := strict_exists k j ((PWS.LKStar.Units.Image.unitOK_plain j).mpr (h.2 rfl))
    exact ⟨r,i,fun _ => s⟩

/-- Every graph outcome is reached from the two given proofs. -/
theorem outcome_lifts (f : Frame Γ Δ Ω i j A) (o : Perm.Incomp Ω) (h : rule w f p.cp q.cp Z) :
    ∃ r, Outcome w f p q r ∧ r.cp.toData.Iso Z.toData := by
  obtain ⟨U,a,b⟩ := (rule_iff f).mp h
  obtain ⟨u,k,e⟩ := lift_output f p.target q.target o a
  obtain ⟨r,i,s⟩ := returned ⟨o,f.finite p.target q.target⟩
    ((rule_lawful w).sound h o p.joins q.joins) b
  obtain ⟨V,g,c⟩ := settle_map b (iso_symm i)
  exact ⟨r,⟨u,k,settled_iff.mpr ⟨⟨V,iso_trans e g,c⟩,s⟩⟩,i⟩

theorem outcome_iff (f : Frame Γ Δ Ω i j A) :
    Outcome w f p q r ↔ rule w f p.cp q.cp r.cp ∧ (w = true → Strict r) := by
  refine ⟨fun h => ⟨h.project,h.choose_spec.2.2⟩,fun ⟨h,g⟩ => ?_⟩
  obtain ⟨s,k,e⟩ := outcome_lifts f r.target.inc h
  exact k.result (related_iff.mpr e) g

theorem outcome_forest (f : Frame Γ Δ Ω i j A) :
    Outcome w f p q r ↔ forestRule w f p.cp q.cp r.cp ∧ (w = true → Strict r) :=
  (outcome_iff f).trans (and_congr_left fun _ =>
    rule_agrees w f p.target q.target r.target.inc p.joins q.joins)

theorem outcome_total (f : Frame Γ Δ Ω i j A) (o : Perm.Incomp Ω) (p : Paper Γ) (q : Paper Δ) :
    ∃ r, Outcome w f p q r := by
  obtain ⟨Z,h⟩ := (rule_lawful w).total f p.target q.target o p.joins q.joins
  obtain ⟨r,k,_⟩ := outcome_lifts f o h
  exact ⟨r,k⟩

/-! ## The directed steps -/

theorem Settled.travel (h : Settled w u r) : Travel w (Term.leaf (E:=E) u) (.leaf r) := by
  replace h := h.1
  induction h with
  | refl => exact .refl
  | tail _ k ih =>
    refine ih.trans ?_
    rcases k with k|⟨g,xs,L,a,b,o,x,y,k,t,m⟩
    · exact .one (.eqn k)
    · exact (Travel.one (.eqn k)).trans ((Travel.one (.trim o x y g t)).trans (.one (.eqn m)))

/-- An outcome is a nonempty path of typed steps from the actual cut. -/
theorem Outcome.expands (h : Outcome w f p q r) (e : E) (o : Perm.Incomp Ω) :
    Directed w (.cut e f o (.leaf p) (.leaf q)) (.leaf r) := by
  obtain ⟨u,a,b⟩ := h
  obtain ⟨x,y,c,d,g⟩ := a.expands (w:=w) e o
  exact ⟨x,y,c,d,g.trans b.travel⟩

/-- Total elimination, its path and both projections in one statement. -/
theorem eliminate_total (f : Frame Γ Δ Ω i j A) (o : Perm.Incomp Ω) (p : Paper Γ) (q : Paper Δ)
    (e : E) : ∃ r, Outcome w f p q r ∧ Directed w (.cut e f o (.leaf p) (.leaf q)) (.leaf r) ∧
      rule w f p.cp q.cp r.cp ∧ forestRule w f p.cp q.cp r.cp := by
  obtain ⟨r,k⟩ := outcome_total f o p q
  exact ⟨r,k,k.expands e o,k.project,((outcome_forest f).mp k).1⟩

/-- Graph classes reached by a phase from two given proofs. -/
def Attains (w : Bool) (f : Frame Γ Δ Ω i j A) (p : Paper Γ) (q : Paper Δ) (Z : Annals Ω) : Prop :=
  ∃ r, Outcome w f p q r ∧ r.cp.toData.Iso Z.toData

theorem attains_iff (f : Frame Γ Δ Ω i j A) (o : Perm.Incomp Ω) :
    Attains w f p q Z ↔ rule w f p.cp q.cp Z := by
  refine ⟨?_,outcome_lifts f o⟩
  rintro ⟨r,k,e⟩
  exact (rule_lawful w).map k.project (iso_refl _) (iso_refl _) e

theorem attains_forest (f : Frame Γ Δ Ω i j A) (o : Perm.Incomp Ω) :
    Attains w f p q Z ↔ forestRule w f p.cp q.cp Z :=
  (attains_iff f o).trans (rule_agrees w f p.target q.target o p.joins q.joins)

/-- Only the graph classes of the given proofs matter. -/
theorem attains_congr (x : Related p p') (y : Related q q') (z : Z.toData.Iso Z'.toData) :
    Attains w f p q Z ↔ Attains w f p' q' Z' := by
  constructor
  · rintro ⟨r,k,d⟩; exact ⟨r,k.change x y,iso_trans d z⟩
  · rintro ⟨r,k,d⟩; exact ⟨r,k.change x.symm y.symm,iso_trans d (iso_symm z)⟩

/-! ## The weak calculus from two LK*W proofs -/

/-- A merge removes one truth vertex and no pair. -/
theorem Merge.counts (h : Merge u r) :
    PWS.LKStar.Units.Image.pairs r.cp = PWS.LKStar.Units.Image.pairs u.cp ∧
      PWS.LKStar.Units.Image.singles r.cp + 1 = PWS.LKStar.Units.Image.singles u.cp :=
  (merge_iff.mp h).counts

open PWS.LKStar.Units.Structural.Weak (WPT WProves)

/-- Cut elimination in LK*W. Two given LK*W proofs reduce to an LK*W proof
of the residual sequent, along the weak graph and forest calculations. -/
theorem weak_elimination {t s : WPT} (f : Frame Γ Δ Ω i j A) (o : Perm.Incomp Ω)
    (a : @WProves narrow t Γ) (b : @WProves narrow s Δ) (e : E) :
    ∃ (v : WPT) (c : @WProves narrow v Ω),
      Directed true (.cut e f o (.leaf (given t a)) (.leaf (given s b))) (.leaf (given v c)) ∧
      WeakReduce f (@Weak.toCombinatorialProof narrow Γ t a)
        (@Weak.toCombinatorialProof narrow Δ s b) (@Weak.toCombinatorialProof narrow Ω v c) := by
  obtain ⟨r,k,d,h,_⟩ := eliminate_total (w:=true) f o (given t a) (given s b) e
  obtain ⟨v,c,rfl⟩ := k.strict.source
  exact ⟨v,c,d,(rule_lawful true).map h (iso_symm (given_cp a)) (iso_symm (given_cp b))
    (iso_symm (given_cp c))⟩

/-- Every weak graph outcome of two LK*W proofs is the translation of an
LK*W proof at the end of a directed path from their cut, and conversely the
end of every completed phase is a weak graph outcome. -/
theorem weak_outcomes {t s : WPT} (f : Frame Γ Δ Ω i j A) (o : Perm.Incomp Ω)
    (a : @WProves narrow t Γ) (b : @WProves narrow s Δ) :
    (∃ (v : WPT) (c : @WProves narrow v Ω), Outcome true f (given t a) (given s b) (given v c) ∧
      (@Weak.toCombinatorialProof narrow Ω v c).toData.Iso Z.toData) ↔
    WeakReduce f (@Weak.toCombinatorialProof narrow Γ t a)
      (@Weak.toCombinatorialProof narrow Δ s b) Z := by
  constructor
  · rintro ⟨v,c,h,i⟩
    exact (rule_lawful true).map h.project (iso_symm (given_cp a)) (iso_symm (given_cp b))
      (iso_trans (iso_symm (given_cp c)) i)
  · intro h
    obtain ⟨r,k,i⟩ := outcome_lifts (w:=true) f o
      ((rule_lawful true).map h (given_cp a) (given_cp b) (iso_refl _))
    obtain ⟨v,c,rfl⟩ := k.strict.source
    exact ⟨v,c,k,iso_trans (given_cp c) i⟩

end PWS.LKStar.Units.Structural.Gentzen
