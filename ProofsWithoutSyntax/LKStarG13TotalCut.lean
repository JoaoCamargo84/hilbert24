import ProofsWithoutSyntax.LKStarG13WornBack
import ProofsWithoutSyntax.LKStarUnitECompoundWeak
import ProofsWithoutSyntax.LKStarG13Fork

/-!
# G13 I1: a cut on all Annals proofs with ⊤ and ⊥

The calculation of G7e has a result at a compound formula iff both inputs pass the join test
(`reduce_defined`). `Cut` first repairs the roots that fail. A repair rebuilds one failing root by
projections and conjunctions over a contracted context, as in G8j. It is defined here through the
linking of the proof. `WeakCut` is the version for LK\*W, which merges twin singletons at the end.

* `total_relation` and `weak_total_relation`: both relations have a result for every pair, respect
  isomorphism and agree with G7e where that is defined.
* `cases_total`: these properties alone are also satisfied by a definition by cases, in which a
  failing pair has every proof as a result. So they do not determine a cut.
* `cut_local` and `cut_only`: `Cut` satisfies one local rule for a failing input, and it is the only
  relation that agrees with G7e and satisfies this rule. The definition by cases violates it
  (`cases_not_local`).
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G13

open PWS.LKStar.Formula Hughes Hughes.Linking Mend
open Perm (Addr ASeq)

variable {Γ : ASeq} {A : Formula} {c : Addr}

/-- Every token of the rebuilt linking lies where a token of the old one lies. -/
theorem invert_loc (h : Γ c = some A) (r : Room Γ c) (X : Linking Γ) :
    ∀ u, ∃ v, (invert A c h r X).loc u = X.loc v := by
  induction A generalizing Γ c with
  | lit => exact fun u => ⟨u,rfl⟩
  | disj A B i j =>
    intro u
    let X₀ := X.carry Set.univ (opening h r) (fun _ _ => trivial)
    let X₁ := invert A (0 :: c) split_low (room_child r) X₀
    let X₂ := invert B (1 :: c) split_high (room_child r) X₁
    obtain ⟨v,e⟩ := j (Γ:=split Γ c A B) (c:=1 :: c) split_high (room_child r) X₁ (u.1.val,u.2)
    obtain ⟨w,f⟩ := i (Γ:=split Γ c A B) (c:=0 :: c) split_low (room_child r) X₀ v
    refine ⟨(w.1.val,w.2),?_⟩
    change par c (X₂.loc (u.1.val,u.2)) = _
    rw [show X₂.loc (u.1.val,u.2) = X₁.loc v from e,show X₁.loc v = X₀.loc w from f]
    change par c (unpar c (X.loc (w.1.val,w.2))) = _
    have l := X.leaf (w.1.val,w.2)
    by_cases k : (X.loc (w.1.val,w.2)).1 = c
    · obtain ⟨b,p,q,_⟩ := l.at_disj h k
      rw [q,unpar_at,par_at]
    · rw [unpar_off k,par_off (r.fresh.off l.live)]
  | conj A B i j =>
    have back (b : Bool) (u : Token (X.project h b).ι) :
        plant c c b ((X.project h b).loc u) = X.loc (u.1.val,u.2) := by
      change plant c c b (strip c (X.loc (u.1.val,u.2))) = _
      rcases strip_cases h (X.leaf (u.1.val,u.2)) (u.1.property u.2) with ⟨e,f⟩|⟨p,e,f,_⟩
      · rw [f,plant_off e]
      · rw [f,e,plant_at]
    rintro ⟨u|u,s⟩
    · obtain ⟨v,e⟩ := i (Γ:=Function.update Γ c (some A)) (c:=c) (update_self_eq A) (r.update A)
        (X.project h false) (u,s)
      refine ⟨(v.1.val,v.2),?_⟩
      rw [← back false v,← e]
      rfl
    · obtain ⟨v,e⟩ := j (Γ:=Function.update Γ c (some B)) (c:=c) (update_self_eq B) (r.update B)
        (X.project h true) (u,s)
      refine ⟨(v.1.val,v.2),?_⟩
      rw [← back true v,← e]
      rfl

end PWS.LKStar.G13

namespace PWS.LKStar.Units.Structural.G13.Total

open PWS.LKStar.Units PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Image (Annals JoinOK Covers joinOK_of_iso)
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)
open PWS.LKStar.Units.Structural.Compound (Frame Target Reduce WeakReduce)
open PWS.LKStar.Units.Structural.G13.Dress
open PWS.LKStar.Hughes (Linking)
open PWS.LKStar.Mend (Room invert invert_lax invert_iso invert_tight room_of_incomp)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open PWS.LKStar.Units.Image (Collapse)

variable {Γ Δ Ω : ASeq} {i j z w : Addr} {A : Formula} {X X' X₀ : Annals Γ} {Y Y' : Annals Δ}
  {Z Z' : Annals Ω}

/-- The target with one spare root. -/
abbrev Suit (Γ : ASeq) : LKStar.Perm.ASeq := dressSeq {0} Γ

lemma mem_zero : (0 : ℕ) ∈ ({0} : Set ℕ) := rfl

/-- The linking of a proof, up to isomorphism. -/
lemma suit_exists (X : Annals Γ) : ∃ L : Linking (Suit Γ), Worn L X :=
  let ⟨L,h,_⟩ := dressed X mem_zero
  ⟨L,h⟩

lemma suit_iso {L L' : Linking (Suit Γ)} (h : Worn L X) (h' : Worn L' X')
    (k : X.toData.Iso X'.toData) : L.Iso L' := h.back h' (single_of L) (single_of L') k

lemma worn_lax {L : Linking (Suit Γ)} (h : Worn L X) : L.Lax :=
  let ⟨i⟩ := h.live
  ⟨i,h.lifts.sub_hub (Set.mem_univ i)⟩

/-- The hub of a lax linking without a token over ⊥ is a proof. -/
lemma core_worn {L : Linking (Suit Γ)} (b : Bare L) (l : L.Lax) : ∃ X : Annals Γ, Worn L.core X :=
  undressed (fun u z k => b (u.1.val,u.2) z k) l.to_subtype L.core_lifts

lemma bare_invert {L : Linking (Suit Γ)} {F : LKStar.Formula} (b : Bare L)
    (m : Suit Γ (home z) = some F) (r : Room (Suit Γ) (home z)) : Bare (invert F (home z) m r L) := by
  intro u w k
  obtain ⟨v,e⟩ := LKStar.G13.invert_loc m r L u
  rw [e] at k ⊢
  exact b v w k

/-! ## The domain of G7e -/

/-- The cut formula has a connective. -/
def Compound : Formula → Prop
  | .conj .. | .disj .. => True
  | _ => False

theorem reduce_domain (h : Compound A) (f : Frame Γ Δ Ω i j A) (a : Target Γ) (b : Target Δ)
    (r : Reduce f X Y Z) : JoinOK X ∧ JoinOK Y := by
  have key (r : Compound.Large Compound.graphs i j X Y Z) : JoinOK X ∧ JoinOK Y := by
    obtain ⟨zs,ws,x,l,y,m,p,q,e,d,u,s,v,t,-,-⟩ := r
    exact ⟨u.join a.inc e s,v.join b.inc d t⟩
  cases A with
  | lit | top | bot => exact h.elim
  | conj | disj => exact key r

/-- **At a compound formula G7e is defined iff both inputs pass the join test.** -/
theorem reduce_defined (h : Compound A) (f : Frame Γ Δ Ω i j A) (a : Target Γ) (b : Target Δ)
    (c : Perm.Incomp Ω) : (∃ Z, Reduce f X Y Z) ↔ JoinOK X ∧ JoinOK Y :=
  ⟨fun ⟨_,r⟩ => reduce_domain h f a b r,fun ⟨x,y⟩ => Compound.reduce_total f a b c x y⟩

/-! ## One repair step -/

/-- X' is X with the failing root z rebuilt. L is the linking of X. -/
def Repair (X : Annals Γ) (z : Addr) (X' : Annals Γ) : Prop :=
  ¬ Passes X z ∧ ∃ (F : LKStar.Formula) (m : Suit Γ (home z) = some F) (r : Room (Suit Γ) (home z))
    (L : Linking (Suit Γ)), Worn L X ∧ Worn (invert F (home z) m r L).core X'

theorem repair_exists (a : Perm.Incomp Γ) (n : ¬ Passes X z) : ∃ X', Repair X z X' := by
  cases m : Γ z with
  | none => exact (n (passes_free X m)).elim
  | some A =>
    obtain ⟨L,h⟩ := suit_exists X
    have m' : Suit Γ (home z) = some (dress A) := by
      change dressSeq _ Γ _ = _
      rw [dress_home,m]; rfl
    have r : Room (Suit Γ) (home z) :=
      room_of_incomp (dress_incomp a) (by rw [m']; simp)
    obtain ⟨X',h'⟩ := core_worn (bare_invert h.bare m' r) (invert_lax m' r (worn_lax h))
    exact ⟨X',n,_,m',r,L,h,h'⟩

/-- The repaired root passes, and no root that passed is lost. -/
theorem Repair.passes (h : Repair X z X') : Passes X' z ∧ ∀ w, Passes X w → Passes X' w := by
  obtain ⟨_,F,m,r,L,h,h'⟩ := h
  have t := invert_tight (X:=L) m r
  refine ⟨(h'.tight z).mp t.1.core,fun w k => ?_⟩
  by_cases e : w = z
  · subst e; exact (h'.tight w).mp t.1.core
  · exact (h'.tight w).mp (t.2 _ (fun k => e (home_inj.mp k)) ((h.tight w).mpr k)).core

lemma passes_iso (k : X.toData.Iso X'.toData) : Passes X z ↔ Passes X' z := by
  obtain ⟨L,h⟩ := suit_exists X
  exact (h.tight z).symm.trans ((h.map k).tight z)

theorem Repair.map {W W' : Annals Γ} (h : Repair X z W) (a : X.toData.Iso X'.toData)
    (b : W.toData.Iso W'.toData) : Repair X' z W' :=
  let ⟨n,F,m,r,L,p,q⟩ := h
  ⟨mt (passes_iso a).mpr n,F,m,r,L,p.map a,q.map b⟩

/-! ## Sequences of repairs -/

/-- Repairs in any order, up to isomorphism. -/
inductive Repairs : Annals Γ → Annals Γ → Prop
  | done {X X' : Annals Γ} : X.toData.Iso X'.toData → Repairs X X'
  | step {X X' X'' : Annals Γ} {z : Addr} : Repair X z X' → Repairs X' X'' → Repairs X X''

theorem Repairs.map {W W' : Annals Γ} (h : Repairs X W) (a : X.toData.Iso X'.toData)
    (b : W.toData.Iso W'.toData) : Repairs X' W' := by
  induction h generalizing X' with
  | done i => exact .done (iso_trans (iso_symm a) (iso_trans i b))
  | step s _ ih => exact .step (s.map a (iso_refl _)) (ih (iso_refl _) b)

/-- No repair applies to a proof that passes. -/
theorem Repairs.still (h : Repairs X X') (j : JoinOK X) : X.toData.Iso X'.toData := by
  cases h with
  | done i => exact i
  | step s _ => exact (s.1 (j _)).elim

/-- The roots that fail. -/
def failing (X : Annals Γ) : Set Addr := {z | ¬ Passes X z}

lemma failing_finite (a : Target Γ) (X : Annals Γ) : (failing X).Finite :=
  a.fin.subset fun _ h k => h (passes_free X k)

theorem Repair.fewer (a : Target Γ) (h : Repair X z X') : (failing X').ncard < (failing X).ncard := by
  obtain ⟨p,q⟩ := h.passes
  exact Set.ncard_lt_ncard ⟨fun w k t => k (q w t),fun s => s h.1 p⟩ (failing_finite a X)

/-- **Repairs end**, whatever root is chosen. -/
theorem repair_terminates (a : Target Γ) :
    WellFounded fun X' X : Annals Γ => ∃ z, Repair X z X' := by
  apply Subrelation.wf (h₂ := (measure fun X : Annals Γ => (failing X).ncard).wf)
  rintro X' X ⟨z,h⟩
  exact h.fewer a

/-- They end exactly at the proofs that pass the join test. -/
theorem repair_normal (a : Perm.Incomp Γ) : (∀ z X', ¬ Repair X z X') ↔ JoinOK X := by
  constructor
  · intro h
    by_contra n
    rw [joinOK_iff] at n
    push Not at n
    obtain ⟨z,k⟩ := n
    obtain ⟨X',r⟩ := repair_exists a k
    exact h z X' r
  · exact fun h z X' r => r.1 (h z)

theorem repairs_exist (a : Target Γ) (X : Annals Γ) : ∃ X', Repairs X X' ∧ JoinOK X' := by
  induction X using (repair_terminates a).induction with
  | h X ih =>
    by_cases j : JoinOK X
    · exact ⟨X,.done (iso_refl _),j⟩
    · have := mt (repair_normal a.inc).mp j
      push Not at this
      obtain ⟨z,X',r⟩ := this
      obtain ⟨X'',s,k⟩ := ih X' ⟨z,r⟩
      exact ⟨X'',.step r s,k⟩

/-! ## The relation -/

/-- Repair both inputs, then calculate. A literal or a constant needs no repair. -/
def Cut (f : Frame Γ Δ Ω i j A) (X : Annals Γ) (Y : Annals Δ) (Z : Annals Ω) : Prop :=
  (¬ Compound A ∧ Reduce f X Y Z) ∨
    (Compound A ∧ ∃ X₀ Y₀, Repairs X X₀ ∧ Repairs Y Y₀ ∧ Reduce f X₀ Y₀ Z)

/-- The version for LK\*W. -/
def WeakCut (f : Frame Γ Δ Ω i j A) (X : Annals Γ) (Y : Annals Δ) (Z : Annals Ω) : Prop :=
  ∃ U, Cut f X Y U ∧ Collapse U Z

theorem cut_simple (h : ¬ Compound A) (f : Frame Γ Δ Ω i j A) : Cut f X Y Z ↔ Reduce f X Y Z :=
  ⟨fun k => k.elim And.right fun k => (h k.1).elim,fun k => .inl ⟨h,k⟩⟩

theorem cut_compound (h : Compound A) (f : Frame Γ Δ Ω i j A) :
    Cut f X Y Z ↔ ∃ X₀ Y₀, Repairs X X₀ ∧ Repairs Y Y₀ ∧ Reduce f X₀ Y₀ Z :=
  ⟨fun k => k.elim (fun k => (k.1 h).elim) And.right,fun k => .inr ⟨h,k⟩⟩

/-- Literals and constants need no hypothesis. -/
lemma simple_total (h : ¬ Compound A) (f : Frame Γ Δ Ω i j A) (X : Annals Γ) (Y : Annals Δ) :
    ∃ Z, Reduce f X Y Z := by
  cases A with
  | lit => exact Compound.literal_total f X Y
  | top => exact Compound.truth_total f X Y
  | bot => exact Compound.falsehood_total f X Y
  | conj | disj => exact (h trivial).elim

theorem cut_agrees (f : Frame Γ Δ Ω i j A) (x : JoinOK X) (y : JoinOK Y) :
    Cut f X Y Z ↔ Reduce f X Y Z := by
  by_cases h : Compound A
  · rw [cut_compound h]
    constructor
    · rintro ⟨X₀,Y₀,p,q,r⟩
      exact r.map (iso_symm (p.still x)) (iso_symm (q.still y)) (iso_refl _)
    · exact fun r => ⟨X,Y,.done (iso_refl _),.done (iso_refl _),r⟩
  · exact cut_simple h f

theorem cut_total (f : Frame Γ Δ Ω i j A) (a : Target Γ) (b : Target Δ) (c : Perm.Incomp Ω)
    (X : Annals Γ) (Y : Annals Δ) : ∃ Z, Cut f X Y Z := by
  by_cases h : Compound A
  · obtain ⟨X₀,p,x⟩ := repairs_exist a X
    obtain ⟨Y₀,q,y⟩ := repairs_exist b Y
    obtain ⟨Z,r⟩ := Compound.reduce_total f a b c x y
    exact ⟨Z,(cut_compound h f).mpr ⟨X₀,Y₀,p,q,r⟩⟩
  · obtain ⟨Z,r⟩ := simple_total h f X Y
    exact ⟨Z,(cut_simple h f).mpr r⟩

theorem Cut.map {f : Frame Γ Δ Ω i j A} (h : Cut f X Y Z) (a : X.toData.Iso X'.toData)
    (b : Y.toData.Iso Y'.toData) (c : Z.toData.Iso Z'.toData) : Cut f X' Y' Z' := by
  rcases h with ⟨n,r⟩|⟨h,X₀,Y₀,p,q,r⟩
  · exact .inl ⟨n,r.map a b c⟩
  · exact .inr ⟨h,X₀,Y₀,p.map a (iso_refl _),q.map b (iso_refl _),r.map (iso_refl _) (iso_refl _) c⟩

theorem cut_congr {f : Frame Γ Δ Ω i j A} (a : X.toData.Iso X'.toData)
    (b : Y.toData.Iso Y'.toData) (c : Z.toData.Iso Z'.toData) : Cut f X Y Z ↔ Cut f X' Y' Z' :=
  ⟨fun h => h.map a b c,fun h => h.map (iso_symm a) (iso_symm b) (iso_symm c)⟩

/-- At a compound formula every result passes the test, for all inputs. -/
theorem cut_joinOK (h : Compound A) (f : Frame Γ Δ Ω i j A) (a : Target Γ) (b : Target Δ)
    (c : Perm.Incomp Ω) (r : Cut f X Y Z) : JoinOK Z := by
  obtain ⟨X₀,Y₀,_,_,r⟩ := (cut_compound h f).mp r
  obtain ⟨x,y⟩ := reduce_domain h f a b r
  exact r.sound c x y

/-! ## I1 -/

/-- A relation between two proofs and a result, for every cut. -/
abbrev Relation := ∀ {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula},
  Frame Γ Δ Ω i j A → Annals Γ → Annals Δ → Annals Ω → Prop

/-- What I1 asks of an extension of the calculation S. S is defined on all pairs at a literal or a
constant, and at a compound formula on the pairs that pass the join test. -/
structure Extends (R S : Relation) : Prop where
  agrees : ∀ {Γ Δ Ω i j A} (f : Frame Γ Δ Ω i j A) X Y Z, JoinOK X → JoinOK Y →
    (R f X Y Z ↔ S f X Y Z)
  simple : ∀ {Γ Δ Ω i j A} (f : Frame Γ Δ Ω i j A) X Y Z, ¬ Compound A → (R f X Y Z ↔ S f X Y Z)
  total : ∀ {Γ Δ Ω i j A} (f : Frame Γ Δ Ω i j A), Target Γ → Target Δ → Perm.Incomp Ω →
    ∀ X Y, ∃ Z, R f X Y Z
  congr : ∀ {Γ Δ Ω i j A} (f : Frame Γ Δ Ω i j A) X X' Y Y' Z Z', X.toData.Iso X'.toData →
    Y.toData.Iso Y'.toData → Z.toData.Iso Z'.toData → (R f X Y Z ↔ R f X' Y' Z')

/-- **I1 for full LK.** -/
theorem total_relation : Extends @Cut @Reduce where
  agrees f _ _ _ := cut_agrees f
  simple f _ _ _ h := cut_simple h f
  total := cut_total
  congr _ _ _ _ _ _ _ := cut_congr

/-- **I1 for LK\*W.** -/
theorem weak_total_relation : Extends @WeakCut @WeakReduce where
  agrees f _ _ _ x y := exists_congr fun _ => and_congr_left fun _ => cut_agrees f x y
  simple f _ _ _ h := exists_congr fun _ => and_congr_left fun _ => cut_simple h f
  total f a b c X Y :=
    let ⟨U,r⟩ := cut_total f a b c X Y
    let ⟨Z,k⟩ := Units.Image.collapse_exists U
    ⟨Z,U,r,k⟩
  congr _ _ _ _ _ _ _ a b c := by
    refine ⟨fun ⟨U,r,k⟩ => ⟨U,r.map a b (iso_refl _),k.map (iso_refl _) c⟩,fun ⟨U,r,k⟩ => ?_⟩
    exact ⟨U,r.map (iso_symm a) (iso_symm b) (iso_refl _),k.map (iso_refl _) (iso_symm c)⟩

/-! ## The local rule -/

/-- One rule for an input that fails: repair one failing root first, whichever it is. -/
structure Local (R : Relation) : Prop where
  left : ∀ {Γ Δ Ω i j A} (f : Frame Γ Δ Ω i j A), Target Γ → Target Δ → Compound A →
    ∀ X Y Z, ¬ JoinOK X → (R f X Y Z ↔ ∃ z X', Repair X z X' ∧ R f X' Y Z)
  right : ∀ {Γ Δ Ω i j A} (f : Frame Γ Δ Ω i j A), Target Γ → Target Δ → Compound A →
    ∀ X Y Z, ¬ JoinOK Y → (R f X Y Z ↔ ∃ z Y', Repair Y z Y' ∧ R f X Y' Z)

theorem cut_local : Local @Cut where
  left f a b h X Y Z n := by
    constructor
    · intro r
      obtain ⟨X₀,Y₀,p,q,r⟩ := (cut_compound h f).mp r
      cases p with
      | done i => exact (n ((joinOK_of_iso (iso_symm i)) (reduce_domain h f a b r).1)).elim
      | step s p => exact ⟨_,_,s,(cut_compound h f).mpr ⟨X₀,Y₀,p,q,r⟩⟩
    · rintro ⟨z,X',s,r⟩
      obtain ⟨X₀,Y₀,p,q,r⟩ := (cut_compound h f).mp r
      exact (cut_compound h f).mpr ⟨X₀,Y₀,.step s p,q,r⟩
  right f a b h X Y Z n := by
    constructor
    · intro r
      obtain ⟨X₀,Y₀,p,q,r⟩ := (cut_compound h f).mp r
      cases q with
      | done i => exact (n ((joinOK_of_iso (iso_symm i)) (reduce_domain h f a b r).2)).elim
      | step s q => exact ⟨_,_,s,(cut_compound h f).mpr ⟨X₀,Y₀,p,q,r⟩⟩
    · rintro ⟨z,Y',s,r⟩
      obtain ⟨X₀,Y₀,p,q,r⟩ := (cut_compound h f).mp r
      exact (cut_compound h f).mpr ⟨X₀,Y₀,p,.step s q,r⟩

theorem weak_local : Local @WeakCut where
  left f a b h X Y Z n := by
    constructor
    · rintro ⟨U,r,k⟩
      obtain ⟨z,X',s,r⟩ := (cut_local.left f a b h X Y U n).mp r
      exact ⟨z,X',s,U,r,k⟩
    · rintro ⟨z,X',s,U,r,k⟩
      exact ⟨U,(cut_local.left f a b h X Y U n).mpr ⟨z,X',s,r⟩,k⟩
  right f a b h X Y Z n := by
    constructor
    · rintro ⟨U,r,k⟩
      obtain ⟨z,Y',s,r⟩ := (cut_local.right f a b h X Y U n).mp r
      exact ⟨z,Y',s,U,r,k⟩
    · rintro ⟨z,Y',s,U,r,k⟩
      exact ⟨U,(cut_local.right f a b h X Y U n).mpr ⟨z,Y',s,r⟩,k⟩

/-- **The rule determines the relation.** Two extensions of the same calculation that satisfy it
have the same results at every cut between finite targets. -/
theorem local_unique {R R' S : Relation} (e : Extends R S) (e' : Extends R' S) (l : Local R)
    (l' : Local R') (f : Frame Γ Δ Ω i j A) (a : Target Γ) (b : Target Δ) (X : Annals Γ)
    (Y : Annals Δ) (Z : Annals Ω) : R f X Y Z ↔ R' f X Y Z := by
  by_cases h : Compound A
  · induction X using (repair_terminates a).induction with
    | h X ih =>
      by_cases x : JoinOK X
      · induction Y using (repair_terminates b).induction with
        | h Y ih' =>
          by_cases y : JoinOK Y
          · exact (e.agrees f X Y Z x y).trans (e'.agrees f X Y Z x y).symm
          · rw [l.right f a b h X Y Z y,l'.right f a b h X Y Z y]
            refine exists_congr fun z => exists_congr fun Y' => and_congr_right fun s => ?_
            exact ih' Y' ⟨z,s⟩ fun X' s' => (s'.elim fun _ s' => s'.1 (x _)).elim
      · rw [l.left f a b h X Y Z x,l'.left f a b h X Y Z x]
        exact exists_congr fun z => exists_congr fun X' => and_congr_right fun s => ih X' ⟨z,s⟩
  · exact (e.simple f X Y Z h).trans (e'.simple f X Y Z h).symm

/-- `Cut` is the only extension of full LK's calculation that satisfies the rule. -/
theorem cut_only {R : Relation} (e : Extends R @Reduce) (l : Local R) (f : Frame Γ Δ Ω i j A)
    (a : Target Γ) (b : Target Δ) : R f X Y Z ↔ Cut f X Y Z :=
  local_unique e total_relation l cut_local f a b X Y Z

/-- `WeakCut` is the only extension of LK\*W's calculation that satisfies the rule. -/
theorem weakCut_only {R : Relation} (e : Extends R @WeakReduce) (l : Local R)
    (f : Frame Γ Δ Ω i j A) (a : Target Γ) (b : Target Δ) : R f X Y Z ↔ WeakCut f X Y Z :=
  local_unique e weak_total_relation l weak_local f a b X Y Z

/-! ## The properties of I1 alone do not determine a cut -/

/-- A definition by cases. At a pair that fails the test every proof is a result. -/
def Cases (S : Relation) : Relation := fun {_ _ _ _ _ A} f X Y Z =>
  S f X Y Z ∨ Compound A ∧ ¬ (JoinOK X ∧ JoinOK Y)

theorem cases_total : Extends (Cases @Reduce) @Reduce where
  agrees f X Y Z x y := ⟨fun k => k.elim id fun k => (k.2 ⟨x,y⟩).elim,.inl⟩
  simple f X Y Z h := ⟨fun k => k.elim id fun k => (h k.1).elim,.inl⟩
  total f a b c X Y := by
    by_cases h : ∃ U, Reduce f X Y U
    · exact h.imp fun _ => .inl
    · obtain ⟨Z,_⟩ := cut_total f a b c X Y
      refine ⟨Z,.inr ⟨by_contra fun k => h (simple_total k f X Y),fun k => ?_⟩⟩
      exact h (Compound.reduce_total f a b c k.1 k.2)
  congr f X X' Y Y' Z Z' a b c := by
    have t {Θ : ASeq} {U V : Annals Θ} (i : U.toData.Iso V.toData) : JoinOK U ↔ JoinOK V :=
      ⟨joinOK_of_iso i,joinOK_of_iso (iso_symm i)⟩
    exact or_congr (Compound.reduce_congr a b c) (and_congr_right fun _ => not_congr
      (and_congr (t a) (t b)))

/-- **The definition by cases does not satisfy the rule.** At this pair the failing proof of
`LKStarG13Fork` is one of its results, and `Cut` has only results that pass the test. -/
theorem cases_not_local : ¬ Local (Cases @Reduce) := by
  intro l
  have h := cut_only cases_total l Fork.frame Fork.left_target Fork.right_target
    (X:=Fork.proof (w:=[0]) rfl) (Y:=Fork.proof (w:=[1]) rfl) (Z:=Fork.proof (w:=[1]) rfl)
  refine Fork.fails (Γ:=Fork.after) (w:=[1]) rfl (cut_joinOK (A:=Fork.form) trivial Fork.frame Fork.left_target
    Fork.right_target Fork.after_incomp (h.mp (.inr ⟨trivial,fun k => ?_⟩)))
  exact Fork.fails _ k.1

/-- The same pair separates the total relation from G7e: G7e has no result, `Cut` has one. -/
theorem fork_result : (¬ ∃ Z, Reduce Fork.frame (Fork.proof (w:=[0]) rfl) (Fork.proof (w:=[1]) rfl) Z) ∧
    ∃ Z, Cut Fork.frame (Fork.proof (w:=[0]) rfl) (Fork.proof (w:=[1]) rfl) Z :=
  ⟨fun ⟨_,r⟩ => Fork.fails _ (reduce_domain (A:=Fork.form) trivial Fork.frame Fork.left_target Fork.right_target r).1,
    cut_total Fork.frame Fork.left_target Fork.right_target Fork.after_incomp _ _⟩

end PWS.LKStar.Units.Structural.G13.Total
