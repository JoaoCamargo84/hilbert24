import ProofsWithoutSyntax.LKStarUnitEStepwiseMask
import ProofsWithoutSyntax.LKStarUnitEStepwiseErase

/-! # The relation between a state and a panel

Every clause inspects one present frame. It says that the stored
syntax and the stored drawing name the same rule, that operands are
represented by their rows, and which bits the sockets have. The
clause for a finished proof allows bookkeeping on the other side. No
clause mentions a run, a result of the phase or a certificate. -/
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
open PWS.LKStar.Units.Structural.Elementary (Panel Link Branch Redex Tick Steps Fresh SimpleRow Reads joinOrder)

inductive Match : Ctl → Panel → Mask → Mask → Prop
  /- The syntax has returned. The panel has the same value, perhaps
  after further bookkeeping. -/
  | done {r : Code} {a : Panel} {p k : Rows} {U V : Mask} :
      Book a → Reads a p k → Rep r (p ++ k) → Within p U → Within k V →
      Match (.done r) a U V
  /- One binary cut on two represented operands. -/
  | cut {A : Formula} {L M : Seq} {p q : Code} {n : ℕ} {x y : Slot} {l m : Rows} {U V : Mask} :
      Rep p (x::l) → Rep q (y::m) → x.ty = A → y.ty = A.dual → rank A ≤ n →
      L = source U → M = source V → Within l U → Within m V →
      Match (.cut A L M p q) (.cut n x l y m) U V
  /- A packet. The marks of the row are the marks of the mask. -/
  | send {A : Formula} {D : Seq} {Q p : Code} {w : Mask} {n : ℕ} {z : Slot} {f : Rows}
      {α : Marks} {U V : Mask} :
      Rep p (input α) → pattern α = w → Charged A w → Rep Q (z::f) → z.ty = A.dual →
      face A → rank A ≤ n+1 → D = source V → Within (stay α) U → Within f V →
      Match (.send A D Q w p) (.send n A z f α) U V
  /- A suspended exchange. The word acts on the marks, and the bits of
  the inner bank are those of the marks that stay. -/
  | ex {s : Shuffle} {w : Mask} {c : Ctl} {α β : Marks} {a : Panel} {U V : Mask} :
      s.act α = β → pattern α = w → Fresh (input α) → Within (stay β) U →
      Match c a (look (stay α)) V → Match (.ex s w c) (.one (.route α β) a) U V
  | wk {B : Formula} {j : Bool} {c : Ctl} {a : Panel} {T U V : Mask} : U = (B,j)::T →
      Match c a T V → Match (.wk B c) (.one (.pad B) a) U V
  | par {A B : Formula} {i j : Bool} {c : Ctl} {a : Panel} {T U V : Mask} :
      U = (disj A B,i || j)::T → Match c a ((A,i)::(B,j)::T) V →
      Match (.par c) (.one .par a) U V
  | ctr {A : Formula} {i j : Bool} {c : Ctl} {a : Panel} {T U V : Mask} :
      U = (A,i || j)::T → Match c a ((A,i)::(A,j)::T) V →
      Match (.ctr c) (.one .sum a) U V
  | mix {n m d : ℕ} {c c' : Ctl} {a b : Panel} {S T U V : Mask} : n = S.length →
      m = T.length → d = V.length → U = S ++ T → Match c a S V → Match c' b T V →
      Match (.mix n m d c c') (.two .mix a b) U V
  | tensor {n m d : ℕ} {A B : Formula} {c c' : Ctl} {a b : Panel} {S T U V : Mask} :
      n = S.length → m = T.length → d = V.length → U = (conj A B,true)::(S ++ T) →
      Match c a ((A,true)::S) V → Match c' b ((B,true)::T) V →
      Match (.tensor n m d c c') (.two .tensor a b) U V
  /- A principal cut whose two inner premises are still being computed. -/
  | fire {X Y A : Formula} {L M D : Seq} {Q : Code} {c c' : Ctl} {a b : Panel} {n : ℕ}
      {z : Slot} {f : Rows} {S T U V : Mask} : A = conj X Y → L = source S → M = source T →
      D = source V → U = S ++ T → Rep Q (z::f) → z.ty = A.dual → rank A ≤ n+1 →
      Within f V → Match c a ((X,true)::S) V → Match c' b ((Y,true)::T) V →
      Match (.fire A L M D Q c c') (.two (.fire n z f) a b) U V
  | turn {n m : ℕ} {c : Ctl} {a : Panel} {U V : Mask} : n = V.length → m = U.length →
      Match c a V U → Match (.turn n m c) (.one .swap a) U V
  /- The second of two smaller cuts waits for the first. -/
  | wait {r : Bool} {B : Formula} {K H D : Seq} {q : Code} {c : Ctl} {a : Panel} {n : ℕ}
      {y : Slot} {m : Rows} {j : Bool} {S T U V : Mask} : K = source S → H = source T →
      D = source V → U = joinOrder r S T → Rep q (y::m) → y.ty = B → rank B ≤ n →
      Within m (T ++ V) → Match c a (S ++ V) ((B.dual,j)::V) →
      Match (.wait r B K H D q c) (.one (.wait r n K D H D y m) a) U V
  | «seal» {r : Bool} {K H D : Seq} {c : Ctl} {a : Panel} {S T U V : Mask} :
      K = source S → H = source T → D = source V → U = joinOrder r S T →
      Match c a (T ++ V) (S ++ V ++ V) →
      Match (.seal r K H D c) (.one (.seal r K D H D) a) U V

variable {A B : Formula} {L M D : Seq} {p q r Q : Code} {n : ℕ} {x y z : Slot}
  {l m f k : Rows} {U V S T : Mask} {c c' : Ctl} {a b : Panel} {α : Marks}

/-- Entry. The supplied operands represent the two rows at the edge.
Nothing else is needed. -/
theorem Match.entry (h : Rep p (x::l)) (g : Rep q (y::m)) (e : y.ty = x.ty.dual) :
    Match (.cut x.ty (ctx l) (ctx m) p q) (.cut (rank x.ty) x l y m) (look l) (look m) :=
  .cut h g rfl e le_rfl source_look.symm source_look.symm (within_look l) (within_look m)

lemma source_app : source (S ++ T) = source S ++ source T := List.map_append

lemma source_order (r : Bool) :
    source (joinOrder r S T) = joinOrder r (source S) (source T) := by
  cases r <;> simp [joinOrder]

lemma face_iff (A : Formula) : face A ↔ Positive A := by cases A <;> exact Iff.rfl

/-- A related state is typed by the formulas of the two banks. -/
theorem Match.fine (h : Match c a U V) : Fine c (source U) (source V) := by
  induction h with
  | done _ _ h i j =>
    refine .done ?_
    rw [← i.types,← j.types,← ctx_app]
    exact h.free
  | cut h g a b _ e f i j =>
    subst e f
    refine .cut ?_ ?_
    · have := h.free; rwa [ctx_cons,a,i.types] at this
    · have := g.free; rwa [ctx_cons,b,j.types] at this
  | send h e c g i _ _ d j t =>
    subst e d
    refine .send c ?_ ?_ ?_
    · rw [source_pattern]; exact h.free
    · have := g.free; rwa [ctx_cons,i,t.types] at this
    · rw [rest_pattern]; exact j.types.symm
  | @ex s w c α β a U V e d _ j _ i =>
    subst e d
    refine .ex ?_ rfl (by rwa [source_look,← rest_pattern] at i)
    rw [← j.types,← pattern_ex,rest_pattern]
  | wk e _ i => subst e; exact .wk i
  | par e _ i => subst e; exact .par i
  | ctr e _ i => subst e; exact .ctr i
  | mix a b c e _ _ i j =>
    subst a b c e
    exact .mix (List.length_map _).symm (List.length_map _).symm (List.length_map _).symm
      source_app i j
  | tensor a b c e _ _ i j =>
    subst a b c e
    exact .tensor (List.length_map _).symm (List.length_map _).symm (List.length_map _).symm
      source_app i j
  | fire a b c d e h g _ j _ _ s t =>
    subst b c d e
    refine .fire a source_app ?_ s t
    have := h.free
    rwa [ctx_cons,g,j.types] at this
  | turn a b _ i =>
    subst a b
    exact .turn (List.length_map _).symm (List.length_map _).symm i
  | wait a b c d h e _ j _ i =>
    subst a b c d e
    refine .wait (source_order _) source_app rfl ?_ i
    have := h.free
    rwa [ctx_cons,j.types,source_app] at this
  | «seal» a b c d _ i =>
    subst a b c d
    exact .seal (source_order _) source_app (by simp) i

/-- A related panel is typed in G8d with the same two banks. -/
theorem Match.panel (h : Match c a U V) : Elementary.Typed a (source U) (source V) := by
  induction h with
  | done h r _ i j => rw [← i.types,← j.types]; exact book_typed h r
  | cut _ _ a b _ _ _ i j =>
    rw [← i.types,← j.types]
    exact .cut (b.trans (congrArg dual a.symm))
  | send h e c g i _ _ d j t =>
    rw [← j.types,← t.types]
    refine .send i fun x m => c _ ?_
    subst e
    exact List.mem_map.mpr ⟨_,m,rfl⟩
  | ex e d _ j _ i =>
    rw [← j.types]
    exact .one (by rwa [source_look] at i) .route
  | wk e _ i => subst e; exact .one i .pad
  | par e _ i => subst e; exact .one i .par
  | ctr e _ i => subst e; exact .one i .sum
  | mix a b c e _ _ i j => subst e; rw [source_app]; exact .two i j .mix
  | tensor a b c e _ _ i j =>
    subst e
    refine .two i j ?_
    simp only [source,List.map_cons,List.map_append]
    exact .tensor
  | fire a b c d e h g _ j _ _ s t =>
    subst a e
    rw [source_app]
    rw [← j.types] at *
    exact .two s t (.fire g)
  | turn a b _ i => exact .one i .swap
  | @wait _ _ _ _ _ _ _ _ _ y m _ S T _ V a b c d h e _ j _ i =>
    subst a b c d e
    rw [source_order]
    rw [source_app] at i
    exact .one i (.wait (by rw [j.types,source_app]) rfl)
  | «seal» a b c d _ i =>
    subst a b c d
    rw [source_order]
    refine .one i ?_
    simp only [source_app]
    exact .seal rfl

/-- The rank stored on a panel is enough for the cuts below it. -/
theorem Match.ranked (h : Match c a U V) : Elementary.Ranked a := by
  induction h with
  | @done _ a _ _ _ _ o r =>
    clear r
    induction a with
    | one o' a i =>
      refine ⟨?_,i o.2⟩
      cases o' <;> first | trivial | exact o.1.elim
    | val | zip | joint | loss => trivial
    | _ => exact o.elim
  | cut _ _ a _ b => simpa only [Elementary.Ranked,a] using b
  | send _ _ _ _ _ _ b => exact b
  | ex e _ _ _ _ i => exact ⟨e ▸ Shuffle.perm _ _,i⟩
  | wk _ _ i | par _ _ i | ctr _ _ i | turn _ _ _ i | «seal» _ _ _ _ _ i => exact ⟨trivial,i⟩
  | mix _ _ _ _ _ _ i j | tensor _ _ _ _ _ _ i j => exact ⟨trivial,i,j⟩
  | fire _ _ _ _ _ _ e b _ _ _ i j =>
    exact ⟨by simpa only [Elementary.Branch.valid,e,rank_dual] using b,i,j⟩
  | wait _ _ _ _ _ e b _ _ i =>
    exact ⟨by simpa only [Elementary.Link.valid,e] using b,i⟩

/-- Each send link keeps at least one hit. This is a condition on the
present rows, one link at a time. It says nothing about the marks. -/
def Lively : Panel → Prop
  | .send _ _ _ _ w => live (input w) ≠ []
  | .one _ a => Lively a
  | .two _ a b => Lively a ∧ Lively b
  | _ => True

theorem Match.lively (h : Match c a U V) : Lively a := by
  induction h with
  | @done _ a _ _ _ _ o r =>
    clear r
    induction a with
    | one _ a i => exact i o.2
    | val | zip | joint | loss => trivial
    | _ => exact o.elim
  | cut => trivial
  | send h => exact h.sound.ne
  | ex _ _ _ _ _ i | wk _ _ i | par _ _ i | ctr _ _ i | turn _ _ _ i | wait _ _ _ _ _ _ _ _ _ i
  | «seal» _ _ _ _ _ i => exact i
  | mix _ _ _ _ _ _ i j | tensor _ _ _ _ _ _ i j => exact ⟨i,j⟩
  | fire _ _ _ _ _ _ _ _ _ _ _ i j => exact ⟨i,j⟩

/-- A panel that has returned is only related to a finished proof. -/
lemma Match.val (h : Match c (.val l k) U V) :
    ∃ r, c = .done r ∧ Rep r (l ++ k) ∧ Within l U ∧ Within k V := by
  cases h with
  | done _ r h i j => obtain ⟨rfl,rfl⟩ := r; exact ⟨_,rfl,h,i,j⟩

lemma Match.of_val (h : Rep r (l ++ k)) (i : Within l U) (j : Within k V) :
    Match (.done r) (.val l k) U V := .done trivial ⟨rfl,rfl⟩ h i j

end PWS.LKStar.Units.Structural.Stepwise
