import ProofsWithoutSyntax.LKStarUnitImageTest

/-! G7c. Necessity on arbitrary raw trees inducing their part of the graph. -/

namespace PWS.LKStar.Units.Image

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Image

variable {ι : Type} {A B : Formula} {G : SimpleGraph (Token ι)}
  {g k : Graph ι}

lemma check_empty (A : Formula) (G : SimpleGraph (Token ι)) :
    Check G A (recs Graph.empty) := ⟨test_empty _ _,UnitsOK.empty (by simp)⟩

lemma check_tensor (parts : Parts G g k true) (ne : g.Active) (nk : k.Active)
    (a : Check G A (recs g)) (b : Check G B (recs k)) :
    Check G (conj A B) (recs (fork true g k)) := by
  refine ⟨test_tensor parts ne nk a.1 b.1,?_⟩
  rw [UnitsOK]
  intro x _
  have ra := a.2
  have rb := b.2
  rw [← down_left (b := true) (k := k)] at ra
  rw [← down_right (b := true) (g := g)] at rb
  exact ⟨ra.mono (fun _ _ m => m.2),rb.mono (fun _ _ m => m.2)⟩

lemma check_collect {α : Type} {f : α → Graph ι} (cf : ∀ a, (f a).Closed)
    (t : ∀ a, Piece G (f a) → Check G (conj A B) (recs (f a))) {s : Multiset α}
    (w : Piece G (collect s f)) : Check G (conj A B) (recs (collect s f)) := by
  induction s using Multiset.induction_on with
  | empty => simpa [collect,Graph.empty] using check_empty (conj A B) G
  | cons a s ih =>
    rw [collect_cons] at w ⊢
    have u := (piece_merge (cf a) (Closed.collect cf)).mp w
    have l := t a u.left
    have r := ih u.right
    refine ⟨test_merge u l.1 r.1,?_⟩
    rw [recs_merge]
    apply l.2.merge r.2
    · intro x hx y hy e
      exact Bool.false_ne_true ((u.across (hit_recs.mp hx) (hit_recs.mp hy)).mp e)
    · intro x hx hy
      exact Multiset.disjoint_left.mp u.disjoint (hit_recs.mp hx) (hit_recs.mp hy)

lemma check_disj (a : Check G A (recs g)) (b : Check G B (recs k)) :
    Check G (disj A B) (recs (fork false g k)) := by
  rw [Check,shape,Test,UnitsOK,down_left,down_right]
  exact ⟨⟨a.1,b.1⟩,a.2,b.2⟩

theorem check_extract {t : Tree ι A} (p : Piece G (extract A t)) :
    Check G A (recs (extract A t)) := by
  induction A with
  | lit => exact ⟨trivial,trivial⟩
  | bot => exact Empty.elim t
  | top =>
    refine ⟨trivial,?_⟩
    rw [UnitsOK]
    intro u m v n
    simp only [hit_recs,extract,point,support,Multiset.map_singleton,
      Multiset.mem_singleton] at m n
    exact m.trans n.symm
  | disj A B ih ik =>
    cases t with
    | left a =>
      rw [extract] at p ⊢
      have l := (piece_fork (extract_closed A a) closed_empty).mp p
      exact check_disj (ih l.left) (check_empty B G)
    | right b =>
      rw [extract] at p ⊢
      have l := (piece_fork closed_empty (extract_closed B b)).mp p
      exact check_disj (check_empty A G) (ik l.right)
    | both a b =>
      rw [extract] at p ⊢
      have l := (piece_fork (extract_closed A a) (extract_closed B b)).mp p
      exact check_disj (ih l.left) (ik l.right)
  | conj A B ih ik =>
    rw [extract] at p ⊢
    apply check_collect (α := Tree ι A × Tree ι B)
      (fun w => (extract_closed A w.1).fork (extract_closed B w.2) true) _ p
    rintro ⟨a,b⟩ h
    have q := (piece_fork (extract_closed A a) (extract_closed B b)).mp h
    obtain ⟨x,m,y,n,_⟩ := witness_both (A := A) (B := B) (a,b)
    exact check_tensor q ⟨x,m⟩ ⟨y,n⟩ (ih q.left) (ik q.right)

end PWS.LKStar.Units.Image
