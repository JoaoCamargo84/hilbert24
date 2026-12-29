import ProofsWithoutSyntax.LKStarG6MFTensors
import ProofsWithoutSyntax.LKStarHughesFull

/-!
# Proofs without weakening, read off the graph

`Unweakened X` says that every root is hit and that at every disjunction both sides are hit in
the current slice. At a conjunction the slice splits into its components. On a proof that
comes from expansion trees this says that no tree contains a default rule.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Image

open PWS.LKStar.Formula Graph
open Perm (Addr ASeq)

variable {V W ι : Type} {A B : Formula} {G : SimpleGraph V} {P Q : V → Path → Prop}
  {D S : Set V} {Γ : ASeq} {X Y : Annals Γ}

/-! ## The descent through a formula -/

/-- The part of P in the component of u. -/
def cell (G : SimpleGraph V) (P : V → Path → Prop) (u : V) := keepOn P (block G (hit P) u)

/-- Every slice is nonempty. A disjunction passes the slice on to both sides, a conjunction
passes on each component separately. -/
def Plain (G : SimpleGraph V) : Formula → (V → Path → Prop) → Prop
  | .lit _ _, P => (hit P).Nonempty
  | .disj A B, P => Plain G A (down P false) ∧ Plain G B (down P true)
  | .conj A B, P => (hit P).Nonempty ∧ ∀ u ∈ hit P,
      Plain G A (down (cell G P u) false) ∧ Plain G B (down (cell G P u) true)

/-- No root and no disjunct is introduced by weakening. -/
def Unweakened (X : Annals Γ) : Prop := ∀ z A, Γ z = some A → Plain X.C A (row X.h z)

lemma Plain.nonempty (h : Plain G A P) : (hit P).Nonempty := by
  induction A generalizing P with
  | lit => exact h
  | conj => exact h.1
  | disj A B i j =>
    obtain ⟨x,m⟩ := i h.1
    exact ⟨x,hit_down m⟩

/-! ## Isomorphisms -/

section Relabel

variable {H : SimpleGraph W} {F : W → Path → Prop} (e : V ≃ W)
  (a : ∀ x y, G.Adj x y ↔ H.Adj (e x) (e y)) (r : ∀ x s, P x s ↔ F (e x) s)

include a r in
lemma block_equiv (u v : V) : v ∈ block G (hit P) u ↔ e v ∈ block H (hit F) (e u) := by
  refine ⟨fun m S c h => ?_,fun m => Together.back e a r m⟩
  exact m (e ⁻¹' S) (fun x y hx hy k =>
    c ((hit_map e r _).mp hx) ((hit_map e r _).mp hy) ((a _ _).mp k)) h

include a r in
theorem Plain.map (h : Plain G A P) : Plain H A F := by
  induction A generalizing P F with
  | lit =>
    obtain ⟨x,m⟩ := h
    exact ⟨e x,(hit_map e r x).mp m⟩
  | disj A B i j =>
    exact ⟨i (fun x s => r x (false :: s)) h.1,j (fun x s => r x (true :: s)) h.2⟩
  | conj A B i j =>
    obtain ⟨⟨x,m⟩,h⟩ := h
    refine ⟨⟨e x,(hit_map e r x).mp m⟩,fun w hw => ?_⟩
    obtain ⟨u,rfl⟩ := e.surjective w
    have k := h u ((hit_map e r u).mpr hw)
    exact ⟨i (fun x s => and_congr (block_equiv e a r u x) (r x (false :: s))) k.1,
      j (fun x s => and_congr (block_equiv e a r u x) (r x (true :: s))) k.2⟩

end Relabel

theorem unweakened_of_iso (e : X.toData.Iso Y.toData) (h : Unweakened X) : Unweakened Y := by
  obtain ⟨f,a,_,c⟩ := e
  let g : X.W ≃ Y.W := f
  have ce (x : X.W) : Y.h (g x) = X.h x := c x
  exact fun z A m => (h z A m).map g a fun x s => by simp only [row,ce]

theorem unweakened_iff_of_iso (e : X.toData.Iso Y.toData) : Unweakened X ↔ Unweakened Y :=
  ⟨unweakened_of_iso e,unweakened_of_iso (iso_symm e)⟩

theorem Unweakened.covers (h : Unweakened X) : Covers X := by
  intro z m
  obtain ⟨A,e⟩ := Option.ne_none_iff_exists'.mp m
  obtain ⟨x,k⟩ := (h z A e).nonempty
  exact ⟨x,hit_row.mp k⟩

/-! ## Components of a union -/

/-- Every component of P has the property F. -/
def Each (G : SimpleGraph V) (F : (V → Path → Prop) → Prop) (P : V → Path → Prop) : Prop :=
  ∀ u ∈ hit P, F (cell G P u)

lemma cell_left (d : ∀ u ∈ hit P, ∀ v ∈ hit Q, ¬ G.Adj u v) (n : ∀ u ∈ hit P, u ∉ hit Q)
    {u : V} (m : u ∈ hit P) : cell G (combine P Q) u = cell G P u := by
  have c : ClosedIn G (hit (combine P Q)) (hit P) := fun x y _ hy e k =>
    (hit_combine.mp hy).resolve_right fun h => d x k y h e
  have b : block G (hit (combine P Q)) u = block G (hit P) u :=
    block_cut m (fun x k => hit_combine.mpr (.inl k)) c
  funext x s
  refine propext ⟨fun ⟨k,h⟩ => ?_,fun ⟨k,h⟩ => ?_⟩
  · rw [b] at k
    exact ⟨k,h.resolve_right fun q => n x (block_mem m k) ⟨s,q⟩⟩
  · exact ⟨by rw [b]; exact k,.inl h⟩

lemma combine_comm (P Q : V → Path → Prop) : combine P Q = combine Q P :=
  funext fun _ => funext fun _ => propext or_comm

lemma each_combine {F : (V → Path → Prop) → Prop} (d : ∀ u ∈ hit P, ∀ v ∈ hit Q, ¬ G.Adj u v)
    (n : ∀ u ∈ hit P, u ∉ hit Q) : Each G F (combine P Q) ↔ Each G F P ∧ Each G F Q := by
  have r {u} (m : u ∈ hit Q) : cell G (combine P Q) u = cell G Q u := by
    rw [combine_comm]
    exact cell_left (fun u m v k e => d v k u m e.symm) (fun u m k => n u k m) m
  constructor
  · intro h
    exact ⟨fun u m => cell_left d n m ▸ h u (hit_combine.mpr (.inl m)),
      fun u m => r m ▸ h u (hit_combine.mpr (.inr m))⟩
  · rintro ⟨h,k⟩ u m
    rcases hit_combine.mp m with m|m
    · exact cell_left d n m ▸ h u m
    · exact r m ▸ k u m

lemma each_empty {F : (V → Path → Prop) → Prop} (h : ∀ u, u ∉ hit P) : Each G F P :=
  fun u m => (h u m).elim

lemma each_one {F : (V → Path → Prop) → Prop} (m : (hit P).Nonempty)
    (c : ∀ u ∈ hit P, ∀ v ∈ hit P, Together G (hit P) u v) : Each G F P ↔ F P := by
  have e {u} (hu : u ∈ hit P) : cell G P u = P := funext fun x => funext fun s =>
    propext ⟨fun h => h.2,fun h => ⟨c u hu x ⟨s,h⟩,h⟩⟩
  obtain ⟨u,hu⟩ := m
  exact ⟨fun h => e hu ▸ h u hu,fun h v hv => (e hv).symm ▸ h⟩

/-! ## Agreement with expansion trees -/

/-- Every disjunction in the tree has both parts. -/
def Whole : (A : Formula) → Tree ι A → Prop
  | .lit _ _, _ => True
  | .conj A B, s => ∀ w ∈ s.terms, Whole A w.1 ∧ Whole B w.2
  | .disj A B, .both s t => Whole A s ∧ Whole B t
  | .disj _ _, _ => False

lemma whole_full {A : Formula} (t : Tree ℕ A) : Whole A t ↔ Hughes.FullTree A t := by
  induction A with
  | lit => exact Iff.rfl
  | conj A B i j => exact forall₂_congr fun w _ => and_congr (i w.1) (j w.2)
  | disj A B i j =>
    cases t with
    | left | right => exact Iff.rfl
    | both s u => exact and_congr (i s) (j u)

lemma whole_rename {κ : Type} (g : ι → κ) {A : Formula} (t : Tree ι A) :
    Whole A (Tree.rename g A t) ↔ Whole A t := by
  induction A with
  | lit => exact Iff.rfl
  | conj A B i j =>
    change (∀ w ∈ Multiset.map _ t.terms,_) ↔ _
    rw [Multiset.forall_mem_map_iff]
    exact forall₂_congr fun w _ => and_congr (i w.1) (j w.2)
  | disj A B i j =>
    cases t with
    | left | right => exact Iff.rfl
    | both s u => exact and_congr (i s) (j u)

variable {H : SimpleGraph (Token ι)} {g k : Graph ι}

lemma each_collect {α : Type} {f : α → Graph ι} {F : (Token ι → Path → Prop) → Prop}
    (cf : ∀ a, (f a).Closed) {q : α → Prop}
    (e : ∀ a, Piece H (f a) → (Each H F (recs (f a)) ↔ q a)) {s : Multiset α}
    (p : Piece H (collect s f)) : Each H F (recs (collect s f)) ↔ ∀ a ∈ s, q a := by
  induction s using Multiset.induction_on with
  | empty => exact iff_of_true (each_empty (P:=recs Graph.empty) (by simp)) (by simp)
  | cons a s ih =>
    rw [collect_cons] at p ⊢
    have u := (piece_merge (cf a) (Closed.collect cf)).mp p
    rw [recs_merge,each_combine,e _ u.left,ih u.right,Multiset.forall_mem_cons]
    · intro x hx y hy r
      exact Bool.false_ne_true ((u.across (hit_recs.mp hx) (hit_recs.mp hy)).mp r)
    · intro x hx hy
      exact Multiset.disjoint_left.mp u.disjoint (hit_recs.mp hx) (hit_recs.mp hy)

lemma fork_together (a : Parts H g k true) (ng : g.Active) (nk : k.Active) :
    ∀ u ∈ hit (recs (fork true g k)), ∀ v ∈ hit (recs (fork true g k)),
      Together H (hit (recs (fork true g k))) u v := by
  let U := hit (recs (fork true g k))
  have mem (u) : u ∈ U ↔ u ∈ g.support ∨ u ∈ k.support := by simp [U,support_fork]
  obtain ⟨u,m⟩ := ng
  obtain ⟨v,n⟩ := nk
  have cross {x y} (a₀ : x ∈ g.support) (a₁ : y ∈ k.support) : Together H U x y :=
    fun _ c => c ((mem _).mpr (.inl a₀)) ((mem _).mpr (.inr a₁)) ((a.across a₀ a₁).mpr rfl)
  intro x hx y hy
  rcases (mem _).mp hx with b|b <;> rcases (mem _).mp hy with d|d
  · exact (cross b n).trans (cross d n).symm
  · exact cross b d
  · exact (cross d b).symm
  · exact (cross m b).symm.trans (cross m d)

lemma plain_empty (A : Formula) : ¬ Plain H A (recs Graph.empty) := fun h => by
  obtain ⟨x,m⟩ := h.nonempty
  simp at m

/-- On the drawing of an expansion tree the descent finds the default rules. -/
theorem plain_extract {t : Tree ι A} (p : Piece H (extract A t)) :
    Plain H A (recs (extract A t)) ↔ Whole A t := by
  induction A with
  | lit a s =>
    refine iff_of_true ?_ trivial
    obtain ⟨u,m⟩ := extract_nonempty (lit a s) t
    exact ⟨u,hit_recs.mpr m⟩
  | disj A B i j =>
    cases t with
    | left a =>
      rw [extract,Plain,down_left,down_right]
      exact iff_of_false (fun h => plain_empty B h.2) id
    | right b =>
      rw [extract,Plain,down_left,down_right]
      exact iff_of_false (fun h => plain_empty A h.1) id
    | both a b =>
      rw [extract] at p ⊢
      have l := (piece_fork (extract_closed A a) (extract_closed B b)).mp p
      rw [Plain,down_left,down_right,i l.left,j l.right]; rfl
  | conj A B i j =>
    have ne : (hit (recs (extract (conj A B) t))).Nonempty := by
      obtain ⟨u,m⟩ := extract_nonempty (conj A B) t
      exact ⟨u,hit_recs.mpr m⟩
    rw [Plain,and_iff_right ne]
    rw [extract] at p ⊢
    refine each_collect (α:=Tree ι A × Tree ι B)
      (F:=fun P => Plain H A (down P false) ∧ Plain H B (down P true))
      (fun w => (extract_closed A w.1).fork (extract_closed B w.2) true) ?_ p
    rintro ⟨a,b⟩ h
    have q := (piece_fork (extract_closed A a) (extract_closed B b)).mp h
    rw [each_one,down_left,down_right,i q.left,j q.right]
    · obtain ⟨u,m⟩ := extract_nonempty A a
      exact ⟨u,hit_recs.mpr (by rw [support_fork]; exact Multiset.mem_add.mpr (.inl m))⟩
    · exact fork_together q (extract_nonempty A a) (extract_nonempty B b)

end PWS.LKStar.Image
