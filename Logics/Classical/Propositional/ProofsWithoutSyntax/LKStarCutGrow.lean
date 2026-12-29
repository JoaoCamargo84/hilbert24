import ProofsWithoutSyntax.LKStarCutSubst

noncomputable section
open scoped Classical

namespace PWS.LKStar.Atomic

open Image Graph
open Weak (Site target)
open Perm (Addr ASeq)
open Ports (flip)

variable {L R L' R' : Port} {Ω : ASeq}

/-! ## Pulling back a piece under literal substitution -/

variable {ι μ : Type} {G : SimpleGraph (Token ι)} {H : SimpleGraph (Token μ)}
  {P : Token ι → Path → Prop} {f : Token μ → Token ι → Prop} {δ : ι → Expansion μ}
  {g k : Graph ι} {g' k' : Graph μ} {b : Bool}

def Tracks (δ : ι → Expansion μ) (f : Token μ → Token ι → Prop) (x : Token ι) :=
  (δ x.1).terms.Nodup ∧ ∀ u, f u x ↔ u.1 ∈ (δ x.1).terms ∧ u.2 = x.2

structure Grows (G : SimpleGraph (Token ι)) (H : SimpleGraph (Token μ))
    (δ : ι → Expansion μ) (f : Token μ → Token ι → Prop) (g : Graph ι) (g' : Graph μ) : Prop where
  src : g.Closed
  dst : g'.Closed
  rep : Piece G g → (∀ x ∈ g.support, Tracks δ f x) → Represents H (pull f (recs g)) g'

lemma grows_empty : Grows G H δ f Graph.empty Graph.empty :=
  ⟨closed_empty,closed_empty,fun _ _ => ⟨by ext; simp [pull,recs,Graph.empty],piece_empty _⟩⟩

lemma grows_parts (c : Copies G H P f) (l : Grows G H δ f g g') (r : Grows G H δ f k k')
    (p : Parts G g k b) (d : ∀ x ∈ g.support + k.support, Tracks δ f x) :
    recs g' = pull f (recs g) ∧ recs k' = pull f (recs k) ∧ Parts H g' k' b := by
  have a := l.rep p.left (fun x m => d x (Multiset.mem_add.mpr (.inl m)))
  have e := r.rep p.right (fun x m => d x (Multiset.mem_add.mpr (.inr m)))
  refine ⟨a.eq,e.eq,a.piece,e.piece,Multiset.disjoint_left.mpr ?_,?_⟩
  · intro u m n
    obtain ⟨x,s,h⟩ := Copies.mem (a.mem.mp m)
    obtain ⟨y,t,j⟩ := Copies.mem (e.mem.mp n)
    cases c.single h j
    exact Multiset.disjoint_left.mp p.disjoint (hit_recs.mp s) (hit_recs.mp t)
  · intro u v m n
    obtain ⟨x,s,h⟩ := Copies.mem (a.mem.mp m)
    obtain ⟨y,t,j⟩ := Copies.mem (e.mem.mp n)
    exact (c.adj h j).trans (p.across (hit_recs.mp s) (hit_recs.mp t))

lemma closed_merge (a : g.Closed) (b : k.Closed) : (merge g k).Closed := by
  intro x y e
  rw [support_merge]
  rcases Multiset.mem_add.mp e with m|m
  · exact ⟨Multiset.mem_add.mpr (.inl (a m).1),Multiset.mem_add.mpr (.inl (a m).2)⟩
  · exact ⟨Multiset.mem_add.mpr (.inr (b m).1),Multiset.mem_add.mpr (.inr (b m).2)⟩

lemma grows_merge (c : Copies G H P f) (l : Grows G H δ f g g') (r : Grows G H δ f k k') :
    Grows G H δ f (merge g k) (merge g' k') := by
  refine ⟨closed_merge l.src r.src,closed_merge l.dst r.dst,?_⟩
  intro p d
  rw [support_merge] at d
  obtain ⟨a,e,t⟩ := grows_parts c l r ((piece_merge l.src r.src).mp p) d
  refine ⟨?_,(piece_merge l.dst r.dst).mpr t⟩
  rw [recs_merge,recs_merge,a,e]
  ext u s
  simp only [combine,pull,and_or_left,exists_or]

lemma grows_fork (c : Copies G H P f) (l : Grows G H δ f g g') (r : Grows G H δ f k k')
    (b : Bool) : Grows G H δ f (fork b g k) (fork b g' k') := by
  refine ⟨l.src.fork r.src b,l.dst.fork r.dst b,?_⟩
  intro p d
  rw [support_fork] at d
  obtain ⟨a,e,t⟩ := grows_parts c l r ((piece_fork l.src r.src).mp p) d
  refine ⟨?_,(piece_fork l.dst r.dst).mpr t⟩
  funext u s
  cases s with
  | nil => simp [recs,Graph.fork,Multiset.mem_map,pull]
  | cons j s =>
    cases j
    · change down (recs (fork b g' k')) false u s = pull f (down (recs (fork b g k)) false) u s
      rw [down_left,down_left,a]
    · change down (recs (fork b g' k')) true u s = pull f (down (recs (fork b g k)) true) u s
      rw [down_right,down_right,e]

lemma grows_collect {α : Type} {F : α → Graph ι} {K : α → Graph μ}
    (c : Copies G H P f) (s : Multiset α) (t : ∀ a, Grows G H δ f (F a) (K a)) :
    Grows G H δ f (collect s F) (collect s K) := by
  induction s using Multiset.induction_on with
  | empty => simpa [collect,Graph.empty] using (grows_empty (G:=G) (H:=H) (δ:=δ) (f:=f))
  | cons a s ih =>
    rw [collect_cons,collect_cons]
    exact grows_merge c (t a) ih

lemma points (s : Multiset ι) (b : Bool) :
    collect s (fun i => point i b) = ⟨s.map (fun i => ((i,b),[])),0⟩ := by
  simp [collect,point,Multiset.bind_singleton]

lemma support_points (s : Multiset ι) (b : Bool) :
    (collect s (fun i => point i b)).support = s.map (fun i => (i,b)) := by
  simp [points,support,Multiset.map_map]

lemma mem_points (s : Multiset ι) (b : Bool) (u : Token ι) :
    u ∈ (collect s (fun i => point i b)).support ↔ u.1 ∈ s ∧ u.2 = b := by
  rcases u with ⟨i,j⟩
  simp [support_points,eq_comm]

lemma grows_point (c : Copies G H P f) (δ : ι → Expansion μ) (i : ι) (b : Bool) :
    Grows G H δ f (point i b) (collect (δ i).terms (fun j => point j b)) := by
  refine ⟨by simp [Closed,point],by simp [points,Closed],?_⟩
  intro _ d
  obtain ⟨nd,r⟩ := d (i,b) (by simp [point,support])
  refine ⟨?_,?_,?_⟩
  · funext u s
    rcases u with ⟨j,t⟩
    rw [points]
    simp only [recs,pull,point,Multiset.mem_singleton,Prod.mk.injEq,Multiset.mem_map]
    apply propext
    constructor
    · rintro ⟨_,m,⟨rfl,rfl⟩,rfl⟩
      exact ⟨_,(r _).mpr ⟨m,rfl⟩,rfl,rfl⟩
    · rintro ⟨_,h,rfl,rfl⟩
      obtain ⟨m,e⟩ := (r _).mp h
      exact ⟨_,m,⟨rfl,e.symm⟩,rfl⟩
  · rw [support_points]
    exact nd.map (fun a b h => (Prod.mk.inj h).1)
  · intro u v m n
    have e := c.adj ((r u).mpr ((mem_points _ _ _).mp m)) ((r v).mpr ((mem_points _ _ _).mp n))
    rw [e]
    simp [Linked,points]

theorem grows_extract (c : Copies G H P f) (δ : ι → Expansion μ) (A : Formula) (s : Tree ι A) :
    Grows G H δ f (extract A s) (extract A (grow δ A s)) := by
  induction A with
  | lit a b =>
    simp only [grow,extract,expand]
    have e (l : Multiset ι) :
        collect (l.bind (fun i => (δ i).terms)) (fun j => point j b) =
        collect l (fun i => collect (δ i).terms (fun j => point j b)) := by
      simp [collect,Multiset.bind_assoc]
    rw [e]
    exact grows_collect c _ (fun i => grows_point c δ i b)
  | conj A B l r =>
    simp only [grow,extract,Expansion.map]
    have e {α β : Type} (l : Multiset α) (a : α → β) (F : β → Graph μ) :
        collect (l.map a) F = collect l (fun i => F (a i)) := by
      simp [collect,Multiset.bind_map]
    rw [e]
    exact grows_collect c _ (fun w => grows_fork c (l w.1) (r w.2) true)
  | disj A B l r =>
    cases s with
    | left a => exact grows_fork c (l a) grows_empty false
    | right b => exact grows_fork c grows_empty (r b) false
    | both a b => exact grows_fork c (l a) (r b) false

end PWS.LKStar.Atomic
