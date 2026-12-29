import ProofsWithoutSyntax.LKStarG6Raw
import Mathlib.Data.List.Cycle

/-!
# Alternating cycles through distinct tensors

Tokens are paired by an involution w, and S T u v says that u and v lie on
opposite sides of the tensor T. A cycle alternates between pairs of w and pairs
separated by a tensor, and uses every tensor at most once. A shortest cycle has
no further separated pairs, so its tokens carry an induced matching.
-/

namespace PWS.LKStar.McKinley

/-- The two sides of the tensors. -/
structure Sides {N T : Type} (S : N → T → T → Prop) (w : T → T) : Prop where
  symm : ∀ {n u v}, S n u v → S n v u
  /-- There are only two sides. -/
  two : ∀ {n u v x}, S n u v → S n v x → ¬ S n u x
  /-- A token below the tensor is on one of them. -/
  or : ∀ {n u v x y}, S n u v → S n x y → S n u x ∧ S n v y ∨ S n u y ∧ S n v x
  /-- Two tensors above the same token are nested. -/
  nest : ∀ {n m u v x}, n ≠ m → S n u v → S m u x → S n x v ∨ S m v x
  invol : ∀ u, w (w u) = u
  free : ∀ u, w u ≠ u

/-- Two tokens and a tensor that separates them. -/
structure Item (N T : Type) where
  at_ : N
  a : T
  b : T

variable {N T : Type} {S : N → T → T → Prop} {w : T → T}

/-- The second token of e is paired with the first of f. -/
def Next (w : T → T) (e f : Item N T) : Prop := w e.b = f.a

def Good (S : N → T → T → Prop) (l : List (Item N T)) : Prop :=
  (∀ e ∈ l, S e.at_ e.a e.b) ∧ (l.map Item.at_).Nodup

structure Alternating (S : N → T → T → Prop) (w : T → T) (l : List (Item N T)) : Prop where
  ne : l ≠ []
  good : Good S l
  closed : Cycle.Chain (Next w) (l : Cycle (Item N T))

lemma Good.sub {l m : List (Item N T)} (h : Good S l) (s : m.Sublist l) : Good S m :=
  ⟨fun e k => h.1 e (s.subset k),h.2.sublist (s.map _)⟩

/-- Close a segment by a pair separated at a tensor that the segment does not use. -/
lemma close {i j : Item N T} {s : List (Item N T)} {n : N}
    (c : List.IsChain (Next w) (i :: s ++ [j])) (g : Good S s) (h : S n j.a i.b)
    (fresh : n ∉ s.map Item.at_) : Alternating S w (⟨n,j.a,i.b⟩ :: s) := by
  refine ⟨by simp,⟨?_,?_⟩,?_⟩
  · intro e m
    rcases List.mem_cons.mp m with rfl|m
    · exact h
    · exact g.1 e m
  · simpa using ⟨by simpa using fresh,g.2⟩
  · rw [Cycle.chain_coe_cons]
    rcases s with _|⟨k,s⟩
    · simp only [List.nil_append,List.cons_append] at c ⊢
      have := (List.isChain_cons_cons.mp c).1
      exact List.isChain_cons_cons.mpr ⟨this,List.isChain_singleton _⟩
    · rw [List.cons_append,List.cons_append] at c
      have ⟨a,b⟩ := List.isChain_cons_cons.mp c
      rw [List.cons_append]
      refine List.isChain_cons_cons.mpr ⟨a,?_⟩
      rw [← List.cons_append] at b ⊢
      rw [List.isChain_append] at b ⊢
      exact ⟨b.1,List.isChain_singleton _,by simpa [Next] using b.2.2⟩

namespace Alternating

variable {i j : Item N T} {s t : List (Item N T)} {n : N}

lemma rotate (h : Alternating S w (i :: s ++ j :: t)) : Alternating S w (j :: t ++ i :: s) := by
  have r : (i :: s ++ j :: t).IsRotated (j :: t ++ i :: s) := List.isRotated_append
  refine ⟨by simp,⟨fun e m => h.good.1 e (r.mem_iff.mpr m),
    (r.map Item.at_).nodup_iff.mp h.good.2⟩,?_⟩
  rw [← Cycle.coe_eq_coe.mpr r]
  exact h.closed

lemma segment (h : Alternating S w (i :: s ++ j :: t)) : List.IsChain (Next w) (i :: s ++ [j]) := by
  have c := h.closed
  rw [List.cons_append,Cycle.chain_coe_cons] at c
  exact c.prefix ⟨t ++ [i],by simp⟩

/-- A shorter cycle. -/
def Shorter (S : N → T → T → Prop) (w : T → T) (l : List (Item N T)) : Prop :=
  ∃ m, Alternating S w m ∧ m.length < l.length

lemma cut (h : Alternating S w (i :: s ++ j :: t)) (k : S n i.b j.a)
    (fresh : n ∉ s.map Item.at_) (o : Sides S w) : Shorter S w (i :: s ++ j :: t) := by
  refine ⟨_,close h.segment (h.good.sub ?_) (o.symm k) fresh,by simp⟩
  exact (List.sublist_append_left s (j :: t)).trans (List.sublist_cons_self _ _)

lemma split_at (m : n ∈ s.map Item.at_) : ∃ (k : Item N T) (x y : List (Item N T)),
    s = x ++ k :: y ∧ k.at_ = n := by
  obtain ⟨k,q,rfl⟩ := List.mem_map.mp m
  obtain ⟨x,y,rfl⟩ := List.mem_iff_append.mp q
  exact ⟨k,x,y,rfl,rfl⟩

/-- A separated pair between the end of i and the start of j. -/
lemma chord (h : Alternating S w (i :: s ++ j :: t)) (k : S n i.b j.a) (o : Sides S w) :
    Shorter S w (i :: s ++ j :: t) := by
  by_cases fresh : n ∈ s.map Item.at_
  swap
  · exact h.cut k fresh o
  obtain ⟨e,x,y,rfl,rfl⟩ := split_at fresh
  have hi := h.good.1 i (by simp)
  have hj := h.good.1 j (by simp)
  have he := h.good.1 e (by simp)
  have nd := h.good.2
  simp only [List.map_append,List.map_cons,List.nodup_append,List.nodup_cons,List.mem_append,
    List.mem_cons] at nd
  have len {l : List (Item N T)} (q : l.length = (i :: (x ++ e :: y) ++ j :: t).length)
      (z : Shorter S w l) : Shorter S w (i :: (x ++ e :: y) ++ j :: t) := by
    obtain ⟨m,a,b⟩ := z
    exact ⟨m,a,b.trans_eq q⟩
  -- the three rotations
  have r₁ : Alternating S w (i :: x ++ e :: (y ++ j :: t)) := by simpa using h
  have r₂ : Alternating S w (e :: (y ++ j :: t) ++ i :: x) := r₁.rotate
  have r₃ : Alternating S w (j :: (t ++ i :: x) ++ e :: y) := by
    have : Alternating S w ((i :: (x ++ e :: y)) ++ j :: t) := h
    have := this.rotate
    simpa using this
  have r₄ : Alternating S w (j :: t ++ i :: (x ++ e :: y)) := h.rotate
  rcases o.or k he with ⟨a,-⟩|⟨a,b⟩
  · exact len (by simp) (r₁.cut a (by grind) o)
  -- e runs in the same direction as the chord
  rcases o.nest (by grind) a (o.symm hi) with p|p
  swap
  · exact len (by simp; omega) (r₂.cut p (by grind) o)
  rcases o.nest (by grind) b hj with q|q
  swap
  · exact len (by simp; omega) (r₃.cut (o.symm q) (by grind) o)
  refine len (by simp; omega) (r₄.cut (n:=e.at_) ?_ (by grind) o)
  rcases o.or q p with ⟨c,-⟩|⟨-,c⟩
  · exact c
  · exact absurd he (o.two c p)

/-- Any separated pair that takes one token from each of two items. -/
lemma across (h : Alternating S w (i :: s ++ j :: t)) (o : Sides S w) {x y : T}
    (hx : x = i.a ∨ x = i.b) (hy : y = j.a ∨ y = j.b) (k : S n x y) :
    Shorter S w (i :: s ++ j :: t) := by
  have hi := h.good.1 i (by simp)
  have hj := h.good.1 j (by simp)
  have ij : i.at_ ≠ j.at_ := by
    have nd := h.good.2
    simp only [List.map_append,List.map_cons,List.cons_append,List.nodup_cons,List.mem_append,
      List.mem_cons,not_or] at nd
    exact nd.1.2.1
  have back {m : N} (q : S m j.b i.a) : Shorter S w (i :: s ++ j :: t) := by
    obtain ⟨l,a,b⟩ := h.rotate.chord q o
    exact ⟨l,a,b.trans_eq (by simp; omega)⟩
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · by_cases e : n = j.at_
    · rcases o.nest (e ▸ ij.symm) k hi with p|p
      · exact h.chord p o
      · exact h.chord (o.symm p) o
    · rcases o.nest e (o.symm k) hj with p|p
      · exact back p
      · exact back (o.symm p)
  · exact back (o.symm k)
  · exact h.chord k o
  · by_cases e : n = j.at_
    · rcases o.nest (e ▸ ij.symm) k (o.symm hi) with p|p
      · exact back (o.symm p)
      · exact back p
    · rcases o.nest e (o.symm k) (o.symm hj) with p|p
      · exact h.chord (o.symm p) o
      · exact h.chord p o

/-- The tokens of a list of items. -/
def tokens (l : List (Item N T)) : Set T := {u | ∃ e ∈ l, u = e.a ∨ u = e.b}

/-- A shortest cycle carries an induced matching. -/
theorem induced {l : List (Item N T)} (h : Alternating S w l) (o : Sides S w) :
    ∃ U : Set T, U.Nonempty ∧ (∀ u ∈ U, w u ∈ U) ∧ ∀ u ∈ U, ∃! v, v ∈ U ∧ ∃ n, S n u v := by
  induction len : l.length using Nat.strong_induction_on generalizing l with
  | _ k ih =>
    subst len
    by_cases short : Shorter S w l
    · obtain ⟨m,a,b⟩ := short
      exact ih _ b a rfl
    refine ⟨tokens l,?_,?_,?_⟩
    · obtain ⟨e,m⟩ := List.exists_mem_of_ne_nil l h.ne
      exact ⟨e.a,e,m,.inl rfl⟩
    · -- the successor and the predecessor of an item
      have next (e) (m : e ∈ l) : ∃ f ∈ l, w e.b = f.a := by
        obtain ⟨x,y,rfl⟩ := List.mem_iff_append.mp m
        have r : (x ++ e :: y).IsRotated (e :: y ++ x) := List.isRotated_append
        have c := h.closed
        rw [Cycle.coe_eq_coe.mpr r,List.cons_append,Cycle.chain_coe_cons] at c
        rcases q : y ++ x with _|⟨f,z⟩
        · rw [q] at c
          exact ⟨e,m,(List.isChain_cons_cons.mp c).1⟩
        · rw [q] at c
          exact ⟨f,by rw [r.mem_iff,List.cons_append,q]; simp,(List.isChain_cons_cons.mp c).1⟩
      have prev (e) (m : e ∈ l) : ∃ f ∈ l, w f.b = e.a := by
        obtain ⟨x,y,rfl⟩ := List.mem_iff_append.mp m
        have r : (x ++ e :: y).IsRotated (e :: y ++ x) := List.isRotated_append
        have c := h.closed
        rw [Cycle.coe_eq_coe.mpr r,List.cons_append,Cycle.chain_coe_cons,← List.cons_append] at c
        have ne : e :: (y ++ x) ≠ [] := by simp
        have g := (List.isChain_append.mp c).2.2 _ (List.getLast_mem_getLast? ne) e (by simp)
        exact ⟨_,r.mem_iff.mpr (List.getLast_mem ne),g⟩
      rintro u ⟨e,m,rfl|rfl⟩
      · obtain ⟨f,n,g⟩ := prev e m
        exact ⟨f,n,.inr (by rw [← g,o.invol])⟩
      · obtain ⟨f,n,g⟩ := next e m
        exact ⟨f,n,.inl g⟩
    · have same {e f x y n} (m : e ∈ l) (m' : f ∈ l) (hx : x = e.a ∨ x = e.b)
          (hy : y = f.a ∨ y = f.b) (k : S n x y) : e = f := by
        by_contra ne
        apply short
        obtain ⟨p,q,rfl⟩ := List.mem_iff_append.mp m
        have r : (p ++ e :: q).IsRotated (e :: q ++ p) := List.isRotated_append
        have h' : Alternating S w (e :: (q ++ p)) := by
          rcases p with _|⟨p,ps⟩
          · simpa using h
          · simpa using h.rotate
        have m' : f ∈ q ++ p := by
          rw [r.mem_iff,List.cons_append] at m'
          exact (List.mem_cons.mp m').resolve_left (Ne.symm ne)
        obtain ⟨s,t,g⟩ := List.mem_iff_append.mp m'
        rw [g] at h'
        obtain ⟨z,a,b⟩ := across (s:=s) (t:=t) (by simpa using h') o hx hy k
        refine ⟨z,a,b.trans_eq ?_⟩
        have := congrArg List.length g
        simp at this ⊢
        omega
      have irr {n x} (k : S n x x) : False := o.two k k k
      rintro u ⟨e,m,rfl|rfl⟩
      · refine ⟨e.b,⟨⟨e,m,.inr rfl⟩,_,h.good.1 e m⟩,?_⟩
        rintro v ⟨⟨f,n,g⟩,q,k⟩
        obtain rfl := same m n (.inl rfl) g k
        exact g.resolve_left fun g => irr (g ▸ k)
      · refine ⟨e.a,⟨⟨e,m,.inl rfl⟩,_,o.symm (h.good.1 e m)⟩,?_⟩
        rintro v ⟨⟨f,n,g⟩,q,k⟩
        obtain rfl := same m n (.inr rfl) g k
        exact g.resolve_right fun g => irr (g ▸ k)

end Alternating

end PWS.LKStar.McKinley
