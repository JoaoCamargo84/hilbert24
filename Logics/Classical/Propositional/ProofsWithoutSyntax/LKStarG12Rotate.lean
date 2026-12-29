import ProofsWithoutSyntax.LKStarG12Disj

/-!
# d3 · Rotations of the ∧-rules decide φ without mix

A saturation without mix is a tree of ∧-rules. With names for its axioms it is a relevant valid
tree of `Converse` (`good`), and the edges of φ are the edges of the tree (`edge_iff`). The
criterion is then `Converse.rotEq_iff_rEdge`.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.G3p

open Converse (Pos Dec Avail Valid Relevant Good REdge RotEq InSide dir)
open PWS.LKStar.Formula Function

variable {Γ : List Formula} {S : Set Pos} {X Y p q : Pos} {d d' : Der} {A B : Formula}
  {s t : Sat} {lab : ℕ → Pos × Pos} {e : Dec}

/-! ## Trees with names -/

/-- The ∧-skeleton with the names n. -/
def Sat.tree : (s : Sat) → (s.Ax → ℕ) → Converse.Tree ℕ
  | .ax _ _, n => .leaf (n ())
  | .or _ t, n => t.tree n
  | .and X l r, n => .node X (l.tree (n ∘ Sum.inl)) (r.tree (n ∘ Sum.inr))
  | .mix l r, n => .node [] (l.tree (n ∘ Sum.inl)) (r.tree (n ∘ Sum.inr))

lemma tree_leafSet (s : Sat) (n : s.Ax → ℕ) : (s.tree n).leafSet = Set.range n := by
  induction s with
  | ax p q =>
    ext k
    exact ⟨fun h => ⟨(),h.symm⟩,fun ⟨u,h⟩ => h.symm⟩
  | or X t ih => exact ih n
  | and X l r i j | mix l r i j =>
    ext k
    simp only [Sat.tree,Converse.Tree.leafSet_node,i,j,Set.mem_union,Set.mem_range,comp]
    constructor
    · rintro (⟨u,h⟩|⟨u,h⟩)
      · exact ⟨.inl u,h⟩
      · exact ⟨.inr u,h⟩
    · rintro ⟨u|u,h⟩
      · exact .inl ⟨u,h⟩
      · exact .inr ⟨u,h⟩

/-- n names the axioms apart and lab gives their literals. -/
def Names (lab : ℕ → Pos × Pos) (s : Sat) (n : s.Ax → ℕ) : Prop :=
  Injective n ∧ ∀ i, lab (n i) = s.lits i

lemma Names.left {l r : Sat} {n} (h : Names lab (.and X l r) n) : Names lab l (n ∘ Sum.inl) :=
  ⟨h.1.comp Sum.inl_injective,fun i => h.2 (.inl i)⟩

lemma Names.right {l r : Sat} {n} (h : Names lab (.and X l r) n) : Names lab r (n ∘ Sum.inr) :=
  ⟨h.1.comp Sum.inr_injective,fun i => h.2 (.inr i)⟩

lemma apart {l r : Sat} {n} (h : Names lab (.and X l r) n) :
    Disjoint (l.tree (n ∘ Sum.inl)).leafSet (r.tree (n ∘ Sum.inr)).leafSet := by
  rw [tree_leafSet,tree_leafSet,Set.disjoint_left]
  rintro _ ⟨u,rfl⟩ ⟨v,k⟩
  exact Sum.inr_ne_inl (h.1 k)

theorem named_iff (m : s.MixFree) {t : Converse.Tree ℕ} :
    Named lab s t ↔ ∃ n, Names lab s n ∧ t = s.tree n := by
  constructor
  · intro h
    induction h with
    | ax i => exact ⟨fun _ => i,⟨fun _ _ _ => rfl,fun _ => rfl⟩,rfl⟩
    | or _ ih =>
      obtain ⟨n,h,rfl⟩ := ih m
      exact ⟨n,h,rfl⟩
    | @and X l r t u _ _ a i j =>
      obtain ⟨n,h,rfl⟩ := i m.1
      obtain ⟨k,g,rfl⟩ := j m.2
      rw [tree_leafSet,tree_leafSet,Set.disjoint_left] at a
      refine ⟨Sum.elim n k,⟨h.1.sumElim g.1 fun u v z => a ⟨u,rfl⟩ ⟨v,z.symm⟩,?_⟩,rfl⟩
      rintro (i|i)
      · exact h.2 i
      · exact g.2 i
  · rintro ⟨n,h,rfl⟩
    induction s with
    | ax p q =>
      have k := h.2 ()
      have := Named.ax (lab:=lab) (n ())
      rw [k] at this
      exact this
    | or X t ih => exact .or (ih m n h)
    | and X l r i j => exact .and (i m.1 _ h.left) (j m.2 _ h.right) (apart h)
    | mix => exact m.elim

/-! ## Saturations of derivations -/

/-- p is a literal of an axiom. -/
def Sat.At (p : Pos) : Sat → Prop
  | .ax q r => p = q ∨ p = r
  | .or _ t => t.At p
  | .and _ l r | .mix l r => l.At p ∨ r.At p

lemma has_iff : s.Has X ↔ ∃ p, s.At p ∧ X <+: p := by
  induction s <;> simp_all [Sat.Has,Sat.At,or_and_right,exists_or]

lemma at_iff : s.At p ↔ ∃ i, p = (s.lits i).1 ∨ p = (s.lits i).2 := by
  induction s with
  | ax q r => exact ⟨fun h => ⟨(),h⟩,fun ⟨_,h⟩ => h⟩
  | or X t ih => exact ih
  | and X l r i j | mix l r i j =>
    simp only [Sat.At,i,j]
    constructor
    · rintro (⟨u,h⟩|⟨u,h⟩)
      · exact ⟨.inl u,h⟩
      · exact ⟨.inr u,h⟩
    · rintro ⟨u|u,h⟩
      · exact .inl ⟨u,h⟩
      · exact .inr ⟨u,h⟩

/-- The literals lie in the sequent. -/
lemma at_under (h : Proves Γ S d) (k : (saturate d).At p) : ∃ Z ∈ S, Z <+: p := by
  have lift {S : Set Pos} {X : Pos} {T : Set Pos} (hX : X ∈ S)
      (hT : ∀ Y ∈ T, ∃ i, Y = X ++ [i]) : (∃ Z ∈ S \ {X} ∪ T, Z <+: p) → ∃ Z ∈ S, Z <+: p := by
    rintro ⟨Z,(⟨a,_⟩|a),b⟩
    · exact ⟨Z,a,b⟩
    · obtain ⟨i,rfl⟩ := hT Z a
      exact ⟨X,hX,(List.prefix_append _ _).trans b⟩
  induction h with
  | ax hp hq =>
    rcases k with rfl|rfl
    · exact ⟨_,hp,List.prefix_rfl⟩
    · exact ⟨_,hq,List.prefix_rfl⟩
  | or hX _ _ ih =>
    refine lift hX (stem_or _) (ih ?_)
    simp only [saturate] at k
    split_ifs at k <;> exact k
  | and hX _ _ _ i j =>
    simp only [saturate] at k
    split_ifs at k
    · exact k.elim (fun k => lift hX (stem_and _ _) (i k)) fun k => lift hX (stem_and _ _) (j k)
    · exact lift hX (stem_and _ _) (j k)
    · exact lift hX (stem_and _ _) (i k)
    · exact k.elim (fun k => lift hX (stem_and _ _) (i k)) fun k => lift hX (stem_and _ _) (j k)

/-- In a premise on X ++ [i], what lies in X lies in X ++ [i]. -/
lemma at_side {i : ℕ} (a : Anti S) (hX : X ∈ S) (h : Proves Γ (S \ {X} ∪ {X ++ [i]}) d)
    (k : (saturate d).At p) (b : X <+: p) : X ++ [i] <+: p := by
  obtain ⟨Z,(⟨m,n⟩|m),c⟩ := at_under h k
  · rcases List.prefix_or_prefix_of_prefix b c with g|g
    · exact (n (a X hX Z m g).symm).elim
    · exact (n (a Z m X hX g)).elim
  · exact m ▸ c

/-- What `saturate` leaves is relevant, and the premises of its rules ∧ keep to their parts. -/
def Sat.Sane : Sat → Prop
  | .ax .. => True
  | .or _ t => t.Sane
  | .and X l r => l.Has (X ++ [0]) ∧ r.Has (X ++ [1]) ∧ (∀ p, l.At p → X <+: p → X ++ [0] <+: p) ∧
      (∀ p, r.At p → X <+: p → X ++ [1] <+: p) ∧ l.Sane ∧ r.Sane
  | .mix l r => l.Sane ∧ r.Sane

lemma sane (a : Anti S) (h : Proves Γ S d) : (saturate d).Sane := by
  induction h with
  | ax => trivial
  | or hX _ _ ih =>
    simp only [saturate]
    split_ifs <;> exact ih (a.or hX)
  | and hX _ k l i j =>
    have i := i (a.and hX 0)
    have j := j (a.and hX 1)
    simp only [saturate]
    split_ifs with u v v
    · exact ⟨u,v,fun p => at_side a hX k,fun p => at_side a hX l,i,j⟩
    · exact j
    · exact i
    · exact ⟨i,j⟩

/-! ## The tree is valid and relevant -/

lemma uses_of_has {n : s.Ax → ℕ} (h : Names lab s n) (k : s.Has (Y)) :
    ∃ i ∈ (s.tree n).leafSet, Converse.Uses lab i Y := by
  obtain ⟨p,a,b⟩ := has_iff.mp k
  obtain ⟨i,c⟩ := at_iff.mp a
  refine ⟨n i,tree_leafSet s n ▸ ⟨i,rfl⟩,?_⟩
  unfold Converse.Uses
  rw [h.2 i]
  rcases c with rfl|rfl
  · exact .inl b
  · exact .inr b

lemma relevant (m : s.MixFree) (k : s.Sane) {n : s.Ax → ℕ} (h : Names lab s n) :
    Relevant lab (s.tree n) := by
  induction s with
  | ax => trivial
  | or X t ih => exact ih m k h
  | and X l r i j =>
    obtain ⟨u,hu,a⟩ := uses_of_has h.left k.1
    obtain ⟨v,hv,b⟩ := uses_of_has h.right k.2.1
    have c {i : ℕ} : X <+: X ++ [i] := List.prefix_append _ _
    exact ⟨⟨u,hu,a.imp c.trans c.trans⟩,⟨v,hv,b.imp c.trans c.trans⟩,
      i m.1 k.2.2.2.2.1 h.left,j m.2 k.2.2.2.2.2 h.right⟩
  | mix => exact m.elim

lemma tree_wf (m : s.MixFree) {n : s.Ax → ℕ} (h : Names lab s n) : (s.tree n).WF := by
  induction s with
  | ax => trivial
  | or X t ih => exact ih m h
  | and X l r i j => exact ⟨i m.1 h.left,j m.2 h.right,apart h⟩
  | mix => exact m.elim

/-- The state e has decided exactly what lies strictly above the sequent. -/
def Fit (Γ : List Formula) (S : Set Pos) (e : Dec) : Prop :=
  ∀ X ∈ S, Avail (IsAnd Γ) e X ∧ ∀ Y, X <+: Y → e Y = none

lemma dir_concat (X : Pos) (i : ℕ) : dir X (X ++ [i]) = (i == 1) := by simp [dir]

lemma Fit.or (f : Fit Γ S e) (hX : X ∈ S) (k : look Γ X = some (disj A B)) :
    Fit Γ (S \ {X} ∪ {X ++ [0],X ++ [1]}) e := by
  rintro Z (⟨hZ,_⟩|hZ)
  · exact f Z hZ
  obtain ⟨i,rfl⟩ := stem_or X Z hZ
  refine ⟨fun Y hY c n => ?_,fun Y c => (f X hX).2 Y ((List.prefix_append _ _).trans c)⟩
  rcases List.prefix_concat_iff.mp c with c|c
  · exact (n c).elim
  have nx : Y ≠ X := by rintro rfl; obtain ⟨A',B',u⟩ := hY; simp [k] at u
  rw [(f X hX).1 Y hY c nx]
  obtain ⟨u,rfl⟩ := c
  cases u with
  | nil => simp at nx
  | cons a u => simp [dir]

lemma Fit.and (a : Anti S) (f : Fit Γ S e) (hX : X ∈ S) (i : ℕ) :
    Fit Γ (S \ {X} ∪ {X ++ [i]}) (update e X (some (i == 1))) := by
  rintro Z (⟨hZ,nZ⟩|rfl)
  · have n : ¬ X <+: Z := fun c => nZ (a X hX Z hZ c).symm
    refine ⟨(Converse.avail_update_of_not_prefix n).mpr (f Z hZ).1,fun Y c => ?_⟩
    have : Y ≠ X := by rintro rfl; exact nZ (a Z hZ Y hX c)
    rw [update_of_ne this]
    exact (f Z hZ).2 Y c
  · refine ⟨fun Y hY c n => ?_,fun Y c => ?_⟩
    · rcases List.prefix_concat_iff.mp c with c|c
      · exact (n c).elim
      by_cases nx : Y = X
      · subst nx; rw [update_self,dir_concat]
      rw [update_of_ne nx,(f X hX).1 Y hY c nx]
      obtain ⟨u,rfl⟩ := c
      cases u with
      | nil => simp at nx
      | cons a u => simp [dir]
    · have : Y ≠ X := by rintro rfl; have := c.length_le; simp at this
      rw [update_of_ne this]
      exact (f X hX).2 Y ((List.prefix_append _ _).trans c)

/-- A premise that does not use its part of X is valid before X is decided. -/
lemma undecided {i : ℕ} {b : Option Bool} (a : Anti S) (hX : X ∈ S)
    (h : Proves Γ (S \ {X} ∪ {X ++ [i]}) d) (m : (saturate d).MixFree)
    (k : ¬ (saturate d).Has (X ++ [i])) {n} (g : Names lab (saturate d) n)
    (v : Valid (IsAnd Γ) lab (update e X b) ((saturate d).tree n)) :
    Valid (IsAnd Γ) lab e ((saturate d).tree n) := by
  refine (Converse.valid_update_of_free (Converse.free_of_relevant
    (relevant m (sane (a.and hX i) h) g) ?_)).mp v
  intro u hu c
  rw [tree_leafSet] at hu
  obtain ⟨j,rfl⟩ := hu
  unfold Converse.Uses at c
  rw [g.2 j] at c
  rcases c with c|c
  · have w : (saturate d).At ((saturate d).lits j).1 := at_iff.mpr ⟨j,.inl rfl⟩
    exact k (has_iff.mpr ⟨_,w,at_side a hX h w c⟩)
  · have w : (saturate d).At ((saturate d).lits j).2 := at_iff.mpr ⟨j,.inr rfl⟩
    exact k (has_iff.mpr ⟨_,w,at_side a hX h w c⟩)

/-- Validity for all names, as a predicate on the saturation. -/
def Sat.Ok (Γ : List Formula) (lab : ℕ → Pos × Pos) (e : Dec) (s : Sat) : Prop :=
  s.MixFree → ∀ n, Names lab s n → Valid (IsAnd Γ) lab e (s.tree n)

lemma valid (a : Anti S) (f : Fit Γ S e) (h : Proves Γ S d) : (saturate d).Ok Γ lab e := by
  induction h generalizing e with
  | ax hp hq ep eq =>
    intro _ n g
    have k : lab (n ()) = (_,_) := g.2 ()
    change ¬ IsAnd Γ (lab (n ())).1 ∧ ¬ IsAnd Γ (lab (n ())).2 ∧ Avail (IsAnd Γ) e (lab (n ())).1 ∧
      Avail (IsAnd Γ) e (lab (n ())).2
    rw [k]
    refine ⟨?_,?_,(f _ hp).1,(f _ hq).1⟩
    · rintro ⟨A,B,u⟩; simp [ep] at u
    · rintro ⟨A,B,u⟩; simp [eq] at u
  | or hX eX _ ih =>
    have := ih (a.or hX) (f.or hX eX)
    simp only [saturate]
    split_ifs <;> exact this
  | and hX eX k l i j =>
    have i := i (a.and hX 0) (f.and a hX 0)
    have j := j (a.and hX 1) (f.and a hX 1)
    simp only [saturate]
    split_ifs with u v v
    · intro m n g
      exact ⟨⟨_,_,eX⟩,(f _ hX).1,(f _ hX).2 _ List.prefix_rfl,i m.1 _ g.left,j m.2 _ g.right⟩
    · exact fun m n g => undecided a hX l m v g (j m n g)
    · exact fun m n g => undecided a hX k m u g (i m n g)
    · exact fun m => m.elim

theorem good (h : Derives Γ d) (m : (saturate d).MixFree) {n} (g : Names lab (saturate d) n) :
    Good (IsAnd Γ) lab (fun _ => none) ((saturate d).tree n) := by
  refine ⟨valid (anti_roots Γ) ?_ h m n g,relevant m (sane (anti_roots Γ) h) g,tree_wf m g⟩
  rintro _ ⟨k,-,rfl⟩
  refine ⟨fun Y hY c n => ?_,fun _ _ => rfl⟩
  rcases List.prefix_concat_iff (l₂:=[]) (a:=k) |>.mp c with c|c
  · exact (n c).elim
  · obtain rfl := List.prefix_nil.mp c
    obtain ⟨A,B,u⟩ := hY
    simp [look] at u

/-! ## The edges -/

lemma rEdge_mem {t : Converse.Tree ℕ} {u v : ℕ × Bool} (h : REdge lab t u v) :
    u.1 ∈ t.leafSet ∧ v.1 ∈ t.leafSet := by
  induction t with
  | leaf => exact h.elim
  | node X l r i j =>
    rcases h with h|h|h|h
    · exact ⟨.inl (i h).1,.inl (i h).2⟩
    · exact ⟨.inr (j h).1,.inr (j h).2⟩
    · exact ⟨.inl h.1,.inr h.2.1⟩
    · exact ⟨.inr h.2.1,.inl h.1⟩

lemma posOf_name {n : s.Ax → ℕ} (h : Names lab s n) (u : s.Ax × Bool) :
    Converse.posOf lab (n u.1,u.2) = s.pos u := by
  simp only [Converse.posOf,Sat.pos,h.2 u.1]

lemma pos_at (s : Sat) (u : s.Ax × Bool) : s.At (s.pos u) := by
  refine at_iff.mpr ⟨u.1,?_⟩
  unfold Sat.pos
  split_ifs
  · exact .inr rfl
  · exact .inl rfl

lemma inSide_iff {i : ℕ} (h : ∀ p, s.At p → X <+: p → X ++ [i] <+: p) (k : s.At p) :
    InSide X (i == 1) p ↔ X ++ [i] <+: p := by
  constructor
  · exact fun g => h p k g.1
  · rintro ⟨u,rfl⟩
    refine ⟨⟨[i] ++ u,by simp⟩,fun e => ?_,by simp [dir]⟩
    have := congrArg List.length e
    simp at this

theorem edge_iff (m : s.MixFree) (k : s.Sane) {n : s.Ax → ℕ} (h : Names lab s n)
    (u v : s.Ax × Bool) :
    REdge lab (s.tree n) (n u.1,u.2) (n v.1,v.2) ↔ s.Edge u v := by
  induction s with
  | ax => exact Iff.rfl
  | or X t ih => exact ih m k h u v
  | mix => exact m.elim
  | and X l r i j =>
    obtain ⟨_,_,kl,kr,sl,sr⟩ := k
    have d := Set.disjoint_left.mp (apart h)
    have ml (a : l.Ax) : n (.inl a) ∈ (l.tree (n ∘ Sum.inl)).leafSet :=
      tree_leafSet l _ ▸ ⟨a,rfl⟩
    have mr (a : r.Ax) : n (.inr a) ∈ (r.tree (n ∘ Sum.inr)).leafSet :=
      tree_leafSet r _ ▸ ⟨a,rfl⟩
    have nl (a : l.Ax) : n (.inl a) ∉ (r.tree (n ∘ Sum.inr)).leafSet := d (ml a)
    have nr (a : r.Ax) : n (.inr a) ∉ (l.tree (n ∘ Sum.inl)).leafSet := fun c => d c (mr a)
    have pl (a : l.Ax) (b : Bool) : Converse.posOf lab (n (.inl a),b) = l.pos (a,b) :=
      posOf_name h.left (a,b)
    have pr (a : r.Ax) (b : Bool) : Converse.posOf lab (n (.inr a),b) = r.pos (a,b) :=
      posOf_name h.right (a,b)
    have il (a) (b) : InSide X false (l.pos (a,b)) ↔ X ++ [0] <+: l.pos (a,b) :=
      inSide_iff (i:=0) kl (pos_at l (a,b))
    have ir (a) (b) : InSide X true (r.pos (a,b)) ↔ X ++ [1] <+: r.pos (a,b) :=
      inSide_iff (i:=1) kr (pos_at r (a,b))
    have el (u v : ℕ × Bool) (c : u.1 ∉ (l.tree (n ∘ Sum.inl)).leafSet ∨
        v.1 ∉ (l.tree (n ∘ Sum.inl)).leafSet) : ¬ REdge lab (l.tree (n ∘ Sum.inl)) u v :=
      fun g => c.elim (· (rEdge_mem g).1) (· (rEdge_mem g).2)
    have er (u v : ℕ × Bool) (c : u.1 ∉ (r.tree (n ∘ Sum.inr)).leafSet ∨
        v.1 ∉ (r.tree (n ∘ Sum.inr)).leafSet) : ¬ REdge lab (r.tree (n ∘ Sum.inr)) u v :=
      fun g => c.elim (· (rEdge_mem g).1) (· (rEdge_mem g).2)
    obtain ⟨u|u,a⟩ := u <;> obtain ⟨v|v,b⟩ := v
    · refine Iff.trans (or_iff_left ?_) (i m.1 sl h.left (u,a) (v,b))
      rintro (g|g|g)
      · exact er _ _ (.inl (nl u)) g
      · exact nl v g.2.1
      · exact nl u g.2.1
    · refine Iff.trans ?_ (and_congr (il u a) (ir v b))
      rw [← pl u a,← pr v b]
      constructor
      · rintro (g|g|g|g)
        · exact (el _ _ (.inr (nr v)) g).elim
        · exact (er _ _ (.inl (nl u)) g).elim
        · exact g.2.2
        · exact (nr v g.1).elim
      · exact fun g => .inr (.inr (.inl ⟨ml u,mr v,g⟩))
    · refine Iff.trans ?_ (and_congr (il v b) (ir u a))
      rw [← pl v b,← pr u a]
      constructor
      · rintro (g|g|g|g)
        · exact (el _ _ (.inl (nr u)) g).elim
        · exact (er _ _ (.inr (nl v)) g).elim
        · exact (nr u g.1).elim
        · exact g.2.2
      · exact fun g => .inr (.inr (.inr ⟨ml v,mr u,g⟩))
    · refine Iff.trans ?_ (j m.2 sr h.right (u,a) (v,b))
      constructor
      · rintro (g|g|g|g)
        · exact (el _ _ (.inl (nr u)) g).elim
        · exact g
        · exact (nr u g.1).elim
        · exact (nr v g.1).elim
      · exact fun g => .inr (.inl g)

/-! ## The criterion -/

instance (s : Sat) : Countable s.Ax := by
  induction s with
  | ax => exact inferInstanceAs (Countable Unit)
  | or _ _ ih => exact ih
  | and _ l r i j | mix l r i j => exact inferInstanceAs (Countable (l.Ax ⊕ r.Ax))

/-- d3. -/
theorem d3 : Qd3 := by
  intro Γ d d' hd hd' m m'
  have sd := sane (anti_roots Γ) hd
  have sd' := sane (anti_roots Γ) hd'
  constructor
  · rintro ⟨e,l,g⟩
    obtain ⟨n,hn⟩ := exists_injective_nat (saturate d).Ax
    let lab : ℕ → Pos × Pos := fun k =>
      if h : ∃ i, n i = k then (saturate d).lits h.choose else ([],[])
    have a : Names lab (saturate d) n := by
      refine ⟨hn,fun i => ?_⟩
      have h : ∃ j, n j = n i := ⟨i,rfl⟩
      simp only [lab,dite_eq_left h]
      rw [hn h.choose_spec]
    have b : Names lab (saturate d') (n ∘ e.symm) := by
      refine ⟨hn.comp e.symm.injective,fun i => ?_⟩
      have := l (e.symm i)
      rw [e.apply_symm_apply] at this
      rw [comp,a.2,this]
    refine ⟨lab,_,_,(named_iff m).mpr ⟨n,a,rfl⟩,(named_iff m').mpr ⟨_,b,rfl⟩,?_⟩
    have r : ((saturate d).tree n).leafSet = ((saturate d').tree (n ∘ e.symm)).leafSet := by
      rw [tree_leafSet,tree_leafSet,e.symm.surjective.range_comp]
    refine (Converse.rotEq_iff_rEdge (good hd m a) (good hd' m' b) r).mpr fun u v => ?_
    by_cases c : u.1 ∈ Set.range n ∧ v.1 ∈ Set.range n
    · obtain ⟨u,x⟩ := u
      obtain ⟨v,y⟩ := v
      obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩ := c
      have p := edge_iff m sd a (i,x) (j,y)
      have q := edge_iff m' sd' b (e i,x) (e j,y)
      simp only [comp,e.symm_apply_apply] at q
      exact p.trans ((g _ _).trans q.symm)
    · constructor <;> intro h <;> have := rEdge_mem h
      · rw [tree_leafSet] at this; exact (c this).elim
      · rw [← r,tree_leafSet] at this; exact (c this).elim
  · rintro ⟨lab,t,t',h,h',r⟩
    obtain ⟨n,a,rfl⟩ := (named_iff m).mp h
    obtain ⟨n',b,rfl⟩ := (named_iff m').mp h'
    obtain ⟨-,c,-⟩ := Converse.RotEq.invariants r
    have g := (Converse.rotEq_iff_rEdge (good hd m a) (good hd' m' b) c).mp r
    rw [tree_leafSet,tree_leafSet] at c
    let k : Set.range n ≃ Set.range n' :=
      ⟨fun u => ⟨u.1,c ▸ u.2⟩,fun u => ⟨u.1,c.symm ▸ u.2⟩,fun _ => rfl,fun _ => rfl⟩
    let e : (saturate d).Ax ≃ (saturate d').Ax :=
      (Equiv.ofInjective n a.1).trans (k.trans (Equiv.ofInjective n' b.1).symm)
    have he (i) : n' (e i) = n i := by
      have := Equiv.apply_ofInjective_symm b.1 (k (Equiv.ofInjective n a.1 i))
      exact this
    refine ⟨e,fun i => ?_,fun u v => ?_⟩
    · rw [← b.2,he,a.2]
    · rw [← edge_iff m sd a,← edge_iff m' sd' b,g]
      simp only [he]

end PWS.LKStar.G12.G3p
