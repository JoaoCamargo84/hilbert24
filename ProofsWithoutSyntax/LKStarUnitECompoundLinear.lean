import ProofsWithoutSyntax.LKStarUnitECompoundFreeRun

/-! G7e. A cut with two linear ports copies nothing.

Count the copies of each node of an expansion tree, at every path. This
includes the copies of a tensor, which cannot be read from its leaves.
A slot is linear when no node occurs twice. If both ports are linear then
no residual slot gains a node, for cuts of arbitrary rank. The bound is
used to list the exact classes of a tree with a constant cut. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Compound

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val NetAt)
open Cell

/-! ## Counting nodes -/

section
variable {ι κ : Type}

/-- The number of copies of the node at a path. -/
def tally : (A : Formula) → Tree ι A → Path → ℕ
  | .lit ..,t => fun π => match π with
    | [] => Multiset.card t.terms
    | _ => 0
  | .top,t => fun π => match π with
    | [] => Multiset.card t.terms
    | _ => 0
  | .bot,t => nomatch t
  | .conj A B,t => fun π => match π with
    | [] => Multiset.card t.terms
    | false :: π => (t.terms.map fun w => tally A w.1 π).sum
    | true :: π => (t.terms.map fun w => tally B w.2 π).sum
  | .disj A _,.left a => fun π => match π with
    | false :: π => tally A a π
    | _ => 0
  | .disj _ B,.right b => fun π => match π with
    | true :: π => tally B b π
    | _ => 0
  | .disj A B,.both a b => fun π => match π with
    | [] => 0
    | false :: π => tally A a π
    | true :: π => tally B b π

def Cell.tally : Cell ι → Path → ℕ
  | gap _ => fun _ => 0
  | hit v => Compound.tally v.1 v.2

@[simp] lemma tally_gap (A : Formula) (π : Path) : (gap (ι:=ι) A).tally π = 0 := rfl

lemma tally_tree (f : ι → κ) (A : Formula) (t : Tree ι A) (π : Path) :
    Compound.tally A (Tree.rename f A t) π = Compound.tally A t π := by
  induction A generalizing π with
  | lit => cases π <;> simp [Compound.tally,Tree.rename,Expansion.map]
  | top => cases π <;> simp [Compound.tally,Tree.rename,Expansion.map]
  | bot => exact Empty.elim t
  | conj A B i j =>
    rcases π with _|⟨_|_,π⟩ <;>
      simp [Compound.tally,Tree.rename,Expansion.map,Multiset.map_map,i,j]
  | disj A B i j =>
    cases t <;> rcases π with _|⟨_|_,π⟩ <;> simp [Compound.tally,Tree.rename,i,j]

@[simp] lemma tally_rename (f : ι → κ) (x : Cell ι) (π : Path) :
    (x.rename f).tally π = x.tally π := by
  cases x with
  | gap => rfl
  | hit v => exact tally_tree f _ _ _

lemma tally_glue (A : Formula) (s t : Tree ι A) (π : Path) :
    Compound.tally A (Atomic.glue A s t) π = Compound.tally A s π + Compound.tally A t π := by
  induction A generalizing π with
  | lit => cases π <;> simp [Compound.tally,Atomic.glue,Expansion.plus]
  | top => cases π <;> simp [Compound.tally,Atomic.glue,Expansion.plus]
  | bot => exact Empty.elim s
  | conj A B =>
    rcases π with _|⟨_|_,π⟩ <;> simp [Compound.tally,Atomic.glue,Expansion.plus]
  | disj A B i j =>
    cases s <;> cases t <;> rcases π with _|⟨_|_,π⟩ <;>
      simp [Compound.tally,Atomic.glue,i,j]

lemma AddCell.tally {x y z : Cell ι} (h : AddCell x y z) (π : Path) :
    z.tally π = x.tally π + y.tally π := by
  cases h with
  | left => simp
  | right => simp
  | plus A s t => exact tally_glue A s t π

lemma tally_par (x y : Cell ι) (π : Path) : (par x y).tally π = match π with
    | [] => 0
    | false :: π => x.tally π
    | true :: π => y.tally π := by
  cases x <;> cases y <;> rcases π with _|⟨_|_,π⟩ <;> rfl

lemma tally_join (a b : Val ι) (π : Path) : (hit (Perm.andVal a b)).tally π = match π with
    | [] => 1
    | false :: π => (hit a).tally π
    | true :: π => (hit b).tally π := by
  rcases π with _|⟨_|_,π⟩ <;>
    simp [Cell.tally,Compound.tally,Perm.andVal,Expansion.one]

lemma tally_atom (a : ℕ) (b : Bool) (i : ι) (π : Path) :
    (hit (atom a b i)).tally π = if π = [] then 1 else 0 := by
  cases π <;> simp [Cell.tally,Compound.tally,atom,Expansion.one]

lemma tally_truth (i : ι) (π : Path) :
    (hit (truth i)).tally π = if π = [] then 1 else 0 := by
  cases π <;> simp [Cell.tally,Compound.tally,truth,Expansion.one]

/-- A tree over a literal or a constant has no node below the root. -/
lemma tally_lit {x : Cell ι} {a : ℕ} {b : Bool} (e : x.ty = lit a b) {π : Path} (n : π ≠ []) :
    x.tally π = 0 := by
  rcases x with A|⟨A,t⟩
  · rfl
  · change A = _ at e
    subst A
    cases π with
    | nil => exact (n rfl).elim
    | cons => rfl

lemma Slice.tally {K : Set ι} {x y : Cell ι} (s : Slice K x y) (π : Path) :
    y.tally π ≤ x.tally π := by
  induction s generalizing π with
  | gap => exact le_rfl
  | lit => split <;> simp
  | one => split <;> simp
  | par _ _ i j =>
    rw [tally_par,tally_par]
    rcases π with _|⟨_|_,π⟩ <;> [exact le_rfl; exact i π; exact j π]
  | tensor _ _ i j =>
    rw [tally_join,tally_join]
    rcases π with _|⟨_|_,π⟩ <;> [exact le_rfl; exact i π; exact j π]
  | drop => simp
  | plus a b _ _ i j => rw [a.tally,b.tally]; exact Nat.add_le_add (i π) (j π)

end

/-! ## Rows -/

variable {R : Cut} {A : Formula} {x y z u v : Slot} {l m d e f p q k r : Rows} {w t : Marks}

/-- Slot by slot, no node is copied. -/
abbrev Below (p l : Rows) : Prop := List.Forall₂ (fun a b : Slot => ∀ π, a.tally π ≤ b.tally π) p l

def Linear (x : Slot) : Prop := ∀ π, x.tally π ≤ 1
def Empty' (l : Rows) : Prop := ∀ x ∈ l, ∀ π, x.tally π = 0

lemma Below.refl (l : Rows) : Below l l := List.forall₂_same.mpr fun _ _ _ => le_rfl
lemma Below.trans (h : Below p q) (k : Below q r) : Below p r := by
  induction h generalizing r with
  | nil => exact k
  | cons a _ ih => cases k with
    | cons b k => exact .cons (fun π => (a π).trans (b π)) (ih k)
lemma Below.app (h : Below p l) (k : Below q m) : Below (p ++ q) (l ++ m) :=
  List.rel_append h k

lemma Below.split (h : Below (p ++ q) (l ++ m)) (e : ctx p = ctx l) : Below p l ∧ Below q m := by
  have n : p.length = l.length := by simpa [ctx] using congrArg List.length e
  induction p generalizing l with
  | nil =>
    cases l with
    | nil => exact ⟨.nil,h⟩
    | cons => cases n
  | cons x p ih =>
    cases l with
    | nil => cases n
    | cons y l =>
      cases h with
      | cons a h =>
        obtain ⟨b,c⟩ := ih h (List.cons.inj e).2 (Nat.succ.inj n)
        exact ⟨.cons a b,c⟩

lemma Below.empty (h : Below p l) (e : Empty' l) : Empty' p := by
  induction h with
  | nil => simp [Empty']
  | cons a _ ih =>
    obtain ⟨b,c⟩ := List.forall_mem_cons.mp e
    exact List.forall_mem_cons.mpr ⟨fun π => Nat.le_zero.mp (b π ▸ a π),ih c⟩

lemma empty_blanks (Δ : Seq) : Empty' (blanks Δ) := by
  intro x m
  obtain ⟨A,_,rfl⟩ := List.mem_map.mp m
  exact fun _ => rfl

lemma below_blanks (l : Rows) : Below (blanks (ctx l)) l := by
  induction l with
  | nil => exact .nil
  | cons x l ih => exact .cons (fun _ => Nat.zero_le _) ih

lemma tag_below (g : ℕ → ℕ) (l : Rows) : Below (tag g l) l := by
  induction l with
  | nil => exact .nil
  | cons x l ih => exact .cons (fun π => (tally_rename g x π).le) ih

lemma tag_empty {g : ℕ → ℕ} (h : Empty' l) : Empty' (tag g l) := (tag_below g l).empty h

lemma Fold.right_empty (h : Fold l m k) (e : Empty' m) : Below k l := by
  induction h with
  | nil => exact .nil
  | cons a _ ih =>
    obtain ⟨b,c⟩ := List.forall_mem_cons.mp e
    exact .cons (fun π => by rw [a.tally,b π]; exact le_rfl) (ih c)

lemma Fold.left_empty (h : Fold l m k) (e : Empty' l) : Below k m := by
  induction h with
  | nil => exact .nil
  | cons a _ ih =>
    obtain ⟨b,c⟩ := List.forall_mem_cons.mp e
    exact .cons (fun π => by rw [a.tally,b π,zero_add]) (ih c)

lemma Fold.empty (h : Fold l m k) (e : Empty' l) (g : Empty' m) : Empty' k :=
  (h.right_empty g).empty e

lemma Slices.below {K : Set ℕ} (h : Slices K l m) : Below m l := by
  induction h with
  | nil => exact .nil
  | cons a _ ih => exact .cons (fun π => a.tally π) ih

/-! ## The traversal -/

/-- No node of a residual slot is copied when both ports are linear. -/
def Modest (R : Cut) : Prop :=
  ∀ {x l y m p q}, R x l y m p q → y.ty = x.ty.dual → Linear x → Linear y →
    Below p l ∧ Below q m

/-- The nodes of all marked slots together. -/
def load : Marks → Path → ℕ
  | [] => fun _ => 0
  | (x,true) :: w => fun π => x.tally π + load w π
  | (_,false) :: w => load w

@[simp] lemma load_false : load ((x,false) :: w) = load w := rfl
@[simp] lemma load_true (π : Path) : load ((x,true) :: w) π = x.tally π + load w π := rfl
lemma load_app (π : Path) : load (w ++ t) π = load w π + load t π := by
  induction w with
  | nil => simp [load]
  | cons p w ih => rcases p with ⟨x,_|_⟩ <;> simp [ih,add_assoc]

lemma load_perm (h : w.Perm t) (π : Path) : load w π = load t π := by
  induction h with
  | nil => rfl
  | cons p _ ih => rcases p with ⟨x,_|_⟩ <;> simp [ih]
  | swap p q _ =>
    rcases p with ⟨x,_|_⟩ <;> rcases q with ⟨y,_|_⟩ <;> simp [load,add_left_comm]
  | trans _ _ i j => exact i.trans j

lemma ticket_below (a : List Ticket) (h : ∀ v ∈ a, Fits v) :
    Below (a.filterMap Prod.snd) (stay (a.map Prod.fst)) ↔
      ∀ v ∈ a, ∀ x ∈ v.2, ∀ π, x.tally π ≤ v.1.1.tally π := by
  induction a with
  | nil => simp [stay]
  | cons p a ih =>
    obtain ⟨g,h⟩ := List.forall_mem_cons.mp h
    specialize ih h
    rcases p with ⟨⟨x,b⟩,_|y⟩
    · change b = true at g
      subst b
      simpa using ih
    · obtain ⟨g,_⟩ := g
      change b = false at g
      subst b
      simp only [List.filterMap_cons,List.map_cons,stay_false,List.forall₂_cons,
        List.forall_mem_cons,Option.mem_some_iff,forall_eq',ih]

lemma Route.below (h : Route w t l m) (b : Below l (stay w)) : Below m (stay t) := by
  obtain ⟨a,c,p,g,rfl,rfl,rfl,rfl⟩ := h
  rw [ticket_below _ g] at b
  exact (ticket_below _ (fun v n => g v (p.mem_iff.mpr n))).mpr
    fun v n => b v (p.mem_iff.mpr n)

lemma Route.perm (h : Route w t l m) : w.Perm t := by
  obtain ⟨a,c,p,_,rfl,rfl,_,_⟩ := h
  exact p.map _

lemma Chain.below (s : Modest R) (o : Typed R) (h : Chain R x l y m u v d p q e)
    (a : u.ty = x.ty.dual) (b : v.ty = y.ty.dual) (hx : Linear x) (hy : Linear y)
    (hu : Linear u) (hv : Linear v) : Below p l ∧ Below q m ∧ Below e d := by
  obtain ⟨g,w,t,i,j,n⟩ := h
  obtain ⟨i₁,i₂⟩ := s i a hx hu
  obtain ⟨g₁,g₂⟩ := o i a
  cases i₂ with
  | cons c i₂ =>
    obtain ⟨j₁,j₂⟩ := s j ((List.cons.inj g₂).1.trans b) hy (fun π => (c π).trans (hv π))
    obtain ⟨j₃,j₄⟩ := j₂.split (n.trans g₁.symm)
    exact ⟨j₃.trans i₁,j₁,j₄.trans i₂⟩

lemma Orders.below (s : Modest R) (o : Typed R) (h : Orders R x l y m u v d p q e)
    (a : u.ty = x.ty.dual) (b : v.ty = y.ty.dual) (hx : Linear x) (hy : Linear y)
    (hu : Linear u) (hv : Linear v) : Below p l ∧ Below q m ∧ Below e d := by
  rcases h with h|h
  · exact h.below s o a b hx hy hu hv
  · obtain ⟨i,j,k⟩ := h.below s o b a hy hx hv hu
    exact ⟨j,i,k⟩

lemma Principal.below (s : Modest R) (o : Typed R) (h : Principal R x l d y m e z f p k)
    (a : z.ty = (conj x.ty y.ty).dual) (hx : Linear x) (hy : Linear y) (hz : Linear z)
    (hd : Empty' d) (he : Empty' e) : Below p (l ++ m) ∧ Below k f := by
  obtain ⟨u,v,g,q,b,c,t,n,j,i,r,o',rfl,F,G⟩ := h
  obtain ⟨hu,hv⟩ := Principal.duals j a
  subst z
  have lu : Linear u := fun π => by simpa [tally_par] using hz (false :: π)
  have lv : Linear v := fun π => by simpa [tally_par] using hz (true :: π)
  obtain ⟨i₁,i₂,i₃⟩ := i.below s o hu hv hx hy lu lv
  obtain ⟨p₁,p₂⟩ := i₁.split r
  obtain ⟨q₁,q₂⟩ := i₂.split o'
  exact ⟨p₁.app q₁,(G.left_empty (F.empty (p₂.empty hd) (q₂.empty he))).trans i₃⟩

lemma Spin.below (h : Spin x l y m z p) : (∀ π, z.tally π ≤ match π with
      | [] => 1
      | false :: π => x.tally π
      | true :: π => y.tally π) ∧ Below p (l ++ m) := by
  cases h with
  | join a b => exact ⟨fun π => (tally_join a b π).le,Below.refl _⟩
  | left A s => exact ⟨fun _ => Nat.zero_le _,(Below.refl _).app (Slices.below s)⟩
  | right B s => exact ⟨fun _ => Nat.zero_le _,(Slices.below s).app (Below.refl _)⟩

lemma Rejoin.below (h : Rejoin x l d y m e z p k) : (∀ π, z.tally π ≤ match π with
      | [] => 1
      | false :: π => x.tally π
      | true :: π => y.tally π) ∧ Below p (l ++ m) ∧
    (Empty' d → Below k e) ∧ (Empty' e → Below k d) := by
  obtain ⟨a,b,c,g,s,i,j,n,_,rfl,F⟩ := h
  obtain ⟨u,v⟩ := s.below
  obtain ⟨v₁,v₂⟩ := v.split (by simp [i,j])
  obtain ⟨a₁,a₂⟩ := v₁.split (by simp [i])
  obtain ⟨b₁,b₂⟩ := v₂.split (by simp [n])
  refine ⟨fun π => (u π).trans ?_,(a₁.trans (tag_below _ _)).app (b₁.trans (tag_below _ _)),?_,?_⟩
  · rcases π with _|⟨_|_,π⟩ <;> simp
  · intro h
    exact (F.left_empty (a₂.empty (tag_empty h))).trans (b₂.trans (tag_below _ _))
  · intro h
    exact (F.right_empty (b₂.empty (tag_empty h))).trans (a₂.trans (tag_below _ _))

/-- One fire at most is possible below a linear mark, so the receiving
context is used at most once and every other copy of it is blank. -/
theorem Sweep.linear (h : Sweep forest R A z f w p k) (s : Modest R) (o : Typed R)
    (ez : z.ty = A.dual) (hz : Linear z) (hw : ∀ π, load w π ≤ 1) :
    Below p (stay w) ∧ Below k f ∧ (load w [] = 0 → Empty' k) := by
  induction h with
  | one | ax => exact ⟨Below.refl _,below_blanks _,fun _ => empty_blanks _⟩
  | plugL i a | plugR i a =>
    subst A
    refine ⟨.cons (fun π => ?_) .nil,Below.refl _,fun h => ?_⟩
    · by_cases n : π = []
      · subst n
        exact (hz []).trans (by change 1 ≤ (hit (atom _ _ _)).tally []; rw [tally_atom]; simp)
      · rw [tally_lit ez n]; exact Nat.zero_le _
    · change (hit (atom _ _ _)).tally [] + 0 = 0 at h
      rw [tally_atom] at h
      simp at h
  | perm r _ ih =>
    obtain ⟨a,b,c⟩ := ih (fun π => by rw [load_perm r.perm]; exact hw π)
    exact ⟨r.below a,b,fun h => c (by rw [load_perm r.perm]; exact h)⟩
  | gap B _ ih =>
    obtain ⟨a,b,c⟩ := ih hw
    exact ⟨.cons (fun _ => le_rfl) a,b,c⟩
  | par _ ih =>
    obtain ⟨a,b,c⟩ := ih hw
    cases a with
    | cons i a => cases a with
      | cons j a =>
        refine ⟨.cons (fun π => ?_) a,b,c⟩
        change (Compound.par _ _).tally π ≤ (Compound.par _ _).tally π
        rw [tally_par,tally_par]
        rcases π with _|⟨_|_,π⟩ <;> [exact le_rfl; exact i π; exact j π]
  | sum u v _ ih =>
    change AddCell _ _ _ at u
    change AddCell _ _ _ at v
    obtain ⟨a,b,c⟩ := ih hw
    cases a with
    | cons i a => cases a with
      | cons j a =>
        exact ⟨.cons (fun π => by rw [u.tally,v.tally]; exact Nat.add_le_add (i π) (j π)) a,b,c⟩
  | @split x y v w l d u _ ih =>
    change AddCell _ _ _ at u
    have g (π) : load ((x,true) :: (y,true) :: w) π = load ((v,true) :: w) π := by
      rw [load_true,load_true,load_true,u.tally π,add_assoc]
    obtain ⟨a,b,c⟩ := ih (fun π => by rw [g]; exact hw π)
    exact ⟨a,b,fun h => c (by rw [g]; exact h)⟩
  | @mix w t l m d e p k _ _ g i j =>
    obtain ⟨rfl,F⟩ := g
    have n (π) := hw π
    simp only [load_app] at n
    obtain ⟨a,b,c⟩ := i (fun π => (Nat.le_add_right _ _).trans (n π))
    obtain ⟨a',b',c'⟩ := j (fun π => (Nat.le_add_left _ _).trans (n π))
    refine ⟨by rw [stay_app]; exact (tag_below _ _ |>.trans a).app (tag_below _ _ |>.trans a'),?_,?_⟩
    · have := n []
      by_cases h : load w [] = 0
      · exact (F.left_empty (tag_empty (c h))).trans ((tag_below _ _).trans b')
      · exact (F.right_empty (tag_empty (c' (by omega)))).trans ((tag_below _ _).trans b)
    · intro h
      rw [load_app] at h
      exact F.empty (tag_empty (c (by omega))) (tag_empty (c' (by omega)))
  | @tensor b c x y u w t l m d e p k _ _ g i j =>
    obtain ⟨g₁,g₂,g₃,g₄⟩ := Rejoin.below g
    have n (π) := hw π
    simp only [load_false,load_app] at n
    obtain ⟨a₁,a₂,a₃⟩ := i (fun π => (Nat.le_add_right _ _).trans (n π))
    obtain ⟨b₁,b₂,b₃⟩ := j (fun π => (Nat.le_add_left _ _).trans (n π))
    simp only [load_false] at a₃ b₃
    cases a₁ with
    | cons a₀ a₁ => cases b₁ with
      | cons b₀ b₁ =>
        have rest : Below p (stay (w ++ t)) := by
          rw [stay_app]
          exact g₂.trans (Below.app a₁ b₁)
        refine ⟨.cons (fun π => (g₁ π).trans ?_) rest,?_,?_⟩
        · change _ ≤ (hit (Perm.andVal b c)).tally π
          rw [tally_join]
          rcases π with _|⟨_|_,π⟩ <;> [exact le_rfl; exact a₀ π; exact b₀ π]
        · have := n []
          by_cases h : load w [] = 0
          · exact (g₃ (a₃ h)).trans b₂
          · exact (g₄ (b₃ (by omega))).trans a₂
        · intro h
          rw [load_false,load_app] at h
          exact (g₃ (a₃ (by omega))).empty (b₃ (by omega))
  | @fire b c x y w t l m d e p k q hb hc g i j =>
    have n (π) := hw π
    simp only [load_true,load_app] at n
    have join (π) : (forest.join b c).tally π = _ := tally_join b c π
    simp only [join] at n
    obtain ⟨a₁,a₂,a₃⟩ := i (fun π => by have := n π; rw [load_false]; omega)
    obtain ⟨b₁,b₂,b₃⟩ := j (fun π => by have := n π; rw [load_false]; omega)
    have r := n []
    simp only at r
    have hx := (hb.typed o ez).1
    have hy := (hc.typed o ez).1
    simp only [stay_false,ctx_cons,List.cons.injEq] at hx hy
    cases a₁ with
    | cons a₀ a₁ => cases b₁ with
      | cons b₀ b₁ =>
        have a₀ (π) : x.tally π ≤ (hit b).tally π := a₀ π
        have b₀ (π) : y.tally π ≤ (hit c).tally π := b₀ π
        have lx : Linear x := fun π => by
          have := n (false :: π); have := a₀ π; simp only at *; omega
        have ly : Linear y := fun π => by
          have := n (true :: π); have := b₀ π; simp only at *; omega
        obtain ⟨u,v⟩ := Principal.below s o g
          (by rw [hx.1,hy.1]; exact ez.trans (congrArg dual q.symm)) lx ly hz
          (a₃ (by rw [load_false]; omega)) (b₃ (by rw [load_false]; omega))
        have rest : Below p (stay (w ++ t)) := by
          rw [stay_app]
          exact Below.trans u (Below.app a₁ b₁)
        refine ⟨rest,v,fun h => ?_⟩
        rw [load_true,join] at h
        simp at h

lemma load_quiet (l : Rows) (π : Path) : load (quiet l) π = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih => exact ih

lemma Receive.below (s : Modest R) (o : Typed R) : Modest (Receive forest R) := by
  intro x l y m p q h e hx hy
  obtain ⟨a,b,_⟩ := h.2.linear s o e hy (fun π => by
    rw [load_true,load_quiet]; exact hx π)
  rw [stay_true,quiet_stay] at a
  exact ⟨a,b⟩

/-- Linear ports of any rank. No hypothesis on the graphs is needed. -/
theorem run_below (n : ℕ) : Modest (run forest n) := by
  induction n with
  | zero => exact fun h _ => h.elim
  | succ n ih =>
    intro x l y m p q h e hx hy
    cases h with
    | erase g =>
      cases g with
      | left => exact ⟨Below.refl _,below_blanks _⟩
      | right => exact ⟨below_blanks _,Below.refl _⟩
    | left _ _ g => exact Receive.below ih (run_typed n) g e hx hy
    | right _ _ g =>
      obtain ⟨a,b⟩ := Receive.below ih (run_typed n) g (turn e) hy hx
      exact ⟨b,a⟩

theorem linear_calculation (h : Calculate forest x l y m p q) (e : y.ty = x.ty.dual)
    (hx : Linear x) (hy : Linear y) : Below p l ∧ Below q m := run_below _ h e hx hy

end PWS.LKStar.Units.Structural.Compound
