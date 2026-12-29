import ProofsWithoutSyntax.LKStarUnitEProgram

/-! G7e. Dropping later duplicates changes no step of a strategy.

A duplicate is a singleton with an earlier twin. If only duplicates are
dropped, the first stored vertex over every root stays the same. So copies
are opened in the same order, and the same premises are linked. A strategy
whose choices do not depend on the duplicates then makes the same run on
both inputs, and the results differ again only by duplicates. -/

namespace PWS.LKStar.Units.Structural.Program

open PWS.LKStar (Path)
open PWS.LKStar.Units (Formula)

/-! ## Lists without some later duplicates -/

/-- l' is l without some elements. Each of them is related to an earlier
element which is kept. The kept elements before l are in s. -/
inductive Thins {α : Type} (T : α → α → Prop) : List α → List α → List α → Prop
  | nil (s : List α) : Thins T s [] []
  | keep {s l l' : List α} (x : α) : Thins T (x :: s) l l' → Thins T s (x :: l) (x :: l')
  | drop {s l l' : List α} {x y : α} : y ∈ s → T y x → Thins T s l l' → Thins T s (x :: l) l'

section
variable {α β : Type} {T T' : α → α → Prop} {S : β → β → Prop} {s t l l' m m' : List α}
  {p : α → Bool}

lemma Thins.refl (T : α → α → Prop) (s l : List α) : Thins T s l l := by
  induction l generalizing s with
  | nil => exact .nil _
  | cons x l ih => exact .keep x (ih _)

lemma Thins.mono (h : Thins T s l l') (i : s ⊆ t) (k : ∀ x y, T y x → T' y x) :
    Thins T' t l l' := by
  induction h generalizing t with
  | nil => exact .nil _
  | keep x _ ih => exact .keep x (ih (List.cons_subset_cons x i))
  | drop a b _ ih => exact .drop (i a) (k _ _ b) (ih i)

lemma Thins.append (h : Thins T s l l') (k : Thins T s m m') : Thins T s (l ++ m) (l' ++ m') := by
  induction h with
  | nil => exact k
  | keep x _ ih => exact .keep x (ih (k.mono (List.subset_cons_self ..) fun _ _ => id))
  | drop a b _ ih => exact .drop a b (ih k)

lemma Thins.flatMap {γ : Type} {f f' : γ → List α} (h : ∀ c, Thins T [] (f c) (f' c)) (k : List γ) :
    Thins T [] (k.flatMap f) (k.flatMap f') := by
  induction k with
  | nil => exact .nil _
  | cons c k ih => exact (h c).append ih

lemma Thins.map {f : α → β} (h : Thins T s l l') (i : ∀ x y, T y x → S (f y) (f x)) :
    Thins S (s.map f) (l.map f) (l'.map f) := by
  induction h with
  | nil => exact .nil _
  | keep x _ ih => exact .keep _ ih
  | drop a b _ ih => exact .drop (List.mem_map_of_mem a) (i _ _ b) ih

lemma Thins.filter (h : Thins T s l l') (i : ∀ x y, T y x → p y = p x) :
    Thins T (s.filter p) (l.filter p) (l'.filter p) := by
  induction h with
  | nil => exact .nil _
  | keep x _ ih =>
    by_cases e : p x = true
    · rw [List.filter_cons_of_pos e] at ih
      rw [List.filter_cons_of_pos e,List.filter_cons_of_pos e]
      exact .keep x ih
    · rw [List.filter_cons_of_neg e] at ih
      rwa [List.filter_cons_of_neg e,List.filter_cons_of_neg e]
  | @drop _ _ _ x y a b _ ih =>
    by_cases e : p x = true
    · rw [List.filter_cons_of_pos e]
      exact .drop (List.mem_filter.mpr ⟨a,(i _ _ b).trans e⟩) b ih
    · rwa [List.filter_cons_of_neg e]

lemma Thins.any (h : Thins T s l l') (i : ∀ x y, T y x → p y = p x) :
    (s.any p || l.any p) = (s.any p || l'.any p) := by
  induction h with
  | nil => rfl
  | @keep s l l' x _ ih =>
    simp only [List.any_cons] at ih ⊢
    cases e : p x <;> simp_all
  | @drop s l l' x y a b _ ih =>
    rw [List.any_cons]
    cases e : p x
    · simpa using ih
    · have : s.any p = true := List.any_eq_true.mpr ⟨y,a,(i _ _ b).trans e⟩
      simp [this]

/-- A test which does not separate twins has the same answer on both lists. -/
lemma Thins.any_eq (h : Thins T [] l l') (i : ∀ x y, T y x → p y = p x) : l'.any p = l.any p := by
  simpa using (h.any i).symm

lemma Thins.all_eq (h : Thins T [] l l') (i : ∀ x y, T y x → p y = p x) : l'.all p = l.all p := by
  rw [List.all_eq_not_any_not,List.all_eq_not_any_not,h.any_eq fun x y k => congrArg _ (i x y k)]

/-- Elements which have no twin all remain. -/
lemma Thins.filter_eq (h : Thins T s l l') (i : ∀ x y, T y x → p x = false) :
    l'.filter p = l.filter p := by
  induction h with
  | nil => rfl
  | keep x _ ih => rw [List.filter_cons,List.filter_cons,ih]
  | drop _ b _ ih => rw [List.filter_cons_of_neg (by simp [i _ _ b]),ih]

lemma Thins.filterMap_eq {f : α → Option β} (h : Thins T s l l') (i : ∀ x y, T y x → f x = none) :
    l'.filterMap f = l.filterMap f := by
  induction h with
  | nil => rfl
  | keep x _ ih => rw [List.filterMap_cons,List.filterMap_cons,ih]
  | drop _ b _ ih => rw [List.filterMap_cons_none (i _ _ b),ih]

/-- The first element with a property is never dropped. -/
lemma Thins.find_eq (h : Thins T s l l') (i : ∀ x y, T y x → p y = p x)
    (k : ∀ x ∈ s, p x = false) : l'.find? p = l.find? p := by
  induction h with
  | nil => rfl
  | keep x _ ih =>
    cases e : p x
    · rw [List.find?_cons_of_neg (by simp [e]),List.find?_cons_of_neg (by simp [e])]
      exact ih (List.forall_mem_cons.mpr ⟨e,k⟩)
    · rw [List.find?_cons_of_pos e,List.find?_cons_of_pos e]
  | drop a b _ ih =>
    rw [ih k,List.find?_cons_of_neg (by simp [← i _ _ b,k _ a])]

end

/-! ## Stored proofs without some later duplicates -/

/-- Two singletons at one place with the same neighbours. -/
def Sheet.Twin (g : Sheet) (u v : Name) : Prop :=
  g.mate u = none ∧ g.mate v = none ∧ g.site u = g.site v ∧
    (∀ w, g.adj u w = g.adj v w) ∧ ∀ w, g.adj w u = g.adj w v

/-- g' is g without some vertices. Each of them has an earlier twin which is
kept, and the others stay in the same order. -/
def Drops (g g' : Sheet) : Prop := ∃ vs, Thins g.Twin [] g.vs vs ∧ g' = { g with vs := vs }

namespace Drops
open Sheet
variable {g g' l l' r r' : Sheet} {z i j : ℕ} {A : Formula} {u : Name}

lemma refl (g : Sheet) : Drops g g := ⟨g.vs,.refl _ _ _,rfl⟩

lemma of_thins {h h' : Sheet} (k : Thins h.Twin [] h.vs h'.vs) (a : h'.seq = h.seq)
    (b : h'.site = h.site) (c : h'.mate = h.mate) (d : h'.adj = h.adj) : Drops h h' := by
  obtain ⟨_,_,_,_,_⟩ := h
  obtain ⟨_,vs,_,_,_⟩ := h'
  cases a; cases b; cases c; cases d
  exact ⟨vs,k,rfl⟩

lemma seq (h : Drops g g') : g'.seq = g.seq := by obtain ⟨_,_,rfl⟩ := h; rfl
lemma site (h : Drops g g') : g'.site = g.site := by obtain ⟨_,_,rfl⟩ := h; rfl
lemma mate (h : Drops g g') : g'.mate = g.mate := by obtain ⟨_,_,rfl⟩ := h; rfl
lemma adj (h : Drops g g') : g'.adj = g.adj := by obtain ⟨_,_,rfl⟩ := h; rfl
lemma root (h : Drops g g') : g'.root = g.root := by obtain ⟨_,_,rfl⟩ := h; rfl
lemma vs (h : Drops g g') : Thins g.Twin [] g.vs g'.vs := by obtain ⟨_,k,rfl⟩ := h; exact k

lemma any (h : Drops g g') {p : Name → Bool} (i : ∀ x y, g.Twin y x → p y = p x) :
    g'.vs.any p = g.vs.any p := h.vs.any_eq i

lemma all (h : Drops g g') {p : Name → Bool} (i : ∀ x y, g.Twin y x → p y = p x) :
    g'.vs.all p = g.vs.all p := h.vs.all_eq i

end Drops

namespace Sheet
variable {g : Sheet} {x y : Name} {A : Formula} {u v : Name}

lemma Twin.root (h : g.Twin y x) : g.root y = g.root x := congrArg Prod.fst h.2.2.1

end Sheet

namespace Drops
open Sheet
variable {g g' l l' r r' : Sheet} {z i j : ℕ} {A : Formula} {u : Name}

lemma hit (h : Drops g g') : g'.hit = g.hit := by
  funext z
  unfold Sheet.hit
  rw [h.root]
  exact h.any fun x y k => by rw [k.root]

lemma wires (h : Drops g g') : g'.wires = g.wires := by
  funext z
  unfold Sheet.wires
  rw [h.root,h.mate]
  exact h.vs.filter_eq fun x y k => by simp [k.2.1]

lemma links (h : Drops g g') : g'.links = g.links := by
  unfold Sheet.links
  rw [h.root,h.mate]
  exact h.vs.filterMap_eq fun x y k => by simp [k.2.1]

lemma closed (h : Drops g g') : g'.closed = g.closed := by
  funext a
  unfold Sheet.closed
  rw [h.links]

lemma route (h : Drops g g') (s : List Formula) (d : ℕ → Place) :
    Drops (g.route s d) (g'.route s d) := by
  refine of_thins (h.vs.mono (List.Subset.refl _) ?_) rfl ?_ h.mate h.adj
  · rintro x y ⟨a,b,c,e,f⟩
    exact ⟨a,b,congrArg (Sheet.move d) c,e,f⟩
  · simp only [Sheet.route,h.site]

lemma openRoot (h : Drops g g') (z : ℕ) : Drops (g.openRoot z) (g'.openRoot z) := by
  refine of_thins (h.vs.mono (List.Subset.refl _) ?_) ?_ ?_ h.mate ?_
  · rintro x y ⟨a,b,c,e,f⟩
    refine ⟨a,b,congrArg (Sheet.openPlace z) c,fun w => ?_,fun w => ?_⟩
    · simp only [Sheet.openRoot,c,e]
    · simp only [Sheet.openRoot,c,f]
  · simp only [Sheet.openRoot,h.seq]
  · simp only [Sheet.openRoot,h.site]
  · simp only [Sheet.openRoot,h.site,h.adj]

lemma part (h : Drops g g') (rows : List ℕ) : Drops (g.part rows) (g'.part rows) := by
  refine of_thins ?_ ?_ ?_ h.mate h.adj
  · simp only [Sheet.part,h.root]
    refine (h.vs.filter fun x y k => by rw [k.root]).mono (List.Subset.refl _) ?_
    rintro x y ⟨a,b,c,e,f⟩
    exact ⟨a,b,by simp only [c],e,f⟩
  · simp only [Sheet.part,h.seq]
  · simp only [Sheet.part,h.site]

lemma beside (b : Bool) (h : Drops l l') (k : Drops r r') :
    Drops (l.beside b r) (l'.beside b r') := by
  have p : Thins (l.beside b r).Twin [] (l.vs.map (.side false)) (l'.vs.map (.side false)) := by
    refine h.vs.map (s := []) (f := Name.side false) ?_
    rintro x y ⟨a,c,d,e,f⟩
    refine ⟨by simp [Sheet.beside,a],by simp [Sheet.beside,c],d,fun w => ?_,fun w => ?_⟩ <;>
    rcases w with _|⟨_|_,w⟩|_|_ <;> simp [Sheet.beside,Sheet.root,d,e,f]
  have q : Thins (l.beside b r).Twin [] (r.vs.map (.side true)) (r'.vs.map (.side true)) := by
    refine k.vs.map (s := []) (f := Name.side true) ?_
    rintro x y ⟨a,c,d,e,f⟩
    refine ⟨by simp [Sheet.beside,a],by simp [Sheet.beside,c],by simp only [Sheet.beside,d],
      fun w => ?_,fun w => ?_⟩ <;>
    rcases w with _|⟨_|_,w⟩|_|_ <;> simp [Sheet.beside,Sheet.root,d,e,f]
  refine of_thins (p.append q) ?_ ?_ ?_ ?_
  · simp only [Sheet.beside,h.seq,k.seq]
  · simp only [Sheet.beside,h.seq,h.site,k.site]
  · simp only [Sheet.beside,h.mate,k.mate]
  · simp only [Sheet.beside,h.adj,k.adj,h.root,k.root]

/-! ### Copies -/

lemma together (h : Drops g g') : g'.together = g.together := by
  funext A u v
  unfold Sheet.together
  rw [h.mate,h.adj,h.any fun x y k => by rw [k.2.2.2.1,k.2.2.2.2]]

end Drops

namespace Sheet
variable {g : Sheet} {x y : Name}

lemma Twin.together (h : g.Twin y x) (A : Formula) (u : Name) :
    g.together A u y = g.together A u x := by
  obtain ⟨a,b,_,_,f⟩ := h
  unfold Sheet.together
  cases A with
  | lit =>
    cases e : g.mate u with
    | none => simp [a,b]
    | some w =>
      have hy : (y == u) = false := beq_eq_false_iff_ne.mpr fun k => by rw [k,e] at a; cases a
      have hx : (x == u) = false := beq_eq_false_iff_ne.mpr fun k => by rw [k,e] at b; cases b
      simp [hx,hy]
  | _ => simp only [f]

end Sheet

namespace Drops
open Sheet
variable {g g' l l' r r' : Sheet} {z i j : ℕ} {A : Formula} {u : Name}

lemma duplicate (h : Drops g g') (z : ℕ) (A : Formula) (u : Name) :
    Drops (g.duplicate z A (g.together A u)) (g'.duplicate z A (g'.together A u)) := by
  refine of_thins (h.vs.mono (List.Subset.refl _) ?_) ?_ ?_ h.mate h.adj
  · intro x y k
    refine ⟨k.1,k.2.1,?_,k.2.2.2.1,k.2.2.2.2⟩
    change Sheet.shift z (g.site y) _ = Sheet.shift z (g.site x) _
    rw [k.2.2.1,k.together]
  · simp only [Sheet.duplicate,h.seq]
  · simp only [Sheet.duplicate,h.site,h.together]

/-- The same root is opened in the same way. -/
abbrev Opened (a b : Bool × Sheet) : Prop := b.1 = a.1 ∧ Drops a.2 b.2

lemma separate (h : Drops g g') (z : ℕ) (A : Formula) :
    Option.Rel Opened (g.separate z A) (g'.separate z A) := by
  unfold Sheet.separate
  have e : (g'.vs.find? fun u => g'.root u == z) = g.vs.find? fun u => g.root u == z := by
    rw [h.root]
    exact h.vs.find_eq (fun x y k => by rw [k.root]) (by simp)
  have s (u : Name) : g'.single z A u = g.single z A u := by
    unfold Sheet.single
    rw [h.root,h.together]
    exact h.all fun x y k => by rw [k.root,k.together]
  rw [e]
  cases g.vs.find? fun u => g.root u == z with
  | none => exact .none
  | some u =>
    dsimp only
    rw [s]
    cases g.single z A u
    · exact .some ⟨rfl,h.duplicate z A u⟩
    · exact .none

lemma openAt (h : Drops g g') (z : ℕ) : Option.Rel Opened (g.openAt z) (g'.openAt z) := by
  unfold Sheet.openAt
  rw [h.seq]
  cases g.seq[z]? with
  | none => exact .none
  | some A =>
    cases A with
    | lit a b => exact h.separate z _
    | top => exact .none
    | bot => exact .none
    | conj A B => exact h.separate z _
    | disj A B => exact .some ⟨rfl,h.openRoot z⟩

end Drops

/-! ## Options -/

section
variable {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop}

lemma rel_map {a : Option α} {b : Option β} {f : α → γ} {g : β → δ} (h : Option.Rel R a b)
    (k : ∀ x y, R x y → S (f x) (g y)) : Option.Rel S (a.map f) (b.map g) := by
  cases h with
  | none => exact .none
  | some h => exact .some (k _ _ h)

lemma rel_bind {a : Option α} {b : Option β} {f : α → Option γ} {g : β → Option δ}
    (h : Option.Rel R a b) (k : ∀ x y, R x y → Option.Rel S (f x) (g y)) :
    Option.Rel S (a.bind f) (b.bind g) := by
  cases h with
  | none => exact .none
  | some h => exact k _ _ h

lemma rel_find {f : ℕ → Option α} {g : ℕ → Option β} (h : ∀ z, Option.Rel R (f z) (g z))
    (l : List ℕ) : Option.Rel R (l.findSome? f) (l.findSome? g) := by
  induction l with
  | nil => exact .none
  | cons z l ih =>
    rw [List.findSome?_cons,List.findSome?_cons]
    have k := h z
    generalize f z = a at k
    generalize g z = b at k
    cases k with
    | none => exact ih
    | some k => exact .some k

end

namespace Drops
open Sheet
variable {g g' l l' r r' : Sheet} {z i j : ℕ} {A : Formula} {u : Name}

lemma opening (h : Drops g g') :
    Option.Rel (fun a b => b.1 = a.1 ∧ Opened a.2 b.2) g.opening g'.opening := by
  unfold Sheet.opening
  rw [h.seq]
  exact rel_find (fun z => rel_map (h.openAt z) fun a b k => ⟨rfl,k⟩) _

/-! ### Skew lifts -/

lemma lost (h : Drops g g') : g'.lost = g.lost := by
  funext u
  unfold Sheet.lost
  rw [h.seq,h.root,h.site,h.adj]
  cases g.seq[g.root u]? with
  | none => rfl
  | some A =>
    refine congrArg (List.any (leaves A)) (funext fun z => congrArg _ ?_)
    exact h.all fun x y k => by rw [k.2.2.2.2,k.2.2.1]

lemma gone (h : Drops g g') : g'.gone = g.gone := by
  funext u
  unfold Sheet.gone
  rw [h.lost,h.mate]

end Drops

namespace Sheet
variable {g : Sheet} {x y : Name}

lemma Twin.lost (h : g.Twin y x) : g.lost y = g.lost x := by
  unfold Sheet.lost
  rw [h.root,h.2.2.1]
  simp only [h.2.2.2.1]

lemma Twin.gone (h : g.Twin y x) : g.gone y = g.gone x := by
  unfold Sheet.gone
  rw [h.lost,h.1,h.2.1]

end Sheet

namespace Drops
open Sheet
variable {g g' l l' r r' : Sheet} {z i j : ℕ} {A : Formula} {u : Name}

lemma settle (n : ℕ) (h : Drops g g') : Option.Rel Drops (settle n g) (settle n g') := by
  induction n generalizing g g' with
  | zero => exact .none
  | succ n ih =>
    unfold Sheet.settle
    rw [h.gone,h.any fun x y k => k.gone]
    cases g.vs.any g.gone
    · exact .some h
    · refine ih (of_thins ?_ h.seq h.site h.mate h.adj)
      exact (h.vs.filter fun x y k => by rw [k.gone]).mono (List.Subset.refl _) fun _ _ => id

/-! ### Cuts without a traversal -/

lemma plug (s : List Formula) (i : ℕ) (a : ℕ → ℕ) (j : ℕ) (b : ℕ → ℕ) (h : Drops l l')
    (k : Drops r r') : Drops (Sheet.plug s l i a r j b) (Sheet.plug s l' i a r' j b) := by
  have p : ∀ x y, l.Twin y x → (Sheet.plug s l i a r j b).Twin (.old y) (.old x) := by
    rintro x y ⟨a,c,d,e,f⟩
    refine ⟨by simp [Sheet.plug,a],by simp [Sheet.plug,c],by simp only [Sheet.plug,d],
      fun w => ?_,fun w => ?_⟩ <;>
    rcases w with _|_|w|⟨_,w⟩ <;> simp [Sheet.plug,e,f]
  have q (c : Name) : ∀ x y, r.Twin y x →
      (Sheet.plug s l i a r j b).Twin (.new c y) (.new c x) := by
    rintro x y t
    have q := t.root
    obtain ⟨a,c,d,e,f⟩ := t
    refine ⟨by simp [Sheet.plug,a],by simp [Sheet.plug,c],by simp only [Sheet.plug,q,d],
      fun w => ?_,fun w => ?_⟩ <;>
    rcases w with _|_|w|⟨_,w⟩ <;> simp [Sheet.plug,q,e,f]
  refine of_thins ?_ rfl ?_ ?_ ?_
  · have u : Thins (Sheet.plug s l i a r j b).Twin [] _ _ :=
      ((h.vs.filter (p := fun u => !(l.root u == i) && !(match l.mate u with
        | some v => l.root v == i
        | none => false)) fun x y t => by rw [t.root,t.1,t.2.1]).map (f := Name.old) p).append
      (Thins.flatMap (fun c => k.vs.map (s := []) (f := Name.new c) (q c)) (l.wires i))
    simp only [Sheet.plug,h.root,h.mate,h.wires]
    exact u
  · simp only [Sheet.plug,h.root,h.site,h.mate,k.root,k.site]
  · simp only [Sheet.plug,h.mate,k.mate]
  · simp only [Sheet.plug,h.mate,h.adj,k.root,k.adj]

lemma literalCut (c : Bool) (i j : ℕ) (h : Drops l l') (k : Drops r r') :
    Drops (Sheet.literalCut c l i r j) (Sheet.literalCut c l' i r' j) := by
  unfold Sheet.literalCut
  rw [h.hit,k.hit,h.seq,k.seq]
  generalize (if c then !l.hit i || r.hit j else r.hit j && !l.hit i) = q
  cases q
  · exact plug _ _ _ _ _ k h
  · exact plug _ _ _ _ _ h k

lemma erase (c : Bool) (i j : ℕ) (h : Drops l l') (k : Drops r r') :
    Drops (Sheet.erase c l i r j) (Sheet.erase c l' i r' j) := by
  unfold Sheet.erase
  rw [h.seq,k.seq]
  cases c
  · exact k.route _ _
  · exact h.route _ _

end Drops

/-! ## Runs in step -/

/-- The choices are the same when later duplicates are dropped. -/
structure Strategy.Blind (σ : Strategy) : Prop where
  copy {l l' r r' : Sheet} (h : Drops l l') (k : Drops r r') (i j : ℕ) :
    σ.copy l' i r' j = σ.copy l i r j
  step {p p' : Sheet} (h : Drops p p') (w : List ℕ) : σ.step p' w = σ.step p w
  reverse {p p' r r' : Sheet} (h : Drops p p') (k : Drops r r') (w : List ℕ) (j z : ℕ) :
    σ.reverse p' w r' j z = σ.reverse p w r j z

/-- The same job with some later duplicates dropped from the proofs. -/
inductive SameJob : Job → Job → Prop
  | cut {l l' r r' : Sheet} (i j : ℕ) : Drops l l' → Drops r r' →
      SameJob (.cut l i r j) (.cut l' i r' j)
  | sweep {p p' r r' : Sheet} (w : List ℕ) (j : ℕ) : Drops p p' → Drops r r' →
      SameJob (.sweep p w r j) (.sweep p' w r' j)

section
variable {σ : Strategy} {go go' : Job → Option Sheet} {l l' t t' p p' r r' : Sheet}

lemma Drops.goal (h : Drops r r') (s : List Formula) (w : List ℕ) (j : ℕ) :
    goal s w r' j = goal s w r j := by
  unfold Program.goal
  rw [h.seq]

lemma Drops.splits (h : Drops p p') (z : ℕ) (a : List ℕ) : splits p' z a = splits p z a := by
  unfold Program.splits
  rw [h.seq,h.hit,(h.openRoot z).closed]

lemma cutStep_drops (b : σ.Blind) (g : ∀ a a', SameJob a a' → Option.Rel Drops (go a) (go' a'))
    (h : Drops l l') (k : Drops r r') (i j : ℕ) :
    Option.Rel Drops (cutStep σ go l i r j) (cutStep σ go' l' i r' j) := by
  unfold cutStep
  rw [h.seq,k.seq,h.hit,k.hit,b.copy h k]
  have q {X Y : Option Sheet} (e : Option.Rel Drops X Y) : Option.Rel Drops
      (if !l.hit i || !r.hit j then
        some (l.erase (!l.hit i && (σ.copy l i r j || r.hit j)) i r j) else X)
      (if !l.hit i || !r.hit j then
        some (l'.erase (!l.hit i && (σ.copy l i r j || r.hit j)) i r' j) else Y) := by
    cases !l.hit i || !r.hit j
    · exact e
    · exact .some (Drops.erase _ i j h k)
  cases l.seq[i]? with
  | none => exact .none
  | some A =>
    cases A with
    | lit a s => exact .some (Drops.literalCut _ i j h k)
    | top => exact q .none
    | bot => exact q .none
    | conj A B => exact q (g _ _ (.sweep [i] j h k))
    | disj A B => exact q (rel_map (g _ _ (.cut j i k h)) fun x y e => e.route _ _)

lemma fire_drops (g : ∀ a a', SameJob a a' → Option.Rel Drops (go a) (go' a')) (s : List Formula)
    (K : List ℕ) (j i : ℕ) (U V : List ℕ) (h : Drops l l') (e : Drops t t') (k : Drops r r') :
    Option.Rel Drops (fire go s K r j i l U t V) (fire go' s K r' j i l' U t' V) := by
  unfold fire
  rw [h.seq,e.seq]
  exact rel_bind (g _ _ (.cut 0 i h (k.openRoot j))) fun x y m =>
    rel_map (g _ _ (.cut 0 _ e m)) fun x y e => e.route _ _

lemma splitStep_drops (b : σ.Blind) (n : ℕ)
    (g : ∀ a a', SameJob a a' → Option.Rel Drops (go a) (go' a')) (h : Drops p p') (k : Drops r r')
    (w : List ℕ) (j z : ℕ) (A B : List ℕ) :
    Option.Rel Drops (splitStep σ n go p w r j z A B) (splitStep σ n go' p' w r' j z A B) := by
  unfold splitStep
  rw [h.seq,k.goal,b.reverse h k]
  refine rel_bind (g _ _ (.sweep _ j ((h.openRoot z).part _) k)) fun l l' e => ?_
  refine rel_bind (g _ _ (.sweep _ j ((h.openRoot z).part _) k)) fun t t' f => ?_
  rw [e.seq]
  cases w.contains z
  · exact Drops.settle n ((Drops.beside true e f).route _ _)
  · cases σ.reverse p w r j z
    · exact fire_drops g _ _ _ _ _ _ e f k
    · exact fire_drops g _ _ _ _ _ _ f e k

lemma sweepStep_drops (b : σ.Blind) (n : ℕ)
    (g : ∀ a a', SameJob a a' → Option.Rel Drops (go a) (go' a')) (h : Drops p p') (k : Drops r r')
    (w : List ℕ) (j : ℕ) :
    Option.Rel Drops (sweepStep σ n go p w r j) (sweepStep σ n go' p' w r' j) := by
  unfold sweepStep
  rw [h.seq,k.seq,k.goal,b.step h]
  cases w.isEmpty
  swap
  · exact .some (h.route _ _)
  have o := h.opening
  generalize p.opening = a at o
  generalize p'.opening = a' at o
  cases o with
  | some o =>
    rename_i a a'
    obtain ⟨z,or,q⟩ := a
    obtain ⟨z',or',q'⟩ := a'
    obtain ⟨e,f,o⟩ := o
    dsimp only at e f o
    subst e f
    dsimp only
    rw [o.seq]
    exact rel_map (g _ _ (.sweep _ j o k)) fun x y e => e.route _ _
  | none =>
    cases σ.step p w with
    | none => exact .none
    | some c =>
      cases c with
      | tensor z a =>
        dsimp only
        rw [h.splits,(h.openRoot z).seq]
        cases splits p z a
        · exact .none
        · exact splitStep_drops b n g h k w j z _ _
      | mix a =>
        dsimp only
        rw [h.closed,h.root,h.any fun x y k => by rw [k.root],h.any fun x y k => by rw [k.root]]
        cases p.closed a && p.vs.any (fun u => a.contains (p.root u)) &&
            p.vs.any (fun u => !a.contains (p.root u))
        · exact .none
        · refine rel_bind (g _ _ (.sweep _ j (h.part _) k)) fun l l' e => ?_
          refine rel_map (g _ _ (.sweep _ j (h.part _) k)) fun t t' f => ?_
          rw [e.seq]
          exact (Drops.beside false e f).route _ _

/-- A strategy which does not look at duplicates makes the same run without
them. The results differ again only by later duplicates. -/
theorem run_drops (b : σ.Blind) (n : ℕ) (a a' : Job) (h : SameJob a a') :
    Option.Rel Drops (run σ n a) (run σ n a') := by
  induction n generalizing a a' with
  | zero => exact .none
  | succ n ih =>
    cases h with
    | cut i j h k => exact cutStep_drops b ih h k i j
    | sweep w j h k => exact sweepStep_drops b n ih h k w j

end

lemma Drops.first {p p' : Sheet} (h : Drops p p') : first p' = first p := by
  unfold Program.first
  rw [h.seq,h.hit]
  congr 1
  funext z
  rw [(h.openRoot z).links]

/-- The four strategies of the program do not look at duplicates. -/
theorem standard_blind (copy reverse : Bool) : (standard copy reverse).Blind :=
  ⟨fun _ _ _ _ => rfl,fun h _ => h.first,fun _ _ _ _ _ => rfl⟩

/-! ## The weak result -/

namespace Sheet

/-- Every edge joins stored vertices. This holds for every proof which the
program reads. -/
def Proper (g : Sheet) : Prop := ∀ u v, g.adj u v = true → u ∈ g.vs ∧ v ∈ g.vs

variable {g : Sheet} {u v w : Name}

/-- The Boolean test looks only at the stored vertices. -/
lemma twin_iff_stored : g.twin u v = true ↔ g.mate u = none ∧ g.mate v = none ∧
    g.site u = g.site v ∧ ∀ w ∈ g.vs, g.adj u w = g.adj v w ∧ g.adj w u = g.adj w v := by
  simp only [Sheet.twin,Bool.and_eq_true,Option.isNone_iff_eq_none,beq_iff_eq,List.all_eq_true,
    and_assoc]

lemma Twin.twin (h : g.Twin u v) : g.twin u v = true :=
  twin_iff_stored.mpr ⟨h.1,h.2.1,h.2.2.1,fun w _ => ⟨h.2.2.2.1 w,h.2.2.2.2 w⟩⟩

lemma twin_symm (h : g.twin u v = true) : g.twin v u = true := by
  obtain ⟨a,b,c,d⟩ := twin_iff_stored.mp h
  exact twin_iff_stored.mpr ⟨b,a,c.symm,fun w i => ⟨(d w i).1.symm,(d w i).2.symm⟩⟩

lemma twin_trans (h : g.twin u v = true) (k : g.twin v w = true) : g.twin u w = true := by
  obtain ⟨a,_,c,d⟩ := twin_iff_stored.mp h
  obtain ⟨_,b,e,f⟩ := twin_iff_stored.mp k
  exact twin_iff_stored.mpr ⟨a,b,c.trans e,fun w i =>
    ⟨(d w i).1.trans (f w i).1,(d w i).2.trans (f w i).2⟩⟩

lemma Proper.twin (h : g.Proper) (k : g.twin u v = true) : g.Twin u v := by
  obtain ⟨a,b,c,d⟩ := twin_iff_stored.mp k
  have none {x y : Name} (i : x ∉ g.vs ∨ y ∉ g.vs) : g.adj x y = false :=
    Bool.eq_false_iff.mpr fun e => i.elim (· (h _ _ e).1) (· (h _ _ e).2)
  refine ⟨a,b,c,fun w => ?_,fun w => ?_⟩ <;> by_cases i : w ∈ g.vs
  · exact (d w i).1
  · rw [none (.inr i),none (.inr i)]
  · exact (d w i).2
  · rw [none (.inl i),none (.inl i)]

end Sheet

lemma firsts_thins {t : Name → Name → Bool} {T : Name → Name → Prop} (s l : List Name)
    (i : ∀ y, y ∈ s ∨ y ∈ l → ∀ x ∈ l, t y x = true → T y x) : Thins T s l (firsts t s l) := by
  induction l generalizing s with
  | nil => exact .nil _
  | cons x l ih =>
    unfold firsts
    cases e : s.any fun v => t v x
    · refine .keep x (ih _ fun y a z b => i y ?_ z (List.mem_cons_of_mem _ b))
      exact a.elim (fun a => (List.mem_cons.mp a).elim (fun a => .inr (a ▸ List.mem_cons_self ..))
        .inl) fun a => .inr (List.mem_cons_of_mem _ a)
    · obtain ⟨y,a,b⟩ := List.any_eq_true.mp e
      exact .drop a (i y (.inl a) x (List.mem_cons_self ..) b) (ih s fun y a z b =>
        i y (a.imp_right (List.mem_cons_of_mem _)) z (List.mem_cons_of_mem _ b))

lemma Thins.firsts_eq {t : Name → Name → Bool} {T : Name → Name → Prop} {s s' l l' : List Name}
    (h : Thins T s l l') (i : ∀ x y, T y x → t y x = true)
    (k : ∀ x y z, t x y = true → t y z = true → t x z = true)
    (q : ∀ y ∈ s, ∀ x, t y x = true → ∃ z ∈ s', t z x = true) :
    firsts t s' l' = firsts t s' l := by
  induction h generalizing s' with
  | nil => rfl
  | @keep s l l' x _ ih =>
    unfold firsts
    cases e : s'.any fun v => t v x
    · refine congrArg (x :: ·) (ih fun y a w b => ?_)
      rcases List.mem_cons.mp a with rfl | a
      · exact ⟨y,List.mem_cons_self ..,b⟩
      · obtain ⟨z,c,d⟩ := q y a w b
        exact ⟨z,List.mem_cons_of_mem _ c,d⟩
    · obtain ⟨z,c,d⟩ := List.any_eq_true.mp e
      refine ih fun y a w b => ?_
      rcases List.mem_cons.mp a with rfl | a
      · exact ⟨z,c,k _ _ _ d b⟩
      · exact q y a w b
  | @drop s l l' x y a b _ ih =>
    rw [ih q]
    obtain ⟨z,c,d⟩ := q y a x (i _ _ b)
    conv_rhs => unfold firsts
    rw [ite_eq_left (List.any_eq_true.mpr ⟨z,c,d⟩)]

/-- The program drops later duplicates and nothing else, if the stored
neighbours tell the other vertices apart. -/
lemma Sheet.collapse_drops {g : Sheet}
    (h : ∀ u ∈ g.vs, ∀ v ∈ g.vs, g.twin u v = true → g.Twin u v) : Drops g g.collapse :=
  ⟨_,firsts_thins [] g.vs fun y a x b => h y (by simpa using a) x b,rfl⟩

theorem Sheet.Proper.collapse {g : Sheet} (h : g.Proper) : Drops g g.collapse :=
  Sheet.collapse_drops fun _ _ _ _ => h.twin

lemma Drops.twin {g g' : Sheet} (h : Drops g g') : g'.twin = g.twin := by
  funext u v
  unfold Sheet.twin
  rw [h.mate,h.site,h.adj,h.all fun x y k => by simp only [k.2.2.2.1,k.2.2.2.2]]

/-- Two proofs which differ by later duplicates have the same weak form,
with the same names in the same order. -/
theorem Drops.collapse {g g' : Sheet} (h : Drops g g') : g'.collapse = g.collapse := by
  have e : firsts g'.twin [] g'.vs = firsts g.twin [] g.vs := by
    rw [h.twin]
    exact h.vs.firsts_eq (fun _ _ k => k.twin) (fun _ _ _ => Sheet.twin_trans) (by simp)
  obtain ⟨vs,k,rfl⟩ := h
  exact congrArg (fun l => ({ g with vs := l } : Sheet)) e

section
variable {σ : Strategy} {X X' Y Y' : Sheet}

/-- Drop any later duplicates from the premises. A strategy which does not
look at them gives the same weak result, and it needs the same depth. -/
theorem weak_drops (b : σ.Blind) (h : Drops X X') (k : Drops Y Y') (n i j : ℕ) :
    (run σ n (.cut X' i Y' j)).map Sheet.collapse =
      (run σ n (.cut X i Y j)).map Sheet.collapse := by
  have e := run_drops b n _ _ (.cut i j h k)
  generalize run σ n (.cut X i Y j) = z at e ⊢
  generalize run σ n (.cut X' i Y' j) = z' at e ⊢
  cases e with
  | none => rfl
  | some e => exact congrArg some e.collapse

/-- The weak result is the same with and without the duplicates if the
program removes them, that is if the first stored one of each class stays. -/
theorem weak_collapse (b : σ.Blind) (h : X.Proper) (k : Y.Proper) (n i j : ℕ) :
    (run σ n (.cut X.collapse i Y.collapse j)).map Sheet.collapse =
      (run σ n (.cut X i Y j)).map Sheet.collapse :=
  weak_drops b h.collapse k.collapse n i j

/-- This holds for each of the four strategies of the program. -/
theorem standard_weak_collapse (copy reverse : Bool) (h : X.Proper) (k : Y.Proper) (n i j : ℕ) :
    (run (standard copy reverse) n (.cut X.collapse i Y.collapse j)).map Sheet.collapse =
      (run (standard copy reverse) n (.cut X i Y j)).map Sheet.collapse :=
  weak_collapse (standard_blind copy reverse) h k n i j

end

end PWS.LKStar.Units.Structural.Program
