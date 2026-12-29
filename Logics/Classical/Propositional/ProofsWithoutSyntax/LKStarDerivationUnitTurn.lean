import ProofsWithoutSyntax.LKStarDerivationUnitRecover

/-! # Conversions between bracketings, with units

Two adjacent cuts can be exchanged. The inner cut has a conclusion, and
the port of the outer cut in it belongs to one of the two premises of the
inner cut. This owner decides which of the two typed rules applies. Each
rule keeps the leaves, and it keeps both ports of every cut at the same
address of the same leaf.

If the addresses of different leaves are apart, the four rules connect
any two terms with the same leaves and the same cuts. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Derivation

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open PWS.LKStar.Units.Structural.Compound
open PWS.LKStar.Units.Structural.Gentzen
open PWS.LKStar.Gentzen (Shuffle)
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)
open PWS.LKStar.Units.Structural.Gentzen.Schedule (pending package Book)

variable {E : Type} {Γ Γ' Γ₁ Γ₂ Δ Ω Ξ : ASeq} {i j i' j' : Addr} {A B : Formula} {e d : E}
  {x x' y y' z : Term E Γ}

/-! ## The four rules -/

/-- One exchange of two adjacent cuts e and d. The frame of the new inner
cut e says which leaf term owns its port. -/
inductive Turn {E : Type} : {Γ : ASeq} → Term E Γ → Term E Γ → Prop
  /-- The left port of e belongs to the left premise of d. -/
  | first {Γ₁ Γ₂ Γ Δ Ω Ξ : ASeq} {i j i' j' : Addr} {A B : Formula} {e d : E}
      {g : Frame Γ₁ Γ₂ Γ i' j' B} {o₁ : Perm.Incomp Γ} {f : Frame Γ Δ Ω i j A}
      {o : Perm.Incomp Ω} {x : Term E Γ₁} {y : Term E Γ₂} {z : Term E Δ}
      (f' : Frame Γ₁ Δ Ξ i j A) (o₂ : Perm.Incomp Ξ) (g' : Frame Ξ Γ₂ Ω i' j' B) :
      Turn (.cut e f o (.cut d g o₁ x y) z) (.cut d g' o (.cut e f' o₂ x z) y)
  /-- The left port of e belongs to the right premise of d. -/
  | second {Γ₁ Γ₂ Γ Δ Ω Ξ : ASeq} {i j i' j' : Addr} {A B : Formula} {e d : E}
      {g : Frame Γ₁ Γ₂ Γ i' j' B} {o₁ : Perm.Incomp Γ} {f : Frame Γ Δ Ω i j A}
      {o : Perm.Incomp Ω} {x : Term E Γ₁} {y : Term E Γ₂} {z : Term E Δ}
      (f' : Frame Γ₂ Δ Ξ i j A) (o₂ : Perm.Incomp Ξ) (g' : Frame Γ₁ Ξ Ω i' j' B) :
      Turn (.cut e f o (.cut d g o₁ x y) z) (.cut d g' o x (.cut e f' o₂ y z))
  /-- The right port of e belongs to the left premise of d. -/
  | third {Γ₁ Γ₂ Γ Δ Ω Ξ : ASeq} {i j i' j' : Addr} {A B : Formula} {e d : E}
      {g : Frame Γ₁ Γ₂ Δ i' j' B} {o₁ : Perm.Incomp Δ} {f : Frame Γ Δ Ω i j A}
      {o : Perm.Incomp Ω} {x : Term E Γ} {y : Term E Γ₁} {z : Term E Γ₂}
      (f' : Frame Γ Γ₁ Ξ i j A) (o₂ : Perm.Incomp Ξ) (g' : Frame Ξ Γ₂ Ω i' j' B) :
      Turn (.cut e f o x (.cut d g o₁ y z)) (.cut d g' o (.cut e f' o₂ x y) z)
  /-- The right port of e belongs to the right premise of d. -/
  | fourth {Γ₁ Γ₂ Γ Δ Ω Ξ : ASeq} {i j i' j' : Addr} {A B : Formula} {e d : E}
      {g : Frame Γ₁ Γ₂ Δ i' j' B} {o₁ : Perm.Incomp Δ} {f : Frame Γ Δ Ω i j A}
      {o : Perm.Incomp Ω} {x : Term E Γ} {y : Term E Γ₁} {z : Term E Γ₂}
      (f' : Frame Γ Γ₂ Ξ i j A) (o₂ : Perm.Incomp Ξ) (g' : Frame Γ₁ Ξ Ω i' j' B) :
      Turn (.cut e f o x (.cut d g o₁ y z)) (.cut d g' o y (.cut e f' o₂ x z))
  | left {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula} (e : E) (f : Frame Γ Δ Ω i j A)
      (o : Perm.Incomp Ω) {x x' : Term E Γ} (y : Term E Δ) :
      Turn x x' → Turn (.cut e f o x y) (.cut e f o x' y)
  | right {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula} (e : E) (f : Frame Γ Δ Ω i j A)
      (o : Perm.Incomp Ω) (x : Term E Γ) {y y' : Term E Δ} :
      Turn y y' → Turn (.cut e f o x y) (.cut e f o x y')

abbrev Turns {E : Type} {Γ : ASeq} (x y : Term E Γ) := Relation.ReflTransGen Turn x y

/-- Every conversion can be undone by a conversion. -/
theorem Turn.symm {x y : Term E Γ} (h : Turn x y) : Turn y x := by
  induction h with
  | @first _ _ _ _ _ _ _ _ _ _ _ _ _ _ g o₁ f _ _ _ _ => exact .first g o₁ f
  | @second _ _ _ _ _ _ _ _ _ _ _ _ _ _ g o₁ f _ _ _ _ => exact .third g o₁ f
  | @third _ _ _ _ _ _ _ _ _ _ _ _ _ _ g o₁ f _ _ _ _ => exact .second g o₁ f
  | @fourth _ _ _ _ _ _ _ _ _ _ _ _ _ _ g o₁ f _ _ _ _ => exact .fourth g o₁ f
  | left e f o y _ i => exact .left e f o y i
  | right e f o x _ i => exact .right e f o x i

lemma Turns.symm {x y : Term E Γ} (h : Turns x y) : Turns y x := by
  induction h with
  | refl => exact .refl
  | tail _ k i => exact .head k.symm i

lemma Turns.left {x x' : Term E Γ} (h : Turns x x') (e : E) (f : Frame Γ Δ Ω i j A)
    (o : Perm.Incomp Ω) (y : Term E Δ) : Turns (.cut e f o x y) (.cut e f o x' y) := by
  induction h with
  | refl => exact .refl
  | tail _ k i => exact i.tail (.left e f o y k)

lemma Turns.right {y y' : Term E Δ} (h : Turns y y') (e : E) (f : Frame Γ Δ Ω i j A)
    (o : Perm.Incomp Ω) (x : Term E Γ) : Turns (.cut e f o x y) (.cut e f o x y') := by
  induction h with
  | refl => exact .refl
  | tail _ k i => exact i.tail (.right e f o x k)

/-! ## What a conversion keeps -/

/-- A cut with the addresses of its two ports. -/
structure Joint (E : Type) where
  name : E
  first : Addr
  second : Addr
  formula : Formula

def joints {E : Type} : {Γ : ASeq} → Term E Γ → List (Joint E)
  | _,.leaf _ => []
  | _,.body .. => []
  | _,.cut (i:=i) (j:=j) (A:=A) e _ _ x y => ⟨e,i,j,A⟩ :: (joints x ++ joints y)

/-- The leaves with their sequents. -/
def leaves {E : Type} : {Γ : ASeq} → Term E Γ → List Book
  | _,.leaf p => [package p]
  | _,.body .. => []
  | _,.cut _ _ _ x y => leaves x ++ leaves y

lemma joints_names (x : Term E Γ) : (joints x).map Joint.name = pending x := by
  induction x with
  | leaf => rfl
  | body => rfl
  | cut e f o x y i j => simp only [joints,pending,List.map_cons,List.map_append,i,j]

theorem Turn.leaves {x y : Term E Γ} (h : Turn x y) : (leaves x).Perm (leaves y) := by
  induction h with
  | first | second | third | fourth =>
    simp only [Derivation.leaves,List.perm_iff_count,List.count_append]
    intro b; omega
  | left _ _ _ _ _ i => exact i.append_right _
  | right _ _ _ _ _ i => exact i.append_left _

/-- Every cut keeps its name, its formula and the addresses of its ports. -/
theorem Turn.joints {x y : Term E Γ} (h : Turn x y) : (joints x).Perm (joints y) := by
  induction h with
  | first | second | third | fourth =>
    simp only [Derivation.joints,List.perm_iff_count,List.count_append,List.count_cons]
    intro b; omega
  | left _ _ _ _ _ i => exact (i.append_right _).cons _
  | right _ _ _ _ _ i => exact (i.append_left _).cons _

theorem Turn.pending {x y : Term E Γ} (h : Turn x y) : (pending x).Perm (pending y) := by
  rw [← joints_names,← joints_names]
  exact h.joints.map _

lemma Turns.leaves {x y : Term E Γ} (h : Turns x y) :
    (Derivation.leaves x).Perm (Derivation.leaves y) := by
  induction h with
  | refl => exact .refl _
  | tail _ k i => exact i.trans k.leaves

lemma Turns.joints {x y : Term E Γ} (h : Turns x y) :
    (Derivation.joints x).Perm (Derivation.joints y) := by
  induction h with
  | refl => exact .refl _
  | tail _ k i => exact i.trans k.joints

/-! ## Terms with leaves apart -/

/-- All addresses of the leaves. -/
def dom {E : Type} : {Γ : ASeq} → Term E Γ → Set Addr
  | Γ,.leaf _ => {z | Γ z ≠ none}
  | Γ,.body .. => {z | Γ z ≠ none}
  | _,.cut _ _ _ x y => dom x ∪ dom y

def Away (S T : Set Addr) : Prop := ∀ u ∈ S, ∀ v ∈ T, ¬ u <:+ v ∧ ¬ v <:+ u

/-- Cut-free leaves, and no address of a leaf extends one of another. -/
def Clear {E : Type} : {Γ : ASeq} → Term E Γ → Prop
  | _,.leaf _ => True
  | _,.body .. => False
  | _,.cut _ _ _ x y => Clear x ∧ Clear y ∧ Away (dom x) (dom y)

lemma Clear.bare {x : Term E Γ} (h : Clear x) : Bare x := by
  induction x with
  | leaf => trivial
  | body => exact h
  | cut e f o x y i j => exact ⟨i h.1,j h.2.1⟩

lemma Away.symm {S T : Set Addr} (h : Away S T) : Away T S := fun u a v b => (h v b u a).symm

lemma Away.disjoint {S T : Set Addr} (h : Away S T) {u : Addr} (a : u ∈ S) (b : u ∈ T) : False :=
  (h u a u b).1 (List.suffix_refl u)

lemma dom_live (x : Term E Γ) {u : Addr} (h : Γ u ≠ none) : u ∈ dom x := by
  induction x with
  | leaf => exact h
  | body => exact h
  | cut e f o x y i j =>
    rcases f.cover h with ⟨_,k⟩|⟨_,k⟩
    · exact .inl (i k)
    · exact .inr (j k)

/-- The conclusion of a cut, if the premises have no common address. -/
def meld (Γ Δ : ASeq) (i j : Addr) : ASeq := fun u =>
  if u = i ∨ u = j then none else (Γ u).or (Δ u)

lemma meld_frame (d : ∀ u, Γ u ≠ none → Δ u ≠ none → False) (a : Γ i = some A)
    (b : Δ j = some A.dual) : Frame Γ Δ (meld Γ Δ i j) i j A := by
  have ne : ∀ {u}, Γ u ≠ none → u ≠ j := by rintro u h rfl; exact d u h (by rw [b]; simp)
  have ne' : ∀ {u}, Δ u ≠ none → u ≠ i := by rintro u h rfl; exact d u (by rw [a]; simp) h
  refine ⟨a,b,fun {u} h k => ?_,fun {u} h k => ?_,fun {u} _ h _ k => d u h k,fun {u} h => ?_⟩
  · rw [meld,ite_eq_right (not_or.mpr ⟨h,ne k⟩)]
    obtain ⟨_,q⟩ := Option.ne_none_iff_exists'.mp k
    rw [q]; rfl
  · have q : Γ u = none := by by_contra q; exact d u q k
    rw [meld,ite_eq_right (not_or.mpr ⟨ne' k,h⟩),q]; rfl
  · by_cases c : u = i ∨ u = j
    · rw [meld,ite_eq_left c] at h; exact absurd rfl h
    · rw [meld,ite_eq_right c] at h
      obtain ⟨c,c'⟩ := not_or.mp c
      by_cases q : Γ u = none
      · rw [q] at h; exact .inr ⟨c',h⟩
      · exact .inl ⟨c,q⟩

lemma frame_eq (f : Frame Γ Δ Ω i j A) (d : ∀ u, Γ u ≠ none → Δ u ≠ none → False) :
    Ω = meld Γ Δ i j := by
  have g := meld_frame d f.first f.second
  funext u
  by_cases h : Ω u = none
  · rw [h]
    by_contra k
    rcases g.cover (Ne.symm k) with ⟨a,b⟩|⟨a,b⟩
    · exact b ((f.left a b).symm.trans h)
    · exact b ((f.right a b).symm.trans h)
  · rcases f.cover h with ⟨a,b⟩|⟨a,b⟩
    · rw [f.left a b,g.left a b]
    · rw [f.right a b,g.right a b]

lemma meld_inc (h : Perm.Incomp Γ) (k : Perm.Incomp Δ)
    (d : ∀ u, Γ u ≠ none → ∀ v, Δ v ≠ none → ¬ u <:+ v ∧ ¬ v <:+ u) :
    Perm.Incomp (meld Γ Δ i j) := by
  have live {u : Addr} (m : meld Γ Δ i j u ≠ none) : Γ u ≠ none ∨ Δ u ≠ none := by
    by_cases c : u = i ∨ u = j
    · rw [meld,ite_eq_left c] at m; exact absurd rfl m
    · rw [meld,ite_eq_right c] at m
      by_cases q : Γ u = none
      · rw [q] at m; exact .inr m
      · exact .inl q
  intro u v a b s
  rcases live a with a|a <;> rcases live b with b|b
  · exact h u v a b s
  · exact absurd s (d u a v b).1
  · exact absurd s (d v b u a).2
  · exact k u v a b s

/-- The port of the outer cut f belongs to the left premise of the inner
cut g. Then the inner cut can be made after the outer one. -/
lemma regroup (d : ∀ u, Γ₁ u ≠ none → Γ₂ u ≠ none → False)
    (d₁ : ∀ u, Γ₁ u ≠ none → Δ u ≠ none → False) (d₂ : ∀ u, Γ₂ u ≠ none → Δ u ≠ none → False)
    (g : Frame Γ₁ Γ₂ Γ i' j' B) (f : Frame Γ Δ Ω i j A) (h : Frame Γ₁ Δ Ξ i j A) (n : i ≠ i') :
    Frame Ξ Γ₂ Ω i' j' B := by
  have a : Γ₁ i ≠ none := by rw [h.first]; simp
  have a' : Γ₁ i' ≠ none := by rw [g.first]; simp
  have b : Γ₂ j' ≠ none := by rw [g.second]; simp
  have c : Δ j ≠ none := by rw [h.second]; simp
  have ne {u v : Addr} {S T : ASeq} (k : ∀ u, S u ≠ none → T u ≠ none → False) (p : S u ≠ none)
      (q : T v ≠ none) : u ≠ v := by rintro rfl; exact k _ p q
  refine ⟨?_,g.second,fun {u} p q => ?_,fun {u} p q => ?_,fun {u} _ q _ q' => ?_,fun {u} p => ?_⟩
  · rw [h.left (Ne.symm n) a',g.first]
  · rcases h.cover q with ⟨r,s⟩|⟨r,s⟩
    · have w := g.left p s
      rw [f.left r (by rw [w]; exact s),w,h.left r s]
    · rw [f.right r s,h.right r s]
  · have w := g.right p q
    rw [f.left (ne d a q).symm (by rw [w]; exact q),w]
  · rcases h.cover q with ⟨_,s⟩|⟨_,s⟩
    · exact d u s q'
    · exact d₂ u q' s
  · rcases f.cover p with ⟨r,s⟩|⟨r,s⟩
    · rcases g.cover s with ⟨r',s'⟩|⟨r',s'⟩
      · exact .inl ⟨r',by rw [h.left r s']; exact s'⟩
      · exact .inr ⟨r',s'⟩
    · exact .inl ⟨(ne d₁ a' s).symm,by rw [h.right r s]; exact s⟩

/-! ## Bring a cut to the root -/

def Rooted (e : E) (x : Term E Ω) : Prop :=
  ∃ (Γ Δ : ASeq) (i j : Addr) (A : Formula) (f : Frame Γ Δ Ω i j A) (o : Perm.Incomp Ω)
    (y : Term E Γ) (z : Term E Δ), x = .cut e f o y z

lemma Away.live {x : Term E Γ} {y : Term E Δ} (h : Away (dom x) (dom y)) (u : Addr)
    (a : Γ u ≠ none) (b : Δ u ≠ none) : False := h.disjoint (dom_live x a) (dom_live y b)

lemma Away.meld {x : Term E Γ} {y : Term E Δ} (h : Away (dom x) (dom y)) :
    Perm.Incomp (meld Γ Δ i j) :=
  meld_inc x.boundary y.boundary fun _ a _ b => h _ (dom_live x a) _ (dom_live y b)

lemma away_union {S T U : Set Addr} : Away (S ∪ T) U ↔ Away S U ∧ Away T U :=
  ⟨fun h => ⟨fun u a => h u (.inl a),fun u a => h u (.inr a)⟩,
    fun h u a => a.elim (h.1 u) (h.2 u)⟩

lemma away_union' {S T U : Set Addr} : Away U (S ∪ T) ↔ Away U S ∧ Away U T :=
  ⟨fun h => ⟨fun u a v b => h u a v (.inl b),fun u a v b => h u a v (.inr b)⟩,
    fun h u a v b => b.elim (h.1 u a v) (h.2 u a v)⟩

/-- One of the first two rules applies, by the owner of the left port. -/
lemma turn_left {x : Term E Γ₁} {y : Term E Γ₂} {z : Term E Δ} {f : Frame Γ Δ Ω i j A}
    {o : Perm.Incomp Ω} {g : Frame Γ₁ Γ₂ Γ i' j' B} {o₁ : Perm.Incomp Γ}
    (c : Clear (.cut e f o (.cut d g o₁ x y) z)) :
    ∃ t, Turn (.cut e f o (.cut d g o₁ x y) z) t ∧ Rooted d t := by
  obtain ⟨⟨_,_,c₁⟩,_,c₂⟩ := c
  obtain ⟨c₂,c₃⟩ := away_union.mp c₂
  have l : Γ i ≠ none := by rw [f.first]; simp
  rcases g.cover l with ⟨n,k⟩|⟨n,k⟩
  · have h := meld_frame (i:=i) (j:=j) c₂.live ((g.left n k).symm.trans f.first) f.second
    exact ⟨_,.first h c₂.meld (regroup c₁.live c₂.live c₃.live g f h n),
      _,_,_,_,_,_,_,_,_,rfl⟩
  · have h := meld_frame (i:=i) (j:=j) c₃.live ((g.right n k).symm.trans f.first) f.second
    have w := (regroup c₁.symm.live c₃.live c₂.live g.swap f h n).swap
    rw [dual_dual] at w
    exact ⟨_,.second h c₃.meld w,_,_,_,_,_,_,_,_,_,rfl⟩

/-- One of the last two rules applies, by the owner of the right port. -/
lemma turn_right {x : Term E Γ} {y : Term E Γ₁} {z : Term E Γ₂} {f : Frame Γ Δ Ω i j A}
    {o : Perm.Incomp Ω} {g : Frame Γ₁ Γ₂ Δ i' j' B} {o₁ : Perm.Incomp Δ}
    (c : Clear (.cut e f o x (.cut d g o₁ y z))) :
    ∃ t, Turn (.cut e f o x (.cut d g o₁ y z)) t ∧ Rooted d t := by
  obtain ⟨_,⟨_,_,c₁⟩,c₂⟩ := c
  obtain ⟨c₂,c₃⟩ := away_union'.mp c₂
  have l : Δ j ≠ none := by rw [f.second]; simp
  rcases g.cover l with ⟨n,k⟩|⟨n,k⟩
  · have h := meld_frame (i:=i) (j:=j) c₂.live f.first ((g.left n k).symm.trans f.second)
    exact ⟨_,.third h c₂.meld (regroup c₁.live c₂.symm.live c₃.symm.live g f.swap h.swap n),
      _,_,_,_,_,_,_,_,_,rfl⟩
  · have h := meld_frame (i:=i) (j:=j) c₃.live f.first ((g.right n k).symm.trans f.second)
    have w := (regroup c₁.symm.live c₃.symm.live c₂.symm.live g.swap f.swap h.swap n).swap
    rw [dual_dual] at w
    exact ⟨_,.fourth h c₃.meld w,_,_,_,_,_,_,_,_,_,rfl⟩

theorem Turn.dom {x y : Term E Γ} (h : Turn x y) : dom x = dom y := by
  induction h with
  | first | second | third | fourth =>
    ext u; simp only [Derivation.dom,Set.mem_union]; tauto
  | left _ _ _ _ _ i => simp only [Derivation.dom,i]
  | right _ _ _ _ _ i => simp only [Derivation.dom,i]

theorem Turn.clear {x y : Term E Γ} (h : Turn x y) (c : Clear x) : Clear y := by
  induction h with
  | first =>
    obtain ⟨⟨a,b,p⟩,k,q⟩ := c
    obtain ⟨q,r⟩ := away_union.mp q
    exact ⟨⟨a,k,q⟩,b,away_union.mpr ⟨p,r.symm⟩⟩
  | second =>
    obtain ⟨⟨a,b,p⟩,k,q⟩ := c
    obtain ⟨q,r⟩ := away_union.mp q
    exact ⟨a,⟨b,k,r⟩,away_union'.mpr ⟨p,q⟩⟩
  | third =>
    obtain ⟨a,⟨b,k,p⟩,q⟩ := c
    obtain ⟨q,r⟩ := away_union'.mp q
    exact ⟨⟨a,b,q⟩,k,away_union.mpr ⟨r,p⟩⟩
  | fourth =>
    obtain ⟨a,⟨b,k,p⟩,q⟩ := c
    obtain ⟨q,r⟩ := away_union'.mp q
    exact ⟨b,⟨a,k,r⟩,away_union'.mpr ⟨q.symm,p⟩⟩
  | left _ _ _ _ k i => obtain ⟨a,b,p⟩ := c; exact ⟨i a,b,k.dom ▸ p⟩
  | right _ _ _ _ k i => obtain ⟨a,b,p⟩ := c; exact ⟨a,i b,k.dom ▸ p⟩

lemma Turns.clear {x y : Term E Γ} (h : Turns x y) (c : Clear x) : Clear y := by
  induction h with
  | refl => exact c
  | tail _ k i => exact k.clear i

/-- Every cut can be made the last one. -/
theorem to_root {x : Term E Γ} (c : Clear x) (m : e ∈ pending x) :
    ∃ y, Turns x y ∧ Rooted e y := by
  induction x with
  | leaf => cases m
  | body => cases m
  | cut d f o x y ih jh =>
    rcases List.mem_cons.mp m with m|m
    · exact ⟨_,.refl,m ▸ ⟨_,_,_,_,_,f,o,x,y,rfl⟩⟩
    rcases List.mem_append.mp m with m|m
    · obtain ⟨_,t,_,_,_,_,_,g,o₁,u,v,rfl⟩ := ih c.1 m
      have t := t.left d f o y
      obtain ⟨z,k,r⟩ := turn_left (t.clear c)
      exact ⟨z,t.tail k,r⟩
    · obtain ⟨_,t,_,_,_,_,_,g,o₁,u,v,rfl⟩ := jh c.2.1 m
      have t := t.right d f o x
      obtain ⟨z,k,r⟩ := turn_right (t.clear c)
      exact ⟨z,t.tail k,r⟩

end PWS.LKStar.Units.Structural.Derivation
