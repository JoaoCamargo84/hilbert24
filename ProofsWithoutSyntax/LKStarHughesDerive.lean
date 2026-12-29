import ProofsWithoutSyntax.LKStarHughesSearch
import ProofsWithoutSyntax.LKStarHughesSingle

/-!
# Tables of derivations

`check` computes the conclusion of a derivation from axioms, ∧, ∨ and contraction, and
`table` its coded table. The Mix rule and the default rules are left out, so a checked
derivation is Mix-free.
-/

noncomputable section

namespace PWS.LKStar.Hughes.Eval

open PWS.LKStar.Formula Graph
open Perm (Addr ASeq PT)
open Image (Annals strongProof)

variable {ι κ μ : Type} {x a b z : Addr} {s t : Path}

/-! ## Drawings -/

/-- The links of U, named by e, have the places and edges of the drawing N. -/
structure Draws (N : Weak.Drawing ι) (U : Table κ) (e : κ → ι) : Prop where
  place : ∀ u z s, Weak.Record N u z s ↔ ∃ v : Token κ, (e v.1,v.2) = u ∧ U.loc v = (z,s)
  edge : ∀ u w, Weak.Edge N u w ↔ ∃ v v' : Token κ, (e v.1,v.2) = u ∧ (e v'.1,v'.2) = w ∧
    U.adj v v' = true

/-- Renumbering the links. -/
lemma Draws.same {N : Weak.Drawing ι} {U : Table κ} {V : Table μ} {e : κ → ι} (d : Draws N U e)
    (f : μ ≃ κ) (p : ∀ u v, V.adj u v = U.adj (f u.1,u.2) (f v.1,v.2))
    (q : ∀ u, V.loc u = U.loc (f u.1,u.2)) : Draws N V (e ∘ f) := by
  have back (v : Token κ) : (f (f.symm v.1),v.2) = v := Prod.ext (f.apply_symm_apply _) rfl
  refine ⟨fun u z s => (d.place u z s).trans ⟨?_,?_⟩,fun u w => (d.edge u w).trans ⟨?_,?_⟩⟩
  · rintro ⟨v,rfl,l⟩
    exact ⟨(f.symm v.1,v.2),congrArg (fun w : Token κ => (e w.1,w.2)) (back v),
      by rw [q,back]; exact l⟩
  · rintro ⟨v,rfl,l⟩
    exact ⟨(f v.1,v.2),rfl,(q v).symm.trans l⟩
  · rintro ⟨v,v',rfl,rfl,l⟩
    exact ⟨(f.symm v.1,v.2),(f.symm v'.1,v'.2),congrArg (fun w : Token κ => (e w.1,w.2)) (back v),
      congrArg (fun w : Token κ => (e w.1,w.2)) (back v'),by rw [p,back,back]; exact l⟩
  · rintro ⟨v,v',rfl,rfl,l⟩
    exact ⟨(f v.1,v.2),(f v'.1,v'.2),rfl,rfl,(p v v').symm.trans l⟩

/-- The leaves at a and b move to x, below s and t. -/
def gather (x a b : Addr) (s t : Path) (l : Loc) : Loc :=
  if l.1 = a then (x,s ++ l.2) else if l.1 = b then (x,t ++ l.2) else l

/-- A rule with one premise, which joins the roots a and b to the root x. -/
lemma Draws.unary {N N' : Weak.Drawing ι} {U : Table κ} {e : κ → ι} (d : Draws N U e)
    (ab : a ≠ b) (ax : a ≠ x) (bx : b ≠ x) (free : N x = none) {g k m : Graph ι}
    (ga : N a = some g) (gb : N b = some k) (at_ : N' x = some m) (na : N' a = none)
    (nb : N' b = none) (off : ∀ z, z ≠ x → z ≠ a → z ≠ b → N' z = N z)
    (vert : ∀ u q, (u,q) ∈ m.vertices ↔ (∃ r, s ++ r = q ∧ (u,r) ∈ g.vertices) ∨
      ∃ r, t ++ r = q ∧ (u,r) ∈ k.vertices)
    (link : ∀ u v, m.Linked u v ↔ g.Linked u v ∨ k.Linked u v) :
    Draws N' ⟨fun v => gather x a b s t (U.loc v),U.adj⟩ e := by
  have rec_a (u q) : (u,q) ∈ g.vertices ↔ Weak.Record N u a q :=
    ⟨fun h => ⟨g,ga,h⟩,fun ⟨_,h,m⟩ => Option.some.inj (ga.symm.trans h) ▸ m⟩
  have rec_b (u q) : (u,q) ∈ k.vertices ↔ Weak.Record N u b q :=
    ⟨fun h => ⟨k,gb,h⟩,fun ⟨_,h,m⟩ => Option.some.inj (gb.symm.trans h) ▸ m⟩
  have not_x (v : Token κ) : (U.loc v).1 ≠ x := by
    intro h
    obtain ⟨_,l,_⟩ := (d.place _ x (U.loc v).2).mpr ⟨v,rfl,Prod.ext h rfl⟩
    rw [free] at l; cases l
  constructor
  · intro u z q
    by_cases zx : z = x
    · subst zx
      have : Weak.Record N' u z q ↔ (u,q) ∈ m.vertices :=
        ⟨fun ⟨_,h,l⟩ => Option.some.inj (at_.symm.trans h) ▸ l,fun h => ⟨m,at_,h⟩⟩
      rw [this,vert]
      simp only [rec_a,rec_b,d.place]
      constructor
      · rintro (⟨r,rfl,v,e',l⟩|⟨r,rfl,v,e',l⟩)
        · exact ⟨v,e',by simp [gather,l]⟩
        · exact ⟨v,e',by simp [gather,l,ab.symm]⟩
      · rintro ⟨v,e',l⟩
        simp only [gather] at l
        split_ifs at l with h h'
        · exact .inl ⟨_,congrArg Prod.snd l,v,e',Prod.ext h rfl⟩
        · exact .inr ⟨_,congrArg Prod.snd l,v,e',Prod.ext h' rfl⟩
        · exact (not_x v (congrArg Prod.fst l)).elim
    · constructor
      · rintro ⟨g',h,l⟩
        have za : z ≠ a := fun e => by rw [e,na] at h; cases h
        have zb : z ≠ b := fun e => by rw [e,nb] at h; cases h
        rw [off z zx za zb] at h
        obtain ⟨v,e',l⟩ := (d.place u z q).mp ⟨g',h,l⟩
        exact ⟨v,e',by simp [gather,l,za,zb]⟩
      · rintro ⟨v,e',l⟩
        simp only [gather] at l
        split_ifs at l with h h'
        · exact (zx (congrArg Prod.fst l).symm).elim
        · exact (zx (congrArg Prod.fst l).symm).elim
        · obtain ⟨g',i,j⟩ := (d.place u z q).mpr ⟨v,e',l⟩
          have za : z ≠ a := fun e => h ((congrArg Prod.fst l).trans e)
          have zb : z ≠ b := fun e => h' ((congrArg Prod.fst l).trans e)
          exact ⟨g',(off z zx za zb).trans i,j⟩
  · intro u w
    refine Iff.trans ⟨?_,?_⟩ (d.edge u w)
    · rintro ⟨z,g',h,l⟩
      by_cases zx : z = x
      · subst zx
        obtain rfl := Option.some.inj (at_.symm.trans h)
        exact ((link u w).mp l).elim (fun l => ⟨a,g,ga,l⟩) fun l => ⟨b,k,gb,l⟩
      · have za : z ≠ a := fun e => by rw [e,na] at h; cases h
        have zb : z ≠ b := fun e => by rw [e,nb] at h; cases h
        exact ⟨z,g',(off z zx za zb).symm.trans h,l⟩
    · rintro ⟨z,g',h,l⟩
      by_cases zx : z = x
      · rw [zx,free] at h; cases h
      by_cases za : z = a
      · subst za
        obtain rfl := Option.some.inj (ga.symm.trans h)
        exact ⟨x,m,at_,(link u w).mpr (.inl l)⟩
      by_cases zb : z = b
      · subst zb
        obtain rfl := Option.some.inj (gb.symm.trans h)
        exact ⟨x,m,at_,(link u w).mpr (.inr l)⟩
      · exact ⟨z,g',(off z zx za zb).trans h,l⟩

/-- The rule for ∧ on the roots a and b. -/
lemma Draws.binary {N₁ N₂ N' : Weak.Drawing ι} {U : Table κ} {V : Table μ} {e : κ → ι}
    {f : μ → ι} (d : Draws N₁ U e) (d' : Draws N₂ V f) (ab : a ≠ b) (ax : a ≠ x) (bx : b ≠ x)
    (free : N₁ x = none) (free' : N₂ x = none) (apart : ∀ z, N₁ z = none ∨ N₂ z = none)
    {g k : Graph ι} (ga : N₁ a = some g) (gb : N₂ b = some k) (at_ : N' x = some (fork true g k))
    (na : N' a = none) (nb : N' b = none)
    (off : ∀ z, z ≠ x → z ≠ a → z ≠ b → N' z = (N₁ z).or (N₂ z)) :
    Draws N' (U.encode V a b x) (Sum.elim e f) := by
  have hb : N₁ b = none := (apart b).resolve_right (by rw [gb]; simp)
  have ha : N₂ a = none := (apart a).resolve_left (by rw [ga]; simp)
  have rec_a (u q) : (u,q) ∈ g.vertices ↔ Weak.Record N₁ u a q :=
    ⟨fun h => ⟨g,ga,h⟩,fun ⟨_,h,m⟩ => Option.some.inj (ga.symm.trans h) ▸ m⟩
  have rec_b (u q) : (u,q) ∈ k.vertices ↔ Weak.Record N₂ u b q :=
    ⟨fun h => ⟨k,gb,h⟩,fun ⟨_,h,m⟩ => Option.some.inj (gb.symm.trans h) ▸ m⟩
  have live₁ (v : Token κ) : N₁ (U.loc v).1 ≠ none := by
    obtain ⟨_,l,_⟩ := (d.place _ _ _).mpr ⟨v,rfl,rfl⟩
    rw [l]; simp
  have live₂ (v : Token μ) : N₂ (V.loc v).1 ≠ none := by
    obtain ⟨_,l,_⟩ := (d'.place _ _ _).mpr ⟨v,rfl,rfl⟩
    rw [l]; simp
  have left (z : Addr) (h : N₁ z ≠ none) : z ≠ x ∧ z ≠ b :=
    ⟨fun e => h (e ▸ free),fun e => h (e ▸ hb)⟩
  have right (z : Addr) (h : N₂ z ≠ none) : z ≠ x ∧ z ≠ a :=
    ⟨fun e => h (e ▸ free'),fun e => h (e ▸ ha)⟩
  have or₁ {z : Addr} {g' : Graph ι} (h : N₁ z = some g') : (N₁ z).or (N₂ z) = some g' := by
    rw [h]; rfl
  have or₂ {z : Addr} {g' : Graph ι} (h : N₂ z = some g') : (N₁ z).or (N₂ z) = some g' := by
    rw [(apart z).resolve_right (by rw [h]; simp),h]; rfl
  constructor
  · intro u z q
    constructor
    · rintro ⟨g',h,l⟩
      by_cases zx : z = x
      · subst zx
        obtain rfl := Option.some.inj (at_.symm.trans h)
        rcases Multiset.mem_add.mp l with l|l
        · obtain ⟨⟨u',r⟩,l',e'⟩ := Multiset.mem_map.mp l
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj e'
          obtain ⟨v,i,j⟩ := (d.place _ _ _).mp ((rec_a _ _).mp l')
          exact ⟨(.inl v.1,v.2),i,by simp [Table.encode,j]⟩
        · obtain ⟨⟨u',r⟩,l',e'⟩ := Multiset.mem_map.mp l
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj e'
          obtain ⟨v,i,j⟩ := (d'.place _ _ _).mp ((rec_b _ _).mp l')
          exact ⟨(.inr v.1,v.2),i,by simp [Table.encode,j]⟩
      · have za : z ≠ a := fun e => by rw [e,na] at h; cases h
        have zb : z ≠ b := fun e => by rw [e,nb] at h; cases h
        rw [off z zx za zb] at h
        rcases Option.or_eq_some_iff.mp h with h|⟨_,h⟩
        · obtain ⟨v,i,j⟩ := (d.place u z q).mp ⟨g',h,l⟩
          exact ⟨(.inl v.1,v.2),i,by simp [Table.encode,j,za]⟩
        · obtain ⟨v,i,j⟩ := (d'.place u z q).mp ⟨g',h,l⟩
          exact ⟨(.inr v.1,v.2),i,by simp [Table.encode,j,zb]⟩
    · rintro ⟨⟨v|v,c⟩,rfl,l⟩
      · change (if (U.loc (v,c)).1 = a then _ else _) = _ at l
        split_ifs at l with h
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj l
          refine ⟨_,at_,Multiset.mem_add.mpr (.inl (Multiset.mem_map.mpr ⟨_,(rec_a _ _).mpr
            ((d.place _ _ _).mpr ⟨(v,c),rfl,Prod.ext h rfl⟩),rfl⟩))⟩
        · obtain ⟨g',i,j⟩ := (d.place _ z q).mpr ⟨(v,c),rfl,l⟩
          have n := left z (by rw [i]; simp)
          exact ⟨g',(off z n.1 (fun e => h ((congrArg Prod.fst l).trans e)) n.2).trans (or₁ i),j⟩
      · change (if (V.loc (v,c)).1 = b then _ else _) = _ at l
        split_ifs at l with h
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj l
          refine ⟨_,at_,Multiset.mem_add.mpr (.inr (Multiset.mem_map.mpr ⟨_,(rec_b _ _).mpr
            ((d'.place _ _ _).mpr ⟨(v,c),rfl,Prod.ext h rfl⟩),rfl⟩))⟩
        · obtain ⟨g',i,j⟩ := (d'.place _ z q).mpr ⟨(v,c),rfl,l⟩
          have n := right z (by rw [i]; simp)
          exact ⟨g',(off z n.1 n.2 fun e => h ((congrArg Prod.fst l).trans e)).trans (or₂ i),j⟩
  · have sup_a (u) : u ∈ g.support ↔ ∃ v : Token κ, (e v.1,v.2) = u ∧ (U.loc v).1 = a := by
      rw [mem_support]
      constructor
      · rintro ⟨q,h⟩
        obtain ⟨v,i,j⟩ := (d.place _ _ _).mp ((rec_a _ _).mp h)
        exact ⟨v,i,congrArg Prod.fst j⟩
      · rintro ⟨v,i,j⟩
        exact ⟨_,(rec_a _ _).mpr ((d.place _ _ _).mpr ⟨v,i,Prod.ext j rfl⟩)⟩
    have sup_b (u) : u ∈ k.support ↔ ∃ v : Token μ, (f v.1,v.2) = u ∧ (V.loc v).1 = b := by
      rw [mem_support]
      constructor
      · rintro ⟨q,h⟩
        obtain ⟨v,i,j⟩ := (d'.place _ _ _).mp ((rec_b _ _).mp h)
        exact ⟨v,i,congrArg Prod.fst j⟩
      · rintro ⟨v,i,j⟩
        exact ⟨_,(rec_b _ _).mpr ((d'.place _ _ _).mpr ⟨v,i,Prod.ext j rfl⟩)⟩
    intro u w
    constructor
    · rintro ⟨z,g',h,l⟩
      have old₁ (h : N₁ z = some g') (l : g'.Linked u w) : ∃ v v' : Token (κ ⊕ μ),
          (Sum.elim e f v.1,v.2) = u ∧ (Sum.elim e f v'.1,v'.2) = w ∧
            (U.encode V a b x).adj v v' = true := by
        obtain ⟨v,v',i,j,m⟩ := (d.edge u w).mp ⟨z,g',h,l⟩
        exact ⟨(.inl v.1,v.2),(.inl v'.1,v'.2),i,j,m⟩
      have old₂ (h : N₂ z = some g') (l : g'.Linked u w) : ∃ v v' : Token (κ ⊕ μ),
          (Sum.elim e f v.1,v.2) = u ∧ (Sum.elim e f v'.1,v'.2) = w ∧
            (U.encode V a b x).adj v v' = true := by
        obtain ⟨v,v',i,j,m⟩ := (d'.edge u w).mp ⟨z,g',h,l⟩
        exact ⟨(.inr v.1,v.2),(.inr v'.1,v'.2),i,j,m⟩
      by_cases zx : z = x
      · subst zx
        obtain rfl := Option.some.inj (at_.symm.trans h)
        rcases linked_fork.mp l with l|l|⟨_,⟨l,m⟩|⟨l,m⟩⟩
        · obtain ⟨v,v',i,j,m⟩ := (d.edge u w).mp ⟨a,g,ga,l⟩
          exact ⟨(.inl v.1,v.2),(.inl v'.1,v'.2),i,j,m⟩
        · obtain ⟨v,v',i,j,m⟩ := (d'.edge u w).mp ⟨b,k,gb,l⟩
          exact ⟨(.inr v.1,v.2),(.inr v'.1,v'.2),i,j,m⟩
        · obtain ⟨v,i,j⟩ := (sup_a u).mp l
          obtain ⟨v',i',j'⟩ := (sup_b w).mp m
          exact ⟨(.inl v.1,v.2),(.inr v'.1,v'.2),i,i',decide_eq_true ⟨j,j'⟩⟩
        · obtain ⟨v,i,j⟩ := (sup_a w).mp l
          obtain ⟨v',i',j'⟩ := (sup_b u).mp m
          exact ⟨(.inr v'.1,v'.2),(.inl v.1,v.2),i',i,decide_eq_true ⟨j,j'⟩⟩
      · have za : z ≠ a := fun e => by rw [e,na] at h; cases h
        have zb : z ≠ b := fun e => by rw [e,nb] at h; cases h
        rw [off z zx za zb] at h
        rcases Option.or_eq_some_iff.mp h with h|⟨_,h⟩
        · exact old₁ h l
        · exact old₂ h l
    · have new₁ {u w} (h : Weak.Edge N₁ u w) : Weak.Edge N' u w := by
        obtain ⟨z,g',h,l⟩ := h
        by_cases za : z = a
        · subst za
          obtain rfl := Option.some.inj (ga.symm.trans h)
          exact ⟨x,_,at_,linked_fork.mpr (.inl l)⟩
        · have n := left z (by rw [h]; simp)
          exact ⟨z,g',(off z n.1 za n.2).trans (or₁ h),l⟩
      have new₂ {u w} (h : Weak.Edge N₂ u w) : Weak.Edge N' u w := by
        obtain ⟨z,g',h,l⟩ := h
        by_cases zb : z = b
        · subst zb
          obtain rfl := Option.some.inj (gb.symm.trans h)
          exact ⟨x,_,at_,linked_fork.mpr (.inr (.inl l))⟩
        · have n := right z (by rw [h]; simp)
          exact ⟨z,g',(off z n.1 n.2 zb).trans (or₂ h),l⟩
      rintro ⟨⟨v|v,c⟩,⟨v'|v',c'⟩,rfl,rfl,l⟩
      · exact new₁ ((d.edge _ _).mpr ⟨(v,c),(v',c'),rfl,rfl,l⟩)
      · obtain ⟨i,j⟩ := of_decide_eq_true l
        exact ⟨x,_,at_,linked_fork.mpr (.inr (.inr ⟨rfl,.inl ⟨(sup_a _).mpr ⟨(v,c),rfl,i⟩,
          (sup_b _).mpr ⟨(v',c'),rfl,j⟩⟩⟩))⟩
      · obtain ⟨i,j⟩ := of_decide_eq_true l
        exact ⟨x,_,at_,linked_fork.mpr (.inr (.inr ⟨rfl,.inr ⟨(sup_a _).mpr ⟨(v',c'),rfl,i⟩,
          (sup_b _).mpr ⟨(v,c),rfl,j⟩⟩⟩))⟩
      · exact new₂ ((d'.edge _ _).mpr ⟨(v,c),(v',c'),rfl,rfl,l⟩)

/-! ## Computed tables -/

/-- The codes of the two inputs of a contraction at c. -/
def two (c : ℕ) : ℕ := Nat.mul 4 (Nat.succ (Nat.mul 2 c))
def three (c : ℕ) : ℕ := Nat.mul 8 (Nat.succ (Nat.mul 2 c))

lemma dec_two (c : ℕ) : dec (two c) = 2 :: dec c := by
  rw [← dec_code (2 :: dec c),code_cons,code_dec]; rfl

lemma dec_three (c : ℕ) : dec (three c) = 3 :: dec c := by
  rw [← dec_code (3 :: dec c),code_cons,code_dec]; rfl

/-- The ends at i and j move to c. -/
def settle (c i j : ℕ) (s t : Path) (e : End) : End :=
  cond (Nat.beq e.root i) ⟨c,app s e.path,e.near⟩
    (cond (Nat.beq e.root j) ⟨c,app t e.path,e.near⟩ e)

def relocate (f : End → End) (T : Tab) : Tab := each (fun r => (f r.1,f r.2)) T

/-- The coded table of a derivation. -/
def table : PT → Tab
  | .ax p q _ => [(⟨code p,[],0⟩,⟨code q,[],0⟩)]
  | .un .or₂ x t => relocate (settle (code x) (low (code x)) (high (code x)) [false] [true]) (table t)
  | .un .ctr x t => relocate (settle (code x) (two (code x)) (three (code x)) [] []) (table t)
  | .and x t u => join (code x) (low (code x)) (high (code x)) (table t) (table u)
  | _ => []

lemma settle_loc {c i j : ℕ} {s t : Path} (e : End) :
    (settle c i j s t e).loc = gather (dec c) (dec i) (dec j) s t e.loc := by
  unfold settle gather
  by_cases h : e.root = i
  · rw [beq_iff.mpr h,ite_eq_left (root_iff.mpr h)]
    exact Prod.ext rfl (app_eq _ _)
  · rw [beq_false.mpr h,ite_eq_right (mt root_iff.mp h)]
    by_cases k : e.root = j
    · rw [beq_iff.mpr k,ite_eq_left (root_iff.mpr k)]
      exact Prod.ext rfl (app_eq _ _)
    · rw [beq_false.mpr k,ite_eq_right (mt root_iff.mp k)]; rfl

lemma settle_near {c i j : ℕ} {s t : Path} (e : End) : (settle c i j s t e).near = e.near := by
  unfold settle
  cases Nat.beq e.root i <;> cases Nat.beq e.root j <;> rfl

lemma same_relocate {c i j : ℕ} {s t : Path} (T : Tab) :
    Same ⟨fun v => gather (dec c) (dec i) (dec j) s t (T.table.loc v),T.table.adj⟩
      (relocate (settle c i j s t) T).table := by
  have len : (relocate (settle c i j s t) T).length = T.length := by simp [relocate]
  have row (k : Fin (relocate (settle c i j s t) T).length) (b : Bool) :
      pick (relocate (settle c i j s t) T)[k] b =
        settle c i j s t (pick (T[k.val]'(len ▸ k.isLt)) b) := by
    change pick ((each _ T)[k.val]'k.isLt) b = _
    simp only [each_eq,List.getElem_map]
    cases b <;> rfl
  refine Same.symm ⟨finCongr len,fun u v => ?_,fun u => ?_⟩
  · change bit (pick (relocate (settle c i j s t) T)[u.1] u.2).near _ = _
    rw [row,settle_near]; rfl
  · change (pick (relocate _ T)[u.1] u.2).loc = _
    rw [row,settle_loc]; rfl

/-! ## Checked derivations -/

/-- A derivation without Mix and without default rules. -/
def Basic : PT → Prop
  | .ax .. => True
  | .un .or₂ _ t => Basic t
  | .un .ctr _ t => Basic t
  | .and _ t u => Basic t ∧ Basic u
  | _ => False

lemma Basic.free {t : PT} (h : Basic t) : MixFree.mixes t = 0 := by
  induction t with
  | ax => rfl
  | un r x t ih => cases r <;> first | exact h.elim | exact ih h
  | and x t u i j =>
    change MixFree.mixes t + MixFree.mixes u = 0
    rw [i h.1,j h.2]
  | mix => exact h.elim

lemma direct_none {t : PT} (h : t.WF) (f : t.Wire → ι) (z : Addr) :
    Perm.direct t f z = none ↔ t.concl z = none := by
  rw [Perm.direct_eq_E h,← Perm.fst_annotate t f z]
  unfold Perm.E
  rw [Option.map_eq_none_iff,Option.map_eq_none_iff]

lemma digit_ne (d : ℕ) (x : Addr) : d :: x ≠ x := fun h => by
  have := congrArg List.length h; simp at this

/-- A rule with one premise and two inputs, in the drawing of a derivation. -/
lemma un_drawn {t : PT} {r : Perm.URule} {a b : ℕ} {s t' : Path} (w : t.WF)
    (dig : r.digits = [a,b]) (ab : a ≠ b) (free : t.concl x = none) {f : t.Wire → ι}
    {U : Table κ} {e : κ → ι} (d : Draws (Perm.direct t f) U e) {g k m : Graph ι}
    (ga : Perm.direct t f (a :: x) = some g) (gb : Perm.direct t f (b :: x) = some k)
    (at_ : r.graph x (Perm.direct t f) = some m)
    (vert : ∀ u q, (u,q) ∈ m.vertices ↔ (∃ r, s ++ r = q ∧ (u,r) ∈ g.vertices) ∨
      ∃ r, t' ++ r = q ∧ (u,r) ∈ k.vertices)
    (link : ∀ u v, m.Linked u v ↔ g.Linked u v ∨ k.Linked u v) :
    Draws (Perm.direct (.un r x t) f)
      ⟨fun v => gather x (a :: x) (b :: x) s t' (U.loc v),U.adj⟩ e := by
  have used (z : Addr) : z ∈ r.digits.map (· :: x) ↔ z = a :: x ∨ z = b :: x := by
    rw [dig]; simp
  have out (z : Addr) (n : z ≠ x) (m : z = a :: x ∨ z = b :: x) :
      Perm.direct (.un r x t) f z = none := by
    change (if z = x then _ else if z ∈ r.digits.map (· :: x) then none else _) = _
    rw [ite_eq_right n,ite_eq_left ((used z).mpr m)]
  refine d.unary (fun h => ab (List.cons.inj h).1) (digit_ne a x) (digit_ne b x)
    ((direct_none w f x).mpr free) ga gb ?_ (out _ (digit_ne a x) (.inl rfl))
    (out _ (digit_ne b x) (.inr rfl)) (fun z zx za zb => ?_) vert link
  · change (if x = x then _ else _) = _
    rw [ite_eq_left rfl]; exact at_
  · change (if z = x then _ else if z ∈ r.digits.map (· :: x) then none else _) = _
    rw [ite_eq_right zx,ite_eq_right fun m => ((used z).mp m).elim za zb]

/-- The computed table draws the derivation. -/
theorem draws_table {t : PT} (h : t.WF) (k : Basic t) : ∃ e : Fin (table t).length ≃ t.Wire,
    ∀ {ι : Type} (f : t.Wire → ι), Draws (Perm.direct t f) (table t).table (f ∘ e) := by
  induction t with
  | ax p q a =>
    let e : Fin (table (.ax p q a)).length ≃ (PT.ax p q a).Wire :=
      ⟨fun _ => (),fun _ => ⟨0,Nat.one_pos⟩,fun k => Fin.ext (by
        have := k.isLt; change k.val < 1 at this; change 0 = k.val; omega),fun _ => rfl⟩
    refine ⟨e,fun {ι} f => ⟨fun u z s => ?_,fun u w => ?_⟩⟩
    · constructor
      · rintro ⟨g,l,m⟩
        change (if z = p then _ else if z = q then _ else _) = _ at l
        split_ifs at l with zp zq
        · cases l
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Multiset.mem_singleton.mp m)
          exact ⟨(⟨0,Nat.one_pos⟩,false),rfl,Prod.ext ((dec_code p).trans zp.symm) rfl⟩
        · cases l
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Multiset.mem_singleton.mp m)
          exact ⟨(⟨0,Nat.one_pos⟩,true),rfl,Prod.ext ((dec_code q).trans zq.symm) rfl⟩
      · rintro ⟨⟨⟨v,l⟩,b⟩,rfl,m⟩
        obtain rfl : v = 0 := Nat.lt_one_iff.mp l
        cases b with
        | false =>
          have zp : z = p := (congrArg Prod.fst m).symm.trans (dec_code p)
          have zs : s = [] := (congrArg Prod.snd m).symm
          subst zp zs
          exact ⟨Graph.point (f ()) false,ite_eq_left rfl,Multiset.mem_singleton_self _⟩
        | true =>
          have zq : z = q := (congrArg Prod.fst m).symm.trans (dec_code q)
          have zs : s = [] := (congrArg Prod.snd m).symm
          subst zq zs
          exact ⟨Graph.point (f ()) true,(ite_eq_right (Ne.symm h)).trans (ite_eq_left rfl),
            Multiset.mem_singleton_self _⟩
    · constructor
      · rintro ⟨z,g,l,m⟩
        change (if z = p then _ else if z = q then _ else _) = _ at l
        split_ifs at l with zp zq <;> cases l <;>
          exact (m.elim (Multiset.notMem_zero _) (Multiset.notMem_zero _)).elim
      · rintro ⟨⟨⟨v,l⟩,b⟩,⟨⟨v',l'⟩,b'⟩,_,_,m⟩
        obtain rfl : v = 0 := Nat.lt_one_iff.mp l
        have : bit 0 (pos v' b') = true := by cases b <;> exact m
        rw [bit_none] at this; cases this
  | un r x t ih =>
    obtain ⟨w,s,free⟩ := h
    cases r with
    | or₀ | or₁ => exact k.elim
    | or₂ =>
      obtain ⟨e,d⟩ := ih w k
      have same := same_relocate (c:=code x) (i:=low (code x)) (j:=high (code x)) (s:=[false])
        (t:=[true]) (table t)
      rw [dec_low,dec_high,dec_code] at same
      obtain ⟨e',p,q⟩ := same.symm
      refine ⟨e'.trans e,fun {ι} f => ?_⟩
      obtain ⟨g,ga⟩ : ∃ g, Perm.direct t f (0 :: x) = some g := Option.ne_none_iff_exists'.mp
        fun n => s (by simp only [Perm.URule.seq,(direct_none w f _).mp n])
      obtain ⟨k',gb⟩ : ∃ g, Perm.direct t f (1 :: x) = some g := Option.ne_none_iff_exists'.mp
        fun n => s (by
          simp only [Perm.URule.seq,(direct_none w f _).mp n]
          cases t.concl (0 :: x) <;> rfl)
      refine (un_drawn w (r:=.or₂) rfl Nat.zero_ne_one free (d f) ga gb (m:=fork false g k')
        (by simp only [Perm.URule.graph,ga,gb]) (fun u q => ?_)
        fun u v => by rw [linked_fork]; simp).same e' p q
      change (u,q) ∈ Multiset.map _ _ + Multiset.map _ _ ↔ _
      rw [Multiset.mem_add,Multiset.mem_map,Multiset.mem_map]
      refine or_congr ?_ ?_ <;>
      · constructor
        · rintro ⟨⟨u',r⟩,m,n⟩
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj n
          exact ⟨r,rfl,m⟩
        · rintro ⟨r,rfl,m⟩
          exact ⟨(u,r),m,rfl⟩
    | ctr =>
      obtain ⟨e,d⟩ := ih w k
      have same := same_relocate (c:=code x) (i:=two (code x)) (j:=three (code x)) (s:=[])
        (t:=[]) (table t)
      rw [dec_two,dec_three,dec_code] at same
      obtain ⟨e',p,q⟩ := same.symm
      refine ⟨e'.trans e,fun {ι} f => ?_⟩
      obtain ⟨g,ga⟩ : ∃ g, Perm.direct t f (2 :: x) = some g := Option.ne_none_iff_exists'.mp
        fun n => s (by simp only [Perm.URule.seq,(direct_none w f _).mp n])
      obtain ⟨k',gb⟩ : ∃ g, Perm.direct t f (3 :: x) = some g := Option.ne_none_iff_exists'.mp
        fun n => s (by
          simp only [Perm.URule.seq,(direct_none w f _).mp n]
          cases t.concl (2 :: x) <;> rfl)
      refine (un_drawn w (r:=.ctr) rfl (by decide) free (d f) ga gb (m:=merge g k')
        (by simp only [Perm.URule.graph,ga,gb]) (fun u q => ?_)
        fun u v => linked_merge).same e' p q
      change (u,q) ∈ g.vertices + k'.vertices ↔ _
      simp [Multiset.mem_add]
  | and x t u i j =>
    obtain ⟨w,w',s,s',free,free',dis⟩ := h
    obtain ⟨e,d⟩ := i w k.1
    obtain ⟨e₁,d'⟩ := j w' k.2
    have same := same_join (c:=code x) (i:=low (code x)) (j:=high (code x)) (T:=table t)
      (S:=table u)
    rw [dec_low,dec_high,dec_code] at same
    obtain ⟨e',p,q⟩ := same.symm
    refine ⟨e'.trans (Equiv.sumCongr e e₁),fun {ι} f => ?_⟩
    let f₀ : t.Wire → ι := f ∘ Sum.inl
    let f₁ : u.Wire → ι := f ∘ Sum.inr
    obtain ⟨g,ga⟩ : ∃ g, Perm.direct t f₀ (0 :: x) = some g := Option.ne_none_iff_exists'.mp
      fun n => s ((direct_none w f₀ _).mp n)
    obtain ⟨k',gb⟩ : ∃ g, Perm.direct u f₁ (1 :: x) = some g := Option.ne_none_iff_exists'.mp
      fun n => s' ((direct_none w' f₁ _).mp n)
    have eq : (Sum.elim (f₀ ∘ e) (f₁ ∘ e₁)) = f ∘ Equiv.sumCongr e e₁ := by
      funext k; cases k <;> rfl
    have := ((d f₀).binary (d' f₁) (N':=Perm.direct (.and x t u) f) (x:=x) (by simp)
      (digit_ne 0 x) (digit_ne 1 x) ((direct_none w f₀ x).mpr free)
      ((direct_none w' f₁ x).mpr free') (fun z => (dis z).imp (direct_none w f₀ z).mpr
        (direct_none w' f₁ z).mpr) ga gb ?_ ?_ ?_ fun z zx za zb => ?_).same e' p q
    · rw [eq] at this; exact this
    · change (if x = x then _ else _) = _
      rw [ite_eq_left rfl]
      change Perm.andV _ x (Perm.direct t f₀) (Perm.direct u f₁) = _
      simp only [Perm.andV,ga,gb]
    · change (if 0 :: x = x then _ else if 0 :: x = 0 :: x then none else _) = _
      rw [ite_eq_right (digit_ne 0 x),ite_eq_left rfl]
    · change (if 1 :: x = x then _ else if 1 :: x = 0 :: x then none else
        if 1 :: x = 1 :: x then none else _) = _
      rw [ite_eq_right (digit_ne 1 x),ite_eq_right (by simp),ite_eq_left rfl]
    · change (if z = x then _ else if z = 0 :: x then none else
        if z = 1 :: x then none else _) = _
      rw [ite_eq_right zx,ite_eq_right za,ite_eq_right zb]
  | mix => exact k.elim

/-! ## Labels -/

/-- The leaves of the table carry the labels of Γ. -/
def Named (Γ : ASeq) (U : Table κ) : Prop := ∃ n : κ → ℕ, ∀ v, Leaf Γ (U.loc v) (litLabel n v)

lemma Named.like {Γ : ASeq} {U : Table κ} {V : Table μ} (h : Named Γ U) (s : Same V U) :
    Named Γ V := by
  obtain ⟨n,k⟩ := h
  obtain ⟨e,_,q⟩ := s
  exact ⟨n ∘ e,fun v => by rw [q]; exact k _⟩

lemma leaf_gather {Γ Δ : ASeq} {A B C : Formula} (ha : Γ a = some A) (hb : Γ b = some B)
    (hx : Δ x = some C) (free : Γ x = none) (off : ∀ z, z ≠ x → z ≠ a → z ≠ b → Δ z = Γ z)
    (sa : ∀ p q, Spot A p q → Spot C (s ++ p) q) (sb : ∀ p q, Spot B p q → Spot C (t ++ p) q)
    {l : Loc} {q : Atom ℕ} (h : Leaf Γ l q) : Leaf Δ (gather x a b s t l) q := by
  obtain ⟨D,i,j⟩ := h
  unfold gather
  split_ifs with h h'
  · rw [h,ha] at i; cases i
    exact ⟨C,hx,sa _ _ j⟩
  · rw [h',hb] at i; cases i
    exact ⟨C,hx,sb _ _ j⟩
  · refine ⟨D,(off l.1 (fun e => ?_) h h').trans i,j⟩
    rw [e,free] at i; cases i

/-- The labels of the computed table. -/
theorem named_table {t : PT} (h : t.WF) (k : Basic t) : Named t.concl (table t).table := by
  induction t with
  | ax p q a =>
    refine ⟨fun _ => a,fun ⟨⟨v,l⟩,b⟩ => ?_⟩
    obtain rfl : v = 0 := Nat.lt_one_iff.mp l
    cases b with
    | false => exact ⟨lit a false,(ite_eq_left (dec_code p)),rfl⟩
    | true =>
      exact ⟨lit a true,(ite_eq_right fun e => h ((dec_code q).symm.trans e).symm).trans
        (ite_eq_left (dec_code q)),rfl⟩
  | un r x t ih =>
    obtain ⟨w,s,free⟩ := h
    have off (a b : ℕ) (dig : r.digits = [a,b]) (z : Addr) (zx : z ≠ x) (za : z ≠ a :: x)
        (zb : z ≠ b :: x) : (PT.un r x t).concl z = t.concl z := by
      change (if z = x then _ else if z ∈ r.digits.map (· :: x) then none else _) = _
      rw [ite_eq_right zx,ite_eq_right (by rw [dig]; simp [za,zb])]
    have at_ : (PT.un r x t).concl x = r.seq x t.concl := ite_eq_left rfl
    cases r with
    | or₀ | or₁ => exact k.elim
    | or₂ =>
      obtain ⟨n,l⟩ := ih w k
      have same := same_relocate (c:=code x) (i:=low (code x)) (j:=high (code x)) (s:=[false])
        (t:=[true]) (table t)
      rw [dec_low,dec_high,dec_code] at same
      refine Named.like (U:=⟨fun v => gather x (0 :: x) (1 :: x) [false] [true]
        ((table t).table.loc v),(table t).table.adj⟩) ⟨n,fun v => ?_⟩ same.symm
      cases ha : t.concl (0 :: x) with
      | none => exact (s (by simp only [Perm.URule.seq,ha])).elim
      | some A =>
        cases hb : t.concl (1 :: x) with
        | none => exact (s (by simp only [Perm.URule.seq,ha,hb])).elim
        | some B =>
          exact leaf_gather ha hb (at_.trans (by simp only [Perm.URule.seq,ha,hb])) free
            (off 0 1 rfl) (C:=disj A B) (s:=[false]) (t:=[true]) (fun _ _ h => h) (fun _ _ h => h) (l v)
    | ctr =>
      obtain ⟨n,l⟩ := ih w k
      have same := same_relocate (c:=code x) (i:=two (code x)) (j:=three (code x)) (s:=[])
        (t:=[]) (table t)
      rw [dec_two,dec_three,dec_code] at same
      refine Named.like (U:=⟨fun v => gather x (2 :: x) (3 :: x) [] []
        ((table t).table.loc v),(table t).table.adj⟩) ⟨n,fun v => ?_⟩ same.symm
      cases ha : t.concl (2 :: x) with
      | none => exact (s (by simp only [Perm.URule.seq,ha])).elim
      | some A =>
        cases hb : t.concl (3 :: x) with
        | none => exact (s (by simp only [Perm.URule.seq,ha,hb])).elim
        | some B =>
          by_cases e : B = A ∧ Perm.contractible A = true
          · obtain ⟨rfl,c⟩ := e
            exact leaf_gather ha hb (at_.trans (by simp only [Perm.URule.seq,ha,hb]; simp [c]))
              free (off 2 3 rfl) (C:=B) (s:=[]) (t:=[]) (fun _ _ h => h)
              (fun _ _ h => h) (l v)
          · exact (s (by simp only [Perm.URule.seq,ha,hb]; exact ite_eq_right e)).elim
  | and x t u i j =>
    obtain ⟨w,w',s,s',free,free',dis⟩ := h
    obtain ⟨n,l⟩ := i w k.1
    obtain ⟨n',l'⟩ := j w' k.2
    have same := same_join (c:=code x) (i:=low (code x)) (j:=high (code x)) (T:=table t)
      (S:=table u)
    rw [dec_low,dec_high,dec_code] at same
    refine Named.like ⟨Sum.elim n n',?_⟩ same.symm
    obtain ⟨A,ha⟩ := Option.ne_none_iff_exists'.mp s
    obtain ⟨B,hb⟩ := Option.ne_none_iff_exists'.mp s'
    have at_ : (PT.and x t u).concl x = some (conj A B) := (ite_eq_left rfl).trans (by
      simp only [Perm.andSeq,Perm.andV,ha,hb])
    have off (z : Addr) (zx : z ≠ x) (za : z ≠ 0 :: x) (zb : z ≠ 1 :: x) :
        (PT.and x t u).concl z = (t.concl z).or (u.concl z) :=
      (ite_eq_right zx).trans ((ite_eq_right za).trans (ite_eq_right zb))
    rintro ⟨v|v,c⟩
    · obtain ⟨D,p,q⟩ := l (v,c)
      change Leaf _ (if ((table t).table.loc (v,c)).1 = 0 :: x then _ else _) _
      split_ifs with h
      · rw [h,ha] at p; cases p
        exact ⟨_,at_,q⟩
      · have n := (dis ((table t).table.loc (v,c)).1).resolve_left (by rw [p]; simp)
        refine ⟨D,(off _ (fun e => ?_) h fun e => ?_).trans (by rw [p]; rfl),q⟩
        · rw [e,free] at p; cases p
        · rw [e] at n; exact s' n
    · obtain ⟨D,p,q⟩ := l' (v,c)
      change Leaf _ (if ((table u).table.loc (v,c)).1 = 1 :: x then _ else _) _
      split_ifs with h
      · rw [h,hb] at p; cases p
        exact ⟨_,at_,q⟩
      · have n := (dis ((table u).table.loc (v,c)).1).resolve_right (by rw [p]; simp)
        refine ⟨D,(off _ (fun e => ?_) (fun e => ?_) h).trans (by rw [n,p]; rfl),q⟩
        · rw [e,free'] at p; cases p
        · rw [e] at n; exact s n
  | mix => exact k.elim

/-- The coupling of a derivation has the computed table. -/
theorem strong_shows {t : PT} {Γ : ASeq} (h : Perm.Proves t Γ) (k : Basic t) :
    (ofAnnals (strongProof h)).Shows (table t).table := by
  obtain ⟨e,d⟩ := draws_table h.1 k
  have d := d id
  obtain ⟨n,named⟩ := named_table h.1 k
  rw [h.2.1] at named
  let X := strongProof h
  obtain ⟨φ,adj,col,rec⟩ := Image.strong_data h
  obtain ⟨ψ,adj',col',over⟩ := ofAnnals_data X
  let ψ' : X.W ≃ Token (ofAnnals X).ι := ψ.symm
  let χ : Token t.Wire ≃ Token (ofAnnals X).ι := φ.trans ψ'
  have back (u) : ψ (χ u) = φ u := ψ.apply_symm_apply _
  have key (w : X.W) : (ofAnnals X).loc (ψ' w) = Hughes.loc (X.h w) := by
    rw [← (ofAnnals X).site_loc]
    refine congrArg Hughes.loc ((over (ψ' w)).symm.trans (congrArg X.h ?_))
    exact ψ.apply_symm_apply w
  have edge (u v) : (ofAnnals X).C.Adj (χ u) (χ v) ↔ Weak.Edge (Perm.I t) u v := by
    refine Iff.trans ?_ (adj u v).symm
    rw [← back u,← back v]
    exact adj' _ _
  have link (u v) : (χ u).1 = (χ v).1 ↔ u.1 = v.1 := by
    refine Iff.trans ?_ (col u v).symm
    rw [← back u,← back v]
    exact col' _ _
  have place (v : Token (Fin (table t).length)) :
      (ofAnnals X).loc (χ (e v.1,v.2)) = (table t).table.loc v := by
    have r := (rec _ _ _).mp ((d.place (e v.1,v.2) _ _).mpr ⟨v,rfl,rfl⟩)
    exact (key _).trans (Prod.ext r.1 r.2)
  have sign (v : Token (Fin (table t).length)) : (χ (e v.1,v.2)).2 = v.2 := by
    have a := (ofAnnals X).leaf (χ (e v.1,v.2))
    rw [place] at a
    have := leaf_unique a (named v)
    generalize χ (e v.1,v.2) = u at this ⊢
    obtain ⟨u,b⟩ := u
    obtain ⟨v,c⟩ := v
    cases b <;> cases c <;> first | rfl | cases this
  let E (k : Fin (table t).length) : (ofAnnals X).ι := (χ (e k,false)).1
  have tok (v : Token (Fin (table t).length)) : (E v.1,v.2) = χ (e v.1,v.2) :=
    Prod.ext ((link _ _).mpr rfl) (sign v).symm
  have bij : Function.Bijective E := by
    refine ⟨fun k l q => e.injective ((link _ _).mp q),fun i => ?_⟩
    obtain ⟨⟨w,b⟩,q⟩ := χ.surjective (i,false)
    obtain ⟨k,rfl⟩ := e.surjective w
    exact ⟨k,((link (e k,false) (e k,b)).mpr rfl).trans (congrArg Prod.fst q)⟩
  refine ⟨Equiv.ofBijective E bij,fun u v => ?_,fun u => ?_⟩
  · change (ofAnnals X).C.Adj (E u.1,u.2) (E v.1,v.2) ↔ _
    rw [tok,tok,edge]
    refine (d.edge _ _).trans ⟨?_,fun a => ⟨u,v,rfl,rfl,a⟩⟩
    rintro ⟨u',v',p,q,a⟩
    have inj {u v : Token (Fin (table t).length)} (h : (e u.1,u.2) = (e v.1,v.2)) : u = v :=
      Prod.ext (e.injective (Prod.mk.inj h).1) (Prod.mk.inj h).2
    exact inj p ▸ inj q ▸ a
  · change (ofAnnals X).loc (E u.1,u.2) = _
    rw [tok,place]

end PWS.LKStar.Hughes.Eval
