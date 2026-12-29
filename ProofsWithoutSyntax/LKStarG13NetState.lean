import ProofsWithoutSyntax.LKStarG13NetTrees

/-!
# G13 I4: nets with cuts over formulas with ⊤ and ⊥

A state has cuts, void cuts and roots. In a void cut the other cut formula was introduced by
weakening, so only one tree is present. ⊥ has no witness, so every cut of ⊤ against ⊥ is void.

`State.dress` reads a state without constants. The second ends of the wires of ⊤ hang at one spare
root. `good_dress`: a state is a correct typed forest exactly if the dressed state is one.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.G13.Net

set_option linter.concreteInstances false

open PWS.LKStar.Units PWS.LKStar.Units.Formula
open PWS.LKStar.Graph (unitLabel)
open PWS.LKStar.Units.Structural.Perm (Val andVal)
open PWS.LKStar.Units.Structural.Compound (Cell Row live ctx)
open PWS.LKStar.Units.Structural.Wide (bag Raw Paired NoMatching Link Labelled bag_append bag_cons
  bag_nil bag_mem both left right)
open PWS.LKStar.Units.Structural.G13.Dress (dress dress_dual dress_inj)
open PWS.LKStar.McKinley (join Within copy twice spread keep Clean some? number fresh put)

variable {ι κ : Type} {A B : Formula} {S : Set ι} {name : ι → Option ℕ} {l m : List (Val ι)}

/-! ## Trees with their types -/

def subV (f : Token ι → Expansion κ) (v : Val ι) : Val κ := ⟨v.1,sub f v.1 v.2⟩
def dupV (S : Set ι) (v : Val ι) : Val (ι × Bool) := ⟨v.1,dup S v.1 v.2⟩
def pruneV (S : Set ι) (v : Val ι) : Option (Val ι) := (prune S v.1 v.2).map (Sigma.mk v.1)
def wearV (v : Val ι) : LKStar.Perm.Val ι := ⟨dress v.1,wear v.1 v.2⟩
def topsV (v : Val ι) : Multiset ι := tops v.1 v.2

lemma toks_supp (v : Val ι) : v.toks = supp v.1 v.2 := rfl
lemma toks_wear (v : Val ι) : (wearV v).toks = v.toks := supp_wear v.1 v.2

lemma wearV_inj : Function.Injective (wearV (ι:=ι)) := by
  rintro ⟨A,s⟩ ⟨B,t⟩ h
  obtain rfl := dress_inj (congrArg Sigma.fst h)
  exact congrArg _ (wear_inj A (eq_of_heq (Sigma.mk.inj h).2))

lemma wearV_sub (f : Token ι → Expansion κ) (v : Val ι) :
    wearV (subV f v) = McKinley.subV f (wearV v) := congrArg (Sigma.mk _) (wear_sub f v.1 v.2)

lemma wearV_dup (v : Val ι) : wearV (dupV S v) = McKinley.dupV S (wearV v) :=
  congrArg (Sigma.mk _) (wear_dup S v.1 v.2)

lemma wearV_prune (v : Val ι) : (pruneV S v).map wearV = McKinley.pruneV S (wearV v) := by
  have key (a : Option (Tree ι v.1)) : (a.map (Sigma.mk v.1)).map wearV =
      (a.map (wear v.1)).map (Sigma.mk (dress v.1)) := by cases a <;> rfl
  exact (key _).trans (congrArg (Option.map (Sigma.mk (dress v.1))) (wear_prune S v.1 v.2))

lemma wearV_and (a b : Val ι) : wearV (andVal a b) = LKStar.Perm.andVal (wearV a) (wearV b) := by
  refine congrArg (Sigma.mk (LKStar.Formula.conj (dress a.1) (dress b.1))) ?_
  exact PWS.LKStar.Hughes.terms_ext (Multiset.map_singleton _ _)

lemma toks_and (a b : Val ι) : (andVal a b).toks = a.toks + b.toks := by
  rw [← toks_wear,wearV_and,LKStar.Image.toks_and,toks_wear,toks_wear]

lemma tops_and (a b : Val ι) : topsV (andVal a b) = topsV a + topsV b :=
  Multiset.singleton_bind _ _

lemma pruneV_type (v w : Val ι) (h : pruneV S v = some w) : w.1 = v.1 := by
  obtain ⟨t,-,rfl⟩ := Option.map_eq_some_iff.mp h
  rfl

/-! ## Forests -/

/-- The wires of ⊤ in a forest. -/
def crown (l : List (Val ι)) : Multiset ι := (l.map topsV).sum

@[simp] lemma crown_nil : crown ([] : List (Val ι)) = 0 := rfl
@[simp] lemma crown_cons (v : Val ι) (l : List (Val ι)) : crown (v :: l) = topsV v + crown l := rfl
@[simp] lemma crown_app (l m : List (Val ι)) : crown (l ++ m) = crown l + crown m := by
  simp [crown]

lemma crown_perm (h : l.Perm m) : crown l = crown m := (h.map _).sum_eq

lemma crown_mem {x : ι} (h : x ∈ crown l) : (x,false) ∈ bag l := by
  induction l with
  | nil => exact absurd h (Multiset.notMem_zero _)
  | cons v l ih =>
    rw [bag_cons]
    exact Multiset.mem_add.mpr ((Multiset.mem_add.mp h).imp tops_mem ih)

/-- The spare root, with the second ends of the ⊤-wires. -/
def spare (E : Multiset ι) : LKStar.Compound.Cell ι :=
  if h : E ≠ 0 then .hit ⟨.lit 0 true,(⟨E,h⟩ : Expansion ι)⟩ else .gap (.lit 0 true)

/-- The forest without constants. -/
def full (l : List (Val ι)) : List (LKStar.Perm.Val ι) :=
  l.map wearV ++ LKStar.Compound.live [spare (crown l)]

lemma bag_spare (E : Multiset ι) :
    LKStar.Image.bag (LKStar.Compound.live [spare E]) = E.map (·,true) := by
  unfold spare
  split_ifs with h
  · change McKinley.supp _ _ + 0 = _
    rw [add_zero]; exact McKinley.supp_lit _
  · rw [not_not.mp h]; rfl

lemma bag_wear (l : List (Val ι)) : LKStar.Image.bag (l.map wearV) = bag l := by
  induction l with
  | nil => rfl
  | cons v l ih => rw [List.map_cons,LKStar.Image.bag_cons,ih,toks_wear]; rfl

lemma bag_full (l : List (Val ι)) : LKStar.Image.bag (full l) = bag l + (crown l).map (·,true) := by
  rw [full,LKStar.Image.bag_append,bag_wear,bag_spare]

lemma tens_spare {E : Multiset ι} {P : McKinley.Arm ι} :
    ¬ McKinley.Tens (LKStar.Compound.live [spare E]) P := by
  rintro ⟨v,m,h⟩
  unfold spare at m
  split_ifs at m
  · obtain rfl := List.mem_singleton.mp m
    exact h
  · cases m

/-- The tensors of a forest with constants. -/
def Tens (l : List (Val ι)) (P : McKinley.Arm ι) : Prop := McKinley.Tens (l.map wearV) P

/-- Subnets only see the wires and the tensors. -/
def Subnet (S : Set ι) (l : List (Val ι)) : Prop := McKinley.Subnet S (l.map wearV)

lemma tens_full {P : McKinley.Arm ι} : McKinley.Tens (full l) P ↔ Tens l P := by
  constructor
  · rintro ⟨v,m,h⟩
    rcases List.mem_append.mp m with m|m
    · exact ⟨v,m,h⟩
    · exact (tens_spare ⟨v,m,h⟩).elim
  · rintro ⟨v,m,h⟩
    exact ⟨v,List.mem_append_left _ m,h⟩

lemma subnet_full : McKinley.Subnet S (full l) ↔ Subnet S l :=
  McKinley.subnet_congr fun _ => tens_full

lemma link_full {u v : Token ι} : LKStar.Image.Link (full l) u v ↔ Link l u v := by
  have e (v : Val ι) : LKStar.Image.graph (wearV v) = Wide.graph v := extract_wear v.1 v.2
  constructor
  · rintro ⟨a,m,h⟩
    rcases List.mem_append.mp m with m|m
    · obtain ⟨b,k,rfl⟩ := List.mem_map.mp m
      exact ⟨b,k,by rw [← e]; exact h⟩
    · obtain ⟨P,h,-⟩ := McKinley.link_iff_side.mp ⟨a,m,h⟩
      exact (tens_spare h).elim
  · rintro ⟨a,m,h⟩
    exact ⟨wearV a,List.mem_append_left _ (List.mem_map_of_mem m),by rw [e]; exact h⟩

/-- The names at the recorded leaves are the names of the wires. -/
lemma labelled_iff (A : Formula) (t : Tree ι A) :
    Labelled name ⟨A,t⟩ ↔ Named name A t := by
  induction A with
  | top =>
    constructor
    · intro h x m
      have r : ((x,false),[]) ∈ (Wide.graph ⟨top,t⟩).vertices :=
        Multiset.mem_bind.mpr ⟨x,m,by simp [Graph.point]⟩
      have := h (x,false) () r
      change Atom.one = unitLabel name (x,false) at this
      cases e : name x <;> simp [unitLabel,e] at this ⊢
    · intro h u w m
      obtain ⟨x,k,n⟩ := Multiset.mem_bind.mp m
      obtain rfl : u = (x,false) := congrArg Prod.fst (Multiset.mem_singleton.mp n)
      have e := h x k
      change Atom.one = unitLabel name (x,false)
      simp [unitLabel,e]
  | bot => exact nomatch t
  | lit a s =>
    constructor
    · intro h x m
      have r : ((x,s),[]) ∈ (Wide.graph ⟨lit a s,t⟩).vertices :=
        Multiset.mem_bind.mpr ⟨x,m,by simp [Graph.point]⟩
      cases s
      · have := h (x,false) () r
        change Atom.pos a = unitLabel name (x,false) at this
        cases e : name x <;> simp [unitLabel,e] at this ⊢
        exact this.symm
      · have := h (x,true) () r
        change Atom.neg a = unitLabel name (x,true) at this
        cases e : name x <;> simp [unitLabel,e] at this ⊢
        exact this.symm
    · intro h u w m
      obtain ⟨x,k,n⟩ := Multiset.mem_bind.mp m
      obtain rfl : u = (x,s) := congrArg Prod.fst (Multiset.mem_singleton.mp n)
      have e := h x k
      cases s
      · change Atom.pos a = unitLabel name (x,false)
        simp [unitLabel,e]
      · change Atom.neg a = unitLabel name (x,true)
        simp [unitLabel,e]
  | conj A B ih ik =>
    constructor
    · intro h w m
      refine ⟨(ih w.1).mp fun u x r => ?_,(ik w.2).mp fun u x r => ?_⟩
      · exact h u (.inl x) (Multiset.mem_bind.mpr ⟨w,m,Graph.left_record.mpr r⟩)
      · exact h u (.inr x) (Multiset.mem_bind.mpr ⟨w,m,Graph.right_record.mpr r⟩)
    · intro h u x r
      obtain ⟨w,m,r⟩ := Multiset.mem_bind.mp r
      rcases x with x|x
      · exact (ih w.1).mpr (h w m).1 u x (Graph.left_record.mp r)
      · exact (ik w.2).mpr (h w m).2 u x (Graph.right_record.mp r)
  | disj A B ih ik =>
    rcases t with t|t|⟨s,t⟩
    · refine Iff.trans ⟨fun h u x r => h u (.inl x) (Graph.left_record.mpr r),fun h u x r => ?_⟩
        (ih t)
      rcases x with x|x
      · exact h u x (Graph.left_record.mp r)
      · exact absurd (Graph.right_record.mp r) (by simp [Graph.empty])
    · refine Iff.trans ⟨fun h u x r => h u (.inr x) (Graph.right_record.mpr r),fun h u x r => ?_⟩
        (ik t)
      rcases x with x|x
      · exact absurd (Graph.left_record.mp r) (by simp [Graph.empty])
      · exact h u x (Graph.right_record.mp r)
    · refine Iff.trans ⟨fun h => ⟨fun u x r => h u (.inl x) (Graph.left_record.mpr r),
        fun u x r => h u (.inr x) (Graph.right_record.mpr r)⟩,fun h u x r => ?_⟩
        (and_congr (ih s) (ik t))
      rcases x with x|x
      · exact h.1 u x (Graph.left_record.mp r)
      · exact h.2 u x (Graph.right_record.mp r)

lemma tops_none {t : Tree ι A} {x : ι} (h : Named name A t) (k : x ∈ tops A t) : name x = none := by
  have r : (x,false) ∈ (supp A t).filter (fun u => name u.1 = none) := by
    rw [filter_tops A t h]; exact Multiset.mem_map_of_mem _ k
  exact (Multiset.mem_filter.mp r).2

lemma crown_none {x : ι} (h : ∀ v ∈ l, Named name v.1 v.2) (k : x ∈ crown l) : name x = none := by
  induction l with
  | nil => exact absurd k (Multiset.notMem_zero _)
  | cons v l ih =>
    rcases Multiset.mem_add.mp k with k|k
    · exact tops_none (h v (by simp)) k
    · exact ih (fun v m => h v (by simp [m])) k

lemma named_full (h : ∀ v ∈ l, Named name v.1 v.2) :
    ∀ v ∈ full l, McKinley.Named (code name) v.1 v.2 := by
  intro v m
  rcases List.mem_append.mp m with m|m
  · obtain ⟨w,k,rfl⟩ := List.mem_map.mp m
    exact (named_wear w.1 w.2).mpr (h w k)
  · unfold spare at m
    split_ifs at m
    · obtain rfl := List.mem_singleton.mp m
      exact fun x k => code_none.mpr (crown_none h k)
    · cases m

/-- With names, the wires of ⊤ are the wires without a variable. -/
lemma filter_crown (h : ∀ v ∈ l, Named name v.1 v.2) :
    (bag l).filter (fun u => name u.1 = none) = (crown l).map (·,false) := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    rw [bag_cons,Multiset.filter_add,crown_cons,Multiset.map_add,ih fun v m => h v (by simp [m]),
      toks_supp,filter_tops v.1 v.2 (h v (by simp))]
    rfl

lemma none_crown {u : Token ι} (h : ∀ v ∈ l, Named name v.1 v.2) (k : u ∈ bag l)
    (e : name u.1 = none) : u.2 = false ∧ u.1 ∈ crown l := by
  have r : u ∈ (bag l).filter (fun u => name u.1 = none) := Multiset.mem_filter.mpr ⟨k,e⟩
  rw [filter_crown h] at r
  obtain ⟨x,m,rfl⟩ := Multiset.mem_map.mp r
  exact ⟨rfl,m⟩

/-- **Correct forests with constants are correct forests without them**, once the second ends of the
⊤-wires hang at the spare root. -/
theorem raw_full : (∃ name, Raw name l) ↔ ∃ name, LKStar.Image.Raw name (full l) := by
  constructor
  · rintro ⟨name,r⟩
    have nm : ∀ v ∈ l, Named name v.1 v.2 := fun v m => (labelled_iff v.1 v.2).mp (r.labels v m)
    have nd : (LKStar.Image.bag (full l)).Nodup := by
      rw [bag_full]
      refine Multiset.nodup_add.mpr ⟨r.distinct,?_,?_⟩
      · have := filter_crown nm ▸ r.distinct.filter _
        have := (Multiset.nodup_map_iff_of_injective (fun a b h => (Prod.mk.inj h).1)).mp this
        exact (Multiset.nodup_map_iff_of_injective (fun a b h => (Prod.mk.inj h).1)).mpr this
      · refine Multiset.disjoint_left.mpr fun {u} m k => ?_
        obtain ⟨x,q,rfl⟩ := Multiset.mem_map.mp k
        cases (none_crown nm m (crown_none nm q)).1
    refine ⟨code name,McKinley.raw_of nd (named_full nm) ?_ ?_⟩
    · intro u m
      rw [bag_full] at m ⊢
      rcases Multiset.mem_add.mp m with m|m
      · cases e : name u.1 with
        | none =>
          obtain ⟨a,b⟩ := none_crown nm m e
          refine Multiset.mem_add.mpr (.inr (Multiset.mem_map.mpr ⟨u.1,b,?_⟩))
          exact Prod.ext rfl (by simp [Ports.flip,a])
        | some a => exact Multiset.mem_add.mpr (.inl (r.paired u m (by rw [e]; rfl)))
      · obtain ⟨x,k,rfl⟩ := Multiset.mem_map.mp m
        exact Multiset.mem_add.mpr (.inl (crown_mem k))
    · have := r.nice
      unfold LKStar.Image.NoMatching
      simp only [link_full]
      exact this
  · rintro ⟨n,r⟩
    let name : ι → Option ℕ := fun i => if n i = 0 then none else some (n i - 1)
    have e : code name = n := by
      funext i
      unfold code
      by_cases h : n i = 0
      · simp [name,h]
      · simp only [name,ite_eq_right h,Option.elim]; omega
    have nm : ∀ v ∈ l, Named name v.1 v.2 := fun v m =>
      (named_wear v.1 v.2).mp (e ▸ r.named (List.mem_append_left _ (List.mem_map_of_mem m)))
    have b := bag_full l
    have nd : (bag l).Nodup := by
      have := r.distinct
      rw [b] at this
      exact (Multiset.nodup_add.mp this).1
    refine ⟨name,nd,fun v m => (labelled_iff v.1 v.2).mpr (nm v m),?_,?_,?_⟩
    · intro u m s
      have k := r.paired u (by rw [b]; exact Multiset.mem_add.mpr (.inl m))
      rw [b] at k
      rcases Multiset.mem_add.mp k with k|k
      · exact k
      · obtain ⟨x,k,q⟩ := Multiset.mem_map.mp k
        have : x = u.1 := congrArg Prod.fst q
        rw [← this,crown_none nm k] at s
        cases s
    · exact fun u v h => r.proper (link_full.mpr h)
    · have := r.nice
      unfold LKStar.Image.NoMatching at this
      simp only [link_full] at this
      exact this

lemma full_nil : full l = [] ↔ l = [] := by
  constructor
  · intro h
    exact List.map_eq_nil_iff.mp (List.append_eq_nil_iff.mp h).1
  · rintro rfl
    simp [full,spare]
    rfl

/-! ## Nets with cuts -/

/-- A cut: two trees over dual formulas. -/
structure Cut (ι : Type) where
  left : Val ι
  right : Val ι

namespace Cut

/-- A cut counts as a witness of a conjunction. -/
def val (c : Cut ι) : Val ι := andVal c.left c.right
def Fits (c : Cut ι) : Prop := c.right.1 = c.left.1.dual
def map (f : Val ι → Val κ) (c : Cut ι) : Cut κ := ⟨f c.left,f c.right⟩

/-- A cut inside S is copied. Otherwise its two trees are doubled. -/
def dup (S : Set ι) (c : Cut ι) : List (Cut (ι × Bool)) :=
  if Within S c.val.toks then [c.map (subV (copy false)),c.map (subV (copy true))]
  else [c.map (dupV S)]

/-- A cut disappears with one of its trees. -/
def prune (S : Set ι) (c : Cut ι) : Option (Cut ι) :=
  (pruneV S c.left).bind fun a => (pruneV S c.right).map fun b => ⟨a,b⟩

def wear (c : Cut ι) : McKinley.Cut ι := ⟨wearV c.left,wearV c.right⟩

lemma wear_val (c : Cut ι) : c.wear.val = wearV c.val := (wearV_and c.left c.right).symm

lemma wear_fits (c : Cut ι) : c.wear.Fits ↔ c.Fits := by
  change dress c.right.1 = (dress c.left.1).dual ↔ _
  rw [← dress_dual]
  exact dress_inj.eq_iff

lemma wear_inj : Function.Injective (wear (ι:=ι)) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  obtain ⟨p,q⟩ := McKinley.Cut.mk.inj h
  exact congrArg₂ Cut.mk (wearV_inj p) (wearV_inj q)

lemma wear_dup (c : Cut ι) : (c.dup S).map wear = c.wear.dup S := by
  unfold dup McKinley.Cut.dup
  rw [wear_val,toks_wear]
  split_ifs
  · simp only [List.map_cons,List.map_nil,wear,map,McKinley.Cut.map,wearV_sub]
  · simp only [List.map_cons,List.map_nil,wear,map,McKinley.Cut.map,wearV_dup]

lemma wear_prune (c : Cut ι) : (c.prune S).map wear = c.wear.prune S := by
  unfold prune McKinley.Cut.prune wear
  rw [← wearV_prune,← wearV_prune]
  cases pruneV S c.left with
  | none => rfl
  | some a => cases pruneV S c.right <;> rfl

end Cut

/-- A net with constants. In a void cut the other cut formula comes from weakening, so only one tree
is present. An empty cell records a void cut or a root whose tree has been deleted. -/
structure State (ι : Type) where
  cuts : List (Cut ι)
  voids : Row ι
  roots : Row ι

def wearCell : Cell ι → LKStar.Compound.Cell ι
  | .gap A => .gap (dress A)
  | .hit v => .hit (wearV v)

lemma live_wear (r : Row ι) : LKStar.Compound.live (r.map wearCell) = (live r).map wearV := by
  induction r with
  | nil => rfl
  | cons c r ih =>
    cases c with
    | gap => exact ih
    | hit v => exact congrArg (List.cons _) ih

namespace State

def vals (N : State ι) : List (Val ι) := N.cuts.map Cut.val ++ live (N.voids ++ N.roots)

/-- The formulas of the roots that are present. -/
def type (N : State ι) : Seq := Wide.tys (live N.roots)

/-- A correct typed forest with cuts. -/
structure Good (N : State ι) : Prop where
  fits : ∀ c ∈ N.cuts, c.Fits
  raw : ∃ name, Raw name N.vals
  ne : N.vals ≠ []

/-- The net without constants. -/
def dress (N : State ι) : McKinley.State ι :=
  ⟨N.cuts.map Cut.wear,(N.voids ++ N.roots).map wearCell ++ [spare (crown N.vals)]⟩

lemma dress_vals (N : State ι) : N.dress.vals = full N.vals := by
  change (N.cuts.map Cut.wear).map McKinley.Cut.val ++ LKStar.Compound.live (_ ++ [_]) = _
  rw [LKStar.Compound.live_app,live_wear,full,vals,List.map_append,List.append_assoc,List.map_map,
    List.map_map]
  exact congrArg (· ++ _) (List.map_congr_left fun c _ => c.wear_val)

theorem good_dress {N : State ι} : N.dress.Good ↔ N.Good := by
  constructor
  · rintro ⟨a,b,c⟩
    rw [dress_vals] at b c
    exact ⟨fun c m => c.wear_fits.mp (a _ (List.mem_map_of_mem m)),raw_full.mpr b,
      fun e => c (full_nil.mpr e)⟩
  · rintro ⟨a,b,c⟩
    refine ⟨fun d m => ?_,by rw [dress_vals]; exact raw_full.mp b,
      by rw [dress_vals]; exact fun e => c (full_nil.mp e)⟩
    obtain ⟨c,k,rfl⟩ := List.mem_map.mp m
    exact c.wear_fits.mpr (a c k)

end State

end PWS.LKStar.Units.Structural.G13.Net
