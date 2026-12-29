import ProofsWithoutSyntax.LKStarUnitDWAnnals
import ProofsWithoutSyntax.LKStarUnitImageBalance

/-! G7d. Lists of expansions with nonempty multisets at truth.
The exchange and build arguments follow LKStarG6List. -/

namespace PWS.LKStar.Units.Structural.Wide

local instance : Policy := wide

open PWS.LKStar.Units.Structural.Perm (Val andVal)
open PWS.LKStar.Units.Formula Graph

variable {ι κ : Type} {Γ Δ : Seq} {A B : Formula}
  {l m : List (Val ι)} {v : Val ι}

section
variable [DecidableEq ι]

private def AccountsFor {α : Type} (name : α → Option ℕ) (f : α → ι) (ts : Multiset (Token ι)) : Prop :=
  (∀ a s, ts.count (f a, s) = if hasEnd (name a) s then 1 else 0) ∧
  (∀ x s, (∀ a, f a ≠ x) → ts.count (x, s) = 0)

private lemma accountsFor_add {α β : Type} {f : α ⊕ β → ι} (hf : Function.Injective f)
    {n : α → Option ℕ} {m : β → Option ℕ} {u v : Multiset (Token ι)}
    (hu : AccountsFor n (f ∘ Sum.inl) u) (hv : AccountsFor m (f ∘ Sum.inr) v) :
    AccountsFor (Sum.elim n m) f (u + v) := by
  constructor
  · rintro (a | b) s
    · rw [Multiset.count_add, hv.2 (f (.inl a)) s (fun _ h => by cases hf h), add_zero]
      exact hu.1 a s
    · rw [Multiset.count_add, hu.2 (f (.inr b)) s (fun _ h => by cases hf h), zero_add]
      exact hv.1 b s
  · intro x s h
    rw [Multiset.count_add, hu.2 _ s (fun a => h (.inl a)), hv.2 _ s (fun b => h (.inr b)),
      add_zero]

private lemma direct_accountsFor (p : Deriv Γ) (f : p.Wire → ι) (hf : Function.Injective f) :
    AccountsFor p.varOf f (tokens (direct p f)) := by
  induction p with
  | ax | one =>
    change Unit → ι at f
    constructor
    · rintro ⟨⟩ s
      cases s <;> simp [tokens, direct, Graph.point, hasEnd, Deriv.varOf]
    · intro x s h
      simp [tokens, direct, Graph.point, (h ()).symm]
  | ex s p ih =>
    rw [direct, tokens_exchange]
    exact ih f hf
  | or₀ _ p ih | or₁ _ p ih | or₂ p ih | ctr _ p ih =>
    simp only [direct, tokens, Graph.tokens_fork, Graph.empty, Graph.merge, Multiset.map_add,
      Multiset.map_zero, add_zero, zero_add, add_assoc]
    exact ih f hf
  | and p q ih ik | mix p q ih ik =>
    have h := accountsFor_add hf (ih (f ∘ Sum.inl) (hf.comp Sum.inl_injective))
      (ik (f ∘ Sum.inr) (hf.comp Sum.inr_injective))
    simp only [direct, tokens, Graph.tokens_fork, tokens_append, add_assoc, add_left_comm,
      add_comm] at h ⊢
    exact h

end

theorem I_count_token (p : Deriv Γ) [DecidableEq p.Wire] (x : p.Wire) (s : Bool) :
    (tokens (I p)).count (x, s) = (if hasEnd (p.varOf x) s then 1 else 0) :=
  (direct_accountsFor p id Function.injective_id).1 x s

def tys (l : List (Val ι)) : Seq := l.map Sigma.fst

def pack : (l : List (Val ι)) → Net ι (tys l)
  | [] => ()
  | v :: l => (v.2,pack l)

def vals : {Γ : Seq} → Net ι Γ → List (Val ι)
  | [], _ => []
  | A :: _, n => ⟨A,n.1⟩ :: vals n.2

@[simp] lemma vals_pack (l : List (Val ι)) : vals (pack l) = l := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (a :: ·) ih

lemma pack_vals (n : Net ι Γ) :
    (⟨_,pack (vals n)⟩ : Σ Δ, Net ι Δ) = ⟨Γ,n⟩ := by
  induction Γ with
  | nil => rfl
  | cons A Γ ih =>
    exact congrArg (fun x : Σ Δ, Net ι Δ =>
      (⟨A :: x.1,(n.1,x.2)⟩ : Σ Δ, Net ι Δ)) (ih n.2)

lemma vals_append (n : Net ι Γ) (k : Net ι Δ) :
    vals (Forest.append n k) = vals n ++ vals k := by
  induction Γ with
  | nil => rfl
  | cons A Γ ih => exact congrArg (List.cons (⟨A,n.1⟩ : Val ι)) (ih n.2)

def Built (n : Net ι Γ) : Prop := ∃ p : Deriv Γ, ∃ f : p.Wire → ι, annotate p f = n

def Build (l : List (Val ι)) := Built (pack l)

lemma build_vals (n : Net ι Γ) : Build (vals n) ↔ Built n :=
  iff_of_eq (congrArg (fun x : Σ Δ, Net ι Δ => Built x.2) (pack_vals n))

lemma swap_prefix (d : List (Val ι)) (x y : Val ι) (l : List (Val ι)) :
    ∃ s : Swap (tys (d ++ x :: y :: l)) (tys (d ++ y :: x :: l)),
      Forest.exchange s (pack (d ++ x :: y :: l)) = pack (d ++ y :: x :: l) := by
  induction d with
  | nil => exact ⟨.here,rfl⟩
  | cons a d ih =>
    obtain ⟨s,e⟩ := ih
    exact ⟨.keep s,congrArg (Prod.mk a.2) e⟩

lemma Build.perm (h : Build l) (e : l.Perm m) : Build m := by
  suffices ∀ d, Build (d ++ l) → Build (d ++ m) from this [] h
  clear h
  induction e with
  | nil => exact fun _ a => a
  | cons x _ ih =>
    intro d
    simpa using ih (d ++ [x])
  | swap x y l =>
    rintro d ⟨p,f,r⟩
    obtain ⟨s,k⟩ := swap_prefix d y x l
    exact ⟨.ex s p,f,(congrArg (Forest.exchange s) r).trans k⟩
  | trans _ _ a b => exact fun d h => b d (a d h)

abbrev FG (A : Formula) := (toFm A).toGraph

def truth (i : ι) : Val ι := ⟨top,(Expansion.one i : Expansion ι)⟩

lemma build_one (i : ι) : Build [truth i] := ⟨.one,fun _ => i,rfl⟩

@[simp] lemma toks_truth (i : ι) : (truth i).toks = {(i,false)} := by
  simp [Perm.Val.toks,truth,extract,Expansion.one,collect_one,point,support]

def atom (a : ℕ) (s : Bool) (i : ι) : Val ι :=
  ⟨lit a s, (Expansion.one i : Expansion ι)⟩

lemma build_ax (a : ℕ) (i : ι) : Build [atom a false i,atom a true i] :=
  ⟨.ax a,fun _ => i,rfl⟩

lemma Build.mix (h : Build l) (k : Build m) : Build (l ++ m) := by
  obtain ⟨p,f,r⟩ := h
  obtain ⟨q,g,s⟩ := k
  have e : Built (Forest.append (pack l) (pack m)) :=
    ⟨.mix p q,Sum.elim f g,congrArg₂ Forest.append r s⟩
  simpa [vals_append] using (build_vals _).mpr e

lemma Build.tensor {a b : Val ι} (h : Build (a :: l)) (k : Build (b :: m)) :
    Build (andVal a b :: (l ++ m)) := by
  obtain ⟨p,f,r⟩ := h
  obtain ⟨q,g,s⟩ := k
  let join : Net ι (a.1 :: tys l) → Net ι (b.1 :: tys m) →
      Net ι (conj a.1 b.1 :: (tys l ++ tys m)) :=
    fun u w => (Expansion.one (u.1,w.1),Forest.append u.2 w.2)
  have e : Built (join (pack (a :: l)) (pack (b :: m))) :=
    ⟨.and p q,Sum.elim f g,congrArg₂ join r s⟩
  have z : vals (join (pack (a :: l)) (pack (b :: m))) =
      andVal a b :: (l ++ m) :=
    congrArg (List.cons (andVal a b)) (by rw [vals_append,vals_pack,vals_pack] :
      vals (Forest.append (pack l) (pack m)) = l ++ m)
  exact z ▸ (build_vals _).mpr e

lemma Build.ctr (c : Contractible A) (a b : Tree ι A)
    (h : Build (⟨A,a⟩ :: ⟨A,b⟩ :: l)) : Build (⟨A,contract c a b⟩ :: l) := by
  obtain ⟨p,f,r⟩ := h
  exact ⟨.ctr c p,f,congrArg (fun n : Net ι (A :: A :: tys l) =>
    (contract c n.1 n.2.1,n.2.2)) r⟩

def left (a : Val ι) (B : Formula) : Val ι :=
  ⟨disj a.1 B,(OrTree.left a.2 : OrTree (Tree ι a.1) (Tree ι B))⟩

def right (A : Formula) (b : Val ι) : Val ι :=
  ⟨disj A b.1,(OrTree.right b.2 : OrTree (Tree ι A) (Tree ι b.1))⟩

def both (a b : Val ι) : Val ι := ⟨disj a.1 b.1,OrTree.both a.2 b.2⟩

lemma Build.left {a : Val ι} (B : Formula) (h : Build (a :: l)) : Build (left a B :: l) := by
  obtain ⟨p,f,r⟩ := h
  exact ⟨.or₀ B p,f,congrArg (fun n : Net ι (a.1 :: tys l) =>
    ((OrTree.left n.1 : OrTree _ (Tree ι B)),n.2)) r⟩

lemma Build.right {b : Val ι} (A : Formula) (h : Build (b :: l)) : Build (right A b :: l) := by
  obtain ⟨p,f,r⟩ := h
  exact ⟨.or₁ A p,f,congrArg (fun n : Net ι (b.1 :: tys l) =>
    ((OrTree.right n.1 : OrTree (Tree ι A) _),n.2)) r⟩

lemma Build.both {a b : Val ι} (h : Build (a :: b :: l)) : Build (both a b :: l) := by
  obtain ⟨p,f,r⟩ := h
  exact ⟨.or₂ p,f,congrArg (fun n : Net ι (a.1 :: b.1 :: tys l) =>
    (OrTree.both n.1 n.2.1,n.2.2)) r⟩

/-- Vertex multiset and undirected edges, retaining the signs of the wires. -/
def graph (v : Val ι) := extract v.1 v.2

def bag (l : List (Val ι)) := (l.map Perm.Val.toks).sum

def Link (l : List (Val ι)) (x y : Token ι) := ∃ a ∈ l, (graph a).Linked x y

variable {x y : Token ι}

@[simp] lemma bag_nil : bag ([] : List (Val ι)) = 0 := rfl
@[simp] lemma bag_cons (v : Val ι) (l : List (Val ι)) : bag (v :: l) = v.toks + bag l := rfl
@[simp] lemma bag_append (l m : List (Val ι)) : bag (l ++ m) = bag l + bag m := by
  simp [bag]

lemma bag_mem : x ∈ bag l ↔ ∃ a ∈ l, x ∈ a.toks := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

lemma bag_perm (e : l.Perm m) : bag l = bag m := (e.map _).sum_eq

lemma link_perm (e : l.Perm m) : Link l x y ↔ Link m x y := by
  simp only [Link,e.mem_iff]

@[simp] lemma link_cons : Link (v :: l) x y ↔ (graph v).Linked x y ∨ Link l x y := by
  simp [Link]

@[simp] lemma link_append : Link (l ++ m) x y ↔ Link l x y ∨ Link m x y := by
  simp only [Link,List.mem_append]
  grind

lemma graph_closed (v : Val ι) : (graph v).Closed := extract_closed _ _

lemma link_mem (h : (graph v).Linked x y) : x ∈ v.toks ∧ y ∈ v.toks :=
  h.elim (fun e => graph_closed v e) (fun e => (graph_closed v e).symm)

lemma Link.mem (h : Link l x y) : x ∈ bag l ∧ y ∈ bag l := by
  obtain ⟨v,hv,e⟩ := h
  exact ⟨bag_mem.mpr ⟨v,hv,(link_mem e).1⟩,bag_mem.mpr ⟨v,hv,(link_mem e).2⟩⟩

lemma bag_vals (n : Net ι Γ) : bag (vals n) = tokens (E n) := by
  induction Γ with
  | nil => rfl
  | cons A Γ ih => exact congrArg ((extract A n.1).support + ·) (ih n.2)

lemma graph_and (a b : Val ι) : graph (andVal a b) = fork true (graph a) (graph b) := by
  simp only [graph,andVal,extract,Expansion.one,collect_one]

@[simp] lemma toks_and (a b : Val ι) : (andVal a b).toks = a.toks + b.toks := by
  change (graph _).support = _
  rw [graph_and,support_fork]
  rfl

lemma graph_atom (a : ℕ) (s : Bool) (i : ι) : graph (atom a s i) = point i s := by
  simp only [graph,atom,extract,Expansion.one,collect_one]

@[simp] lemma toks_atom (a : ℕ) (s : Bool) (i : ι) : (atom a s i).toks = {(i,s)} := by
  change (graph _).support = _
  rw [graph_atom]
  simp [support,point]

@[simp] lemma toks_left (a : Val ι) (B : Formula) : (left a B).toks = a.toks := by
  change (fork false (graph a) empty).support = _
  rw [support_fork,support_empty,add_zero]
  rfl

@[simp] lemma toks_right (A : Formula) (b : Val ι) : (right A b).toks = b.toks := by
  change (fork false empty (graph b)).support = _
  rw [support_fork,support_empty,zero_add]
  rfl

@[simp] lemma toks_both (a b : Val ι) : (both a b).toks = a.toks + b.toks :=
  support_fork false (graph a) (graph b)

lemma graph_ctr (c : Contractible A) (a b : Tree ι A) :
    graph ⟨A,contract c a b⟩ = (extract A a).merge (extract A b) := by
  cases c <;> exact Graph.collect_add _ _ _

@[simp] lemma toks_ctr (c : Contractible A) (a b : Tree ι A) :
    Perm.Val.toks (ι := ι) ⟨A,contract c a b⟩ = (extract A a).support + (extract A b).support := by
  change (graph _).support = _
  rw [graph_ctr,support_merge]

lemma relabel_direct (e : ι → κ) (p : Deriv Γ) (f : p.Wire → ι) :
    Forest.map (fun _ => Graph.rename e) (direct p f) = direct p (e ∘ f) := by
  induction p with
  | ax | one => rfl
  | ex s p ih =>
    change p.Wire → ι at f
    exact (Forest.map_exchange _ s (direct p f)).trans (congrArg (Forest.exchange s) (ih f))
  | or₀ _ p ih | or₁ _ p ih | or₂ p ih | ctr _ p ih =>
    change p.Wire → ι at f
    simp only [direct]
    erw [← ih f]
    simp only [Forest.map, rename_fork]
    first | rfl | simp [Graph.merge, Graph.rename]; rfl
  | and p q ih ik =>
    change p.Wire ⊕ q.Wire → ι at f
    simp only [direct]
    erw [← ih (f ∘ Sum.inl), ← ik (f ∘ Sum.inr)]
    simp only [Forest.map, rename_fork, Forest.map_append]
    rfl
  | mix p q ih ik => rw [direct, direct, Forest.map_append, ih, ik]; rfl

lemma tokens_rename (f : ι → κ) (g : CP ι Γ) :
    tokens (Forest.map (fun _ => Graph.rename f) g) =
      (tokens g).map (Prod.map f id) := by
  induction Γ with
  | nil => simp [tokens]
  | cons A Γ ih =>
    simp only [Forest.map,tokens,Graph.rename,Multiset.map_add,Multiset.map_map,ih]
    rfl

lemma bag_annotate (p : Deriv Γ) (f : p.Wire → ι) :
    bag (vals (annotate p f)) = (tokens (I p)).map (Prod.map f id) := by
  rw [bag_vals,← direct_eq_extract,← tokens_rename,I,relabel_direct]
  rfl

lemma false_token (p : Deriv Γ) (w : p.Wire) : (w,false) ∈ tokens (I p) := by
  classical
  exact Multiset.count_pos.mp (by rw [I_count_token]; simp [hasEnd])

lemma injective_of_bag (p : Deriv Γ) (f : p.Wire → ι)
    (h : (bag (vals (annotate p f))).Nodup) : Function.Injective f := by
  rw [bag_annotate] at h
  intro u v e
  have k := Multiset.inj_on_of_nodup_map h _ (false_token p u)
    _ (false_token p v) (by simp [e])
  exact (Prod.mk.inj k).1

lemma mem_annotate (p : Deriv Γ) (f : p.Wire → ι) {i : ι} {s : Bool}
    (h : (i,s) ∈ bag (vals (annotate p f))) : i ∈ Set.range f := by
  rw [bag_annotate,Multiset.mem_map] at h
  obtain ⟨u,_,e⟩ := h
  exact ⟨u.1,congrArg Prod.fst e⟩

end PWS.LKStar.Units.Structural.Wide

namespace PWS.LKStar.Units.Structural.Wide

local instance : Policy := wide

open PWS.LKStar.Units.Structural.Perm (Val andVal)
open PWS.LKStar.Units.Formula Graph
open Ports (flip)

variable {ι : Type} {name : ι → Option ℕ} {A B : Formula}
  {l m k : List (Val ι)} {a b v : Val ι} {x y : Token ι}

/-- The label at each recorded leaf agrees with the wire name and sign. -/
def Labelled (name : ι → Option ℕ) (v : Val ι) : Prop :=
  ∀ (u : Token ι) (w : (FG v.1).V),
    (u,fmPath v.1 w) ∈ (graph v).vertices → (FG v.1).label w = unitLabel name u

/-- Closed under colour partners. -/
def Paired (name : ι → Option ℕ) (l : List (Val ι)) : Prop :=
  ∀ x ∈ bag l, (name x.1).isSome → flip x ∈ bag l

/-- The Annals prohibition of an induced matching on a nonempty union of pairs.
Only active tokens can occur in such a matching. -/
def NoMatching (l : List (Val ι)) : Prop :=
  ∀ U : Set (Token ι), U.Nonempty → (∀ u ∈ U, flip u ∈ U) →
    ¬ ∀ u ∈ U, ∃! v, v ∈ U ∧ Link l u v

/-- Local data on a forest. The type of names may also contain unused names. -/
structure Raw (name : ι → Option ℕ) (l : List (Val ι)) : Prop where
  distinct : (bag l).Nodup
  labels : ∀ v ∈ l, Labelled name v
  paired : Paired name l
  proper : ∀ ⦃u v⦄, Link l u v → u.1 ≠ v.1
  nice : NoMatching l

lemma Labelled.atom_name {i : ι} {n : ℕ} {s : Bool}
    (h : Labelled name (atom n s i)) : name i = some n := by
  have r : ((i,s),[]) ∈ (graph (atom n s i)).vertices := by rw [graph_atom]; simp [point]
  cases s
  · have eq : Atom.pos n = unitLabel name (i,false) := h _ () r
    cases e : name i <;> simp [unitLabel,e] at eq ⊢
    exact eq.symm
  · have eq : Atom.neg n = unitLabel name (i,true) := h _ () r
    cases e : name i <;> simp [unitLabel,e] at eq ⊢
    exact eq.symm

lemma Labelled.truth_name {i : ι} (h : Labelled name (truth i)) : name i = none := by
  have r : ((i,false),[]) ∈ (graph (truth i)).vertices := by simp [graph,truth,extract,point,Expansion.one,collect_one]
  have eq : Atom.one = unitLabel name (i,false) := h _ () r
  cases e : name i <;> simp [unitLabel,e] at eq ⊢

lemma Labelled.and_left (h : Labelled name (andVal a b)) : Labelled name a := by
  intro u w m
  apply h u (.inl w)
  rw [graph_and]
  exact left_record.mpr m

lemma Labelled.and_right (h : Labelled name (andVal a b)) : Labelled name b := by
  intro u w m
  apply h u (.inr w)
  rw [graph_and]
  exact right_record.mpr m

lemma Labelled.left (h : Labelled name (left a B)) : Labelled name a :=
  fun u w m => h u (.inl w) (left_record.mpr m)

lemma Labelled.right (h : Labelled name (right A b)) : Labelled name b :=
  fun u w m => h u (.inr w) (right_record.mpr m)

lemma Labelled.both (h : Labelled name (both a b)) : Labelled name a ∧ Labelled name b :=
  ⟨fun u w m => h u (.inl w) (left_record.mpr m),
   fun u w m => h u (.inr w) (right_record.mpr m)⟩

lemma Labelled.ctr {s t : Tree ι A} {c : Contractible A}
    (h : Labelled name ⟨A,contract c s t⟩) :
    Labelled name ⟨A,s⟩ ∧ Labelled name ⟨A,t⟩ := by
  unfold Labelled at h
  rw [graph_ctr] at h
  exact ⟨fun u w m => h u w (Multiset.mem_add.mpr (.inl m)),
         fun u w m => h u w (Multiset.mem_add.mpr (.inr m))⟩

lemma NoMatching.sub (h : NoMatching l)
    (e : ∀ u ∈ bag m, ∀ v ∈ bag m, Link m u v ↔ Link l u v) : NoMatching m := by
  intro U ne closed matched
  have sub (u) (hu : u ∈ U) : u ∈ bag m := by
    obtain ⟨v,⟨_,r⟩,_⟩ := matched u hu
    exact r.mem.1
  apply h U ne closed
  intro u hu
  obtain ⟨v,⟨hv,r⟩,un⟩ := matched u hu
  exact ⟨v,⟨hv,(e u (sub u hu) v (sub v hv)).mp r⟩,
    fun w t => un w ⟨t.1,(e u (sub u hu) w (sub w t.1)).mpr t.2⟩⟩

lemma Raw.sub (h : Raw name l) (nd : (bag m).Nodup) (lab : ∀ v ∈ m, Labelled name v)
    (p : Paired name m) (e : ∀ u ∈ bag m, ∀ v ∈ bag m, Link m u v ↔ Link l u v) : Raw name m :=
  ⟨nd,lab,p,fun u v r => h.proper ((e u r.mem.1 v r.mem.2).mp r),h.nice.sub e⟩

lemma Raw.same (h : Raw name l) (d : bag m = bag l) (lab : ∀ v ∈ m, Labelled name v)
    (e : ∀ u v, Link m u v ↔ Link l u v) : Raw name m :=
  h.sub (d.symm ▸ h.distinct) lab (by unfold Paired; rw [d]; exact h.paired)
    (fun u _ v _ => e u v)

lemma Raw.perm (h : Raw name l) (e : l.Perm m) : Raw name m :=
  h.same (bag_perm e.symm) (fun v hv => h.labels v (e.mem_iff.mpr hv))
    (fun _ _ => link_perm e.symm)

lemma Raw.tail (h : Raw name (v :: l)) : ∀ a ∈ l, Labelled name a :=
  fun a m => h.labels a (List.mem_cons_of_mem _ m)

lemma Raw.head (h : Raw name (v :: l)) : Labelled name v :=
  h.labels _ (List.mem_cons_self ..)

lemma Raw.unLeft (h : Raw name (left a B :: l)) : Raw name (a :: l) := by
  refine h.same (by simp) (List.forall_mem_cons.mpr ⟨h.head.left,h.tail⟩) ?_
  intro u v
  rw [link_cons,link_cons]
  change _ ↔ (fork false (graph a) empty).Linked u v ∨ _
  simp [linked_fork,show ¬ empty.Linked u v by simp [Linked,empty]]

lemma Raw.unRight (h : Raw name (right A b :: l)) : Raw name (b :: l) := by
  refine h.same (by simp) (List.forall_mem_cons.mpr ⟨h.head.right,h.tail⟩) ?_
  intro u v
  rw [link_cons,link_cons]
  change _ ↔ (fork false empty (graph b)).Linked u v ∨ _
  simp [linked_fork,show ¬ empty.Linked u v by simp [Linked,empty]]

lemma Raw.unBoth (h : Raw name (both a b :: l)) : Raw name (a :: b :: l) := by
  refine h.same (by simp [add_assoc]) (List.forall_mem_cons.mpr
    ⟨h.head.both.1,List.forall_mem_cons.mpr ⟨h.head.both.2,h.tail⟩⟩) ?_
  intro u v
  simp only [link_cons]
  change _ ↔ (fork false (graph a) (graph b)).Linked u v ∨ _
  simp [linked_fork,or_assoc]

lemma Raw.unCtr {s t : Tree ι A} {c : Contractible A}
    (h : Raw name (⟨A,contract c s t⟩ :: l)) : Raw name (⟨A,s⟩ :: ⟨A,t⟩ :: l) := by
  refine h.same ?_ (List.forall_mem_cons.mpr
    ⟨h.head.ctr.1,List.forall_mem_cons.mpr ⟨h.head.ctr.2,h.tail⟩⟩) ?_
  · rw [bag_cons,bag_cons,bag_cons,toks_ctr,add_assoc]
    rfl
  · intro u v
    simp only [link_cons,graph_ctr,linked_merge,or_assoc]
    rfl

lemma disj_add {s t : Multiset (Token ι)} (nd : (s + t).Nodup) (hs : x ∈ s) (ht : x ∈ t) :
    False := Multiset.disjoint_left.mp (Multiset.nodup_add.mp nd).2.2 hs ht

lemma Raw.restrict (h : Raw name k) (d : bag k = bag l + bag m)
    (lab : ∀ v ∈ l, Labelled name v) (p : Paired name l)
    (sub : ∀ u v, Link l u v → Link k u v)
    (back : ∀ u v, Link k u v → Link l u v ∨ u ∈ bag m ∨ v ∈ bag m) : Raw name l := by
  have nd := h.distinct
  rw [d] at nd
  refine h.sub (Multiset.nodup_add.mp nd).1 lab p ?_
  intro u hu v hv
  exact ⟨sub _ _,fun r => (back _ _ r).resolve_right
    (fun e => e.elim (disj_add nd hu) (disj_add nd hv))⟩

lemma Raw.mixTail (h : Raw name (l ++ m)) (closed : Paired name l) : Raw name m := by
  have d : bag (l ++ m) = bag m + bag l := by rw [bag_append,add_comm]
  have nd := h.distinct
  rw [d] at nd
  have p : Paired name m := by
    intro u hu live
    have e : u ∈ bag (l ++ m) := by rw [d]; exact Multiset.mem_add.mpr (.inl hu)
    have g := h.paired u e live
    rw [d] at g
    rcases Multiset.mem_add.mp g with v|v
    · exact v
    · exact False.elim (disj_add nd hu (by
        simpa using closed _ v live))
  exact h.restrict d (fun v hv => h.labels v (List.mem_append.mpr (.inr hv))) p
    (fun _ _ r => link_append.mpr (.inr r))
    (fun _ _ r => (link_append.mp r).elim (fun u => .inr (.inl u.mem.1)) Or.inl)

lemma Raw.cut (h : Raw name (andVal a b :: (l ++ m))) (p : Paired name (a :: l))
    (q : Paired name (b :: m)) : Raw name (a :: l) ∧ Raw name (b :: m) := by
  have d : bag (andVal a b :: (l ++ m)) = bag (a :: l) + bag (b :: m) := by
    simp only [bag_cons,bag_append,toks_and]
    ac_rfl
  have e (u v) : Link (andVal a b :: (l ++ m)) u v ↔
      Link (a :: l) u v ∨ Link (b :: m) u v ∨
      (u ∈ a.toks ∧ v ∈ b.toks) ∨ (v ∈ a.toks ∧ u ∈ b.toks) := by
    simp only [link_cons,graph_and,linked_fork,link_append,true_and]
    change ((_ ∨ _ ∨ (u ∈ a.toks ∧ v ∈ b.toks) ∨ (v ∈ a.toks ∧ u ∈ b.toks)) ∨ _) ↔ _
    tauto
  have lab := h.head
  constructor
  · refine h.restrict d (List.forall_mem_cons.mpr
      ⟨lab.and_left,fun v m => h.tail v (List.mem_append.mpr (.inl m))⟩) p
      (fun _ _ s => (e _ _).mpr (.inl s)) ?_
    intro u v r
    rcases (e u v).mp r with s|s|⟨_,t⟩|⟨_,t⟩
    · exact .inl s
    · exact .inr (.inl s.mem.1)
    · exact .inr (.inr (Multiset.mem_add.mpr (.inl t)))
    · exact .inr (.inl (Multiset.mem_add.mpr (.inl t)))
  · refine h.restrict (d.trans (add_comm _ _)) (List.forall_mem_cons.mpr
      ⟨lab.and_right,fun v m => h.tail v (List.mem_append.mpr (.inr m))⟩) q
      (fun _ _ s => (e _ _).mpr (.inr (.inl s))) ?_
    intro u v r
    rcases (e u v).mp r with s|s|⟨t,_⟩|⟨t,_⟩
    · exact .inr (.inl s.mem.1)
    · exact .inl s
    · exact .inr (.inl (Multiset.mem_add.mpr (.inl t)))
    · exact .inr (.inr (Multiset.mem_add.mpr (.inl t)))

/-- Different roots cannot share tokens, or contribute an edge across roots. -/
lemma Raw.unique (h : Raw name l) (m : a ∈ l) (n : b ∈ l)
    (ha : x ∈ a.toks) (hb : x ∈ b.toks) : a = b := by
  obtain ⟨p,q,rfl⟩ := List.append_of_mem m
  have k := h.perm (List.perm_middle)
  have d := k.distinct
  rcases List.mem_cons.mp ((List.perm_middle).mem_iff.mp n) with e|e
  · exact e.symm
  · exact (disj_add d ha (bag_mem.mpr ⟨b,e,hb⟩)).elim

lemma Raw.local_link (h : Raw name l) (m : a ∈ l) (n : b ∈ l)
    (ha : x ∈ a.toks) (hb : y ∈ b.toks) (r : Link l x y) : a = b := by
  obtain ⟨w,mw,e⟩ := r
  exact (h.unique m mw ha (link_mem e).1).trans (h.unique mw n (link_mem e).2 hb)

lemma Raw.nd (h : Raw name l) (m : a ∈ l) : a.toks.Nodup := by
  obtain ⟨p,q,rfl⟩ := List.append_of_mem m
  exact (Multiset.nodup_add.mp (h.perm List.perm_middle).distinct).1

lemma Raw.nodup (h : Raw name l) : l.Nodup := by
  suffices ∀ k : List (Val ι), (bag k).Nodup → k.Nodup from this l h.distinct
  intro k
  induction k with
  | nil => simp
  | cons v k ih =>
    intro nd
    refine List.nodup_cons.mpr ⟨?_,ih (Multiset.nodup_add.mp nd).2.1⟩
    intro m
    obtain ⟨u,hu⟩ := extract_nonempty v.1 v.2
    exact disj_add nd hu (bag_mem.mpr ⟨v,m,hu⟩)

end PWS.LKStar.Units.Structural.Wide

namespace PWS.LKStar.Units.Structural.Wide

local instance : Policy := wide

open PWS.LKStar.Units.Structural.Perm (Val andVal)
open PWS.LKStar.Units.Formula Graph
open Ports (flip)

variable {ι : Type} {name : ι → Option ℕ} {A B : Formula}
  {l m k : List (Val ι)} {a b v : Val ι} {x y : Token ι}

/-- The roots left after opening all disjunctions and splitting expansions. -/
def Literal (v : Val ι) : Prop := (∃ n s i, v = atom n s i) ∨ ∃ i, v = truth i
def Tensor (v : Val ι) : Prop := ∃ a b, v = andVal a b
def Frontier (l : List (Val ι)) := ∀ v ∈ l, Literal v ∨ Tensor v

def tensors (l : List (Val ι)) := {v ∈ l | Tensor v}

/-- Choose the two child trees of each tensor. Its other values are irrelevant. -/
noncomputable def kid (v : Val ι) (s : Bool) : Val ι := by
  classical
  exact if h : Tensor v then if s then h.choose_spec.choose else h.choose else v

lemma kids (h : Tensor v) : v = andVal (kid v false) (kid v true) := by
  simp only [kid,h,↓reduceDIte,Bool.false_eq_true,↓reduceIte]
  exact h.choose_spec.choose_spec

open Ports (Port ends)
abbrev Wing (ι : Type) := Port (Val ι)

noncomputable def wing (p : Wing ι) : Multiset (Token ι) := (kid p.1 p.2).toks

variable {p q : Wing ι}

lemma kid_toks (h : Tensor v) : v.toks = (kid v false).toks + (kid v true).toks :=
  (congrArg Perm.Val.toks (kids h)).trans (toks_and ..)

lemma wing_mem (hp : p ∈ ends (tensors l)) (m : x ∈ wing p) : x ∈ p.1.toks := by
  rw [kid_toks hp.2]
  rcases p with ⟨v,_|_⟩
  · exact Multiset.mem_add.mpr (.inl m)
  · exact Multiset.mem_add.mpr (.inr m)

lemma Raw.wing_unique (h : Raw name l) (hp : p ∈ ends (tensors l)) (hq : q ∈ ends (tensors l))
    (m : x ∈ wing p) (n : x ∈ wing q) : p = q := by
  have d := h.unique hp.1 hq.1 (wing_mem hp m) (wing_mem hq n)
  rcases p with ⟨v,s⟩
  rcases q with ⟨w,t⟩
  change v = w at d
  subst w
  have nd := h.nd hp.1
  change v.toks.Nodup at nd
  rw [kid_toks hp.2] at nd
  cases s <;> cases t
  · rfl
  · exact (disj_add nd m n).elim
  · exact (disj_add nd n m).elim
  · rfl

lemma wing_link (hp : p ∈ ends (tensors l)) (m : x ∈ wing p)
    (n : y ∈ wing (flip p)) : Link l x y := by
  refine ⟨p.1,hp.1,?_⟩
  have eq := (congrArg graph (kids hp.2)).trans (graph_and ..)
  rw [eq]
  rcases p with ⟨v,_|_⟩
  · exact .inl (across m n)
  · exact .inr (across n m)

/-- An undirected link between ports, witnessed by the two ends of a wire. -/
def WireLink (p q : Wing ι) : Prop := ∃ x ∈ wing p, flip x ∈ wing q

lemma wireLink_symm : ∀ ⦃p q : Wing ι⦄, WireLink p q → WireLink q p := by
  rintro p q ⟨x,a,b⟩
  exact ⟨flip x,b,by simpa⟩

/-- Choose one token at every participating port, using a single wire
for both directions of each matched link. -/
lemma choose_wires {S : Set (Val ι)} (ne : S.Nonempty)
    (m : Ports.Matched WireLink (ends S)) :
    ∃ u : Wing ι → Token ι, (∀ p ∈ ends S, u p ∈ wing p) ∧
      ∀ p ∈ ends S, ∃ q ∈ ends S, flip (u p) = u q := by
  classical
  obtain ⟨f,h⟩ := m
  obtain ⟨v,hv⟩ := ne
  obtain ⟨x,_,_⟩ := (h (v,false) hv).2.2.2
  let _ : Nonempty (Token ι) := ⟨x⟩
  have choices (p) (hp : p ∈ ends S) : ∃ t ∈ wing p, flip t ∈ wing (f p) := (h p hp).2.2.2
  choose! a ha hb using choices
  let pick : Wing ι → Wing ι := fun p => Classical.choose
    (show ({p,f p} : Set (Wing ι)).Nonempty from ⟨p,Or.inl rfl⟩)
  have pick_mem (p) : pick p = p ∨ pick p = f p := Classical.choose_spec
    (show ({p,f p} : Set (Wing ι)).Nonempty from ⟨p,Or.inl rfl⟩)
  have same (p) (hp : p ∈ ends S) : pick (f p) = pick p := by
    let leader (s : Set (Wing ι)) (d : s.Nonempty) := Classical.choose d
    have eq : ({f p,f (f p)} : Set (Wing ι)) = {p,f p} := by
      rw [(h p hp).2.1]
      ext z
      simp [or_comm]
    have k {U V} (d : U = V) (a : Set.Nonempty U) (b : Set.Nonempty V) :
        leader U a = leader V b := by subst V; rfl
    exact k eq ⟨f p,Or.inl rfl⟩ ⟨p,Or.inl rfl⟩
  let u := fun p => if pick p = p then a p else flip (a (f p))
  refine ⟨u,?_,?_⟩
  · intro p hp
    dsimp [u]
    split
    · exact ha p hp
    · have v := hb _ (h p hp).1
      rwa [(h p hp).2.1] at v
  · intro p hp
    obtain ⟨d,e,n,_⟩ := h p hp
    refine ⟨f p,d,?_⟩
    rcases pick_mem p with r|r
    · simp [u,same p hp,r,n.symm,e]
    · simp [u,same p hp,r,n]

/-- A second matching would give an induced matching in the sense of
Hughes, on the union of the chosen colour classes. -/
lemma Raw.free (h : Raw name l) : Ports.Free (tensors l) WireLink := by
  intro S d ne matchS
  obtain ⟨u,m,z⟩ := choose_wires ne matchS
  have ds {p : Wing ι} (a : p ∈ ends S) : p ∈ ends (tensors l) := d a
  let U := u '' ends S
  have un : U.Nonempty := by
    obtain ⟨v,hv⟩ := ne
    exact ⟨_,(v,false),hv,rfl⟩
  apply h.nice U un
  · rintro _ ⟨p,hp,rfl⟩
    obtain ⟨q,hq,e⟩ := z p hp
    exact ⟨q,hq,e.symm⟩
  · rintro _ ⟨p,hp,rfl⟩
    have a := m p hp
    have b := m (flip p) hp
    refine ⟨u (flip p),⟨⟨flip p,hp,rfl⟩,wing_link (ds hp) a b⟩,?_⟩
    rintro _ ⟨⟨q,hq,rfl⟩,e⟩
    have k := h.local_link (ds hq).1 (ds hp).1
      (wing_mem (ds hq) (m q hq)) (wing_mem (ds hp) a)
      (show Link l (u q) (u p) by
        obtain ⟨v,mv,r⟩ := e
        exact ⟨v,mv,r.symm⟩)
    rcases Ports.same_pair q p k with r|r
    · subst q
      exact (h.proper e rfl).elim
    · rw [r]

theorem Raw.split_ports (h : Raw name l) (ne : (tensors l).Nonempty) :
    Ports.Split (tensors l) WireLink :=
  Ports.matching_split (l.finite_toSet.subset (fun _ m => m.1)) ne wireLink_symm h.free

lemma partition {P : Token ι → Prop}
    (h : ∀ v ∈ l, (∀ u ∈ v.toks, P u) ∨ (∀ u ∈ v.toks, ¬ P u)) :
    ∃ r s, l.Perm (r ++ s) ∧ (∀ x ∈ bag r, P x) ∧ (∀ x ∈ bag s, ¬ P x) := by
  induction l with
  | nil => exact ⟨[],[],.nil,by simp⟩
  | cons v l ih =>
    obtain ⟨r,s,e,c,d⟩ := ih (fun w hw => h w (by simp [hw]))
    rcases h v (by simp) with a|a
    · exact ⟨v :: r,s,e.cons _,fun u m => (Multiset.mem_add.mp m).elim (a u) (c u),d⟩
    · exact ⟨r,v :: s,(e.cons _).trans List.perm_middle.symm,c,
        fun u m => (Multiset.mem_add.mp m).elim (a u) (d u)⟩

lemma paired_parts {P : Token ι → Prop} (h : Paired name k)
    (d : bag k = bag l + bag m) (f : ∀ x, P (flip x) ↔ P x)
    (a : ∀ x ∈ bag l, P x) (b : ∀ x ∈ bag m, ¬ P x) : Paired name l ∧ Paired name m := by
  unfold Paired at h
  rw [d] at h
  constructor
  · intro u m live
    have r := Multiset.mem_add.mp (h u (Multiset.mem_add.mpr (.inl m)) live)
    exact r.resolve_right (fun n => b _ n ((f u).mpr (a u m)))
  · intro u m live
    have r := Multiset.mem_add.mp (h u (Multiset.mem_add.mpr (.inr m)) live)
    exact r.resolve_left (fun n => b _ m ((f u).mp (a _ n)))

lemma Literal.mono (h : Literal v) (P : Token ι → Prop) :
    (∀ u ∈ v.toks, P u) ∨ (∀ u ∈ v.toks, ¬ P u) := by
  rcases h with ⟨n,s,i,rfl⟩|⟨i,rfl⟩ <;> simp [Classical.em]

/-- After opening one conjunction, all other roots can be assigned
intact to one premise, and both premises are closed under colour mates. -/
theorem split_tensor (h : Raw name l) (f : Frontier l) (ne : (tensors l).Nonempty) :
    ∃ a b r s, l.Perm (andVal a b :: (r ++ s)) ∧ Raw name (a :: r) ∧ Raw name (b :: s) := by
  obtain ⟨v,hv,c,opp,mono,links⟩ := h.split_ports ne
  let P := fun x => ∃ p ∈ ends (tensors l), c p = c (v,false) ∧
    (x ∈ wing p ∨ flip x ∈ wing p)
  have inv (x) : P (flip x) ↔ P x := by simp only [P,Ports.flip_flip,or_comm]
  have checkPort {p : Wing ι} (hp : p ∈ ends (tensors l)) {x : Token ι} (m : x ∈ wing p) :
      P x ↔ c p = c (v,false) := by
    constructor
    · rintro ⟨q,hq,e,u|u⟩
      · exact (congrArg c (h.wing_unique hp hq m u)).trans e
      · exact (links p hp q hq ⟨x,m,u⟩).trans e
    · exact fun e => ⟨p,hp,e,.inl m⟩
  have mv : v ∈ l := hv.1
  obtain ⟨p,q,eq⟩ := List.append_of_mem mv
  have e : l.Perm (v :: (p ++ q)) := by rw [eq]; exact List.perm_middle
  have pair : (v :: (p ++ q)).Nodup := e.nodup_iff.mp h.nodup
  have sing (w : Val ι) (hw : w ∈ p ++ q) : (∀ u ∈ w.toks, P u) ∨ (∀ u ∈ w.toks, ¬ P u) := by
    have lw := e.mem_iff.mpr (List.mem_cons_of_mem v hw)
    rcases f w lw with j|j
    · exact j.mono P
    have nw : w ≠ v := fun z => (List.nodup_cons.mp pair).1 (z ▸ hw)
    have tw : w ∈ tensors l := ⟨lw,j⟩
    have all (x) (mx : x ∈ w.toks) : P x ↔ c (w,false) = c (v,false) := by
      rw [kid_toks j] at mx
      rcases Multiset.mem_add.mp mx with t|t
      · exact checkPort (p := (w,false)) tw t
      · rw [mono w tw nw]
        exact checkPort (p := (w,true)) tw t
    by_cases k : c (w,false) = c (v,false)
    · exact .inl (fun x m => (all x m).mpr k)
    · exact .inr (fun x m t => k ((all x m).mp t))
  obtain ⟨r,s,pm,pr,ps⟩ := partition sing
  have fin : l.Perm (andVal (kid v false) (kid v true) :: (r ++ s)) :=
    (e.trans (pm.cons v)).trans (by rw [← kids hv.2])
  have d := h.perm fin
  have dd : bag (andVal (kid v false) (kid v true) :: (r ++ s)) =
      bag (kid v false :: r) + bag (kid v true :: s) := by
    simp only [bag_cons,bag_append,toks_and]
    ac_rfl
  have pa := paired_parts d.paired dd inv
    (fun x m => (Multiset.mem_add.mp m).elim
      (fun m => (checkPort (p := (v,false)) hv m).mpr rfl) (pr x))
    (fun x m => (Multiset.mem_add.mp m).elim
      (fun m z => opp ((checkPort (p := (v,true)) hv m).mp z).symm) (ps x))
  exact ⟨_,_,r,s,fin,d.cut pa.1 pa.2⟩

end PWS.LKStar.Units.Structural.Wide

namespace PWS.LKStar.Units.Structural.Wide

local instance : Policy := wide

open PWS.LKStar.Units.Structural.Perm (Val andVal)
open PWS.LKStar.Units.Formula Graph
open Ports (flip)

variable {ι : Type} {name : ι → Option ℕ} {A B : Formula}
  {l m k : List (Val ι)} {a b v : Val ι} {x y : Token ι}

/-- Formula rank charged once to each token of the current root. -/
def rank : Formula → ℕ
  | .lit .. | .top | .bot => 1
  | .conj a b | .disj a b => rank a + rank b + 1

lemma rank_pos (a : Formula) : 0 < rank a := by cases a <;> simp [rank]

def weight (v : Val ι) := v.toks.card * rank v.1 + (v.toks.card - 1)

def cost (l : List (Val ι)) := (l.map weight).sum

lemma toks_pos (v : Val ι) : 0 < v.toks.card :=
  Multiset.card_pos.mpr (by
    obtain ⟨x,h⟩ := extract_nonempty v.1 v.2
    intro e
    change x ∈ v.toks at h
    rw [e] at h
    simp at h)

lemma weight_pos (v : Val ι) : 0 < weight v :=
  Nat.add_pos_left (Nat.mul_pos (toks_pos _) (rank_pos _)) _

@[simp] lemma cost_cons (v : Val ι) (l : List (Val ι)) :
    cost (v :: l) = weight v + cost l := rfl

lemma cost_perm (h : l.Perm m) : cost l = cost m := (h.map _).sum_eq

lemma weight_left (a : Val ι) (B : Formula) : weight a < weight (left a B) := by
  have := toks_pos a
  simp only [weight,toks_left,show (left a B).1 = disj a.1 B from rfl,rank,Nat.mul_add,mul_one]
  omega

lemma weight_right (A : Formula) (b : Val ι) : weight b < weight (right A b) := by
  have := toks_pos b
  simp only [weight,toks_right,show (right A b).1 = disj A b.1 from rfl,rank,Nat.mul_add,mul_one]
  omega

lemma weight_both (a b : Val ι) : weight a + weight b < weight (both a b) := by
  have := toks_pos a
  simp only [weight,toks_both,Multiset.card_add,
    show (both a b).1 = disj a.1 b.1 from rfl,rank,Nat.mul_add,Nat.add_mul,mul_one]
  omega

lemma weight_ctr (c : Contractible A) (s t : Tree ι A) :
    weight ⟨A,s⟩ + weight ⟨A,t⟩ < weight ⟨A,contract c s t⟩ := by
  have hs := toks_pos (ι := ι) ⟨A,s⟩
  have ht := toks_pos (ι := ι) ⟨A,t⟩
  simp only [weight,toks_ctr,Multiset.card_add,Nat.add_mul]
  simp only [Perm.Val.toks] at *
  omega

lemma cost_and (a b : Val ι) (l m : List (Val ι)) :
    cost (a :: l) + cost (b :: m) < cost (andVal a b :: (l ++ m)) := by
  have e : weight a + weight b < weight (andVal a b) := by
    have := toks_pos a
    simp only [weight,toks_and,Multiset.card_add,
      show (andVal a b).1 = conj a.1 b.1 from rfl,rank,Nat.mul_add,Nat.add_mul,mul_one]
    omega
  have k : cost (l ++ m) = cost l + cost m := by simp [cost]
  simp only [cost_cons,k]
  omega

def Smaller (name : ι → Option ℕ) (l : List (Val ι)) : Prop :=
  ∀ m, cost m < cost l → Raw name m → m ≠ [] → Build m

lemma Smaller.perm (j : Smaller name l) (e : l.Perm m) : Smaller name m := by
  unfold Smaller at *
  rwa [← cost_perm e]

lemma reduce_ctr {s t : Tree ι A} {c : Contractible A}
    (h : Raw name (⟨A,contract c s t⟩ :: l)) (ih : Smaller name (⟨A,contract c s t⟩ :: l)) :
    Build (⟨A,contract c s t⟩ :: l) := by
  apply Build.ctr c s t
  apply ih _ _ h.unCtr (by simp)
  simp only [cost_cons]
  have := weight_ctr c s t
  omega

lemma reduce_head (h : Raw name (v :: l)) (ih : Smaller name (v :: l))
    (r : ¬ (Literal v ∨ Tensor v)) : Build (v :: l) := by
  rcases v with ⟨(⟨n,s⟩|_|_|⟨A,B⟩|⟨A,B⟩),t⟩
  · change Expansion ι at t
    obtain ⟨u,rfl⟩ := Perm.Bracket.ofExpansion t
    cases u with
    | leaf i => exact (r (.inl (.inl ⟨n,s,i,rfl⟩))).elim
    | node p q => exact reduce_ctr (ι := ι) (A := lit n s) (l := l) (c := .atom) (s := p.total) (t := q.total) h ih
  · change Expansion ι at t
    obtain ⟨u,rfl⟩ := Perm.Bracket.ofExpansion t
    cases u with
    | leaf i => exact (r (.inl (.inr ⟨i,rfl⟩))).elim
    | node p q =>
      exact reduce_ctr (ι := ι) (A := top) (l := l) (c := .truth rfl) (s := p.total) (t := q.total) h ih
  · exact Empty.elim t
  · change Expansion (Tree ι A × Tree ι B) at t
    obtain ⟨u,rfl⟩ := Perm.Bracket.ofExpansion t
    cases u with
    | leaf w => exact (r (.inr ⟨⟨A,w.1⟩,⟨B,w.2⟩,rfl⟩)).elim
    | node p q => exact reduce_ctr (ι := ι) (A := conj A B) (l := l) (c := .tensor) (s := p.total) (t := q.total) h ih
  · change OrTree (Tree ι A) (Tree ι B) at t
    cases t with
    | left x =>
      let a : Val ι := ⟨A,x⟩
      exact Build.left (a := a) B (ih (a :: l)
        (Nat.add_lt_add_right (weight_left a B) _) (Raw.unLeft (a := a) (B := B) h) (by simp))
    | right y =>
      let b : Val ι := ⟨B,y⟩
      exact Build.right (b := b) A (ih (b :: l)
        (Nat.add_lt_add_right (weight_right A b) _) (Raw.unRight (b := b) (A := A) h) (by simp))
    | both x y =>
      let a : Val ι := ⟨A,x⟩
      let b : Val ι := ⟨B,y⟩
      have e : cost (a :: b :: l) < cost (both a b :: l) := by
        simp only [cost_cons]
        have := weight_both a b
        omega
      exact Build.both (a := a) (b := b)
        (ih _ e (Raw.unBoth (a := a) (b := b) h) (by simp))

lemma pair_build (n : ℕ) (s : Bool) (i : ι) : Build [atom n s i,atom n (!s) i] := by
  cases s
  · exact build_ax n i
  · exact (build_ax n i).perm (List.Perm.swap _ _ _)

lemma pair_closed (n : ℕ) (s : Bool) (i : ι) : Paired name [atom n s i,atom n (!s) i] := by
  intro u hu _
  simp only [bag_cons,toks_atom,bag_nil,add_zero,Multiset.mem_add,Multiset.mem_singleton] at *
  rcases hu with rfl|rfl <;> simp [Ports.flip]

lemma literal_base (h : Raw name l) (ih : Smaller name l)
    (ne : l ≠ []) (all : ∀ v ∈ l, Literal v) : Build l := by
  obtain _|⟨v,l⟩ := l
  · contradiction
  rcases all v (by simp) with ⟨n,s,i,rfl⟩|⟨i,rfl⟩
  · have m : (i,s) ∈ bag (atom n s i :: l) := by simp
    have g := h.paired _ m (by simp [h.head.atom_name])
    have k : (i,!s) ∈ bag l := by simpa [Ports.flip] using g
    obtain ⟨v,hv,x⟩ := bag_mem.mp k
    have lt : ∃ n' s' i', v = atom n' s' i' := by
      refine (all v (List.mem_cons_of_mem _ hv)).resolve_right ?_
      rintro ⟨j,rfl⟩
      have e := (h.tail _ hv).truth_name
      rw [toks_truth,Multiset.mem_singleton] at x
      have d := (Prod.mk.inj x).1
      have g := h.head.atom_name
      rw [d,e] at g
      contradiction
    obtain ⟨n',s',i',rfl⟩ := lt
    rw [toks_atom,Multiset.mem_singleton] at x
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj x
    have e := Option.some.inj (h.head.atom_name.symm.trans (h.tail _ hv).atom_name)
    subst n'
    obtain ⟨p,q,rfl⟩ := List.append_of_mem hv
    have r : (atom n s i :: (p ++ atom n (!s) i :: q)).Perm
        ([atom n s i,atom n (!s) i] ++ (p ++ q)) := List.Perm.cons _ List.perm_middle
    have j := ih.perm r
    apply Build.perm _ r.symm
    by_cases z : p ++ q = []
    · rw [z,List.append_nil]
      exact pair_build _ _ _
    apply (pair_build n s i).mix
    apply j _ _ ((h.perm r).mixTail (pair_closed n s i)) z
    change cost (p ++ q) < weight (atom n s i) + (weight (atom n (!s) i) + cost (p ++ q))
    have := weight_pos (atom n s i)
    omega

  · by_cases z : l = []
    · subst l
      exact build_one i
    have closed : Paired name [truth i] := by
      intro u m
      simp only [bag_cons,bag_nil,add_zero,toks_truth,Multiset.mem_singleton] at m
      subst u
      simp [h.head.truth_name]
    exact (build_one i).mix (ih l (by rw [cost_cons]; have := weight_pos (truth i); omega)
      (h.mixTail (l := [truth i]) closed) z)

/-- Sequentialization uses only the structural conditions on a raw forest. -/
theorem build_of_raw (h : Raw name l) (ne : l ≠ []) : Build l := by
  suffices ∀ n, ∀ l : List (Val ι), cost l = n → Raw name l → l ≠ [] → Build l from
    this _ _ rfl h ne
  clear h ne
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro l e h ne
    have j : Smaller name l := fun m lt => ih (cost m) (lt.trans_eq e) m rfl
    by_cases f : Frontier l
    · by_cases tn : (tensors l).Nonempty
      · obtain ⟨a,b,r,s,pm,u,v⟩ := split_tensor h f tn
        have lt := cost_and a b r s
        have ja := j.perm pm
        exact ((ja _ (by omega : cost (a :: r) < _) u (by simp)).tensor
          (ja _ (by omega : cost (b :: s) < _) v (by simp))).perm pm.symm
      apply literal_base h j ne
      intro v m
      exact (f v m).resolve_right (fun g => tn ⟨v,m,g⟩)
    · unfold Frontier at f
      obtain ⟨v,n⟩ := not_forall.mp f
      obtain ⟨m,b⟩ := not_imp.mp n
      obtain ⟨p,q,rfl⟩ := List.append_of_mem m
      exact (reduce_head (h.perm List.perm_middle) (j.perm List.perm_middle) b).perm
        List.perm_middle.symm

/-- Labels are injective and their image consists of precisely the active wires. -/
theorem sequentialize {Γ : Seq} (n : Net ι Γ) (h : Raw name (vals n)) (ne : vals n ≠ []) :
    ∃ (p : Deriv Γ) (f : p.Wire → ι), Function.Injective f ∧ annotate p f = n ∧
      ∀ u ∈ bag (vals n), u.1 ∈ Set.range f := by
  obtain ⟨p,f,rfl⟩ := (build_vals n).mp (build_of_raw h ne)
  exact ⟨p,f,injective_of_bag _ _ h.distinct,rfl,fun u => mem_annotate p f⟩

theorem expansion_of_raw {Γ : Seq} (n : Net ι Γ) (h : Raw name (vals n))
    (ne : vals n ≠ []) (all : ∀ i, (i,false) ∈ bag (vals n)) : IsExpansionNet n := by
  obtain ⟨p,f,i,e,m⟩ := sequentialize n h ne
  have s : Function.Surjective f := fun w => m (w,false) (all _)
  exact ⟨p,Equiv.ofBijective f ⟨i,s⟩,e⟩

end PWS.LKStar.Units.Structural.Wide

namespace PWS.LKStar.Units.Structural.Wide

local instance : Policy := wide

open PWS.LKStar.Units.Structural.Perm (Val andVal)
open PWS.LKStar.Units.Formula Graph
open Ports (flip)

variable {ι : Type} {name : ι → Option ℕ} {A B : Formula}
  {l m k : List (Val ι)} {a b v : Val ι} {x y : Token ι}

open PWS.LKStar.Units.Structural.Perm (Addr NetAt PT ASeq)
open PWS.LKStar.Weak (Edge)
variable {N : NetAt ι} {S : Set ι} {z : Addr} {zs : List Addr}

/-- Occupied roots and tokens used in an addressed forest. -/
def rootsOf {V : Type} (F : Addr → Option V) := {z | F z ≠ none}
def Used (N : NetAt ι) (x : Token ι) := ∃ z, x ∈ Perm.toksAt N z
def targetOf (N : NetAt ι) : ASeq := fun z => (N z).map Sigma.fst

lemma used_iff : Used N x ↔ ∃ z a, N z = some a ∧ x ∈ a.toks := by
  constructor
  · rintro ⟨z,m⟩
    cases e : N z with
    | none => rw [Perm.toksAt_of_none e] at m; simp at m
    | some a => exact ⟨z,a,e,(Perm.toksAt_of_some e) ▸ m⟩
  · rintro ⟨z,a,e,m⟩
    exact ⟨z,(Perm.toksAt_of_some e).symm ▸ m⟩

open PWS.LKStar.Image (Legal)

structure Ready (name : ι → Option ℕ) (N : NetAt ι) : Prop where
  finite : (rootsOf N).Finite
  ne : (rootsOf N).Nonempty
  inc : Perm.Incomp N
  distinct : Perm.Distinct N Set.univ
  labels : ∀ z v, N z = some v → Labelled name v
  paired : ∀ u, Used N u → (name u.1).isSome → Used N (flip u)
  legal : Legal (Edge (Perm.E N))

def Enumerates {V : Type} (N : Addr → Option V) (zs : List Addr) : Prop :=
  zs.Nodup ∧ ∀ z, z ∈ zs ↔ N z ≠ none

lemma enumerate {V : Type} {N : Addr → Option V} (h : (rootsOf N).Finite) :
    ∃ zs, Enumerates N zs := by
  classical
  exact ⟨h.toFinset.toList,Finset.nodup_toList _,fun z => by simp [rootsOf]⟩

lemma Enumerates.nice (e : Enumerates N zs) (h : Perm.Incomp N) : Perm.Nice zs := by
  suffices ∀ l : List Addr, l.Nodup → (∀ z ∈ l, N z ≠ none) → Perm.Nice l from
    this zs e.1 (fun z m => (e.2 z).mp m)
  intro l
  induction l with
  | nil => exact fun _ _ => .nil
  | cons x l ih =>
    intro d m
    obtain ⟨n,g⟩ := List.nodup_cons.mp d
    obtain ⟨mx,r⟩ := List.forall_mem_cons.mp m
    refine .cons ?_ (ih g r)
    intro y my
    exact ⟨fun eq => n ((h _ _ mx (r y my) eq).symm ▸ my),
           fun eq => n ((h _ _ (r y my) mx eq) ▸ my)⟩

lemma packed_at (N : NetAt ι) (live : ∀ z ∈ zs, N z ≠ none) :
    zs.length = (tys (zs.filterMap N)).length ∧
    ∀ z ∈ zs, Perm.forestAt (fun A v => (⟨A,v⟩ : Val ι)) _ zs (pack (zs.filterMap N)) z = N z := by
  induction zs with
  | nil => exact ⟨rfl,by simp⟩
  | cons a zs ih =>
    obtain ⟨v,hv⟩ := Option.ne_none_iff_exists'.mp (live a (by simp))
    obtain ⟨len,t⟩ := ih (fun z m => live z (List.mem_cons_of_mem _ m))
    rw [List.filterMap_cons,hv]
    refine ⟨congrArg Nat.succ len,?_⟩
    intro z m
    change (if z = a then some v else Perm.forestAt _ _ zs (pack (zs.filterMap N)) z) = N z
    split
    · subst z; exact hv.symm
    · exact t z ((List.mem_cons.mp m).resolve_left (by assumption))

lemma Enumerates.pack_eq (e : Enumerates N zs) :
    zs.length = (tys (zs.filterMap N)).length ∧
    Perm.forestAt (fun A v => (⟨A,v⟩ : Val ι)) _ zs (pack (zs.filterMap N)) = N := by
  obtain ⟨d,h⟩ := packed_at N (fun z m => (e.2 z).mp m)
  refine ⟨d,funext fun z => ?_⟩
  by_cases m : z ∈ zs
  · exact h z m
  exact (Perm.forestAt_none _ d _ m).trans (not_not.mp (mt (e.2 z).mpr m)).symm

lemma member_at (h : a ∈ zs.filterMap N) : ∃ z ∈ zs, N z = some a :=
  List.mem_filterMap.mp h

lemma Enumerates.bag (e : Enumerates N zs) : x ∈ bag (zs.filterMap N) ↔ Used N x := by
  rw [bag_mem,used_iff]
  constructor
  · rintro ⟨v,hv,m⟩
    obtain ⟨z,_,k⟩ := member_at hv
    exact ⟨z,v,k,m⟩
  · rintro ⟨z,v,k,m⟩
    exact ⟨v,List.mem_filterMap.mpr ⟨z,(e.2 z).mpr (by simp [k]),k⟩,m⟩

lemma Enumerates.link (e : Enumerates N zs) :
    Link (zs.filterMap N) x y ↔ Edge (Perm.E N) x y := by
  constructor
  · rintro ⟨v,hv,m⟩
    obtain ⟨z,_,k⟩ := member_at hv
    exact ⟨z,graph v,by rw [Perm.E,k]; rfl,m⟩
  · rintro ⟨z,g,k,m⟩
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp k
    exact ⟨v,List.mem_filterMap.mpr ⟨z,(e.2 z).mpr (by simp [hv]),hv⟩,m⟩

lemma bag_distinct (d : Perm.Distinct N S) (n : zs.Nodup) :
    (bag (zs.filterMap N)).Nodup := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp n
    rw [List.filterMap_cons]
    cases e : N z with
    | none => exact ih nd
    | some v =>
      have a := d.nodup z
      rw [Perm.toksAt_of_some e] at a
      refine Multiset.nodup_add.mpr ⟨a,ih nd,Multiset.disjoint_left.mpr ?_⟩
      intro x hx k
      obtain ⟨w,mw,r⟩ := bag_mem.mp k
      obtain ⟨y,my,b⟩ := member_at mw
      have l := d.disj z y (fun eq => no (eq.symm ▸ my))
      rw [Perm.toksAt_of_some e,Perm.toksAt_of_some b] at l
      exact Multiset.disjoint_left.mp l hx r

lemma Ready.raw (h : Ready name N) (e : Enumerates N zs) : Raw name (zs.filterMap N) := by
  refine ⟨bag_distinct h.distinct e.1,?_,fun u m live => e.bag.mpr (h.paired u (e.bag.mp m) live),
    fun _ _ m => h.legal.proper (e.link.mp m),?_⟩
  · intro v hv
    obtain ⟨z,_,g⟩ := member_at hv
    exact h.labels z v g
  · intro U ne c m
    exact h.legal.nice U ne c (by simpa only [e.link] using m)

lemma target_incomp (h : Perm.Incomp N) : Perm.Incomp (targetOf N) := by
  simpa only [Perm.Incomp,targetOf,ne_eq,Option.map_eq_none_iff] using h

/-- Sequentialization with arbitrary addresses and an ambient set of wire labels. -/
theorem sequentialize_at (h : Ready name N) :
    ∃ (t : PT) (f : t.Wire → ι), Perm.Proves t (targetOf N) ∧
      Function.Injective f ∧ Perm.annotate t f = N ∧
      ∀ u, Used N u → u.1 ∈ Set.range f := by
  obtain ⟨zs,e⟩ := enumerate h.finite
  obtain ⟨d,k⟩ := e.pack_eq
  have nc := e.nice h.inc
  obtain ⟨p,f,i,r,m⟩ := sequentialize (pack (zs.filterMap N))
    (by rw [vals_pack]; exact h.raw e) (by
      rw [vals_pack]
      obtain ⟨z,hz⟩ := h.ne
      obtain ⟨v,hv⟩ := Option.ne_none_iff_exists'.mp hz
      exact List.ne_nil_of_mem (List.mem_filterMap.mpr ⟨z,(e.2 z).mpr hz,hv⟩))
  let t := Perm.toPT p zs
  let w := Perm.toPTWire p zs
  have a : Perm.annotate t (f ∘ w) = N := by
    rw [show Perm.annotate t (f ∘ w) = _ from Perm.annotate_toPT p d nc f,r,k]
  have b : t.concl = targetOf N := by
    funext z
    rw [← Perm.fst_annotate t (f ∘ w),a]; rfl
  refine ⟨t,f ∘ w,⟨Perm.wf_toPT p d nc,b,target_incomp h.inc⟩,i.comp w.injective,a,?_⟩
  rw [vals_pack] at m
  intro u
  rw [← e.bag,Set.range_comp,w.range_eq_univ,Set.image_univ]
  exact m u

theorem sequentialize_all (h : Ready name N) (all : ∀ i, Used N (i,false)) :
    ∃ (t : PT) (f : t.Wire ≃ ι), Perm.Proves t (targetOf N) ∧ Perm.annotate t f = N := by
  obtain ⟨t,f,p,i,e,m⟩ := sequentialize_at h
  have s : Function.Surjective f := fun w => m (w,false) (all _)
  exact ⟨t,Equiv.ofBijective f ⟨i,s⟩,p,e⟩


end PWS.LKStar.Units.Structural.Wide
