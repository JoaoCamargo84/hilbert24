import ProofsWithoutSyntax.LKStarUnitCount
import ProofsWithoutSyntax.LKStarG6MFBalance

/-! G7c. Lists of expansion trees, including a single live name at truth.
The exchange and build arguments follow LKStarG6List. -/

namespace PWS.LKStar.Units.Image

open PWS.LKStar.Units.Perm (Val andVal)
open PWS.LKStar.Units.Formula Graph

variable {ι κ : Type} {Γ Δ : Seq} {A B : Formula}
  {l m : List (Val ι)} {v : Val ι}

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

def truth (i : ι) : Val ι := ⟨top,i⟩

lemma build_one (i : ι) : Build [truth i] := ⟨.one,fun _ => i,rfl⟩

@[simp] lemma toks_truth (i : ι) : (truth i).toks = {(i,false)} := by
  change (point i false).support = _
  simp [support,point]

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

end PWS.LKStar.Units.Image
