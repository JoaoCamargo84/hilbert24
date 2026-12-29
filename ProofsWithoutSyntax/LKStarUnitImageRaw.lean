import ProofsWithoutSyntax.LKStarUnitImageList

namespace PWS.LKStar.Units.Image

open PWS.LKStar.Units.Perm (Val andVal)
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
  have r : ((i,false),[]) ∈ (graph (truth i)).vertices := by simp [graph,truth,extract,point]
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

end PWS.LKStar.Units.Image
