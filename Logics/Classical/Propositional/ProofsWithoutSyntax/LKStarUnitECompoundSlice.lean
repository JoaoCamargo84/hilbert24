import ProofsWithoutSyntax.LKStarUnitECompoundThin

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Compound

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val NetAt)

/-! ## Restriction calculates an actual subforest -/

open Cell
variable {ι : Type} {A B : Formula} {x y z : Cell ι} {K : Set ι} {l m : Row ι}

lemma slice_sum (a : AddCell x y z) (s : ∃ v, Slice K x v) (t : ∃ w, Slice K y w) :
    ∃ r, Slice K z r := by
  obtain ⟨v,g⟩ := s
  obtain ⟨w,h⟩ := t
  obtain ⟨r,b⟩ := AddCell.exists (g.spec.1.trans (a.types.1.trans h.spec.1.symm))
  exact ⟨r,.plus a b g h⟩

lemma slice_pair {a b : Val ι} (c : touches K (graph a) ↔ touches K (graph b))
    (s : ∃ v, Slice K (hit a) v) (t : ∃ w, Slice K (hit b) w) :
    ∃ r, Slice K (hit (Perm.andVal a b)) r := by
  obtain ⟨v,g⟩ := s
  obtain ⟨w,h⟩ := t
  change (keep K (hit a).draw).Active ↔ (keep K (hit b).draw).Active at c
  rw [← g.spec.2,← h.spec.2] at c
  cases v with
  | gap A =>
    cases w with
    | gap B =>
      have e : A = a.1 := g.spec.1
      have d : B = b.1 := h.spec.1
      subst A B
      exact ⟨_,.drop g h⟩
    | hit v => exact (inactive_empty (c.mpr (extract_nonempty v.1 v.2))).elim
  | hit u =>
    cases w with
    | gap => exact (inactive_empty (c.mp (extract_nonempty u.1 u.2))).elim
    | hit => exact ⟨_,.tensor g h⟩

theorem slice_hit (A : Formula) (s : Tree ι A) (d : Balanced K (hit ⟨A,s⟩)) :
    ∃ y, Slice K (hit ⟨A,s⟩) y := by
  induction A with
  | lit a b =>
    clear d
    change Expansion ι at s
    obtain ⟨q,rfl⟩ := Perm.Bracket.ofExpansion s
    induction q with
    | leaf i => exact ⟨_,.lit a b i⟩
    | node p q l r => exact slice_sum (AddCell.plus (lit a b) p.total q.total) l r
  | top =>
    clear d
    change Expansion ι at s
    obtain ⟨q,rfl⟩ := Perm.Bracket.ofExpansion s
    induction q with
    | leaf i => exact ⟨_,.one i⟩
    | node p q l r => exact slice_sum (AddCell.plus top p.total q.total) l r
  | bot => exact Empty.elim s
  | disj A B l r =>
    cases s with
    | left a =>
      obtain ⟨v,h⟩ := l a (by simpa only [Balanced,Cell.need,demands] using d)
      exact ⟨_,.par h (.gap B)⟩
    | right b =>
      obtain ⟨v,h⟩ := r b (by simpa only [Balanced,Cell.need,demands] using d)
      exact ⟨_,.par (.gap A) h⟩
    | both a b =>
      simp only [Balanced,Cell.need,demands,Set.mem_union] at d
      obtain ⟨v,h⟩ := l a (fun p m => d p (.inl m))
      obtain ⟨w,g⟩ := r b (fun p m => d p (.inr m))
      exact ⟨_,.par h g⟩
  | conj A B l r =>
    change Expansion (Tree ι A × Tree ι B) at s
    obtain ⟨q,rfl⟩ := Perm.Bracket.ofExpansion s
    induction q with
    | leaf w =>
      simp only [Balanced,Cell.need,demands,Set.mem_ofPred_eq,Perm.Bracket.total,
        Expansion.one,Multiset.mem_singleton] at d
      exact slice_pair (a:=⟨A,w.1⟩) (b:=⟨B,w.2⟩)
        (d _ ⟨w,rfl,.inl rfl⟩)
        (l w.1 (fun p m => d p ⟨w,rfl,.inr (.inl m)⟩))
        (r w.2 (fun p m => d p ⟨w,rfl,.inr (.inr m)⟩))
    | node p q i j =>
      simp only [Balanced,Cell.need,demands,Set.mem_ofPred_eq] at d i j
      exact slice_sum (AddCell.plus (conj A B) p.total q.total)
        (i (fun a ⟨w,m,k⟩ => d a ⟨w,Multiset.mem_add.mpr (.inl m),k⟩))
        (j (fun a ⟨w,m,k⟩ => d a ⟨w,Multiset.mem_add.mpr (.inr m),k⟩))

abbrev Slices (K : Set ι) := List.Forall₂ (Slice K)

theorem slices_exist (h : ∀ x ∈ l, Balanced K x) : ∃ m, Slices K l m := by
  induction l with
  | nil => exact ⟨_,.nil⟩
  | cons x l ih =>
    obtain ⟨m,a⟩ := ih (fun y e => h y (List.mem_cons_of_mem _ e))
    cases x with
    | gap A => exact ⟨_,.cons (.gap A) a⟩
    | hit v =>
      obtain ⟨y,b⟩ := slice_hit v.1 v.2 (h _ (by simp))
      exact ⟨_,.cons b a⟩

lemma Slices.types (s : Slices K l m) : ctx m = ctx l := by
  induction s with
  | nil => rfl
  | cons a _ ih => exact congrArg₂ List.cons a.spec.1 ih

lemma Slices.ends_eq (s : Slices K l m) :
    ends m = (ends l).filter (fun x => x.1 ∈ K) := by
  induction s with
  | nil => simp [ends,bag,live]
  | cons a _ ih => rw [ends_cons,ends_cons,a.spec.2,support_keep,ih,Multiset.filter_add]

lemma link_cell {u v : Token ι} : Link (live (x :: l)) u v ↔ x.draw.Linked u v ∨ Link (live l) u v := by
  cases x with
  | gap => simp [Cell.draw,Linked,Graph.empty]
  | hit => exact link_cons

lemma Slices.links (s : Slices K l m) (u v : Token ι) (a : u.1 ∈ K) (b : v.1 ∈ K) :
    Link (live m) u v ↔ Link (live l) u v := by
  induction s with
  | nil => rfl
  | cons e _ ih => rw [link_cell,link_cell,e.spec.2,keep_link,ih]; simp [a,b]

lemma Slices.labels {name : ι → Option ℕ} (s : Slices K l m)
    (lab : ∀ v ∈ live l, Labelled name v) : ∀ v ∈ live m, Labelled name v := by
  induction s with
  | nil => exact lab
  | @cons x y l m h _ ih =>
    have tail := ih (by cases x with
      | gap => exact lab
      | hit => exact fun v e => lab v (List.mem_cons_of_mem _ e))
    rcases y with B|⟨B,t⟩
    · exact tail
    refine List.forall_mem_cons.mpr ⟨?_,tail⟩
    have e := h.spec.2
    rcases x with A|⟨A,s⟩
    · change graph _ = keep K Graph.empty at e
      apply False.elim
      exact inactive_empty (e.trans (keep_empty K) ▸ (show (graph ⟨B,t⟩).Active from
        extract_nonempty B t))
    have k : B = A := h.spec.1
    subst B
    change graph _ = keep K (graph _) at e
    intro u w a
    rw [e] at a
    exact lab _ (List.mem_cons_self ..) u w (keep_record.mp a).1

def Prune (x : Cell ι) (l m : Row ι) := Slices (survivor x l) l m

theorem prune_exists (x : Cell ι) (l : Row ι) : ∃ m, Prune x l m :=
  slices_exist (survivor_greatest x l).1.2

lemma Prune.types (p : Prune x l m) : ctx m = ctx l := Slices.types p

lemma Prune.mem (p : Prune x l m) (u : Token ι) :
    u ∈ ends m ↔ u ∈ ends (x :: l) ∧ u.1 ∈ survivor x l := by
  rw [Slices.ends_eq p,Multiset.mem_filter,ends_cons,Multiset.mem_add]
  exact ⟨fun ⟨a,b⟩ => ⟨.inr a,b⟩,fun ⟨a,b⟩ =>
    ⟨a.resolve_left (fun t => (survivor_greatest x l).1.1 ⟨u,keep_token.mpr ⟨t,b⟩⟩),b⟩⟩

theorem Prune.raw (p : Prune x l m) (h : Sound (x :: l)) : ∃ name, Raw name (live m) := by
  obtain ⟨n,r⟩ := h.raw
  refine ⟨n,r.sub ?_ (Slices.labels p ?_) ?_ ?_⟩
  · change (ends m).Nodup
    rw [Slices.ends_eq p]
    have d := h.nd
    rw [ends_cons] at d
    exact (Multiset.nodup_add.mp d).2.1.filter _
  · cases x with
    | gap => exact r.labels
    | hit => exact r.tail
  · intro u t live
    obtain ⟨a,b⟩ := (p.mem u).mp t
    exact (p.mem _).mpr ⟨r.paired u a live,b⟩
  · intro u a v b
    have i := ((p.mem _).mp a).2
    have j := ((p.mem _).mp b).2
    rw [Slices.links p u v i j,link_cell]
    refine (or_iff_right ?_).symm
    intro e
    have cl : x.draw.Closed := by
      cases x with
      | gap => exact closed_empty
      | hit => exact graph_closed _
    exact (survivor_greatest x l).1.1 ⟨u,keep_token.mpr ⟨(PWS.LKStar.Image.closed_link cl e).1,i⟩⟩

end PWS.LKStar.Units.Structural.Compound
