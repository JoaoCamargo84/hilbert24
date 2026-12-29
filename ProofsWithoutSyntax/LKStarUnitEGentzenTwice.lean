import ProofsWithoutSyntax.LKStarUnitEGentzenDye
import ProofsWithoutSyntax.LKStarUnitEGentzenAway
import ProofsWithoutSyntax.LKStarUnitECompoundCollapse

/-! Doubling one truth wire of a forest. The new wire j becomes a twin of i,
and erasing it gives the forest back. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Gentzen

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val)
open PWS.LKStar.Units.Structural.Compound Cell
open PWS.LKStar.Units.Structural.Weak.Full (FPT FProves FGood)
open PWS.LKStar.Gentzen (Shuffle)
open PWS.LKStar.Units.Structural.Atomic (grow glue)
open PWS.LKStar.Atomic (expand)
open Graft (dye tint)
open Elementary (Fresh)

variable {ι μ : Type} {i j k : ι} {A : Formula} {u : Token ι} {K : Set ι} {l m : Row ι}

/-! ## Trees -/

lemma keep_collect {α : Type} (K : Set ι) (s : Multiset α) (f : α → Graph ι) :
    keep K (collect s f) = collect s (fun a => keep K (f a)) := by
  induction s using Multiset.induction_on with
  | empty => simp [collect,keep]
  | cons a s ih => rw [collect_cons,keep_merge,ih,collect_cons]

lemma collect_congr {α : Type} {s : Multiset α} {f g : α → Graph ι} (h : ∀ a ∈ s, f a = g a) :
    collect s f = collect s g := by
  simp only [collect,Multiset.bind_congr (fun a m => congrArg Graph.vertices (h a m)),
    Multiset.bind_congr (fun a m => congrArg Graph.edges (h a m))]

lemma collect_after {α β : Type} (s : Multiset α) (g : α → β) (f : β → Graph ι) :
    collect (s.map g) f = collect s (fun a => f (g a)) := by
  simp only [collect,Multiset.bind_map]

lemma collect_nest {α β : Type} (s : Multiset α) (g : α → Multiset β) (f : β → Graph ι) :
    collect (s.bind g) f = collect s (fun a => collect (g a) f) := by
  simp only [collect,Multiset.bind_assoc]

lemma support_collect {α : Type} (s : Multiset α) (f : α → Graph ι) :
    (collect s f).support = s.bind (fun a => (f a).support) := by
  simp only [support,collect,Multiset.map_bind]

lemma exp_ext {α : Type} {s t : Expansion α} (h : s.terms = t.terms) : s = t := by
  cases s; cases t; cases h; rfl

lemma expand_terms (s : Expansion ι) (f : ι → Expansion μ) :
    (expand s f).terms = s.terms.bind (fun i => (f i).terms) := rfl

lemma panels_grow (f : ι → Expansion μ) (t : Tree ι A) (p : Multiset μ) :
    p ∈ panels A (grow f A t) ↔ ∃ q ∈ panels A t, p = q.bind (fun i => (f i).terms) := by
  induction A with
  | lit => exact ⟨False.elim,fun ⟨_,h,_⟩ => h⟩
  | bot => exact Empty.elim t
  | top => exact ⟨fun h => ⟨_,rfl,h⟩,by rintro ⟨_,rfl,h⟩; exact h⟩
  | disj A B ha hb =>
    cases t with
    | left => exact ha _
    | right => exact hb _
    | both a b =>
      refine (or_congr (ha a) (hb b)).trans ?_
      constructor
      · rintro (⟨q,m,e⟩|⟨q,m,e⟩)
        · exact ⟨q,.inl m,e⟩
        · exact ⟨q,.inr m,e⟩
      · rintro ⟨q,m|m,e⟩
        · exact .inl ⟨q,m,e⟩
        · exact .inr ⟨q,m,e⟩
  | conj A B ha hb =>
    constructor
    · rintro ⟨w,m,h⟩
      obtain ⟨v,k,rfl⟩ := Multiset.mem_map.mp m
      rcases h with h|h
      · obtain ⟨q,n,e⟩ := (ha _).mp h
        exact ⟨q,⟨v,k,.inl n⟩,e⟩
      · obtain ⟨q,n,e⟩ := (hb _).mp h
        exact ⟨q,⟨v,k,.inr n⟩,e⟩
    · rintro ⟨q,⟨v,m,h⟩,e⟩
      refine ⟨_,Multiset.mem_map.mpr ⟨v,m,rfl⟩,?_⟩
      exact h.imp (fun h => (ha _).mpr ⟨q,h,e⟩) (fun h => (hb _).mpr ⟨q,h,e⟩)

lemma literals_grow (f : ι → Expansion μ) (t : Tree ι A) (k : μ) :
    k ∈ literals A (grow f A t) ↔ ∃ i ∈ literals A t, k ∈ (f i).terms := by
  induction A with
  | lit => exact Multiset.mem_bind
  | bot => exact Empty.elim t
  | top => exact ⟨False.elim,fun ⟨_,h,_⟩ => h⟩
  | disj A B ha hb =>
    cases t with
    | left => exact ha _
    | right => exact hb _
    | both a b =>
      refine (or_congr (ha a) (hb b)).trans ?_
      constructor
      · rintro (⟨q,m,e⟩|⟨q,m,e⟩)
        · exact ⟨q,.inl m,e⟩
        · exact ⟨q,.inr m,e⟩
      · rintro ⟨q,m|m,e⟩
        · exact .inl ⟨q,m,e⟩
        · exact .inr ⟨q,m,e⟩
  | conj A B ha hb =>
    constructor
    · rintro ⟨w,m,h⟩
      obtain ⟨v,k,rfl⟩ := Multiset.mem_map.mp m
      rcases h with h|h
      · obtain ⟨q,n,e⟩ := (ha _).mp h
        exact ⟨q,⟨v,k,.inl n⟩,e⟩
      · obtain ⟨q,n,e⟩ := (hb _).mp h
        exact ⟨q,⟨v,k,.inr n⟩,e⟩
    · rintro ⟨q,⟨v,m,h⟩,e⟩
      refine ⟨_,Multiset.mem_map.mpr ⟨v,m,rfl⟩,?_⟩
      exact h.imp (fun h => (ha _).mpr ⟨q,h,e⟩) (fun h => (hb _).mpr ⟨q,h,e⟩)

/-- Growing by a map which fixes every wire of the tree does nothing. -/
lemma grow_same (f : ι → Expansion ι) (t : Tree ι A)
    (h : ∀ u ∈ (extract A t).support, f u.1 = .one u.1) : grow f A t = t := by
  have leaf (s : Expansion ι) (h : ∀ i ∈ s.terms, f i = .one i) : expand s f = s := by
    apply exp_ext
    rw [expand_terms,Multiset.bind_congr (g:=fun i => {i})
      (fun i m => congrArg Expansion.terms (h i m))]
    exact Multiset.bind_singleton _ _ |>.trans (Multiset.map_id _)
  induction A with
  | lit a b =>
    exact leaf t fun i m => h (i,b) (mem_support_collect.mpr ⟨i,m,by simp [support,point]⟩)
  | top => exact leaf t fun i m => h (i,false) (mem_support_collect.mpr ⟨i,m,by simp [support,point]⟩)
  | bot => exact Empty.elim t
  | disj A B ha hb =>
    cases t with
    | left a =>
      exact congrArg OrTree.left (ha a fun u m => h u (by
        change u ∈ (fork false _ Graph.empty).support
        rw [support_fork]; exact Multiset.mem_add.mpr (.inl m)))
    | right b =>
      exact congrArg OrTree.right (hb b fun u m => h u (by
        change u ∈ (fork false Graph.empty _).support
        rw [support_fork]; exact Multiset.mem_add.mpr (.inr m)))
    | both a b =>
      exact congrArg₂ OrTree.both
        (ha a fun u m => h u (by
          change u ∈ (fork false _ _).support
          rw [support_fork]; exact Multiset.mem_add.mpr (.inl m)))
        (hb b fun u m => h u (by
          change u ∈ (fork false _ _).support
          rw [support_fork]; exact Multiset.mem_add.mpr (.inr m)))
  | conj A B ha hb =>
    change Expansion (Tree ι A × Tree ι B) at t
    refine exp_ext ?_
    change Multiset.map _ t.terms = t.terms
    rw [Multiset.map_congr rfl (g:=id),Multiset.map_id]
    intro w m
    refine Prod.ext (ha w.1 fun u n => h u ?_) (hb w.2 fun u n => h u ?_)
    · exact mem_support_collect.mpr ⟨w,m,by rw [support_fork]; exact Multiset.mem_add.mpr (.inl n)⟩
    · exact mem_support_collect.mpr ⟨w,m,by rw [support_fork]; exact Multiset.mem_add.mpr (.inr n)⟩

/-! ## The doubling map -/

/-- The wire i becomes the two wires i and j. -/
def twice (i j k : ι) : Expansion ι := if k = i then Expansion.plus (.one i) (.one j) else .one k

lemma twice_self : (twice i j i).terms = {i,j} := by simp [twice,Expansion.plus,Expansion.one]
lemma twice_off (h : k ≠ i) : twice i j k = .one k := ite_eq_right h

lemma mem_twice {a b : ι} : b ∈ (twice i j a).terms ↔ b = a ∨ a = i ∧ b = j := by
  by_cases h : a = i
  · subst h; rw [twice_self]; simp
  · simp [twice_off h,Expansion.one,h]

/-- Erasing the new wire gives the old drawing. -/
lemma keep_twice (t : Tree ι A) (n : i ≠ j) (h : ∀ u ∈ (extract A t).support, u.1 ≠ j) :
    keep {j}ᶜ (extract A (grow (twice i j) A t)) = extract A t := by
  have leaf (s : Expansion ι) (b : Bool) (h : ∀ i ∈ s.terms, i ≠ j) :
      keep {j}ᶜ (collect (expand s (twice i j)).terms (fun k => point k b)) =
        collect s.terms (fun k => point k b) := by
    rw [expand_terms,collect_nest,keep_collect]
    refine collect_congr fun k m => ?_
    by_cases e : k = i
    · subst e
      rw [twice_self,keep_collect]
      simp only [Multiset.insert_eq_cons,collect_cons,keep_point]
      simp [n,collect,merge,point,Graph.empty]
    · simp [twice_off e,Expansion.one,h k m]
  induction A with
  | lit a b => exact leaf t b fun i m => h (i,b) (mem_support_collect.mpr ⟨i,m,by simp [support,point]⟩)
  | top => exact leaf t false fun i m => h (i,false) (mem_support_collect.mpr ⟨i,m,by simp [support,point]⟩)
  | bot => exact Empty.elim t
  | disj A B ha hb =>
    cases t with
    | left a =>
      change keep _ (fork false _ Graph.empty) = fork false _ Graph.empty
      rw [keep_fork,keep_empty,ha a fun u m => h u (by
        change u ∈ (fork false _ Graph.empty).support
        rw [support_fork]; exact Multiset.mem_add.mpr (.inl m))]
    | right b =>
      change keep _ (fork false Graph.empty _) = fork false Graph.empty _
      rw [keep_fork,keep_empty,hb b fun u m => h u (by
        change u ∈ (fork false Graph.empty _).support
        rw [support_fork]; exact Multiset.mem_add.mpr (.inr m))]
    | both a b =>
      change keep _ (fork false _ _) = fork false _ _
      rw [keep_fork,ha a fun u m => h u (by
        change u ∈ (fork false _ _).support
        rw [support_fork]; exact Multiset.mem_add.mpr (.inl m)),hb b fun u m => h u (by
        change u ∈ (fork false _ _).support
        rw [support_fork]; exact Multiset.mem_add.mpr (.inr m))]
  | conj A B ha hb =>
    change Expansion (Tree ι A × Tree ι B) at t
    change keep _ (collect (Multiset.map _ t.terms) _) = collect t.terms _
    rw [collect_after,keep_collect]
    refine collect_congr fun w m => ?_
    rw [keep_fork,ha w.1 fun u n => h u ?_,hb w.2 fun u n => h u ?_]
    · exact mem_support_collect.mpr ⟨w,m,by rw [support_fork]; exact Multiset.mem_add.mpr (.inr n)⟩
    · exact mem_support_collect.mpr ⟨w,m,by rw [support_fork]; exact Multiset.mem_add.mpr (.inl n)⟩

/-- The new ends copy those of the wire i. -/
def shadow (i j : ι) (s : Multiset (Token ι)) : Multiset (Token ι) :=
  (s.filter (fun u => u.1 = i)).map (fun u => (j,u.2))

lemma mem_shadow {s : Multiset (Token ι)} : u ∈ shadow i j s ↔ u.1 = j ∧ (i,u.2) ∈ s := by
  simp only [shadow,Multiset.mem_map,Multiset.mem_filter]
  constructor
  · rintro ⟨⟨a,b⟩,⟨m,rfl⟩,rfl⟩; exact ⟨rfl,m⟩
  · rintro ⟨rfl,m⟩; exact ⟨_,⟨m,rfl⟩,rfl⟩

lemma shadow_add (s t : Multiset (Token ι)) : shadow i j (s + t) = shadow i j s + shadow i j t := by
  simp [shadow]

lemma shadow_bind {α : Type} (s : Multiset α) (f : α → Multiset (Token ι)) :
    shadow i j (s.bind f) = s.bind (fun a => shadow i j (f a)) := by
  induction s using Multiset.induction_on with
  | empty => simp [shadow]
  | cons a s ih => rw [Multiset.cons_bind,shadow_add,ih,Multiset.cons_bind]

lemma ends_grow (t : Tree ι A) : (extract A (grow (twice i j) A t)).support =
    (extract A t).support + shadow i j (extract A t).support := by
  have leaf (s : Expansion ι) (b : Bool) :
      (collect (expand s (twice i j)).terms (fun k => point k b)).support =
        (collect s.terms (fun k => point k b)).support +
          shadow i j (collect s.terms (fun k => point k b)).support := by
    rw [expand_terms,collect_nest,support_collect,support_collect,shadow_bind,← Multiset.bind_add]
    refine Multiset.bind_congr fun k _ => ?_
    by_cases e : k = i
    · subst e
      rw [twice_self,support_collect]
      simp [support,point,shadow,Multiset.filter_singleton]
    · rw [twice_off e,support_collect]
      simp [Expansion.one,support,point,shadow,e]
  induction A with
  | lit a b => exact leaf t b
  | top => exact leaf t false
  | bot => exact Empty.elim t
  | disj A B ha hb =>
    cases t with
    | left a =>
      change (fork false _ Graph.empty).support = (fork false _ Graph.empty).support +
        shadow i j (fork false _ Graph.empty).support
      rw [support_fork,support_fork,ha a,shadow_add]
      simp [shadow]
    | right b =>
      change (fork false Graph.empty _).support = (fork false Graph.empty _).support +
        shadow i j (fork false Graph.empty _).support
      rw [support_fork,support_fork,hb b,shadow_add]
      simp [shadow]
    | both a b =>
      change (fork false _ _).support = (fork false _ _).support + shadow i j (fork false _ _).support
      rw [support_fork,support_fork,ha a,hb b,shadow_add]
      ac_rfl
  | conj A B ha hb =>
    change Expansion (Tree ι A × Tree ι B) at t
    change (collect (Multiset.map _ t.terms) _).support = (collect t.terms _).support +
      shadow i j (collect t.terms _).support
    rw [collect_after,support_collect,support_collect,shadow_bind,← Multiset.bind_add]
    refine Multiset.bind_congr fun w _ => ?_
    rw [support_fork,support_fork,ha w.1,hb w.2,shadow_add]
    ac_rfl

/-! ## Rows -/

/-- The wire i of every tree becomes i and j. -/
def double (i j : ι) (l : Row ι) : Row ι := l.map (dye (twice i j))

@[simp] lemma double_nil : double i j [] = [] := rfl
@[simp] lemma double_cons (x : Cell ι) : double i j (x :: l) = dye (twice i j) x :: double i j l := rfl
@[simp] lemma double_app : double i j (l ++ m) = double i j l ++ double i j m := List.map_append

@[simp] lemma double_ctx : ctx (double i j l) = ctx l := by
  simp only [ctx,double,List.map_map]
  exact List.map_congr_left fun x _ => Graft.dye_ty _ x

@[simp] lemma double_len : (double i j l).length = l.length := List.length_map _

lemma dye_same (x : Cell ι) (h : ∀ u ∈ x.draw.support, u.1 ≠ i) : dye (twice i j) x = x := by
  cases x with
  | gap => rfl
  | hit v => exact congrArg hit (Sigma.ext rfl (heq_of_eq (grow_same _ v.2 fun u m => twice_off (h u m))))

lemma double_same (h : ∀ u ∈ ends l, u.1 ≠ i) : double i j l = l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [ends_cons] at h
    rw [double_cons,dye_same x fun u m => h u (Multiset.mem_add.mpr (.inl m)),
      ih fun u m => h u (Multiset.mem_add.mpr (.inr m))]

lemma double_ends : ends (double i j l) = ends l + shadow i j (ends l) := by
  induction l with
  | nil => simp [ends,live,bag,shadow]
  | cons x l ih =>
    rw [double_cons,ends_cons,ends_cons,ih,shadow_add]
    have e : (dye (twice i j) x).draw.support = x.draw.support + shadow i j x.draw.support := by
      cases x with
      | gap => simp [dye,Cell.draw,shadow]
      | hit v => exact ends_grow v.2
    rw [e]
    ac_rfl

/-- The new row has no repeated end. -/
lemma double_fresh (h : (ends l).Nodup) (f : ∀ s, (j,s) ∉ ends l) :
    (ends (double i j l)).Nodup := by
  rw [double_ends,Multiset.nodup_add]
  refine ⟨h,?_,Multiset.disjoint_left.mpr fun {u} m n => ?_⟩
  · refine Multiset.Nodup.map_on (fun u m v n e => ?_) (h.filter _)
    have a := (Multiset.mem_filter.mp m).2
    have b := (Multiset.mem_filter.mp n).2
    exact Prod.ext (a.trans b.symm) (Prod.mk.inj e).2
  · obtain ⟨v,_,rfl⟩ := Multiset.mem_map.mp n
    exact f _ m

lemma double_cut (n : i ≠ j) (f : ∀ s, (j,s) ∉ ends l) :
    List.Forall₂ (fun x y => y.draw = keep {j}ᶜ x.draw) (double i j l) l := by
  induction l with
  | nil => exact .nil
  | cons x l ih =>
    rw [ends_cons] at f
    refine .cons ?_ (ih fun s m => f s (Multiset.mem_add.mpr (.inr m)))
    cases x with
    | gap => simp [dye,Cell.draw]
    | hit v =>
      refine (keep_twice v.2 n fun u m e => f u.2 ?_).symm
      exact Multiset.mem_add.mpr (.inl (by rw [← e]; exact m))

end PWS.LKStar.Units.Structural.Gentzen
