import ProofsWithoutSyntax.LKStarUnitImageSeq

namespace PWS.LKStar.Units.Image

open PWS.LKStar.Units.Perm (Val andVal)
open PWS.LKStar.Units.Formula Graph
open Ports (flip)

variable {ι : Type} {name : ι → Option ℕ} {A B : Formula}
  {l m k : List (Val ι)} {a b v : Val ι} {x y : Token ι}

open PWS.LKStar.Units.Perm (Addr NetAt PT ASeq)
open Weak (Edge)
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


end PWS.LKStar.Units.Image
