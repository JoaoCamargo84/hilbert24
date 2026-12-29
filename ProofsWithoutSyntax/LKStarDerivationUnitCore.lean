import ProofsWithoutSyntax.LKStarDerivationUnitRules

/-! # What a tensor deletes

After the two graphs of a tensor have been joined, the lifting condition
can fail, because one of the two sides of the new conjunction may be
blank. The greatest liftable part of the joined figure is then the figure
of the ordinary tensor of the two proofs. If both sides are present the
whole figure is liftable and nothing is deleted. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Derivation

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open PWS.LKStar.Units.Structural.Compound Cell
open PWS.LKStar.Units.Structural.Gentzen
open PWS.LKStar.Gentzen (Shuffle)
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)

variable {A B : Figure ℕ} {C : Formula} {g h : Graph ℕ} {gs hs ks : List (Graph ℕ)}
  {u v w : Token ℕ} {L M : Seq} {l m k : Rows} {x y z : Slot} {K J : Set ℕ}

/-- The drawings are typed by the sequent, and no token is used twice. -/
structure Fit (L : Seq) (gs : List (Graph ℕ)) : Prop where
  typed : ∃ name : ℕ → Option ℕ, ∀ (k : ℕ) (B : Formula) (g : Graph ℕ),
    L[k]? = some B → gs[k]? = some g → Weak.Typed name B g
  len : gs.length = L.length
  nd : (gs.map support).sum.Nodup

/-- After restriction to K every single formula has the lifting property. -/
def Good (L : Seq) (gs : List (Graph ℕ)) (K : Set ℕ) : Prop :=
  ∀ (k : ℕ) (B : Formula) (g : Graph ℕ), L[k]? = some B → gs[k]? = some g → Weak.Skew B (keep K g)

lemma one_slot (n : (gs.map support).sum.Nodup) {j k : ℕ} (a : gs[j]? = some g)
    (b : gs[k]? = some h) (c : u ∈ g.support) (d : u ∈ h.support) : j = k := by
  have far {gs : List (Graph ℕ)} {k : ℕ} {h : Graph ℕ} (b : gs[k]? = some h)
      (d : u ∈ h.support) : u ∈ (gs.map support).sum :=
    Multiset.mem_of_le (List.single_le_sum (by simp) _
      (List.mem_map_of_mem (List.mem_of_getElem? b))) d
  induction gs generalizing j k with
  | nil => simp at a
  | cons e gs i =>
    rw [List.map_cons,List.sum_cons,Multiset.nodup_add] at n
    cases j with
    | zero =>
      cases k with
      | zero => rfl
      | succ k =>
        obtain rfl := Option.some.inj a
        exact (Multiset.disjoint_left.mp n.2.2 c (far (by simpa using b) d)).elim
    | succ j =>
      cases k with
      | zero =>
        obtain rfl := Option.some.inj b
        exact (Multiset.disjoint_left.mp n.2.2 d (far (by simpa using a) c)).elim
      | succ k =>
        have a' : gs[j]? = some g := by simpa using a
        have b' : gs[k]? = some h := by simpa using b
        rw [i n.2.1 a' b']

/-- The lifting condition on a set of colours can be tested formula by
formula. -/
theorem Named.lifts {F : A.V → Token ℕ} (d : Named A gs F) (f : Fit L gs) (K : Set ℕ) :
    A.Lifts L {a | (F a).1 ∈ K} ↔ Good L gs K := by
  obtain ⟨name,ty⟩ := f.typed
  constructor
  · rintro ⟨_,t⟩ k B g e e' u a m b adj
    obtain ⟨m,uk⟩ := keep_record.mp m
    obtain ⟨p,rfl⟩ := (d.range u).mp ⟨g,List.mem_of_getElem? e',mem_support.mpr ⟨_,m⟩⟩
    have s : A.spot p = (k,fmPath B a) := d.spot p _ ⟨g,e',m⟩
    obtain ⟨q,qk,r,n⟩ := t p uk (k,fmPath B b)
      (by rw [s]; exact ⟨rfl,B,e,a,b,rfl,rfl,adj⟩)
    obtain ⟨g',o,r⟩ := (d.adj p q).mp r
    obtain ⟨j,o⟩ := List.mem_iff_getElem?.mp o
    have lt : j < L.length := by
      rw [← f.len]; exact (List.getElem?_eq_some_iff.mp o).choose
    have c := (ty j L[j] g' (List.getElem?_eq_getElem lt) o).linked r
    obtain rfl := one_slot f.nd o e' c.1 (mem_support.mpr ⟨_,m⟩)
    obtain rfl := Option.some.inj (o.symm.trans e')
    obtain ⟨t',m'⟩ := mem_support.mp c.2
    obtain ⟨c',rfl,_⟩ := (ty j B g' e e').typed m'
    refine ⟨F q,c',keep_record.mpr ⟨m',qk⟩,keep_link.mpr ⟨r,uk,qk⟩,fun w => n ?_⟩
    rw [d.spot q (j,fmPath B c') ⟨g',e',m'⟩]
    exact ⟨rfl,B,e,c',b,rfl,rfl,w⟩
  · intro t
    refine ⟨fun a m b s => ?_,?_⟩
    · change (F b).1 ∈ K
      rw [← (d.same a b).mp s]; exact m
    · rintro a m ⟨n,s⟩ ⟨eq,B,e,p,q,hp,hq,adj⟩
      obtain ⟨g,e',r⟩ := d.here a
      rw [← hp] at r
      obtain ⟨v,c,o,link,far⟩ := t _ B g e e' (keep_record.mpr ⟨r,m⟩) q adj
      obtain ⟨o,vk⟩ := keep_record.mp o
      obtain ⟨b,rfl⟩ := (d.range v).mp ⟨g,List.mem_of_getElem? e',mem_support.mpr ⟨_,o⟩⟩
      refine ⟨b,vk,(d.adj a b).mpr ⟨g,List.mem_of_getElem? e',(keep_link.mp link).1⟩,?_⟩
      rw [d.spot b ((A.spot a).1,fmPath B c) ⟨g,e',o⟩]
      rintro ⟨_,B',e'',p',q',hp',hq',adj'⟩
      obtain rfl := Option.some.inj (e.symm.trans e'')
      obtain rfl := fmPath_injective B hp'
      obtain rfl := fmPath_injective B (hq'.trans hq.symm)
      exact far adj'

/-- The greatest liftable part is found among the sets of colours. -/
theorem Drawn.core (d : Drawn A gs) (f : Fit L gs) (ok : Good L gs K)
    (top : ∀ J, Good L gs J → J ⊆ K) : Drawn (A.core L) (gs.map (keep K)) := by
  obtain ⟨F,d⟩ := d
  have s : A.safe L = {a | (F a).1 ∈ K} := by
    apply Set.Subset.antisymm
    · rintro a ⟨T,t,m⟩
      let J : Set ℕ := {i | ∃ b ∈ T, (F b).1 = i}
      have e : {a | (F a).1 ∈ J} = T := by
        ext b
        constructor
        · rintro ⟨c,n,e⟩; exact t.1 c n b ((d.same c b).mpr e)
        · intro n; exact ⟨b,n,rfl⟩
      exact top J ((d.lifts f J).mp (e.symm ▸ t)) ⟨a,m,rfl⟩
    · exact Figure.safe_greatest ((d.lifts f K).mpr ok)
  have mem (a : A.V) : a ∈ A.safe L ↔ (F a).1 ∈ K := by rw [s]; rfl
  refine ⟨fun a => F a.1,d.inj.comp Subtype.val_injective,fun u => ?_,fun a b => ?_,
    fun a b => d.same a.1 b.1,?_⟩
  · constructor
    · rintro ⟨_,m,k⟩
      obtain ⟨g,m',rfl⟩ := List.mem_map.mp m
      obtain ⟨k,uk⟩ := keep_token.mp k
      obtain ⟨a,rfl⟩ := (d.range u).mp ⟨g,m',k⟩
      exact ⟨⟨a,(mem a).mpr uk⟩,rfl⟩
    · rintro ⟨a,rfl⟩
      obtain ⟨g,m,k⟩ := (d.range _).mpr ⟨a.1,rfl⟩
      exact ⟨_,List.mem_map_of_mem m,keep_token.mpr ⟨k,(mem a.1).mp a.2⟩⟩
  · refine (d.adj a.1 b.1).trans ⟨?_,?_⟩
    · rintro ⟨g,m,k⟩
      exact ⟨_,List.mem_map_of_mem m,keep_link.mpr ⟨k,(mem a.1).mp a.2,(mem b.1).mp b.2⟩⟩
    · rintro ⟨_,m,k⟩
      obtain ⟨g,m',rfl⟩ := List.mem_map.mp m
      exact ⟨g,m',(keep_link.mp k).1⟩
  · rintro a s ⟨_,m,k⟩
    obtain ⟨g,m',rfl⟩ := Option.map_eq_some_iff.mp ((List.getElem?_map ..).symm.trans m)
    exact d.spot a.1 s ⟨g,m',(keep_record.mp k).1⟩

/-! ## The tensor of two rows -/

lemma good_cons {B : Formula} : Good (B::L) (g::gs) K ↔ Weak.Skew B (keep K g) ∧ Good L gs K := by
  constructor
  · intro h
    exact ⟨h 0 B g rfl rfl,fun k C e a b => h (k+1) C e (by simpa using a) (by simpa using b)⟩
  · rintro ⟨h,t⟩ k C e a b
    cases k with
    | zero =>
      obtain rfl := Option.some.inj a
      obtain rfl := Option.some.inj b
      exact h
    | succ k => exact t k C e (by simpa using a) (by simpa using b)

lemma good_row : Good (ctx l) (l.map Cell.draw) K ↔ ∀ v ∈ l, Weak.Skew v.ty (keep K v.draw) := by
  induction l with
  | nil => simp [Good]
  | cons x l i => rw [ctx_cons,List.map_cons,good_cons,i,List.forall_mem_cons]

lemma draw_sum (l : Rows) : ((l.map Cell.draw).map support).sum = ends l := by
  induction l with
  | nil => rfl
  | cons x l i => rw [List.map_cons,List.map_cons,List.sum_cons,i,ends_cons]

/-- The list of drawings after the join and before the deletion. -/
def joint (x : Slot) (l : Rows) (y : Slot) (m : Rows) : List (Graph ℕ) :=
  fork true x.draw y.draw :: (l ++ m).map Cell.draw

lemma joint_nd (h : Sound (x::l)) (g : Sound (y::m))
    (d : Disjoint (ends (x::l)) (ends (y::m))) : ((joint x l y m).map support).sum.Nodup := by
  have n := (h.mix g d).nd
  rw [joint,List.map_cons,List.sum_cons,draw_sum,support_fork,ends_app]
  rw [ends_app,ends_cons,ends_cons] at n
  convert n using 1
  ac_rfl

lemma joint_fit (h : Sound (x::l)) (g : Sound (y::m))
    (d : Disjoint (ends (x::l)) (ends (y::m))) :
    Fit (conj x.ty y.ty :: ctx (l ++ m)) (joint x l y m) := by
  have n := joint_nd h g d
  obtain ⟨name,t⟩ := typed_row (h.mix g d)
  refine ⟨⟨name,?_⟩,by simp [joint],n⟩
  intro k B e a b
  cases k with
  | zero =>
    obtain rfl := Option.some.inj a
    obtain rfl := Option.some.inj b
    rw [joint,List.map_cons,List.sum_cons,Multiset.nodup_add] at n
    exact Weak.shape_and (t x (by simp)) (t y (by simp)) n.1
  | succ k =>
    have a : (ctx (l ++ m))[k]? = some B := by simpa using a
    have b : ((l ++ m).map Cell.draw)[k]? = some e := by simpa [joint] using b
    obtain ⟨v,o,rfl⟩ := Option.map_eq_some_iff.mp ((List.getElem?_map ..).symm.trans b)
    have a := (List.getElem?_map ..).symm.trans a
    rw [o] at a
    obtain rfl := Option.some.inj a
    have o := List.mem_of_getElem? o
    exact t v (by simp only [List.cons_append,List.mem_cons,List.mem_append] at o ⊢; tauto)

/-- The ordinary tensor keeps the greatest set of colours for which each
formula of its sequent has the lifting property. -/
theorem spin_keep (s : Spin x l y m z k) (h : Sound (x::l)) (g : Sound (y::m))
    (d : Disjoint (ends (x::l)) (ends (y::m))) :
    ∃ K, Good (conj x.ty y.ty :: ctx (l ++ m)) (joint x l y m) K ∧
      (∀ J, Good (conj x.ty y.ty :: ctx (l ++ m)) (joint x l y m) J → J ⊆ K) ∧
      (joint x l y m).map (keep K) = (z::k).map Cell.draw := by
  have lost {z : Slot} {k : Rows} {K : Set ℕ} (e : z = gap (conj x.ty y.ty))
      (v : Lost x l y m k K) : ∃ K, Good (conj x.ty y.ty :: ctx (l ++ m)) (joint x l y m) K ∧
      (∀ J, Good (conj x.ty y.ty :: ctx (l ++ m)) (joint x l y m) J → J ⊆ K) ∧
      (joint x l y m).map (keep K) = (z::k).map Cell.draw := by
    subst e
    have t (J : Set ℕ) : Good (conj x.ty y.ty :: ctx (l ++ m)) (joint x l y m) J ↔
        BothAway x l y m J := by
      rw [joint,good_cons,good_row,broken_skew h g d v.gap,List.forall_mem_append]
      have f : (∀ v ∈ l, Weak.Skew v.ty (keep J v.draw)) ↔ ∀ v ∈ l, Balanced J v :=
        forall_congr' fun v => forall_congr' fun b => accurate_row h v (List.mem_cons_of_mem x b) J
      have j : (∀ v ∈ m, Weak.Skew v.ty (keep J v.draw)) ↔ ∀ v ∈ m, Balanced J v :=
        forall_congr' fun v => forall_congr' fun b => accurate_row g v (List.mem_cons_of_mem y b) J
      rw [f,j,BothAway,ClosedAway,ClosedAway]
      tauto
    refine ⟨K,(t K).mpr v.closed,fun J o => v.greatest J ((t J).mp o),?_⟩
    rw [joint,List.map_cons,keep_fork,touch_empty h v.closed.1.1,touch_empty g v.closed.2.1,
      v.draw]
    rfl
  cases s with
  | join a b =>
    have o := h.tensor g d
    refine ⟨Set.univ,?_,fun _ _ => Set.subset_univ _,?_⟩
    · have e : joint (hit a) l (hit b) m =
          (hit (Perm.andVal a b) :: (l ++ m)).map Cell.draw := by
        rw [joint,List.map_cons]
        exact congrArg (· :: _) (graph_and a b).symm
      rw [e]
      exact good_row.mpr fun v n => (accurate_row o v n _).mpr (balanced_all v)
    · have e : keep Set.univ = (id : Graph ℕ → Graph ℕ) := funext keep_all
      rw [e,List.map_id,joint,List.map_cons]
      exact congrArg (· :: _) (graph_and a b).symm
  | left A q => exact lost rfl (lost_left h g d q)
  | right B q => exact lost rfl (lost_right h g d q)

lemma joint_fused : joint (x.rename even) (tag even l) (y.rename odd) (tag odd m) =
    fused x.draw y.draw (l.map Cell.draw) (m.map Cell.draw) := by
  rw [joint,fused,rename_draw,rename_draw,List.map_append,tagged_draw,tagged_draw]

theorem Drawn.tensor (d : Drawn A ((x::l).map Cell.draw)) (d' : Drawn B ((y::m).map Cell.draw))
    (h : Sound (x::l)) (g : Sound (y::m))
    (s : Spin (x.rename even) (tag even l) (y.rename odd) (tag odd m) z k) :
    Drawn ((A.fuse l.length B).core (conj x.ty y.ty :: (ctx l ++ ctx m)))
      ((z::k).map Cell.draw) := by
  have h' := h.tagged inj_even
  have g' := g.tagged inj_odd
  have o := apart (x::l) (y::m)
  obtain ⟨K,a,b,c⟩ := spin_keep s h' g' o
  have f : Fit (conj (x.rename even).ty (y.rename odd).ty :: ctx (tag even l ++ tag odd m))
      (joint (x.rename even) (tag even l) (y.rename odd) (tag odd m)) := joint_fit h' g' o
  have e := Drawn.fuse d d'
  rw [List.length_map,← joint_fused] at e
  rw [← c]
  have q : conj (x.rename even).ty (y.rename odd).ty :: ctx (tag even l ++ tag odd m) =
      conj x.ty y.ty :: (ctx l ++ ctx m) := by simp
  rw [q] at a b f
  exact e.core f a b

/-- If both sides of the conjunction are present the tensor deletes nothing. -/
theorem Drawn.whole (d : Drawn A ((x::l).map Cell.draw)) (d' : Drawn B ((y::m).map Cell.draw))
    (h : Sound (x::l)) (g : Sound (y::m)) (hx : x.val ≠ none) (hy : y.val ≠ none) :
    (A.fuse l.length B).Lifts (conj x.ty y.ty :: (ctx l ++ ctx m)) Set.univ := by
  cases x with
  | gap => exact absurd rfl hx
  | hit a =>
    cases y with
    | gap => exact absurd rfl hy
    | hit b =>
      have h' := h.tagged inj_even
      have g' := g.tagged inj_odd
      have o := apart (hit a::l) (hit b::m)
      have f : Fit (conj ((hit a).rename even).ty ((hit b).rename odd).ty ::
          ctx (tag even l ++ tag odd m))
          (joint ((hit a).rename even) (tag even l) ((hit b).rename odd) (tag odd m)) :=
        joint_fit h' g' o
      have e := Drawn.fuse d d'
      rw [List.length_map,← joint_fused] at e
      obtain ⟨F,e⟩ := e
      have q : conj ((hit a).rename even).ty ((hit b).rename odd).ty ::
          ctx (tag even l ++ tag odd m) =
          conj (hit a).ty (hit b).ty :: (ctx l ++ ctx m) := by simp
      rw [← q]
      have t := (e.lifts f Set.univ).mpr ?_
      · exact t
      have w := h'.tensor g' o
      have i : joint (hit (a.rename even)) (tag even l) (hit (b.rename odd)) (tag odd m) =
          (hit (Perm.andVal (a.rename even) (b.rename odd)) ::
            (tag even l ++ tag odd m)).map Cell.draw := by
        rw [joint,List.map_cons]
        exact congrArg (· :: _) (graph_and _ _).symm
      change Good _ (joint (hit (a.rename even)) (tag even l) (hit (b.rename odd)) (tag odd m)) _
      rw [i]
      exact good_row.mpr fun v n => (accurate_row w v n _).mpr (balanced_all v)

end PWS.LKStar.Units.Structural.Derivation
