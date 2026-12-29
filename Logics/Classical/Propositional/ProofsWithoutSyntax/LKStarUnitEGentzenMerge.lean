import ProofsWithoutSyntax.LKStarUnitEGentzenTwice
import ProofsWithoutSyntax.LKStarUnitEGentzenTrim
import ProofsWithoutSyntax.LKStarUnitEGentzenPhase
import ProofsWithoutSyntax.LKStarUnitECopy

/-! One merge of two truth axioms is exactly the removal of one of two twin
vertices. This is the extra admissible move of LK*W, on proofs and on graphs. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Gentzen

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val NetAt)
open PWS.LKStar.Units.Structural.Compound Cell
open PWS.LKStar.Units.Structural.Weak.Full (FPT FProves FGood)
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK Signing Thins Twin Drop Copy Plain drop_copy
  colour_single)
open PWS.LKStar.Units.Structural.Image (FiniteRoots)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open PWS.LKStar.Gentzen (Shuffle)
open Graft (dye tint)
open Elementary (Fresh)

variable {Γ : ASeq} {zs : List Addr} {l m : Rows} {i j : ℕ} {a b : Code} {L M : Seq}
  {X Z : Annals Γ} {K : Set ℕ}

/-! ## The truth wire -/

/-- A wire with one end only lies over a truth leaf. -/
lemma lone_truth (s : Sound m) (n : (i,true) ∉ ends m) {v : Val ℕ} (h : v ∈ live m) {b : Bool}
    {w : (FG v.1).V} (r : ((i,b),fmPath v.1 w) ∈ (graph v).vertices) : (FG v.1).label w = .one := by
  obtain ⟨name,k⟩ := s.raw
  have e := k.labels v h _ _ r
  by_contra o
  have named : (name i).isSome := by
    cases c : name i with
    | none => exact (o (by rw [e]; simp [unitLabel,c])).elim
    | some => rfl
  have u : (i,b) ∈ bag (live m) := bag_mem.mpr ⟨v,h,record_token r⟩
  cases b with
  | true => exact n u
  | false => exact n (k.paired _ u named)

lemma lone_literal (s : Sound m) (n : (i,true) ∉ ends m) {v : Val ℕ} (h : v ∈ live m) :
    i ∉ literals v.1 v.2 := by
  intro k
  obtain ⟨b,w,o,r⟩ := literal_vertex k
  exact o (lone_truth s n h r)

lemma lone_panel (s : Sound m) (n : (i,true) ∉ ends m) (h : (i,false) ∈ ends m) :
    ∃ v ∈ live m, ∃ p ∈ panels v.1 v.2, i ∈ p := by
  obtain ⟨v,hv,t⟩ := bag_mem.mp h
  obtain ⟨p,r⟩ := mem_support.mp t
  obtain ⟨w,_,⟨_,q⟩|⟨_,_,p,mp,mi⟩⟩ := sorted r
  · exact (lone_literal s n hv q).elim
  · exact ⟨v,hv,p,mp,mi⟩

lemma lone_ne (h : (i,false) ∈ ends m) (f : ∀ s, (j,s) ∉ ends m) : i ≠ j := by
  rintro rfl; exact f _ h

/-- Without the new wire every literal and every family of twins is still met. -/
lemma double_meets (s : Sound m) (n : (i,true) ∉ ends m) (f : ∀ s, (j,s) ∉ ends m) {v : Val ℕ}
    (h : v ∈ live m) : Meets {j}ᶜ (tint (twice i j) v).2 := by
  have tok {u : Token ℕ} (t : u ∈ (extract v.1 v.2).support) : u.1 ≠ j := fun e =>
    f u.2 (bag_mem.mpr ⟨v,h,by rw [← e]; exact t⟩)
  constructor
  · intro k mk
    obtain ⟨k',mk',e⟩ := (literals_grow _ v.2 k).mp mk
    have ne : k' ≠ i := fun c => lone_literal s n h (c ▸ mk')
    rw [twice_off ne] at e
    obtain rfl : k = k' := Multiset.mem_singleton.mp e
    obtain ⟨b,w,_,r⟩ := literal_vertex mk'
    exact tok (record_token r)
  · intro p mp
    obtain ⟨q,mq,rfl⟩ := (panels_grow _ v.2 p).mp mp
    obtain ⟨k,mk⟩ := panel_nonempty mq
    exact ⟨k,Multiset.mem_bind.mpr ⟨k,mk,mem_twice.mpr (.inl rfl)⟩,tok (panel_token mq mk)⟩

lemma double_live : live (double i j m) = (live m).map (tint (twice i j)) := by
  induction m with
  | nil => rfl
  | cons x m ih =>
    cases x with
    | gap => exact ih
    | hit v => exact congrArg (List.cons _) ih

/-! ## The graphs -/

lemma used_ends {N : NetAt ℕ} (d : Layout zs l N) (n : zs.Nodup) (u : Token ℕ) :
    Used N u ↔ u ∈ ends l := by
  have e := d.active_enum n
  rw [ends,← d.active_live,bag_mem]
  constructor
  · rintro ⟨z,h⟩
    cases c : N z with
    | none => rw [Perm.toksAt_of_none c] at h; exact (Multiset.notMem_zero _ h).elim
    | some v =>
      rw [Perm.toksAt_of_some c] at h
      exact ⟨v,List.mem_filterMap.mpr ⟨z,(e.2 z).mpr (by simp [c]),c⟩,h⟩
  · rintro ⟨v,h,t⟩
    obtain ⟨z,_,c⟩ := List.mem_filterMap.mp h
    exact ⟨z,by rw [Perm.toksAt_of_some c]; exact t⟩

lemma layout_live {N : NetAt ℕ} (d : Layout zs l N) {z : Addr} {v : Val ℕ} (h : N z = some v) :
    v ∈ live l := by
  have n : z ∈ zs := by
    by_contra c; rw [d.off z c] at h; cases h
  rw [← d.active_live]
  exact List.mem_filterMap.mpr ⟨z,List.mem_filter.mpr ⟨n,by simp [h]⟩,h⟩

/-- Adding a twin wire adds a twin of the named vertex, and nothing else. -/
theorem double_copy (hi : Perm.Incomp Γ) (e : Enumerates Γ zs) (s : Sound m)
    (h : (i,false) ∈ ends m) (n : (i,true) ∉ ends m) (f : ∀ s, (j,s) ∉ ends m)
    {M : NetAt ℕ} (dm : Layout zs m M) {r : Z.W → Token ℕ} (dz : Drawn Z M r)
    (vx : View X zs (double i j m)) (sx : Sound (double i j m)) {u : Z.W} (hu : r u = (i,false)) :
    Copy X Z u := by
  obtain ⟨t,N,dn,pn⟩ := vx
  obtain ⟨c,dx⟩ := pn.drawn
  obtain ⟨name,rn⟩ := dn.ready e.1 (dn.incomp t hi) sx
  have ne := lone_ne h f
  have sub (z a) (h : N z = some a) := dn.sub t h
  have cover (z a) (q : N z = some a) : Meets {j}ᶜ a.2 := by
    have := layout_live dn q
    rw [double_live] at this
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp this
    exact double_meets s n f mv
  obtain ⟨g,th,hg,rng⟩ := thins_of_cover dx dz rn.distinct sub
    (cuts_at (double_cut ne f) dn dm) cover
  -- the family of the doubled wire
  obtain ⟨v,hv,p,mp,mi⟩ := lone_panel s n h
  have hv' : tint (twice i j) v ∈ live (double i j m) := by
    rw [double_live]; exact List.mem_map_of_mem hv
  rw [← dn.active_live] at hv'
  obtain ⟨z,_,q⟩ := List.mem_filterMap.mp hv'
  have mp' := (panels_grow (twice i j) v.2 _).mpr ⟨p,mp,rfl⟩
  have old : i ∈ p.bind (fun k => (twice i j k).terms) :=
    Multiset.mem_bind.mpr ⟨i,mi,mem_twice.mpr (.inl rfl)⟩
  have new : j ∈ p.bind (fun k => (twice i j k).terms) :=
    Multiset.mem_bind.mpr ⟨i,mi,mem_twice.mpr (.inr ⟨rfl,rfl⟩)⟩
  obtain ⟨x,hx⟩ := (dx.used (j,false)).mp ((used_ends dn e.1 _).mpr (by
    rw [double_ends]
    exact Multiset.mem_add.mpr (.inr (mem_shadow.mpr ⟨rfl,h⟩))))
  have tw : Twin X x (g u) := (dx.twin rn.distinct sub q mp' (x:=x) (by rw [hx]; exact new)
    (by rw [hx]) _).mpr ⟨by rw [hg,hu],by rw [hg,hu]; exact old⟩
  refine ⟨g,x,th,tw,fun w => (rng w).trans (not_congr ?_)⟩
  constructor
  · intro k
    exact (colour_single X tw.1 ((dx.colour x w).mpr (by rw [hx]; exact k.symm))).symm
  · rintro rfl; rw [hx]; rfl

/-! ## The proofs -/

lemma paint_mix {n : ℕ} {p q : Code} (h : Paint (.mix n p q) m) :
    ∃ l k, m = l ++ k ∧ n = l.length ∧ Paint p l ∧ Paint q k := by
  cases h with | mix h g => exact ⟨_,_,rfl,rfl,h,g⟩

lemma paint_tensor {n : ℕ} {p q : Code} (h : Paint (.tensor n p q) m) :
    ∃ (a b : Val ℕ) (l k : Rows), m = hit (Perm.andVal a b) :: (l ++ k) ∧ n = l.length ∧
      Paint p (hit a :: l) ∧ Paint q (hit b :: k) := by
  cases h with | tensor h g => exact ⟨_,_,_,_,rfl,rfl,h,g⟩

lemma double_ex (s : Shuffle) : double i j (s.act m) = s.act (double i j m) := s.map _ _

lemma double_par (x y : Slot) : dye (twice i j) (Compound.par x y) :: double i j m =
    Compound.par (dye (twice i j) x) (dye (twice i j) y) :: double i j m := by
  rw [Graft.dye_par]

lemma double_tensor (u v : Val ℕ) : dye (twice i j) (hit (Perm.andVal u v)) =
    hit (Perm.andVal (tint (twice i j) u) (tint (twice i j) v)) :=
  congrArg hit (Graft.tint_tensor _ _ _)

lemma tensor_ends (u v : Val ℕ) : ends (hit (Perm.andVal u v) :: (l ++ m)) =
    ends (hit u :: l) + ends (hit v :: m) := by
  simp only [ends_app,ends_cons,Cell.draw,graph_and,support_fork]
  ac_rfl

lemma ends_ex (s : Shuffle) (l : Rows) : ends (s.act l) = ends l :=
  (bag_perm ((s.perm l).filterMap Cell.val)).symm

/-- The other premise of a binary rule does not use the wire. -/
lemma lone_side (s : Fresh (l ++ m)) (g : Sound m) (h : (i,false) ∈ ends l) :
    ∀ u ∈ ends m, u.1 ≠ i := by
  rintro ⟨_,b⟩ k rfl
  exact Multiset.disjoint_left.mp (FreshSplit s) h (unsigned_end g k)

lemma lone_other (s : Fresh (l ++ m)) (g : Sound l) (h : (i,false) ∈ ends m) :
    ∀ u ∈ ends l, u.1 ≠ i := by
  rintro ⟨_,b⟩ k rfl
  exact Multiset.disjoint_left.mp (FreshSplit s) (unsigned_end g k) h

/-- Read backwards, a merge doubles the wire of one truth axiom. -/
theorem Trim.paint (h : Trim L a b) (k : Paint b m) (s : Fresh m) :
    ∃ i, (i,false) ∈ ends m ∧ (i,true) ∉ ends m ∧ ∀ j, Paint a (double i j m) := by
  induction h generalizing m with
  | idem =>
    cases k with
    | one i =>
      have e : ends [hit (truth i)] = {(i,false)} := by
        rw [ends_cons,Graft.truth_support]; rfl
      refine ⟨i,by simp [e],by simp [e],fun j => ?_⟩
      have r : double i j [hit (truth i)] = [hit ⟨top,twice i j i⟩] := by
        rw [double_cons,double_nil,dye,Graft.tint_truth]
      rw [r,twice,ite_eq_left rfl]
      exact Paint.ctr (AddCell.plus top (Expansion.one i) (Expansion.one j))
        (Paint.mix (Paint.one i) (Paint.one j))
  | under c _ ih =>
    cases c with
    | ex t =>
      cases k with
      | ex _ k =>
        obtain ⟨i,x,y,z⟩ := ih k (s.perm (t.perm _).symm)
        exact ⟨i,by rwa [ends_ex],by rwa [ends_ex],fun j => by rw [double_ex]; exact .ex t (z j)⟩
    | wk A =>
      cases k with
      | wk _ k =>
        obtain ⟨i,x,y,z⟩ := ih k s
        exact ⟨i,x,y,fun j => .wk A (z j)⟩
    | par =>
      cases k with
      | par k =>
        obtain ⟨i,x,y,z⟩ := ih k (by unfold Fresh at s ⊢; rwa [par_ends] at s)
        exact ⟨i,by rwa [par_ends],by rwa [par_ends],
          fun j => by rw [double_cons,double_par]; exact .par (z j)⟩
    | ctr =>
      cases k with
      | @ctr _ x' y' z' l' t k =>
        obtain ⟨i,x,y,z⟩ := ih k ((Elementary.fresh_sum t).mp s)
        have e : ends (z' :: l') = ends (x' :: y' :: l') := by
          rw [ends_cons,ends_cons,ends_cons,t.draw,support_merge,add_assoc]
        exact ⟨i,by rwa [e],by rwa [e],fun j => .ctr (Graft.dye_add _ t) (z j)⟩
    | mixL r =>
      obtain ⟨l,k,rfl,e,p,q⟩ := paint_mix k
      obtain ⟨i,x,y,z⟩ := ih p s.parts.1
      have away := lone_side s (q.sound s.parts.2) x
      refine ⟨i,by rw [ends_app]; exact Multiset.mem_add.mpr (.inl x),?_,fun j => ?_⟩
      · rw [ends_app,Multiset.mem_add,not_or]
        exact ⟨y,fun t => away _ t rfl⟩
      · rw [double_app,double_same away,e,← double_len (i:=i) (j:=j)]
        exact .mix (z j) q
    | mixR r =>
      obtain ⟨l,k,rfl,e,p,q⟩ := paint_mix k
      obtain ⟨i,x,y,z⟩ := ih q s.parts.2
      have away := lone_other s (p.sound s.parts.1) x
      refine ⟨i,by rw [ends_app]; exact Multiset.mem_add.mpr (.inr x),?_,fun j => ?_⟩
      · rw [ends_app,Multiset.mem_add,not_or]
        exact ⟨fun t => away _ t rfl,y⟩
      · rw [double_app,double_same away,e]
        exact .mix p (z j)
    | tensorL r =>
      obtain ⟨a,b,l,k,rfl,e,p,q⟩ := paint_tensor k
      have s := tensor_fresh s
      obtain ⟨i,x,y,z⟩ := ih p s.parts.1
      have away := lone_side s (q.sound s.parts.2) x
      refine ⟨i,by rw [tensor_ends]; exact Multiset.mem_add.mpr (.inl x),?_,fun j => ?_⟩
      · rw [tensor_ends,Multiset.mem_add,not_or]
        exact ⟨y,fun t => away _ t rfl⟩
      · have w := double_same (j:=j) away
        rw [double_cons] at w
        obtain ⟨w₁,w₂⟩ := List.cons.inj w
        rw [double_cons,double_app,double_tensor,w₂,e,← double_len (i:=i) (j:=j)]
        have w₁ : tint (twice i j) b = b := hit.inj w₁
        rw [w₁]
        exact .tensor (z j) q
    | tensorR r =>
      obtain ⟨a,b,l,k,rfl,e,p,q⟩ := paint_tensor k
      have s := tensor_fresh s
      obtain ⟨i,x,y,z⟩ := ih q s.parts.2
      have away := lone_other s (p.sound s.parts.1) x
      refine ⟨i,by rw [tensor_ends]; exact Multiset.mem_add.mpr (.inr x),?_,fun j => ?_⟩
      · rw [tensor_ends,Multiset.mem_add,not_or]
        exact ⟨fun t => away _ t rfl,y⟩
      · have w := double_same (j:=j) away
        rw [double_cons] at w
        obtain ⟨w₁,w₂⟩ := List.cons.inj w
        rw [double_cons,double_app,double_tensor,w₂,e]
        have w₁ : tint (twice i j) a = a := hit.inj w₁
        rw [w₁]
        exact .tensor p (z j)
    | cutL | cutR => cases k

/-- Every truth axiom of the smaller proof can be split. -/
theorem Paint.split (k : Paint b m) (s : Fresh m) (h : (i,false) ∈ ends m) (n : (i,true) ∉ ends m)
    (j : ℕ) : ∃ a, Trim (ctx m) a b ∧ Paint a (double i j m) := by
  induction k with
  | one i' =>
    have e : ends [hit (truth i')] = {(i',false)} := by
      rw [ends_cons,Graft.truth_support]; rfl
    obtain rfl : i = i' := by simpa [e] using h
    refine ⟨_,.idem,?_⟩
    have r : double i j [hit (truth i)] = [hit ⟨top,twice i j i⟩] := by
      rw [double_cons,double_nil,dye,Graft.tint_truth]
    rw [r,twice,ite_eq_left rfl]
    exact Paint.ctr (AddCell.plus top (Expansion.one i) (Expansion.one j))
      (Paint.mix (Paint.one i) (Paint.one j))
  | ax a i' =>
    have e : ends [hit (atom a false i'),hit (atom a true i')] = {(i',false),(i',true)} := by
      rw [ends_cons,ends_cons,Graft.atom_support,Graft.atom_support]; rfl
    rw [e] at h n
    obtain rfl : i = i' := by simpa using h
    exact (n (by simp)).elim
  | ex t _ ih =>
    rw [ends_ex] at h n
    obtain ⟨a,c,p⟩ := ih (s.perm (t.perm _).symm) h n
    exact ⟨_,by rw [ctx_ex]; exact .under (.ex t) c,by rw [double_ex]; exact .ex t p⟩
  | wk A _ ih =>
    obtain ⟨a,c,p⟩ := ih s h n
    exact ⟨_,.under (.wk A) c,.wk A p⟩
  | par _ ih =>
    rw [par_ends] at h n
    obtain ⟨a,c,p⟩ := ih (by unfold Fresh at s ⊢; rwa [par_ends] at s) h n
    refine ⟨_,by rw [ctx_cons,par_ty]; exact .under .par c,?_⟩
    rw [double_cons,double_par]; exact .par p
  | @ctr p x y z l t _ ih =>
    have e : ends (z :: l) = ends (x :: y :: l) := by
      rw [ends_cons,ends_cons,ends_cons,t.draw,support_merge,add_assoc]
    rw [e] at h n
    obtain ⟨a,c,p⟩ := ih ((Elementary.fresh_sum t).mp s) h n
    rw [ctx_cons,ctx_cons,← t.types.1] at c
    exact ⟨_,by rw [ctx_cons,t.types.2]; exact .under .ctr c,.ctr (Graft.dye_add _ t) p⟩
  | @mix p q l k u v ih jh =>
    rw [ends_app,Multiset.mem_add] at h
    rw [ends_app,Multiset.mem_add,not_or] at n
    rcases h with h|h
    · obtain ⟨a,c,r⟩ := ih s.parts.1 h n.1
      have w := double_same (j:=j) (lone_side s (v.sound s.parts.2) h)
      refine ⟨.mix l.length a q,by
        rw [ctx_app,← ctx_len l]
        exact .under (C:=fun p => .mix (ctx l).length p q) (.mixL v.free.admitCuts) c,?_⟩
      rw [double_app,w,← double_len (i:=i) (j:=j)]
      exact .mix r v
    · obtain ⟨a,c,r⟩ := jh s.parts.2 h n.2
      have w := double_same (j:=j) (lone_other s (u.sound s.parts.1) h)
      refine ⟨.mix l.length p a,by
        rw [ctx_app,← ctx_len l]
        exact .under (.mixR u.free.admitCuts) c,?_⟩
      rw [double_app,w]
      exact .mix u r
  | @tensor p q c d l k u v ih jh =>
    have s := tensor_fresh s
    rw [tensor_ends,Multiset.mem_add] at h
    rw [tensor_ends,Multiset.mem_add,not_or] at n
    have eq : ctx (hit (Perm.andVal c d) :: (l ++ k)) = conj c.1 d.1 :: (ctx l ++ ctx k) := by
      rw [ctx_cons,ctx_app]; rfl
    rcases h with h|h
    · obtain ⟨a,e,r⟩ := ih s.parts.1 h n.1
      have w := double_same (j:=j) (lone_side s (v.sound s.parts.2) h)
      rw [double_cons] at w
      obtain ⟨w₁,w₂⟩ := List.cons.inj w
      have w₁ : tint (twice i j) d = d := hit.inj w₁
      refine ⟨.tensor l.length a q,by
        rw [eq,← ctx_len l]
        exact .under (C:=fun p => .tensor (ctx l).length p q)
          (.tensorL (show LK q (d.1 :: ctx k) from v.free.admitCuts)) e,?_⟩
      rw [double_cons,double_app,double_tensor,w₂,w₁,← double_len (i:=i) (j:=j)]
      exact .tensor r v
    · obtain ⟨a,e,r⟩ := jh s.parts.2 h n.2
      have w := double_same (j:=j) (lone_other s (u.sound s.parts.1) h)
      rw [double_cons] at w
      obtain ⟨w₁,w₂⟩ := List.cons.inj w
      have w₁ : tint (twice i j) c = c := hit.inj w₁
      refine ⟨.tensor l.length p a,by
        rw [eq,← ctx_len l]
        exact .under (.tensorR (show LK p (c.1 :: ctx l) from u.free.admitCuts)) e,?_⟩
      rw [double_cons,double_app,double_tensor,w₂,w₁]
      exact .tensor u r

/-! ## One merge is one drop -/

lemma concl_finite (t : FPT) : FiniteRoots t.concl := by
  induction t with
  | star => exact Set.finite_empty.subset fun z h => (h rfl).elim
  | mark _ _ ih => exact ih
  | one p =>
    refine (Set.finite_singleton p).subset fun z h => ?_
    by_contra n
    exact h (by simp [FPT.concl,Perm.oneOp,show z ≠ p from n])
  | ax p q _ | ident p q _ =>
    refine (Set.toFinite {p,q}).subset fun z h => ?_
    by_contra n
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at n
    exact h (by simp [FPT.concl,Perm.axOp,n.1,n.2])
  | wk x A t ih =>
    refine (ih.insert x).subset fun z h => ?_
    by_contra n
    simp only [Set.mem_insert_iff,not_or] at n
    exact n.2 fun e => h (by simpa [FPT.concl,Weak.addRoot,n.1] using e)
  | un r x t ih =>
    refine (ih.insert x).subset fun z h => ?_
    by_contra n
    simp only [Set.mem_insert_iff,not_or] at n
    refine n.2 fun e => h ?_
    simp [FPT.concl,Perm.unOp,n.1,e]
  | and x p q ih jh =>
    refine ((ih.union jh).insert x).subset fun z h => ?_
    by_contra n
    simp only [Set.mem_insert_iff,Set.mem_union,not_or] at n
    refine n.2.1 fun e => n.2.2 fun f => h ?_
    simp [FPT.concl,Perm.andOp,n.1,e,f]
  | mix p q ih jh =>
    refine (ih.union jh).subset fun z h => ?_
    by_contra n
    simp only [Set.mem_union,not_or] at n
    refine n.1 fun e => n.2 fun f => h ?_
    simp [FPT.concl,Perm.mixOp,e,f]

/-- The conclusion of an ordinary proof is a finite incomparable target. -/
theorem Paper.target (p : Paper Γ) : Target Γ := ⟨p.proves.2.2,p.proves.2.1 ▸ concl_finite p.tree⟩

/-- One merge of truth axioms between two ordinary proofs. Equations are
used before and after. -/
def Merge (u r : Paper Γ) : Prop :=
  ∃ (xs : List Addr) (L : Seq) (a b : Code) (o : Boundary Γ xs L) (h : Clean a L) (g : Clean b L),
    Related u (o.print h.free) ∧ Trim L a b ∧ Related (o.print g.free) r

lemma paint_view {xs : List Addr} (o : Boundary Γ xs L) (h : Free a L) (e : ctx l = L)
    (p : Paint a l) (s : Sound l) : View (o.print h).cp xs l := by
  subst e; exact p.view s o

theorem merge_iff {u r : Paper Γ} : Merge u r ↔ Drop u.cp r.cp := by
  constructor
  · rintro ⟨xs,L,a,b,o,h,g,x,t,y⟩
    obtain ⟨w,g'⟩ := g
    obtain ⟨m,p,rfl,_,s⟩ := g'.decorate
    obtain ⟨i,hi,ni,q⟩ := t.paint p s.nd
    obtain ⟨j,hj⟩ : ∃ j, ∀ s, (j,s) ∉ ends m := by
      obtain ⟨j,hj⟩ := Infinite.exists_notMem_finset ((ends m).map Prod.fst).toFinset
      exact ⟨j,fun s h => hj (Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨_,h,rfl⟩))⟩
    have q := q j
    have sx : Sound (double i j m) := q.sound (double_fresh s.nd hj)
    have vz := paint_view o (Clean.free ⟨w,g'⟩) rfl p s
    have vx := paint_view o h.free double_ctx q sx
    obtain ⟨tt,M,dm,pm⟩ := vz
    obtain ⟨c,dz⟩ := pm.drawn
    obtain ⟨v,hv⟩ := (dz.used (i,false)).mp ((used_ends dm o.enum.1 _).mpr hi)
    have cp := double_copy o.inc o.enum s hi ni hj dm dz vx sx hv
    exact Elementary.drop_map
      ((drop_copy.mpr ⟨v,cp⟩).source (iso_symm (related_iff.mp x))) (related_iff.mp y)
  · intro d
    obtain ⟨v,cp⟩ := drop_copy.mp d
    obtain ⟨hi,fin⟩ := r.target
    obtain ⟨xs,e⟩ := enumerate fin
    obtain ⟨m,vz,s⟩ := present hi e r.joins
    obtain ⟨b,p⟩ := factor_code s.factor
    have o := boundary_of_fit hi e vz.1
    have back := related_iff.mpr ((paint_view o p.free rfl p s).iso vz)
    obtain ⟨t,M,dm,pm⟩ := vz
    obtain ⟨c,dz⟩ := pm.drawn
    have one : (r.cp.h v).label = .one := by
      obtain ⟨g,x,th,tw,_⟩ := cp
      rw [th.site]; exact tw.symm.1
    have hv : c v = ((c v).1,false) := by
      obtain ⟨_,_,_,_,⟨n,_⟩|⟨_,sgn,_⟩⟩ := family_or dz (fun z a h => dm.sub t h) v
      · exact (n one).elim
      · exact Prod.ext rfl sgn
    have here : ((c v).1,false) ∈ ends m := (used_ends dm e.1 _).mp ((dz.used _).mpr ⟨v,hv⟩)
    have lone : ((c v).1,true) ∉ ends m := by
      intro h
      obtain ⟨y,hy⟩ := (dz.used _).mp ((used_ends dm e.1 _).mpr h)
      obtain rfl := colour_single r.cp one ((dz.colour v y).mpr (by rw [hy]))
      rw [hv] at hy
      cases hy
    obtain ⟨j,hj⟩ : ∃ j, ∀ s, (j,s) ∉ ends m := by
      obtain ⟨j,hj⟩ := Infinite.exists_notMem_finset ((ends m).map Prod.fst).toFinset
      exact ⟨j,fun s h => hj (Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨_,h,rfl⟩))⟩
    obtain ⟨a,k,q⟩ := p.split s.nd here lone j
    have sx := q.sound (double_fresh s.nd hj)
    have ca : Clean a (ctx m) := by simpa using q.clean
    have iso := cp.unique (double_copy hi e s here lone hj dm dz
      (paint_view o ca.free double_ctx q sx) sx hv)
    exact ⟨xs,_,a,b,o,ca,p.clean,related_iff.mpr iso,k,back⟩

end PWS.LKStar.Units.Structural.Gentzen
