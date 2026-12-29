import ProofsWithoutSyntax.LKStarG11CutTrail
import ProofsWithoutSyntax.LKStarMcKinleyLemma60

/-!
# The contiguous empire is the least deletable subnet

A contiguous subnet around the second arm of a tensor lies inside every deletable subnet. The
proof takes the net apart. At a tensor between the two parts, either paths arrive at it from both
sides, or one part is contiguous on its own.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.McKinley

open PWS.LKStar.Formula PWS.LKStar.Image PWS.LKStar.Graph
open Perm (Val andVal)

variable {ι : Type} {l m k : List (Val ι)} {P Q c : Arm ι} {S T E C D : Set ι} {name : ι → ℕ}
  {M N : Set (Token ι)} {u v t s : Token ι} {qs ps : List (Arm ι)}

/-- Two parts of a net and possibly a tensor between them, in either direction. -/
structure Split (l m k : List (Val ι)) (new : Prop) (c : Arm ι) (A B : Multiset (Token ι)) : Prop where
  apart : ∀ u ∈ bag l, ∀ v ∈ bag m, u.1 ≠ v.1
  parts : ∀ Q, Tens k Q → Tens l Q ∨ Tens m Q ∨ new ∧ Q = c
  inl : ∀ Q, Tens l Q → Tens k Q
  inr : ∀ Q, Tens m Q → Tens k Q
  one : new → Tens k c
  arms : new → (∀ u ∈ A, u ∈ bag l) ∧ ∀ u ∈ B, u ∈ bag m
  eq : (c.1 = A ∧ c.2 = B) ∨ c.1 = B ∧ c.2 = A

variable {new : Prop} {A B : Multiset (Token ι)}

lemma Joined.split (j : Joined l m k new c) : Split l m k new c c.1 c.2 where
  apart := j.apart
  parts Q := (j.tens Q).mp
  inl Q h := (j.tens Q).mpr (.inl h)
  inr Q h := (j.tens Q).mpr (.inr (.inl h))
  one h := (j.tens c).mpr (.inr (.inr ⟨h,rfl⟩))
  arms := j.arms
  eq := .inl ⟨rfl,rfl⟩

namespace Split

lemma symm (j : Split l m k new c A B) : Split m l k new c B A where
  apart u hu v hv := (j.apart v hv u hu).symm
  parts Q h := or_left_comm.mp (j.parts Q h)
  inl := j.inr
  inr := j.inl
  one := j.one
  arms h := (j.arms h).symm
  eq := j.eq.symm

lemma mem (j : Split l m k new c A B) : u ∈ c.1 + c.2 ↔ u ∈ A ∨ u ∈ B := by
  rcases j.eq with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b,Multiset.mem_add]
  exact or_comm

lemma sides (j : Split l m k new c A B) (h : Side k c u v) : u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A := by
  have q := h.2
  rcases j.eq with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] at q <;> tauto

lemma side (j : Split l m k new c A B) (n : new) (a : u ∈ A) (b : v ∈ B) : Side k c u v := by
  refine ⟨j.one n,?_⟩
  rcases j.eq with ⟨x,y⟩|⟨x,y⟩ <;> rw [x,y] <;> tauto

/-- A trail at a place of one part does not come from the other. -/
lemma wrong (j : Split l m k new c A B) (h : Trail m T M qs u) (n : ∃ v ∈ bag l, v.1 = u.1) : u ∈ M := by
  obtain ⟨v,m,e⟩ := n
  exact h.mem.resolve_right fun k => j.apart v m u k e

/-- A trail that avoids the tensor between the parts stays in one part. -/
lemma stay (j : Split l m k new c A B) (h : Trail k T M qs u) (n : new → c ∉ qs) :
    Trail l T M qs u ∨ Trail m T M qs u := by
  induction h with
  | start h => exact .inl (.start h)
  | @step qs u v Q _ a b no ih =>
    have ih := ih fun x y => n x (List.mem_cons_of_mem _ y)
    rcases j.parts Q a.1 with q|q|⟨x,rfl⟩
    · refine .inl (.step (ih.elim id fun h => ?_) ⟨q,a.2⟩ b no)
      have mu := j.wrong h ⟨_,Multiset.mem_of_le q.le a.at.1,rfl⟩
      cases h with
      | start => exact .start mu
      | step _ a' =>
        exact (j.apart _ (Multiset.mem_of_le q.le a.at.1) _ (Multiset.mem_of_le a'.1.le a'.at.2) rfl).elim
    · refine .inr (.step (ih.symm.elim id fun h => ?_) ⟨q,a.2⟩ b no)
      have mu := j.symm.wrong h ⟨_,Multiset.mem_of_le q.le a.at.1,rfl⟩
      cases h with
      | start => exact .start mu
      | step _ a' =>
        exact (j.symm.apart _ (Multiset.mem_of_le q.le a.at.1) _ (Multiset.mem_of_le a'.1.le a'.at.2) rfl).elim
    · exact (n x List.mem_cons_self).elim

/-- A trail through the tensor between the parts arrives there in one part and goes on in the other. -/
lemma cross (j : Split l m k new c A B) (h : Trail k T M qs u) (n : new) (hc : c ∈ qs) :
    (∃ ps t, Trail l T M ps (Ports.flip t) ∧ t ∈ A ∧ (∃ ps, Trail m T {v | v ∈ B} ps u ∧ ∀ Q ∈ ps, Q ∈ qs)) ∨
    ∃ ps t, Trail m T M ps (Ports.flip t) ∧ t ∈ B ∧ (∃ ps, Trail l T {v | v ∈ A} ps u ∧ ∀ Q ∈ ps, Q ∈ qs) := by
  induction h with
  | start => cases hc
  | @step qs u v Q tr a b no ih =>
    by_cases e : Q = c
    · subst e
      have st := j.stay tr fun _ => no
      have ar := j.arms n
      rcases j.sides a with ⟨x,y⟩|⟨x,y⟩
      · refine .inl ⟨qs,Ports.flip u,?_,x,[],.start y,by simp⟩
        rw [Ports.flip_flip]
        refine st.elim id fun h => ?_
        have mu := j.wrong h ⟨_,ar.1 _ x,rfl⟩
        cases h with
        | start => exact .start mu
        | step _ a' => exact (j.apart _ (ar.1 _ x) _ (Multiset.mem_of_le a'.1.le a'.at.2) rfl).elim
      · refine .inr ⟨qs,Ports.flip u,?_,x,[],.start y,by simp⟩
        rw [Ports.flip_flip]
        refine st.symm.elim id fun h => ?_
        have mu := j.symm.wrong h ⟨_,ar.2 _ x,rfl⟩
        cases h with
        | start => exact .start mu
        | step _ a' => exact (j.symm.apart _ (ar.2 _ x) _ (Multiset.mem_of_le a'.1.le a'.at.2) rfl).elim
    · have hc := (List.mem_cons.mp hc).resolve_left (Ne.symm e)
      have q := (j.parts Q a.1).imp_right fun h => h.resolve_right fun h => e h.2
      have ar := j.arms n
      have go {x : Token ι} {l' : List (Val ι)} {W ps} (h : Trail l' T W ps u) (tq : Tens l' Q)
          (s : ∀ R ∈ ps, R ∈ qs) : ∃ ps, Trail l' T W ps v ∧ ∀ R ∈ ps, R ∈ Q :: qs :=
        ⟨Q :: ps,.step h ⟨tq,a.2⟩ b fun z => no (s _ z),fun R m =>
          (List.mem_cons.mp m).elim (fun e => e ▸ List.mem_cons_self) fun m => List.mem_cons_of_mem _ (s R m)⟩
      rcases ih hc with ⟨ps,t,h₁,h₂,ps',h₃,h₄⟩|⟨ps,t,h₁,h₂,ps',h₃,h₄⟩
      · refine .inl ⟨ps,t,h₁,h₂,go (x:=u) h₃ (q.resolve_left fun q => ?_) h₄⟩
        have z : u ∈ bag m := h₃.mem.elim (ar.2 u) id
        exact j.apart _ (Multiset.mem_of_le q.le a.at.1) _ z rfl
      · refine .inr ⟨ps,t,h₁,h₂,go (x:=u) h₃ (q.resolve_right fun q => ?_) h₄⟩
        have z : u ∈ bag l := h₃.mem.elim (ar.1 u) id
        exact j.symm.apart _ (Multiset.mem_of_le q.le a.at.1) _ z rfl

end Split

/-- Around M and closed under the tensors of T. -/
structure Holds (l : List (Val ι)) (M : Set (Token ι)) (T E : Set ι) : Prop where
  start : ∀ u ∈ M, u.1 ∈ E
  subnet : Subnet E l
  clean : ∀ Q, Tens l Q → Within T (Q.1 + Q.2) → Clean E Q

lemma Holds.part (h : Holds k M T E) (t : ∀ Q, Tens l Q → Tens k Q) (n : ∀ u ∈ N, u.1 ∈ E) :
    Holds l N (T ∩ wires l) E := by
  refine ⟨n,?_,fun Q q w => h.clean Q (t Q q) fun u m => (w u m).1⟩
  intro r g c o a b
  exact h.subnet r ⟨fun e m => ⟨t _ (g.1 e m).1,(g.1 e m).2⟩,g.2⟩ c o a b

lemma Trail.local (h : Trail l T M qs u) : Trail l (T ∩ wires l) M qs u := by
  induction h with
  | start h => exact .start h
  | step _ a b c ih => exact .step ih a (fun u m => ⟨b u m,u.2,Multiset.mem_of_le a.1.le m⟩) c

lemma Trail.starts (h : Trail l T M qs u) (le : M ⊆ N) : Trail l T N qs u :=
  h.mono subset_rfl le fun _ _ => id

/-- One part is contiguous when no trail arrives from it at the tensor. -/
lemma Split.quiet (j : Split l m k new c A B) (J : Joint k M T)
    (no : new → ∀ ps t, Trail l T M ps (Ports.flip t) → t ∉ A) : Joint m M (T ∩ wires m) := by
  rintro i ⟨hi,s,hs⟩
  obtain ⟨qs,u,h,rfl⟩ := J i hi
  have here (h : Trail l T M qs u) : ∃ qs' u', Trail m (T ∩ wires m) M qs' u' ∧ u'.1 = u.1 :=
    ⟨[],u,.start (j.symm.wrong h ⟨_,hs,rfl⟩),rfl⟩
  by_cases hc : new ∧ c ∈ qs
  · rcases j.cross h hc.1 hc.2 with ⟨ps,t,h₁,h₂,-⟩|⟨ps,t,h₁,h₂,ps',h₃,-⟩
    · exact (no hc.1 ps t h₁ h₂).elim
    · have z : u ∈ bag l := h₃.mem.elim ((j.arms hc.1).1 u) id
      exact (j.apart u z _ hs rfl).elim
  · rcases j.stay h fun n x => hc ⟨n,x⟩ with h|h
    · exact here h
    · exact ⟨qs,u,h.local,rfl⟩

/-- Below the tensor every part is contiguous around the start and the arm. -/
lemma Split.beyond (j : Split l m k new c A B) (J : Joint k M T) :
    Joint m (M ∪ {v | new ∧ v ∈ B}) (T ∩ wires m) := by
  rintro i ⟨hi,s,hs⟩
  obtain ⟨qs,u,h,rfl⟩ := J i hi
  by_cases hc : new ∧ c ∈ qs
  · rcases j.cross h hc.1 hc.2 with ⟨-,-,-,-,ps,h,-⟩|⟨-,-,-,-,ps,h,-⟩
    · exact ⟨ps,u,(h.starts (N:=M ∪ {v | new ∧ v ∈ B}) fun v m => .inr ⟨hc.1,m⟩).local,rfl⟩
    · have z : u ∈ bag l := h.mem.elim ((j.arms hc.1).1 u) id
      exact (j.apart u z _ hs rfl).elim
  · rcases j.stay h fun n x => hc ⟨n,x⟩ with h|h
    · exact ⟨[],u,.start (.inl (j.symm.wrong h ⟨_,hs,rfl⟩)),rfl⟩
    · exact ⟨qs,u,(h.starts Set.subset_union_left).local,rfl⟩

/-- A contiguous set lies inside every subnet around its start that is closed under its tensors. -/
theorem swallow (h : Raw name l) (J : Joint l M T) (H : Holds l M T E) : T ⊆ E := by
  by_cases nl : l = []
  · subst nl
    intro i hi
    obtain ⟨qs,u,t,rfl⟩ := J i hi
    exact H.start u (t.mem.resolve_right (by simp))
  revert M T E
  refine raw_induction (p:=fun l => ∀ {M : Set (Token ι)} {T E : Set ι}, Joint l M T → Holds l M T E →
    T ⊆ E) ?_ ?_ ?_ h nl
  · intro a x M T E J H i hi
    obtain ⟨qs,u,t,rfl⟩ := J i hi
    cases t with
    | start m => exact H.start u m
    | step _ s =>
      obtain ⟨⟨v,m,k⟩,-⟩ := s
      simp at m
      rcases m with rfl|rfl <;> exact k.elim
  · intro l m b e ih M T E J H
    refine ih (fun i hi => ?_) ⟨H.start,(subnet_congr e).mpr H.subnet,fun Q q => H.clean Q ((e Q).mp q)⟩
    obtain ⟨qs,u,t,x⟩ := J i hi
    exact ⟨qs,u,t.mono subset_rfl subset_rfl fun Q _ => (e Q).mpr,x⟩
  · intro l m k new c joined ih ik M T E J H
    have j := joined.split
    have key : ∀ v, new ∧ (v ∈ c.1 ∨ v ∈ c.2) → (∃ qs, c ∈ qs ∧ ∃ u, Trail k T M qs u) → v.1 ∈ E := by
      rintro v ⟨n,hv⟩ ⟨qs,hc,u,tr⟩
      have w : Within T (c.1 + c.2) := tr.within c hc
      have cl := H.clean c (j.one n) w
      have ar := j.arms n
      have nl {ps x} (h : Trail l T M ps x) : c ∉ ps := by
        intro q
        obtain ⟨v,hv⟩ := (arms_ne (.inl (j.one n))).2
        have aux : ∀ {ps x}, Trail l T M ps x → ∀ Q ∈ ps, Tens l Q := by
          intro ps x h
          induction h with
          | start => simp
          | step _ a _ _ ih => exact fun Q q => (List.mem_cons.mp q).elim (fun e => e ▸ a.1) (ih Q)
        exact j.apart v (Multiset.mem_of_le (aux h c q).le (by simp [hv])) v (ar.2 v hv) rfl
      have aux {l' : List (Val ι)} : ∀ {ps x}, Trail l' T M ps x → ∀ Q ∈ ps, Tens l' Q := by
        intro ps x h
        induction h with
        | start => simp
        | step _ a _ _ ih => exact fun Q q => (List.mem_cons.mp q).elim (fun e => e ▸ a.1) (ih Q)
      have nr {ps x} (h : Trail m T M ps x) : c ∉ ps := by
        intro q
        obtain ⟨v,hv⟩ := (arms_ne (.inl (j.one n))).1
        exact j.apart v (ar.1 v hv) v (Multiset.mem_of_le (aux h c q).le (by simp [hv])) rfl
      have fin : Within E (c.1 + c.2) := by
        by_cases a : ∃ ps t, Trail l T M ps (Ports.flip t) ∧ t ∈ c.1
        · by_cases b : ∃ ps t, Trail m T M ps (Ports.flip t) ∧ t ∈ c.2
          · obtain ⟨ps,t,h₁,h₂⟩ := a
            obtain ⟨rs,s,k₁,k₂⟩ := b
            refine meet H.subnet H.start (h₁.mono subset_rfl subset_rfl fun Q _ => j.inl Q)
              (k₁.mono subset_rfl subset_rfl fun Q _ => j.inr Q) (j.side n h₂ k₂) (nl h₁) (nr k₁) ?_
            intro R hR hS
            have p := aux h₁ R hR
            have q := aux k₁ R hS
            obtain ⟨v,hv⟩ := (arms_ne (.inl p)).1
            exact j.apart v (Multiset.mem_of_le p.le (by simp [hv])) v
              (Multiset.mem_of_le q.le (by simp [hv])) rfl
          · have q := ih (j.symm.quiet J fun _ ps t h m => b ⟨ps,t,h,m⟩) (H.part j.inl H.start)
            have x : Within E c.1 := fun u m => q ⟨w u (by simp [m]),u.2,ar.1 u m⟩
            exact fun u m => (Multiset.mem_add.mp m).elim (x u) (cl.mp x u)
        · have q := ik (j.quiet J fun _ ps t h m => a ⟨ps,t,h,m⟩) (H.part j.inr H.start)
          have x : Within E c.2 := fun u m => q ⟨w u (by simp [m]),u.2,ar.2 u m⟩
          exact fun u m => (Multiset.mem_add.mp m).elim (cl.mpr x u) (x u)
      exact fin v (Multiset.mem_add.mpr hv)
    intro i hi
    by_cases ex : ∃ qs, new ∧ c ∈ qs ∧ ∃ u, Trail k T M qs u
    · obtain ⟨qs,n,hc,hu⟩ := ex
      have hl := ih (j.symm.beyond J) (H.part j.inl (by
        rintro u (m|⟨-,m⟩)
        · exact H.start u m
        · exact key u ⟨n,.inl m⟩ ⟨qs,hc,hu⟩))
      have hr := ik (j.beyond J) (H.part j.inr (by
        rintro u (m|⟨-,m⟩)
        · exact H.start u m
        · exact key u ⟨n,.inr m⟩ ⟨qs,hc,hu⟩))
      obtain ⟨ps,u,t,rfl⟩ := J i hi
      rcases t.mem with m|m
      · exact H.start u m
      · rw [joined.sum] at m
        rcases Multiset.mem_add.mp m with m|m
        · exact hl ⟨hi,u.2,m⟩
        · exact hr ⟨hi,u.2,m⟩
    · have none {qs u} (h : Trail k T M qs u) (n : new) : c ∉ qs := fun q => ex ⟨qs,n,q,u,h⟩
      have hl := ih (M:=M) (T:=T ∩ wires l) (E:=E) (by
        rintro i ⟨hi,s,hs⟩
        obtain ⟨qs,u,h,rfl⟩ := J i hi
        rcases j.stay h (none h) with h|h
        · exact ⟨qs,u,h.local,rfl⟩
        · exact ⟨[],u,.start (j.wrong h ⟨_,hs,rfl⟩),rfl⟩) (H.part j.inl H.start)
      have hr := ik (M:=M) (T:=T ∩ wires m) (E:=E) (by
        rintro i ⟨hi,s,hs⟩
        obtain ⟨qs,u,h,rfl⟩ := J i hi
        rcases j.stay h (none h) with h|h
        · exact ⟨[],u,.start (j.symm.wrong h ⟨_,hs,rfl⟩),rfl⟩
        · exact ⟨qs,u,h.local,rfl⟩) (H.part j.inr H.start)
      obtain ⟨ps,u,t,rfl⟩ := J i hi
      rcases t.mem with m|m
      · exact H.start u m
      · rw [joined.sum] at m
        rcases Multiset.mem_add.mp m with m|m
        · exact hl ⟨hi,u.2,m⟩
        · exact hr ⟨hi,u.2,m⟩

/-! ## The contiguous empire -/

/-- A contiguous subnet in which the second arm of P is a root. -/
structure Rooted (l : List (Val ι)) (P : Arm ι) (T : Set ι) : Prop where
  subnet : Subnet T l
  arm : Within T P.2
  root : ¬ Within T P.1
  joint : Joint l (McKinley.arm P) T

/-- McKinley's Definition 42: the union of all contiguous subnets with the second arm of P as a root. -/
def contiguousEmpire (l : List (Val ι)) (P : Arm ι) : Set ι := ⋃₀ {T | Rooted l P T}

section

variable (h : Raw name l) (tP : Tens l P ∨ Tens l P.swap)
include h tP

lemma least_rooted : Rooted l P (least l P) := by
  have D := least_deletes h tP
  refine ⟨D.subnet,D.gone,fun w => ?_,least_joint h tP⟩
  obtain ⟨⟨u,m⟩,-⟩ := arms_ne tP
  exact D.stays u m (w u m)

lemma rooted_le (R : Rooted l P T) (c : Shut l P S) : T ⊆ S := by
  refine swallow h R.joint ⟨fun u m => c.gone u m,c.subnet,fun Q q w => c.clean Q q ?_ ?_⟩
  · rintro rfl; exact R.root fun u m => w u (by simp [m])
  · rintro rfl; exact R.root fun u m => w u (by simp [m])

/-- **The contiguous empire** is the largest contiguous subnet with this root. It is also the
smallest subnet around the arm that keeps or loses both arms of every other tensor. -/
theorem contiguous_empire : contiguousEmpire l P = least l P ∧
    IsGreatest {T | Rooted l P T} (contiguousEmpire l P) ∧
    IsLeast {S | Shut l P S} (contiguousEmpire l P) := by
  have e : contiguousEmpire l P = least l P :=
    (Set.sUnion_subset fun T R => rooted_le h tP R (closed_least l P)).antisymm
      (Set.subset_sUnion_of_mem (least_rooted h tP))
  refine ⟨e,?_,?_⟩ <;> rw [e]
  · exact ⟨least_rooted h tP,fun T R => rooted_le h tP R (closed_least l P)⟩
  · exact ⟨closed_least l P,fun S c => least_le c⟩

/-- It can be deleted together with the arm. -/
theorem contiguous_deletes : Deletes l P (contiguousEmpire l P) := by
  rw [(contiguous_empire h tP).1]; exact least_deletes h tP

end

/-! ## The two weakening steps -/

variable {cs : List (Cut ℕ)} {r : Compound.Row ℕ} {a b x : Val ℕ}

/-- The contiguous empire of the second conjunct satisfies the conditions of `Step.weak₁`. -/
theorem contiguous_weak₁ {F : Formula} (g : (State.mk (⟨andVal a b,left x F⟩ :: cs) r).Good) :
    let S := contiguousEmpire (State.vals ⟨⟨andVal a b,left x F⟩ :: cs,r⟩) (a.toks,b.toks)
    Step ⟨⟨andVal a b,left x F⟩ :: cs,r⟩ ⟨⟨a,x⟩ :: cs.filterMap (Cut.prune S),r.map (cell (pruneV S))⟩ := by
  obtain ⟨name,raw⟩ := g.raw
  have nd := raw.distinct
  rw [vals_cons] at raw nd ⊢
  have cut : Arms (Cut.val ⟨andVal a b,left x F⟩).1 (Cut.val ⟨andVal a b,left x F⟩).2
      (a.toks,b.toks) := arms_and.mpr (.inr (.inl (arms_and.mpr (.inl rfl))))
  obtain ⟨V,-,i,k,n,ab⟩ := contiguous_deletes raw (P:=(a.toks,b.toks)) (.inl (tens_cons.mpr (.inl cut)))
  refine .weak₁ a b x F _ i ?_ fun P p => ?_
  · intro v m
    rcases Multiset.mem_add.mp m with m|m
    · exact k v m
    · refine ab ((andVal a b).toks,(left x F).toks) (.inl (tens_cons.mpr (.inl (arms_and.mpr (.inl rfl)))))
        ?_ v (by rw [toks_left]; exact m)
      intro w m; rw [toks_and]; exact m
  · have := rest_apart nd cut p
    exact n P (tens_cons.mpr (.inr p)) this.1 this.2

/-- The contiguous empire of the first conjunct satisfies the conditions of `Step.weak₂`. -/
theorem contiguous_weak₂ {F : Formula} (g : (State.mk (⟨andVal a b,right F x⟩ :: cs) r).Good) :
    let S := contiguousEmpire (State.vals ⟨⟨andVal a b,right F x⟩ :: cs,r⟩) (b.toks,a.toks)
    Step ⟨⟨andVal a b,right F x⟩ :: cs,r⟩ ⟨⟨b,x⟩ :: cs.filterMap (Cut.prune S),r.map (cell (pruneV S))⟩ := by
  obtain ⟨name,raw⟩ := g.raw
  have nd := raw.distinct
  rw [vals_cons] at raw nd ⊢
  have cut : Arms (Cut.val ⟨andVal a b,right F x⟩).1 (Cut.val ⟨andVal a b,right F x⟩).2
      (a.toks,b.toks) := arms_and.mpr (.inr (.inl (arms_and.mpr (.inl rfl))))
  obtain ⟨V,-,i,k,n,ab⟩ := contiguous_deletes raw (P:=(b.toks,a.toks)) (.inr (tens_cons.mpr (.inl cut)))
  refine .weak₂ a b x F _ i ?_ fun P p => ?_
  · intro v m
    rcases Multiset.mem_add.mp m with m|m
    · exact k v m
    · refine ab ((andVal a b).toks,(right F x).toks) (.inl (tens_cons.mpr (.inl (arms_and.mpr (.inl rfl)))))
        ?_ v (by rw [toks_right]; exact m)
      intro w m; rw [toks_and,add_comm]; exact m
  · have := rest_apart nd cut p
    exact n P (tens_cons.mpr (.inr p)) this.2 this.1

end PWS.LKStar.McKinley
