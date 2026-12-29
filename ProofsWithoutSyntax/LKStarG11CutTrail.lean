import ProofsWithoutSyntax.LKStarMcKinleyEmpire
import ProofsWithoutSyntax.LKStarMcKinleyRegion

/-!
# Contiguous empires

McKinley deletes the contiguous empire of the subtree against a default weakening. This is the
largest subnet that has the subtree as a root and in which a path leads from the subtree to every
place. It exists, and it is also the smallest subnet around the subtree that contains both arms or
neither arm of every other tensor. So it satisfies the conditions of `Step.weak₁` and `Step.weak₂`.

Paths are read on wires. A path crosses a wire, passes through a tensor from one arm to the
other, crosses the next wire, and uses no tensor twice.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.McKinley

open PWS.LKStar.Formula PWS.LKStar.Image PWS.LKStar.Graph
open Perm (Val andVal)

variable {ι : Type} {l m k : List (Val ι)} {P Q c : Arm ι} {S T E C D : Set ι} {name : ι → ℕ}
  {M N : Set (Token ι)} {u v t s : Token ι} {qs ps : List (Arm ι)}

/-! ## Trails -/

/-- A path from M to the wire end u. It uses the listed tensors, all inside T, the last one first. -/
inductive Trail (l : List (Val ι)) (T : Set ι) (M : Set (Token ι)) : List (Arm ι) → Token ι → Prop
  | start {u : Token ι} : u ∈ M → Trail l T M [] u
  | step {qs : List (Arm ι)} {u v : Token ι} {Q : Arm ι} : Trail l T M qs u → Side l Q (Ports.flip u) v → Within T (Q.1 + Q.2) → Q ∉ qs →
      Trail l T M (Q :: qs) v

/-- A path from M inside T leads to every wire of T. -/
def Joint (l : List (Val ι)) (M : Set (Token ι)) (T : Set ι) : Prop :=
  ∀ i ∈ T, ∃ qs u, Trail l T M qs u ∧ u.1 = i

lemma Trail.mono (h : Trail l T M qs u) (sub : T ⊆ S) (le : M ⊆ N)
    (t : ∀ Q ∈ qs, Tens l Q → Tens k Q) : Trail k S N qs u := by
  induction h with
  | start h => exact .start (le h)
  | step _ a b c ih =>
    exact .step (ih fun Q q => t Q (List.mem_cons_of_mem _ q)) ⟨t _ List.mem_cons_self a.1,a.2⟩
      (fun u h => sub (b u h)) c

lemma Trail.grow (h : Trail l T M qs u) (sub : T ⊆ S) : Trail l S M qs u :=
  h.mono sub subset_rfl fun _ _ => id

lemma Trail.within (h : Trail l T M qs u) : ∀ Q ∈ qs, Within T (Q.1 + Q.2) := by
  induction h with
  | start => simp
  | step _ _ b _ ih =>
    intro Q q
    rcases List.mem_cons.mp q with rfl|q
    · exact b
    · exact ih Q q

lemma Side.at (h : Side l P u v) : u ∈ P.1 + P.2 ∧ v ∈ P.1 + P.2 := by
  rcases h.2 with h|h <;> simp [h.1,h.2]

lemma Side.symm (h : Side l P u v) : Side l P v u :=
  ⟨h.1,h.2.elim (fun k => .inr k.symm) fun k => .inl k.symm⟩

lemma Trail.mem (h : Trail l T M qs u) : u ∈ M ∨ u ∈ bag l := by
  cases h with
  | start h => exact .inl h
  | step _ a => exact .inr (Multiset.mem_of_le a.1.le a.at.2)

/-! ## Lists of places -/

/-- The same path in the other direction. -/
def turned (r : List (Item (Arm ι) (Token ι))) : List (Item (Arm ι) (Token ι)) :=
  (r.map fun e => ⟨e.at_,e.b,e.a⟩).reverse

lemma turned_good {r : List (Item (Arm ι) (Token ι))} (g : Good (Side l) r) : Good (Side l) (turned r) := by
  refine ⟨?_,?_⟩
  · intro e m
    obtain ⟨f,mf,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp m)
    exact (g.1 f mf).symm
  · rw [turned,List.map_reverse,List.map_map]
    exact List.nodup_reverse.mpr g.2

lemma turned_chain {r : List (Item (Arm ι) (Token ι))}
    (h : List.IsChain (Next (Ports.flip (α:=ι))) r) : List.IsChain (Next (Ports.flip (α:=ι))) (turned r) := by
  rw [turned,List.isChain_reverse,List.isChain_map]
  refine h.imp fun e f n => ?_
  change Ports.flip e.b = f.a at n
  change Ports.flip f.a = e.b
  rw [← n,Ports.flip_flip]

/-- Follow a trail and then a list of places. -/
lemma Trail.prepend (h : Trail l T M qs u) : ∀ {r : List (Item (Arm ι) (Token ι))}, Good (Side l) r →
    List.IsChain (Next (Ports.flip (α:=ι))) r → (∃ e, r.head? = some e ∧ e.a = Ports.flip u) →
    (∀ Q ∈ qs, Q ∉ r.map Item.at_) → ∃ r', Good (Side l) r' ∧
      List.IsChain (Next (Ports.flip (α:=ι))) r' ∧ (∃ e, r'.head? = some e ∧ Ports.flip e.a ∈ M) ∧
      r'.getLast? = r.getLast? ∧ (∀ Q, Q ∈ r'.map Item.at_ ↔ Q ∈ qs ∨ Q ∈ r.map Item.at_) := by
  induction h with
  | start h =>
    rintro r g c ⟨e,he,ea⟩ -
    exact ⟨r,g,c,⟨e,he,by rw [ea,Ports.flip_flip]; exact h⟩,rfl,by simp⟩
  | @step qs u v Q _ a _ n ih =>
    rintro r g c ⟨e,he,ea⟩ d
    have g₁ : Good (Side l) (⟨Q,Ports.flip u,v⟩ :: r) := by
      refine ⟨fun f m => ?_,?_⟩
      · rcases List.mem_cons.mp m with rfl|m
        · exact a
        · exact g.1 f m
      · rw [List.map_cons,List.nodup_cons]
        exact ⟨d Q List.mem_cons_self,g.2⟩
    have c₁ : List.IsChain (Next (Ports.flip (α:=ι))) (⟨Q,Ports.flip u,v⟩ :: r) := by
      cases r with
      | nil => cases he
      | cons f r =>
        cases he
        exact List.isChain_cons_cons.mpr ⟨ea.symm,c⟩
    obtain ⟨r',g',c',h',l',m'⟩ := ih g₁ c₁ ⟨_,rfl,rfl⟩ (by
      intro R hR m
      rcases List.mem_cons.mp m with rfl|m
      · exact n hR
      · exact d R (List.mem_cons_of_mem _ hR) m)
    refine ⟨r',g',c',h',l'.trans ?_,fun R => (m' R).trans ?_⟩
    · cases r with
      | nil => cases he
      | cons => simp
    · simp only [List.map_cons,List.mem_cons]; tauto

/-- Two trails that meet at a tensor put it into every subnet around their starts. -/
lemma meet (V : Subnet E l) (hM : ∀ u ∈ M, u.1 ∈ E) (a : Trail l T M qs (Ports.flip t))
    (b : Trail l S M ps (Ports.flip s)) (h : Side l Q t s) (na : Q ∉ qs) (nb : Q ∉ ps)
    (d : ∀ R ∈ qs, R ∉ ps) : Within E (Q.1 + Q.2) := by
  obtain ⟨r,g,c,⟨e,he,ea⟩,la,mr⟩ := a.prepend (r:=[⟨Q,t,s⟩])
    ⟨by rintro e m; obtain rfl := List.mem_singleton.mp m; exact h,by simp⟩
    (List.isChain_singleton _) ⟨_,rfl,by simp⟩ (by rintro R hR m; simp at m; exact na (m ▸ hR))
  obtain ⟨r',g',c',⟨f,hf,fa⟩,lb,mr'⟩ := b.prepend (turned_good g) (turned_chain c)
    ⟨⟨Q,s,t⟩,by rw [turned,List.head?_reverse,List.getLast?_map,la]; rfl,by simp⟩ (by
      intro R hR m
      rw [turned,List.map_reverse,List.mem_reverse,List.map_map] at m
      rcases (mr R).mp m with q|q
      · exact d R q hR
      · simp at q; exact nb (q ▸ hR))
  have q : Q ∈ r'.map Item.at_ := (mr' Q).mpr (.inr (by
    rw [turned,List.map_reverse,List.mem_reverse,List.map_map]
    exact (mr Q).mpr (.inr (by simp))))
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp q
  refine V.stays r' g' c' ⟨f,hf,hM (Ports.flip f.a) fa⟩ ⟨⟨e.at_,e.b,e.a⟩,?_,hM (Ports.flip e.a) ea⟩ z hz
  rw [lb,turned,List.getLast?_reverse,List.head?_map,he]; rfl

/-! ## The least deletable subnet is contiguous -/

lemma Tens.same (d : (bag l).Nodup) (h : Tens l Q) {x : Token ι} (a : Side l Q u v) (b : Side l Q u x)
    (c : Side l Q s v) : Side l Q s x := by
  have := fun x => h.apart d (u:=x)
  refine ⟨h,?_⟩
  have a := a.2; have b := b.2; have c := c.2
  grind

/-- Follow a list of places up to one of them. -/
lemma along (d : (bag l).Nodup) (sub : C ⊆ D) : ∀ (r : List (Item (Arm ι) (Token ι))) {qs t e₀},
    r.head? = some e₀ → Good (Side l) r → List.IsChain (Next (Ports.flip (α:=ι))) r →
    (∀ e ∈ r, Within D (e.at_.1 + e.at_.2)) → Trail l D M qs (Ports.flip t) → Side l e₀.at_ t e₀.b →
    (∀ Q ∈ qs, Q ∉ r.map Item.at_) → ∀ e ∈ r, ∀ x, Side l e.at_ e.a x →
      ∃ ps, Trail l D M ps x := by
  intro r
  induction r with
  | nil => intro _ _ _ h; cases h
  | cons f r ih =>
    intro qs t e₀ h g c w tr sd n e m x sx
    cases h
    have go {x} (sx : Side l f.at_ f.a x) : Trail l D M (f.at_ :: qs) x := by
      have q := g.1 f List.mem_cons_self
      exact .step tr (by rw [Ports.flip_flip]; exact q.1.same d q sx sd) (w f List.mem_cons_self)
        fun k => n _ k (by simp)
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨_,go sx⟩
    cases r with
    | nil => cases m
    | cons z r =>
      obtain ⟨nx,c⟩ := List.isChain_cons_cons.mp c
      have nx : Ports.flip f.b = z.a := nx
      have last := go (g.1 f List.mem_cons_self)
      have g' := g.sub (List.sublist_cons_self _ _)
      refine ih (t:=z.a) rfl g' c (fun e m => w e (List.mem_cons_of_mem _ m))
        (by rw [← nx,Ports.flip_flip]; exact last) (g'.1 z List.mem_cons_self) ?_ e m x sx
      intro Q hQ q
      rcases List.mem_cons.mp hQ with rfl|hQ
      · have := g.2; rw [List.map_cons,List.nodup_cons] at this; exact this.1 q
      · exact n Q hQ (List.mem_cons_of_mem _ q)

/-- The sets that a deletion of the second arm of P may use, without the condition on the first arm. -/
structure Shut (l : List (Val ι)) (P : Arm ι) (S : Set ι) : Prop where
  subnet : Subnet S l
  gone : Within S P.2
  clean : ∀ Q, Tens l Q → Q ≠ P → Q ≠ P.swap → Clean S Q

/-- The smallest set of this kind. -/
def least (l : List (Val ι)) (P : Arm ι) : Set ι := ⋂₀ {S | Shut l P S}

abbrev arm (P : Arm ι) : Set (Token ι) := {u | u ∈ P.2}

lemma least_le (h : Shut l P S) : least l P ⊆ S := fun _ m => m S h

lemma closed_least (l : List (Val ι)) (P : Arm ι) : Shut l P (least l P) := by
  refine ⟨subnet_inter _ fun _ h => h.subnet,fun u m S h => h.gone u m,fun Q t n₁ n₂ => ?_⟩
  exact ⟨fun h u m S k => (k.clean Q t n₁ n₂).mp (fun v n => h v n S k) u m,
    fun h u m S k => (k.clean Q t n₁ n₂).mpr (fun v n => h v n S k) u m⟩

section

variable (h : Raw name l) (tP : Tens l P ∨ Tens l P.swap)
include h tP

/-- The least set can be deleted together with the second arm. -/
theorem least_deletes : Deletes l P (least l P) := by
  obtain ⟨S,D⟩ := exists_delete h P tP
  have le := least_le (l:=l) (P:=P) (S:=S) ⟨D.subnet,D.gone,D.clean⟩
  have c := closed_least l P
  exact ⟨c.subnet,le.trans D.sub,c.gone,fun u m i => D.stays u m (le i),c.clean,
    fun Q q w u m i => D.above Q q w u m (le i)⟩

lemma not_whole : ¬ Within (least l P) (P.1 + P.2) := by
  intro w
  obtain ⟨⟨u,m⟩,-⟩ := arms_ne tP
  exact (least_deletes h tP).stays u m (w u (Multiset.mem_add.mpr (.inl m)))

/-- A trail arrives from below at every tensor outside that meets the set. -/
lemma entry (jC : Joint l (arm P) C) (hM : ∀ u ∈ arm P, u.1 ∈ C) (tQ : Tens l Q)
    (inn : Within (least l P) (Q.1 + Q.2)) (out : ¬ Within C (Q.1 + Q.2)) (sd : Side l Q t v)
    (i : t.1 ∈ C) : ∃ qs t', Trail l C (arm P) qs (Ports.flip t') ∧ Side l Q t' v := by
  have d := h.distinct
  obtain ⟨qs,u,tr,e⟩ := jC _ i
  have u' : u = Ports.flip t ∨ u = t := by
    obtain ⟨u,a⟩ := u; obtain ⟨t,b⟩ := t
    obtain rfl : u = t := e
    cases a <;> cases b <;> simp [Ports.flip]
  rcases u' with rfl|rfl
  · exact ⟨qs,t,tr,sd⟩
  have ap := fun x => tQ.apart d (u:=x)
  cases tr with
  | start mu =>
    exfalso
    have mu : u ∈ P.2 := mu
    have key {R : Arm ι} (tR : Tens l R) (e : R = P ∨ R = P.swap) : False := by
      have w : Within (least l P) (R.1 + R.2) → False := by
        intro w
        refine not_whole h tP ?_
        rcases e with rfl|rfl
        · exact w
        · intro x m; exact w x (by simp only [Prod.fst_swap,Prod.snd_swap,Multiset.mem_add] at m ⊢; tauto)
      have apR := fun x => tR.apart d (u:=x)
      have mR : u ∈ R.1 + R.2 := by rcases e with rfl|rfl <;> simp [mu]
      rcases tR.nested d tQ mR sd.at.1 with rfl|a|a
      · exact w inn
      · exact w fun x m => inn x (Multiset.mem_add.mpr (a.elim (fun a => .inl (a x m)) fun a => .inr (a x m)))
      · refine out fun x m => hM x ?_
        change x ∈ P.2
        have mQ := sd.at.1
        rcases e with rfl|rfl <;> rcases a with a|a
        · exact (apR u (a u mQ) mu).elim
        · exact a x m
        · exact a x m
        · exact (apR u mu (a u mQ)).elim
    rcases tP with a|a
    · exact key a (.inl rfl)
    · exact key a (.inr rfl)
  | @step qs u' _ R tr sR w n =>
    refine ⟨qs,Ports.flip u',by rwa [Ports.flip_flip],tQ,?_⟩
    rcases sR.1.nested d tQ sR.at.2 sd.at.1 with rfl|a|a
    · exact (out w).elim
    · have x := sR.at
      have y := sd.2
      rcases a with a|a
      · have p := a _ x.1; have q := a _ x.2
        exact .inl ⟨p,(y.resolve_right fun z => ap _ q z.1).2⟩
      · have p := a _ x.1; have q := a _ x.2
        exact .inr ⟨p,(y.resolve_left fun z => ap _ z.1 q).2⟩
    · exact (out fun x m => w x (Multiset.mem_add.mpr
        (a.elim (fun a => .inl (a x m)) fun a => .inr (a x m)))).elim

/-- A path leads from the second arm to every place of the least set. -/
theorem least_joint : Joint l (arm P) (least l P) := by
  have d := h.distinct
  let F : Set (Set ι) := {D | D ⊆ least l P ∧ (∀ u ∈ arm P, u.1 ∈ D) ∧ Joint l (arm P) D}
  let C := ⋃₀ F
  have base : {i | ∃ u ∈ arm P, u.1 = i} ∈ F := by
    refine ⟨?_,fun u m => ⟨u,m,rfl⟩,?_⟩
    · rintro _ ⟨u,m,rfl⟩; exact (closed_least l P).gone u m
    · rintro i ⟨u,m,e⟩; exact ⟨[],u,.start m,e⟩
  have sub : C ⊆ least l P := Set.sUnion_subset fun _ h => h.1
  have hM : ∀ u ∈ arm P, u.1 ∈ C := fun u m => ⟨_,base,u,m,rfl⟩
  have jC : Joint l (arm P) C := by
    rintro i ⟨D,m,hi⟩
    obtain ⟨qs,u,t,e⟩ := m.2.2 i hi
    exact ⟨qs,u,t.grow (Set.subset_sUnion_of_mem m),e⟩
  have grow {W : Set ι} (w : W ⊆ least l P) (j : ∀ i ∈ W, ∃ qs u, Trail l (C ∪ W) (arm P) qs u ∧ u.1 = i) :
      W ⊆ C := by
    have : C ∪ W ∈ F := by
      refine ⟨Set.union_subset sub w,fun u m => .inl (hM u m),?_⟩
      rintro i (hi|hi)
      · obtain ⟨qs,u,t,e⟩ := jC i hi
        exact ⟨qs,u,t.grow Set.subset_union_left,e⟩
      · exact j i hi
    exact Set.subset_union_right.trans (Set.subset_sUnion_of_mem this)
  -- both arms or neither
  have half {Q : Arm ι} (tQ : Tens l Q) {A B : Multiset (Token ι)}
      (tot : ∀ u, u ∈ Q.1 + Q.2 ↔ u ∈ A ∨ u ∈ B) (sd : ∀ u ∈ A, ∀ v ∈ B, Side l Q u v)
      (ne : ∃ u, u ∈ A) (inn : Within (least l P) (Q.1 + Q.2)) (a : Within C A) : Within C B := by
    by_contra no
    have out : ¬ Within C (Q.1 + Q.2) := fun k => no fun u m => k u ((tot u).mpr (.inr m))
    have w : {i | ∃ u ∈ Q.1 + Q.2, u.1 = i} ⊆ C := by
      apply grow
      · rintro _ ⟨u,m,rfl⟩; exact inn u m
      · rintro _ ⟨u,m,rfl⟩
        rcases (tot u).mp m with q|q
        · obtain ⟨qs,u',t,e⟩ := jC _ (a u q)
          exact ⟨qs,u',t.grow Set.subset_union_left,e⟩
        · obtain ⟨t,ht⟩ := ne
          obtain ⟨qs,t',tr,s'⟩ := entry h tP jC hM tQ inn out (sd t ht u q) (a t ht)
          refine ⟨Q :: qs,u,.step (tr.grow Set.subset_union_left) (by rwa [Ports.flip_flip])
            (fun x m => .inr ⟨x,m,rfl⟩) fun k => out (tr.within Q k),rfl⟩
    exact out fun u m => w ⟨u,m,rfl⟩
  have cl : Shut l P C := by
    refine ⟨?_,fun u m => hM u m,?_⟩
    · rintro r g ch o ⟨e,he,ia⟩ ⟨f,hf,ib⟩
      have ch' := ch.imp fun _ _ h => h.1
      have inn := (closed_least l P).subnet.stays r g ch' ⟨e,he,sub ia⟩ ⟨f,hf,sub ib⟩
      have me := List.mem_of_head? he
      have mf := List.mem_of_getLast? hf
      have w : {i | ∃ e ∈ r, ∃ u ∈ e.at_.1 + e.at_.2, u.1 = i} ⊆ C := by
        apply grow
        · rintro _ ⟨e,m,u,n,rfl⟩; exact inn e m u n
        rintro _ ⟨z,mz,u,mu,rfl⟩
        have ins : ∀ z ∈ r, Within (C ∪ {i | ∃ e ∈ r, ∃ u ∈ e.at_.1 + e.at_.2, u.1 = i})
            (z.at_.1 + z.at_.2) := fun z mz u mu => .inr ⟨z,mz,u,mu,rfl⟩
        have sz := g.1 z mz
        have ends : Side l z.at_ z.a u ∨ Side l z.at_ z.b u := by
          have q := sz.2
          rcases Multiset.mem_add.mp mu with n|n <;> rcases q with q|q
          · exact .inr ⟨sz.1,.inr ⟨q.2,n⟩⟩
          · exact .inl ⟨sz.1,.inr ⟨q.1,n⟩⟩
          · exact .inl ⟨sz.1,.inl ⟨q.1,n⟩⟩
          · exact .inr ⟨sz.1,.inl ⟨q.2,n⟩⟩
        have se := g.1 e me
        have sf := g.1 f mf
        rcases ends with su|su
        · obtain ⟨qs,t',tr,s'⟩ := entry h tP jC hM se.1 (inn e me) (o e me) se ia
          obtain ⟨ps,t⟩ := along d subset_rfl r he g ch' ins (tr.grow Set.subset_union_left) s' (by
            intro Q hQ m
            obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
            exact o y my (tr.within _ hQ)) z mz u su
          exact ⟨ps,u,t,rfl⟩
        · obtain ⟨qs,t',tr,s'⟩ := entry h tP jC hM sf.1 (inn f mf) (o f mf) sf.symm ib
          have mt {y} (my : y ∈ turned r) : ∃ x ∈ r, y = ⟨x.at_,x.b,x.a⟩ := by
            obtain ⟨x,mx,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp my)
            exact ⟨x,mx,rfl⟩
          obtain ⟨ps,t⟩ := along d subset_rfl (turned r) (e₀:=⟨f.at_,f.b,f.a⟩)
            (by rw [turned,List.head?_reverse,List.getLast?_map,hf]; rfl) (turned_good g)
            (turned_chain ch') (fun y my => by obtain ⟨x,mx,rfl⟩ := mt my; exact ins x mx)
            (tr.grow Set.subset_union_left) s' (by
              intro Q hQ m
              obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
              obtain ⟨x,mx,rfl⟩ := mt my
              exact o x mx (tr.within _ hQ)) ⟨z.at_,z.b,z.a⟩
            (List.mem_reverse.mpr (List.mem_map.mpr ⟨z,mz,rfl⟩)) u su
          exact ⟨ps,u,t,rfl⟩
      exact o e me fun u m => w ⟨e,me,u,m,rfl⟩
    · intro Q tQ n₁ n₂
      have cE := (closed_least l P).clean Q tQ n₁ n₂
      have both (a : Within (least l P) Q.1) (b : Within (least l P) Q.2) :
          Within (least l P) (Q.1 + Q.2) := fun u m => (Multiset.mem_add.mp m).elim (a u) (b u)
      have ne := arms_ne (.inl tQ)
      constructor
      · intro a
        have a' : Within (least l P) Q.1 := fun u m => sub (a u m)
        exact half tQ (fun _ => Multiset.mem_add) (fun u m v n => ⟨tQ,.inl ⟨m,n⟩⟩) ne.1 (both a' (cE.mp a')) a
      · intro a
        have a' : Within (least l P) Q.2 := fun u m => sub (a u m)
        exact half tQ (fun _ => Multiset.mem_add.trans or_comm) (fun u m v n => ⟨tQ,.inr ⟨m,n⟩⟩) ne.2
          (both (cE.mpr a') a') a
  exact (sub.antisymm (least_le cl)) ▸ jC

end

end PWS.LKStar.McKinley
