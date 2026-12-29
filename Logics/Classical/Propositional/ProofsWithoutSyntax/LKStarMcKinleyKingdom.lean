import ProofsWithoutSyntax.LKStarMcKinleySteps

/-!
# Subnets, kingdoms and the choice of a cut

Intersections of subnets are subnets, so every set of wires has a smallest subnet around
it, its kingdom. Three existence statements follow by induction on a sequentialization:
some cut has a negative side whose kingdom avoids the positive sides of all chosen cuts,
some cut lies in a subnet without any other cut, and the subtree against a default
weakening lies in a subnet that can be deleted.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.McKinley

open PWS.LKStar.Formula PWS.LKStar.Image PWS.LKStar.Graph
open Perm (Val andVal annotate)

variable {ι : Type} {l m k : List (Val ι)} {P Q c : Arm ι} {S : Set ι} {name : ι → ℕ}

/-! ## Induction along a sequentialization -/

/-- The list k is l and m side by side, with the new tensor c between them if new holds. -/
structure Joined (l m k : List (Val ι)) (new : Prop) (c : Arm ι) : Prop where
  left : ∃ name, Raw name l
  right : ∃ name, Raw name m
  apart : ∀ u ∈ bag l, ∀ v ∈ bag m, u.1 ≠ v.1
  sum : bag k = bag l + bag m
  tens : ∀ Q, Tens k Q ↔ Tens l Q ∨ Tens m Q ∨ new ∧ Q = c
  arms : new → (∀ u ∈ c.1, u ∈ bag l) ∧ ∀ u ∈ c.2, u ∈ bag m

lemma apart_of (p : Paired m) (d : (bag l + bag m).Nodup) : ∀ u ∈ bag l, ∀ v ∈ bag m, u.1 ≠ v.1 := by
  rintro ⟨x,s⟩ hu ⟨y,t⟩ hv e
  obtain rfl : x = y := e
  by_cases h : s = t
  · subst h; exact add_apart d hu hv
  · have := p _ hv
    have e : Ports.flip ((x,t) : Token ι) = (x,s) := by cases s <;> cases t <;> simp_all [Ports.flip]
    rw [e] at this
    exact add_apart d hu this

lemma vals_exchange {Γ Δ : Seq} (s : Swap Γ Δ) (n : Net ι Γ) :
    (vals n).Perm (vals (Forest.exchange s n)) := by
  induction s with
  | here => exact .swap ..
  | keep _ ih => exact .cons _ (ih n.2)

theorem raw_induction {p : List (Val ι) → Prop} (ax : ∀ a i, p [atom a false i,atom a true i])
    (same : ∀ {l m}, bag l = bag m → (∀ Q, Tens l Q ↔ Tens m Q) → p l → p m)
    (join : ∀ {l m k new c}, Joined l m k new c → p l → p m → p k)
    (h : Raw name l) (ne : l ≠ []) : p l := by
  obtain ⟨d,f,e⟩ := build_of_raw h ne
  have eq : vals (LKStar.annotate d f) = l := (congrArg vals e).trans (vals_pack _)
  have i := injective_of_bag d f (by rw [eq]; exact h.distinct)
  rw [← eq]
  clear h ne e eq
  suffices ∀ (Γ : Seq) (d : Deriv Γ) (f : d.Wire → ι), Function.Injective f →
      p (vals (LKStar.annotate d f)) from this _ d f i
  clear i f d
  intro Γ d f i
  have cons {v : Val ι} {l : List (Val ι)} {Q} : Tens (v :: l) Q ↔ Arms v.1 v.2 Q ∨ Tens l Q := tens_cons
  have app {l m : List (Val ι)} {Q} : Tens (l ++ m) Q ↔ Tens l Q ∨ Tens m Q := by
    simp [Tens,or_and_right,exists_or]
  induction d with
  | ax a => exact ax a _
  | ex s q ih =>
    have pm := vals_exchange s (LKStar.annotate q f)
    refine same (bag_perm pm) (fun Q => ?_) (ih f i)
    change (∃ v ∈ _, _) ↔ ∃ v ∈ vals (Forest.exchange s (LKStar.annotate q f)), _
    simp only [← pm.mem_iff]
  | or₀ B q ih =>
    refine same ?_ (fun Q => ?_) (ih f i)
    · exact congrArg (· + _) (supp_left _).symm
    · change Tens (_ :: _) Q ↔ Tens (_ :: _) Q
      rw [cons,cons]; exact Iff.rfl
  | or₁ A q ih =>
    refine same ?_ (fun Q => ?_) (ih f i)
    · exact congrArg (· + _) (supp_right _).symm
    · change Tens (_ :: _) Q ↔ Tens (_ :: _) Q
      rw [cons,cons]; exact Iff.rfl
  | or₂ q ih =>
    refine same ?_ (fun Q => ?_) (ih f i)
    · exact (add_assoc _ _ _).symm.trans (congrArg (· + _) (supp_both _ _).symm)
    · change Tens (_ :: _ :: _) Q ↔ Tens (_ :: _) Q
      rw [cons,cons,cons,← or_assoc]; exact Iff.rfl
  | ctr c q ih =>
    refine same ?_ (fun Q => ?_) (ih f i)
    · exact (add_assoc _ _ _).symm.trans (congrArg (· + _) (supp_ctr c _ _).symm)
    · change Tens (_ :: _ :: _) Q ↔ Tens (_ :: _) Q
      rw [cons,cons,cons,← or_assoc]
      exact or_congr_left (arms_ctr c _ _).symm
  | mix q r ih ik =>
    have a := i.comp Sum.inl_injective
    have b := i.comp Sum.inr_injective
    obtain ⟨n₁,r₁,-⟩ := raw_of_annotate q a
    obtain ⟨n₂,r₂,-⟩ := raw_of_annotate r b
    obtain ⟨n,r₀,-⟩ := raw_of_annotate (.mix q r) i
    have e : vals (LKStar.annotate (.mix q r) f) = vals (LKStar.annotate q (f ∘ Sum.inl)) ++
      vals (LKStar.annotate r (f ∘ Sum.inr)) := vals_append _ _
    rw [e] at r₀ ⊢
    have d := r₀.distinct
    rw [bag_append] at d
    exact join (new:=False) (c:=(0,0)) ⟨⟨_,r₁⟩,⟨_,r₂⟩,apart_of r₂.paired d,bag_append _ _,
      fun Q => by rw [app]; simp,False.elim⟩ (ih _ a) (ik _ b)
  | @and Γ Δ A B q r ih ik =>
    have a := i.comp Sum.inl_injective
    have b := i.comp Sum.inr_injective
    obtain ⟨n₁,r₁,-⟩ := raw_of_annotate q a
    obtain ⟨n₂,r₂,-⟩ := raw_of_annotate r b
    obtain ⟨n,r₀,-⟩ := raw_of_annotate (.and q r) i
    set x := LKStar.annotate q (f ∘ Sum.inl) with hx
    set y := LKStar.annotate r (f ∘ Sum.inr) with hy
    have e : vals (LKStar.annotate (.and q r) f) =
        andVal ⟨A,x.1⟩ ⟨B,y.1⟩ :: (vals x.2 ++ vals y.2) :=
      congrArg (List.cons (andVal (⟨A,x.1⟩ : Val ι) ⟨B,y.1⟩)) (vals_append _ _)
    have ex : vals x = ⟨A,x.1⟩ :: vals x.2 := rfl
    have ey : vals y = ⟨B,y.1⟩ :: vals y.2 := rfl
    rw [e] at r₀ ⊢
    have eb : bag (andVal ⟨A,x.1⟩ ⟨B,y.1⟩ :: (vals x.2 ++ vals y.2)) = bag (vals x) + bag (vals y) := by
      rw [ex,ey]
      simp only [bag_cons,bag_append,toks_and]
      exact add_add_add_comm _ _ _ _
    have d := r₀.distinct
    rw [eb] at d
    refine join (new:=True) (c:=(Perm.Val.toks ⟨A,x.1⟩,Perm.Val.toks ⟨B,y.1⟩))
      ⟨⟨_,r₁⟩,⟨_,r₂⟩,apart_of r₂.paired d,eb,fun Q => ?_,fun _ => ⟨?_,?_⟩⟩ (ih _ a) (ik _ b)
    · rw [ex,ey,cons,app,cons,cons,arms_and]
      tauto
    · intro u m; rw [ex,bag_cons]; exact Multiset.mem_add.mpr (.inl m)
    · intro u m; rw [ey,bag_cons]; exact Multiset.mem_add.mpr (.inl m)

/-! ## Subnets of a part -/

/-- The wires of a list. -/
def wires (l : List (Val ι)) : Set ι := {i | ∃ s, (i,s) ∈ bag l}

lemma mem_wires (p : Paired l) {u : Token ι} : u.1 ∈ wires l ↔ u ∈ bag l := by
  constructor
  · rintro ⟨s,h⟩
    obtain ⟨x,t⟩ := u
    by_cases e : s = t
    · subst e; exact h
    · have := p _ h
      have q : Ports.flip ((x,s) : Token ι) = (x,t) := by cases s <;> cases t <;> simp_all [Ports.flip]
      rwa [q] at this
  · exact fun h => ⟨u.2,h⟩

lemma flip_mem (p : Paired l) {u : Token ι} : Ports.flip u ∈ bag l ↔ u ∈ bag l :=
  ⟨fun h => by simpa using p _ h,p u⟩

lemma Side.mem {u v : Token ι} (h : Side l P u v) : u ∈ bag l ∧ v ∈ bag l :=
  (link_iff_side.mpr ⟨P,h⟩ : Link l u v).mem

section Path

variable {N T : Type} {w : T → T} {L : T → Prop} {r : List (Item N T)}

/-- A path that starts in L and never crosses stays in L. -/
lemma stay (inv : ∀ u, L (w u) ↔ L u) : ∀ {r : List (Item N T)}, List.IsChain (Next w) r →
    (∀ e ∈ r, L e.a ↔ L e.b) → (∃ e, r.head? = some e ∧ L e.a) → ∀ e ∈ r, L e.a ∧ L e.b := by
  intro r
  induction r with
  | nil => simp
  | cons f r ih =>
    rintro c h ⟨e,he,k⟩
    cases he
    have kb := (h f (by simp)).mp k
    intro e m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨k,kb⟩
    cases r with
    | nil => cases m
    | cons g r =>
      obtain ⟨n,c⟩ := List.isChain_cons_cons.mp c
      refine ih c (fun e m => h e (List.mem_cons_of_mem _ m)) ⟨g,rfl,?_⟩ e m
      rw [← n]; exact (inv _).mpr kb

/-- A bridge cannot be used by a path that comes back. -/
lemma bridge (inv : ∀ u, L (w u) ↔ L u) {c : N} (ch : List.IsChain (Next w) r)
    (nd : (r.map Item.at_).Nodup) (h : ∀ e ∈ r, e.at_ ≠ c → (L e.a ↔ L e.b))
    (x : ∀ e ∈ r, e.at_ = c → (L e.a ↔ ¬ L e.b)) (s : ∃ e, r.head? = some e ∧ L e.a)
    (t : ∃ e, r.getLast? = some e ∧ L e.b) : ∀ e ∈ r, e.at_ ≠ c ∧ L e.a ∧ L e.b := by
  by_cases n : ∃ e ∈ r, e.at_ = c
  · exfalso
    obtain ⟨e,m,he⟩ := n
    obtain ⟨p,q,rfl⟩ := List.mem_iff_append.mp m
    rw [List.map_append,List.map_cons] at nd
    have np : ∀ f ∈ p, f.at_ ≠ c := fun f k z =>
      List.disjoint_of_nodup_append nd (List.mem_map_of_mem k) (by rw [z,he]; simp)
    have nq : ∀ f ∈ q, f.at_ ≠ c := fun f k z =>
      (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1 (by rw [he,← z]; exact List.mem_map_of_mem k)
    obtain ⟨cp,cq,mid⟩ := List.isChain_append.mp ch
    have ea : L e.a := by
      cases k : p.getLast? with
      | none =>
        obtain ⟨f,hf,lf⟩ := s
        rw [List.getLast?_eq_none_iff.mp k] at hf
        cases hf; exact lf
      | some d =>
        obtain ⟨f,hf,lf⟩ := s
        have hp : p.head? = some f := by
          cases p with
          | nil => cases k
          | cons g p => exact hf
        have := stay inv cp (fun f k => h f (by simp [k]) (np f k)) ⟨f,hp,lf⟩ d
          (List.mem_of_getLast? k)
        have n := mid d k e rfl
        rw [← n]; exact (inv _).mpr this.2
    have eb := (x e m he).mp ea
    have := stay (L:=fun u => ¬ L u) (fun u => not_congr (inv u)) (r:=q)
      (List.IsChain.tail cq) (fun f k => not_congr (h f (by simp [k]) (nq f k)))
    obtain ⟨z,hz,lz⟩ := t
    cases q with
    | nil => simp at hz; subst hz; exact eb lz
    | cons g q =>
      have n := (List.isChain_cons_cons.mp cq).1
      have k := this ⟨g,rfl,by rw [← n]; exact fun k => eb ((inv _).mp k)⟩ z
        (List.mem_of_getLast? (by simpa using hz))
      exact k.2 lz
  · push Not at n
    exact fun e m => ⟨n e m,stay inv ch (fun e m => h e m (n e m)) s e m⟩

end Path

/-- A path in the joined list between two places of one part stays in the part. -/
lemma Joined.inner {new : Prop} (j : Joined l m k new c) {r : List (Item (Arm ι) (Token ι))}
    {b : Bool} (g : Good (Side k) r) (ch : List.IsChain (Next (Ports.flip (α:=ι))) r)
    (s : ∃ e, r.head? = some e ∧ e.a ∈ bag (cond b l m))
    (t : ∃ e, r.getLast? = some e ∧ e.b ∈ bag (cond b l m)) : Good (Side (cond b l m)) r := by
  obtain ⟨⟨n₁,rl⟩,⟨n₂,rm⟩,ap,-,ten,arm⟩ := j
  have no {u : Token ι} (a : u ∈ bag l) (b : u ∈ bag m) : False := ap u a u b rfl
  have tl {P u v} (h : Tens l P) (s : Side k P u v) : u ∈ bag l ∧ v ∈ bag l := Side.mem ⟨h,s.2⟩
  have tm {P u v} (h : Tens m P) (s : Side k P u v) : u ∈ bag m ∧ v ∈ bag m := Side.mem ⟨h,s.2⟩
  have key : ∀ e ∈ r, Side k e.at_ e.a e.b := g.1
  have cr {e : Item (Arm ι) (Token ι)} (m' : e ∈ r) (n : new) (he : e.at_ = c) :
      e.a ∈ bag l ∧ e.b ∈ bag m ∨ e.a ∈ bag m ∧ e.b ∈ bag l := by
    obtain ⟨-,h⟩ := key e m'
    rw [he] at h
    obtain ⟨x,y⟩ := arm n
    exact h.imp (fun h => ⟨x _ h.1,y _ h.2⟩) fun h => ⟨y _ h.1,x _ h.2⟩
  have pr : ∀ b, Paired (cond b l m) := by
    intro b; cases b
    · exact rm.paired
    · exact rl.paired
  by_cases n : new
  case neg =>
    have := stay (L:=fun u => u ∈ bag (cond b l m)) (fun u => flip_mem (pr b)) ch (fun e m' => ?_) s
    · refine ⟨fun e m' => ⟨?_,(key e m').2⟩,g.2⟩
      have q := this e m'
      rcases (ten _).mp (key e m').1 with h|h|h
      · cases b
        · exact (no (tl h (key e m')).1 q.1).elim
        · exact h
      · cases b
        · exact h
        · exact (no q.1 (tm h (key e m')).1).elim
      · exact (n h.1).elim
    · rcases (ten _).mp (key e m').1 with h|h|h
      · have := tl h (key e m')
        cases b
        · exact ⟨fun k => (no this.1 k).elim,fun k => (no this.2 k).elim⟩
        · exact ⟨fun _ => this.2,fun _ => this.1⟩
      · have := tm h (key e m')
        cases b
        · exact ⟨fun _ => this.2,fun _ => this.1⟩
        · exact ⟨fun k => (no k this.1).elim,fun k => (no k this.2).elim⟩
      · exact (n h.1).elim
  case pos =>
    have := bridge (L:=fun u => u ∈ bag (cond b l m)) (fun u => flip_mem (pr b)) (c:=c) ch g.2
      (fun e m' ne => ?_) (fun e m' he => ?_) s t
    · refine ⟨fun e m' => ⟨?_,(key e m').2⟩,g.2⟩
      have q := this e m'
      rcases (ten _).mp (key e m').1 with h|h|h
      · cases b
        · exact (no (tl h (key e m')).1 q.2.1).elim
        · exact h
      · cases b
        · exact h
        · exact (no q.2.1 (tm h (key e m')).1).elim
      · exact (q.1 h.2).elim
    · rcases (ten _).mp (key e m').1 with h|h|h
      · have := tl h (key e m')
        cases b
        · exact ⟨fun k => (no this.1 k).elim,fun k => (no this.2 k).elim⟩
        · exact ⟨fun _ => this.2,fun _ => this.1⟩
      · have := tm h (key e m')
        cases b
        · exact ⟨fun _ => this.2,fun _ => this.1⟩
        · exact ⟨fun k => (no k this.1).elim,fun k => (no k this.2).elim⟩
      · exact (ne h.2).elim
    · rcases cr m' n he with h|h <;> cases b <;> simp only [Bool.cond_true,Bool.cond_false]
      · exact ⟨fun k => (no h.1 k).elim,fun k => (k h.2).elim⟩
      · exact ⟨fun _ k => no k h.2,fun _ => h.1⟩
      · exact ⟨fun _ k => no h.2 k,fun _ => h.1⟩
      · exact ⟨fun k => (no k h.1).elim,fun k => (k h.2).elim⟩

/-- A subnet of one part is a subnet of the joined list. -/
lemma Joined.subnet {new : Prop} (j : Joined l m k new c) {b : Bool} (V : Subnet S (cond b l m))
    (w : S ⊆ wires (cond b l m)) : Subnet S k := by
  have pr : Paired (cond b l m) := by
    cases b
    · exact j.right.choose_spec.paired
    · exact j.left.choose_spec.paired
  rintro r g ch o ⟨e,he,ie⟩ ⟨f,hf,jf⟩
  refine V r (j.inner g (ch.imp fun _ _ h => h.1) ⟨e,he,(mem_wires pr).mp (w ie)⟩
    ⟨f,hf,(mem_wires pr).mp (w jf)⟩) ch o ⟨e,he,ie⟩ ⟨f,hf,jf⟩

lemma subnet_all (h : wires l ⊆ S) : Subnet S l := by
  rintro r g - o ⟨e,he,-⟩ -
  have m := List.mem_of_head? he
  exact o e m fun u n => h ⟨u.2,Multiset.mem_of_le (g.1 e m).1.le n⟩

lemma subnet_congr (h : ∀ Q, Tens l Q ↔ Tens m Q) : Subnet S l ↔ Subnet S m := by
  have : Side l = Side m := by funext P u v; simp only [Side,h]
  unfold Subnet
  rw [this]

lemma Joined.keeps {new : Prop} (j : Joined l m k new c) (b : Bool) :
    wires (cond b l m) ⊆ wires k := by
  rintro i ⟨s,h⟩
  refine ⟨s,?_⟩
  rw [j.sum]
  cases b
  · exact Multiset.mem_add.mpr (.inr h)
  · exact Multiset.mem_add.mpr (.inl h)

/-! ## The choice of a cut -/

/-- Among oriented tensors there is one whose second arm lies in a subnet that avoids
the first arms of all of them. -/
theorem exists_free (h : Raw name l) (M : Arm ι → Prop) (t : ∀ P, M P → Tens l P ∨ Tens l P.swap)
    (one : ∀ P, M P → ¬ M P.swap) (ne : ∃ P, M P) :
    ∃ P S, M P ∧ Subnet S l ∧ S ⊆ wires l ∧ Within S P.2 ∧
      ∀ Q, M Q → ∀ u ∈ Q.1, u.1 ∉ S := by
  have nl : l ≠ [] := by
    rintro rfl
    obtain ⟨P,h⟩ := ne
    rcases t P h with ⟨_,m,_⟩|⟨_,m,_⟩ <;> cases m
  revert M
  refine raw_induction (p:=fun l => ∀ M : Arm ι → Prop, (∀ P, M P → Tens l P ∨ Tens l P.swap) →
    (∀ P, M P → ¬ M P.swap) → (∃ P, M P) → ∃ P S, M P ∧ Subnet S l ∧ S ⊆ wires l ∧ Within S P.2 ∧
      ∀ Q, M Q → ∀ u ∈ Q.1, u.1 ∉ S) ?_ ?_ ?_ h nl
  · rintro a i M t - ⟨P,h⟩
    rcases t P h with ⟨_,m,k⟩|⟨_,m,k⟩ <;> simp at m <;> rcases m with rfl|rfl <;> exact k.elim
  · intro l m b e ih M t one ne
    obtain ⟨P,S,a,V,w,k⟩ := ih M (fun P h => by rw [e,e]; exact t P h) one ne
    exact ⟨P,S,a,(subnet_congr e).mp V,by unfold wires at w ⊢; rwa [← b],k⟩
  · intro l m k new c j ih ik M t one ne
    have go (b : Bool) (hb : ∀ M : Arm ι → Prop, (∀ P, M P → Tens (cond b l m) P ∨
        Tens (cond b l m) P.swap) → (∀ P, M P → ¬ M P.swap) → (∃ P, M P) → ∃ P S, M P ∧ Subnet S (cond b l m) ∧
          S ⊆ wires (cond b l m) ∧ Within S P.2 ∧ ∀ Q, M Q → ∀ u ∈ Q.1, u.1 ∉ S)
        (o : ∀ P, M P → (Tens (cond b l m) P ∨ Tens (cond b l m) P.swap) ∨
          ∀ u ∈ P.1, u ∈ bag (cond b m l))
        (ex : ∃ P, M P ∧ (Tens (cond b l m) P ∨ Tens (cond b l m) P.swap)) :
        ∃ P S, M P ∧ Subnet S k ∧ S ⊆ wires k ∧ Within S P.2 ∧ ∀ Q, M Q → ∀ u ∈ Q.1, u.1 ∉ S := by
      obtain ⟨P,S,a,V,w,x,y⟩ := hb (fun P => M P ∧ (Tens (cond b l m) P ∨ Tens (cond b l m) P.swap))
        (fun P h => h.2) (fun P h k => one P h.1 k.1) ex
      refine ⟨P,S,a.1,j.subnet V w,w.trans (j.keeps b),x,fun Q hQ u hu i => ?_⟩
      rcases o Q hQ with h|h
      · exact y Q ⟨hQ,h⟩ u hu i
      · obtain ⟨s,z⟩ := w i
        cases b
        · exact j.apart _ (h u hu) _ z rfl
        · exact j.apart _ z _ (h u hu) rfl
    have place (P) (h : M P) : (Tens l P ∨ Tens l P.swap) ∨ (Tens m P ∨ Tens m P.swap) ∨
        new ∧ (P = c ∨ P.swap = c) := by
      rcases t P h with h|h <;> rcases (j.tens _).mp h with h|h|h <;> tauto
    have inn {l : List (Val ι)} {P : Arm ι} (h : Tens l P ∨ Tens l P.swap) :
        (∀ u ∈ P.1, u ∈ bag l) ∧ ∀ u ∈ P.2, u ∈ bag l := by
      rcases h with h|h
      · exact ⟨fun u m => Multiset.mem_of_le h.le (by simp [m]),fun u m => Multiset.mem_of_le h.le (by simp [m])⟩
      · exact ⟨fun u m => Multiset.mem_of_le h.le (by simp [m]),fun u m => Multiset.mem_of_le h.le (by simp [m])⟩
    have whole (b : Bool) : Subnet (wires (cond b l m)) k ∧ wires (cond b l m) ⊆ wires k := by
      exact ⟨j.subnet (subnet_all subset_rfl) subset_rfl,j.keeps b⟩
    by_cases x : ∃ P, M P ∧ new ∧ (P = c ∨ P.swap = c)
    · obtain ⟨P,hP,n,e⟩ := x
      obtain ⟨a₁,a₂⟩ := j.arms n
      -- search the part of the second arm of P
      obtain ⟨b,ib,arm₁,arm₂⟩ : ∃ b : Bool, (∀ M : Arm ι → Prop, (∀ P, M P → Tens (cond b l m) P ∨
          Tens (cond b l m) P.swap) → (∀ P, M P → ¬ M P.swap) → (∃ P, M P) →
          ∃ P S, M P ∧ Subnet S (cond b l m) ∧
          S ⊆ wires (cond b l m) ∧ Within S P.2 ∧ ∀ Q, M Q → ∀ u ∈ Q.1, u.1 ∉ S) ∧
          (∀ u ∈ P.1, u ∈ bag (cond b m l)) ∧ ∀ u ∈ P.2, u ∈ bag (cond b l m) := by
        rcases e with rfl|rfl
        · exact ⟨false,ik,a₁,a₂⟩
        · exact ⟨true,ih,a₂,a₁⟩
      have other (Q) (hQ : M Q) : (Tens (cond b l m) Q ∨ Tens (cond b l m) Q.swap) ∨
          ∀ u ∈ Q.1, u ∈ bag (cond b m l) := by
        rcases place Q hQ with h|h|⟨-,h⟩
        · cases b
          · exact .inr (inn h).1
          · exact .inl h
        · cases b
          · exact .inl h
          · exact .inr (inn h).1
        · right
          have : Q = P := by
            rcases e with e|e <;> rcases h with h|h
            · rw [h,e]
            · exact (one P hP (by rw [e,← h]; exact hQ)).elim
            · exact (one Q hQ (by rw [h,← e]; exact hP)).elim
            · exact Prod.swap_injective (h.trans e.symm)
          rw [this]; exact arm₁
      by_cases ex : ∃ P, M P ∧ (Tens (cond b l m) P ∨ Tens (cond b l m) P.swap)
      · exact go b ib other ex
      · refine ⟨P,_,hP,(whole b).1,(whole b).2,fun u h => ⟨u.2,arm₂ u h⟩,fun Q hQ u hu ⟨s,i⟩ => ?_⟩
        have h := (other Q hQ).resolve_left fun h => ex ⟨Q,hQ,h⟩
        cases b
        · exact j.apart _ (h u hu) _ i rfl
        · exact j.apart _ i _ (h u hu) rfl
    · have two (Q) (hQ : M Q) : (Tens l Q ∨ Tens l Q.swap) ∨ (Tens m Q ∨ Tens m Q.swap) :=
        (place Q hQ).imp_right fun h => h.resolve_right fun h => x ⟨Q,hQ,h⟩
      obtain ⟨P,hP⟩ := ne
      rcases two P hP with h|h
      · exact go true ih (fun Q hQ => (two Q hQ).imp_right fun h => (inn h).1) ⟨P,hP,h⟩
      · exact go false ik (fun Q hQ => (two Q hQ).symm.imp_right fun h => (inn h).1) ⟨P,hP,h⟩

/-- Some tensor lies in a subnet that contains no other one of the chosen tensors. -/
theorem exists_top (h : Raw name l) (M : Arm ι → Prop) (t : ∀ P, M P → Tens l P)
    (ne : ∃ P, M P) : ∃ P R, M P ∧ Subnet R l ∧ R ⊆ wires l ∧ Within R (P.1 + P.2) ∧
      ∀ Q, M Q → Within R (Q.1 + Q.2) → Q = P := by
  have nl : l ≠ [] := by
    rintro rfl
    obtain ⟨P,h⟩ := ne
    obtain ⟨_,m,_⟩ := t P h
    cases m
  revert M
  refine raw_induction (p:=fun l => ∀ M : Arm ι → Prop, (∀ P, M P → Tens l P) →
    (∃ P, M P) → ∃ P R, M P ∧ Subnet R l ∧ R ⊆ wires l ∧ Within R (P.1 + P.2) ∧
      ∀ Q, M Q → Within R (Q.1 + Q.2) → Q = P) ?_ ?_ ?_ h nl
  · rintro a i M t ⟨P,h⟩
    obtain ⟨_,m,k⟩ := t P h
    simp at m
    rcases m with rfl|rfl <;> exact k.elim
  · intro l m b e ih M t ne
    obtain ⟨P,R,a,V,w,k⟩ := ih M (fun P h => by rw [e]; exact t P h) ne
    exact ⟨P,R,a,(subnet_congr e).mp V,by unfold wires at w ⊢; rwa [← b],k⟩
  · intro l m k new c j ih ik M t ne
    have go (b : Bool) (hb : ∀ M : Arm ι → Prop, (∀ P, M P → Tens (cond b l m) P) → (∃ P, M P) →
        ∃ P R, M P ∧ Subnet R (cond b l m) ∧ R ⊆ wires (cond b l m) ∧ Within R (P.1 + P.2) ∧
          ∀ Q, M Q → Within R (Q.1 + Q.2) → Q = P) (ex : ∃ P, M P ∧ Tens (cond b l m) P) :
        ∃ P R, M P ∧ Subnet R k ∧ R ⊆ wires k ∧ Within R (P.1 + P.2) ∧
          ∀ Q, M Q → Within R (Q.1 + Q.2) → Q = P := by
      obtain ⟨P,R,a,V,w,x,y⟩ := hb (fun P => M P ∧ Tens (cond b l m) P) (fun P h => h.2) ex
      refine ⟨P,R,a.1,j.subnet V w,w.trans (j.keeps b),x,fun Q hQ i => ?_⟩
      have far {u : Token ι} (hu : u ∈ Q.1 + Q.2) (z : u ∈ bag (cond b m l)) : False := by
        obtain ⟨s,q⟩ := w (i u hu)
        cases b
        · exact j.apart _ z _ q rfl
        · exact j.apart _ q _ z rfl
      obtain ⟨v,hv,q⟩ := t Q hQ
      obtain ⟨⟨u₁,m₁⟩,⟨u₂,m₂⟩⟩ := q.ne
      have m₁' : u₁ ∈ Q.1 + Q.2 := by simp [m₁]
      rcases (j.tens _).mp (t Q hQ) with h|h|⟨n,rfl⟩
      · cases b
        · exact (far m₁' (Multiset.mem_of_le h.le m₁')).elim
        · exact y Q ⟨hQ,h⟩ i
      · cases b
        · exact y Q ⟨hQ,h⟩ i
        · exact (far m₁' (Multiset.mem_of_le h.le m₁')).elim
      · cases b
        · exact (far m₁' ((j.arms n).1 _ m₁)).elim
        · exact (far (by simp [m₂]) ((j.arms n).2 _ m₂)).elim
    by_cases a : ∃ P, M P ∧ Tens l P
    · exact go true ih a
    by_cases b : ∃ P, M P ∧ Tens m P
    · exact go false ik b
    obtain ⟨P,hP⟩ := ne
    have all (Q) (hQ : M Q) : Q = c := by
      rcases (j.tens _).mp (t Q hQ) with h|h|h
      · exact (a ⟨Q,hQ,h⟩).elim
      · exact (b ⟨Q,hQ,h⟩).elim
      · exact h.2
    exact ⟨P,wires k,hP,subnet_all subset_rfl,subset_rfl,
      fun u h => ⟨u.2,Multiset.mem_of_le (t P hP).le h⟩,fun Q hQ _ => (all Q hQ).trans (all P hP).symm⟩

end PWS.LKStar.McKinley
