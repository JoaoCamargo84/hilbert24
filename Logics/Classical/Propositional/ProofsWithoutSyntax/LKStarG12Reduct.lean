import ProofsWithoutSyntax.LKStarFGarbage
import ProofsWithoutSyntax.LKStarFLGc
import ProofsWithoutSyntax.LKStarNTransport

/-! # G12, c2: the directed rules have one normal form

`nrm t S` removes from a marked proof everything that dies if the roots in S die. In
contrast to `prune` it reads the marks of t. It is a tree without weakening, mark and
`∗`, or `∗` itself.

* `reduces`: a marked proof reduces to `nrm` under a stack of weakenings.
* `nrm_grow`: marking a root that is dead anyway changes nothing.
* `nrm_readdress`: `nrm` commutes with uniform readdressing.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Full

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm

variable {p q t u v a b : FPT} {x y z : Addr} {A B : Formula} {r : URule}
  {S T : Set Addr} {l : List Addr} {Γ Γ' : ASeq} {c d : ℕ}

/-! ## The normal form -/

/-- Rebuild a unary rule over what is left of its premise. -/
def reb (r : URule) (x : Addr) (Γ : ASeq) (a : FPT) : FPT :=
  match r with
  | .or₀ B => if a.concl (0::x) = none then a else .un (.or₀ B) x a
  | .or₁ A => if a.concl (1::x) = none then a else .un (.or₁ A) x a
  | .or₂ =>
    if a.concl (0::x) = none then
      if a.concl (1::x) = none then a else .un (.or₁ ((Γ (0::x)).getD (.lit 0 false))) x a
    else if a.concl (1::x) = none then .un (.or₀ ((Γ (1::x)).getD (.lit 0 false))) x a
    else .un .or₂ x a
  | .ctr =>
    if a.concl (2::x) = none then
      if a.concl (3::x) = none then a else a.readdress (dropCopy x 3)
    else if a.concl (3::x) = none then a.readdress (dropCopy x 2) else .un .ctr x a

/-- Mix with `∗` as unit. -/
def jn : FPT → FPT → FPT
  | .star, b => b
  | a, .star => a
  | a, b => .mix a b

/-- What is left of a marked proof if the roots in S die. -/
def nrm : FPT → Set Addr → FPT
  | .ax x y n, S => if x ∈ S ∨ y ∈ S then .star else .ax x y n
  | .ident x y A, S => if x ∈ S ∨ y ∈ S then .star else .ident x y A
  | .star, _ => .star
  | .mark x t, S => nrm t (insert x S)
  | .wk _ _ t, S => nrm t S
  | .un r x t, S => reb r x t.concl (nrm t (pull S r x))
  | .mix p q, S => jn (nrm p S) (nrm q S)
  | .and x p q, S =>
    if (nrm p (force S (0::x) (x ∈ S))).concl (0::x) = none then
      jn (nrm p (force S (0::x) (x ∈ S))) (nrm q (force S (1::x) True))
    else if (nrm q (force S (1::x) (x ∈ S))).concl (1::x) = none then
      jn (nrm p (force S (0::x) True)) (nrm q (force S (1::x) (x ∈ S)))
    else .and x (nrm p (force S (0::x) (x ∈ S))) (nrm q (force S (1::x) (x ∈ S)))

/-- The tree as a labelled part. The labels play no role. -/
def part : FPT → Part Unit
  | .star => .zero
  | t => .tree t fun _ => ()

@[simp] lemma node_part (t : FPT) : node (part t) = t := by cases t <;> rfl
@[simp] lemma part_concl (t : FPT) : (part t).concl = t.concl := by cases t <;> rfl

lemma part_ne (h : t.concl z ≠ none) : part t = .tree t fun _ => () := by
  cases t with
  | star => exact (h rfl).elim
  | _ => rfl

lemma node_jn (a b : FPT) : node ((part a).join (part b)) = jn a b := by
  cases a <;> cases b <;> rfl

lemma jn_concl (a b : FPT) : (jn a b).concl = mixOp a.concl b.concl := by
  cases a <;> cases b <;> first | rfl | (funext z; simp [jn,mixOp,FPT.concl])

lemma jn_none : (jn a b).concl z = none ↔ a.concl z = none ∧ b.concl z = none := by
  rw [jn_concl]; simp [mixOp]

lemma jn_readdress (σ : Addr → Addr) (a b : FPT) :
    (jn a b).readdress σ = jn (a.readdress σ) (b.readdress σ) := by
  cases a <;> cases b <;> rfl

/-- One copy is left. -/
lemma sole_left (h : FGood (.un .ctr x p)) (s : ∀ z, a.concl z ≠ none → p.concl z ≠ none)
    (n : a.concl (c::x) ≠ none) (d : ∀ z ∈ Inputs .ctr x, z ≠ c::x → a.concl z = none) :
    Sole a.concl x c := by
  refine ⟨n,?_⟩
  intro z nz e
  have w := s z nz
  have nx : z ≠ x := by rintro rfl; exact w h.1.2.2
  by_contra m
  have i : z ∈ Inputs .ctr x := by_contra fun i => w (h.cone_none e nx i)
  exact nz (d z i m)

lemma node_reb (h : FGood (.un r x p)) (ha : FGood a)
    (s : ∀ z, a.concl z ≠ none → p.concl z ≠ none) (Γ : ASeq) :
    node ((part a).rebuild r x Γ) = reb r x Γ a := by
  have un (r) {z} (n : a.concl z ≠ none) : node ((part a).unary r x) = .un r x a := by
    rw [part_ne n]; rfl
  cases r with
  | or₀ B | or₁ B =>
    simp only [Part.rebuild,reb,part_concl]
    split
    · exact node_part a
    next n => exact un _ n
  | or₂ =>
    simp only [Part.rebuild,reb,part_concl]
    split
    · split
      · exact node_part a
      next n => exact un _ n
    next n => split <;> exact un _ n
  | ctr =>
    have rise {c} (n : a.concl (c::x) ≠ none)
        (d : ∀ z ∈ Inputs .ctr x, z ≠ c::x → a.concl z = none) :
        node ((part a).rise x c) = a.readdress (dropCopy x c) := by
      have k := node_rise (a:=part a) (x:=x) (c:=c) (by rwa [node_part])
        (by rw [node_part]; exact sole_left h s n d)
      rwa [node_part] at k
    simp only [Part.rebuild,reb,part_concl]
    split
    next m =>
      split
      · exact node_part a
      next n => exact rise n (by simp [Inputs,URule.digits,m])
    next n =>
      split
      next m => exact rise n (by simp [Inputs,URule.digits,m])
      next m => exact un _ n

/-! ## Every marked proof reduces to its normal form -/

lemma Normal.facts (n : Normal t u) (h : FGood t) :
    FGood u ∧ ∀ z, u.concl z = none ∨ u.concl z = t.concl z := by
  obtain ⟨v,e,s⟩ := n
  have g := e.good h
  refine ⟨s.good g,fun z => ?_⟩
  by_cases m : u.concl z = none
  · exact .inl m
  exact .inr (by rw [e.structural.2]; exact (s.sub g m).symm)

lemma reb_dead (d : ∀ z ∈ Inputs r x, a.concl z = none) : reb r x Γ a = a := by
  cases r <;> simp_all [reb,Inputs,URule.digits]

/-- A rebuilt rule keeps the other roots. -/
lemma reb_side (h : FGood (.un r x p)) (ha : FGood a)
    (s : ∀ z, a.concl z ≠ none → p.concl z ≠ none) (nx : z ≠ x) (ni : z ∉ Inputs r x) :
    (reb r x Γ a).concl z = a.concl z := by
  have un (r') (sub : ∀ z ∈ Inputs r' x, z ∈ Inputs r x) :
      (FPT.un r' x a).concl z = a.concl z := by
    simp only [FPT.concl,unOp,nx,ite_false]
    exact ite_eq_right_iff.mpr fun m => (ni (sub z m)).elim
  cases r with
  | or₀ B | or₁ B => simp only [reb]; split <;> first | rfl | exact un _ fun _ => id
  | or₂ =>
    simp only [reb]
    split_ifs <;> first | rfl | exact un _ (by simp [Inputs,URule.digits])
  | ctr =>
    have rise {c} (n : a.concl (c::x) ≠ none) (i : c::x ∈ Inputs .ctr x)
        (d : ∀ z ∈ Inputs .ctr x, z ≠ c::x → a.concl z = none) :
        (a.readdress (dropCopy x c)).concl z = a.concl z := by
      have so := sole_left h s n d
      have k := (Part.rise_spec (a:=.tree a _root_.id) ⟨ha.1,Function.injective_id⟩ ha.2 so).2.2.2.2
        z nx
      rw [readdress_drop ha so]
      exact k.1.trans (ite_eq_right_iff.mpr fun e => (ni (e ▸ i)).elim)
    simp only [reb]
    split_ifs with m n n
    · rfl
    · exact rise n (by simp [Inputs,URule.digits]) (by simp [Inputs,URule.digits,m])
    · exact rise m (by simp [Inputs,URule.digits]) (by simp [Inputs,URule.digits,n])
    · exact un _ fun _ => id

/-- If the principal root of a rebuilt rule is dead, so are its inputs. -/
lemma reb_head (h : FGood (.un r x p)) (ha : FGood a)
    (s : ∀ z, a.concl z = none ∨ a.concl z = p.concl z) (n : (reb r x Γ a).concl x = none) :
    ∀ z ∈ Inputs r x, a.concl z = none := by
  have live (r') : (FPT.un r' x a).concl x = r'.fseq x a.concl := by simp [FPT.concl,unOp]
  cases r with
  | or₀ B =>
    by_contra k
    have m : a.concl (0::x) ≠ none := by simpa [Inputs,URule.digits] using k
    simp only [reb,ite_eq_right m,live,URule.fseq] at n
    exact m (by simpa using n)
  | or₁ B =>
    by_contra k
    have m : a.concl (1::x) ≠ none := by simpa [Inputs,URule.digits] using k
    simp only [reb,ite_eq_right m,live,URule.fseq] at n
    exact m (by simpa using n)
  | or₂ =>
    simp only [reb] at n
    simp only [Inputs,URule.digits,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,
      or_false,forall_eq_or_imp,forall_eq]
    split_ifs at n with e f f
    · exact ⟨e,f⟩
    · rw [live] at n; exact (f (by simpa [URule.fseq] using n)).elim
    · rw [live] at n; exact (e (by simpa [URule.fseq] using n)).elim
    · rw [live] at n
      obtain ⟨C,hC⟩ := Option.ne_none_iff_exists'.mp e
      obtain ⟨D,hD⟩ := Option.ne_none_iff_exists'.mp f
      simp [URule.fseq,hC,hD] at n
  | ctr =>
    have sub z (m : a.concl z ≠ none) : p.concl z ≠ none := (s z).resolve_left m ▸ m
    have rise {c} (m : a.concl (c::x) ≠ none)
        (d : ∀ z ∈ Inputs .ctr x, z ≠ c::x → a.concl z = none) :
        (a.readdress (dropCopy x c)).concl x ≠ none := by
      have so := sole_left h sub m d
      have k := (Part.rise_spec (a:=.tree a _root_.id) ⟨ha.1,Function.injective_id⟩ ha.2 so).2.2.1
      rw [readdress_drop ha so]
      exact fun e => m (k.symm.trans e)
    simp only [reb] at n
    simp only [Inputs,URule.digits,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,
      or_false,forall_eq_or_imp,forall_eq]
    split_ifs at n with e f f
    · exact ⟨e,f⟩
    · exact (rise f (by simp [Inputs,URule.digits,e]) n).elim
    · exact (rise e (by simp [Inputs,URule.digits,f]) n).elim
    · obtain ⟨C,k,l⟩ := fctr_seq_ne_none h.1.2.1
      rw [live,fctr_seq_eq (((s _).resolve_left e).trans k) (((s _).resolve_left f).trans l)] at n
      cases n

lemma covers_mark (c : Covers (.mark x p) l S) : Covers p (l ++ [x]) (insert x S) := by
  intro z m
  have := c z m
  simp only [List.mem_append,List.mem_singleton,Set.mem_insert_iff,this]
  exact or_comm

lemma mem_pull : z ∈ pull S r x ↔ if z ∈ Inputs r x then x ∈ S else z ∈ S := Iff.rfl

/-- A marked proof reduces to its normal form, and the marked roots are dead there. -/
theorem local_nrm (u : FPT) (h : FGood u) (S : Set Addr) (l : List Addr) (w : FGood (marks l u))
    (c : Covers u l S) : Normal (marks l u) (nrm u S) ∧ ∀ z ∈ S, (nrm u S).concl z = none := by
  induction u generalizing S l with
  | ax x y n =>
    simp only [nrm]
    split
    next a =>
      refine ⟨marked_ax w ?_,fun _ _ => rfl⟩
      rintro rfl
      rcases a with a|a
      · exact List.not_mem_nil ((c x (by simp [FPT.concl,axOp])).mpr a)
      exact List.not_mem_nil ((c y (by simp [FPT.concl,axOp,show y ≠ x from Ne.symm h.1])).mpr a)
    next a =>
      refine ⟨?_,fun z m => by simp only [FPT.concl,axOp]; split_ifs <;> grind⟩
      cases l with
      | nil => exact Normal.refl _
      | cons z l =>
        have m : (FPT.ax x y n).concl z ≠ none := by simpa using w.1.2
        have v := (c z m).mp (by simp)
        simp only [FPT.concl,axOp] at m
        split_ifs at m <;> grind
  | ident x y A =>
    simp only [nrm]
    split
    next a =>
      refine ⟨marked_ident w ?_,fun _ _ => rfl⟩
      rintro rfl
      rcases a with a|a
      · exact List.not_mem_nil ((c x (by simp [FPT.concl,axOp])).mpr a)
      exact List.not_mem_nil
        ((c y (by simp [FPT.concl,axOp,show y ≠ x from Ne.symm h.1.2])).mpr a)
    next a =>
      refine ⟨?_,fun z m => by simp only [FPT.concl,axOp]; split_ifs <;> grind⟩
      cases l with
      | nil => exact Normal.refl _
      | cons z l =>
        have m : (FPT.ident x y A).concl z ≠ none := by simpa using w.1.2
        have v := (c z m).mp (by simp)
        simp only [FPT.concl,axOp] at m
        split_ifs at m <;> grind
  | star =>
    refine ⟨?_,fun _ _ => rfl⟩
    cases l with
    | nil => exact Normal.refl _
    | cons z l => exact (w.1.2 (by simp [FPT.concl])).elim
  | mark x p ih =>
    have e : marks l (.mark x p) = marks (l ++ [x]) p := by rw [marks_append]; rfl
    obtain ⟨n,k⟩ := ih h.mark (insert x S) (l ++ [x]) (e ▸ w) (covers_mark c)
    exact ⟨e ▸ n,fun z m => k z (.inr m)⟩
  | wk x A p ih =>
    obtain ⟨k,e,d⟩ := push_wk (p:=p) (x:=x) (A:=A) l w
    obtain ⟨n,m⟩ := ih h.wk S k (e.good w).wk (by
      intro z m
      have n : z ≠ x := by rintro rfl; exact m (by simpa using h.1.2)
      exact (d z n).trans (c z (by simp only [FPT.concl,addRoot,n,ite_false]; exact m)))
    exact ⟨Normal.pre e n.wk,m⟩
  | un r x p ih =>
    obtain ⟨k,e,d⟩ := push_un (p:=p) (x:=x) (r:=r) l w
    have g := (e.good w).un
    obtain ⟨n,m⟩ := ih h.un (pull S r x) k g (covers_un (p:=p) (r:=r) (x:=x) (unmarked_good w) c d)
    obtain ⟨ha,s⟩ := n.facts g
    simp only [marks_concl] at s
    have sub z (m : (nrm p (pull S r x)).concl z ≠ none) : p.concl z ≠ none :=
      (s z).resolve_left m ▸ m
    refine ⟨Normal.pre e ?_,fun z hz => ?_⟩
    · have k := normal_rebuild (a:=part (nrm p (pull S r x))) (e.good w) (by rwa [node_part])
      rw [node_reb h ha sub] at k
      simpa only [nrm,marks_concl] using k
    · simp only [nrm]
      by_cases i : z ∈ Inputs r x
      · by_cases xs : x ∈ S
        · have dd : ∀ z ∈ Inputs r x, (nrm p (pull S r x)).concl z = none := fun z i =>
            m z (mem_pull.mpr (by rwa [ite_eq_left i]))
          rw [reb_dead dd]; exact dd z i
        · have j := normal_rebuild (a:=part (nrm p (pull S r x))) (e.good w) (by rwa [node_part])
          rw [node_reb h ha sub] at j
          have f := (j.facts (e.good w)).2 z
          have o : (FPT.un r x (marks k p)).concl z = none := unOp_input _ _ i
          rw [o,or_self] at f
          simpa only [marks_concl] using f
      by_cases zx : z = x
      · subst zx
        have dd : ∀ y ∈ Inputs r z, (nrm p (pull S r z)).concl y = none := fun y i =>
          m y (mem_pull.mpr (by rwa [ite_eq_left i]))
        rw [reb_dead dd]
        exact by_contra fun n => sub z n h.1.2.2
      rw [reb_side h ha sub zx i]
      exact m z (mem_pull.mpr (by rwa [ite_eq_right i]))
  | mix p q ip iq =>
    obtain ⟨j,k,e,a,b⟩ := push_mix (p:=p) (q:=q) l w
    have v := e.good w
    obtain ⟨n,m⟩ := ip h.mix.1 S j v.mix.1 (fun z m => (a z m).trans (c z (mix_ne_none_left m)))
    obtain ⟨n',m'⟩ := iq h.mix.2 S k v.mix.2 (fun z m => (b z m).trans (c z (mix_ne_none_right m)))
    refine ⟨Normal.pre e ?_,fun z hz => jn_none.mpr ⟨m z hz,m' z hz⟩⟩
    have k := normal_mix (a:=part (nrm p S)) (b:=part (nrm q S)) v (by rwa [node_part])
      (by rwa [node_part])
    rwa [node_jn] at k
  | and x p q ip iq =>
    obtain ⟨j,k,e,a,b⟩ := push_and (p:=p) (q:=q) (x:=x) l w
    obtain ⟨d,g⟩ := covers_and (p:=p) (q:=q) (x:=x) (unmarked_good w) c a b
    have v := e.good w
    have lp := ip h.and.1
    have rq := iq h.and.2
    have pd (S) : FGood (marks S p) → ∀ z, p.concl z = none → ∀ T, Covers p S T →
        (nrm p T).concl z = none := fun g z n T c => by
      have f := ((lp T S g c).1.facts g).2 z
      rwa [marks_concl,n,or_self] at f
    have qd (S) : FGood (marks S q) → ∀ z, q.concl z = none → ∀ T, Covers q S T →
        (nrm q T).concl z = none := fun g z n T c => by
      have f := ((rq T S g c).1.facts g).2 z
      rwa [marks_concl,n,or_self] at f
    obtain ⟨_,_,px,qx,_,p1,q0⟩ := h.and_facts
    have mp : FGood (marks ((0::x)::j) p) := ⟨⟨v.and.1.1,by
      rw [marks_concl]; exact h.and_facts.1⟩,by simpa using v.and.1.2⟩
    have mq : FGood (marks ((1::x)::k) q) := ⟨⟨v.and.2.1,by
      rw [marks_concl]; exact h.and_facts.2.1⟩,by simpa using v.and.2.2⟩
    have lp1 := lp (force S (0::x) True) ((0::x)::j) mp (add_force d)
    have rq1 := rq (force S (1::x) True) ((1::x)::k) mq (add_force g)
    have lp0 := lp _ j v.and.1 d
    have rq0 := rq _ k v.and.2 g
    have dp : (nrm p (force S (0::x) True)).concl (0::x) = none := lp1.2 _ (by simp [force])
    have dq : (nrm q (force S (1::x) True)).concl (1::x) = none := rq1.2 _ (by simp [force])
    simp only [nrm]
    split
    next m =>
      constructor
      · have k := dead_left (a:=part (nrm p (force S (0::x) (x ∈ S))))
          (b:=part (nrm q (force S (1::x) True))) v (by rw [node_part]; exact lp0.1) (by simpa using m)
          (fun _ => by rw [node_part]; exact rq1.1) (by simpa using dq)
        rw [node_jn] at k
        exact .pre e k
      · intro z hz
        refine jn_none.mpr ⟨?_,?_⟩
        · by_cases y : z = 0::x
          · exact y ▸ m
          exact lp0.2 z (by simpa [force,y] using hz)
        · by_cases y : z = 1::x
          · exact y ▸ dq
          exact rq1.2 z (by simpa [force,y] using hz)
    next m =>
      split
      next n =>
        constructor
        · have k := dead_right (a:=part (nrm p (force S (0::x) True)))
            (b:=part (nrm q (force S (1::x) (x ∈ S)))) v (by rw [node_part]; exact rq0.1)
            (by simpa using n) (fun _ => by rw [node_part]; exact lp1.1) (by simpa using dp)
          rw [node_jn] at k
          exact .pre e k
        · intro z hz
          refine jn_none.mpr ⟨?_,?_⟩
          · by_cases y : z = 0::x
            · exact y ▸ dp
            exact lp1.2 z (by simpa [force,y] using hz)
          · by_cases y : z = 1::x
            · exact y ▸ n
            exact rq0.2 z (by simpa [force,y] using hz)
      next n =>
        constructor
        · have k := normal_pair (a:=part (nrm p (force S (0::x) (x ∈ S))))
            (b:=part (nrm q (force S (1::x) (x ∈ S)))) v (by rw [node_part]; exact lp0.1)
            (by rw [node_part]; exact rq0.1) (by simpa using m) (by simpa using n)
          rw [part_ne m,part_ne n] at k
          exact .pre e k
        · intro z hz
          have xs : x ∉ S := fun xs => m (lp0.2 _ (by simp [force,xs]))
          have zx : z ≠ x := by rintro rfl; exact xs hz
          by_cases z0 : z = 0::x
          · subst z0; exact andOp_zero _ _ _
          by_cases z1 : z = 1::x
          · subst z1; exact andOp_one _ _ _
          rw [and_concl_of_ne zx z0 z1,lp0.2 z (by simpa [force,z0] using hz),
            rq0.2 z (by simpa [force,z1] using hz)]
          rfl

lemma marks_select (h : FGood u) (S : Set Addr) :
    FGood (marks (select u S) u) ∧ Covers u (select u S) S :=
  ⟨⟨(marks_wf _ _).mpr ⟨h.1,fun z m => ((mem_select u S z).mp m).2⟩,by
    rw [marks_concl]; exact h.2⟩,fun z m => by simp [m]⟩

lemma nrm_good (h : FGood u) (S : Set Addr) : FGood (nrm u S) :=
  let ⟨g,c⟩ := marks_select h S
  ((local_nrm u h S _ g c).1.facts g).1

lemma nrm_sub (h : FGood u) (S : Set Addr) (z : Addr) :
    (nrm u S).concl z = none ∨ (nrm u S).concl z = u.concl z := by
  obtain ⟨g,c⟩ := marks_select h S
  have f := ((local_nrm u h S _ g c).1.facts g).2 z
  rwa [marks_concl] at f

lemma nrm_absent (h : FGood u) (S : Set Addr) (n : u.concl z = none) :
    (nrm u S).concl z = none := by
  have f := nrm_sub h S z
  rwa [n,or_self] at f

lemma nrm_live (h : FGood u) (S : Set Addr) (z : Addr) (n : (nrm u S).concl z ≠ none) :
    u.concl z ≠ none := fun e => n (nrm_absent h S e)

lemma nrm_mem (h : FGood u) (m : z ∈ S) : (nrm u S).concl z = none :=
  let ⟨g,c⟩ := marks_select h S
  (local_nrm u h S _ g c).2 z m

/-- **Every well-formed marked proof reduces to its normal form.** -/
theorem reduces (h : FGood u) : Normal u (nrm u ∅) :=
  (local_nrm u h ∅ [] h (fun _ _ => by simp)).1

end PWS.LKStar.Weak.Full
