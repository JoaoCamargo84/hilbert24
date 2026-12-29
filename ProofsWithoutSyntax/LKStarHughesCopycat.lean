import ProofsWithoutSyntax.LKStarHughesSingle

/-!
# Identities in LK*

The identity on a formula A from literal axioms, as a derivation without Mix. Both of
its ports are single copies, and every link joins a leaf of A to the same leaf of the
dual formula. A second derivation joins one port of an identity to a further axiom.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula Graph
open Perm (Addr ASeq PT Val Indep axOp unOp andOp Incomp)
open Compound.Cell
open Ports (flip)

variable {ι : Type} {A B : Formula} {p q r v w z : Addr}

/-- The identity on A, with A at p and its dual at q. -/
def copycat (p q : Addr) : Formula → PT
  | .lit a false => .ax p q a
  | .lit a true => .ax q p a
  | .conj A B => .un .or₂ q (.and p (copycat (0 :: p) (0 :: q) A) (copycat (1 :: p) (1 :: q) B))
  | .disj A B => .un .or₂ p (.and q (copycat (0 :: p) (0 :: q) A) (copycat (1 :: p) (1 :: q) B))

lemma copycat_mixes (A : Formula) (p q : Addr) : MixFree.mixes (copycat p q A) = 0 := by
  induction A generalizing p q with
  | lit a s => cases s <;> rfl
  | conj A B i j => exact Nat.add_eq_zero_iff.mpr ⟨i _ _,j _ _⟩
  | disj A B i j => exact Nat.add_eq_zero_iff.mpr ⟨i _ _,j _ _⟩

/-- Two single copies, where every link joins a leaf of A to the same leaf of the dual. -/
structure Facing₂ (A : Formula) (s : Tree ι A) (t : Tree ι A.dual) : Prop where
  first : Tree.rename (fun _ => ()) A s = whole A
  second : Tree.rename (fun _ => ()) A.dual t = whole A.dual
  mate : ∀ u r, (u,r) ∈ (extract A s).vertices ↔ (flip u,r) ∈ (extract A.dual t).vertices

lemma axOp_first {α : Type} {u v : α} : axOp p q u v p = some u := by simp [axOp]

lemma axOp_second {α : Type} {u v : α} (h : p ≠ q) : axOp p q u v q = some v := by
  simp [axOp,Ne.symm h]

lemma axOp_other {α : Type} {u v : α} (a : z ≠ p) (b : z ≠ q) : axOp p q u v z = none := by
  simp [axOp,a,b]

lemma axOp_turn {α : Type} {u v : α} (h : p ≠ q) : axOp p q u v = axOp q p v u := by
  funext z
  by_cases a : z = p
  · subst a; rw [axOp_first,axOp_second h.symm]
  · by_cases b : z = q
    · subst b; rw [axOp_first,axOp_second h]
    · rw [axOp_other a b,axOp_other b a]

lemma axOp_incomp {α : Type} {u v : α} (I : Indep p q) : Incomp (axOp p q u v) := by
  intro y z a b s
  simp only [axOp,ne_eq] at a b
  split_ifs at a b with h1 h2 h3 h4 <;> subst_vars <;> first
    | rfl | exact absurd s I.1 | exact absurd s I.2 | exact absurd rfl a | exact absurd rfl b

lemma indep_cons (h : Indep p q) (d e : ℕ) : Indep (d :: p) (e :: q) := by
  constructor <;> intro s
  · rcases List.suffix_cons_iff.mp s with k|k
    · exact h.ne (List.cons.inj k).2
    · exact h.1 ((List.suffix_cons d p).trans k)
  · rcases List.suffix_cons_iff.mp s with k|k
    · exact h.ne (List.cons.inj k).2.symm
    · exact h.2 ((List.suffix_cons e q).trans k)

/-- One connective of an identity: a conjunction at p, then a disjunction at q. -/
lemma expand_net {α : Type} (h : Indep p q) {a b c d : α} (K : α → α → α) (D : α → α → α) :
    unOp .or₂ q (some (D b d)) (andOp p (some (K a c)) (axOp (0 :: p) (0 :: q) a b)
      (axOp (1 :: p) (1 :: q) c d)) = axOp p q (K a c) (D b d) := by
  have n := h.ne
  have i₁ (e) := h.cons_ne e
  have i₂ (e) := h.ne_cons e
  have i₃ (e e') := h.cons_ne_cons e e'
  funext z
  by_cases e : z = q
  · subst e; simp [unOp,axOp,n.symm]
  by_cases e₀ : z = 0 :: q
  · subst e₀; simp [unOp,axOp,Perm.URule.digits,Ne.symm (i₂ 0)]
  by_cases e₁ : z = 1 :: q
  · subst e₁; simp [unOp,axOp,Perm.URule.digits,Ne.symm (i₂ 1)]
  by_cases e₂ : z = p
  · subst e₂; simp [unOp,andOp,axOp,Perm.URule.digits,n,i₂]
  by_cases e₃ : z = 0 :: p
  · subst e₃; simp [unOp,andOp,axOp,Perm.URule.digits,i₁,i₃]
  by_cases e₄ : z = 1 :: p
  · subst e₄; simp [unOp,andOp,axOp,Perm.URule.digits,i₁,i₃]
  simp [unOp,andOp,axOp,Perm.URule.digits,e,e₀,e₁,e₂,e₃,e₄]

lemma expand_wf (h : Indep p q) {s t : PT} {A B C D : Formula} (a : s.WF) (b : t.WF)
    (ca : s.concl = axOp (0 :: p) (0 :: q) A C) (cb : t.concl = axOp (1 :: p) (1 :: q) B D) :
    (PT.un .or₂ q (.and p s t)).WF ∧
      (PT.un .or₂ q (.and p s t)).concl = axOp p q (conj A B) (disj C D) := by
  have n := h.ne
  have i₁ (e) := h.cons_ne e
  have i₂ (e) := h.ne_cons e
  have i₃ (e e') := h.cons_ne_cons e e'
  have inner : (PT.and p s t).concl = andOp p (some (conj A B)) (axOp (0 :: p) (0 :: q) A C)
      (axOp (1 :: p) (1 :: q) B D) := by
    change andOp p (Perm.andSeq p s.concl t.concl) s.concl t.concl = _
    rw [ca,cb]
    simp [Perm.andSeq,Perm.andV,axOp]
  have seq : Perm.URule.or₂.seq q (PT.and p s t).concl = some (disj C D) := by
    rw [inner]
    simp [Perm.URule.seq,andOp,axOp,Ne.symm (i₂ _),Ne.symm (i₃ _ _)]
  refine ⟨⟨⟨a,b,?_,?_,?_,?_,?_⟩,?_,?_⟩,?_⟩
  · rw [ca]; simp [axOp]
  · rw [cb]; simp [axOp]
  · rw [ca]; simp [axOp,i₂]
  · rw [cb]; simp [axOp,i₂]
  · intro z
    rw [ca,cb]
    by_cases e₀ : z = 0 :: p
    · subst e₀; simp [axOp,i₃]
    by_cases e₁ : z = 0 :: q
    · subst e₁; simp [axOp,Ne.symm (i₃ _ _)]
    exact .inl (axOp_other e₀ e₁)
  · rw [seq]; simp
  · rw [inner]
    simp [andOp,axOp,n.symm,Ne.symm (i₁ _)]
  · change unOp .or₂ q (Perm.URule.or₂.seq q (PT.and p s t).concl) (PT.and p s t).concl = _
    rw [seq,inner]
    exact expand_net h conj disj

lemma expand_annotate {s t : PT} (f : (PT.un .or₂ q (.and p s t)).Wire → ι) (h : Indep p q)
    {a b c d : Val ι} (ca : Perm.annotate s (f ∘ Sum.inl) = axOp (0 :: p) (0 :: q) a b)
    (cb : Perm.annotate t (f ∘ Sum.inr) = axOp (1 :: p) (1 :: q) c d) :
    Perm.annotate (PT.un .or₂ q (.and p s t)) f = axOp p q (Perm.andVal a c)
      ⟨disj b.1 d.1,OrTree.both b.2 d.2⟩ := by
  have n := h.ne
  have i₁ (e) := h.cons_ne e
  have i₂ (e) := h.ne_cons e
  have i₃ (e e') := h.cons_ne_cons e e'
  have inner : Perm.annotate (PT.and p s t) f = andOp p (some (Perm.andVal a c))
      (axOp (0 :: p) (0 :: q) a b) (axOp (1 :: p) (1 :: q) c d) := by
    change andOp p (Perm.andNet p (Perm.annotate s (f ∘ Sum.inl)) (Perm.annotate t (f ∘ Sum.inr)))
      (Perm.annotate s (f ∘ Sum.inl)) (Perm.annotate t (f ∘ Sum.inr)) = _
    rw [ca,cb]
    simp [Perm.andNet,Perm.andV,axOp]
  change unOp .or₂ q (Perm.URule.or₂.net q (Perm.annotate (PT.and p s t) f))
    (Perm.annotate (PT.and p s t) f) = _
  have net : Perm.URule.or₂.net q (Perm.annotate (PT.and p s t) f) =
      some ⟨disj b.1 d.1,(OrTree.both b.2 d.2 : OrTree (Tree ι b.1) (Tree ι d.1))⟩ := by
    rw [inner]
    simp [Perm.URule.net,andOp,axOp,Ne.symm (i₂ _),Ne.symm (i₃ _ _)]
  rw [net,inner]
  exact expand_net h Perm.andVal fun b d =>
    ⟨disj b.1 d.1,(OrTree.both b.2 d.2 : OrTree (Tree ι b.1) (Tree ι d.1))⟩

lemma facing_conj {C D : Formula} {a : Tree ι A} {b : Tree ι B} {c : Tree ι C} {d : Tree ι D}
    (h : ∀ u r, (u,r) ∈ (extract A a).vertices ↔ (flip u,r) ∈ (extract C c).vertices)
    (k : ∀ u r, (u,r) ∈ (extract B b).vertices ↔ (flip u,r) ∈ (extract D d).vertices)
    (x y : Bool) (u : Token ι) (r : Path) :
    (u,r) ∈ (fork x (extract A a) (extract B b)).vertices ↔
      (flip u,r) ∈ (fork y (extract C c) (extract D d)).vertices := by
  rw [fork_record,fork_record]
  exact or_congr (exists_congr fun q => and_congr_right fun _ => h u q)
    (exists_congr fun q => and_congr_right fun _ => k u q)

lemma extract_one (a : Tree ι A) (b : Tree ι B) :
    extract (conj A B) (Expansion.one (a,b) : Expansion (Tree ι A × Tree ι B)) =
      fork true (extract A a) (extract B b) := collect_one _ _

lemma rename_one {κ : Type} (f : ι → κ) (a : Tree ι A) (b : Tree ι B) :
    Tree.rename f (conj A B) (Expansion.one (a,b) : Expansion (Tree ι A × Tree ι B)) =
      (Expansion.one (Tree.rename f A a,Tree.rename f B b) :
        Expansion (Tree κ A × Tree κ B)) := terms_ext (Multiset.map_singleton _ _)

/-- The identity derives A, Ā, and its two expansion trees face each other. -/
theorem copycat_net (A : Formula) (h : Indep p q) :
    (copycat p q A).WF ∧ (copycat p q A).concl = axOp p q A A.dual ∧
      ∀ {ι : Type} (f : (copycat p q A).Wire → ι), ∃ s t, Facing₂ A s t ∧
        Perm.annotate (copycat p q A) f = axOp p q ⟨A,s⟩ ⟨A.dual,t⟩ := by
  induction A generalizing p q with
  | lit a s =>
    have key {ι : Type} (n : ι) (s : Bool) (u : Token ι) (r : Path) :
        (u,r) ∈ (extract (lit a s) (Expansion.one n : Expansion ι)).vertices ↔
          u = (n,s) ∧ r = [] := by
      simp [extract,Expansion.one,Graph.point]
    have face {ι : Type} (n : ι) (s : Bool) : Facing₂ (lit a s) (Expansion.one n : Expansion ι)
        (Expansion.one n : Expansion ι) := by
      refine ⟨terms_ext (Multiset.map_singleton _ _),terms_ext (Multiset.map_singleton _ _),
        fun u r => ?_⟩
      rw [key]
      refine Iff.trans ?_ (key n (!s) (flip u) r).symm
      refine and_congr_left fun _ => ?_
      rcases u with ⟨m,b⟩
      cases b <;> cases s <;> simp [Ports.flip]
    cases s with
    | false =>
      exact ⟨h.ne,rfl,fun f => ⟨_,_,face (f ()) false,rfl⟩⟩
    | true =>
      exact ⟨h.ne.symm,axOp_turn h.ne.symm,fun f => ⟨_,_,face (f ()) true,axOp_turn h.ne.symm⟩⟩
  | conj A B i j =>
    obtain ⟨a,ca,na⟩ := i (indep_cons h 0 0)
    obtain ⟨b,cb,nb⟩ := j (indep_cons h 1 1)
    obtain ⟨w,c⟩ := expand_wf h a b ca cb
    refine ⟨w,c,fun f => ?_⟩
    obtain ⟨s,t,k,e⟩ := na (f ∘ Sum.inl)
    obtain ⟨s',t',k',e'⟩ := nb (f ∘ Sum.inr)
    refine ⟨_,_,⟨?_,?_,?_⟩,expand_annotate f h e e'⟩
    · refine (rename_one _ _ _).trans ?_
      rw [k.first,k'.first]; rfl
    · exact congrArg₂ OrTree.both k.second k'.second
    · intro u r
      rw [show extract (conj A B) _ = _ from extract_one s s']
      exact facing_conj k.mate k'.mate true false u r
  | disj A B i j =>
    have h' := h.symm
    obtain ⟨a,ca,na⟩ := i (indep_cons h 0 0)
    obtain ⟨b,cb,nb⟩ := j (indep_cons h 1 1)
    obtain ⟨w,c⟩ := expand_wf h' a b (ca.trans (axOp_turn (h.cons_ne_cons 0 0)))
      (cb.trans (axOp_turn (h.cons_ne_cons 1 1)))
    refine ⟨w,c.trans (axOp_turn h'.ne),fun f => ?_⟩
    obtain ⟨s,t,k,e⟩ := na (f ∘ Sum.inl)
    obtain ⟨s',t',k',e'⟩ := nb (f ∘ Sum.inr)
    refine ⟨_,_,⟨?_,?_,?_⟩,(expand_annotate f h' (e.trans (axOp_turn (h.cons_ne_cons 0 0)))
      (e'.trans (axOp_turn (h.cons_ne_cons 1 1)))).trans (axOp_turn h'.ne)⟩
    · exact congrArg₂ OrTree.both k.first k'.first
    · refine (rename_one _ _ _).trans ?_
      rw [k.second,k'.second]; rfl
    · intro u r
      rw [show extract (disj A B).dual _ = _ from extract_one t t']
      exact facing_conj k.mate k'.mate false true u r

/-! ## An identity joined to an axiom -/

/-- Three roots. -/
def trio {α : Type} (r v w : Addr) (a b c : α) : Addr → Option α := fun z =>
  if z = r then some a else if z = v then some b else if z = w then some c else none

/-- From F, G derive F, G ∧ a, ¬a. -/
def guard (v w : Addr) (a : ℕ) (t : PT) : PT := .and v t (.ax (1 :: v) w a)

lemma guard_op {α : Type} {a b c d : α} (h : Indep r v) (l : Indep v w) (K : α) :
    andOp v (some K) (axOp r (0 :: v) a b) (axOp (1 :: v) w c d) = trio r v w a K d := by
  funext z
  by_cases e₀ : z = v
  · subst e₀; simp [andOp,trio,h.ne.symm]
  by_cases e₁ : z = 0 :: v
  · subst e₁; simp [andOp,trio,Ne.symm (h.ne_cons 0),l.cons_ne 0]
  by_cases e₂ : z = 1 :: v
  · subst e₂; simp [andOp,trio,Ne.symm (h.ne_cons 1),l.cons_ne 1]
  by_cases e₃ : z = r
  · subst e₃; simp [andOp,trio,axOp,e₀,e₁,e₂]
  simp [andOp,trio,axOp,e₀,e₁,e₂,e₃]

lemma guard_net {F G : Formula} {a : ℕ} {t : PT} (h : Indep r v) (k : Indep r w) (l : Indep v w)
    (o : t.WF) (c : t.concl = axOp r (0 :: v) F G) : (guard v w a t).WF ∧
      (guard v w a t).concl = trio r v w F (conj G (lit a false)) (lit a true) ∧
      ∀ {ι : Type} (f : (guard v w a t).Wire → ι) (s : Tree ι F) (s' : Tree ι G),
        Perm.annotate t (f ∘ Sum.inl) = axOp r (0 :: v) ⟨F,s⟩ ⟨G,s'⟩ →
          Perm.annotate (guard v w a t) f = trio r v w ⟨F,s⟩
            (Perm.andVal ⟨G,s'⟩ ⟨lit a false,(Expansion.one (f (.inr ())) : Expansion ι)⟩)
            ⟨lit a true,(Expansion.one (f (.inr ())) : Expansion ι)⟩ := by
  have n : r ≠ 0 :: v := h.ne_cons 0
  have m : (1 :: v : Addr) ≠ w := l.cons_ne 1
  refine ⟨⟨o,m,?_,?_,?_,?_,fun z => ?_⟩,?_,fun {κ} f s s' e => ?_⟩
  · rw [c,axOp_second n]; simp
  · exact (axOp_first (p:=1 :: v)).trans_ne (by simp)
  · rw [c]; simp [axOp,h.ne.symm]
  · exact axOp_other (by simp) l.ne
  · rw [c]
    by_cases e₀ : z = r
    · subst e₀; exact .inr (axOp_other (h.ne_cons 1) k.ne)
    by_cases e₁ : z = 0 :: v
    · subst e₁; exact .inr (axOp_other (by simp) (l.cons_ne 0))
    exact .inl (axOp_other e₀ e₁)
  · change andOp v (Perm.andSeq v t.concl _) t.concl _ = _
    rw [c]
    have : Perm.andSeq v (axOp r (0 :: v) F G) (PT.ax (1 :: v) w a).concl =
        some (conj G (lit a false)) := by
      simp [Perm.andSeq,Perm.andV,PT.concl,axOp,Ne.symm n]
    rw [this]
    exact guard_op h l _
  · change andOp v (Perm.andNet v (Perm.annotate t (f ∘ Sum.inl))
      (axOp (1 :: v) w ⟨lit a false,(Expansion.one (f (.inr ())) : Expansion κ)⟩
        ⟨lit a true,(Expansion.one (f (.inr ())) : Expansion κ)⟩)) (Perm.annotate t (f ∘ Sum.inl))
      (axOp (1 :: v) w ⟨lit a false,(Expansion.one (f (.inr ())) : Expansion κ)⟩
        ⟨lit a true,(Expansion.one (f (.inr ())) : Expansion κ)⟩) = _
    rw [e]
    have : Perm.andNet v (axOp r (0 :: v) ⟨F,s⟩ ⟨G,s'⟩)
        (axOp (1 :: v) w ⟨lit a false,(Expansion.one (f (.inr ())) : Expansion κ)⟩
          ⟨lit a true,(Expansion.one (f (.inr ())) : Expansion κ)⟩) =
        some (Perm.andVal ⟨G,s'⟩ ⟨lit a false,(Expansion.one (f (.inr ())) : Expansion κ)⟩) := by
      simp [Perm.andNet,Perm.andV,axOp,Ne.symm n]
    rw [this]
    exact guard_op h l _

end PWS.LKStar.Hughes
