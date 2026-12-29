import ProofsWithoutSyntax.LKStarHughesCompare
import ProofsWithoutSyntax.LKStarG6MFTensors
import ProofsWithoutSyntax.LKStarCutImage

/-!
# Mix-free inputs

A Mix-free LK* proof has no proper subproof. Hence it has no spare part, and
on Mix-free LK* proofs Hughes's reduction and G8a have the same results.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula Graph
open Perm (Addr ASeq NetAt Val PT URule unOp andOp mixOp andNet andV ann_none)
open Image (Annals Piece Parts piece_fork piece_merge strongProof)

/-! ## Sets of wires in a tree -/

section Trees

variable {ι : Type} {A B : Formula} {S K : Set ι} {H : SimpleGraph (Token ι)} {g k : Graph ι}
  {u v : Token ι} {p q : Path}

/-- Every leaf of the tree is in S. -/
def AllIn (S : Set ι) : (A : Formula) → Tree ι A → Prop
  | .lit .., s => ∀ w ∈ s.terms, w ∈ S
  | .conj A B, s => ∀ w ∈ s.terms, AllIn S A w.1 ∧ AllIn S B w.2
  | .disj A _, .left l => AllIn S A l
  | .disj _ B, .right r => AllIn S B r
  | .disj A B, .both l r => AllIn S A l ∧ AllIn S B r

/-- At every tensor, K touches both sides or neither. -/
def Paired (K : Set ι) : (A : Formula) → Tree ι A → Prop
  | .lit .., _ => True
  | .conj A B, s => ∀ w ∈ s.terms, (AllIn Kᶜ A w.1 ↔ AllIn Kᶜ B w.2) ∧
      Paired K A w.1 ∧ Paired K B w.2
  | .disj A _, .left l => Paired K A l
  | .disj _ B, .right r => Paired K B r
  | .disj A B, .both l r => Paired K A l ∧ Paired K B r

lemma allIn_support (t : Tree ι A) : AllIn S A t ↔ ∀ u ∈ (extract A t).support, u.1 ∈ S := by
  induction A with
  | lit a s =>
    constructor
    · intro h u m
      obtain ⟨w,n,e⟩ := mem_support_collect.mp m
      obtain rfl : u = (w,s) := by simpa [Graph.support,Graph.point] using e
      exact h w n
    · intro h w n
      exact h (w,s) (mem_support_collect.mpr ⟨w,n,by simp [Graph.support,Graph.point]⟩)
  | conj A B i j =>
    constructor
    · intro h u m
      obtain ⟨w,n,e⟩ := mem_support_collect.mp m
      rw [support_fork,Multiset.mem_add] at e
      exact e.elim ((i _).mp (h w n).1 u) ((j _).mp (h w n).2 u)
    · intro h w n
      have f (u) (e : u ∈ (fork true (extract A w.1) (extract B w.2)).support) : u.1 ∈ S :=
        h u (mem_support_collect.mpr ⟨w,n,e⟩)
      simp only [support_fork,Multiset.mem_add] at f
      exact ⟨(i _).mpr fun u m => f u (.inl m),(j _).mpr fun u m => f u (.inr m)⟩
  | disj A B i j =>
    cases t with
    | left l =>
      rw [extract,support_fork,support_empty,add_zero]
      exact i l
    | right r =>
      rw [extract,support_fork,support_empty,zero_add]
      exact j r
    | both l r =>
      simp only [extract,support_fork,Multiset.mem_add]
      exact ⟨fun h u m => m.elim ((i _).mp h.1 u) ((j _).mp h.2 u),
        fun h => ⟨(i _).mpr fun u m => h u (.inl m),(j _).mpr fun u m => h u (.inr m)⟩⟩

lemma allIn_absurd (t : Tree ι A) (a : AllIn K A t) (b : AllIn Kᶜ A t) : False := by
  obtain ⟨u,m⟩ := extract_nonempty A t
  exact (allIn_support t).mp b u m ((allIn_support t).mp a u m)

lemma touches (t : Tree ι A) : ¬ AllIn Kᶜ A t ↔ ∃ u ∈ (extract A t).support, u.1 ∈ K := by
  rw [allIn_support]
  push Not
  exact exists_congr fun u => and_congr_right fun _ => not_not

lemma fork_record {b : Bool} : (u,p) ∈ (fork b g k).vertices ↔
    (∃ q, p = false :: q ∧ (u,q) ∈ g.vertices) ∨ ∃ q, p = true :: q ∧ (u,q) ∈ k.vertices := by
  change _ ∈ _ + _ ↔ _
  rw [Multiset.mem_add,Multiset.mem_map,Multiset.mem_map]
  refine or_congr ⟨?_,?_⟩ ⟨?_,?_⟩
  · rintro ⟨⟨w,q⟩,m,e⟩; cases e; exact ⟨q,rfl,m⟩
  · rintro ⟨q,rfl,m⟩; exact ⟨(u,q),m,rfl⟩
  · rintro ⟨⟨w,q⟩,m,e⟩; cases e; exact ⟨q,rfl,m⟩
  · rintro ⟨q,rfl,m⟩; exact ⟨(u,q),m,rfl⟩

lemma support_of (m : (u,p) ∈ g.vertices) : u ∈ g.support := mem_support.mpr ⟨p,m⟩

lemma record_spot (t : Tree ι A) (m : (u,p) ∈ (extract A t).vertices) : ∃ a, Spot A p a := by
  induction A generalizing p with
  | lit x s =>
    obtain ⟨w,_,e⟩ := Multiset.mem_bind.mp m
    obtain ⟨_,rfl⟩ : u = (w,s) ∧ p = [] := by simpa [Graph.point] using e
    exact ⟨_,rfl⟩
  | conj A B i j =>
    obtain ⟨w,_,e⟩ := Multiset.mem_bind.mp m
    rcases fork_record.mp e with ⟨q,rfl,n⟩|⟨q,rfl,n⟩
    · exact i _ n
    · exact j _ n
  | disj A B i j =>
    cases t with
    | left l =>
      rcases fork_record.mp m with ⟨q,rfl,n⟩|⟨q,rfl,n⟩
      · exact i _ n
      · exact (Multiset.notMem_zero _ n).elim
    | right r =>
      rcases fork_record.mp m with ⟨q,rfl,n⟩|⟨q,rfl,n⟩
      · exact (Multiset.notMem_zero _ n).elim
      · exact j _ n
    | both l r =>
      rcases fork_record.mp m with ⟨q,rfl,n⟩|⟨q,rfl,n⟩
      · exact i _ n
      · exact j _ n

/-- The wires in K answer every opponent inside the formula. -/
def Shut (H : SimpleGraph (Token ι)) (K : Set ι) (A : Formula) (g : Graph ι) : Prop :=
  ∀ u p, (u,p) ∈ g.vertices → u.1 ∈ K → ∀ q, Cross A p q →
    ∃ v r, (v,r) ∈ g.vertices ∧ v.1 ∈ K ∧ H.Adj u v ∧ ¬ Cross A r q

lemma shut_left (n : Parts H g k false) (h : Shut H K (disj A B) (fork false g k)) :
    Shut H K A g := by
  intro u p m l q x
  obtain ⟨v,r,m',l',e,y⟩ := h u (false :: p) (fork_record.mpr (.inl ⟨p,rfl,m⟩)) l (false :: q) x
  rcases fork_record.mp m' with ⟨r,rfl,k'⟩|⟨r,rfl,k'⟩
  · exact ⟨v,r,k',l',e,y⟩
  · exact (Bool.false_ne_true ((n.across (support_of m) (support_of k')).mp e)).elim

lemma shut_right (n : Parts H g k false) (h : Shut H K (disj A B) (fork false g k)) :
    Shut H K B k := by
  intro u p m l q x
  obtain ⟨v,r,m',l',e,y⟩ := h u (true :: p) (fork_record.mpr (.inr ⟨p,rfl,m⟩)) l (true :: q) x
  rcases fork_record.mp m' with ⟨r,rfl,k'⟩|⟨r,rfl,k'⟩
  · exact (Bool.false_ne_true ((n.across (support_of k') (support_of m)).mp e.symm)).elim
  · exact ⟨v,r,k',l',e,y⟩

/-- A shut set touches both sides of every tensor or neither. -/
theorem shut_paired (t : Tree ι A) (piece : Piece H (extract A t))
    (h : Shut H K A (extract A t)) : Paired K A t := by
  induction A with
  | lit => trivial
  | disj A B i j =>
    cases t with
    | left l =>
      have n := (piece_fork (extract_closed A l) closed_empty).mp piece
      exact i l n.left (shut_left n h)
    | right r =>
      have n := (piece_fork closed_empty (extract_closed B r)).mp piece
      exact j r n.right (shut_right n h)
    | both l r =>
      have n := (piece_fork (extract_closed A l) (extract_closed B r)).mp piece
      exact ⟨i l n.left (shut_left n h),j r n.right (shut_right n h)⟩
  | conj A B i j =>
    intro w m
    obtain ⟨l,r⟩ := w
    let f (w : Tree ι A × Tree ι B) := fork true (extract A w.1) (extract B w.2)
    have cf (w) : (f w).Closed := (extract_closed A w.1).fork (extract_closed B w.2) true
    obtain ⟨rest,e⟩ := Multiset.exists_cons_of_mem m
    have whole : extract (conj A B) t = (f (l,r)).merge (collect rest f) := by
      rw [← collect_cons,← e]; rfl
    rw [whole] at piece h
    have n := (piece_merge (cf _) (Closed.collect cf)).mp piece
    have c := (piece_fork (extract_closed A l) (extract_closed B r)).mp n.left
    -- an answer stays in the same tensor
    have near {u p} (m : (u,p) ∈ (f (l,r)).vertices) (o : u.1 ∈ K) (q)
        (x : Cross (conj A B) p q) : ∃ v r', (v,r') ∈ (f (l,r)).vertices ∧ v.1 ∈ K ∧
          H.Adj u v ∧ ¬ Cross (conj A B) r' q := by
      obtain ⟨v,r',m',o',a,y⟩ := h u p (Multiset.mem_add.mpr (.inl m)) o q x
      rcases Multiset.mem_add.mp m' with m'|m'
      · exact ⟨v,r',m',o',a,y⟩
      · exact (Bool.false_ne_true ((n.across (support_of m) (support_of m')).mp a)).elim
    have L {u p} (m : (u,p) ∈ (extract A l).vertices) : (u,false :: p) ∈ (f (l,r)).vertices :=
      fork_record.mpr (.inl ⟨p,rfl,m⟩)
    have R {u p} (m : (u,p) ∈ (extract B r).vertices) : (u,true :: p) ∈ (f (l,r)).vertices :=
      fork_record.mpr (.inr ⟨p,rfl,m⟩)
    refine ⟨not_iff_not.mp ?_,i l c.left ?_,j r c.right ?_⟩
    · rw [touches,touches]
      constructor
      · rintro ⟨u,m,o⟩
        obtain ⟨p,m⟩ := mem_support.mp m
        obtain ⟨q,b,s⟩ := spot_exists B
        obtain ⟨v,r',m',o',_,y⟩ := near (L m) o (true :: q) ⟨record_spot l m,b,s⟩
        rcases fork_record.mp m' with ⟨r',rfl,k'⟩|⟨r',rfl,k'⟩
        · exact (y ⟨record_spot l k',b,s⟩).elim
        · exact ⟨v,support_of k',o'⟩
      · rintro ⟨u,m,o⟩
        obtain ⟨p,m⟩ := mem_support.mp m
        obtain ⟨q,b,s⟩ := spot_exists A
        obtain ⟨v,r',m',o',_,y⟩ := near (R m) o (false :: q) ⟨record_spot r m,b,s⟩
        rcases fork_record.mp m' with ⟨r',rfl,k'⟩|⟨r',rfl,k'⟩
        · exact ⟨v,support_of k',o'⟩
        · exact (y ⟨record_spot r k',b,s⟩).elim
    · intro u p m o q x
      obtain ⟨v,r',m',o',a,y⟩ := near (L m) o (false :: q) x
      rcases fork_record.mp m' with ⟨r',rfl,k'⟩|⟨r',rfl,k'⟩
      · exact ⟨v,r',k',o',a,y⟩
      · exact (y ⟨record_spot r k',(cross_spots x).2⟩).elim
    · intro u p m o q x
      obtain ⟨v,r',m',o',a,y⟩ := near (R m) o (true :: q) x
      rcases fork_record.mp m' with ⟨r',rfl,k'⟩|⟨r',rfl,k'⟩
      · exact (y ⟨record_spot l k',(cross_spots x).2⟩).elim
      · exact ⟨v,r',k',o',a,y⟩

end Trees

/-! ## Derivations -/

section Nets

variable {ι : Type} {S K : Set ι} {N L R : NetAt ι} {x z : Addr} {t : PT} {F : Val ι → Prop}

/-- A property of trees that every unary rule preserves in both directions. -/
structure Steady (F : Val ι → Prop) : Prop where
  low : ∀ (v : Val ι) (B : Formula),
    F ⟨disj v.1 B,(OrTree.left v.2 : OrTree (Tree ι v.1) (Tree ι B))⟩ ↔ F v
  high : ∀ (A : Formula) (v : Val ι),
    F ⟨disj A v.1,(OrTree.right v.2 : OrTree (Tree ι A) (Tree ι v.1))⟩ ↔ F v
  both : ∀ v w : Val ι,
    F ⟨disj v.1 w.1,(OrTree.both v.2 w.2 : OrTree (Tree ι v.1) (Tree ι w.1))⟩ ↔ F v ∧ F w
  sum : ∀ v w u : Val ι, Perm.ctrVal v w = some u → (F u ↔ F v ∧ F w)

def Holds (F : Val ι → Prop) (N : NetAt ι) : Prop := ∀ z v, N z = some v → F v

lemma steady_in (S : Set ι) : Steady fun v : Val ι => AllIn S v.1 v.2 := by
  refine ⟨fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,?_⟩
  rintro ⟨A,s⟩ ⟨B,t⟩ u h
  by_cases e : B = A
  · subst B
    cases A with
    | lit a b =>
      simp only [Perm.ctrVal,↓reduceDIte,Perm.plusTree] at h
      obtain rfl := Option.some.inj h
      change (∀ w ∈ Expansion.terms s + Expansion.terms t,_) ↔ _
      simp only [Multiset.mem_add,or_imp,forall_and]
      exact Iff.rfl
    | disj => simp [Perm.ctrVal,Perm.plusTree] at h
    | conj A B =>
      simp only [Perm.ctrVal,↓reduceDIte,Perm.plusTree] at h
      obtain rfl := Option.some.inj h
      change (∀ w ∈ Expansion.terms s + Expansion.terms t,_) ↔ _
      simp only [Multiset.mem_add]
      exact ⟨fun h => ⟨fun w m => h w (.inl m),fun w m => h w (.inr m)⟩,
        fun h w m => m.elim (h.1 w) (h.2 w)⟩
  · simp [Perm.ctrVal,e] at h

lemma steady_paired (K : Set ι) : Steady fun v : Val ι => Paired K v.1 v.2 := by
  refine ⟨fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,?_⟩
  rintro ⟨A,s⟩ ⟨B,t⟩ u h
  by_cases e : B = A
  · subst B
    cases A with
    | lit a b =>
      simp only [Perm.ctrVal,↓reduceDIte,Perm.plusTree] at h
      obtain rfl := Option.some.inj h
      exact iff_of_true trivial ⟨trivial,trivial⟩
    | disj => simp [Perm.ctrVal,Perm.plusTree] at h
    | conj A B =>
      simp only [Perm.ctrVal,↓reduceDIte,Perm.plusTree] at h
      obtain rfl := Option.some.inj h
      change (∀ w ∈ Expansion.terms s + Expansion.terms t,_) ↔ _
      simp only [Multiset.mem_add]
      exact ⟨fun h => ⟨fun w m => h w (.inl m),fun w m => h w (.inr m)⟩,
        fun h w m => m.elim (h.1 w) (h.2 w)⟩
  · simp [Perm.ctrVal,e] at h

lemma unOp_at {r : URule} {v : Option (Val ι)} : unOp r x v N x = v := ite_eq_left rfl

lemma unOp_off {r : URule} {v : Option (Val ι)} (a : z ≠ x) (b : z ∉ r.digits.map (· :: x)) :
    unOp r x v N z = N z := (ite_eq_right a).trans (ite_eq_right b)

lemma unOp_used {r : URule} {v : Option (Val ι)} (a : z ≠ x) (b : z ∈ r.digits.map (· :: x)) :
    unOp r x v N z = none := (ite_eq_right a).trans (ite_eq_left b)

theorem un_holds (s : Steady F) {r : URule} (b : r.net x N ≠ none) (n : N x = none) :
    Holds F (unOp r x (r.net x N) N) ↔ Holds F N := by
  obtain ⟨u,e⟩ := Option.ne_none_iff_exists'.mp b
  -- the new value and the values it replaces
  have key : F u ↔ ∀ z ∈ r.digits.map (· :: x), ∀ v, N z = some v → F v := by
    cases r with
    | or₀ B =>
      obtain ⟨v,k,rfl⟩ := Option.map_eq_some_iff.mp e
      simp only [URule.digits,List.map_cons,List.map_nil,List.mem_singleton,forall_eq,k,
        Option.some.injEq,forall_eq']
      exact s.low v B
    | or₁ A =>
      obtain ⟨v,k,rfl⟩ := Option.map_eq_some_iff.mp e
      simp only [URule.digits,List.map_cons,List.map_nil,List.mem_singleton,forall_eq,k,
        Option.some.injEq,forall_eq']
      exact s.high A v
    | or₂ =>
      cases k : N (0 :: x) with
      | none => simp [URule.net,k] at e
      | some v =>
        cases l : N (1 :: x) with
        | none => simp [URule.net,k,l] at e
        | some w =>
          simp only [URule.net,k,l,Option.some.injEq] at e
          subst e
          simp only [URule.digits,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,
            or_false,forall_eq_or_imp,forall_eq,k,l,Option.some.injEq,forall_eq']
          exact s.both v w
    | ctr =>
      cases k : N (2 :: x) with
      | none => simp [URule.net,k] at e
      | some v =>
        cases l : N (3 :: x) with
        | none => simp [URule.net,k,l] at e
        | some w =>
          simp only [URule.net,k,l] at e
          simp only [URule.digits,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,
            or_false,forall_eq_or_imp,forall_eq,k,l,Option.some.injEq,forall_eq']
          exact s.sum v w u e
  constructor
  · intro h z v m
    by_cases a : z ∈ r.digits.map (· :: x)
    · exact key.mp (h x u (unOp_at.trans e)) z a v m
    · have c : z ≠ x := fun c => by rw [c,n] at m; cases m
      exact h z v ((unOp_off c a).trans m)
  · intro h z v m
    by_cases c : z = x
    · subst c
      obtain rfl := Option.some.inj (e.symm.trans (unOp_at.symm.trans m))
      exact key.mpr fun z _ v => h z v
    · by_cases a : z ∈ r.digits.map (· :: x)
      · rw [unOp_used c a] at m; cases m
      · exact h z v ((unOp_off c a).symm.trans m)

lemma net_live {r : URule} {f : t.Wire → ι} (h : r.seq x t.concl ≠ none) :
    r.net x (Perm.annotate t f) ≠ none := by
  have e : (fun z => (Perm.annotate t f z).map Sigma.fst) = t.concl :=
    funext (Perm.fst_annotate t f)
  intro bad
  have m := congrArg (Option.map Sigma.fst) bad
  rw [Perm.fst_net,e] at m
  exact h m

/-- The values of an ∧-rule. -/
theorem and_holds {v w : Val ι} (a : L (0 :: x) = some v) (b : R (1 :: x) = some w)
    (l : L x = none) (r : R x = none) (d : Perm.Disj L R) :
    Holds F (andOp x (andNet x L R) L R) ↔ F (Perm.andVal v w) ∧
      (∀ z u, z ≠ 0 :: x → L z = some u → F u) ∧ ∀ z u, z ≠ 1 :: x → R z = some u → F u := by
  have here : andOp x (andNet x L R) L R x = some (Perm.andVal v w) := by
    simp [andOp,andNet,andV,a,b]
  have away {z} (n : z ≠ x) (m : z ≠ 0 :: x) (k : z ≠ 1 :: x) :
      andOp x (andNet x L R) L R z = (L z).or (R z) := by simp [andOp,n,m,k]
  constructor
  · intro h
    refine ⟨h x _ here,fun z u m e => ?_,fun z u m e => ?_⟩
    · have n : z ≠ x := fun c => by rw [c,l] at e; cases e
      have k : z ≠ 1 :: x := fun c => by
        rcases d z with d|d
        · rw [d] at e; cases e
        · rw [c,b] at d; cases d
      exact h z u (by rw [away n m k,e]; rfl)
    · have n : z ≠ x := fun c => by rw [c,r] at e; cases e
      have none : L z = none := (d z).resolve_right (by rw [e]; exact Option.some_ne_none u)
      have k : z ≠ 0 :: x := fun c => by rw [c,a] at none; cases none
      exact h z u (by rw [away n k m,none,e]; rfl)
  · rintro ⟨h,p,q⟩ z u e
    by_cases n : z = x
    · subst n
      obtain rfl := Option.some.inj (here.symm.trans e)
      exact h
    by_cases m : z = 0 :: x
    · simp [andOp,m] at e
    by_cases k : z = 1 :: x
    · simp [andOp,k] at e
    rw [away n m k] at e
    cases c : L z with
    | none => rw [c] at e; exact q z u k e
    | some w => rw [c] at e; exact p z u m (c.trans e)

theorem mix_holds (d : Perm.Disj L R) : Holds F (mixOp L R) ↔ Holds F L ∧ Holds F R := by
  constructor
  · intro h
    refine ⟨fun z u e => h z u (by simp [mixOp,e]),fun z u e => h z u ?_⟩
    have none : L z = none := (d z).resolve_right (by rw [e]; exact Option.some_ne_none u)
    simp [mixOp,none,e]
  · rintro ⟨p,q⟩ z u e
    cases c : L z with
    | none => rw [mixOp,c] at e; exact q z u e
    | some w => rw [mixOp,c] at e; exact p z u (c.trans e)

/-- The premises of a well-formed ∧-rule. -/
lemma and_premises {p q : PT} {f : (PT.and x p q).Wire → ι} (h : (PT.and x p q).WF) :
    ∃ v w, Perm.annotate p (f ∘ Sum.inl) (0 :: x) = some v ∧
      Perm.annotate q (f ∘ Sum.inr) (1 :: x) = some w ∧ Perm.annotate p (f ∘ Sum.inl) x = none ∧
      Perm.annotate q (f ∘ Sum.inr) x = none ∧
      Perm.Disj (Perm.annotate p (f ∘ Sum.inl)) (Perm.annotate q (f ∘ Sum.inr)) := by
  obtain ⟨_,_,a,b,c,d,j⟩ := h
  obtain ⟨v,a⟩ := Option.ne_none_iff_exists'.mp (mt Perm.annotate_eq_none.mp a)
  obtain ⟨w,b⟩ := Option.ne_none_iff_exists'.mp (mt Perm.annotate_eq_none.mp b)
  exact ⟨v,w,a,b,ann_none c,ann_none d,fun z => (j z).imp ann_none ann_none⟩

/-- The leaves of the net carry the labels of the wires. -/
theorem annotate_in (h : t.WF) (f : t.Wire → ι) (m : ∀ a, f a ∈ S) :
    Holds (fun v => AllIn S v.1 v.2) (Perm.annotate t f) := by
  induction t with
  | ax p q a =>
    intro z v e
    change Perm.axOp p q _ _ z = _ at e
    unfold Perm.axOp at e
    split_ifs at e
    · obtain rfl := Option.some.inj e
      intro w n
      obtain rfl := Multiset.mem_singleton.mp n
      exact m _
    · obtain rfl := Option.some.inj e
      intro w n
      obtain rfl := Multiset.mem_singleton.mp n
      exact m _
  | un r x t ih =>
    change t.Wire → ι at f
    exact (un_holds (steady_in S) (net_live h.2.1) (ann_none h.2.2)).mpr (ih h.1 f m)
  | and x p q i j =>
    obtain ⟨v,w,a,b,c,d,e⟩ := and_premises (f:=f) h
    have l := i h.1 (f ∘ Sum.inl) fun a => m _
    have r := j h.2.1 (f ∘ Sum.inr) fun a => m _
    refine (and_holds a b c d e).mpr ⟨?_,fun z u _ => l z u,fun z u _ => r z u⟩
    intro y n
    obtain rfl := Multiset.mem_singleton.mp n
    exact ⟨l _ _ a,r _ _ b⟩
  | mix p q i j =>
    exact (mix_holds fun z => (h.2.2 z).imp ann_none ann_none).mpr
      ⟨i h.1 (f ∘ Sum.inl) fun a => m _,j h.2.1 (f ∘ Sum.inr) fun a => m _⟩

/-- In a Mix-free derivation a paired set of wires is everything or nothing. -/
theorem paired_whole (h : t.WF) (m : MixFree.mixes t = 0) (f : t.Wire → ι)
    (k : Holds (fun v => Paired K v.1 v.2) (Perm.annotate t f)) :
    (∀ a, f a ∈ K) ∨ ∀ a, f a ∈ Kᶜ := by
  induction t with
  | ax p q a =>
    change Unit → ι at f
    by_cases e : f () ∈ K
    · exact .inl fun _ => e
    · exact .inr fun _ => e
  | un r x t ih =>
    change t.Wire → ι at f
    exact ih h.1 m f ((un_holds (steady_paired K) (net_live h.2.1) (ann_none h.2.2)).mp k)
  | and x p q i j =>
    obtain ⟨v,w,a,b,c,d,e⟩ := and_premises (f:=f) h
    obtain ⟨n,l,r⟩ := (and_holds a b c d e).mp k
    obtain ⟨same,l',r'⟩ := n (v.2,w.2) (Multiset.mem_singleton_self _)
    have mp : MixFree.mixes p = 0 := Nat.eq_zero_of_add_eq_zero_right m
    have mq : MixFree.mixes q = 0 := Nat.eq_zero_of_add_eq_zero_left m
    have hp := i h.1 mp (f ∘ Sum.inl) fun z u e => by
      by_cases o : z = 0 :: x
      · subst o; obtain rfl := Option.some.inj (a.symm.trans e); exact l'
      · exact l z u o e
    have hq := j h.2.1 mq (f ∘ Sum.inr) fun z u e => by
      by_cases o : z = 1 :: x
      · subst o; obtain rfl := Option.some.inj (b.symm.trans e); exact r'
      · exact r z u o e
    rcases hp with hp|hp <;> rcases hq with hq|hq
    · exact .inl (Sum.rec hp hq)
    · exact (allIn_absurd v.2 (annotate_in h.1 _ hp _ _ a)
        (same.mpr (annotate_in h.2.1 _ hq _ _ b))).elim
    · exact (allIn_absurd w.2 (annotate_in h.2.1 _ hq _ _ b)
        (same.mp (annotate_in h.1 _ hp _ _ a))).elim
    · exact .inr (Sum.rec hp hq)
  | mix p q => cases m

end Nets

/-! ## Mix-free proofs -/

open Linking

variable {Γ Δ Ω : ASeq} {i j c : Addr} {x : ℕ} {s : Bool} {t : PT}
variable {f : Compound.Frame Γ Δ Ω i j (lit x s)} {P : Annals Γ} {Q : Annals Δ}

/-- A Mix-free derivation has no proper subproof. -/
lemma strong_whole (h : Perm.Proves t Γ) (m : MixFree.mixes t = 0)
    {K : Set (ofAnnals (strongProof h)).ι} (l : (ofAnnals (strongProof h)).Lifts K)
    (n : K.Nonempty) : K = Set.univ := by
  let X := strongProof h
  have hp := Image.strong_proves h
  have dec := Image.core_decode hp
  have core := Image.core_strong h.1
  obtain ⟨φ,adj,col,over⟩ := ofAnnals_data X
  let ψ : Token (ofAnnals X).ι ≃ Token (Weak.gc (Weak.strong t)).Wire := φ
  have adj' (u v : Token (ofAnnals X).ι) :
      (ofAnnals X).C.Adj u v ↔ (Weak.source hp.gc.good).Adj (ψ u) (ψ v) := adj u v
  have col' (u v : Token (ofAnnals X).ι) : u.1 = v.1 ↔ (ψ u).1 = (ψ v).1 := col u v
  have at' (u : Token (ofAnnals X).ι) : loc (Weak.tip hp.gc (ψ u)) = (ofAnnals X).loc u :=
    (congrArg loc (over u)).trans ((ofAnnals X).site_loc u)
  let K' : Set (Weak.gc (Weak.strong t)).Wire := {w | ∃ u : Token (ofAnnals X).ι,
    u.1 ∈ K ∧ (ψ u).1 = w}
  have mem (u : Token (ofAnnals X).ι) : (ψ u).1 ∈ K' ↔ u.1 ∈ K :=
    ⟨fun ⟨v,k,e⟩ => (col' v u).mpr e ▸ k,fun k => ⟨u,k,rfl⟩⟩
  have shut : Holds (fun v => Paired K' v.1 v.2) (Image.coreNet (Weak.strong t)) := by
    intro z a e
    have rep := dec.exactAt e
    have root := dec.type e
    refine shut_paired (H:=Weak.source hp.gc.good) a.2 rep.piece ?_
    -- records are locations
    have row (u : Token (ofAnnals X).ι) (p : Path) :
        (ψ u,p) ∈ (extract a.1 a.2).vertices ↔ (ofAnnals X).loc u = (z,p) := by
      have := congrFun (congrFun rep.eq (ψ u)) p
      refine (iff_of_eq this).trans ?_
      rw [← at']
      exact ⟨fun r => Prod.ext r.1 r.2,fun r => ⟨congrArg Prod.fst r,congrArg Prod.snd r⟩⟩
    intro u p k o q cross
    obtain ⟨u,rfl⟩ := ψ.surjective u
    have eu := (row u p).mp k
    have r : (raw Γ).Adj ((ofAnnals X).loc u) (z,q) := by
      rw [eu]; exact (raw_at (l:=(z,p)) root).mpr ⟨rfl,cross⟩
    obtain ⟨v,o',b,d⟩ := l ((mem u).mp o) r
    have ev : (ofAnnals X).loc v = (z,((ofAnnals X).loc v).2) := by
      have := ((ofAnnals X).hom b).1
      rw [eu] at this
      exact Prod.ext this.symm rfl
    refine ⟨ψ v,_,(row v _).mpr ev,(mem v).mpr o',(adj' u v).mp b,fun y => d ?_⟩
    rw [ev]
    exact (raw_at (l:=(z,_)) root).mpr ⟨rfl,y⟩
  have whole := paired_whole (t:=Weak.core (Weak.strong t)) (by rw [core]; exact h.1)
    (by rw [core]; exact m) (Weak.gcWire (Weak.strong t)).symm shut
  have all : ∀ w, w ∈ K' := by
    rcases whole with w|w
    · exact fun a => by simpa using w (Weak.gcWire (Weak.strong t) a)
    · obtain ⟨k,o⟩ := n
      have := w (Weak.gcWire (Weak.strong t) (ψ (k,true)).1)
      rw [Equiv.symm_apply_apply] at this
      exact (this ((mem (k,true)).mpr o)).elim
  exact Set.eq_univ_iff_forall.mpr fun k => (mem (k,true)).mp (all _)

theorem mixfree_whole (h : Atomic.StrongAt P 0) {K : Set (ofAnnals P).ι}
    (l : (ofAnnals P).Lifts K) (n : K.Nonempty) : K = Set.univ := by
  obtain ⟨t,p,m,e⟩ := h
  obtain ⟨g,a,b⟩ := ofAnnals_iso.mpr e
  have k := strong_whole p m ((lifts_equiv (K:=K) a b).mp l) (n.image g)
  refine Set.eq_univ_iff_forall.mpr fun k' => ?_
  obtain ⟨l,m,e⟩ : g k' ∈ g '' K := k ▸ Set.mem_univ _
  exact g.injective e ▸ m

lemma strongAt_meets {k : ℕ} (h : Atomic.StrongAt P k) (e : Γ i ≠ none) : Meets P i :=
  h.data.1 i e

/-- A Mix-free LK* proof has no spare part. -/
theorem mixfree_spare (h : Atomic.StrongAt P 0) (e : Γ i ≠ none) : ¬ Spare P i := by
  rintro ⟨K,n,l,r⟩
  rw [mixfree_whole h l n,ofAnnals_reaches] at r
  exact r (strongAt_meets h e)

/-- On Mix-free LK* proofs Hughes's reduction and G8a have the same results. -/
theorem mixfree_agreement (hP : Atomic.StrongAt P 0) (hQ : Atomic.StrongAt Q 0)
    (h : Clear Ω c) (Z : Annals Ω) : Eliminate f P Q Z ↔ Compound.Reduce f P Q Z :=
  (agreement h).mpr ⟨mixfree_spare hP (by rw [f.first]; exact Option.some_ne_none _),
    mixfree_spare hQ (by rw [f.second]; exact Option.some_ne_none _)⟩ Z

end PWS.LKStar.Hughes
