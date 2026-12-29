import ProofsWithoutSyntax.LKStarMcKinleyExample15

/-!
# A complete run on Example 15

With the wire z in the copied subnet the reductions of Example 15 end in a net with six links.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.McKinley

open PWS.LKStar.Formula PWS.LKStar.Graph
open PWS.LKStar.Image hiding ends Rows hit blanks
open PWS.LKStar.Compound (Cell Row Rows Slot Sound live ends View)
open Perm (Val andVal Addr ASeq NetAt)

variable {ι : Type} {A B : Formula}

/-! ## Unchanged trees -/

lemma sub_self {f : Token ι → Expansion ι} {t : Tree ι A} (h : ∀ u ∈ supp A t, f u = .one u.1) :
    sub f A t = t := by
  induction A with
  | lit a s =>
    refine Hughes.terms_ext ((Multiset.bind_congr fun x m => ?_).trans (Multiset.bind_singleton _ id |>.trans
      (Multiset.map_id _)))
    exact congrArg Expansion.terms (h (x,s) (by rw [supp_lit]; exact Multiset.mem_map_of_mem _ m))
  | conj A B i j =>
    refine Hughes.terms_ext ((Multiset.map_congr rfl fun w m => ?_).trans (Multiset.map_id _))
    have k (u) (hu : u ∈ supp A w.1 + supp B w.2) : f u = .one u.1 :=
      h u (by rw [supp_conj]; exact Multiset.mem_bind.mpr ⟨w,m,hu⟩)
    exact Prod.ext (i fun u hu => k u (Multiset.mem_add.mpr (.inl hu)))
      (j fun u hu => k u (Multiset.mem_add.mpr (.inr hu)))
  | disj A B i j =>
    cases t with
    | left s => exact congrArg OrTree.left (i fun u hu => h u (by rw [supp_left]; exact hu))
    | right s => exact congrArg OrTree.right (j fun u hu => h u (by rw [supp_right]; exact hu))
    | both s u =>
      have a := i (t:=s) fun u hu => h u (by rw [supp_both]; exact Multiset.mem_add.mpr (.inl hu))
      have b := j (t:=u) fun u hu => h u (by rw [supp_both]; exact Multiset.mem_add.mpr (.inr hu))
      exact congrArg₂ OrTree.both a b

lemma subV_self {f : Token ι → Expansion ι} {v : Val ι} (h : ∀ u ∈ v.toks, f u = .one u.1) :
    subV f v = v := congrArg (Sigma.mk v.1) (sub_self h)

lemma put_self {x : ℕ} {T : Expansion ℕ} {v : Val ℕ} (h : (x,false) ∉ v.toks) :
    subV (put x true T) v = v :=
  subV_self fun u m => ite_eq_right fun e => h ((e : u = (x,false)) ▸ m)

lemma some_eq {α : Type} {m : Multiset α} {t : Expansion α} (h : m = t.terms) : some? m = some t := by
  subst h
  unfold some?
  rw [dite_eq_left t.nonempty]

lemma pruneV_self {S : Set ι} {v : Val ι} (h : ∀ u ∈ v.toks, u.1 ∉ S) : pruneV S v = some v := by
  unfold pruneV
  rw [prune_apart h]; rfl

/-! ## Tensors that a deletion does not touch -/

def Untouched (S : Set ι) (v : Val ι) : Prop := ∀ P, Arms v.1 v.2 P → Clean S P

lemma untouched_atom {S : Set ι} {a : ℕ} {s : Bool} {T : Expansion ι} :
    Untouched S (⟨lit a s,T⟩ : Val ι) := fun _ h => h.elim

lemma untouched_and {S : Set ι} {v w : Val ι} (h : ¬ Within S v.toks) (k : ¬ Within S w.toks)
    (a : Untouched S v) (b : Untouched S w) : Untouched S (andVal v w) := by
  intro P p
  rcases arms_and.mp p with rfl|p|p
  · exact iff_of_false h k
  · exact a P p
  · exact b P p

lemma untouched_or {S : Set ι} {v w : Val ι} (a : Untouched S v) (b : Untouched S w) :
    Untouched S (both v w) := fun P p => p.elim (a P) (b P)

namespace Example15

lemma sub_plus {κ : Type} {f : Token ι → Expansion κ} (x y : Expansion (Tree ι A × Tree ι B)) :
    sub f (conj A B) (Expansion.plus x y) =
      Expansion.plus (sub f (conj A B) x) (sub f (conj A B) y) :=
  Hughes.terms_ext (Multiset.map_add _ x.terms y.terms)

lemma apart_atom {S : Set ℕ} {a i : ℕ} {s : Bool} (h : i ∉ S) :
    ¬ Within S (Perm.Val.toks (atom a s i)) := fun w =>
  h (w (i,s) (by rw [Smaller.toks_atom]; exact Multiset.mem_singleton_self _))

/-- D with two witnesses. -/
def pairD (x y : Tree ℕ (disj (lit 0 true) (lit 0 true))) (m z m' z' : ℕ) : Val ℕ :=
  ⟨conj (disj (lit 0 true) (lit 0 true)) (conj (lit 1 true) (lit 0 true)),
    Expansion.plus (.one (x,(andVal (atom 1 true m) (atom 0 true z)).2))
      (.one (y,(andVal (atom 1 true m') (atom 0 true z')).2))⟩

abbrev bothP (o n : ℕ) : Tree ℕ (disj (lit 0 true) (lit 0 true)) := (both (atom 0 true o) (atom 0 true n)).2
abbrev leftP (o : ℕ) : Tree ℕ (disj (lit 0 true) (lit 0 true)) := (Image.left (atom 0 true o) (lit 0 true)).2
abbrev rightP (n : ℕ) : Tree ℕ (disj (lit 0 true) (lit 0 true)) := (Image.right (lit 0 true) (atom 0 true n)).2

/-- p̄ with four wires. -/
def four (i j k l : ℕ) : Val ℕ := ⟨lit 0 false,Expansion.plus (.one i) (.plus (.one j)
  (.plus (.one k) (.one l)))⟩

lemma toks_four (i j k l : ℕ) : Perm.Val.toks (four i j k l) =
    {(i,false)} + ({(j,false)} + ({(k,false)} + {(l,false)})) := supp_lit (a:=0) (s:=false) _

lemma toks_pairD (x y : Tree ℕ (disj (lit 0 true) (lit 0 true))) (m z m' z' : ℕ) :
    Perm.Val.toks (pairD x y m z m' z') = supp _ x + ({(m,true)} + {(z,true)}) +
      (supp _ y + ({(m',true)} + {(z',true)})) := by
  have e (m z : ℕ) : supp (conj (lit 1 true) (lit 0 true)) (andVal (atom 1 true m) (atom 0 true z)).2 =
      {(m,true)} + {(z,true)} := by
    change Perm.Val.toks (andVal _ _) = _
    rw [toks_and,Smaller.toks_atom,Smaller.toks_atom]
  refine (supp_conj ..).trans ((Multiset.add_bind _ _ _).trans ?_)
  exact congrArg₂ (· + ·) ((Multiset.singleton_bind _ _).trans (congrArg _ (e _ _)))
    ((Multiset.singleton_bind _ _).trans (congrArg _ (e _ _)))

lemma supp_bothP (o n : ℕ) : supp _ (bothP o n) = {(o,true)} + {(n,true)} :=
  (toks_or (v:=atom 0 true o) (w:=atom 0 true n)).trans
    (congrArg₂ _ (Smaller.toks_atom _ _ _) (Smaller.toks_atom _ _ _))
lemma supp_leftP (o : ℕ) : supp _ (leftP o) = {(o,true)} :=
  (Image.toks_left (atom 0 true o) (lit 0 true)).trans (Smaller.toks_atom _ _ _)
lemma supp_rightP (n : ℕ) : supp _ (rightP n) = {(n,true)} :=
  (Image.toks_right (lit 0 true) (atom 0 true n)).trans (Smaller.toks_atom _ _ _)

/-- The net with six links. -/
def six : Rows := [.hit (four 12 11 16 17),.hit (twin 15 14),
  .hit (pairD (rightP 12) (leftP 11) 14 16 15 17)]

lemma ends_six : ends six = {(12,false)} + ({(11,false)} + ({(16,false)} + {(17,false)})) +
    ({(15,false)} + {(14,false)} + ({(12,true)} + ({(14,true)} + {(16,true)}) +
      ({(11,true)} + ({(15,true)} + {(17,true)})) + 0)) := by
  refine (ends_hits [four 12 11 16 17,twin 15 14,pairD (rightP 12) (leftP 11) 14 16 15 17]).trans ?_
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,toks_four,toks_twin,toks_pairD,
    supp_leftP,supp_rightP]

/-! ## The contraction -/

/-- The kingdom: the wires o, n, m and z. -/
def full : Set ℕ := {5,6,7,8}

/-- With z the set is a subnet. The only tensor that connects it with the rest is the cut. -/
theorem full_subnet : Subnet full page44.vals := by
  let P₀ : Arm ℕ := (Perm.Val.toks (inner 0 1 3 4),Perm.Val.toks (tee 5 6 7))
  have only {P : Arm ℕ} {u v : Token ℕ} (s : Side page44.vals P u v)
      (n : ¬ Within full (P.1 + P.2)) (h : u.1 ∈ full ∨ v.1 ∈ full) : P = P₀ := by
    obtain ⟨⟨x,m,a⟩,b⟩ := s
    have hu : u ∈ P.1 + P.2 := Multiset.mem_add.mpr (b.imp And.left And.left)
    have hv : v ∈ P.1 + P.2 := Multiset.mem_add.mpr (b.symm.imp And.right And.right)
    have k : ∃ w ∈ P.1 + P.2, w.1 ∈ full := h.elim (fun h => ⟨u,hu,h⟩) fun h => ⟨v,hv,h⟩
    have le {y : Val ℕ} (a : Arms y.1 y.2 P) {w} (hw : w ∈ P.1 + P.2) : w ∈ y.toks :=
      Multiset.mem_of_le a.le hw
    have e : page44.vals = [andVal (inner 0 1 3 4) (tee 5 6 7),three 0 1 8,twin 4 3,dee 5 6 7 8] := rfl
    rw [e] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    obtain ⟨w,hw,kw⟩ := k
    rcases m with rfl|rfl|rfl|rfl
    · rcases arms_and.mp a with rfl|a|a
      · rfl
      · have := le a hw
        rw [toks_inner] at this
        simp only [Multiset.mem_add,Multiset.mem_singleton] at this
        rcases this with (rfl|rfl)|rfl|rfl <;> simp [full] at kw
      · refine (n fun w hw => ?_).elim
        have := le a hw
        rw [toks_tee] at this
        simp only [Multiset.mem_add,Multiset.mem_singleton] at this
        rcases this with (rfl|rfl)|rfl <;> simp [full]
    · exact a.elim
    · have := le a hw
      rw [toks_twin] at this
      simp only [Multiset.mem_add,Multiset.mem_singleton] at this
      rcases this with rfl|rfl <;> simp [full] at kw
    · refine (n fun w hw => ?_).elim
      have := le a hw
      rw [toks_dee] at this
      simp only [Multiset.mem_add,Multiset.mem_singleton] at this
      rcases this with (rfl|rfl)|rfl|rfl <;> simp [full]
  intro l g c out ⟨e₁,h₁,i₁⟩ ⟨e₂,h₂,i₂⟩
  have m₁ := List.mem_of_mem_head? h₁
  have m₂ := List.mem_of_mem_getLast? h₂
  have a₁ := only (g.1 e₁ m₁) (out e₁ m₁) (.inl i₁)
  have a₂ := only (g.1 e₂ m₂) (out e₂ m₂) (.inr i₂)
  obtain rfl := List.inj_on_of_nodup_map g.2 m₁ m₂ (a₁.trans a₂.symm)
  have no {u : Token ℕ} (h : u ∈ P₀.1) : u.1 ∉ full := by
    have h : u ∈ Perm.Val.toks (inner 0 1 3 4) := h
    rw [toks_inner] at h
    simp only [Multiset.mem_add,Multiset.mem_singleton] at h
    rcases h with (rfl|rfl)|rfl|rfl <;> simp [full]
  have q := (g.1 e₁ m₁).2
  rw [a₁] at q
  exact q.elim (fun q => no q.1 i₁) fun q => no q.2 i₂

def s₁ : State ℕ := ⟨[⟨w₁ 0 6,tee 10 12 14⟩,⟨w₂ 2 8,tee 11 13 15⟩],
  [.hit (four 0 2 16 17),.hit (twin 8 6),.hit (pairD (bothP 10 12) (bothP 11 13) 14 16 15 17)]⟩

lemma copied {b : Bool} {o n m z : ℕ} : subV number (subV (copy b) (dee o n m z)) =
    dee (2*o+b.toNat) (2*n+b.toNat) (2*m+b.toNat) (2*z+b.toNat) := by
  have a (c : ℕ) (i : ℕ) : subV number (subV (copy b) (atom c true i)) = atom c true (2*i+b.toNat) := by
    rw [sub_atom (f:=copy b) (j:=(i,b)) rfl]; exact sub_atom rfl
  simp only [dee,subV_and,sub_or,a]

theorem step₁ : Step page44 s₁ := by
  have h := Step.contraction (C:=conj (disj (lit 0 true) (lit 0 true)) (lit 1 true)) .tensor .tensor
    (w₁ 0 3).2 (w₂ 1 4).2 (tee 5 6 7) full (cs:=[]) (r:=page44.roots)
    (by rw [toks_tee]; simp [Within,full])
    (by
      change ∀ u ∈ Perm.Val.toks (w₁ 0 3) + Perm.Val.toks (w₂ 1 4),_
      rw [toks_w₁,toks_w₂]; simp [full]) full_subnet
  refine h.to rfl (congrArg₂ State.mk ?_ ?_)
  · refine congrArg₂ (fun a b => [a,b]) (congrArg₂ Cut.mk ?_ ?_) (congrArg₂ Cut.mk ?_ ?_)
    · change subV number (subV (copy false) (w₁ 0 3)) = _
      rw [sub_w₁ (i':=(0,false)) (k':=(3,false)) rfl rfl]; exact sub_w₁ rfl rfl
    · change subV number (subV (copy false) (tee 5 6 7)) = _
      rw [sub_tee (f:=copy false) (o':=(5,false)) (n':=(6,false)) (m':=(7,false)) rfl rfl rfl]
      exact sub_tee rfl rfl rfl
    · change subV number (subV (copy false) (w₂ 1 4)) = _
      rw [sub_w₂ (i':=(1,false)) (k':=(4,false)) rfl rfl]; exact sub_w₂ rfl rfl
    · change subV number (subV (copy true) (tee 5 6 7)) = _
      rw [sub_tee (f:=copy true) (o':=(5,true)) (n':=(6,true)) (m':=(7,true)) rfl rfl rfl]
      exact sub_tee rfl rfl rfl
  · have n0 : 0 ∉ full := by simp [full]
    have n1 : 1 ∉ full := by simp [full]
    have n3 : 3 ∉ full := by simp [full]
    have n4 : 4 ∉ full := by simp [full]
    have i8 : 8 ∈ full := by simp [full]
    change [Cell.hit (subV number (dupV full (three 0 1 8))),.hit (subV number (dupV full (twin 4 3))),
      .hit (subV number (dupV full (dee 5 6 7 8)))] = _
    have a : subV number (dupV full (three 0 1 8)) = four 0 2 16 17 := by
      refine congrArg (Sigma.mk (lit 0 false)) ?_
      have t (i : ℕ) (h : i ∉ full) : join (twice full (i,false)) (fun x => number (x,false)) = .one (2*i) := by
        rw [twice,ite_eq_right h]; exact join_one _ _
      have t' : join (twice full (8,false)) (fun x => number (x,false)) = .plus (.one 16) (.one 17) := by
        rw [twice,ite_eq_left i8]
        exact (join_plus _ _ _).trans (congrArg₂ Expansion.plus (join_one _ _) (join_one _ _))
      have e : (dupV full (three 0 1 8)).2 = Expansion.plus (twice full (0,false))
          (.plus (twice full (1,false)) (twice full (8,false))) :=
        (join_plus _ _ _).trans (congrArg₂ Expansion.plus (join_one _ _)
          ((join_plus _ _ _).trans (congrArg₂ Expansion.plus (join_one _ _) (join_one _ _))))
      refine (congrArg (fun e : Expansion (ℕ × Bool) => join e fun x => number (x,false)) e).trans ?_
      refine (join_plus _ _ _).trans (congrArg₂ Expansion.plus (t 0 n0) ?_)
      exact (join_plus _ _ _).trans (congrArg₂ Expansion.plus (t 1 n1) t')
    have b : subV number (dupV full (twin 4 3)) = twin 8 6 := by
      rw [twin,dup_and (by rw [Smaller.toks_atom,Smaller.toks_atom]; simp [Within,n4]),subV_and,
        dup_atom_out n4,dup_atom_out n3]; rfl
    have c : subV number (dupV full (dee 5 6 7 8)) = pairD (bothP 10 12) (bothP 11 13) 14 16 15 17 := by
      have w : Within full (Perm.Val.toks (both (atom 0 true 5) (atom 0 true 6)) +
          Perm.Val.toks (andVal (atom 1 true 7) (atom 0 true 8))) := by
        rw [toks_and,toks_or]; simp [Within,full]
      have p : dupV full (dee 5 6 7 8) = ⟨conj (disj (lit 0 true) (lit 0 true)) (conj (lit 1 true) (lit 0 true)),
          Expansion.plus (subV (copy false) (dee 5 6 7 8)).2
          (subV (copy true) (dee 5 6 7 8)).2⟩ :=
        Sigma.ext rfl (heq_of_eq ((join_one _ _).trans (ite_eq_left w)))
      have q (b : Bool) := eq_of_heq (Sigma.mk.inj (copied (b:=b) (o:=5) (n:=6) (m:=7) (z:=8))).2
      rw [p]
      refine Sigma.ext rfl (heq_of_eq ?_)
      refine Eq.trans (sub_plus _ _) ?_
      exact congrArg₂ Expansion.plus (q false) (q true)
    rw [a,b,c]

/-! ## The other steps -/

def pairN (o n : ℕ) : Val ℕ := andVal (atom 0 false o) (atom 0 false n)

lemma toks_pairN (o n : ℕ) : Perm.Val.toks (pairN o n) = {(o,false)} + {(n,false)} := by
  rw [pairN,toks_and,Smaller.toks_atom,Smaller.toks_atom]

lemma yank_to {a x y : ℕ} {cs cs' : List (Cut ℕ)} {r r' : Row ℕ}
    (hc : cs.map (Cut.map (subV (put x true (.one y)))) = cs')
    (hr : r.map (cell (some ∘ subV (put x true (.one y)))) = r') :
    Step ⟨⟨atom a true x,atom a false y⟩ :: cs,r⟩ ⟨cs',r'⟩ :=
  (Step.yank (a:=a) (x:=x) (T:=(Expansion.one y : Expansion ℕ)) (cs:=cs) (r:=r)).to rfl
    (congrArg₂ State.mk hc hr)

lemma put_ne {x y z : ℕ} (h : z ≠ x) : put x true (.one y) (z,false) = .one z :=
  ite_eq_right fun e => h (congrArg Prod.fst e)

lemma put_eq {x y : ℕ} : put x true (.one y) (x,false) = .one y := ite_eq_left rfl

lemma sub_four {f : Token ℕ → Expansion ℕ} {i j k l i' j' k' l' : ℕ} (hi : f (i,false) = .one i')
    (hj : f (j,false) = .one j') (hk : f (k,false) = .one k') (hl : f (l,false) = .one l') :
    subV f (four i j k l) = four i' j' k' l' := by
  refine congrArg (Sigma.mk (lit 0 false)) ((join_plus _ _ _).trans
    (congrArg₂ Expansion.plus ((join_one _ _).trans hi) ?_))
  refine (join_plus _ _ _).trans (congrArg₂ Expansion.plus ((join_one _ _).trans hj) ?_)
  exact (join_plus _ _ _).trans (congrArg₂ Expansion.plus
    ((join_one _ _).trans hk) ((join_one _ _).trans hl))

lemma pairD_fixed {a b : Tree ℕ (disj (lit 0 true) (lit 0 true))} {m z m' z' x : ℕ} {T : Expansion ℕ}
    (ha : ∀ u ∈ supp _ a, u.2 = true) (hb : ∀ u ∈ supp _ b, u.2 = true) :
    subV (put x true T) (pairD a b m z m' z') = pairD a b m z m' z' := by
  refine put_self fun h => ?_
  rw [toks_pairD] at h
  simp only [Multiset.mem_add,Multiset.mem_singleton,Prod.mk.injEq,Bool.false_eq_true,and_false,
    or_false] at h
  rcases h with h|h
  · exact nomatch ha _ h
  · exact nomatch hb _ h

lemma pos_both (o n : ℕ) : ∀ u ∈ supp _ (bothP o n), u.2 = true := by rw [supp_bothP]; simp
lemma pos_left (o : ℕ) : ∀ u ∈ supp _ (leftP o), u.2 = true := by rw [supp_leftP]; simp
lemma pos_right (o : ℕ) : ∀ u ∈ supp _ (rightP o), u.2 = true := by rw [supp_rightP]; simp

lemma prune_gone {S : Set ℕ} {o : ℕ} (h : o ∈ S) :
    prune S (lit 0 true) (Expansion.one o : Expansion ℕ) = none := by
  have e : Multiset.filter (· ∉ S) ({o} : Multiset ℕ) = 0 := by simp [h]
  change some? (Multiset.filter (· ∉ S) ({o} : Multiset ℕ)) = none
  rw [e]
  unfold some?
  rw [dite_eq_right (by simp)]

lemma prune_kept {S : Set ℕ} {o : ℕ} (h : o ∉ S) :
    prune S (lit 0 true) (Expansion.one o : Expansion ℕ) = some (Expansion.one o : Expansion ℕ) :=
  prune_apart fun u m => by
    have m : u ∈ Perm.Val.toks (atom 0 true o) := m
    rw [Smaller.toks_atom] at m
    cases Multiset.mem_singleton.mp m; exact h

lemma prune_first {S : Set ℕ} {o n : ℕ} (h : o ∈ S) (k : n ∉ S) :
    prune S _ (bothP o n) = some (rightP n) := by
  change prune S (disj (lit 0 true) (lit 0 true)) (OrTree.both _ _) = _
  simp only [prune]
  split <;> rename_i p q
  · exact nomatch (prune_gone h).symm.trans p
  · exact nomatch (prune_gone h).symm.trans p
  · exact congrArg some (congrArg OrTree.right (Option.some.inj (q.symm.trans (prune_kept k))))
  · exact nomatch (prune_kept k).symm.trans q

lemma prune_second {S : Set ℕ} {o n : ℕ} (h : n ∈ S) (k : o ∉ S) :
    prune S _ (bothP o n) = some (leftP o) := by
  change prune S (disj (lit 0 true) (lit 0 true)) (OrTree.both _ _) = _
  simp only [prune]
  split <;> rename_i p q
  · exact nomatch (prune_gone h).symm.trans q
  · exact congrArg some (congrArg OrTree.left (Option.some.inj (p.symm.trans (prune_kept k))))
  · exact nomatch (prune_kept k).symm.trans p
  · exact nomatch (prune_kept k).symm.trans p

lemma prune_pairD {S : Set ℕ} {x y x' y' : Tree ℕ (disj (lit 0 true) (lit 0 true))} {m z m' z' : ℕ}
    (hx : prune S _ x = some x') (hy : prune S _ y = some y') (h : m ∉ S ∧ z ∉ S ∧ m' ∉ S ∧ z' ∉ S) :
    pruneV S (pairD x y m z m' z') = some (pairD x' y' m z m' z') := by
  have e (m z : ℕ) (h : m ∉ S) (k : z ∉ S) : prune S (conj (lit 1 true) (lit 0 true))
      (andVal (atom 1 true m) (atom 0 true z)).2 = some (andVal (atom 1 true m) (atom 0 true z)).2 :=
    prune_apart fun u hu => by
      have hu : u ∈ Perm.Val.toks (andVal (atom 1 true m) (atom 0 true z)) := hu
      rw [toks_and,Smaller.toks_atom,Smaller.toks_atom] at hu
      simp only [Multiset.mem_add,Multiset.mem_singleton] at hu
      rcases hu with rfl|rfl <;> assumption
  have a := e m z h.1 h.2.1
  have b := e m' z' h.2.2.1 h.2.2.2
  refine congrArg (Option.map _) (some_eq (t:=(pairD x' y' m z m' z').2) ?_)
  have g {x x' : Tree ℕ (disj (lit 0 true) (lit 0 true))} {t : Tree ℕ (conj (lit 1 true) (lit 0 true))}
      (hx : prune S _ x = some x') (ht : prune S _ t = some t) :
      Multiset.filterMap (fun w : Tree ℕ (disj (lit 0 true) (lit 0 true)) ×
        Tree ℕ (conj (lit 1 true) (lit 0 true)) => (prune S _ w.1).bind fun x =>
          (prune S _ w.2).map fun y => (x,y)) {(x,t)} = {(x',t)} := by
    refine (Multiset.filterMap_cons_some _ _ _ (?_ : _ = some (x',t))).trans rfl
    change (prune S _ x).bind (fun x => (prune S _ t).map fun y => (x,y)) = _
    rw [hx,ht]; rfl
  exact (Multiset.filterMap_add _ _ _).trans (congrArg₂ _ (g hx a) (g hy b))

lemma cut_kept {S : Set ℕ} {c : Cut ℕ} (h : ∀ u ∈ c.val.toks, u.1 ∉ S) : c.prune S = some c := by
  have k (u) (m : u ∈ c.left.toks + c.right.toks) : u.1 ∉ S := h u (by rw [Cut.val,toks_and]; exact m)
  unfold Cut.prune
  rw [pruneV_self fun u m => k u (Multiset.mem_add.mpr (.inl m)),
    pruneV_self fun u m => k u (Multiset.mem_add.mpr (.inr m))]
  rfl

lemma row_kept {S : Set ℕ} {v w : Val ℕ} (h : pruneV S v = some w) :
    cell (pruneV S) (.hit v) = .hit w := by simp [cell,h]

lemma untouched_pairD {S : Set ℕ} {o n o' n' m z m' z' : ℕ} (h : n ∉ S ∨ o ∉ S) (k : n' ∉ S ∨ o' ∉ S)
    (hm : m ∉ S) (hz : z ∉ S) (hm' : m' ∉ S) (hz' : z' ∉ S) :
    Untouched S (pairD (bothP o n) (bothP o' n') m z m' z') := by
  have one {o n m z : ℕ} (h : n ∉ S ∨ o ∉ S) (hm : m ∉ S) (hz : z ∉ S) :
      Untouched S (dee o n m z) := by
    refine untouched_and ?_ ?_ (untouched_or untouched_atom untouched_atom)
      (untouched_and ?_ ?_ untouched_atom untouched_atom)
    · rw [toks_or,Smaller.toks_atom,Smaller.toks_atom]; simp [Within]; tauto
    · rw [toks_and,Smaller.toks_atom,Smaller.toks_atom]; simp [Within]; tauto
    · rw [Smaller.toks_atom]; simpa [Within]
    · rw [Smaller.toks_atom]; simpa [Within]
  rintro P ⟨w,m₁,p⟩
  rcases Multiset.mem_add.mp m₁ with m₁|m₁ <;> cases Multiset.mem_singleton.mp m₁
  · exact one h hm hz P ⟨_,Multiset.mem_singleton_self _,p⟩
  · exact one k hm' hz' P ⟨_,Multiset.mem_singleton_self _,p⟩

lemma untouched_pairD' {S : Set ℕ} {n o' n' m z m' z' : ℕ} (h : n ∉ S) (k : n' ∉ S ∨ o' ∉ S)
    (hm : m ∉ S) (hz : z ∉ S) (hm' : m' ∉ S) (hz' : z' ∉ S) :
    Untouched S (pairD (rightP n) (bothP o' n') m z m' z') := by
  rintro P ⟨w,m₁,p⟩
  rcases Multiset.mem_add.mp m₁ with m₁|m₁ <;> cases Multiset.mem_singleton.mp m₁
  · refine (untouched_and (v:=Image.right (lit 0 true) (atom 0 true n))
      (w:=andVal (atom 1 true m) (atom 0 true z)) ?_ ?_ (fun _ q => q.elim)
      (untouched_and ?_ ?_ untouched_atom untouched_atom)) P ⟨_,Multiset.mem_singleton_self _,p⟩
    · rw [Image.toks_right,Smaller.toks_atom]; simpa [Within]
    · rw [toks_and,Smaller.toks_atom,Smaller.toks_atom]; simp [Within]; tauto
    · rw [Smaller.toks_atom]; simpa [Within]
    · rw [Smaller.toks_atom]; simpa [Within]
  · exact untouched_pairD (o:=o') (n:=n') (m:=m') (z:=z') k k hm' hz' hm' hz' P
      ⟨_,Multiset.mem_add.mpr (.inr (Multiset.mem_singleton_self _)),p⟩

def c₂ : Cut ℕ := ⟨w₂ 2 8,tee 11 13 15⟩

lemma toks_c₂ : c₂.val.toks = {(2,true)} + {(8,true)} + ({(11,false)} + {(13,false)} + {(15,false)}) := by
  rw [Cut.val,c₂,toks_and,toks_w₂,toks_tee]

theorem steps₂ : Steps s₁ ⟨[c₂],[.hit (four 12 2 16 17),.hit (twin 8 14),
    .hit (pairD (rightP 12) (bothP 11 13) 14 16 15 17)]⟩ := by
  let q : Cut ℕ := ⟨atom 1 true 6,atom 1 false 14⟩
  have a : Step s₁ ⟨⟨Image.right (lit 0 true) (atom 0 true 0),pairN 10 12⟩ :: q :: [c₂],s₁.roots⟩ :=
    .logical
  have b : Step ⟨⟨Image.right (lit 0 true) (atom 0 true 0),pairN 10 12⟩ :: q :: [c₂],s₁.roots⟩
      ⟨⟨pairN 10 12,Image.right (lit 0 true) (atom 0 true 0)⟩ :: q :: [c₂],s₁.roots⟩ := .turn
  have qt : q.val.toks = {(6,true)} + {(14,false)} := by
    rw [Cut.val,toks_and,Smaller.toks_atom,Smaller.toks_atom]
  have c : Step ⟨⟨pairN 10 12,Image.right (lit 0 true) (atom 0 true 0)⟩ :: q :: [c₂],s₁.roots⟩
      ⟨[⟨atom 0 false 12,atom 0 true 0⟩,q,c₂],[.hit (four 0 2 16 17),.hit (twin 8 6),
        .hit (pairD (rightP 12) (bothP 11 13) 14 16 15 17)]⟩ := by
    have h := Step.weak₂ (atom 0 false 10) (atom 0 false 12) (atom 0 true 0) (lit 0 true) {10}
      (cs:=[q,c₂]) (r:=s₁.roots) (by rw [Smaller.toks_atom]; simp [Within])
      (by rw [Smaller.toks_atom,Smaller.toks_atom]; simp) ?_
    · refine h.to rfl (congrArg₂ State.mk (congrArg _ ?_) ?_)
      · have k₁ : q.prune {10} = some q := cut_kept (by rw [qt]; simp)
        have k₂ : c₂.prune {10} = some c₂ := cut_kept (by rw [toks_c₂]; simp)
        rw [List.filterMap_cons_some k₁,List.filterMap_cons_some k₂]; rfl
      · change [cell _ _,cell _ _,cell _ _] = _
        rw [row_kept (pruneV_self (v:=four 0 2 16 17) (by rw [toks_four]; simp)),
          row_kept (pruneV_self (v:=twin 8 6) (by rw [toks_twin]; simp)),
          row_kept (prune_pairD (prune_first (o:=10) (n:=12) (by simp) (by simp))
            (prune_apart (t:=bothP 11 13) (by rw [supp_bothP]; simp)) (by simp))]
    · rintro P ⟨v,m,p⟩
      have e : State.vals ⟨[q,c₂],s₁.roots⟩ = [q.val,c₂.val,four 0 2 16 17,twin 8 6,
        pairD (bothP 10 12) (bothP 11 13) 14 16 15 17] := rfl
      rw [e] at m
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl|rfl|rfl
      · exact untouched_and (apart_atom (by simp))
          (apart_atom (by simp)) untouched_atom untouched_atom P p
      · refine untouched_and (v:=w₂ 2 8) (w:=tee 11 13 15) (by rw [toks_w₂]; simp [Within])
          (by rw [toks_tee]; simp [Within]) (untouched_and (by simp [Within])
            (by simp [Within]) (fun _ q => q.elim) untouched_atom)
            (untouched_or (untouched_and (by simp [Within]) (by simp [Within]) untouched_atom untouched_atom)
              untouched_atom) P p
      · exact p.elim
      · exact untouched_and (apart_atom (by simp))
          (apart_atom (by simp)) untouched_atom untouched_atom P p
      · exact untouched_pairD (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) P p
  have fix (x y : ℕ) (h : x ≠ 11 ∧ x ≠ 13 ∧ x ≠ 15) :
      Cut.map (subV (put x true (.one y))) c₂ = c₂ := by
    refine congrArg₂ Cut.mk (put_self ?_) (put_self ?_)
    · rw [show c₂.left = w₂ 2 8 from rfl,toks_w₂]; simp
    · rw [show c₂.right = tee 11 13 15 from rfl,toks_tee]; simp [h]
  refine .head a (.head b (.head c (.head .turn (.head (yank_to (cs':=[q,c₂]) (r':=[.hit (four 12 2 16 17),
    .hit (twin 8 6),.hit (pairD (rightP 12) (bothP 11 13) 14 16 15 17)]) ?_ ?_) (.single (yank_to ?_ ?_))))))
  · refine congrArg₂ (fun a b => [a,b]) (congrArg₂ Cut.mk (put_self ?_) (put_self ?_)) (fix _ _ (by decide))
    · rw [show q.left = atom 1 true 6 from rfl,Smaller.toks_atom]; simp
    · rw [show q.right = atom 1 false 14 from rfl,Smaller.toks_atom]; simp
  · change [Cell.hit (subV _ _),.hit (subV _ _),.hit (subV _ _)] = _
    rw [sub_four put_eq (put_ne (by decide)) (put_ne (by decide)) (put_ne (by decide)),
      sub_twin (put_ne (by decide)) (put_ne (by decide)),pairD_fixed (pos_right _) (pos_both _ _)]
  · exact congrArg (fun a => [a]) (fix _ _ (by decide))
  · change [Cell.hit (subV _ _),.hit (subV _ _),.hit (subV _ _)] = _
    rw [sub_four (put_ne (by decide)) (put_ne (by decide)) (put_ne (by decide)) (put_ne (by decide)),
      sub_twin (put_ne (by decide)) put_eq,pairD_fixed (pos_right _) (pos_both _ _)]

theorem steps₃ : Steps ⟨[c₂],[.hit (four 12 2 16 17),.hit (twin 8 14),
    .hit (pairD (rightP 12) (bothP 11 13) 14 16 15 17)]⟩ ⟨[],six⟩ := by
  let q : Cut ℕ := ⟨atom 1 true 8,atom 1 false 15⟩
  let R : Rows := [.hit (four 12 2 16 17),.hit (twin 8 14),
    .hit (pairD (rightP 12) (bothP 11 13) 14 16 15 17)]
  have a : Step ⟨[c₂],R⟩ ⟨⟨Image.left (atom 0 true 2) (lit 0 true),pairN 11 13⟩ :: [q],R⟩ := .logical
  have b : Step ⟨⟨Image.left (atom 0 true 2) (lit 0 true),pairN 11 13⟩ :: [q],R⟩
      ⟨⟨pairN 11 13,Image.left (atom 0 true 2) (lit 0 true)⟩ :: [q],R⟩ := .turn
  have qt : q.val.toks = {(8,true)} + {(15,false)} := by
    rw [Cut.val,toks_and,Smaller.toks_atom,Smaller.toks_atom]
  have c : Step ⟨⟨pairN 11 13,Image.left (atom 0 true 2) (lit 0 true)⟩ :: [q],R⟩
      ⟨[⟨atom 0 false 11,atom 0 true 2⟩,q],[.hit (four 12 2 16 17),.hit (twin 8 14),
        .hit (pairD (rightP 12) (leftP 11) 14 16 15 17)]⟩ := by
    have h := Step.weak₁ (atom 0 false 11) (atom 0 false 13) (atom 0 true 2) (lit 0 true) {13}
      (cs:=[q]) (r:=R) (by rw [Smaller.toks_atom]; simp [Within])
      (by rw [Smaller.toks_atom,Smaller.toks_atom]; simp) ?_
    · refine h.to rfl (congrArg₂ State.mk (congrArg _ ?_) ?_)
      · have k₁ : q.prune {13} = some q := cut_kept (by rw [qt]; simp)
        rw [List.filterMap_cons_some k₁]; rfl
      · change [cell _ _,cell _ _,cell _ _] = _
        rw [row_kept (pruneV_self (v:=four 12 2 16 17) (by rw [toks_four]; simp)),
          row_kept (pruneV_self (v:=twin 8 14) (by rw [toks_twin]; simp)),
          row_kept (prune_pairD (prune_apart (t:=rightP 12) (by rw [supp_rightP]; simp))
            (prune_second (o:=11) (n:=13) (by simp) (by simp)) (by simp))]
    · rintro P ⟨v,m,p⟩
      have e : State.vals ⟨[q],R⟩ = [q.val,four 12 2 16 17,twin 8 14,
        pairD (rightP 12) (bothP 11 13) 14 16 15 17] := rfl
      rw [e] at m
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl|rfl
      · exact untouched_and (apart_atom (by simp))
          (apart_atom (by simp)) untouched_atom untouched_atom P p
      · exact p.elim
      · exact untouched_and (apart_atom (by simp))
          (apart_atom (by simp)) untouched_atom untouched_atom P p
      · exact untouched_pairD' (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) P p
  refine .head a (.head b (.head c (.head .turn (.head (yank_to (cs':=[q]) (r':=[.hit (four 12 11 16 17),
    .hit (twin 8 14),.hit (pairD (rightP 12) (leftP 11) 14 16 15 17)]) ?_ ?_) (.single (yank_to rfl ?_))))))
  · refine congrArg (fun a => [a]) (congrArg₂ Cut.mk (put_self ?_) (put_self ?_))
    · rw [show q.left = atom 1 true 8 from rfl,Smaller.toks_atom]; simp
    · rw [show q.right = atom 1 false 15 from rfl,Smaller.toks_atom]; simp
  · change [Cell.hit (subV _ _),.hit (subV _ _),.hit (subV _ _)] = _
    rw [sub_four (put_ne (by decide)) put_eq (put_ne (by decide)) (put_ne (by decide)),
      sub_twin (put_ne (by decide)) (put_ne (by decide)),pairD_fixed (pos_right _) (pos_left _)]
  · change [Cell.hit (subV _ _),.hit (subV _ _),.hit (subV _ _)] = _
    rw [sub_four (put_ne (by decide)) (put_ne (by decide)) (put_ne (by decide)) (put_ne (by decide)),
      sub_twin put_eq (put_ne (by decide)),pairD_fixed (pos_right _) (pos_left _)]
    rfl

/-- McKinley's reductions with the wire z in the copied subnet lead to a correct net with six
links. The printed result has five. -/
theorem six_links : Steps start ⟨[],six⟩ ∧ Sound six ∧ (ends six).card = 2 * 6 ∧
    (ends printed).card = 2 * 5 := by
  have s : Steps start ⟨[],six⟩ := steps44.trans (.head step₁ (steps₂.trans steps₃))
  exact ⟨s,(s.good start_good).sound,by rw [ends_six]; rfl,by rw [ends_printed]; rfl⟩

end Example15

end PWS.LKStar.McKinley
