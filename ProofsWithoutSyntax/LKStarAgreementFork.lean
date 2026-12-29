import ProofsWithoutSyntax.LKStarAgreementTinted

/-!
# The contraction of Example 15

The runs before the contraction, and the colours that the contraction creates. The copied
subnet may contain any other wires.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.McKinley.Tinted

open PWS.LKStar.Formula PWS.LKStar.Graph
open PWS.LKStar.Image hiding ends Rows hit blanks left right
open PWS.LKStar.Compound hiding Cut
open PWS.LKStar.McKinley.Colour (Ty Has HasS Of)
open PWS.LKStar.McKinley.Example15 hiding zs ws
open Perm (Val andVal andVal_inj Addr ASeq NetAt)
open Compound.Cell

/-- The wires of the two proofs. -/
structure Wires where
  (i j k l y o n m z : ℕ)
  nd : [i,j,k,l,y,o,n,m,z].Nodup

variable (W : Wires)

/-- The colours on the two copies. The copy b meets the witness with alternative β b. -/
def dye (β : Bool → Bool) (u : ℕ × Bool) : ℕ :=
  if u.1 = W.o then cond (β u.2) 5 0 else if u.1 = W.n then cond (β u.2) 1 6 else
  if u.1 = W.m then cond (β u.2) 3 2 else if u.1 = W.i then 1 else if u.1 = W.j then 0 else
  if u.1 = W.k then 3 else if u.1 = W.l then 2 else 4

lemma dyes (β : Bool → Bool) (b : Bool) : dye W β (W.o,b) = cond (β b) 5 0 ∧
    dye W β (W.n,b) = cond (β b) 1 6 ∧ dye W β (W.m,b) = cond (β b) 3 2 ∧ dye W β (W.i,b) = 1 ∧
    dye W β (W.j,b) = 0 ∧ dye W β (W.k,b) = 3 ∧ dye W β (W.l,b) = 2 ∧ dye W β (W.y,b) = 4 ∧
    dye W β (W.z,b) = 4 := by
  have nd := W.nd
  have dn : [W.z,W.m,W.n,W.o,W.y,W.l,W.k,W.j,W.i].Nodup := List.nodup_reverse.mpr nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,not_false_eq_true,
    List.nodup_nil,and_true] at nd dn
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp [dye,nd,dn]

/-- The two witnesses of the contracted formula. -/
def wit (e : Bool) : Val ℕ := cond e (w₁ W.i W.k) (w₂ W.j W.l)
def tyW (b : Bool) : Ty := .tens (fun _ => tyIn b) (fun _ => one (cond b 3 2))
def tyU (b : Bool) : Ty := .fork (.tens (fun _ => one (cond b 5 0)) (fun _ => one (cond b 1 6)))
  (one (cond b 3 2))

lemma match_wu (b : Bool) : Match (tyW b) (tyU b) :=
  .tens (.fork (.lit _) (.lit _)) (.lit _)

variable {ι : Type} {χ : ι → ℕ}

lemma tint_atom {a c : ℕ} {s : Bool} {i : ι} (h : χ i = c) : Tint χ (one c) (atom a s i) :=
  ⟨fun j m => by cases Multiset.mem_singleton.mp m; exact h,.inr rfl⟩

lemma tint_w₁ {i k : ι} (h : χ i = 1) (g : χ k = 3) : Tint χ (tyW true) (w₁ i k) :=
  tint_and.mpr ⟨⟨(tint_atom (a:=0) (s:=true) h).has,(tint_atom (a:=0) (s:=true) h).thin⟩,tint_atom g⟩
lemma tint_w₂ {i k : ι} (h : χ i = 0) (g : χ k = 2) : Tint χ (tyW false) (w₂ i k) :=
  tint_and.mpr ⟨⟨(tint_atom (a:=0) (s:=true) h).has,(tint_atom (a:=0) (s:=true) h).thin⟩,tint_atom g⟩

lemma tint_tee {o n m : ι} {b : Bool} (h : χ o = cond b 5 0) (g : χ n = cond b 1 6)
    (k : χ m = cond b 3 2) : Tint χ (tyU b) (tee o n m) := by
  have a : Tint χ (.tens (fun _ => one (cond b 5 0)) (fun _ => one (cond b 1 6)))
      (andVal (atom 0 false o) (atom 0 false n)) := tint_and.mpr ⟨tint_atom h,tint_atom g⟩
  exact ⟨⟨a.has,(tint_atom (a:=1) (s:=false) k).has⟩,a.thin,(tint_atom (a:=1) (s:=false) k).thin⟩

lemma tint_wit (β : Bool → Bool) (e : Bool) : Tint (dye W β) (tyW e) (subV (copy false) (wit W e)) := by
  obtain ⟨-,-,-,hi,hj,hk,hl,-,-⟩ := dyes W β false
  cases e
  · change Tint _ _ (subV _ (w₂ W.j W.l))
    rw [sub_w₂ (i':=(W.j,false)) (k':=(W.l,false)) rfl rfl]
    exact tint_w₂ hj hl
  · change Tint _ _ (subV _ (w₁ W.i W.k))
    rw [sub_w₁ (i':=(W.i,false)) (k':=(W.k,false)) rfl rfl]
    exact tint_w₁ hi hk

lemma tint_copy (β : Bool → Bool) (b : Bool) :
    Tint (dye W β) (tyU (β b)) (subV (copy b) (tee W.o W.n W.m)) := by
  obtain ⟨ho,hn,hm,-⟩ := dyes W β b
  rw [sub_tee (f:=copy b) (o':=(W.o,b)) (n':=(W.n,b)) (m':=(W.m,b)) rfl rfl rfl]
  exact tint_tee ho hn hm

/-- Two witnesses are split by a contraction in one of two ways. -/
lemma split_two {α : Type} {a b : α} {s t : Expansion α} (h : Expansion.plus s t = .plus (.one a) (.one b)) :
    ∃ e : Bool, s = .one (cond e a b) ∧ t = .one (cond e b a) := by
  have h : s.terms + t.terms = {a} + {b} := congrArg Expansion.terms h
  have c := congrArg Multiset.card h
  have p := Multiset.card_pos.mpr s.nonempty
  have q := Multiset.card_pos.mpr t.nonempty
  rw [Multiset.card_add,Multiset.card_add,Multiset.card_singleton,Multiset.card_singleton] at c
  obtain ⟨x,hx⟩ := Multiset.card_eq_one.mp (show s.terms.card = 1 by omega)
  obtain ⟨y,hy⟩ := Multiset.card_eq_one.mp (show t.terms.card = 1 by omega)
  have es : s = .one x := by cases s; cases hx; rfl
  have et : t = .one y := by cases t; cases hy; rfl
  subst es et
  have h : ({x} + {y} : Multiset α) = {a} + {b} := h
  have m : x ∈ ({a} + {b} : Multiset α) := h ▸ Multiset.mem_add.mpr (.inl (Multiset.mem_singleton_self x))
  rcases Multiset.mem_add.mp m with m|m <;> cases Multiset.mem_singleton.mp m
  · exact ⟨true,rfl,congrArg _ (Multiset.singleton_inj.mp (add_left_cancel h))⟩
  · rw [add_comm ({a} : Multiset α)] at h
    exact ⟨false,rfl,congrArg _ (Multiset.singleton_inj.mp (add_left_cancel h))⟩

lemma sub_leaf {κ : Type} {f : Token ι → Expansion κ} {a : ℕ} {s : Bool} {q : ι} {x : κ}
    (m : x ∈ Expansion.terms (sub f (lit a s) (atom a s q).2)) : x ∈ (f (q,s)).terms := by
  rwa [show sub f (lit a s) (atom a s q).2 = f (q,s) from join_one _ _] at m

/-- The roots before the contraction. -/
def Rooted (r : Rows) : Prop := .hit (dee W.o W.n W.m W.z) ∈ r ∧ ∀ x ∈ r,
  x = .hit (dee W.o W.n W.m W.z) ∨ x = .hit (twin W.l W.k) ∨
  ∃ L : Expansion ℕ, x = .hit ⟨lit 0 false,L⟩ ∧ ∀ q ∈ L.terms, q = W.i ∨ q = W.j ∨ q = W.y ∨ q = W.z

lemma twice_fst {S : Set ℕ} {u : Token ℕ} {x : ℕ × Bool} (h : x ∈ (twice S u).terms) : x.1 = u.1 := by
  unfold twice at h
  split_ifs at h
  · rcases Multiset.mem_add.mp h with h|h <;> cases Multiset.mem_singleton.mp h <;> rfl
  · cases Multiset.mem_singleton.mp h; rfl

lemma root_dup (β : Bool → Bool) {S : Set ℕ} {r : Rows} (h : Rooted W r) (hk : W.k ∉ S) (hl : W.l ∉ S)
    (hD : Within S (Perm.Val.toks (dee W.o W.n W.m W.z))) :
    ∀ x ∈ r.map (cell (some ∘ dupV S)), RootOK (dye W β) x := by
  intro x' m
  obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
  rcases h.2 x mx with rfl|rfl|⟨L,rfl,hL⟩
  · refine .inr (.inr ⟨rfl,.of_hit of_tyD fun w m => ?_⟩)
    have hD : Within S (supp PP (both (atom 0 true W.o) (atom 0 true W.n)).2 +
        supp QP (andVal (atom 1 true W.m) (atom 0 true W.z)).2) := by
      have := hD; rwa [dee,toks_and] at this
    have e : (dupV S (dee W.o W.n W.m W.z)).2 = Expansion.plus
        (.one (sub (copy false) PP (both (atom 0 true W.o) (atom 0 true W.n)).2,
          sub (copy false) QP (andVal (atom 1 true W.m) (atom 0 true W.z)).2))
        (.one (sub (copy true) PP (both (atom 0 true W.o) (atom 0 true W.n)).2,
          sub (copy true) QP (andVal (atom 1 true W.m) (atom 0 true W.z)).2)) :=
      (join_one _ _).trans (ite_eq_left hD)
    have m : w ∈ Expansion.terms (dupV S (dee W.o W.n W.m W.z)).2 := m
    rw [e] at m
    obtain ⟨b,rfl⟩ : ∃ b, w = (sub (copy b) PP (both (atom 0 true W.o) (atom 0 true W.n)).2,
        sub (copy b) QP (andVal (atom 1 true W.m) (atom 0 true W.z)).2) := by
      rcases Multiset.mem_add.mp m with m|m
      · exact ⟨false,Multiset.mem_singleton.mp m⟩
      · exact ⟨true,Multiset.mem_singleton.mp m⟩
    obtain ⟨ho,hn,hm,-,-,-,-,-,hz⟩ := dyes W β b
    have at_ {a q c : ℕ} (h : dye W β (q,b) = c) :
        Has (dye W β) (lit a true) (one c) (sub (copy b) (lit a true) (atom a true q).2) := by
      intro x m
      cases Multiset.mem_singleton.mp (sub_leaf m)
      exact h
    refine ⟨β b,⟨at_ (a:=0) ho,at_ (a:=0) hn⟩,fun v m => ?_⟩
    have m : v ∈ ({(sub (copy b) (lit 1 true) (atom 1 true W.m).2,
      sub (copy b) (lit 0 true) (atom 0 true W.z).2)} : Multiset _) := m
    cases Multiset.mem_singleton.mp m
    exact ⟨true,at_ (a:=1) hm,at_ (a:=0) hz⟩
  · obtain ⟨-,-,-,-,-,ck,cl,-⟩ := dyes W β false
    have e : dupV S (twin W.l W.k) = twin (W.l,false) (W.k,false) := by
      refine congrArg (Sigma.mk (conj (lit 1 false) (lit 1 false))) ?_
      have n : ¬ Within S (supp (lit 1 false) (atom 1 false W.l).2 + supp (lit 1 false) (atom 1 false W.k).2) :=
        fun h => hl (h (W.l,false) (Multiset.mem_add.mpr (.inl (in_lit.mpr ⟨_,Multiset.mem_singleton_self _,rfl⟩))))
      have q {i : ℕ} (h : i ∉ S) : dup S (lit 1 false) (atom 1 false i).2 = (atom 1 false (i,false)).2 := by
        refine (join_one _ _).trans ?_
        rw [twice,ite_eq_right h]; rfl
      refine (join_one _ _).trans ((ite_eq_right n).trans ?_)
      exact congrArg _ (Prod.ext (q hl) (q hk))
    refine .inr (.inl ?_)
    rw [show cell (some ∘ dupV S) (.hit (twin W.l W.k)) = .hit (dupV S (twin W.l W.k)) from rfl,e]
    have t : Tint (dye W β) tyT (twin (W.l,false) (W.k,false)) := tint_and.mpr ⟨tint_atom cl,tint_atom ck⟩
    refine ⟨rfl,.of_hit (fun _ => ⟨trivial,trivial⟩) t.has,fun v g => ?_⟩
    cases g
    exact ⟨t.thin,slim_and.mpr ⟨slim_atom _ _ _,slim_atom _ _ _⟩⟩
  · refine .inl ⟨rfl,.of_hit trivial fun x m => ?_⟩
    obtain ⟨q,n,m⟩ := Multiset.mem_bind.mp m
    have e : x.1 = q := twice_fst m
    obtain ⟨x,b⟩ := x
    obtain rfl : x = q := e
    obtain ⟨-,-,-,hi,hj,-,-,hy,hz⟩ := dyes W β b
    rcases hL x n with rfl|rfl|rfl|rfl
    · rw [hi]; simp
    · rw [hj]; simp
    · rw [hy]; simp
    · rw [hz]; simp

lemma spare_ok (β : Bool → Bool) {S : Set ℕ} {d : Cut ℕ} {e : Cut (ℕ × Bool)} (h : Spare W.y W.z d)
    (k : e ∈ d.dup S) : CutOK (dye W β) e := by
  have go (f : Token ℕ → Expansion (ℕ × Bool)) (hf : ∀ u, ∀ x ∈ (f u).terms, x.1 = u.1) (a : ℕ) (s : Bool)
      {q : ℕ} (hq : ∀ b, dye W β (q,b) = 4) : Tint (dye W β) (one 4) (subV f (atom a s q)) := by
    have c : ∀ x ∈ Expansion.terms (subV f (atom a s q)).2, dye W β x = 4 := by
      intro x m
      have m := sub_leaf m
      obtain ⟨x,b⟩ := x
      obtain rfl : x = q := hf _ _ m
      exact hq b
    exact ⟨c,.inl fun x m => by rw [c x m]; decide⟩
  have hy (b) := (dyes W β b).2.2.2.2.2.2.2.1
  have hz (b) := (dyes W β b).2.2.2.2.2.2.2.2
  have fin (f : Token ℕ → Expansion (ℕ × Bool)) (hf : ∀ u, ∀ x ∈ (f u).terms, x.1 = u.1) :
      CutOK (dye W β) (d.map (subV f)) := by
    rcases h with rfl|rfl
    · exact ⟨_,_,.lit 4,go f hf 0 true hy,go f hf 0 false hz⟩
    · exact ⟨_,_,.lit 4,go f hf 0 false hz,go f hf 0 true hy⟩
  have cp (b : Bool) : ∀ u, ∀ x ∈ (copy b u : Expansion (ℕ × Bool)).terms, x.1 = u.1 := fun u x m => by
    cases Multiset.mem_singleton.mp m; rfl
  unfold Cut.dup at k
  split_ifs at k
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at k
    rcases k with rfl|rfl <;> exact fin _ (cp _)
  · obtain rfl := List.mem_singleton.mp k
    have : d.map (dupV S) = d.map (subV (twice S)) := by rcases h with rfl|rfl <;> rfl
    rw [this]; exact fin _ fun _ _ => twice_fst

/-! ## The runs before the contraction -/

/-- The contracted cut. -/
def Principal (c : Cut ℕ) : Prop := c = ⟨inner W.i W.j W.k W.l,tee W.o W.n W.m⟩ ∨
  c = ⟨tee W.o W.n W.m,inner W.i W.j W.k W.l⟩

/-- The outer conjunction of the cut is gone. -/
def Open (N : State ℕ) : Prop := ∃ c cs, N.cuts.Perm (c :: cs) ∧ Principal W c ∧
  (cs = [] ∨ ∃ d, cs = [d] ∧ Spare W.y W.z d) ∧ Rooted W N.roots

/-- The start. -/
def Closed (N : State ℕ) : Prop := (N.cuts = [⟨cutX W.i W.j W.y W.k W.l,cutY W.o W.n W.m W.z⟩] ∨
    N.cuts = [⟨cutY W.o W.n W.m W.z,cutX W.i W.j W.y W.k W.l⟩]) ∧ Rooted W N.roots

/-- A substitution that keeps the wires of a tree keeps the tree. -/
lemma sub_fix {f : Token ι → Expansion ι} {A : Formula} {t : Tree ι A}
    (h : ∀ u ∈ supp A t, f u = .one u.1) : sub f A t = t := by
  induction A with
  | lit a s =>
    have go (T : Expansion ι) (k : ∀ x ∈ T.terms, f (x,s) = .one x) : join T (fun x => f (x,s)) = T := by
      have e : T.terms.bind (fun x => (f (x,s)).terms) = T.terms := by
        rw [Multiset.bind_congr (g:=fun x => {x}) fun x m => by rw [k x m]; rfl]
        exact (Multiset.bind_singleton _ _).trans (Multiset.map_id' _)
      cases T
      unfold join; congr 1
    exact go t fun x m => h (x,s) (by rw [supp_lit]; exact Multiset.mem_map_of_mem _ m)
  | conj A B i j =>
    have e : (Expansion.terms t).map (fun w => (sub f A w.1,sub f B w.2)) = Expansion.terms t := by
      conv_rhs => rw [← Multiset.map_id (Expansion.terms t)]
      refine Multiset.map_congr rfl fun w m => ?_
      have le : ∀ u ∈ supp A w.1 + supp B w.2, u ∈ supp (conj A B) t := fun u hu => by
        rw [supp_conj]; exact Multiset.mem_bind.mpr ⟨w,m,hu⟩
      exact Prod.ext (i fun u hu => h u (le u (Multiset.mem_add.mpr (.inl hu))))
        (j fun u hu => h u (le u (Multiset.mem_add.mpr (.inr hu))))
    cases t
    change Expansion.map _ _ = _
    unfold Expansion.map; congr 1
  | disj A B i j =>
    cases t with
    | left s => exact congrArg OrTree.left (i fun u m => h u (by rw [supp_left]; exact m))
    | right s => exact congrArg OrTree.right (j fun u m => h u (by rw [supp_right]; exact m))
    | both s t =>
      have a := i (t:=s) fun u m => h u (by rw [supp_both]; exact Multiset.mem_add.mpr (.inl m))
      have b := j (t:=t) fun u m => h u (by rw [supp_both]; exact Multiset.mem_add.mpr (.inr m))
      change OrTree.both (sub f A s) (sub f B t) = _
      rw [a,b]

variable {W}

lemma nodup_facts (W : Wires) : (W.i ≠ W.y ∧ W.j ≠ W.y ∧ W.k ≠ W.y ∧ W.l ≠ W.y) ∧
    W.o ≠ W.y ∧ W.n ≠ W.y ∧ W.m ≠ W.y ∧ W.z ≠ W.y := by
  have nd := W.nd
  have dn : [W.z,W.m,W.n,W.o,W.y,W.l,W.k,W.j,W.i].Nodup := List.nodup_reverse.mpr nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,not_false_eq_true,
    List.nodup_nil,and_true] at nd dn
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_⟩ <;> simp [nd,dn]

lemma put_fix {y : ℕ} {T : Expansion ℕ} {v : Val ℕ} (h : ∀ u ∈ v.toks, u ≠ (y,false)) :
    subV (put y true T) v = v :=
  congrArg (Sigma.mk v.1) (sub_fix fun u m => ite_eq_right (h u m))

lemma closed_step {N M : State ℕ} (h : Closed W N) (s : Step N M) : Closed W M ∨ Open W M := by
  obtain ⟨c,r⟩ := h
  cases s with
  | order p =>
    refine .inl ⟨?_,r⟩
    exact c.imp (fun c => List.perm_singleton.mp (p.symm.trans (.of_eq c)))
      (fun c => List.perm_singleton.mp (p.symm.trans (.of_eq c)))
  | turn =>
    refine .inl ⟨?_,r⟩
    rcases c with c|c <;> obtain ⟨c₀,rfl⟩ := List.cons.inj c <;> obtain ⟨rfl,rfl⟩ := Cut.mk.inj c₀
    · exact .inr rfl
    · exact .inl rfl
  | logical =>
    right
    rcases c with c|c <;> obtain ⟨c₀,rfl⟩ := List.cons.inj c <;> obtain ⟨c₁,c₂⟩ := Cut.mk.inj c₀
    · obtain ⟨rfl,rfl⟩ := andVal_inj c₁
      obtain ⟨rfl,rfl⟩ := both_inj c₂
      exact ⟨_,_,.refl _,.inl rfl,.inr ⟨_,rfl,.inl rfl⟩,r⟩
    · cases congrArg Sigma.fst c₁
  | yank =>
    rcases c with c|c <;> obtain ⟨c₀,rfl⟩ := List.cons.inj c <;>
      cases congrArg Sigma.fst (Cut.mk.inj c₀).1
  | contraction p ct s₁ s₂ =>
    exfalso
    rcases c with c|c <;> obtain ⟨c₀,rfl⟩ := List.cons.inj c <;>
      have c := (Cut.mk.inj c₀).1
    · refine not_contracted p (c:=ct) (s₁:=s₁) (s₂:=s₂) ?_
      have : SlimV True (cutX W.i W.j W.y W.k W.l) → False := fun h => by
        have := (slim_and.mp h).1.2 trivial; cases this
      cases congrArg Sigma.fst c
      cases ct
      have e := congrArg (fun s => (Expansion.terms s).card) (eq_of_heq (Sigma.mk.inj c).2)
      have a := Multiset.card_pos.mpr (Expansion.nonempty (s₁ : Expansion (Tree ℕ _ × Tree ℕ (lit 0 true))))
      have b := Multiset.card_pos.mpr (Expansion.nonempty (s₂ : Expansion (Tree ℕ _ × Tree ℕ (lit 0 true))))
      have e : (Expansion.terms (s₁ : Expansion (Tree ℕ _ × Tree ℕ (lit 0 true))) +
        Expansion.terms (s₂ : Expansion (Tree ℕ _ × Tree ℕ (lit 0 true)))).card = 1 := e
      rw [Multiset.card_add] at e
      omega
    · cases congrArg Sigma.fst c
      cases p
  | weak₁ | weak₂ =>
    rcases c with c|c <;> obtain ⟨c₀,rfl⟩ := List.cons.inj c <;> obtain ⟨c₁,c₂⟩ := Cut.mk.inj c₀
    · first | exact (left_both c₂).elim | exact (right_both c₂).elim
    · cases congrArg Sigma.fst c₁

/-- The contraction colours the state, for any copied subnet. -/
lemma contraction_coloured {C : Formula} (ct : Contractible C) {s₁ s₂ : Tree ℕ C} {t : Val ℕ} {S : Set ℕ}
    {cs : List (Cut ℕ)} {r : Rows} (e₁ : (⟨C,contract ct s₁ s₂⟩ : Val ℕ) = inner W.i W.j W.k W.l)
    (e₂ : t = tee W.o W.n W.m) (w : Within S t.toks) (away : ∀ u ∈ supp C s₁ + supp C s₂, u.1 ∉ S)
    (hz : W.z ∈ S) (hs : cs = [] ∨ ∃ d, cs = [d] ∧ Spare W.y W.z d) (hr : Rooted W r) :
    Coloured (State.sub number ⟨⟨subV (copy false) ⟨C,s₁⟩,subV (copy false) t⟩ ::
      ⟨subV (copy false) ⟨C,s₂⟩,subV (copy true) t⟩ :: cs.flatMap (Cut.dup S),
      r.map (cell (some ∘ dupV S))⟩) := by
  subst e₂
  cases congrArg Sigma.fst e₁
  cases ct
  obtain ⟨e,h₁,h₂⟩ := split_two (eq_of_heq (Sigma.mk.inj e₁).2)
  have v₁ : (⟨_,s₁⟩ : Val ℕ) = wit W e := by rw [h₁]; cases e <;> rfl
  have v₂ : (⟨_,s₂⟩ : Val ℕ) = wit W (!e) := by rw [h₂]; cases e <;> rfl
  have t₁ : supp _ s₁ = (wit W e).toks := congrArg Perm.Val.toks v₁
  have t₂ : supp _ s₂ = (wit W (!e)).toks := congrArg Perm.Val.toks v₂
  have hkl : W.k ∉ S ∧ W.l ∉ S := by
    have a₁ : (W.k,true) ∈ (wit W true).toks := by change _ ∈ (w₁ W.i W.k).toks; rw [toks_w₁]; simp
    have a₂ : (W.l,true) ∈ (wit W false).toks := by change _ ∈ (w₂ W.j W.l).toks; rw [toks_w₂]; simp
    have get {b : Bool} {u} (h : u ∈ (wit W b).toks) : u.1 ∉ S := by
      refine away u (Multiset.mem_add.mpr ?_)
      rw [t₁,t₂]
      cases b <;> cases e <;> first | exact .inl h | exact .inr h
    exact ⟨get a₁,get a₂⟩
  have hD : Within S (dee W.o W.n W.m W.z).toks := by
    rw [toks_dee]
    rw [toks_tee] at w
    intro u hu
    simp only [Multiset.mem_add,Multiset.mem_singleton] at hu
    rcases hu with (rfl|rfl)|rfl|rfl
    · exact w (W.o,false) (by simp)
    · exact w (W.n,false) (by simp)
    · exact w (W.m,false) (by simp)
    · exact hz
  let β : Bool → Bool := fun b => cond b (!e) e
  have cuts : ∀ c ∈ (⟨subV (copy false) ⟨_,s₁⟩,subV (copy false) (tee W.o W.n W.m)⟩ ::
      ⟨subV (copy false) ⟨_,s₂⟩,subV (copy true) (tee W.o W.n W.m)⟩ :: cs.flatMap (Cut.dup S) :
      List (Cut (ℕ × Bool))), CutOK (dye W β) c := by
    rw [v₁,v₂]
    refine List.forall_mem_cons.mpr ⟨⟨_,_,match_wu e,tint_wit W β e,tint_copy W β false⟩,
      List.forall_mem_cons.mpr ⟨⟨_,_,match_wu (!e),tint_wit W β (!e),tint_copy W β true⟩,?_⟩⟩
    intro c k
    obtain ⟨d,hd,k'⟩ := List.mem_flatMap.mp k
    rcases hs with rfl|⟨d',rfl,sp⟩
    · cases hd
    obtain rfl := List.mem_singleton.mp hd
    exact spare_ok W β sp k'
  have roots := root_dup W β hr hkl.1 hkl.2 hD
  constructor
  · have sw (b : Bool) : SlimV True (wit W b) := by
      cases b
      · exact slim_and.mpr ⟨slim_atom (b:=True) _ _ _,slim_atom (b:=True) _ _ _⟩
      · exact slim_and.mpr ⟨slim_atom (b:=True) _ _ _,slim_atom (b:=True) _ _ _⟩
    have st : SlimV True (tee W.o W.n W.m) :=
      ⟨slim_and.mpr ⟨slim_atom (b:=True) _ _ _,slim_atom (b:=True) _ _ _⟩,slim_atom (b:=True) _ _ _⟩
    refine settled_sub number_one ⟨?_,?_⟩
    · change ∀ c ∈ (_ :: _ :: _ : List _),_
      rw [v₁,v₂]
      refine List.forall_mem_cons.mpr ⟨⟨slim_sub (copy_one _) (sw e),slim_sub (copy_one _) st⟩,
        List.forall_mem_cons.mpr ⟨⟨slim_sub (copy_one _) (sw (!e)),slim_sub (copy_one _) st⟩,?_⟩⟩
      intro c k
      obtain ⟨d,hd,k'⟩ := List.mem_flatMap.mp k
      rcases hs with rfl|⟨d',rfl,sp⟩
      · cases hd
      obtain rfl := List.mem_singleton.mp hd
      exact spare_dup hz sp k'
    · intro v k
      have k : v ∈ live (r.map (cell (some ∘ dupV S))) := k
      rw [live_cell,List.filterMap_eq_map] at k
      obtain ⟨x,k₁,rfl⟩ := List.mem_map.mp k
      rcases hr.2 _ (live_mem.mp k₁) with q|q|⟨L,q,-⟩ <;> cases q
      · exact slim_dup (slim_dee _ _ _ _) hD
      · exact slim_low (A:=conj (lit 1 false) (lit 1 false)) ⟨rfl,rfl⟩ _
      · exact slim_low (A:=lit 0 false) rfl _
  · obtain ⟨g,hg⟩ := fresh_inj.hasLeftInverse
    have hf : ∀ u : Token (ℕ × Bool), ∀ q ∈ (number u).terms, (dye W β ∘ g) q = dye W β u.1 := by
      intro u q m
      cases Multiset.mem_singleton.mp m
      exact congrArg _ (hg _)
    refine ⟨dye W β ∘ g,?_,?_⟩
    · intro c m
      obtain ⟨d,md,rfl⟩ := List.mem_map.mp m
      obtain ⟨τ,σ,a,p,q⟩ := cuts d md
      exact ⟨τ,σ,a,p.sub hf fun _ _ => rfl,q.sub hf fun _ _ => rfl⟩
    · intro x m
      obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
      exact (roots y my).sub hf (fun _ _ => rfl) number_one

lemma open_step {N M : State ℕ} (h : Open W N) (s : Step N M) : Open W M ∨ Coloured M := by
  obtain ⟨c,cs,p,hc,hs,hr⟩ := h
  cases s with
  | order q => exact .inl ⟨c,cs,q.symm.trans p,hc,hs,hr⟩
  | turn =>
    left
    rcases heads p hs with ⟨rfl,rfl⟩|⟨k,rfl⟩
    · refine ⟨_,_,.refl _,?_,hs,hr⟩
      rcases hc with e|e <;> obtain ⟨rfl,rfl⟩ := Cut.mk.inj e
      · exact .inr rfl
      · exact .inl rfl
    · exact ⟨_,_,.swap ..,hc,.inr ⟨_,rfl,spare_turn k⟩,hr⟩
  | logical =>
    exfalso
    rcases heads p hs with ⟨rfl,rfl⟩|⟨k|k,rfl⟩
    · rcases hc with e|e <;> obtain ⟨e₁,e₂⟩ := Cut.mk.inj e
      · obtain ⟨A,a⟩ := id ‹Val ℕ›
        have := congrArg (fun v : Val ℕ => girth (.hit v)) e₁
        cases this
      · cases congrArg Sigma.fst e₁
    · cases congrArg Sigma.fst (Cut.mk.inj k).1
    · cases congrArg Sigma.fst (Cut.mk.inj k).1
  | @yank a x T cs' r =>
    left
    rcases heads p hs with ⟨rfl,rfl⟩|⟨k|k,rfl⟩
    · rcases hc with e|e <;> cases congrArg Sigma.fst (Cut.mk.inj e).1
    · obtain ⟨e₁,e₂⟩ := Cut.mk.inj k
      cases congrArg Sigma.fst e₁
      have ex : (Expansion.one x : Expansion ℕ) = Expansion.one W.y := eq_of_heq (Sigma.mk.inj e₁).2
      obtain rfl : x = W.y := Multiset.singleton_inj.mp (congrArg Expansion.terms ex)
      have eT : (T : Expansion ℕ) = Expansion.one W.z := eq_of_heq (Sigma.mk.inj e₂).2
      obtain ⟨⟨hi,hj,hk,hl⟩,ho,hn,hm,hz⟩ := nodup_facts W
      have f₁ : subV (put W.y true T) (inner W.i W.j W.k W.l) = inner W.i W.j W.k W.l :=
        put_fix fun u m => by rw [toks_inner] at m; rintro rfl; simp at m
      have f₂ : subV (put W.y true T) (tee W.o W.n W.m) = tee W.o W.n W.m :=
        put_fix fun u m => by
          rw [toks_tee] at m; rintro rfl
          simp only [Multiset.mem_add,Multiset.mem_singleton,Prod.mk.injEq,and_true] at m
          rcases m with (m|m)|m
          · exact ho m.symm
          · exact hn m.symm
          · exact hm m.symm
      have f₃ : subV (put W.y true T) (twin W.l W.k) = twin W.l W.k :=
        put_fix fun u m => by
          rw [toks_twin] at m; rintro rfl
          simp only [Multiset.mem_add,Multiset.mem_singleton,Prod.mk.injEq,and_true] at m
          rcases m with m|m
          · exact hl m.symm
          · exact hk m.symm
      have f₄ : subV (put W.y true T) (dee W.o W.n W.m W.z) = dee W.o W.n W.m W.z := dee_sub
      refine ⟨_,[],.refl _,?_,.inl rfl,List.mem_map.mpr ⟨_,hr.1,congrArg Cell.hit f₄⟩,?_⟩
      · rcases hc with rfl|rfl
        · exact .inl (congrArg₂ Cut.mk f₁ f₂)
        · exact .inr (congrArg₂ Cut.mk f₂ f₁)
      · intro x' m
        obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
        rcases hr.2 v mv with rfl|rfl|⟨L,rfl,hL⟩
        · exact .inl (congrArg Cell.hit f₄)
        · exact .inr (.inl (congrArg Cell.hit f₃))
        · refine .inr (.inr ⟨_,rfl,fun q m => ?_⟩)
          obtain ⟨q',n,m⟩ := Multiset.mem_bind.mp m
          rcases put_cases m with ⟨-,m⟩|rfl
          · have m : q ∈ Expansion.terms (T : Expansion ℕ) := m
            rw [eT] at m
            exact .inr (.inr (.inr (Multiset.mem_singleton.mp m)))
          · exact hL _ n
    · cases congrArg Sigma.fst (Cut.mk.inj k).1
  | @contraction C pos ct s₁ s₂ t S cs' r w away V =>
    right
    rcases heads p hs with ⟨rfl,rfl⟩|⟨k|k,rfl⟩
    · rcases hc with e|e
      swap
      · cases congrArg Sigma.fst (Cut.mk.inj e).1
        cases pos
      obtain ⟨e₁,e₂⟩ := Cut.mk.inj e
      refine contraction_coloured ct e₁ e₂ w away ?_ hs hr
      refine forced V (List.mem_cons_of_mem _ (List.mem_append_right _ (live_mem.mpr hr.1)))
        (w (W.o,false) ?_) (w (W.m,false) ?_) <;> rw [e₂,toks_tee] <;> simp
    · obtain ⟨e₁,-⟩ := Cut.mk.inj k
      cases congrArg Sigma.fst e₁
      have e := eq_of_heq (Sigma.mk.inj e₁).2
      exact (not_contracted pos (by rw [e]; exact fun _ => rfl)).elim
    · cases congrArg Sigma.fst (Cut.mk.inj k).1
      cases pos
  | weak₁ | weak₂ =>
    exfalso
    rcases heads p hs with ⟨rfl,rfl⟩|⟨k|k,rfl⟩
    · rcases hc with e|e <;> obtain ⟨e₁,e₂⟩ := Cut.mk.inj e
      · have := congrArg (fun v : Val ℕ => girth (.hit v)) e₁
        cases this
      · cases congrArg Sigma.fst e₁
    · cases congrArg Sigma.fst (Cut.mk.inj k).1
    · cases congrArg Sigma.fst (Cut.mk.inj k).1

/-- A cut-free net that some run from the start reaches has coloured roots. -/
theorem all_coloured {N : State ℕ} {r : Rows} (h : Closed W N) (s : Steps N ⟨[],r⟩) :
    Coloured ⟨[],r⟩ := by
  have key : Closed W ⟨[],r⟩ ∨ Open W ⟨[],r⟩ ∨ Coloured (⟨[],r⟩ : State ℕ) := by
    refine Relation.ReflTransGen.head_induction_on
      (motive:=fun N _ => (Closed W N ∨ Open W N ∨ Coloured N) →
        Closed W ⟨[],r⟩ ∨ Open W ⟨[],r⟩ ∨ Coloured (⟨[],r⟩ : State ℕ))
      s id (fun a _ ih h => ih ?_) (.inl h)
    rcases h with h|h|h
    · exact (closed_step h a).imp id .inl
    · exact .inr (open_step h a)
    · exact .inr (.inr (coloured_step h a))
  rcases key with ⟨h|h,-⟩|⟨c,cs,p,-⟩|h
  · cases h
  · cases h
  · exact absurd p.length_eq (by simp)
  · exact h

end PWS.LKStar.McKinley.Tinted
