import ProofsWithoutSyntax.LKStarMcKinleyEmpire

/-!
# Regions and positive widths under the reductions

A region is a subnet inside which one works. Every reduction inside a region gives a
region of the new net. Cuts outside stay outside and are not copied. The positive width
of a cut is the number of witnesses of its positive tree.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.McKinley

open PWS.LKStar.Formula PWS.LKStar.Image PWS.LKStar.Graph
open Perm (Val andVal)

variable {ι κ : Type} {l : List (Val ι)} {m : List (Val κ)} {R S : Set ι} {R' : Set κ}

/-! ## Regions -/

/-- Transport of a subnet along a map of wire ends that need only be defined outside. -/
lemma transfer (V : Subnet R l) (F : Arm ι → Arm κ) (π : Token κ → Token ι)
    (fl : ∀ u, π (Ports.flip u) = Ports.flip (π u)) (hR : ∀ u : Token κ, u.1 ∈ R' ↔ (π u).1 ∈ R)
    (T : ∀ Q, Tens m Q → ¬ Within R' (Q.1 + Q.2) → ∃ P, Tens l P ∧ ¬ Within R (P.1 + P.2) ∧ Q = F P ∧
      (∀ u ∈ Q.1, ∃ v ∈ P.1, v = π u ∨ u.1 ∈ R' ∧ v.1 ∈ R) ∧
      ∀ u ∈ Q.2, ∃ v ∈ P.2, v = π u ∨ u.1 ∈ R' ∧ v.1 ∈ R) : Subnet R' m := by
  have ex (e : Item (Arm κ) (Token κ)) : ∃ f : Item (Arm ι) (Token ι),
      Side m e.at_ e.a e.b → ¬ Within R' (e.at_.1 + e.at_.2) →
      Side l f.at_ f.a f.b ∧ ¬ Within R (f.at_.1 + f.at_.2) ∧ e.at_ = F f.at_ ∧
      (f.a = π e.a ∨ e.a.1 ∈ R' ∧ f.a.1 ∈ R) ∧ (f.b = π e.b ∨ e.b.1 ∈ R' ∧ f.b.1 ∈ R) := by
    by_cases h : Side m e.at_ e.a e.b ∧ ¬ Within R' (e.at_.1 + e.at_.2)
    · obtain ⟨s,n⟩ := h
      obtain ⟨P,t,o,q,a,b⟩ := T _ s.1 n
      rcases s.2 with ⟨h,k⟩|⟨h,k⟩
      · obtain ⟨x,hx,x'⟩ := a _ h
        obtain ⟨y,hy,y'⟩ := b _ k
        exact ⟨⟨P,x,y⟩,fun _ _ => ⟨⟨t,.inl ⟨hx,hy⟩⟩,o,q,x',y'⟩⟩
      · obtain ⟨x,hx,x'⟩ := b _ h
        obtain ⟨y,hy,y'⟩ := a _ k
        exact ⟨⟨P,x,y⟩,fun _ _ => ⟨⟨t,.inr ⟨hx,hy⟩⟩,o,q,x',y'⟩⟩
    · exact ⟨⟨(0,0),π e.a,π e.b⟩,fun a b => (h ⟨a,b⟩).elim⟩
  choose θ hθ using ex
  rintro r g ch o ⟨e,he,ie⟩ ⟨f,hf,jf⟩
  have key (e) (m' : e ∈ r) := hθ e (g.1 e m') (o e m')
  refine V (r.map θ) ⟨?_,?_⟩ ?_ ?_ ⟨θ e,by rw [List.head?_map,he]; rfl,?_⟩
    ⟨θ f,by rw [List.getLast?_map,hf]; rfl,?_⟩
  · intro x hx
    obtain ⟨e,m',rfl⟩ := List.mem_map.mp hx
    exact (key e m').1
  · rw [List.map_map]
    refine List.Nodup.map_on (fun e m' f n q => ?_) (List.Nodup.of_map _ g.2)
    refine List.inj_on_of_nodup_map g.2 m' n ?_
    rw [(key e m').2.2.1,(key f n).2.2.1]
    exact congrArg F q
  · clear he hf ie jf
    have : ∀ r : List (Item (Arm κ) (Token κ)), (∀ e ∈ r, Side m e.at_ e.a e.b) →
        (∀ e ∈ r, ¬ Within R' (e.at_.1 + e.at_.2)) →
        List.IsChain (fun e f => Next (Ports.flip (α:=κ)) e f ∧ ¬ e.b.1 ∈ R') r →
        List.IsChain (fun e f => Next (Ports.flip (α:=ι)) e f ∧ ¬ e.b.1 ∈ R) (r.map θ) := by
      intro r
      induction r with
      | nil => intros; exact List.isChain_nil
      | cons e r ih =>
        intro a b c
        cases r with
        | nil => exact List.isChain_singleton _
        | cons f r =>
          obtain ⟨⟨n,ne⟩,c⟩ := List.isChain_cons_cons.mp c
          refine List.isChain_cons_cons.mpr ⟨?_,ih (fun e m => a e (List.mem_cons_of_mem _ m))
            (fun e m => b e (List.mem_cons_of_mem _ m)) c⟩
          have x := (hθ e (a e (by simp)) (b e (by simp))).2.2.2.2.resolve_right fun h => ne h.1
          have n' : Ports.flip e.b = f.a := n
          have y := (hθ f (a f (by simp)) (b f (by simp))).2.2.2.1.resolve_right fun h => ne (by
            have := h.1; rw [← n'] at this; exact this)
          refine ⟨?_,?_⟩
          · change Ports.flip (θ e).b = (θ f).a
            rw [x,y,← n',fl]
          · rw [x,← hR]; exact ne
    exact this r g.1 o ch
  · intro x hx
    obtain ⟨e,m',rfl⟩ := List.mem_map.mp hx
    exact (key e m').2.1
  · rcases (key e (List.mem_of_head? he)).2.2.2.1 with h|h
    · rw [h,← hR]; exact ie
    · exact h.2
  · rcases (key f (List.mem_of_getLast? hf)).2.2.2.2 with h|h
    · rw [h,← hR]; exact jf
    · exact h.2

/-- A tensor that meets a region on both sides lies inside. -/
lemma Subnet.both (V : Subnet R l) {P : Arm ι} (t : Tens l P) {u v : Token ι} (hu : u ∈ P.1)
    (hv : v ∈ P.2) (iu : u.1 ∈ R) (iv : v.1 ∈ R) : Within R (P.1 + P.2) := by
  by_contra no
  refine V [⟨P,u,v⟩] ⟨?_,by simp⟩ (List.isChain_singleton _) ?_ ⟨_,rfl,iu⟩ ⟨_,rfl,iv⟩
  · intro e m
    obtain rfl := List.mem_singleton.mp m
    exact ⟨t,.inl ⟨hu,hv⟩⟩
  · intro e m
    obtain rfl := List.mem_singleton.mp m
    exact no

/-! ## Signs, ranks and widths -/

/-- The type of a positive term. -/
def isPos : Formula → Bool
  | .lit _ s => s
  | .conj _ _ => true
  | .disj _ _ => false

lemma isPos_dual (A : Formula) : isPos A.dual = !isPos A := by cases A <;> rfl

lemma positive_iff (A : Formula) : isPos A = true ↔ Positive A := by
  constructor
  · intro h
    cases A with
    | lit a s => cases s <;> [cases h; exact .atom]
    | conj => exact .tensor
    | disj => cases h
  · rintro (_|_) <;> rfl

lemma rank_dual (A : Formula) : rank A.dual = rank A := by
  induction A with
  | lit => rfl
  | conj A B ih ik => simp only [Formula.dual,rank,ih,ik]
  | disj A B ih ik => simp only [Formula.dual,rank,ih,ik]

/-- The number of witnesses at the root. -/
def width : Val ι → ℕ
  | ⟨.lit _ _,t⟩ => (Expansion.terms t).card
  | ⟨.conj _ _,t⟩ => (Expansion.terms t).card
  | ⟨.disj _ _,_⟩ => 1

lemma width_pos (v : Val ι) : 0 < width v := by
  obtain ⟨A,t⟩ := v
  cases A with
  | lit => exact Multiset.card_pos.mpr (Expansion.nonempty t)
  | conj => exact Multiset.card_pos.mpr (Expansion.nonempty t)
  | disj => exact Nat.one_pos

lemma card_bind_one {α β : Type} (s : Multiset α) (f : α → Multiset β) (h : ∀ a ∈ s, (f a).card = 1) :
    (s.bind f).card = s.card := by
  have e : s.map (Multiset.card ∘ f) = s.map fun _ => 1 := Multiset.map_congr rfl h
  rw [Multiset.card_bind,e]
  simp

lemma width_sub {f : Token ι → Expansion κ} (v : Val ι)
    (h : ∀ a s, v.1 = .lit a s → ∀ x, (f (x,s)).terms.card = 1) : width (subV f v) = width v := by
  obtain ⟨A,t⟩ := v
  cases A with
  | lit a s => exact card_bind_one _ _ fun x _ => h a s rfl x
  | conj => exact Multiset.card_map _ _
  | disj => rfl

lemma width_dup (v : Val ι) (h : ∀ u ∈ v.toks, u.1 ∉ S) : width (dupV S v) = width v := by
  obtain ⟨A,t⟩ := v
  change ∀ u ∈ supp A t, _ at h
  cases A with
  | lit a s =>
    refine card_bind_one _ _ fun x m => ?_
    have : x ∉ S := h (x,s) (by rw [supp_lit]; exact Multiset.mem_map_of_mem _ m)
    exact congrArg (fun e => (Expansion.terms e).card) (ite_eq_right (c:=((x,s) : Token ι).1 ∈ S) this)
  | conj A B =>
    refine card_bind_one _ _ fun w m => ?_
    rw [supp_conj] at h
    obtain ⟨u,hu⟩ := supp_nonempty w.1
    rw [pair,ite_eq_right fun k => h u (Multiset.mem_bind.mpr ⟨w,m,by simp [hu]⟩) (k u (by simp [hu]))]
    rfl
  | disj => rfl

lemma width_prune {v w : Val ι} (h : pruneV S v = some w) : width w ≤ width v := by
  obtain ⟨A,t⟩ := v
  obtain ⟨t',e,rfl⟩ := Option.map_eq_some_iff.mp h
  cases A with
  | lit a s =>
    simp only [prune,some?] at e
    split_ifs at e
    cases e
    exact Multiset.card_le_card (Multiset.filter_le _ _)
  | conj A B =>
    simp only [prune,some?] at e
    split_ifs at e
    cases e
    have le {α β : Type} (f : α → Option β) (s : Multiset α) : (s.filterMap f).card ≤ s.card := by
      induction s using Quotient.inductionOn with
      | _ l => exact List.length_filterMap_le _ _
    exact le _ _
  | disj => exact le_rfl

/-! ## The two sides of a cut -/

namespace Cut

variable (c : Cut ι)

def pos : Val ι := if isPos c.left.1 then c.left else c.right
def neg : Val ι := if isPos c.left.1 then c.right else c.left
def rank : ℕ := Image.rank c.left.1
def turn : Cut ι := ⟨c.right,c.left⟩

/-- Two times the positive width minus one, for a cut of rank r. -/
def load (r : ℕ) : ℕ := if c.rank = r then 2 * width c.pos - 1 else 0

variable {c}

lemma Fits.isPos_right (h : c.Fits) : isPos c.right.1 = !isPos c.left.1 := by rw [h,isPos_dual]
lemma Fits.turn (h : c.Fits) : c.turn.Fits := fits_dual h
lemma Fits.rank_turn (h : c.Fits) : c.turn.rank = c.rank := by
  change Image.rank c.right.1 = Image.rank c.left.1
  rw [h,rank_dual]

lemma Fits.pos_turn (h : c.Fits) : c.turn.pos = c.pos := by
  have := h.isPos_right
  unfold pos
  change (if isPos c.right.1 then c.right else c.left) = _
  rw [this]
  cases isPos c.left.1 <;> rfl

lemma Fits.isPos (h : c.Fits) : isPos c.pos.1 = true := by
  have := h.isPos_right
  unfold pos
  split_ifs with k
  · exact k
  · rw [this]; simpa using k

lemma sides_toks : c.pos.toks + c.neg.toks = c.val.toks := by
  unfold pos neg
  rw [Cut.val,toks_and]
  split_ifs
  · rfl
  · exact add_comm _ _

lemma pos_map {f : Val ι → Val κ} (h : ∀ v, (f v).1 = v.1) : (c.map f).pos = f c.pos := by
  unfold pos
  change (if McKinley.isPos (f c.left).1 then _ else _) = _
  rw [h]
  split_ifs <;> rfl

lemma rank_map {f : Val ι → Val κ} (h : ∀ v, (f v).1 = v.1) : (c.map f).rank = c.rank :=
  congrArg Image.rank (h _)

lemma prune_eq {d : Cut ι} (h : c.prune S = some d) :
    pruneV S c.left = some d.left ∧ pruneV S c.right = some d.right := by
  obtain ⟨a,p,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b,q,rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨p,q⟩

lemma pos_prune {d : Cut ι} (h : c.prune S = some d) : pruneV S c.pos = some d.pos := by
  obtain ⟨p,q⟩ := prune_eq h
  unfold pos
  rw [pruneV_type _ _ p]
  split_ifs
  · exact p
  · exact q

end Cut

/-! ## Counting cuts in a region -/

/-- The number of cuts outside a region. -/
def outer (R : Set ι) (cs : List (Cut ι)) : ℕ :=
  (cs.map fun c => if Within R c.val.toks then 0 else 1).sum

/-- The measure of the cuts of rank r inside a region. -/
def value (R : Set ι) (r : ℕ) (cs : List (Cut ι)) : ℕ :=
  (cs.map fun c => if Within R c.val.toks then c.load r else 0).sum

lemma outer_le (cs : List (Cut ι)) : outer R cs ≤ cs.length := by
  induction cs with
  | nil => exact le_rfl
  | cons c cs ih =>
    simp only [outer,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    split_ifs <;> omega

lemma outer_perm {cs ds : List (Cut ι)} (h : cs.Perm ds) : outer R cs = outer R ds := (h.map _).sum_eq
lemma value_perm {r} {cs ds : List (Cut ι)} (h : cs.Perm ds) : value R r cs = value R r ds :=
  (h.map _).sum_eq

/-- What a reduction does to the cuts that it does not reduce. -/
structure Fair (R : Set ι) (R' : Set κ) (r : ℕ) (g : Cut ι → List (Cut κ)) (d : Cut ι) : Prop where
  within : ∀ e ∈ g d, Within R' e.val.toks ↔ Within R d.val.toks
  rank : ∀ e ∈ g d, e.rank = d.rank
  one : ¬ Within R d.val.toks ∨ d.rank = r → (g d).length ≤ 1
  width : Within R d.val.toks → d.rank = r → ∀ e ∈ g d, width e.pos ≤ width d.pos

variable {r : ℕ} {g : Cut ι → List (Cut κ)} {cs : List (Cut ι)}

lemma fair_outer_one {d : Cut ι} (h : Fair R R' r g d) : outer R' (g d) ≤ outer R [d] := by
  by_cases w : Within R d.val.toks
  · have : outer R' (g d) = 0 := by
      refine List.sum_eq_zero fun x m => ?_
      obtain ⟨e,m₁,rfl⟩ := List.mem_map.mp m
      exact ite_eq_left ((h.within e m₁).mpr w)
    rw [this]; exact Nat.zero_le _
  · refine (outer_le _).trans ((h.one (.inl w)).trans ?_)
    simp [outer,w]

lemma fair_value_one {d : Cut ι} (h : Fair R R' r g d) : value R' r (g d) ≤ value R r [d] := by
  by_cases w : Within R d.val.toks ∧ d.rank = r
  · obtain ⟨w,k⟩ := w
    have l := h.one (.inr k)
    rcases e : g d with _|⟨x,_|⟨y,z⟩⟩
    · exact Nat.zero_le _
    · have m : x ∈ g d := by rw [e]; simp
      have a := h.width w k x m
      have b := h.rank x m
      have c := (h.within x m).mpr w
      simp only [value,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        ite_eq_left c,ite_eq_left w,Cut.load,b,ite_eq_left k]
      omega
    · rw [e] at l; simp at l
  · have : value R' r (g d) = 0 := by
      refine List.sum_eq_zero fun x m => ?_
      obtain ⟨e,m₁,rfl⟩ := List.mem_map.mp m
      change (if _ then _ else _) = _
      split_ifs with a
      · refine ite_eq_right fun k => w ⟨(h.within e m₁).mp a,?_⟩
        rw [← h.rank e m₁]; exact k
      · rfl
    rw [this]; exact Nat.zero_le _

lemma fair_outer (h : ∀ d ∈ cs, Fair R R' r g d) : outer R' (cs.flatMap g) ≤ outer R cs := by
  induction cs with
  | nil => exact le_rfl
  | cons d cs ih =>
    have a := fair_outer_one (h d (by simp))
    have b := ih fun d m => h d (by simp [m])
    simp only [outer,List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,
      List.map_nil,List.sum_nil] at a b ⊢
    omega

lemma fair_value (h : ∀ d ∈ cs, Fair R R' r g d) : value R' r (cs.flatMap g) ≤ value R r cs := by
  induction cs with
  | nil => exact le_rfl
  | cons d cs ih =>
    have a := fair_value_one (h d (by simp))
    have b := ih fun d m => h d (by simp [m])
    simp only [value,List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,
      List.map_nil,List.sum_nil] at a b ⊢
    omega

end PWS.LKStar.McKinley
