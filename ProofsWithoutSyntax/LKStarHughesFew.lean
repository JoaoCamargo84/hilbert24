import ProofsWithoutSyntax.LKStarHughesFull
import ProofsWithoutSyntax.LKStarHughesThread
import ProofsWithoutSyntax.LKStarHughesDelay

/-!
# Results with few links

A cut of two Mix-free proofs without default rules leaves a proof that uses every leaf
and has one link more than conjunctions. In a small context this determines the proof.
The cut formula may have several copies here.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula Graph Compound
open Image hiding hit blanks
open Perm (Addr ASeq Val)
open Compound.Cell
open Atomic (StrongAt)

variable {Γ Δ Ω : ASeq} {X : Annals Γ} {Y : Annals Δ} {Z : Annals Ω} {i j z : Addr}
  {A B : Formula} {s b : Bool} {p : Path} {a : Atom ℕ} {zs ws : List Addr} {l m : Rows}
  {x y : Slot}

/-! ## Trees and leaves -/

/-- No disjunction occurs. -/
def Bare : Formula → Prop
  | .lit _ _ => True
  | .conj A B => Bare A ∧ Bare B
  | .disj _ _ => False

/-- No disjunction lies below a conjunction. -/
def Layered : Formula → Prop
  | .lit _ _ => True
  | .conj A B => Bare A ∧ Bare B
  | .disj A B => Layered A ∧ Layered B

lemma bare_full : ∀ {A : Formula}, Bare A → ∀ t : Tree ℕ A, FullTree A t
  | .lit _ _, _, _ => trivial
  | .conj _ _, h, _ => fun w _ => ⟨bare_full h.1 w.1,bare_full h.2 w.2⟩

/-- A tree that uses every leaf of a layered formula has no default rule. -/
lemma layered_full (h : Layered A) (t : Tree ℕ A)
    (k : ∀ {p a}, Spot A p a → ∃ u, (u,p) ∈ (extract A t).vertices) : FullTree A t := by
  induction A with
  | lit => trivial
  | conj A B => exact fun w _ => ⟨bare_full h.1 w.1,bare_full h.2 w.2⟩
  | disj A B i j =>
    cases t with
    | left t =>
      obtain ⟨p,a,r⟩ := spot_exists B
      obtain ⟨u,m⟩ := k (p:=true :: p) (a:=a) r
      exact (Multiset.notMem_zero _ (fork_high.mp m)).elim
    | right t =>
      obtain ⟨p,a,r⟩ := spot_exists A
      obtain ⟨u,m⟩ := k (p:=false :: p) (a:=a) r
      exact (Multiset.notMem_zero _ (fork_low.mp m)).elim
    | both t u =>
      refine ⟨i h.1 t fun {p a} r => ?_,j h.2 u fun {p a} r => ?_⟩
      · obtain ⟨v,m⟩ := k (p:=false :: p) (a:=a) r
        exact ⟨v,fork_low.mp m⟩
      · obtain ⟨v,m⟩ := k (p:=true :: p) (a:=a) r
        exact ⟨v,fork_high.mp m⟩

/-- Without default rules every leaf is used. -/
lemma full_hits {t : Tree ℕ A} (h : FullTree A t) (r : Spot A p a) :
    ∃ u, (u,p) ∈ (extract A t).vertices := by
  induction A generalizing p with
  | lit x b =>
    cases p with
    | nil =>
      obtain ⟨n,m⟩ := Multiset.exists_mem_of_ne_zero (Expansion.nonempty t)
      exact ⟨(n,b),Multiset.mem_bind.mpr ⟨n,m,Multiset.mem_singleton_self _⟩⟩
    | cons => exact r.elim
  | conj A B i j =>
    obtain ⟨w,m⟩ := Multiset.exists_mem_of_ne_zero (Expansion.nonempty t)
    cases p with
    | nil => exact r.elim
    | cons b p =>
      cases b with
      | false =>
        obtain ⟨u,n⟩ := i (h w m).1 r
        exact ⟨u,Multiset.mem_bind.mpr ⟨w,m,fork_low.mpr n⟩⟩
      | true =>
        obtain ⟨u,n⟩ := j (h w m).2 r
        exact ⟨u,Multiset.mem_bind.mpr ⟨w,m,fork_high.mpr n⟩⟩
  | disj A B i j =>
    cases t with
    | left | right => exact h.elim
    | both t u =>
      cases p with
      | nil => exact r.elim
      | cons b p =>
        cases b with
        | false =>
          obtain ⟨u,n⟩ := i h.1 r
          exact ⟨u,fork_low.mpr n⟩
        | true =>
          obtain ⟨u,n⟩ := j h.2 r
          exact ⟨u,fork_high.mpr n⟩

/-! ## Counting tokens by sign -/

/-- The number of tokens with sign s. -/
def stock (s : Bool) (m : Multiset (Token ℕ)) : ℕ := m.countP fun u => u.2 = s

@[simp] lemma stock_add (m n : Multiset (Token ℕ)) :
    stock s (m + n) = stock s m + stock s n := Multiset.countP_add ..

/-- Every conjunction joins two literals of sign s. -/
def Thin (s : Bool) : Formula → Prop
  | .lit _ _ => True
  | .conj (.lit _ a) (.lit _ b) => a = s ∧ b = s
  | .conj _ _ => False
  | .disj A B => Thin s A ∧ Thin s B

/-- No conjunction occurs. -/
def Free : Formula → Prop
  | .lit _ _ => True
  | .conj _ _ => False
  | .disj A B => Free A ∧ Free B

lemma lit_stock (n : ℕ) (t : Tree ℕ (lit n s)) :
    1 ≤ stock s (extract (lit n s) t).support := by
  obtain ⟨k,m⟩ := Multiset.exists_mem_of_ne_zero (Expansion.nonempty t)
  refine Multiset.countP_pos.mpr ⟨(k,s),mem_support.mpr ⟨[],?_⟩,rfl⟩
  exact Multiset.mem_bind.mpr ⟨k,m,Multiset.mem_singleton_self _⟩

lemma thin_count (h : Thin s A) (t : Tree ℕ A) :
    2 * tensorCount A t ≤ stock s (extract A t).support := by
  induction A with
  | lit => exact Nat.zero_le _
  | conj A B =>
    cases A with
    | conj | disj => exact h.elim
    | lit n a =>
      cases B with
      | conj | disj => exact h.elim
      | lit k b =>
        obtain ⟨rfl,rfl⟩ := h
        have key (M : Multiset (Tree ℕ (lit n b) × Tree ℕ (lit k b))) :
            2 * (M.map fun w => 1 + (tensorCount (lit n b) w.1 + tensorCount (lit k b) w.2)).sum ≤
              stock b (collect M fun w => fork true (extract (lit n b) w.1)
                (extract (lit k b) w.2)).support := by
          induction M using Multiset.induction with
          | empty => exact Nat.zero_le _
          | cons w M ih =>
            rw [Multiset.map_cons,Multiset.sum_cons,collect_cons,support_merge,stock_add,
              support_fork,stock_add]
            have a := lit_stock n w.1
            have c := lit_stock k w.2
            change 2 * (1 + (0 + 0) + _) ≤ _
            omega
        exact key _
  | disj A B i j =>
    cases t with
    | left t =>
      refine (i h.1 t).trans ?_
      change _ ≤ stock s (fork false (extract A t) .empty).support
      rw [support_fork,stock_add]; exact Nat.le_add_right _ _
    | right t =>
      refine (j h.2 t).trans ?_
      change _ ≤ stock s (fork false .empty (extract B t)).support
      rw [support_fork,stock_add]; exact Nat.le_add_left _ _
    | both t u =>
      have a := i h.1 t
      have b := j h.2 u
      change 2 * (tensorCount A t + tensorCount B u) ≤
        stock s (fork false (extract A t) (extract B u)).support
      rw [support_fork,stock_add]; omega

lemma free_count (h : Free A) (t : Tree ℕ A) : tensorCount A t = 0 := by
  induction A with
  | lit => rfl
  | conj => exact h.elim
  | disj A B i j =>
    cases t with
    | left t => exact i h.1 t
    | right t => exact j h.2 t
    | both t u => exact congrArg₂ (· + ·) (i h.1 t) (j h.2 u)

lemma weight_cons : Compound.weight (x :: l) = mass x.val + Compound.weight l := by
  simp [Compound.weight]

lemma thin_rows (h : ∀ x ∈ l, Thin s x.ty) :
    2 * Compound.weight l ≤ stock s (Compound.ends l) := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons x l ih =>
    have a := ih fun y m => h y (List.mem_cons_of_mem _ m)
    have b : 2 * mass x.val ≤ stock s x.draw.support := by
      cases x with
      | gap => exact Nat.zero_le _
      | hit v => exact thin_count (h _ (List.mem_cons_self ..)) v.2
    rw [weight_cons,Compound.ends_cons,stock_add]; omega

lemma free_rows (h : ∀ x ∈ l, Free x.ty) : Compound.weight l = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have b : mass x.val = 0 := by
      cases x with
      | gap => rfl
      | hit v => exact free_count (h _ (List.mem_cons_self ..)) v.2
    rw [weight_cons,ih fun y m => h y (List.mem_cons_of_mem _ m),b]

/-- Half of the tokens have sign s. -/
lemma half_stock (h : Compound.Sound l) (s : Bool) :
    2 * stock s (Compound.ends l) = (Compound.ends l).card := by
  obtain ⟨name,r⟩ := h.raw
  have inj : Function.Injective (Ports.flip : Token ℕ → Token ℕ) := by
    rintro ⟨n,a⟩ ⟨k,b⟩ e
    obtain ⟨rfl,e⟩ := Prod.mk.inj e
    exact Prod.ext rfl (by simpa using e)
  have inv (u : Token ℕ) : Ports.flip (Ports.flip u) = u := by
    obtain ⟨n,a⟩ := u; simp [Ports.flip]
  have eq : (Compound.ends l).map Ports.flip = Compound.ends l := by
    refine (Multiset.Nodup.ext (h.nd.map inj) h.nd).mpr fun u => ?_
    rw [Multiset.mem_map]
    constructor
    · rintro ⟨v,m,rfl⟩; exact r.paired v m
    · exact fun m => ⟨_,r.paired u m,inv u⟩
  have other : stock s (Compound.ends l) =
      (Compound.ends l).countP fun u => ¬ u.2 = s := by
    unfold stock
    conv_lhs => rw [← eq]
    rw [Multiset.countP_map,← Multiset.countP_eq_card_filter]
    refine Multiset.countP_congr rfl fun u _ => ?_
    obtain ⟨n,a⟩ := u
    cases a <;> cases s <;> simp [Ports.flip]
  have := Multiset.card_eq_countP_add_countP (fun u : Token ℕ => u.2 = s) (Compound.ends l)
  rw [← other] at this
  change _ = stock s _ + stock s _ at this
  omega

lemma few_rows (g : gain l = 2) (h : Compound.Sound l) (t : ∀ x ∈ l, Thin s x.ty) :
    (Compound.ends l).card ≤ 4 := by
  have a := thin_rows t
  have b := half_stock h s
  unfold gain at g
  omega

lemma one_rows (g : gain l = 2) (t : ∀ x ∈ l, Free x.ty) : (Compound.ends l).card = 2 := by
  have a := free_rows t
  unfold gain at g
  omega

/-! ## Views -/

/-- The proof uses every leaf. -/
def AllHit (X : Annals Γ) : Prop := ∀ l a, Leaf Γ l a → ∃ u, (ofAnnals X).loc u = l

lemma zip_unique {α β : Type} {l : List α} {m : List β} (n : l.Nodup) {a : α} {b c : β}
    (h : (a,b) ∈ l.zip m) (k : (a,c) ∈ l.zip m) : b = c := by
  induction l generalizing m with
  | nil => cases m <;> cases h
  | cons d l ih =>
    cases m with
    | nil => cases h
    | cons e m =>
      obtain ⟨o,n⟩ := List.nodup_cons.mp n
      rcases List.mem_cons.mp h with h₁|h₁ <;> rcases List.mem_cons.mp k with k₁|k₁
      · cases h₁; cases k₁; rfl
      · cases h₁; exact (o (List.of_mem_zip k₁).1).elim
      · cases k₁; exact (o (List.of_mem_zip h₁).1).elim
      · exact ih n h₁ k₁

lemma fits_at (f : FitsAt Γ zs l) (h : (z,x) ∈ zs.zip l) : Γ z = some x.ty := by
  have e : zs.map Γ = l.map fun x => some x.ty := by
    refine Eq.trans f ?_
    unfold ctx; rw [List.map_map]; rfl
  exact zip_map e h

lemma view_filled (v : View X zs l) (e : Enumerates Γ zs) (h : AllHit X)
    (c : ∀ z B, Γ z = some B → Layered B) : ∀ x ∈ l, Filled x := by
  intro x m
  obtain ⟨h',r⟩ := view_reads v
  obtain ⟨z,k⟩ := zip_mem_right (FitsAt.length v.1) m
  have ty := fits_at v.1 k
  have key {p a} (s : Spot x.ty p a) : ∃ u, (u,p) ∈ x.draw.vertices := by
    obtain ⟨u,q⟩ := h (z,p) a ⟨_,ty,s⟩
    obtain ⟨x',k',n⟩ := (r.loc u z p).mp q
    obtain rfl := zip_unique e.1 k k'
    exact ⟨_,n⟩
  cases x with
  | gap A =>
    obtain ⟨p,a,s⟩ := spot_exists A
    obtain ⟨u,n⟩ := key s
    exact (Multiset.notMem_zero _ n).elim
  | hit v => exact layered_full (c z _ ty) v.2 key

lemma view_hits (v : View X zs l) (e : Enumerates Γ zs) (h : ∀ x ∈ l, Filled x) : AllHit X := by
  rintro ⟨z,p⟩ a ⟨A,k,s⟩
  obtain ⟨h',r⟩ := view_reads v
  obtain ⟨x,m⟩ := zip_mem (FitsAt.length v.1) ((e.2 z).mpr (by rw [k]; simp))
  have ty := fits_at v.1 m
  have f := h x (List.of_mem_zip m).2
  cases x with
  | gap B => exact f.elim
  | hit w =>
    obtain rfl : w.1 = A := Option.some.inj (ty.symm.trans k)
    obtain ⟨u,n⟩ := full_hits f s
    obtain ⟨u',q⟩ := r.all u (mem_ends.mpr ⟨_,(List.of_mem_zip m).2,mem_support.mpr ⟨p,n⟩⟩)
    exact ⟨u',(r.loc u' z p).mpr ⟨_,m,by rw [q]; exact n⟩⟩

lemma view_gain (v : View X zs l) (t : Perm.Incomp Γ) (e : Enumerates Γ zs)
    (s : Compound.Sound l) (h : StrongAt X 0) : gain l = 2 := by
  have a := v.card e.1 s
  have b := v.joins t e s
  have c := ((Examples.strong_links t X 0).mp h).2.2
  rw [Examples.links_half] at a
  unfold gain
  omega

/-- The results of G8b for Mix-free proofs that use every leaf. -/
theorem few_result (f : Compound.Frame Γ Δ Ω i j A) (tx : Perm.Incomp Γ) (ty : Perm.Incomp Δ)
    (px : StrongAt X 0) (py : StrongAt Y 0) (hx : AllHit X) (hy : AllHit Y)
    (cx : ∀ z B, Γ z = some B → Layered B) (cy : ∀ z B, Δ z = some B → Layered B)
    (r : Large graphs i j X Y Z) : AllHit Z ∧
      ((∃ s, ∀ z B, Ω z = some B → Thin s B) → Fintype.card (ofAnnals Z).ι ≤ 2) ∧
      ((∀ z B, Ω z = some B → Free B) → Fintype.card (ofAnnals Z).ι ≤ 1) := by
  obtain ⟨zs,ws,x,l,y,m,p,q,e,d,u,s,v,t,k,w⟩ := r
  have g : y.ty = x.ty.dual := by rw [(f.tail e u.1).1,(f.swap.tail d v.1).1]
  have so := (graph_safe k g s t).2.2
  rw [graph_forest] at k
  have fx := view_filled u e hx cx
  have fy := view_filled v d hy cy
  obtain ⟨L,M,G⟩ := full_calculate k g (fx _ (List.mem_cons_self ..))
    (fy _ (List.mem_cons_self ..)) s t (view_gain u tx e s px) (view_gain v ty d t py)
  have filled {l m : Rows} (h : Likes l m) (k : ∀ x ∈ l, Filled x) : ∀ x ∈ m, Filled x := by
    induction h with
    | nil => exact fun _ m => by cases m
    | cons a _ ih =>
      intro z n
      rcases List.mem_cons.mp n with rfl|n
      · exact a.filled (k _ (List.mem_cons_self ..))
      · exact ih (fun x m => k x (List.mem_cons_of_mem _ m)) z n
  have en := f.enumerates e d
  have all : ∀ x ∈ p ++ q, Filled x := fun x n => (List.mem_append.mp n).elim
    (filled L (fun x m => fx x (List.mem_cons_of_mem _ m)) x)
    (filled M (fun x m => fy x (List.mem_cons_of_mem _ m)) x)
  have card := w.card en.1 so
  rw [Examples.links_half] at card
  have typed {P : Formula → Prop} (h : ∀ z B, Ω z = some B → P B) : ∀ x ∈ p ++ q, P x.ty :=
    fun x n => by
      obtain ⟨z,k⟩ := zip_mem_right (FitsAt.length w.1) n
      exact h z _ (fits_at w.1 k)
  refine ⟨view_hits w en all,fun ⟨s,h⟩ => ?_,fun h => ?_⟩
  · have := few_rows G so (typed h)
    omega
  · have := one_rows G (typed h)
    omega

/-! ## Couplings determined by their leaves -/

/-- The label of a leaf with sign b. -/
def tint (b : Bool) (n : ℕ) : Atom ℕ := if b then .neg n else .pos n

lemma tint_inj {b c : Bool} {n k : ℕ} (h : tint b n = tint c k) : b = c := by
  cases b <;> cases c <;> first | rfl | cases h

/-- The table T has one link for every leaf of sign s, and only one leaf m of the other sign.
Its edges are forced. -/
structure Rigid (Ω : ASeq) {κ : Type} (T : Table κ) (s : Bool) (m : Loc) : Prop where
  inj : ∀ k k', T.loc (k,s) = T.loc (k',s) → k = k'
  leaf : ∀ k, ∃ n, Leaf Ω (T.loc (k,s)) (tint s n)
  all : ∀ l n, Leaf Ω l (tint s n) → ∃ k, T.loc (k,s) = l
  one : ∀ l n, Leaf Ω l (tint (!s) n) → l = m
  back : ∀ k, T.loc (k,!s) = m
  adj : ∀ u v, T.adj u v = true ↔ (raw Ω).Adj (T.loc u) (T.loc v)
  tight : ∀ u v, (raw Ω).Adj (T.loc u) (T.loc v) → v.2 = s ∧
    ∀ l, (raw Ω).Adj (T.loc u) l → ¬ (raw Ω).Adj l (T.loc v) → l = T.loc v

/-- A lifting coupling with few links that uses every leaf has the rigid table. -/
theorem Rigid.shows {κ : Type} [Fintype κ] {T : Table κ} {m : Loc} (r : Rigid Ω T s m)
    {W : Linking Ω} (lift : W.Lifts Set.univ) (few : Fintype.card W.ι ≤ Fintype.card κ)
    (hit : ∀ l a, Leaf Ω l a → ∃ u, W.loc u = l) : W.Shows T := by
  have label (u : Token W.ι) : Leaf Ω (W.loc u) (tint u.2 (W.name u.1)) := W.leaf u
  have sign {u : Token W.ι} {b n} (h : Leaf Ω (W.loc u) (tint b n)) : u.2 = b :=
    tint_inj (leaf_unique (label u) h)
  have pt (k : κ) : ∃ i, W.loc (i,s) = T.loc (k,s) := by
    obtain ⟨n,h⟩ := r.leaf k
    obtain ⟨⟨i,b⟩,e⟩ := hit _ _ h
    obtain rfl : b = s := sign (by rw [e]; exact h)
    exact ⟨i,e⟩
  choose g hg using pt
  have inj : Function.Injective g := fun a b e =>
    r.inj a b ((hg a).symm.trans ((congrArg (fun i => W.loc (i,s)) e).trans (hg b)))
  have bij : Function.Bijective g := (Fintype.bijective_iff_injective_and_card g).mpr
    ⟨inj,le_antisymm (Fintype.card_le_of_injective g inj) few⟩
  have loc (u : Token κ) : W.loc (g u.1,u.2) = T.loc u := by
    obtain ⟨k,b⟩ := u
    by_cases e : b = s
    · subst e; exact hg k
    · obtain rfl : b = !s := by cases b <;> cases s <;> simp_all
      exact (r.one _ _ (label (g k,!s))).trans (r.back k).symm
  refine ⟨Equiv.ofBijective g bij,fun u v => ?_,loc⟩
  change W.C.Adj (g u.1,u.2) (g v.1,v.2) ↔ _
  rw [r.adj]
  constructor
  · intro a
    have := W.hom a
    rwa [loc,loc] at this
  · intro a
    obtain ⟨e,t⟩ := r.tight u v a
    obtain ⟨w,_,h,n⟩ := lift (u:=(g u.1,u.2)) (Set.mem_univ _) (y:=T.loc v)
      (by rw [loc]; exact a)
    have k : W.loc w = T.loc v := t _ (by have := W.hom h; rwa [loc] at this) n
    obtain ⟨w,c⟩ := w
    obtain ⟨q,rfl⟩ := bij.2 w
    obtain ⟨n,l⟩ := r.leaf v.1
    obtain ⟨v,d⟩ := v
    obtain rfl : d = s := e
    obtain rfl : c = d := sign (by rw [k]; exact l)
    obtain rfl := r.inj q v ((hg q).symm.trans k)
    exact h

end PWS.LKStar.Hughes
