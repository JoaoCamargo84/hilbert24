import ProofsWithoutSyntax.LKStarHughesFills

/-!
# All small Mix-free proofs

`options` lists the tables of all Mix-free proofs with at most three links that use every
leaf, over one atom and formulas with at most two nested connectives. One root is given,
and the others are listed up to their order.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Image (Annals Enumerates)
open Perm (Addr ASeq)
open Atomic (StrongAt)
open Graph (litLabel)

/-- Only the atom 0 and at most n nested connectives. -/
inductive Low : ℕ → Formula → Prop
  | lit {n : ℕ} (s : Bool) : Low n (lit 0 s)
  | conj {n : ℕ} {A B : Formula} : Low n A → Low n B → Low (n + 1) (conj A B)
  | disj {n : ℕ} {A B : Formula} : Low n A → Low n B → Low (n + 1) (disj A B)

/-- A Mix-free LK* proof that uses every leaf, with small formulas and A at the root i. -/
structure Tiny {Γ : ASeq} (X : Annals Γ) (i : Addr) (A : Formula) : Prop where
  target : Compound.Target Γ
  port : Γ i = some A
  free : StrongAt X 0
  hit : AllHit X
  low : ∀ z B, Γ z = some B → Low 2 B

namespace Eval

variable {Γ : ASeq} {G : Ctx} {A B : Formula} {F : List Formula} {c d n m : ℕ} {T : Tab}
  {z i : Addr} {s : Bool} {p : Path}

/-! ## Formulas -/

def lits : List Formula := [lit 0 true,lit 0 false]

/-- All formulas over the atom 0 with at most n nested connectives. -/
def shallow : ℕ → List Formula := Nat.rec lits fun _ L =>
  app (spread L fun A => each (conj A) L) (app (spread L fun A => each (disj A) L) lits)

lemma mem_shallow : A ∈ shallow n ↔ Low n A := by
  have base {A : Formula} {n : ℕ} (h : A ∈ lits) : Low n A := by
    rcases List.mem_cons.mp h with rfl|h
    · exact .lit true
    · obtain rfl := List.mem_singleton.mp h; exact .lit false
  have one (s : Bool) : lit 0 s ∈ lits := by
    cases s
    · exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
    · exact List.mem_cons_self ..
  have step (n : ℕ) (A : Formula) : A ∈ shallow (n + 1) ↔
      (∃ B ∈ shallow n, ∃ C ∈ shallow n, conj B C = A) ∨
        (∃ B ∈ shallow n, ∃ C ∈ shallow n, disj B C = A) ∨ A ∈ lits := by
    change A ∈ app (spread (shallow n) fun A => each (conj A) (shallow n))
      (app (spread (shallow n) fun A => each (disj A) (shallow n)) lits) ↔ _
    generalize shallow n = L
    rw [app_eq,app_eq,spread_eq,spread_eq,List.mem_append,List.mem_append,List.mem_flatMap,
      List.mem_flatMap]
    simp only [each_eq,List.mem_map]
  constructor
  · intro h
    induction n generalizing A with
    | zero => exact base h
    | succ n ih =>
      rcases (step n A).mp h with ⟨B,b,C,c,rfl⟩|⟨B,b,C,c,rfl⟩|h
      · exact .conj (ih b) (ih c)
      · exact .disj (ih b) (ih c)
      · exact base h
  · intro h
    induction h with
    | @lit n s =>
      cases n with
      | zero => exact one s
      | succ n => exact (step n _).mpr (.inr (.inr (one s)))
    | conj _ _ a b => exact (step _ _).mpr (.inl ⟨_,a,_,b,rfl⟩)
    | disj _ _ a b => exact (step _ _).mpr (.inr (.inl ⟨_,a,_,b,rfl⟩))

/-- The number of leaves. -/
def span (A : Formula) : ℕ :=
  Formula.rec (fun _ _ => 1) (fun _ _ a b => Nat.add a b) (fun _ _ a b => Nat.add a b) A

lemma span_signs (A : Formula) : (signs A).length = span A := by
  induction A with
  | lit => rfl
  | conj A B i j | disj A B i j =>
    change (app _ _).length = span A + span B
    rw [app_eq,List.length_append,each_eq,each_eq,List.length_map,List.length_map,i,j]

lemma span_pos (A : Formula) : 0 < span A := by
  induction A with
  | lit => exact one_pos
  | conj A B i j | disj A B i j => exact Nat.add_pos_left i _

lemma signs_nodup (A : Formula) : (signs A).Nodup := by
  have pre (b : Bool) : Function.Injective fun r : Path × Bool => (b :: r.1,r.2) := by
    intro r t h
    obtain ⟨e,f⟩ := Prod.mk.inj h
    exact Prod.ext (List.cons.inj e).2 f
  induction A with
  | lit => exact List.nodup_singleton _
  | conj A B i j | disj A B i j =>
    change (app _ _).Nodup
    rw [app_eq,each_eq,each_eq]
    refine (i.map (pre false)).append (j.map (pre true)) ?_
    intro r h k
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    obtain ⟨_,_,h⟩ := List.mem_map.mp k
    cases (List.cons.inj (Prod.mk.inj h).1).1

/-! ## Contexts -/

/-- The codes of the roots are different. -/
def Distinct (G : Ctx) : Prop := (G.map Prod.fst).Nodup

lemma find_of_mem (h : Distinct G) (m : (c,A) ∈ G) : find c G = some A := by
  induction G with
  | nil => exact (List.not_mem_nil m).elim
  | cons r G ih =>
    obtain ⟨n,h⟩ := List.nodup_cons.mp h
    rw [find_cons]
    rcases List.mem_cons.mp m with rfl|m
    · exact ite_eq_left rfl
    · have d : r.1 ≠ c := by
        intro e
        exact n (List.mem_map.mpr ⟨_,m,e.symm⟩)
      rw [ite_eq_right d]
      exact ih h m

lemma distinct_proper (h : Distinct G) : proper G = true := by
  refine (every_eq _ _).mpr fun r m => ?_
  rw [find_of_mem h m]
  exact eqv_iff.mpr rfl

lemma places_nodup (h : Distinct G) : (places G).Nodup := by
  unfold places
  rw [spread_eq]
  refine List.nodup_flatMap.mpr ⟨fun r _ => ?_,?_⟩
  · rw [each_eq]
    refine (signs_nodup r.2).map fun a b e => ?_
    obtain ⟨e,f⟩ := Prod.mk.inj e
    exact Prod.ext (Prod.mk.inj e).2 f
  · refine (List.pairwise_map.mp h).imp fun {r r'} n q a b => n ?_
    change q ∈ each _ (signs r.2) at a
    change q ∈ each _ (signs r'.2) at b
    rw [each_eq] at a b
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp a
    obtain ⟨_,_,e⟩ := List.mem_map.mp b
    exact ((Prod.mk.inj (Prod.mk.inj e).1).1).symm

lemma places_length (G : Ctx) : (places G).length = (G.map fun r => span r.2).sum := by
  unfold places
  rw [spread_eq,List.length_flatMap]
  refine congrArg _ (List.map_congr_left fun r _ => ?_)
  rw [each_eq,List.length_map,span_signs]

lemma dots_nodup {K : Bool} (h : Distinct G) : (dots G c K).Nodup := by
  unfold dots
  rw [spread_eq]
  refine List.nodup_flatMap.mpr ⟨fun q _ => ?_,(places_nodup h).imp fun {q q'} n r a b => n ?_⟩
  · cases cond K (Nat.beq q.1.1 c) false <;> simp
  · have key {q : Place × Bool} (h : r ∈ (cond (cond K (Nat.beq q.1.1 c) false)
        [((q.1,false),q.2),((q.1,true),q.2)] [((q.1,false),q.2)] : List (Dot × Bool))) :
        q = (r.1.1,r.2) := by
      cases e : cond K (Nat.beq q.1.1 c) false <;> rw [e] at h
      · rw [List.mem_singleton.mp h]
      · rcases List.mem_cons.mp h with rfl|h
        · rfl
        · rw [List.mem_singleton.mp h]
    rw [key a,key b]

/-- Roots with the codes 2^d, 2^(d+1) and so on. -/
def number (F : List Formula) : ℕ → Ctx :=
  List.rec (fun _ => []) (fun A _ r d => (Nat.pow 2 d,A) :: r (Nat.succ d)) F

lemma number_snd : (number F d).map Prod.snd = F := by
  induction F generalizing d with
  | nil => rfl
  | cons A F ih => exact congrArg (A :: ·) ih

lemma number_length : (number F d).length = F.length := by
  rw [← List.length_map (f:=Prod.snd),number_snd]

lemma number_fst (h : c ∈ (number F d).map Prod.fst) : ∃ e, d ≤ e ∧ c = 2 ^ e := by
  induction F generalizing d with
  | nil => exact (List.not_mem_nil h).elim
  | cons A F ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨d,le_rfl,rfl⟩
    · obtain ⟨e,l,k⟩ := ih h
      exact ⟨e,(Nat.le_succ d).trans l,k⟩

lemma number_distinct : Distinct (number F d) := by
  induction F generalizing d with
  | nil => exact List.nodup_nil
  | cons A F ih =>
    refine List.nodup_cons.mpr ⟨fun m => ?_,ih⟩
    obtain ⟨e,l,k⟩ := number_fst m
    have := Nat.pow_right_injective le_rfl (k : 2 ^ d = 2 ^ e)
    omega

lemma port_distinct (h : c < d) : Distinct ((2 ^ c,A) :: number F d) := by
  refine List.nodup_cons.mpr ⟨fun m => ?_,number_distinct⟩
  obtain ⟨e,l,k⟩ := number_fst m
  have := Nat.pow_right_injective le_rfl (k : 2 ^ c = 2 ^ e)
  omega

/-- The number of conjunctions of a context. -/
def knots (G : Ctx) : ℕ := List.rec 0 (fun r _ k => Nat.add (conjs r.2) k) G

lemma knots_eq : knots G = (G.map fun r => conjs r.2).sum := by
  induction G with
  | nil => rfl
  | cons r G ih => exact congrArg (conjs r.2 + ·) ih

/-! ## Tables of one context -/

/-- All tables of G with n links. If K is true then the leaves of the root c have two colours. -/
def tabs (G : Ctx) (c n : ℕ) (K : Bool) : List (Ctx × Tab) :=
  each (Prod.mk G) (sift (fun T => cond (clash T) false true) (each (draft G) (fills (dots G c K) n)))

section Drawings

variable {X : Annals Γ} {σ : Equiv.Perm Addr} {K : Bool}

lemma raw_ren (e : ∀ z, seqOf G (σ z) = Γ z) {l m : Loc} :
    (raw (seqOf G)).Adj (ren σ l) (ren σ m) ↔ (raw Γ).Adj l m := by
  change σ l.1 = σ m.1 ∧ (∃ A, seqOf G (σ l.1) = some A ∧ _) ↔ _
  rw [σ.injective.eq_iff,e]; rfl

lemma leaf_ren (e : ∀ z, seqOf G (σ z) = Γ z) {l : Loc} {a : Atom ℕ} :
    Leaf (seqOf G) (ren σ l) a ↔ Leaf Γ l a := by
  change (∃ A, seqOf G (σ l.1) = some A ∧ _) ↔ _
  rw [e]; rfl

lemma label_tint {ι : Type} {name : ι → ℕ} (u : Token ι) :
    litLabel name u = tint u.2 (name u.1) := rfl

/-- If the edges are given by the leaves and a colour then the table is found. -/
theorem tabs_spec (g : Distinct G) (e : ∀ z, seqOf G (σ z) = Γ z)
    {col : Token (ofAnnals X).ι → Bool}
    (adj : ∀ u v, (ofAnnals X).C.Adj u v ↔
      (raw Γ).Adj ((ofAnnals X).loc u) ((ofAnnals X).loc v) ∧ col u = col v)
    (range : ∀ u, col u = true → K = true ∧ code (σ ((ofAnnals X).loc u).1) = c)
    (all : ∀ l a t, Leaf Γ l a → (t = true → K = true ∧ code (σ l.1) = c) →
      ∃ u, (ofAnnals X).loc u = l ∧ col u = t) :
    ∃ T, (G,T) ∈ tabs G c (Fintype.card (ofAnnals X).ι) K ∧ Fits σ (ofAnnals X) T.table := by
  have pr := distinct_proper g
  let f (u : Token (ofAnnals X).ι) : Dot :=
    ((code (σ ((ofAnnals X).loc u).1),((ofAnnals X).loc u).2),col u)
  have at_ (u) : (f u).1.loc = ren σ ((ofAnnals X).loc u) := Prod.ext (dec_code _) rfl
  have lf (u) : Leaf (seqOf G) (f u).1.loc (litLabel (ofAnnals X).name u) := by
    rw [at_]; exact (leaf_ren e).mpr ((ofAnnals X).leaf u)
  obtain ⟨l,n,m,h⟩ := fills_spec (D:=dots G c K) (f:=f) (dots_nodup g)
    (fun u => mem_dots.mpr ⟨(mem_places pr).mpr ⟨_,lf u⟩,range u⟩) (by
      rintro ⟨⟨a,t⟩,s⟩ i
      obtain ⟨i,k⟩ := mem_dots.mp i
      obtain ⟨x,i⟩ := (mem_places pr).mp i
      have r : ren σ (σ.symm (dec a.1),a.2) = a.loc := Prod.ext (σ.apply_symm_apply _) rfl
      have r' : code (σ (σ.symm (dec a.1))) = a.1 := by rw [σ.apply_symm_apply,code_dec]
      have i := (leaf_ren e).mp (r ▸ i)
      obtain ⟨u,h,q⟩ := all _ _ t i fun b => ⟨(k b).1,r'.trans (k b).2⟩
      have w := (ofAnnals X).leaf u
      rw [h] at w
      have y : u.2 = s := tint_inj (leaf_unique w i)
      refine ⟨u.1,?_⟩
      change f (u.1,s) = (a,t)
      rw [← y]
      change ((code (σ ((ofAnnals X).loc u).1),((ofAnnals X).loc u).2),col u) = (a,t)
      rw [h,q]
      exact Prod.ext (Prod.ext r' rfl) rfl)
  have d := draft_fits (σ:=σ) (G:=G) (X:=ofAnnals X) (f:=f) n m (fun u => (at_ u).symm)
    fun u v => by
      have k := crossing_iff (lf u) (lf v)
      rw [at_,at_,raw_ren e] at k
      exact (adj u v).trans ((and_congr_left' k).trans nigh_iff.symm)
  refine ⟨_,?_,d⟩
  unfold tabs
  rw [each_eq,sift_eq,each_eq]
  refine List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_map_of_mem h,?_⟩)
  rw [clash_spec d]; rfl

end Drawings

/-! ## All contexts -/

/-- A conjunction of two literals. -/
def pair (A : Formula) : Bool :=
  Formula.casesOn A (fun _ _ => false) (fun B C => Formula.casesOn B
    (fun _ _ => Formula.casesOn C (fun _ _ => true) (fun _ _ => false) fun _ _ => false)
    (fun _ _ => false) fun _ _ => false) fun _ _ => false

/-- The tables of a context with n links. If a conjunction of two literals lies at c, then it
can have one component more than usual. -/
def fillings (c : ℕ) (A : Formula) (n : ℕ) (G : Ctx) : List (Ctx × Tab) :=
  cond (Nat.beq (Nat.succ (knots G)) n) (tabs G c n false)
    (cond (cond (pair A) (Nat.beq (Nat.succ (Nat.succ (knots G))) n) false) (tabs G c n true) [])

/-- The contexts and tables of all small proofs with n links and A at the root c. The other
roots have the codes 2^d, 2^(d+1) and so on. -/
def optionsOf (c : ℕ) (A : Formula) (d n m : ℕ) : List (Ctx × Tab) :=
  spread (packs span (sift (fun B => Nat.ble (span B) m) (shallow 2)) m) fun F =>
    fillings c A n ((c,A) :: number F d)

def options (c : ℕ) (A : Formula) (d n : ℕ) : List (Ctx × Tab) :=
  optionsOf c A d n (Nat.sub (Nat.mul 2 n) (span A))

/-- After a renaming of the roots that sends i to c, X has this context and this table. -/
def Plotted (X : Linking Γ) (i : Addr) (c : ℕ) (s : Ctx × Tab) : Prop :=
  ∃ σ : Equiv.Perm Addr, σ i = dec c ∧ (∀ z, seqOf s.1 (σ z) = Γ z) ∧ Fits σ X s.2.table

section Small

variable {X : Annals Γ} {σ : Equiv.Perm Addr}

/-- Every leaf has a token. -/
lemma leaves_le (g : Distinct G) (e : seqOf G = Γ) (h : AllHit X) :
    (G.map fun r => span r.2).sum ≤ 2 * Fintype.card (ofAnnals X).ι := by
  subst e
  have pr := distinct_proper g
  calc (G.map fun r => span r.2).sum = (places G).length := (places_length G).symm
    _ = (places G).toFinset.card := (List.toFinset_card_of_nodup (places_nodup g)).symm
    _ ≤ (Finset.univ.image fun u : Token (ofAnnals X).ι =>
          (((code ((ofAnnals X).loc u).1,((ofAnnals X).loc u).2) : Place),u.2)).card := by
        refine Finset.card_le_card fun q m => ?_
        obtain ⟨a,s⟩ := q
        obtain ⟨x,k⟩ := (mem_places pr).mp (List.mem_toFinset.mp m)
        obtain ⟨u,r⟩ := h _ _ k
        have w := (ofAnnals X).leaf u
        rw [r] at w
        refine Finset.mem_image.mpr ⟨u,Finset.mem_univ _,?_⟩
        rw [r]
        exact Prod.ext (Prod.ext (code_dec a.1) rfl) (tint_inj (leaf_unique w k))
    _ ≤ Fintype.card (Token (ofAnnals X).ι) := Finset.card_image_le
    _ = 2 * Fintype.card (ofAnnals X).ι := by
        rw [Fintype.card_prod,Fintype.card_bool,Nat.mul_comm]

lemma pairs_ext {α β γ : Type} {f : γ → α} {g : γ → β} {l : List (α × β)} {m : List γ}
    (a : l.map Prod.fst = m.map f) (b : l.map Prod.snd = m.map g) :
    l = m.map fun x => (f x,g x) := by
  induction l generalizing m with
  | nil => cases m with
    | nil => rfl
    | cons => cases a
  | cons r l ih => cases m with
    | nil => cases a
    | cons x m =>
      obtain ⟨a,a'⟩ := List.cons.inj a
      obtain ⟨b,b'⟩ := List.cons.inj b
      exact congrArg₂ List.cons (Prod.ext a b) (ih a' b')

lemma pair_spec (h : pair A = true) : ∃ x s y t, A = conj (lit x s) (lit y t) := by
  match A with
  | .lit .. | .disj .. | .conj (.conj ..) _ | .conj (.disj ..) _ | .conj (.lit ..) (.conj ..)
  | .conj (.lit ..) (.disj ..) => cases h
  | .conj (.lit x s) (.lit y t) => exact ⟨x,s,y,t,rfl⟩

/-- The number of leaves is at most the number of tokens. -/
lemma total_leaves {zs : List Addr} {F : Addr → Formula} (h : AllHit X) (e : Enumerates Γ zs)
    (f : ∀ z ∈ zs, Γ z = some (F z)) :
    (zs.map fun z => span (F z)).sum ≤ 2 * Fintype.card (ofAnnals X).ι := by
  have d₀ : Distinct (zs.map fun z => (code z,F z)) := by
    unfold Distinct
    rw [List.map_map]
    exact e.1.map code_bijective.injective
  have e₀ : seqOf (zs.map fun z => (code z,F z)) = Γ := by
    funext z
    by_cases m : z ∈ zs
    · rw [f z m]
      exact find_of_mem d₀ (List.mem_map_of_mem (f:=fun z => (code z,F z)) m)
    · rw [not_ne_iff.mp (mt (e.2 z).mpr m)]
      by_contra k
      obtain ⟨r,k,q⟩ := find_mem k
      obtain ⟨w,h,rfl⟩ := List.mem_map.mp k
      exact m (code_iff.mp q ▸ h)
  have := leaves_le d₀ e₀ h
  rwa [List.map_map] at this

/-- The roots of X in a list, and a context with short codes for them. -/
lemma named (t : Tiny X i A) (l : c < d) (n : ℕ) (hn : Fintype.card (ofAnnals X).ι = n) :
    ∃ (zs : List Addr) (F : Addr → Formula) (L : List Formula) (σ : Equiv.Perm Addr),
      Enumerates Γ (i :: zs) ∧ (∀ z ∈ i :: zs, Γ z = some (F z)) ∧ F i = A ∧
      L ∈ packs span (sift (fun B => Nat.ble (span B) (2 * n - span A)) (shallow 2))
        (2 * n - span A) ∧
      σ i = dec (2 ^ c) ∧ (∀ z, seqOf ((2 ^ c,A) :: number L d) (σ z) = Γ z) ∧
      knots ((2 ^ c,A) :: number L d) = ((i :: zs).map fun z => conjs (F z)).sum := by
  obtain ⟨zs,e⟩ := Compound.enumerate_first t.target t.port
  let F (z : Addr) : Formula := (Γ z).getD (lit 0 true)
  have f (z) (m : z ∈ i :: zs) : Γ z = some (F z) := by
    obtain ⟨B,h⟩ := Option.ne_none_iff_exists'.mp ((e.2 z).mp m)
    change Γ z = some ((Γ z).getD _)
    rw [h]; rfl
  have Fi : F i = A := Option.some.inj ((f i (List.mem_cons_self ..)).symm.trans t.port)
  have total : span A + (zs.map fun z => span (F z)).sum ≤ 2 * n := by
    have := total_leaves t.hit e f
    rw [hn] at this
    change span (F i) + _ ≤ _ at this
    rwa [Fi] at this
  obtain ⟨l',p,q⟩ := packs_spec (w:=span) (f:=F) (l:=zs) (m:=2 * n - span A)
    (L:=sift (fun B => Nat.ble (span B) (2 * n - span A)) (shallow 2))
    (fun B _ => span_pos B) (fun z m => by
      rw [sift_eq]
      refine List.mem_filter.mpr ⟨mem_shallow.mpr (t.low z _ (f z (List.mem_cons_of_mem _ m))),?_⟩
      refine Nat.ble_eq_true_of_le ((List.single_le_sum (fun _ _ => Nat.zero_le _) _
        (List.mem_map_of_mem (f:=fun z => span (F z)) m)).trans ?_)
      omega) (by omega)
  let G : Ctx := (2 ^ c,A) :: number (l'.map F) d
  have g : Distinct G := port_distinct l
  have nd : (i :: l').Nodup := (p.cons i).nodup_iff.mpr e.1
  have firsts : (G.map fun r => dec r.1) = (G.map Prod.fst).map dec := by rw [List.map_map]; rfl
  obtain ⟨σ,s⟩ := exists_perm (l:=i :: l') (l':=G.map fun r => dec r.1) nd
    (by rw [firsts]; exact g.map fun _ _ h => dec_inj.mp h) (by simp [G,number_length])
  have hG : G = (i :: l').map fun z => (code (σ z),F z) := by
    refine pairs_ext ?_ ?_
    · have := congrArg (List.map code) s
      rw [List.map_map,List.map_map] at this
      refine (Eq.symm (this.trans (List.map_congr_left fun r _ => ?_)))
      exact code_dec r.1
    · change A :: (number (l'.map F) d).map Prod.snd = F i :: l'.map F
      rw [number_snd,Fi]
  refine ⟨zs,F,l'.map F,σ,e,f,Fi,q,(List.cons.inj s).1,fun z => ?_,?_⟩
  · change seqOf G (σ z) = Γ z
    by_cases m : z ∈ i :: l'
    · rw [f z ((p.cons i).mem_iff.mp m)]
      exact find_of_mem g (hG ▸ List.mem_map_of_mem (f:=fun z => (code (σ z),F z)) m)
    · rw [not_ne_iff.mp (mt (e.2 z).mpr (mt (p.cons i).mem_iff.mpr m))]
      by_contra k
      obtain ⟨r,k,q⟩ := find_mem k
      rw [hG] at k
      obtain ⟨w,h,rfl⟩ := List.mem_map.mp k
      exact m (σ.injective (code_iff.mp q) ▸ h)
  · change knots G = _
    rw [knots_eq,hG,List.map_map]
    exact ((p.cons i).map fun z => conjs (F z)).sum_eq

lemma sum_first {α : Type} {f : α → ℕ} {a : α} {l : List α} : f a ≤ ((a :: l).map f).sum := by
  rw [List.map_cons,List.sum_cons]; exact Nat.le_add_right _ _

/-- A small proof has more links than its port has conjunctions, and at least half as many as
the port has leaves. -/
lemma tiny_more (t : Tiny X i A) : conjs A < Fintype.card (ofAnnals X).ι ∧
    span A ≤ 2 * Fintype.card (ofAnnals X).ι := by
  obtain ⟨_,F,_,_,e,f,rfl,_⟩ := named t (c:=0) (d:=1) one_pos _ rfl
  exact ⟨lt_of_le_of_lt (sum_first (f:=fun z => conjs (F z)))
    (links_more t.target.inc t.free t.hit e f),
      (sum_first (f:=fun z => span (F z))).trans (total_leaves t.hit e f)⟩

/-- Every small proof has one of the options. -/
theorem options_spec (t : Tiny X i A) (l : c < d) (small : Fintype.card (ofAnnals X).ι ≤ 2 ∨
      Fintype.card (ofAnnals X).ι = 3 ∧ pair A = true) :
    ∃ s ∈ options (2 ^ c) A d (Fintype.card (ofAnnals X).ι), Plotted (ofAnnals X) i (2 ^ c) s := by
  obtain ⟨zs,F,L,σ,e,f,Fi,m,si,sz,k⟩ := named t l _ rfl
  have more := links_more t.target.inc t.free t.hit e f
  have g : Distinct ((2 ^ c,A) :: number L d) := port_distinct l
  have found {T : Tab} (h : ((2 ^ c,A) :: number L d,T) ∈
      fillings (2 ^ c) A (Fintype.card (ofAnnals X).ι) ((2 ^ c,A) :: number L d))
      (b : Fits σ (ofAnnals X) T.table) : ∃ s ∈ options (2 ^ c) A d (Fintype.card (ofAnnals X).ι),
        Plotted (ofAnnals X) i (2 ^ c) s := by
    refine ⟨((2 ^ c,A) :: number L d,T),?_,σ,si,sz,b⟩
    unfold options optionsOf
    rw [spread_eq]
    exact List.mem_flatMap.mpr ⟨L,m,h⟩
  by_cases one : Fintype.card (ofAnnals X).ι =
      1 + ((i :: zs).map fun z => conjs (F z)).sum
  · obtain ⟨T,h,b⟩ := tabs_spec (K:=false) (c:=2 ^ c) (X:=X) (σ:=σ) g sz (col:=fun _ => false)
      (fun u v => (edges_all t.target.inc t.free t.hit e f one u v).trans (by simp))
      (fun _ h => by cases h) (fun l a s h q => by
        cases s with
        | true => cases (q rfl).1
        | false =>
          obtain ⟨u,r⟩ := t.hit l a h
          exact ⟨u,r,rfl⟩)
    refine found ?_ b
    unfold fillings
    rw [k,beq_iff.mpr (show Nat.succ _ = _ by rw [one,Nat.add_comm])]
    exact h
  · have none_ : ((i :: zs).map fun z => conjs (F z)).sum ≠ 0 := fun h =>
      one (by rw [links_one t.target.inc t.free e f h,h])
    rcases small with small|⟨three,pr⟩
    · omega
    · obtain ⟨x,s₀,y,t',rfl⟩ := pair_spec pr
      have single : ((i :: zs).map fun z => conjs (F z)).sum = 1 := by omega
      obtain ⟨col,adj,away,all⟩ := edges_two t.target.inc t.free e f three single
        (List.mem_cons_self ..) Fi
      have back {z : Addr} (h : code (σ z) = 2 ^ c) : z = i :=
        σ.injective (code_iff.mp (h.trans (by rw [si,code_dec])))
      obtain ⟨T,h,b⟩ := tabs_spec (K:=true) (c:=2 ^ c) (X:=X) (σ:=σ) g sz (col:=col) adj
        (fun u h => ⟨rfl,by
          rw [not_imp_comm.mp (away u) (by rw [h]; simp),si,code_dec]⟩) (fun l a s h q => by
          by_cases li : l.1 = i
          · have nil {r : Bool} {p : Path} {a : Atom ℕ}
                (h : Spot (conj (lit x s₀) (lit y t')) (r :: p) a) : p = [] := by
              cases p with
              | nil => rfl
              | cons => cases r <;> exact h.elim
            obtain ⟨p₁,rfl,w₁⟩ := h.at_root t.port li
            cases p₁ with
            | nil => exact w₁.elim
            | cons r p₁ =>
              obtain ⟨u,p₂,hu,hs⟩ := all r s
              obtain ⟨p₃,h₃,w₃⟩ := ((ofAnnals X).leaf u).at_root t.port (congrArg Prod.fst hu)
              obtain rfl : p₃ = r :: p₂ := congrArg Prod.snd (h₃.symm.trans hu)
              refine ⟨u,hu.trans ?_,hs⟩
              rw [nil w₁,nil w₃]
          · obtain ⟨u,r⟩ := t.hit l a h
            refine ⟨u,r,?_⟩
            rw [away u (by rw [r]; exact li)]
            cases s with
            | false => rfl
            | true => exact (li (back (q rfl).2)).elim)
      refine found ?_ b
      unfold fillings
      rw [k,single,three] at *
      exact h

end Small

end Eval

end PWS.LKStar.Hughes
