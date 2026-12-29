import ProofsWithoutSyntax.LKStarG12Merge

/-!
# States without Mix

`Net` adds to the conditions of a firm state the join condition, and the count that no Mix rule
is used. Steps that duplicate nothing keep it, and so do the steps in place.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Mass

open PWS.LKStar.Formula
open Image (Annals Test hit localJoins)
open Perm (Addr ASeq)
open Hughes hiding Joined
open Hughes.Linking

variable {Γ : ASeq} {X : Linking Γ}

/-- The components below the roots outside t. -/
def away (X : Linking Γ) (t : Finset Addr) : ℕ := ∑ᶠ z, if z ∈ t then 0 else part X z

lemma away_sum {s : Finset Addr} (hs : ∀ v, (X.loc v).1 ∈ s) (t : Finset Addr) :
    away X t = ∑ z ∈ s, if z ∈ t then 0 else part X z := by
  refine finsum_eq_sum_of_support_subset _ fun z m => ?_
  by_contra n
  refine m ?_
  dsimp only
  split
  · rfl
  · exact part_unhit fun v e => n (e ▸ hs v)

lemma away_add {s t : Finset Addr} (hs : ∀ v, (X.loc v).1 ∈ s) (sub : t ⊆ s) :
    ∑ z ∈ s, part X z = away X t + ∑ z ∈ t, part X z := by
  have e : ∑ z ∈ t, part X z = ∑ z ∈ s, if z ∈ t then part X z else 0 := by
    rw [Finset.sum_ite_mem,Finset.inter_eq_right.mpr sub]
  rw [away_sum hs t,e,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  split <;> simp

lemma ands_dual (A : Formula) : ands A + ands A.dual = size A := by
  induction A with
  | lit => rfl
  | conj A B i j | disj A B i j => simp only [Formula.dual,ands,size]; omega

/-- A state whose proof uses no Mix rule. -/
structure Net (T : State) : Prop where
  ok : T.Ok
  lift : T.X.Lifts Set.univ
  lone : ∀ c ∈ T.cuts, ∀ A, T.Γ c = some A → T.X.Lone c A
  fits : Fits T.X
  meets : Meets T.X
  size : 2 * Fintype.card T.X.ι = 2 + 2 * away T.X T.cuts + T.weight + T.cuts.card

variable {T : State}

lemma cut_part (ok : T.Ok) (lone : ∀ c ∈ T.cuts, ∀ A, T.Γ c = some A → T.X.Lone c A) :
    2 * ∑ c ∈ T.cuts, part T.X c = T.weight + T.cuts.card := by
  have each_ {c : Addr} (m : c ∈ T.cuts) : 2 * part T.X c = cost (T.Γ c) + 1 := by
    obtain ⟨A,k⟩ := ok.cut c m
    rw [part_lone k (lone c m _ k),k]
    change 2 * ands (conj A A.dual) = rank (conj A A.dual) + 1
    have := ands_dual A
    rw [rank_cut]
    simp only [ands]
    omega
  rw [Finset.mul_sum,Finset.sum_congr rfl fun c m => each_ m,Finset.sum_add_distrib]
  simp [State.weight]

/-- The two forms of the count. -/
lemma size_iff (ok : T.Ok) (lone : ∀ c ∈ T.cuts, ∀ A, T.Γ c = some A → T.X.Lone c A)
    {s : Finset Addr} (hs : ∀ v, (T.X.loc v).1 ∈ s) (sub : T.cuts ⊆ s) :
    (2 * Fintype.card T.X.ι = 2 + 2 * away T.X T.cuts + T.weight + T.cuts.card) ↔
      Fintype.card T.X.ι = 1 + ∑ z ∈ s, part T.X z := by
  have a := away_add hs sub
  have b := cut_part ok lone
  rw [a]
  omega

/-- The roots in use, and the cuts. -/
def used (T : State) : Finset Addr := (Finset.univ.image fun v => (T.X.loc v).1) ∪ T.cuts

lemma mem_used (v : Token T.X.ι) : (T.X.loc v).1 ∈ used T :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))

namespace Net

variable (n : Net T)
include n

lemma count : Fintype.card T.X.ι = 1 + ∑ z ∈ used T, part T.X z :=
  (size_iff n.ok n.lone mem_used Finset.subset_union_right).mp n.size

lemma some_ : Nonempty T.X.ι := Fintype.card_pos_iff.mp (by have := n.count; omega)

theorem firm : Firm T where
  ok := n.ok
  lift := n.lift
  whole := by
    obtain ⟨k,a,b⟩ := balance n.some_ n.lift n.fits n.meets mem_used
    have := n.count
    intro K m l
    exact b (by omega) K m l
  lone := n.lone

/-- No edge outside c joins two parts of the links that lift outside c. -/
theorem parted {π : Type} {κ : T.X.ι → π} {c : Addr} (h : Parted T.X c κ) {u v : Token T.X.ι}
    (e : T.X.C.Adj u v) (w : (T.X.loc u).1 ≠ c) : κ u.1 = κ v.1 :=
  h.closed n.some_ n.lift n.fits n.meets mem_used n.count e w

end Net

/-! ## Steps that duplicate nothing -/

section Step

variable {S' : State} {c : Addr} {Y : Linking S'.Γ} {D : Token T.X.ι → Prop} {θ : T.X.ι → Y.ι}
  {g : Token T.X.ι → Token Y.ι}

/-- The context keeps its places and edges. -/
lemma turn_copy (t : Turn T ⟨S'.Γ,S'.cuts,Y⟩ c D θ g) {z : Addr} (a : z ∉ T.cuts)
    (b : z ∉ S'.cuts) : ∃ f : Token Y.ι → Token T.X.ι,
      Copy T.X.C Y.C (ends T.X z) (ends Y z) f := by
  choose f hf using t.sur
  have zc : z ≠ c := fun e => a (e ▸ t.here)
  have dead {u} (e : (T.X.loc u).1 = z) : ¬ D u := fun d => by
    obtain ⟨s,k⟩ := t.flat d
    exact zc (e.symm.trans (congrArg Prod.fst k))
  have row (x : Token Y.ι) (s) : ends Y z x s ↔ ends T.X z (f x) s := by
    obtain ⟨d,e⟩ := hf x
    unfold ends
    rcases t.shape d with ⟨_,_,k⟩|⟨s',b',p,k,k',m⟩
    · change Y.loc (g (f x)) = _ at k
      rw [e] at k
      rw [k]
    · change Y.loc (g (f x)) = _ at k'
      rw [e] at k'
      rw [k,k']
      refine iff_of_false (fun h => ?_) fun h => zc (congrArg Prod.fst h).symm
      have h : child c b' = z := congrArg Prod.fst h
      exact b (h ▸ m)
  refine ⟨f,fun x y e => ?_,fun x y hx hy => ?_,row,fun u m => ⟨g u,?_⟩⟩
  · rw [← (hf x).2,← (hf y).2,e]
  · obtain ⟨p,hx⟩ := hx
    have n : (T.X.loc (f x)).1 ∉ T.cuts := by
      rw [show T.X.loc (f x) = (z,p) from (row x p).mp hx]; exact a
    have := t.adj (hf x).1 (hf y).1 n
    rwa [(hf x).2,(hf y).2] at this
  · have d := dead (hit_ends.mp m)
    exact t.inj (hf _).1 d (hf _).2

/-- The roots of the context before the step. -/
lemma step_old (ok : T.Ok) (m : c ∈ T.cuts) (r : Cut T c S') {z : Addr} (b : z ∉ S'.cuts)
    (h : S'.Γ z ≠ none) : z ∉ T.cuts ∧ T.Γ z = S'.Γ z := by
  have := congrFun (r.ok ok m).2 z
  unfold State.rest at this
  rw [if_neg b] at this
  by_cases a : z ∈ T.cuts
  · rw [if_pos a] at this; exact (h this).elim
  · rw [if_neg a] at this; exact ⟨a,this.symm⟩

/-- The roots of the context after the step. -/
lemma step_new (ok : T.Ok) (m : c ∈ T.cuts) (r : Cut T c S') {z : Addr} (a : z ∉ T.cuts)
    (h : T.Γ z ≠ none) : z ∉ S'.cuts ∧ T.Γ z = S'.Γ z := by
  have := congrFun (r.ok ok m).2 z
  unfold State.rest at this
  rw [if_neg a] at this
  by_cases b : z ∈ S'.cuts
  · rw [if_pos b] at this; exact (h this.symm).elim
  · rw [if_neg b] at this; exact ⟨b,this.symm⟩

/-- The components outside the cuts stay. -/
theorem away_step (ok : T.Ok) (m : c ∈ T.cuts) (r : Cut T c S')
    (t : Turn T ⟨S'.Γ,S'.cuts,Y⟩ c D θ g) : away Y S'.cuts = away T.X T.cuts := by
  refine finsum_congr fun z => ?_
  by_cases a : z ∈ T.cuts <;> by_cases b : z ∈ S'.cuts
  · rw [if_pos a,if_pos b]
  · rw [if_pos a,if_neg b]
    refine part_none ?_
    by_contra k
    exact (step_old ok m r b k).1 a
  · rw [if_neg a,if_pos b]
    refine (part_none ?_).symm
    by_contra k
    exact (step_new ok m r a k).1 b
  · rw [if_neg a,if_neg b]
    obtain ⟨f,co⟩ := turn_copy t a b
    cases k : T.Γ z with
    | none =>
      rw [part_none k,part_none]
      by_contra k'
      exact k' ((step_old ok m r b k').2.symm.trans k)
    | some A =>
      rw [part_some k,part_some ((step_new ok m r a (by rw [k]; simp)).2.symm.trans k)]
      exact co.mass

/-- A step of a state without Mix that duplicates nothing gives a state without Mix. -/
theorem Net.step (n : Net T) (m : c ∈ T.cuts) (r : Cut T c S')
    (t : Turn T ⟨S'.Γ,S'.cuts,Y⟩ c D θ g) (li : Y.Lifts Set.univ)
    (lo : ∀ d ∈ S'.cuts, ∀ A, S'.Γ d = some A → Y.Lone d A) : Net ⟨S'.Γ,S'.cuts,Y⟩ := by
  obtain ⟨ok',rest'⟩ := r.ok n.ok m
  have ok : State.Ok ⟨S'.Γ,S'.cuts,Y⟩ := ⟨ok'.cut,ok'.clear⟩
  have wt : S'.weight + 1 = T.weight := r.weight n.ok m
  refine ⟨ok,li,lo,fun z A k => ?_,fun z k => ?_,?_⟩
  · have k : S'.Γ z = some A := k
    change Test Y.C A (ends Y z)
    by_cases b : z ∈ S'.cuts
    · exact (lone_full k (lo z b A k)).test.1
    · obtain ⟨a,e⟩ := step_old n.ok m r b (by rw [k]; simp)
      obtain ⟨f,co⟩ := turn_copy t a b
      exact co.test.mpr (n.fits z A (e.trans k))
  · have k : S'.Γ z ≠ none := k
    change ∃ v, (Y.loc v).1 = z
    by_cases b : z ∈ S'.cuts
    · obtain ⟨A,k⟩ := ok'.cut z b
      obtain ⟨p,a,s⟩ := spot_exists (conj A A.dual)
      obtain ⟨u,e⟩ := (lo z b _ k).all s
      exact ⟨u,by rw [e]⟩
    · obtain ⟨a,e⟩ := step_old n.ok m r b k
      obtain ⟨v,hv⟩ := n.meets z (e ▸ k)
      obtain ⟨f,co⟩ := turn_copy t a b
      obtain ⟨x,rfl⟩ := co.all v (hit_ends.mpr hv)
      exact ⟨x,hit_ends.mp (co.hits.mpr (hit_ends.mpr hv))⟩
  · -- the count
    have ctx := away_step n.ok m r t
    -- the ends that remain
    have tokens : Fintype.card (Token T.X.ι) = Fintype.card {u // D u} + Fintype.card (Token Y.ι) := by
      have e : {u // ¬ D u} ≃ Token Y.ι := Equiv.ofBijective (fun u => g u.1)
        ⟨fun u v e => Subtype.ext (t.inj u.2 v.2 e),fun w =>
          let ⟨u,d,e⟩ := t.sur w; ⟨⟨u,d⟩,e⟩⟩
      rw [← Fintype.card_congr e,Fintype.card_subtype_compl]
      have := Fintype.card_subtype_le D
      omega
    have two_ (κ : Type) [Fintype κ] : Fintype.card (Token κ) = 2 * Fintype.card κ := by
      change Fintype.card (κ × Bool) = _
      rw [Fintype.card_prod,Fintype.card_bool,mul_comm]
    have sz := n.size
    change 2 * Fintype.card Y.ι = 2 + 2 * away Y S'.cuts + S'.weight + S'.cuts.card
    rw [ctx]
    rw [two_,two_] at tokens
    have compound (cuts : S'.cuts = insert (0 :: c) (insert (1 :: c) (T.cuts.erase c))) :
        2 * Fintype.card Y.ι = 2 + 2 * away T.X T.cuts + S'.weight + S'.cuts.card := by
      have none_ : ∀ u, ¬ D u := t.none (b:=false) (by
        change child c false ∈ S'.cuts
        rw [cuts]; simp [child])
      have : Fintype.card {u // D u} = 0 :=
        Fintype.card_eq_zero_iff.mpr ⟨fun u => none_ _ u.2⟩
      have fr := n.ok.fresh m
      have a : (1 :: c) ∉ T.cuts.erase c := fun h =>
        n.ok.live (Finset.mem_of_mem_erase h) fr.high
      have b : (0 :: c) ∉ insert (1 :: c) (T.cuts.erase c) := by
        rw [Finset.mem_insert]
        rintro (h|h)
        · simp at h
        · exact n.ok.live (Finset.mem_of_mem_erase h) fr.low
      have cc := Finset.card_erase_add_one m
      have : S'.cuts.card = T.cuts.card + 1 := by
        rw [cuts,Finset.card_insert_of_notMem b,Finset.card_insert_of_notMem a,cc]
      omega
    cases r with
    | orAnd A B f h out cuts _ => exact compound cuts
    | andOr A B f h out cuts _ => exact compound cuts
    | literal x s side k out cuts _ =>
      obtain ⟨h,l,M⟩ := two n.ok m n.lone k true
      have all_ {u} (e : (T.X.loc u).1 = c) : D u := by
        by_contra d
        obtain ⟨s,e'⟩ := M.flat u e
        rcases t.shape d with ⟨a,_⟩|⟨_,_,_,a,_⟩
        · exact a e
        · rw [e'] at a
          have := congrArg Prod.snd a
          simp at this
      have two' : Fintype.card {u // D u} = 2 := by
        have : (Finset.univ.filter D) = {(h,true),(l,!true)} := by
          ext u
          simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · intro d
            obtain ⟨s,e⟩ := t.flat d
            exact M.only u (by rw [e])
          · rintro (rfl|rfl)
            · exact all_ M.host
            · exact all_ M.guest
        rw [Fintype.card_subtype,this]
        exact Finset.card_pair fun e => M.ne (congrArg Prod.fst e)
      have cc := Finset.card_erase_add_one m
      rw [← cuts] at cc
      omega

end Step

end PWS.LKStar.G12.Mass
