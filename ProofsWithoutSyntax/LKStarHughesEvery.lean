import ProofsWithoutSyntax.LKStarHughesInherit
import ProofsWithoutSyntax.LKStarHughesCopycat
import ProofsWithoutSyntax.LKStarHughesTiming

/-!
# Hughes's results and G8b for Mix-free proofs

Let A be a formula with at least one connective. One of A and Ā is a conjunction. One
input is the identity on A. The other joins the identity on that conjunction to an
axiom e, ē, so its context is F ∧ e, ē. In G8b the token of e stays joined to both halves
of F. The first step of Hughes's procedure splits the conjunction and copies e, and no
later step joins the halves again. So there is no common result, whenever garbage is
collected. At a literal the results agree. Thus collecting before every step gives the
results of G8b for all Mix-free proofs exactly if the cut formula is a literal.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula Graph
open Perm (Addr ASeq PT Val Indep axOp)
open Image (Annals strongProof strong_proves core_strong)
open Atomic (StrongAt)
open Compound.Cell

variable {Γ Δ Ω : ASeq} {c v i j : Addr} {A B F G : Formula}

/-! ## The invariant -/

namespace Linking

variable {X : Linking Γ} {Y : Linking Δ} {o : Bool}

/-- A link with an end in the half x of the first conjunct of v has its other end in the
half x of the conjunction at the cut c, where o is the place of the disjunction. -/
def Tied (X : Linking Γ) (v c : Addr) (o : Bool) : Prop := ∀ (k : X.ι) (r x : Bool) (p : Path),
  X.loc (k,r) = (v,false :: x :: p) → Below c [!o,x] (X.loc (k,!r))

/-- No token at the second conjunct of v has neighbours in both halves of the first. -/
def Halved (X : Linking Γ) (v : Addr) : Prop := ∀ (u a b : Token X.ι) (p q : Path),
  X.loc u = (v,[true]) → X.loc a = (v,false :: false :: p) → X.loc b = (v,false :: true :: q) →
    X.C.Adj u a → ¬ X.C.Adj u b

lemma Halved.inherits (h : X.Halved v) (k : Inherits v X Y) : Y.Halved v := by
  obtain ⟨g,l,e⟩ := k
  intro u a b p q hu ha hb r s
  have at_ {w p} (h : Y.loc w = (v,p)) : (Y.loc w).1 = v := congrArg Prod.fst h
  exact h (g u) (g a) (g b) p q ((l _ (at_ hu)).trans hu) ((l _ (at_ ha)).trans ha)
    ((l _ (at_ hb)).trans hb) (e _ _ (at_ hu) (at_ ha) r) (e _ _ (at_ hu) (at_ hb) s)

lemma Tied.keep (h : X.Tied v c o) (K : Set X.ι) : (X.keep K).Tied v c o :=
  fun k r x p e => h k.val r x p e

lemma Tied.iso {X Y : Linking Γ} (h : X.Tied v c o) (k : X.Iso Y) : Y.Tied v c o := by
  obtain ⟨f,-,l⟩ := k.symm
  intro n r x p e
  have := h (f n) r x p ((l (n,r)).trans e)
  rwa [show X.loc (f n,!r) = Y.loc (n,!r) from l (n,!r)] at this

lemma below_head {x y : Bool} {l : Loc} (h : Below c [x,y] l) : Below c [x] l :=
  ⟨h.1,(show [x] <+: [x,y] from ⟨[y],rfl⟩).trans h.2⟩

/-- The compound step separates the halves. -/
lemma Tied.halved {μ : Type} {ψ : μ → X.ι × Option Bool} (t : X.Tied v c o)
    (h : Y.Shows ((X.table.compound c).pick ψ)) (part : ∀ m, X.table.Part c o (ψ m))
    (a : v ≠ c) (b : ∀ s, v ≠ child c s) : Y.Halved v := by
  obtain ⟨e,loc,adj⟩ := compound_source h a b
  intro u a' b' p q hu ha hb r s
  have at_ {w p} (h : Y.loc w = (v,p)) : (Y.loc w).1 = v := congrArg Prod.fst h
  have m := (adj u a' (at_ hu) r).1.symm.trans (adj u b' (at_ hu) s).1
  have ta := t _ a'.2 false p ((loc _ (at_ ha)).trans ha)
  have tb := t _ b'.2 true q ((loc _ (at_ hb)).trans hb)
  have pa := part (e a'.1)
  have pb := part (e b'.1)
  clear loc adj r s
  revert ta tb pa pb m
  generalize ψ (e a'.1) = x
  generalize ψ (e b'.1) = y
  rintro m ta tb pa pb
  obtain ⟨k,x⟩ := x
  obtain ⟨n,y⟩ := y
  obtain rfl : x = y := m
  rcases x with _|_|_
  · exact pa _ (below_head ta)
  · exact (pb (!b'.2)).2 tb
  · exact (pa (!a'.2)).2 ta

end Linking

open Linking

/-- The place of the disjunction in the cut on A. -/
inductive Side : Formula → Bool → Prop
  | or (A B : Formula) : Side (disj A B) false
  | and (A B : Formula) : Side (conj A B) true

/-- No step joins what the compound step has separated. -/
theorem tied_outcome {S : State} {o : Bool} (ok : S.Ok) (d : Side A o) (one : S.cuts = {c})
    (k : S.Γ c = some (conj A A.dual)) (t : S.X.Tied v c o) (n : S.rest v ≠ none)
    {Z : Annals Ω} (h : Outcome S Z) : (ofAnnals Z).Halved v := by
  have all (T : State) (r : Run S T) : T.Ok ∧ T.rest = S.rest ∧
      ((T.cuts = {c} ∧ T.Γ c = some (conj A A.dual) ∧ T.X.Tied v c o) ∨ T.X.Halved v) := by
    induction r with
    | refl => exact ⟨ok,rfl,.inl ⟨one,k,t⟩⟩
    | @tail T T' _ r ih =>
      obtain ⟨ok,e,h⟩ := ih
      refine ⟨(r.ok ok).1,(r.ok ok).2.trans e,?_⟩
      have n : T.rest v ≠ none := by rwa [e]
      rcases h with ⟨one,k,t⟩|h
      · rcases r with ⟨c',m,r⟩|r
        · rw [one] at m
          obtain rfl := Finset.mem_singleton.mp m
          have m : c' ∈ T.cuts := by rw [one]; exact Finset.mem_singleton_self _
          obtain ⟨a,b⟩ := outside ok m n
          cases d with
          | or B C =>
            exact .inr (t.halved (r.shows_or T.X.table_shows k (ψ:=Subtype.val)
              Subtype.val_injective fun q => ⟨fun p => ⟨⟨q,p⟩,rfl⟩,fun ⟨w,e⟩ => e ▸ w.property⟩).2.2
                Subtype.property a b)
          | and B C =>
            exact .inr (t.halved (r.shows_and T.X.table_shows k (ψ:=Subtype.val)
              Subtype.val_injective fun q => ⟨fun p => ⟨⟨q,p⟩,rfl⟩,fun ⟨w,e⟩ => e ▸ w.property⟩).2.2
                Subtype.property a b)
        · obtain ⟨Θ,K,Y⟩ := T'
          obtain ⟨out,cuts,_,_,iso⟩ := r
          cases out
          exact .inl ⟨cuts.trans one,k,(t.keep _).iso iso⟩
      · exact .inr (h.inherits (r.inherits ok n))
  obtain ⟨T,r,stop,iso⟩ := h
  rcases (all T r).2.2 with ⟨one,_⟩|h
  · rw [stop.1] at one
    exact (Finset.singleton_ne_empty _ one.symm).elim
  · exact h.inherits (.of_iso iso)

/-! ## The inputs -/

namespace Every

/-- The place of the cut formula in the first or second input. -/
abbrev port (s : Bool) : Addr := [if s then 1 else 0]

lemma port_two (s : Bool) : Indep (port s) [2] := by cases s <;> exact ⟨by decide,by decide⟩
lemma port_low (s : Bool) : Indep (port s) [0,3] := by cases s <;> exact ⟨by decide,by decide⟩
lemma port_three (s : Bool) : Indep (port s) [3] := by cases s <;> exact ⟨by decide,by decide⟩
lemma port_four (s : Bool) : Indep (port s) [4] := by cases s <;> exact ⟨by decide,by decide⟩
lemma three_four : Indep [3] [4] := ⟨by decide,by decide⟩

/-- F, F̄ -/
def plain (s : Bool) (F : Formula) : ASeq := axOp (port s) [2] F F.dual

/-- F, F̄ ∧ e, ē -/
def joined (s : Bool) (F : Formula) : ASeq :=
  trio (port s) [3] [4] F (conj F.dual (lit 0 false)) (lit 0 true)

lemma trio_live {α : Type} {r v w z : Addr} {a b c : α} (h : trio r v w a b c z ≠ none) :
    z = r ∨ z = v ∨ z = w := by
  unfold trio at h
  split_ifs at h with h₁ h₂ h₃
  · exact .inl h₁
  · exact .inr (.inl h₂)
  · exact .inr (.inr h₃)
  · exact (h rfl).elim

lemma axOp_live {α : Type} {r v z : Addr} {a b : α} (h : axOp r v a b z ≠ none) :
    z = r ∨ z = v := by
  unfold axOp at h
  split_ifs at h with h₁ h₂
  · exact .inl h₁
  · exact .inr h₂
  · exact (h rfl).elim

lemma incomp_singles {N : ASeq} (h : ∀ z, N z ≠ none → ∃ n, z = [n]) : Perm.Incomp N := by
  intro y z a b s
  obtain ⟨n,rfl⟩ := h y a
  obtain ⟨m,rfl⟩ := h z b
  exact s.eq_of_length rfl

lemma plain_target (s : Bool) (F : Formula) : Compound.Target (plain s F) :=
  ⟨axOp_incomp (port_two s),(Set.toFinite {port s,[2]}).subset fun _ h => axOp_live h⟩

lemma joined_target (s : Bool) (F : Formula) : Compound.Target (joined s F) :=
  ⟨incomp_singles fun z h => by rcases trio_live h with rfl|rfl|rfl <;> exact ⟨_,rfl⟩,
    (Set.toFinite {port s,[3],[4]}).subset fun _ h => trio_live h⟩

lemma plain_proves (s : Bool) (F : Formula) :
    Perm.Proves (copycat (port s) [2] F) (plain s F) :=
  let ⟨w,c,_⟩ := copycat_net F (port_two s)
  ⟨w,c,axOp_incomp (port_two s)⟩

/-- The identity on F. -/
def same (s : Bool) (F : Formula) : Annals (plain s F) := strongProof (plain_proves s F)

lemma same_free (s : Bool) (F : Formula) : StrongAt (same s F) 0 :=
  ⟨_,plain_proves s F,copycat_mixes F _ _,Image.iso_refl _⟩

lemma joined_proves (s : Bool) (F : Formula) :
    Perm.Proves (guard [3] [4] 0 (copycat (port s) [0,3] F)) (joined s F) :=
  let ⟨w,c,_⟩ := copycat_net F (port_low s)
  let ⟨w,c,_⟩ := guard_net (a:=0) (port_three s) (port_four s) three_four w c
  ⟨w,c,(joined_target s F).inc⟩

/-- The identity on F, joined to the axiom e, ē. -/
def user (s : Bool) (F : Formula) : Annals (joined s F) := strongProof (joined_proves s F)

lemma user_free (s : Bool) (F : Formula) : StrongAt (user s F) 0 :=
  ⟨_,joined_proves s F,Nat.add_eq_zero_iff.mpr ⟨copycat_mixes F _ _,rfl⟩,Image.iso_refl _⟩

/-- Names for the links of a derivation. -/
lemma names (t : PT) : ∃ f : t.Wire → ℕ, Function.Injective f := by
  have two {α β : Type} (h : ∃ f : α → ℕ, Function.Injective f)
      (k : ∃ f : β → ℕ, Function.Injective f) : ∃ f : α ⊕ β → ℕ, Function.Injective f := by
    obtain ⟨f,a⟩ := h
    obtain ⟨g,b⟩ := k
    refine ⟨Sum.elim (fun i => 2 * f i) fun i => 2 * g i + 1,?_⟩
    rintro (i|i) (j|j) e <;> simp only [Sum.elim_inl,Sum.elim_inr] at e
    · exact congrArg _ (a (by omega))
    · omega
    · omega
    · exact congrArg _ (b (by omega))
  induction t with
  | ax => exact ⟨fun _ => 0,fun _ _ _ => rfl⟩
  | un r x t ih => exact ih
  | and x t t' i j => exact two i j
  | mix t t' i j => exact two i j

lemma same_lone (s : Bool) (F : Formula) : (ofAnnals (same s F)).Lone (port s) F := by
  obtain ⟨f,inj⟩ := names (copycat (port s) [2] F)
  obtain ⟨-,-,net⟩ := copycat_net F (port_two s)
  obtain ⟨t,t',k,e⟩ := net f
  exact strong_lone (plain_proves s F) inj ((congrFun e _).trans axOp_first)
    (congrArg (fun t => hit ⟨F,t⟩) k.first)

/-- The drawing of the second input. -/
lemma user_net (s : Bool) (F : Formula) : ∃ (f : (guard [3] [4] 0 (copycat (port s) [0,3] F)).Wire
    → ℕ) (t : Tree ℕ F) (t' : Tree ℕ F.dual) (n : ℕ), Function.Injective f ∧ Facing₂ F t t' ∧
      Perm.annotate (guard [3] [4] 0 (copycat (port s) [0,3] F)) f = trio (port s) [3] [4] ⟨F,t⟩
        (Perm.andVal ⟨F.dual,t'⟩ ⟨lit 0 false,(Expansion.one n : Expansion ℕ)⟩)
          ⟨lit 0 true,(Expansion.one n : Expansion ℕ)⟩ := by
  obtain ⟨f,inj⟩ := names (guard [3] [4] 0 (copycat (port s) [0,3] F))
  obtain ⟨w,c,net⟩ := copycat_net F (port_low s)
  obtain ⟨t,t',k,e⟩ := net (f ∘ Sum.inl)
  obtain ⟨-,-,g⟩ := guard_net (a:=0) (port_three s) (port_four s) three_four w c
  exact ⟨f,t,t',_,inj,k,g f t t' e⟩

lemma trio_at {α : Type} {a b c : α} (s : Bool) :
    trio (port s) [3] [4] a b c (port s) = some a ∧ trio (port s) [3] [4] a b c [3] = some b := by
  cases s <;> exact ⟨rfl,rfl⟩

lemma user_lone (s : Bool) (F : Formula) : (ofAnnals (user s F)).Lone (port s) F ∧
    (ofAnnals (user s F)).Lone [3] (conj F.dual (lit 0 false)) := by
  obtain ⟨f,t,t',n,inj,k,e⟩ := user_net s F
  constructor
  · exact strong_lone (joined_proves s F) inj ((congrFun e _).trans (trio_at s).1)
      (congrArg (fun t => hit ⟨F,t⟩) k.first)
  · refine strong_lone (joined_proves s F) inj ((congrFun e _).trans (trio_at s).2) ?_
    refine congrArg (fun t => hit ⟨conj F.dual (lit 0 false),t⟩) ?_
    refine (rename_one (A:=F.dual) (B:=lit 0 false) (fun _ => ()) t'
      (Expansion.one n : Expansion ℕ)).trans ?_
    rw [k.second]
    exact congrArg Expansion.one (Prod.ext rfl (terms_ext (Multiset.map_singleton _ _)))

/-- Every link at a leaf of F̄ has its other end at the same leaf of F. -/
lemma user_mate {s : Bool} {F : Formula} {k : (ofAnnals (user s F)).ι} {r : Bool} {p : Path}
    (h : (ofAnnals (user s F)).loc (k,r) = ([3],false :: p)) :
    (ofAnnals (user s F)).loc (k,!r) = (port s,p) := by
  obtain ⟨f,t,t',n,inj,m,e⟩ := user_net s F
  obtain ⟨φ,d⟩ := picture_drawn (Compound.picture_core (strong_proves (joined_proves s F))
    (core_strong (joined_proves s F).1) inj)
  have low : Perm.annotate (guard [3] [4] 0 (copycat (port s) [0,3] F)) f (port s) =
      (hit ⟨F,t⟩ : Compound.Slot).val := (congrFun e _).trans (trio_at s).1
  have high : Perm.annotate (guard [3] [4] 0 (copycat (port s) [0,3] F)) f [3] =
      (hit (Perm.andVal ⟨F.dual,t'⟩ ⟨lit 0 false,(Expansion.one n : Expansion ℕ)⟩) :
        Compound.Slot).val :=
    (congrFun e _).trans (trio_at s).2
  have a := d.source high h
  have eq : (hit (Perm.andVal ⟨F.dual,t'⟩ ⟨lit 0 false,(Expansion.one n : Expansion ℕ)⟩) :
      Compound.Slot).draw = fork true (extract F.dual t')
        (extract (lit 0 false) (Expansion.one n : Expansion ℕ)) := collect_one _ _
  rw [eq,fork_low] at a
  have b := (m.mate (Ports.flip (φ.symm (k,r)).val) p).mpr (by rwa [Ports.flip_flip])
  have l := d.token (x:=hit ⟨F,t⟩) low b
  have q : φ ⟨Ports.flip (φ.symm (k,r)).val,used_of (x:=hit ⟨F,t⟩) low b⟩ = (k,!r) := by
    have same := (d.link ⟨Ports.flip (φ.symm (k,r)).val,used_of (x:=hit ⟨F,t⟩) low b⟩
      (φ.symm (k,r))).mp rfl
    rw [Equiv.apply_symm_apply] at same
    refine Prod.ext same ?_
    by_contra ne
    have : φ ⟨Ports.flip (φ.symm (k,r)).val,used_of (x:=hit ⟨F,t⟩) low b⟩ = (k,r) :=
      Prod.ext same (by
        generalize (φ _).2 = x at ne ⊢
        cases x <;> cases r <;> simp_all)
    exact Ports.flip_ne _ (congrArg Subtype.val
      (φ.injective (this.trans (φ.apply_symm_apply _).symm)))
  rwa [← q]

/-! ## The cuts -/

/-- F̄, Ḡ ∧ e, ē -/
def outer (F G : Formula) : ASeq :=
  trio [2] [3] [4] F.dual (conj G.dual (lit 0 false)) (lit 0 true)

lemma outer_target (F G : Formula) : Compound.Target (outer F G) :=
  ⟨incomp_singles fun z h => by rcases trio_live h with rfl|rfl|rfl <;> exact ⟨_,rfl⟩,
    (Set.toFinite {[2],[3],[4]}).subset fun _ h => trio_live h⟩

/-- The identity comes first. -/
lemma frame_same (A : Formula) :
    Compound.Frame (plain false A) (joined true A.dual) (outer A A.dual) [0] [1] A where
  first := rfl
  second := rfl
  left := fun {z} n h => by rcases axOp_live h with rfl|rfl <;> first | exact (n rfl).elim | rfl
  right := fun {z} n h => by
    rcases trio_live h with rfl|rfl|rfl <;> first | exact (n rfl).elim | rfl
  apart := fun {z} n h m k => by
    rcases axOp_live h with rfl|rfl
    · exact n rfl
    · exact k rfl
  cover := fun {z} h => by
    rcases trio_live h with rfl|rfl|rfl
    · exact .inl ⟨by decide,fun e => by cases e⟩
    · exact .inr ⟨by decide,fun e => by cases e⟩
    · exact .inr ⟨by decide,fun e => by cases e⟩

/-- The identity comes second. -/
lemma frame_user (A : Formula) :
    Compound.Frame (joined false A) (plain true A.dual) (outer A.dual A) [0] [1] A where
  first := rfl
  second := rfl
  left := fun {z} n h => by
    rcases trio_live h with rfl|rfl|rfl <;> first | exact (n rfl).elim | rfl
  right := fun {z} n h => by rcases axOp_live h with rfl|rfl <;> first | exact (n rfl).elim | rfl
  apart := fun {z} n h m k => by
    rcases axOp_live k with rfl|rfl
    · exact m rfl
    · exact h rfl
  cover := fun {z} h => by
    rcases trio_live h with rfl|rfl|rfl
    · exact .inr ⟨by decide,fun e => by cases e⟩
    · exact .inl ⟨by decide,fun e => by cases e⟩
    · exact .inl ⟨by decide,fun e => by cases e⟩

lemma outer_clear (F G : Formula) : Clear (outer F G) [5] := by
  intro z h e
  rcases trio_live h with rfl|rfl|rfl <;> exact absurd e (by decide)

/-- A result with a single copy of F ∧ e, F compound, is not halved. -/
lemma lone_halved {X : Linking Γ} (h : X.Lone v (conj F (lit 0 false))) {o : Bool} (d : Side F o) :
    ¬ X.Halved v := by
  have halves : ∃ B C, ∀ x p a, Spot (cond x C B) p a → Spot F (x :: p) a := by
    cases d with
    | or B C => exact ⟨B,C,fun x p a s => by cases x <;> exact s⟩
    | and B C => exact ⟨B,C,fun x p a s => by cases x <;> exact s⟩
  obtain ⟨B,C,k⟩ := halves
  obtain ⟨p,a,s⟩ := spot_exists B
  obtain ⟨q,b,t⟩ := spot_exists C
  have s := k false p a s
  have t := k true q b t
  obtain ⟨u,hu⟩ := h.all (p:=[true]) (a:=.pos 0) rfl
  obtain ⟨x,hx⟩ := h.all (p:=false :: false :: p) s
  obtain ⟨y,hy⟩ := h.all (p:=false :: true :: q) t
  intro g
  exact g u x y p q hu hx hy (h.adj hu hx ⟨⟨_,rfl⟩,_,s⟩) (h.adj hu hy ⟨⟨_,rfl⟩,_,t⟩)

lemma Side.dual {o : Bool} (d : Side F o) : Side F.dual !o := by
  cases d with
  | or A B => exact .and _ _
  | and A B => exact .or _ _

/-- The cut of A, Ā with Ā, A ∧ e, ē for a disjunction A. -/
theorem same_apart (d : Side A false) :
    ¬ ∃ Z, Eliminate (frame_same A) (same false A) (user true A.dual) Z ∧
      Compound.Reduce (frame_same A) (same false A) (user true A.dual) Z := by
  rintro ⟨Z,h,r⟩
  have large : Compound.Large Compound.graphs [0] [1] (same false A) (user true A.dual) Z := by
    cases d; exact r
  have one := single_of_lone (X:=same false A) (i:=[0]) rfl (same_lone false A)
  have two := single_of_lone (X:=user true A.dual) (i:=[1]) rfl (user_lone true A.dual).1
  have lone := (large_lone (frame_same A) one two large).2 [3] _ (by decide) rfl
    (user_lone true A.dual).2
  have side : Side A.dual.dual false := by rw [dual_dual]; exact d
  refine lone_halved lone side (tied_outcome (S:=start (frame_same A) (outer_clear _ _)
    (ofAnnals (same false A)) (ofAnnals (user true A.dual))) (c:=[5]) (o:=false)
      (start_ok (outer_clear _ _)) d rfl (cut_at (Ω:=outer A A.dual) (c:=[5]) (A:=A)) ?_ ?_
        ((eliminate_iff (outer_clear _ _)).mp h))
  · rintro (k|k) r x p e
    · change plant [0] [5] false ((ofAnnals (same false A)).loc (k,r)) = _ at e
      refine (?_ : False).elim
      by_cases q : ((ofAnnals (same false A)).loc (k,r)).1 = [0]
      · unfold plant at e
        rw [ite_eq_left q] at e
        cases e
      · rw [plant_off q] at e
        have := ((ofAnnals (same false A)).leaf (k,r)).live
        rw [e] at this
        exact this rfl
    · change plant [1] [5] true ((ofAnnals (user true A.dual)).loc (k,r)) = _ at e
      have q : ((ofAnnals (user true A.dual)).loc (k,r)).1 ≠ [1] := by
        intro q
        unfold plant at e
        rw [ite_eq_left q] at e
        cases e
      rw [plant_off q] at e
      change Below [5] [true,x] (plant [1] [5] true ((ofAnnals (user true A.dual)).loc (k,!r)))
      rw [user_mate e]
      exact ⟨rfl,p,rfl⟩
  · rw [start_rest]; exact fun e => by cases e

/-- The cut of A, Ā ∧ e, ē with Ā, A for a conjunction A. -/
theorem user_apart (d : Side A true) :
    ¬ ∃ Z, Eliminate (frame_user A) (user false A) (same true A.dual) Z ∧
      Compound.Reduce (frame_user A) (user false A) (same true A.dual) Z := by
  rintro ⟨Z,h,r⟩
  have large : Compound.Large Compound.graphs [0] [1] (user false A) (same true A.dual) Z := by
    cases d; exact r
  have one := single_of_lone (X:=user false A) (i:=[0]) rfl (user_lone false A).1
  have two := single_of_lone (X:=same true A.dual) (i:=[1]) rfl (same_lone true A.dual)
  have lone := (large_lone (frame_user A) one two large).1 [3] _ (by decide) rfl
    (user_lone false A).2
  refine lone_halved lone (Side.dual d) (tied_outcome (S:=start (frame_user A) (outer_clear _ _)
    (ofAnnals (user false A)) (ofAnnals (same true A.dual))) (c:=[5]) (o:=true)
      (start_ok (outer_clear _ _)) d rfl (cut_at (Ω:=outer A.dual A) (c:=[5]) (A:=A)) ?_ ?_
        ((eliminate_iff (outer_clear _ _)).mp h))
  · rintro (k|k) r x p e
    · change plant [0] [5] false ((ofAnnals (user false A)).loc (k,r)) = _ at e
      have q : ((ofAnnals (user false A)).loc (k,r)).1 ≠ [0] := by
        intro q
        unfold plant at e
        rw [ite_eq_left q] at e
        cases e
      rw [plant_off q] at e
      change Below [5] [false,x] (plant [0] [5] false ((ofAnnals (user false A)).loc (k,!r)))
      rw [user_mate e]
      exact ⟨rfl,p,rfl⟩
    · change plant [1] [5] true ((ofAnnals (same true A.dual)).loc (k,r)) = _ at e
      refine (?_ : False).elim
      by_cases q : ((ofAnnals (same true A.dual)).loc (k,r)).1 = [1]
      · unfold plant at e
        rw [ite_eq_left q] at e
        cases e
      · rw [plant_off q] at e
        have := ((ofAnnals (same true A.dual)).leaf (k,r)).live
        rw [e] at this
        exact this rfl
  · rw [start_rest]; exact fun e => by cases e

end Every

open Every

/-- For every cut formula with a connective there are two Mix-free proofs for which no
result of Hughes's procedure is a result of G8b, whenever garbage is collected. Both
proofs use the cut formula as a single copy. -/
theorem compound_apart (h : ∀ x s, A ≠ lit x s) : ∃ (Γ Δ Ω : ASeq) (i j : Addr)
    (f : Compound.Frame Γ Δ Ω i j A) (P : Annals Γ) (Q : Annals Δ),
      Compound.Target Γ ∧ Compound.Target Δ ∧ Compound.Target Ω ∧
        StrongAt P 0 ∧ StrongAt Q 0 ∧ Single P i ∧ Single Q j ∧
          ¬ ∃ Z, Eliminate f P Q Z ∧ Compound.Reduce f P Q Z := by
  cases A with
  | lit x s => exact (h x s rfl).elim
  | disj B C =>
    exact ⟨_,_,_,_,_,frame_same _,same _ _,user _ _,plain_target _ _,joined_target _ _,
      outer_target _ _,same_free _ _,user_free _ _,single_of_lone rfl (same_lone false _),
      single_of_lone rfl (user_lone true _).1,same_apart (.or B C)⟩
  | conj B C =>
    exact ⟨_,_,_,_,_,frame_user _,user _ _,same _ _,joined_target _ _,plain_target _ _,
      outer_target _ _,user_free _ _,same_free _ _,single_of_lone rfl (user_lone false _).1,
      single_of_lone rfl (same_lone true _),user_apart (.and B C)⟩

/-- For Mix-free proofs garbage can be collected at any time at a literal cut. -/
theorem early_literal {x : ℕ} {s : Bool} {f : Compound.Frame Γ Δ Ω i j (lit x s)} {P : Annals Γ}
    {Q : Annals Δ} (hP : StrongAt P 0) (hQ : StrongAt Q 0) (h : Clear Ω c) (Z : Annals Ω) :
    EliminateEarly f P Q Z ↔ Eliminate f P Q Z := by
  refine ⟨EliminateEarly.any,fun k => ?_⟩
  have all : ((ofAnnals P).encode (ofAnnals Q) f h).Lifts Set.univ := by
    have := (encode_lifts (X:=ofAnnals P) (Y:=ofAnnals Q) (f:=f) (h:=h) (K:=Set.univ)
      (J:=Set.univ)).mpr ⟨ofAnnals_lifts P,ofAnnals_lifts Q,iff_of_true
        ((ofAnnals_reaches P i).mpr (strongAt_meets hP (by rw [f.first]; simp)))
        ((ofAnnals_reaches Q j).mpr (strongAt_meets hQ (by rw [f.second]; simp)))⟩
    rwa [both_univ] at this
  obtain ⟨K,kept,k⟩ := (eliminate_literal f h).mp k
  have e : K = Set.univ := by
    rcases Relation.ReflTransGen.cases_head kept with e|⟨K',r,_⟩
    · exact e.symm
    · obtain ⟨n,m,b,_⟩ := r
      exact (lifts_iff.mp all n m b).elim
  subst e
  rw [eliminateEarly_literal f h,hub_univ.mpr all]
  exact k

/-- Collecting garbage before every step gives exactly the results of G8b for all Mix-free
proofs with the cut formula A iff A is a literal. -/
theorem early_agrees_iff (A : Formula) :
    (∀ (Γ Δ Ω : ASeq) (i j : Addr) (f : Compound.Frame Γ Δ Ω i j A) (P : Annals Γ) (Q : Annals Δ),
      Compound.Target Γ → Compound.Target Δ → StrongAt P 0 → StrongAt Q 0 →
        ∀ Z, EliminateEarly f P Q Z ↔ Compound.Reduce f P Q Z) ↔ ∃ x s, A = lit x s := by
  constructor
  · intro h
    by_contra n
    push Not at n
    obtain ⟨Γ,Δ,Ω,i,j,f,P,Q,a,b,d,p,q,-,-,no⟩ := compound_apart n
    obtain ⟨Z,r⟩ := eliminateEarly_total f d.fin P Q
    exact no ⟨Z,r.any,(h Γ Δ Ω i j f P Q a b p q Z).mp r⟩
  · rintro ⟨x,s,rfl⟩ Γ Δ Ω i j f P Q a b p q Z
    obtain ⟨c,k⟩ := exists_clear (f.finite a b)
    rw [early_literal p q k Z,mixfree_agreement p q k Z]

end PWS.LKStar.Hughes
