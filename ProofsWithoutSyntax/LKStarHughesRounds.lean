import ProofsWithoutSyntax.LKStarHughesTable
import ProofsWithoutSyntax.LKStarHughesTiming

/-!
# Early runs on tables

If garbage is collected before every reduction, only the hubs matter. So a run
is a sequence of rounds, and each round takes the hub and then one reduction. The hub
of a table is found by evaluation, for contexts with arbitrary formulas. `Hub` follows
all runs of an example, or one run that is chosen.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Image (Annals)
open Perm (Addr ASeq)
open Linking

variable {Γ Ω : ASeq} {κ μ : Type} {A B : Formula} {p q : Path}

/-! ## Rounds -/

/-- One reduction from the hub. -/
def Round (S S' : State) : Prop :=
  ∃ Y : Linking S.Γ, S.X.core.Iso Y ∧ Reduce ⟨S.Γ,S.cuts,Y⟩ S'

/-- An early run is a sequence of rounds, and its result the last hub. -/
theorem Early.rounds {S : State} {Z : Annals Ω} (h : Early S Z) :
    ∃ t, Relation.ReflTransGen Round S t ∧ t.cuts = ∅ ∧ t.X.core.Iso (ofAnnals Z) := by
  obtain ⟨t,r,⟨n,l⟩,i⟩ := h
  induction r using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨t,.refl,n,(core_self l).trans i⟩
  | @head S u st _ ih =>
    obtain ⟨v,r,m,j⟩ := ih
    rcases st with st|⟨l,st⟩
    · have e := st.core
      obtain ⟨Γ,cuts,X⟩ := S
      obtain ⟨Δ,cuts',Y⟩ := u
      obtain ⟨out,same,_⟩ := st
      cases out
      cases same
      rcases Relation.ReflTransGen.cases_head r with rfl|⟨w,⟨W,a,b⟩,r⟩
      · exact ⟨_,.refl,m,e.trans j⟩
      · exact ⟨v,.head ⟨W,e.trans a,b⟩ r,m,j⟩
    · exact ⟨v,.head ⟨S.X,core_self l,st⟩ r,m,j⟩

/-! ## Leaves and conjunctions by evaluation -/

/-- The paths to the leaves. -/
def spots : Formula → List Path
  | .lit _ _ => [[]]
  | .conj A B => (spots A).map (false :: ·) ++ (spots B).map (true :: ·)
  | .disj A B => (spots A).map (false :: ·) ++ (spots B).map (true :: ·)

/-- `Cross` for paths that lead to leaves. -/
def meet : Formula → Path → Path → Bool
  | .conj A B, a :: p, b :: q => if a = b then meet (bif a then B else A) p q else true
  | .disj A B, a :: p, b :: q => if a = b then meet (bif a then B else A) p q else false
  | _, _, _ => false

lemma mem_spots : p ∈ spots A ↔ ∃ a, Spot A p a := by
  induction A generalizing p with
  | lit x s =>
    refine List.mem_singleton.trans ⟨?_,?_⟩
    · rintro rfl; exact ⟨_,rfl⟩
    · rintro ⟨a,h⟩
      cases p with
      | nil => rfl
      | cons => exact h.elim
  | conj A B i j | disj A B i j =>
    simp only [spots,List.mem_append,List.mem_map]
    constructor
    · rintro (⟨q,h,rfl⟩|⟨q,h,rfl⟩)
      · exact i.mp h
      · exact j.mp h
    · rintro ⟨a,h⟩
      rcases p with _|⟨_|_,q⟩
      · exact h.elim
      · exact .inl ⟨q,i.mpr ⟨a,h⟩,rfl⟩
      · exact .inr ⟨q,j.mpr ⟨a,h⟩,rfl⟩

lemma meet_iff (h : ∃ a, Spot A p a) (k : ∃ a, Spot A q a) :
    Cross A p q ↔ meet A p q = true := by
  induction A generalizing p q with
  | lit x s =>
    obtain ⟨a,h⟩ := h
    cases p with
    | nil => exact iff_of_false (fun h => h) (by simp [meet])
    | cons => exact h.elim
  | conj A B i j | disj A B i j =>
    obtain ⟨a,h⟩ := h
    obtain ⟨b,k⟩ := k
    rcases p with _|⟨_|_,p⟩
    · exact h.elim
    all_goals
      rcases q with _|⟨_|_,q⟩
      · exact k.elim
    · exact i ⟨a,h⟩ ⟨b,k⟩
    · first | exact iff_of_true ⟨⟨a,h⟩,b,k⟩ rfl | exact iff_of_false (fun h => h) Bool.false_ne_true
    · first | exact iff_of_true ⟨⟨a,h⟩,b,k⟩ rfl | exact iff_of_false (fun h => h) Bool.false_ne_true
    · exact j ⟨a,h⟩ ⟨b,k⟩

/-! ## The hub of a table -/

namespace Table

variable (T : Table κ) (F : Addr → Formula)

/-- Skew lifting fails at link k among the links K. The roots carry the formulas F. -/
def Bad (K : κ → Prop) (k : κ) : Prop := ∃ b : Bool, ∃ q ∈ spots (F (T.loc (k,b)).1),
  meet (F (T.loc (k,b)).1) (T.loc (k,b)).2 q = true ∧ ∀ v : Token κ, K v.1 →
    T.adj (k,b) v = true → meet (F (T.loc (k,b)).1) (T.loc v).2 q = true

instance [Fintype κ] (K : κ → Prop) [DecidablePred K] : DecidablePred (T.Bad F K) :=
  fun _ => inferInstanceAs (Decidable (∃ _, _))

/-- The links of the list fail one after another among the links P, the last one first. -/
def Dies (P : κ → Prop) : List κ → Prop
  | [] => True
  | k :: l => T.Bad F (fun j => P j ∧ j ∉ l) k ∧ Dies P l

instance decDies [Fintype κ] [DecidableEq κ] (P : κ → Prop) [DecidablePred P] :
    DecidablePred (T.Dies F P)
  | [] => .isTrue trivial
  | _ :: l => @instDecidableAnd _ _ inferInstance (decDies P l)

/-- The links in gone can be deleted one after another, and then the links φ m are
left and none of them fails. -/
def Clean (P : κ → Prop) (φ : μ → κ) (gone : List κ) : Prop :=
  T.Dies F P gone ∧ Function.Injective φ ∧ (∀ k, (P k ∧ k ∉ gone) ↔ ∃ m, φ m = k) ∧
    ∀ m, ¬ T.Bad F (fun k => P k ∧ k ∉ gone) (φ m)

instance [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ] (P : κ → Prop)
    [DecidablePred P] (φ : μ → κ) (gone : List κ) : Decidable (T.Clean F P φ gone) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- Equal entries. -/
def Same (T T' : Table κ) : Prop :=
  (∀ u, T.loc u = T'.loc u) ∧ ∀ u v, T.adj u v = T'.adj u v

instance [Fintype κ] [DecidableEq κ] (T T' : Table κ) : Decidable (T.Same T') :=
  inferInstanceAs (Decidable (_ ∧ _))

end Table

/-- F names the formula at every root. -/
def Forms (Γ : ASeq) (F : Addr → Formula) : Prop := ∀ z A, Γ z = some A → A = F z

namespace Linking

variable {X : Linking Γ} {T : Table κ} {F : Addr → Formula} {P : κ → Prop}

/-- A numbering of the links in P by a table on all of κ. -/
def ShowsOn (X : Linking Γ) (T : Table κ) (P : κ → Prop) : Prop :=
  X.Shows (T.pick (Subtype.val : {k // P k} → κ))

lemma Shows.all (h : X.Shows T) : X.ShowsOn T fun _ => True := by
  obtain ⟨e,a,b⟩ := h
  exact ⟨(Equiv.subtypeUnivEquiv fun _ => trivial).trans e,
    fun u v => a (u.1.val,u.2) (v.1.val,v.2),fun u => b (u.1.val,u.2)⟩

section Numbered

variable {e : {k // P k} ≃ X.ι}

/-- The table entries for the links of X. -/
lemma numbered (adj : ∀ u v, X.C.Adj (e u.1,u.2) (e v.1,v.2) ↔
      (T.pick (Subtype.val : {k // P k} → κ)).adj u v = true)
    (loc : ∀ u, X.loc (e u.1,u.2) = (T.pick (Subtype.val : {k // P k} → κ)).loc u) :
    (∀ u v : Token X.ι, X.C.Adj u v ↔
      T.adj ((e.symm u.1).val,u.2) ((e.symm v.1).val,v.2) = true) ∧
      ∀ u : Token X.ι, X.loc u = T.loc ((e.symm u.1).val,u.2) := by
  constructor
  · intro u v
    have := adj (e.symm u.1,u.2) (e.symm v.1,v.2)
    simp only [e.apply_symm_apply] at this
    exact this
  · intro u
    have := loc (e.symm u.1,u.2)
    simp only [e.apply_symm_apply] at this
    exact this

/-- Failure among the links with Q is read off the table. -/
lemma fails_table (adj : ∀ u v : Token X.ι, X.C.Adj u v ↔
      T.adj ((e.symm u.1).val,u.2) ((e.symm v.1).val,v.2) = true)
    (at_ : ∀ u : Token X.ι, X.loc u = T.loc ((e.symm u.1).val,u.2)) (f : Forms Γ F)
    (Q : κ → Prop) (i : X.ι) : X.Fails {j | Q (e.symm j).val} i ↔
      T.Bad F (fun k => P k ∧ Q k) (e.symm i).val := by
  have form (u : Token X.ι) : Γ (X.loc u).1 = some (F (T.loc ((e.symm u.1).val,u.2)).1) := by
    obtain ⟨A,h,_⟩ := X.leaf u
    rw [h,← at_ u,f _ A h]
  have leaf (u : Token X.ι) : ∃ a, Spot (F (T.loc ((e.symm u.1).val,u.2)).1)
      (T.loc ((e.symm u.1).val,u.2)).2 a := by
    obtain ⟨A,h,k⟩ := X.leaf u
    rw [form] at h
    rw [Option.some.inj h,← at_ u]
    exact ⟨_,k⟩
  have near {b : Bool} {v : Token X.ι} (a : X.C.Adj (i,b) v) :
      (X.loc v).1 = (X.loc (i,b)).1 := (X.hom a).1.symm
  constructor
  · rintro ⟨b,y,r,g⟩
    have r := (raw_at (form (i,b))).mp r
    refine ⟨b,y.2,mem_spots.mpr (cross_spots r.2).2,?_,?_⟩
    · refine (meet_iff (leaf (i,b)) (cross_spots r.2).2).mp ?_
      have := r.2
      rwa [at_ (i,b)] at this
    · rintro ⟨k,c⟩ ⟨m,n⟩ a
      have a : X.C.Adj (i,b) (e ⟨k,m⟩,c) := by rw [adj]; simpa using a
      have n : Q (e.symm (e ⟨k,m⟩)).val := by simpa using n
      have o := g (e ⟨k,m⟩,c) n a
      have same : (T.loc (k,c)).1 = (T.loc ((e.symm i).val,b)).1 := by
        have := near a
        rw [at_,at_ (i,b)] at this
        simpa using this
      have l := leaf (e ⟨k,m⟩,c)
      have o := (raw_at (form _)).mp o
      rw [at_] at o
      simp only [e.symm_apply_apply] at o l
      rw [same] at l
      rw [same] at o
      exact (meet_iff l (cross_spots r.2).2).mp o.2
  · rintro ⟨b,q,m,r,g⟩
    have m := mem_spots.mp m
    refine ⟨b,((X.loc (i,b)).1,q),?_,?_⟩
    · refine (raw_at (form (i,b))).mpr ⟨rfl,?_⟩
      rw [at_ (i,b)]
      exact (meet_iff (leaf (i,b)) m).mpr r
    · rintro ⟨j,c⟩ n a
      have o := g ((e.symm j).val,c) ⟨(e.symm j).property,n⟩ ((adj _ _).mp a)
      have same : (T.loc ((e.symm j).val,c)).1 = (T.loc ((e.symm i).val,b)).1 := by
        have := near a
        rwa [at_,at_ (i,b)] at this
      have l := leaf (j,c)
      refine (raw_at (form _)).mpr ⟨near a,?_⟩
      rw [at_]
      change ∃ a, Spot (F (T.loc ((e.symm j).val,c)).1) _ a at l
      change Cross (F (T.loc ((e.symm j).val,c)).1) _ _
      rw [same] at l ⊢
      exact (meet_iff l m).mpr o

end Numbered

/-- The hub read off a table. -/
theorem ShowsOn.core (h : X.ShowsOn T P) (f : Forms Γ F) {φ : μ → κ} {gone : List κ}
    (c : T.Clean F P φ gone) : X.core.Shows (T.pick φ) := by
  obtain ⟨out,inj,all,live⟩ := c
  obtain ⟨e,adj,loc⟩ := h
  obtain ⟨adj,at_⟩ := numbered adj loc
  have key := fails_table adj at_ f
  have dead : ∀ l : List κ, T.Dies F P l → X.hub ⊆ {j | (e.symm j).val ∉ l} := by
    intro l
    induction l with
    | nil => exact fun _ _ _ => List.not_mem_nil
    | cons k l ih =>
      rintro ⟨b,d⟩ j m n
      rcases List.mem_cons.mp n with n|n
      · subst n
        exact lifts_iff.mp X.lifts_hub j m (((key (· ∉ l) j).mpr b).mono (ih d))
      · exact ih d m n
  have hub : X.hub = {j | (e.symm j).val ∉ gone} := by
    refine Set.Subset.antisymm (dead gone out) (Lifts.sub_hub (lifts_iff.mpr fun j m g => ?_))
    obtain ⟨n,h⟩ := (all (e.symm j).val).mp ⟨(e.symm j).property,m⟩
    exact live n (h ▸ (key (· ∉ gone) j).mp g)
  have ok (m : μ) : P (φ m) ∧ φ m ∉ gone := (all _).mpr ⟨m,rfl⟩
  have mem (m : μ) : e ⟨φ m,(ok m).1⟩ ∈ X.hub := by
    rw [hub]
    change (e.symm (e _)).val ∉ gone
    rw [e.symm_apply_apply]
    exact (ok m).2
  let g (m : μ) : X.core.ι := ⟨e ⟨φ m,(ok m).1⟩,mem m⟩
  have bij : Function.Bijective g := by
    constructor
    · intro m n h
      exact inj (congrArg Subtype.val (e.injective (congrArg Subtype.val h)))
    · rintro ⟨j,m⟩
      rw [hub] at m
      obtain ⟨n,h⟩ := (all (e.symm j).val).mp ⟨(e.symm j).property,m⟩
      refine ⟨n,Subtype.ext ?_⟩
      change e ⟨φ n,_⟩ = j
      rw [← e.apply_symm_apply j]
      exact congrArg e (Subtype.ext h)
  refine ⟨Equiv.ofBijective g bij,fun u v => ?_,fun u => ?_⟩
  · change X.C.Adj (e _,_) (e _,_) ↔ _
    rw [adj]
    simp only [e.symm_apply_apply]
    rfl
  · change X.loc (e _,_) = _
    rw [at_]
    simp only [e.symm_apply_apply]
    rfl

/-- If no link of the table fails, the coupling lifts. -/
theorem Shows.lifts (h : X.Shows T) (f : Forms Γ F) (live : ∀ k, ¬ T.Bad F (fun _ => True) k) :
    X.Lifts Set.univ := by
  obtain ⟨e,adj,loc⟩ := h.all
  obtain ⟨adj,at_⟩ := numbered adj loc
  refine lifts_iff.mpr fun i _ g => live (e.symm i).val ?_
  have := (fails_table adj at_ f (fun _ => True) i).mp (g.mono (Set.subset_univ _))
  simpa only [and_self] using this

/-- Two tables with the same entries. -/
lemma Shows.same {T' : Table κ} (h : X.Shows T) (s : T.Same T') : X.Shows T' := by
  obtain ⟨e,p,q⟩ := h
  exact ⟨e,fun u v => (p u v).trans (by rw [s.2]),fun u => (q u).trans (s.1 u)⟩

end Linking

/-! ## Couplings from tables -/

/-- If every link has an end whose neighbours have smaller rank, no union of links
induces a matching. -/
lemma nice_of_rank {C : SimpleGraph (Token κ)} (rank : κ → ℕ)
    (h : ∀ k, ∃ b, ∀ v : Token κ, C.Adj (k,b) v → rank v.1 < rank k) : IsNice C (wireColour κ) := by
  refine ⟨fun u => ?_,fun U all m => ?_⟩
  · rw [wire_class,Set.ncard_pair (by simp)]
  · obtain ⟨⟨u,m⟩,next⟩ := m
    have none : ∀ n, ∀ u ∈ U, rank u.1 = n → False := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro u m e
        obtain ⟨b,k⟩ := h u.1
        obtain ⟨v,⟨n,a⟩,_⟩ := next (u.1,b) ((all u m).2 (show u.1 = (u.1,b).1 from rfl))
        exact ih _ (e ▸ k v a) v n rfl
    exact none _ u m rfl

/-- The conditions on a coupling, for evaluation. -/
structure Table.Fits (T : Table κ) (F : Addr → Formula) (name rank : κ → ℕ) : Prop where
  leaf : ∀ u, Spot (F (T.loc u).1) (T.loc u).2 (Graph.litLabel name u)
  symm : ∀ u v, T.adj u v = true → T.adj v u = true
  hom : ∀ u v, T.adj u v = true → (T.loc u).1 = (T.loc v).1 ∧
    meet (F (T.loc u).1) (T.loc u).2 (T.loc v).2 = true
  p4 : ∀ a b c d, T.adj a b = true → T.adj b c = true → T.adj c d = true →
    T.adj a c = true ∨ T.adj a d = true ∨ T.adj b d = true
  col : ∀ k b c, T.adj (k,b) (k,c) = false
  nice : ∀ k, ∃ b, ∀ v, T.adj (k,b) v = true → rank v.1 < rank k

/-- A coupling from a table. -/
def Table.linking [Fintype κ] {T : Table κ} {F : Addr → Formula} {name rank : κ → ℕ}
    (h : T.Fits F name rank) (form : ∀ u, Γ (T.loc u).1 = some (F (T.loc u).1)) : Linking Γ where
  ι := κ
  C := ⟨fun u v => T.adj u v = true,⟨h.symm⟩,⟨fun u a => by
    rw [h.col u.1 u.2 u.2] at a; cases a⟩⟩
  loc := T.loc
  name := name
  leaf := fun u => ⟨_,form u,h.leaf u⟩
  hom := fun {u v} a => by
    obtain ⟨e,m⟩ := h.hom u v a
    refine (raw_at (form u)).mpr ⟨e,(meet_iff ⟨_,h.leaf u⟩ ?_).mpr m⟩
    rw [e]; exact ⟨_,h.leaf v⟩
  p4 := fun a b c d ⟨p,q,r,x,y,z⟩ => (h.p4 a b c d p q r).elim x fun k => k.elim y z
  col := fun u v (e : u.1 = v.1) (a : T.adj u v = true) => by
    obtain ⟨k,b⟩ := u
    obtain ⟨l,c⟩ := v
    cases e
    rw [h.col] at a; cases a
  nice := nice_of_rank rank h.nice

lemma Table.linking_shows [Fintype κ] {T : Table κ} {F : Addr → Formula} {name rank : κ → ℕ}
    (h : T.Fits F name rank) (form : ∀ u, Γ (T.loc u).1 = some (F (T.loc u).1)) :
    (Table.linking h form).Shows T :=
  ⟨Equiv.refl _,fun _ _ => Iff.rfl,fun _ => rfl⟩

/-! ## Runs on tables -/

/-- The table of ⟨X ⩓ Y⟩. The cut formula lies at i on the left and at j on the right. -/
def Table.encode (T : Table κ) (T' : Table μ) (i j c : Addr) : Table (κ ⊕ μ) where
  loc
    | (.inl k,b) => if (T.loc (k,b)).1 = i then (c,false :: (T.loc (k,b)).2) else T.loc (k,b)
    | (.inr k,b) => if (T'.loc (k,b)).1 = j then (c,true :: (T'.loc (k,b)).2) else T'.loc (k,b)
  adj
    | (.inl k,b),(.inl l,d) => T.adj (k,b) (l,d)
    | (.inl k,b),(.inr l,d) => decide ((T.loc (k,b)).1 = i ∧ (T'.loc (l,d)).1 = j)
    | (.inr l,d),(.inl k,b) => decide ((T.loc (k,b)).1 = i ∧ (T'.loc (l,d)).1 = j)
    | (.inr k,b),(.inr l,d) => T'.adj (k,b) (l,d)

theorem Linking.Shows.encode {Δ : ASeq} {X : Linking Γ} {Y : Linking Δ} {T : Table κ}
    {T' : Table μ} {i j c : Addr} (h : X.Shows T) (h' : Y.Shows T')
    (f : Compound.Frame Γ Δ Ω i j A) (k : Clear Ω c) :
    (X.encode Y f k).Shows (T.encode T' i j c) := by
  obtain ⟨e,a,p⟩ := h
  obtain ⟨g,b,q⟩ := h'
  have near (k l s t) : (X.loc (e k,s)).1 = i ∧ (Y.loc (g l,t)).1 = j ↔
      decide ((T.loc (k,s)).1 = i ∧ (T'.loc (l,t)).1 = j) = true := by
    rw [p (k,s),q (l,t)]
    exact ⟨fun h => decide_eq_true h,of_decide_eq_true⟩
  refine ⟨Equiv.sumCongr e g,?_,?_⟩
  · rintro ⟨k|k,s⟩ ⟨l|l,t⟩
    · exact a (k,s) (l,t)
    · exact near k l s t
    · exact near l k t s
    · exact b (k,s) (l,t)
  · rintro ⟨k|k,s⟩
    · change plant i c false (X.loc (e k,s)) = _
      rw [p (k,s)]; rfl
    · change plant j c true (Y.loc (g k,s)) = _
      rw [q (k,s)]; rfl

/-- The pending cuts, the formulas and the hub of a state. -/
structure Hub (F : Addr → Formula) (K : Finset Addr) (T : Table κ) (S : State) : Prop where
  cuts : S.cuts = K
  roots : ∀ c ∈ K, S.Γ c = some (F c)
  forms : Forms S.Γ F
  table : S.X.core.Shows T

namespace Hub

variable {S S' : State} {F : Addr → Formula} {K : Finset Addr} {T T' : Table κ} {c : Addr}
  {x : ℕ} {s o : Bool} {Y : Linking S.Γ}

lemma same (h : Hub F K T S) (e : T.Same T') : Hub F K T' S :=
  ⟨h.cuts,h.roots,h.forms,h.table.same e⟩

/-- The hub of an encoding. -/
theorem start {Δ : ASeq} {i j : Addr} {P : Annals Γ} {Q : Annals Δ} {T' : Table μ}
    {f : Compound.Frame Γ Δ Ω i j A} (k : Clear Ω c) (h : (ofAnnals P).Shows T)
    (h' : (ofAnnals Q).Shows T') (meets : Meets P i ↔ Meets Q j) (forms : Forms Ω F)
    (e : F c = conj A A.dual) :
    Hub F {c} (T.encode T' i j c) (start f k (ofAnnals P) (ofAnnals Q)) := by
  have at_ : cutTarget Ω c A c = some (F c) := cut_at.trans (congrArg some e.symm)
  have l : (Hughes.start f k (ofAnnals P) (ofAnnals Q)).X.Lifts Set.univ := by
    obtain ⟨W,e⟩ := (encoding_proof (f:=f) k P Q).mpr meets
    exact e.lifts.mp (ofAnnals_lifts W)
  refine ⟨rfl,fun d m => ?_,fun z B b => ?_,(h.encode h' f k).iso (core_self l).symm⟩
  · rw [Finset.mem_singleton.mp m]; exact at_
  · by_cases e : z = c
    · subst e; exact Option.some.inj (b.symm.trans at_)
    · exact forms z B ((cut_off e).symm.trans b)

lemma after_literal [DecidableEq κ] (h : Hub F K T S) (a : S'.Γ = Function.update S.Γ c none)
    (b : S'.cuts = S.cuts.erase c) (d : S'.X.ShowsOn (T.literal c) (T.Slot c s))
    {φ : μ → κ ⊕ κ × κ} {gone : List (κ ⊕ κ × κ)}
    (l : (T.literal c).Clean F (T.Slot c s) φ gone) :
    Hub F (K.erase c) ((T.literal c).pick φ) S' := by
  have f : Forms S'.Γ F := by
    intro z A k
    rw [a] at k
    by_cases e : z = c
    · subst e; simp at k
    · rw [Function.update_of_ne e] at k; exact h.forms z A k
  refine ⟨by rw [b,h.cuts],fun d m => ?_,f,d.core f l⟩
  rw [a,Function.update_of_ne (Finset.ne_of_mem_erase m)]
  exact h.roots d (Finset.mem_of_mem_erase m)

lemma after_compound (h : Hub F K T S) (e : F (0 :: c) = conj A A.dual)
    (e' : F (1 :: c) = conj B B.dual) (a : S'.Γ = split S.Γ c (conj A A.dual) (conj B B.dual))
    (b : S'.cuts = insert (0 :: c) (insert (1 :: c) (S.cuts.erase c)))
    (g : ∀ d ∈ K, d ≠ c → d ≠ 0 :: c ∧ d ≠ 1 :: c)
    (d : S'.X.ShowsOn (T.compound c) (T.Part c o)) {φ : μ → κ × Option Bool}
    {gone : List (κ × Option Bool)} (l : (T.compound c).Clean F (T.Part c o) φ gone) :
    Hub F (insert (0 :: c) (insert (1 :: c) (K.erase c))) ((T.compound c).pick φ) S' := by
  have f : Forms S'.Γ F := by
    intro z C k
    rw [a] at k
    by_cases n : z = c
    · subst n; simp at k
    by_cases n₀ : z = 0 :: c
    · subst n₀; rw [split_low] at k; exact (Option.some.inj k).symm.trans e.symm
    by_cases n₁ : z = 1 :: c
    · subst n₁; rw [split_high] at k; exact (Option.some.inj k).symm.trans e'.symm
    rw [split_off n ⟨n₀,n₁⟩] at k
    exact h.forms z C k
  refine ⟨by rw [b,h.cuts],fun d m => ?_,f,d.core f l⟩
  rw [a]
  rcases Finset.mem_insert.mp m with rfl|m
  · exact split_low.trans (congrArg some e.symm)
  rcases Finset.mem_insert.mp m with rfl|m
  · exact split_high.trans (congrArg some e'.symm)
  · obtain ⟨n,m⟩ := Finset.mem_erase.mp m
    rw [split_off n (g d m n)]
    exact h.roots d m

/-- Every round reduces a pending cut of the hub. -/
lemma round (h : Hub F K T S) (r : Round S S') :
    ∃ c ∈ K, ∃ Y : Linking S.Γ, S.X.core.Iso Y ∧ Cut ⟨S.Γ,S.cuts,Y⟩ c S' := by
  obtain ⟨Y,i,c,m,r⟩ := r
  change c ∈ S.cuts at m
  exact ⟨c,h.cuts ▸ m,Y,i,r⟩

lemma chosen {P : κ → Prop} (q : κ) : P q ↔ ∃ m : {k // P k}, m.val = q :=
  ⟨fun h => ⟨⟨q,h⟩,rfl⟩,fun ⟨m,e⟩ => e ▸ m.property⟩

/-- A round at a literal cut keeps one of the two sides. -/
theorem literal [DecidableEq κ] (h : Hub F K T S) (i : S.X.core.Iso Y)
    (r : Cut ⟨S.Γ,S.cuts,Y⟩ c S') (m : c ∈ K) (e : F c = conj (lit x s) (lit x !s)) :
    ∃ side : Bool, ∀ {μ : Type} {φ : μ → κ ⊕ κ × κ} {gone : List (κ ⊕ κ × κ)},
      (T.literal c).Clean F (T.Slot c (cond side (!s) s)) φ gone →
        Hub F (K.erase c) ((T.literal c).pick φ) S' := by
  obtain ⟨a,b,side,d⟩ := r.shows_literal (h.table.iso i) ((h.roots c m).trans (congrArg some e))
  have d : S'.X.ShowsOn (T.literal c) (T.Slot c (cond side (!s) s)) :=
    d Subtype.val_injective chosen
  exact ⟨side,h.after_literal a b d⟩

/-- A round at a cut with the disjunction on the left. -/
theorem or (h : Hub F K T S) (i : S.X.core.Iso Y) (r : Cut ⟨S.Γ,S.cuts,Y⟩ c S') (m : c ∈ K)
    (e : F c = conj (disj A B) (conj A.dual B.dual)) (low : F (0 :: c) = conj A A.dual)
    (high : F (1 :: c) = conj B B.dual) (g : ∀ d ∈ K, d ≠ c → d ≠ 0 :: c ∧ d ≠ 1 :: c)
    {φ : μ → κ × Option Bool} {gone : List (κ × Option Bool)}
    (l : (T.compound c).Clean F (T.Part c false) φ gone) :
    Hub F (insert (0 :: c) (insert (1 :: c) (K.erase c))) ((T.compound c).pick φ) S' := by
  obtain ⟨a,b,d⟩ := r.shows_or (h.table.iso i) ((h.roots c m).trans (congrArg some e))
    Subtype.val_injective chosen
  exact h.after_compound low high a b g d l

/-- A round at a cut with the conjunction on the left. -/
theorem and (h : Hub F K T S) (i : S.X.core.Iso Y) (r : Cut ⟨S.Γ,S.cuts,Y⟩ c S') (m : c ∈ K)
    (e : F c = conj (conj A B) (disj A.dual B.dual)) (low : F (0 :: c) = conj A A.dual)
    (high : F (1 :: c) = conj B B.dual) (g : ∀ d ∈ K, d ≠ c → d ≠ 0 :: c ∧ d ≠ 1 :: c)
    {φ : μ → κ × Option Bool} {gone : List (κ × Option Bool)}
    (l : (T.compound c).Clean F (T.Part c true) φ gone) :
    Hub F (insert (0 :: c) (insert (1 :: c) (K.erase c))) ((T.compound c).pick φ) S' := by
  obtain ⟨a,b,d⟩ := r.shows_and (h.table.iso i) ((h.roots c m).trans (congrArg some e))
    Subtype.val_injective chosen
  exact h.after_compound low high a b g d l

/-! ## One chosen run -/

/-- Garbage collection reaches the hub. -/
lemma collects (S : State) : ∃ Y : Linking S.Γ, S.X.core.Iso Y ∧
    Relation.ReflTransGen Eager S ⟨S.Γ,S.cuts,Y⟩ := by
  obtain ⟨Y,e,r⟩ := kept_run (S:=S) (collects_from (Set.subset_univ S.X.hub))
  exact ⟨Y,e,Relation.ReflTransGen.mono (p:=Eager) (fun _ _ => Or.inl) _ _ r⟩

/-- One round at a literal cut, with a chosen side. -/
theorem choose_literal [DecidableEq κ] (h : Hub F K T S) (m : c ∈ K)
    (e : F c = conj (lit x s) (lit x !s)) (side : Bool) {φ : μ → κ ⊕ κ × κ}
    {gone : List (κ ⊕ κ × κ)} (l : (T.literal c).Clean F (T.Slot c (cond side (!s) s)) φ gone) :
    ∃ S', Relation.ReflTransGen Eager S S' ∧ Hub F (K.erase c) ((T.literal c).pick φ) S' := by
  obtain ⟨Y,i,r⟩ := collects S
  have k := (h.roots c m).trans (congrArg some e)
  let t : State := ⟨_,S.cuts.erase c,Y.literal k side⟩
  have d : t.X.ShowsOn (T.literal c) (T.Slot c (cond side (!s) s)) :=
    (h.table.iso i).literal k side Subtype.val_injective chosen
  exact ⟨t,r.tail (.inr ⟨i.lifts.mp S.X.core_lifts,c,h.cuts.symm ▸ m,
    .literal x s side k rfl rfl (.refl _)⟩),h.after_literal rfl rfl d l⟩

/-- One round at a cut with the disjunction on the left. -/
theorem choose_or (h : Hub F K T S) (ok : S.Ok) (m : c ∈ K)
    (e : F c = conj (disj A B) (conj A.dual B.dual)) (low : F (0 :: c) = conj A A.dual)
    (high : F (1 :: c) = conj B B.dual) (g : ∀ d ∈ K, d ≠ c → d ≠ 0 :: c ∧ d ≠ 1 :: c)
    {φ : μ → κ × Option Bool} {gone : List (κ × Option Bool)}
    (l : (T.compound c).Clean F (T.Part c false) φ gone) :
    ∃ S', Relation.ReflTransGen Eager S S' ∧
      Hub F (insert (0 :: c) (insert (1 :: c) (K.erase c))) ((T.compound c).pick φ) S' := by
  obtain ⟨Y,i,r⟩ := collects S
  have k := (h.roots c m).trans (congrArg some e)
  have n : c ∈ S.cuts := h.cuts.symm ▸ m
  let t : State := ⟨_,insert (0 :: c) (insert (1 :: c) (S.cuts.erase c)),
    Y.reduceOr (ok.fresh n) k⟩
  have d : t.X.ShowsOn (T.compound c) (T.Part c false) :=
    (h.table.iso i).reduceOr (ok.fresh n) k Subtype.val_injective chosen
  exact ⟨t,r.tail (.inr ⟨i.lifts.mp S.X.core_lifts,c,n,
    .orAnd A B (ok.fresh n) k rfl rfl (.refl _)⟩),h.after_compound low high rfl rfl g d l⟩

/-- One round at a cut with the conjunction on the left. -/
theorem choose_and (h : Hub F K T S) (ok : S.Ok) (m : c ∈ K)
    (e : F c = conj (conj A B) (disj A.dual B.dual)) (low : F (0 :: c) = conj A A.dual)
    (high : F (1 :: c) = conj B B.dual) (g : ∀ d ∈ K, d ≠ c → d ≠ 0 :: c ∧ d ≠ 1 :: c)
    {φ : μ → κ × Option Bool} {gone : List (κ × Option Bool)}
    (l : (T.compound c).Clean F (T.Part c true) φ gone) :
    ∃ S', Relation.ReflTransGen Eager S S' ∧
      Hub F (insert (0 :: c) (insert (1 :: c) (K.erase c))) ((T.compound c).pick φ) S' := by
  obtain ⟨Y,i,r⟩ := collects S
  have k := (h.roots c m).trans (congrArg some e)
  have n : c ∈ S.cuts := h.cuts.symm ▸ m
  let t : State := ⟨_,insert (0 :: c) (insert (1 :: c) (S.cuts.erase c)),
    Y.reduceAnd (ok.fresh n) k⟩
  have d : t.X.ShowsOn (T.compound c) (T.Part c true) :=
    (h.table.iso i).reduceAnd (ok.fresh n) k Subtype.val_injective chosen
  exact ⟨t,r.tail (.inr ⟨i.lifts.mp S.X.core_lifts,c,n,
    .andOr A B (ok.fresh n) k rfl rfl (.refl _)⟩),h.after_compound low high rfl rfl g d l⟩

/-- Without pending cuts the hub is a result of the run. -/
theorem result (h : Hub F ∅ T S') (r : Relation.ReflTransGen Eager S S') (ok : S.Ok)
    (lax : S.X.Lax) (e : S.rest = Ω) : ∃ Z : Annals Ω, Early S Z ∧ (ofAnnals Z).Shows T := by
  obtain ⟨u,q,_,b,lift,g⟩ := collect_run S'
  have q := r.trans (Relation.ReflTransGen.mono (p:=Eager) (fun _ _ => Or.inl) _ _ q)
  obtain ⟨_,rest,lax⟩ := Run.sound
    (Relation.ReflTransGen.mono (p:=Step) (fun _ _ => Eager.step) _ _ q) ok lax
  have none : u.cuts = ∅ := b.trans h.cuts
  obtain rfl : u.Γ = Ω := (State.rest_empty none).symm.trans (rest.trans e)
  obtain ⟨n,_⟩ := lax
  have k := (ofAnnals_proof u.X ⟨n⟩ lift).symm
  exact ⟨u.X.proof ⟨n⟩ lift,⟨u,q,⟨none,lift⟩,k⟩,h.table.iso (g.trans k)⟩

end Hub

end PWS.LKStar.Hughes
