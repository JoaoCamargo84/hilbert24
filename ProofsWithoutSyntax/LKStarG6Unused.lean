import ProofsWithoutSyntax.LKStarG6Brackets

namespace PWS.LKStar.Image

open PWS.LKStar.Formula Graph
open Perm (Addr ASeq)
open Weak (Site FG)

namespace Examples

abbrev N := lit 0 true
abbrev extra : Seq := [P,N,Q]
abbrev inside : Seq := [disj P Q,N]

/-- A single axiom mapped into two specified isolated leaves. -/
def pair {Δ : Seq} (f : Bool → (seqGraph Δ).V)
    (hp : (seqGraph Δ).label (f false) = .pos 0)
    (hn : (seqGraph Δ).label (f true) = .neg 0)
    (iso : ∀ b y, ¬ (seqGraph Δ).G.Adj (f b) y) : Listed Δ where
  W := Token Unit
  C := ⊥
  colouring := wireColour Unit
  h := fun x => f x.2
  isCograph := ⟨⟨((),false)⟩,fun _ _ _ _ _ h => h.1⟩
  isColouring := fun _ _ _ h => h
  isNice := by
    constructor
    · intro x
      rw [wire_class,Set.ncard_pair (by simp)]
    · rintro S _ ⟨⟨x,m⟩,n⟩
      obtain ⟨_,⟨_,e⟩,_⟩ := n x m
      exact e
  isSkewFibration := ⟨fun _ _ h => False.elim h,fun _ _ m => (iso _ _ m).elim⟩
  axiomatic := fun u => .inr ⟨(u.1,false),(u.1,true),by simp,wire_class u,0,.inl ⟨hp,hn⟩⟩

def topPair : Listed extra :=
  pair (Δ := extra) (fun b => if b then Sum.inr (Sum.inl ()) else Sum.inl ()) rfl rfl (by
    rintro (_|_) (⟨⟩|(⟨⟩|x)) h <;> first | exact h | exact (seqGraph extra).G.irrefl h)

def innerPair : Listed inside :=
  pair (Δ := inside) (fun b => if b then Sum.inr (Sum.inl ()) else Sum.inl (Sum.inl ())) rfl rfl (by
    rintro (_|_) ((⟨⟩|⟨⟩)|(⟨⟩|x)) h <;> first | exact h | exact (seqGraph inside).G.irrefl h)

lemma extra_slot {z : Addr} (m : listTarget extra z ≠ none) :
    z = [0] ∨ z = [1] ∨ z = [2] := by
  have r := ((slots_enum (Δ := extra) (Perm.roots_length _)
    (Perm.nice_roots _).nodup).2 z).mpr m
  change z ∈ ([[0],[1],[2]] : List Addr) at r
  simpa only [List.mem_cons,List.not_mem_nil,or_false] using r

lemma extra_finite : (rootsOf (listTarget extra)).Finite :=
  (List.finite_toSet (Perm.roots extra.length)).subset
    (fun z m => ((slots_enum (Δ := extra) (Perm.roots_length _)
      (Perm.nice_roots _).nodup).2 z).mpr m)

lemma extra_ok : ListJoinOK topPair := by
  intro z A m
  rcases extra_slot (show listTarget extra z ≠ none from by simp [m]) with rfl|rfl|rfl
  · have eq : some P = some A := m
    obtain rfl := Option.some.inj eq
    trivial
  · have eq : some N = some A := m
    obtain rfl := Option.some.inj eq
    trivial
  · have eq : some Q = some A := m
    obtain rfl := Option.some.inj eq
    trivial

lemma extra_missed : ¬ ListCovers topPair := by
  intro cover
  obtain ⟨x,k⟩ := cover [2] (by exact Option.some_ne_none Q)
  change Token Unit at x
  rcases x with ⟨_,_|_⟩
  · have e : ([0] : Addr) = [2] := k
    contradiction
  · have e : ([1] : Addr) = [2] := k
    contradiction

theorem unused_root_rejected :
    ¬ ∃ p : Deriv extra, topPair.toData.Iso (toCombinatorialProof p).toData :=
  fun w => extra_missed ((list_image_iff _).mp w).1

theorem unused_root_rejected_at :
    ¬ ∃ (t : Perm.PT) (h : Perm.Proves t (listTarget extra)),
        (address topPair).toData.Iso (strongProof h).toData :=
  fun w => extra_missed ((strong_image_iff (list_incomp _) _).mp w).1

theorem unused_root_weak :
    ∃ (p : Weak.WPT) (h : Weak.WProves p (listTarget extra)),
        (address topPair).toData.Iso (Weak.toCombinatorialProof h).toData :=
  (weak_image_iff (list_incomp _) extra_finite _).mpr extra_ok

theorem unused_root_full :
    ∃ (p : Weak.Full.FPT) (hp : Weak.Full.FProves p (listTarget extra)) (op : p.Ordinary),
        (address topPair).toData.Iso (Weak.Full.toCombinatorialProof hp op).toData :=
  (full_image_iff (list_incomp _) extra_finite _).mpr extra_ok

lemma inside_slot {z : Addr} (m : listTarget inside z ≠ none) :
    z = [0] ∨ z = [1] := by
  have r := ((slots_enum (Δ := inside) (Perm.roots_length _)
    (Perm.nice_roots _).nodup).2 z).mpr m
  change z ∈ ([[0],[1]] : List Addr) at r
  simpa only [List.mem_cons,List.not_mem_nil,or_false] using r

theorem unused_disjunct :
    (∀ x, innerPair.h x ≠ Sum.inl (Sum.inr ())) ∧
    ∃ p : Deriv inside, innerPair.toData.Iso (toCombinatorialProof p).toData := by
  constructor
  · rintro ⟨_,_|_⟩ e <;> cases e
  apply (list_image_iff _).mpr
  constructor
  · intro z m
    rcases inside_slot m with rfl|rfl
    · exact ⟨((),false),rfl⟩
    · exact ⟨((),true),rfl⟩
  · intro z A m
    rcases inside_slot (show listTarget inside z ≠ none from by simp [m]) with rfl|rfl
    · have eq : some (disj P Q) = some A := m
      obtain rfl := Option.some.inj eq
      exact ⟨trivial,trivial⟩
    · have eq : some N = some A := m
      obtain rfl := Option.some.inj eq
      trivial

end Examples

end PWS.LKStar.Image
