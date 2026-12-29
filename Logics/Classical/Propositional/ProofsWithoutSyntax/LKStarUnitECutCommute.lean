import ProofsWithoutSyntax.LKStarUnitECutTracks

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Atomic

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Image (Site Annals Signing row)
open PWS.LKStar.Units.Structural.Perm (Addr ASeq NetAt Val PT)
open PWS.LKStar.Units.Structural.Weak (WPT WProves)
open PWS.LKStar.Units.Structural.Image (FiniteRoots)
open Wide (graph targetOf recover_none)
open Decodes (readRoot)
open PWS.LKStar.Image (hit Represents recs Piece combine)
open PWS.LKStar.Weak (Edge Record)
open PWS.LKStar.Atomic (pull Copies many Tracks merge_nil)

variable {L R L' R' : Port} {Ω : ASeq}

/-! ## Extracting finite families of expansion trees -/

variable {ι μ I : Type} {A : Formula} {G : SimpleGraph (Token μ)}
  {F : I → Token μ → Path → Prop}

def view (A : Formula) (w : Option (Tree μ A)) : Graph μ :=
  (w.map (extract A)).getD Graph.empty

lemma view_closed (w : Option (Tree μ A)) : (view A w).Closed := by
  cases w with
  | none => exact closed_empty
  | some t => exact extract_closed A t

lemma view_cons (t : I → Tree μ A) (i : I) (l : List I) :
    view A (combineTrees A t (i :: l)) =
      merge (extract A (t i)) (view A (combineTrees A t l)) := by
  rw [combineTrees]
  cases combineTrees A t l <;> simp [view,merge_nil,extract_glue]

theorem rep_many [DecidableEq I] (t : I → Tree μ A) (l : List I) (nd : l.Nodup)
    (d : ∀ i j, i ≠ j → ∀ u ∈ hit (F i), ∀ v ∈ hit (F j), u ≠ v ∧ ¬ G.Adj u v)
    (r : ∀ i, Represents G (F i) (extract A (t i))) :
    Represents G (many l.toFinset F) (view A (combineTrees A t l)) := by
  induction l with
  | nil =>
    apply recover_none
    simp [hit,many]
  | cons i l ih =>
    obtain ⟨e,b⟩ := List.nodup_cons.mp nd
    have eq : many (i :: l).toFinset F = combine (F i) (many l.toFinset F) := by
      funext u s
      simp [many,combine,or_and_right,exists_or]
    have sep : ∀ u ∈ hit (F i), ∀ v ∈ hit (many l.toFinset F), u ≠ v ∧ ¬ G.Adj u v := by
      rintro u a v ⟨s,j,m,n⟩
      exact d i j (by rintro rfl; exact e (List.mem_toFinset.mp m)) u a v ⟨s,n⟩
    rw [eq,view_cons]
    exact (r i).join (ih b) (extract_closed _ _) (view_closed _)
      (fun u m n => (sep u m u n).1 rfl) (fun u m v n => (sep u m v n).2)

lemma read_view (w : Option (Tree μ A)) :
    readRoot (w.map (fun t => (⟨A,t⟩ : Val μ))) = view A w := by
  cases w <;> rfl

variable {N : NetAt L.ι} {M : NetAt R.ι} {z : Addr}

theorem left_rep (h : Frame L R Ω) (ok : Allowed L R)
    (l : Decodes L.Γ L.g L.rows N) (r : Decodes R.Γ R.g R.rows M) (n : z ≠ L.x) :
    Represents (graphOf L R) (pull (leftRel L R) (L.rows z))
      (readRoot ((N z).map (fun v =>
        ⟨v.1,grow (allocate ok l r).replace v.1 v.2⟩))) := by
  cases e : N z with
  | none =>
    apply recover_none
    rintro ⟨u,m⟩
    obtain ⟨x,b,_⟩ := Copies.mem m
    exact (l.live _).mpr ⟨x,b⟩ e
  | some v =>
    have a := l.exactAt e
    rw [← a.eq]
    apply (grows_extract (left_copies h ok n) (allocate ok l r).replace v.1 v.2).rep a.piece
    exact fun u m => left_tracks h _ r u (row_out n ((l.mem e).mp m))

theorem right_rep (L : Port) (r : Decodes R.Γ R.g R.rows M) (n : z ≠ R.x) :
    Represents (graphOf L R) (many Finset.univ (fun i => pull (rightRel L R i) (R.rows z)))
      (readRoot ((M z).bind (copied (D:=L.used)))) := by
  cases e : M z with
  | none =>
    apply recover_none
    rintro ⟨u,s,i,_,x,_,m⟩
    exact (r.live _).mpr ⟨x,_,m⟩ e
  | some v =>
    have a := r.exactAt e
    simp only [Option.bind_some,copied,read_view]
    have t := rep_many (fun i => grow (fresh i) v.1 v.2) Finset.univ.toList
      (Finset.nodup_toList _) (separate L R (R.rows z)) (fun i => by
        rw [← a.eq]
        apply (grows_extract (right_copies n i) (fresh i) v.1 v.2).rep a.piece
        exact fun u m => right_tracks i u (row_out n ((r.mem e).mp m)))
    rw [Finset.toList_toFinset] at t
    exact t

/-! ## The calculated forest on the full residual target -/

lemma off_context (d : Decodes L.Γ L.g L.rows N) (n : z ≠ L.x → L.Γ z ≠ none → False) :
    (if z = L.x then none else N z) = none := by
  split
  · rfl
  next e =>
    cases v : N z with
    | none => rfl
    | some a => exact (n e (by rw [d.type v]; simp)).elim

/-- Exact root records, multiplicities and induced edges of the forest
computed by substitution. This includes either orientation of erasure. -/
theorem substitute_decodes (h : Frame L R Ω) (ok : Allowed L R)
    (l : Decodes L.Γ L.g L.rows N) (r : Decodes R.Γ R.g R.rows M) :
    Decodes Ω (graphOf L R) (signOut h ok).rows (substitute (allocate ok l r)) := by
  apply Decodes.of_read
  intro z
  by_cases m : Ω z ≠ none
  · rcases h.cover m with ⟨n,k⟩|⟨n,k⟩
    · simp only [substitute,ite_eq_right n,off_context r (h.apart n k),Option.bind_none,Option.or_none]
      refine ⟨?_,by rw [h.left_row ok n k]; exact left_rep h ok l r n⟩
      intro a e
      obtain ⟨v,p,rfl⟩ := Option.map_eq_some_iff.mp e
      exact (h.left n k).trans (l.type p)
    · simp only [substitute,ite_eq_right n,off_context l (h.swap.apart n k),Option.map_none,Option.none_or]
      refine ⟨?_,by rw [h.right_row ok n k]; exact right_rep L r n⟩
      intro a e
      obtain ⟨v,p,q⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨t,_,rfl⟩ := Option.map_eq_some_iff.mp q
      exact (h.right n k).trans (r.type p)
  · have a := off_context (z:=z) l (fun n k => m ((h.left n k).symm ▸ k))
    have b := off_context (z:=z) r (fun n k => m ((h.right n k).symm ▸ k))
    simp only [substitute,a,b,Option.map_none,Option.bind_none,Option.none_or]
    refine ⟨by simp,recover_none ?_⟩
    rintro ⟨u,s,x,_,c,_⟩
    subst z
    exact m (by rw [((compose h ok).h x).live]; simp)

theorem substitute_decodes' (h : Frame L R Ω) (ok : Allowed L R)
    (l : Decodes L.Γ L.g L.rows N) (r : Decodes R.Γ R.g R.rows M) :
    Decodes Ω (signOut h ok).C (signOut h ok).rows (substitute (allocate ok l r)) := by
  rw [signOut_C]; exact substitute_decodes h ok l r

/-- Global extraction equation including every path and both directions of
undirected adjacency. Colour is equality of wire names on both sides, and
the records name exactly the vertices of the composite. -/
theorem substitute_extract (h : Frame L R Ω) (ok : Allowed L R)
    (l : Decodes L.Γ L.g L.rows N) (r : Decodes R.Γ R.g R.rows M) :
    let Z := Perm.E (substitute (allocate ok l r))
    (∀ u z s, Record Z u z s ↔ (signOut h ok).rows z u s) ∧
    (∀ u v, Edge Z u v ↔ (graphOf L R).Adj u v) ∧
    (∀ u v : Verts L R, (compose h ok).colouring.r u v ↔ u.val.1 = v.val.1) := by
  have d := substitute_decodes' h ok l r
  refine ⟨fun _ _ _ => d.record,fun _ _ => ?_,fun _ _ => Iff.rfl⟩
  rw [← signOut_C h ok]
  exact d.edge (signed_near _)

/-- Sequentialize this very forest. The padding may add unhit roots,
including the whole opposite residual context in the erasing case. -/
theorem substitute_iso (h : Frame L R Ω) (ok : Allowed L R)
    (hi : Perm.Incomp Ω) (hf : FiniteRoots Ω)
    (l : Decodes L.Γ L.g L.rows N) (r : Decodes R.Γ R.g R.rows M) :
    ∃ (t : PT) (f : t.Wire ≃ Wires L R) (p : WPT) (hp : WProves p Ω),
      Perm.Proves t (targetOf (substitute (allocate ok l r))) ∧
      Perm.annotate t f = substitute (allocate ok l r) ∧ Weak.core p = t ∧
      (compose h ok).toData.Iso (Weak.toCombinatorialProof hp).toData :=
  (substitute_decodes' h ok l r).realize hi hf

section Raw

variable {ι κ μ : Type} {D : ι → Prop} {U : NetAt ι} {V : NetAt κ} {x y : Addr}

/-- Eliminate the auxiliary support predicate, even when the index types
are only propositionally equal. -/
theorem substitute_raw [Fintype ι] [inst : Fintype {i // D i}]
    (a : Allocation D U x V y) :
    HEq (substitute a) (substituteRaw U x V y a.allowed) := by
  have q : D = (fun i => i ∈ terms (U x)) := funext (fun i => propext (a.exactHit i))
  subst D
  unfold substituteRaw
  congr 1
  exact Subsingleton.elim _ _

theorem grow_rename (f : ι → μ) (A : Formula) (t : Tree ι A) :
    grow (fun i => Expansion.one (f i)) A t = Tree.rename f A t := by
  induction A with
  | bot => cases t
  | lit | top =>
    simp [grow,PWS.LKStar.Atomic.expand,Tree.rename,Expansion.one,Expansion.map,
      Multiset.bind_singleton]
    rfl
  | conj A B l r =>
    simp only [grow,Tree.rename,l,r]
    rfl
  | disj A B l r =>
    cases t <;> simp [grow,Tree.rename,l,r] <;> rfl

def keep (κ : Type) (d : ∀ i, ¬ D i) (i : ι) : Out D κ := .inl ⟨i,d i⟩

/-- An unhit left cut gives the original forest with the selected address
removed and all retained wires renamed. No copy of V survives. -/
theorem substitute_erases [Fintype {i // D i}] (a : Allocation D U x V y)
    (d : ∀ i, ¬ D i) (z : Addr) :
    substitute a z = (if z = x then none else U z).map (Perm.Val.rename (keep κ d)) := by
  have nil : (Finset.univ : Finset {i // D i}) = ∅ := by
    ext i
    exact (d _ i.property).elim
  have none (w : Option (Val κ)) : w.bind (copied (D:=D)) = none := by
    cases w <;> simp [copied,nil,combineTrees]
  have eq : a.replace = fun i => Expansion.one (keep κ d i) := by
    funext i
    simp [Allocation.replace,keep,mt (a.exactHit i).mpr (d i)]
  simp only [substitute,none,Option.or_none,eq,grow_rename]
  rfl

end Raw

end PWS.LKStar.Units.Structural.Atomic
