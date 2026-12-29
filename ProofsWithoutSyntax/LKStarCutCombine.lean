import ProofsWithoutSyntax.LKStarCutTracks

noncomputable section
open scoped Classical

namespace PWS.LKStar.Atomic

open Image Graph
open Weak (Site target)
open Perm (Addr ASeq)
open Ports (flip)

variable {L R L' R' : Port} {Ω : ASeq}

/-! ## Extracting finite families of expansion trees -/

open Perm (Val NetAt)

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

def readRoot (w : Option (Val μ)) : Graph μ := (w.map graph).getD Graph.empty

lemma read_view (w : Option (Tree μ A)) :
    readRoot (w.map (fun t => (⟨A,t⟩ : Val μ))) = view A w := by
  cases w <;> rfl

lemma decodes_of_read {Γ : ASeq} {N : NetAt μ} {m : Token μ → Site Γ}
    (p : ∀ z, (∀ a, N z = some a → Γ z = some a.1) ∧
      Represents G (row m z) (readRoot (N z))) : Decodes G m N := by
  refine ⟨?_,fun z a e => (p z).1 a e,?_⟩
  · intro z
    have r := (p z).2
    cases n : N z with
    | none =>
      rw [n] at r
      refine iff_of_false (by simp) ?_
      rintro ⟨u,e⟩
      exact Multiset.notMem_zero _ (r.mem.mpr (hit_row.mpr e))
    | some a =>
      rw [n] at r
      obtain ⟨u,e⟩ := extract_nonempty a.1 a.2
      exact iff_of_true (by simp) ⟨u,hit_row.mp (r.mem.mp e)⟩
  · intro z a e
    have r := (p z).2
    rw [e] at r
    exact r

variable {N : NetAt L.ι} {M : NetAt R.ι} {z : Addr}

theorem left_rep (h : Frame L R Ω) (ok : Allowed L R)
    (l : Decodes L.g L.tip N) (r : Decodes R.g R.tip M) (n : z ≠ L.x) :
    Represents (graphOf L R) (pull (leftRel L R) (row L.tip z))
      (readRoot ((N z).map (fun v =>
        ⟨v.1,grow (allocate ok l r).replace v.1 v.2⟩))) := by
  cases e : N z with
  | none =>
    apply recover_none
    rintro ⟨u,m⟩
    obtain ⟨x,b,_⟩ := Copies.mem m
    exact (l.live _).mpr ⟨x,hit_row.mp b⟩ e
  | some v =>
    have a := l.exactAt e
    rw [← a.eq]
    apply (grows_extract (left_copies h ok n) (allocate ok l r).replace v.1 v.2).rep a.piece
    exact fun u m => left_tracks h _ r u (fun k => n (((l.mem e).mp m).symm.trans k))

theorem right_rep (L : Port) (r : Decodes R.g R.tip M) (n : z ≠ R.x) :
    Represents (graphOf L R) (many Finset.univ (fun i => pull (rightRel L R i) (row R.tip z)))
      (readRoot ((M z).bind (copied (D:=L.used)))) := by
  cases e : M z with
  | none =>
    apply recover_none
    rintro ⟨u,s,i,_,x,_,m⟩
    exact (r.live _).mpr ⟨x,m.1⟩ e
  | some v =>
    have a := r.exactAt e
    simp only [Option.bind_some,copied,read_view]
    have t := rep_many (fun i => grow (fresh i) v.1 v.2) Finset.univ.toList
      (Finset.nodup_toList _) (separate L R (row R.tip z)) (fun i => by
        rw [← a.eq]
        apply (grows_extract (right_copies n i) (fresh i) v.1 v.2).rep a.piece
        exact fun u m => right_tracks i u (fun k => n (((r.mem e).mp m).symm.trans k)))
    rw [Finset.toList_toFinset] at t
    exact t

end PWS.LKStar.Atomic
