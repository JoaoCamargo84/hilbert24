import ProofsWithoutSyntax.LKStarCutGraph

noncomputable section
open scoped Classical

namespace PWS.LKStar.Atomic

open Image Graph
open Weak (Site target)
open Perm (Addr ASeq)
open Ports (flip)

variable {L R L' R' : Port} {Ω : ASeq}

/-! ## Niceness by parity in each copy -/

def Matched {V : Type} (G : SimpleGraph V) (S : Set V) :=
  ∀ x ∈ S, ∃! y, y ∈ S ∧ G.Adj x y

lemma matched_even {V : Type} [Finite V] {G : SimpleGraph V} {S : Set V}
    (h : Matched G S) : Even S.ncard := by
  rcases S.eq_empty_or_nonempty with rfl | ne
  · simp
  let _ : Nonempty V := ⟨ne.choose⟩
  choose! f m k using fun x hx => (h x hx).exists
  refine even_ncard_of_involution S f m ?_ ?_
  · intro x a
    exact (h _ (m x a)).unique ⟨m _ (m x a), k _ (m x a)⟩ ⟨a,(k x a).symm⟩
  · intro x a e
    have w := k x a
    rw [e] at w
    exact G.irrefl w

variable {U : Set (Ends L R)}

lemma same_origin (h : Matched (graphOf L R) U) {x y : Ends L R} (a : x ∈ U) (b : y ∈ U)
    (p : proj L R x = proj L R y) : x = y := by
  obtain ⟨z,⟨m,e⟩,_⟩ := h x a
  have k : (graphOf L R).Adj y z := by rw [adj_def,← p]; exact e
  exact (h z m).unique ⟨a,e.symm⟩ ⟨b,k.symm⟩

/-- In copy i, the vertices other than relocated cut ends have all
their neighbours inside that same part. -/
lemma copy_matched (h : Matched (graphOf L R) U) (i : L.Hit) :
    Matched R.g {v | cp i v ∈ U ∧ ¬ R.atRoot v} := by
  rintro v ⟨m,n⟩
  obtain ⟨w,⟨p,e⟩,u⟩ := h _ m
  rw [adj_def,proj_cp i n] at e
  cases f : proj L R w with
  | inl => rw [f] at e; exact False.elim e
  | inr q =>
    rcases q with ⟨j,x⟩
    rw [f] at e
    obtain ⟨rfl,a⟩ := e
    obtain ⟨b,rfl⟩ := proj_right f
    refine ⟨x,⟨⟨p,b⟩,a⟩,?_⟩
    rintro y ⟨⟨d,c⟩,k⟩
    apply cp_inj i
    exact u _ ⟨d,by rw [adj_def,proj_cp i n,proj_cp i c]; exact ⟨rfl,k⟩⟩

lemma no_cut_end (c : ∀ x ∈ U, flip x ∈ U)
    (h : Matched (graphOf L R) U) (i : L.Hit) {v : R.T}
    (m : cp i v ∈ U) (n : R.atRoot v) : False := by
  let A : Set R.T := {u | cp i u ∈ U}
  have ev : Even A.ncard := even_ncard_of_involution A flip
    (fun x b => c _ b) (fun x _ => Ports.flip_flip x) (fun x _ => Ports.flip_ne x)
  have one {w : R.T} (b : cp i w ∈ U) (k : R.atRoot w) : w = v := by
    apply cp_inj i
    apply same_origin h b m
    rw [proj_hit i k,proj_hit i n,(Port.root_info k).2,(Port.root_info n).2]
  have eq : A \ {v} = {u | cp i u ∈ U ∧ ¬ R.atRoot u} := by
    ext u
    exact ⟨fun p => ⟨p.1,fun k => p.2 (one p.1 k)⟩, fun p => ⟨p.1,fun e => p.2
      ((show u = v from e).symm ▸ n)⟩⟩
  rw [← Set.ncard_sdiff_singleton_add_one (show v ∈ A from m),eq] at ev
  exact (Nat.even_add_one.mp ev) (matched_even (copy_matched h i))

lemma no_copy (c : ∀ x ∈ U, flip x ∈ U) (h : Matched (graphOf L R) U)
    (i : L.Hit) (v : R.T) (m : cp i v ∈ U) : False := by
  let A : Set R.T := {u | cp i u ∈ U}
  have eq : A = {u | cp i u ∈ U ∧ ¬ R.atRoot u} := by
    ext u
    exact ⟨fun p => ⟨p,no_cut_end c h i p⟩,fun p => p.1⟩
  have legal : Legal R.g.Adj := legal_of_nice R.d.nice (fun _ _ => Iff.rfl)
  apply legal.nice A ⟨v,m⟩ (fun _ k => c _ k)
  rw [eq]
  exact copy_matched h i

/-- No nonempty union of pairs induces a matching. All selected copies
would be empty by the parity argument, leaving a matching on L. -/
theorem nice (L R : Port) : IsNice (graphOf L R) (wireColour _) := by
  refine ⟨fun u => ?_,?_⟩
  · rw [wire_class, Set.ncard_pair (by simp)]
  intro U b k
  have c : ∀ x ∈ U, flip x ∈ U := fun x m => (b x m).2 (show x.1 = (flip x).1 from rfl)
  have h : Matched (graphOf L R) U := k.2
  have all : ∀ w ∈ U, ∃ i s, w = old i s := by
    rintro ⟨i|⟨i,j⟩,s⟩ a
    · exact ⟨i,s,rfl⟩
    exact (no_copy c h i (j,s) a).elim
  let A : Set L.T := {u | ∃ (i : L.Rest) (s : Bool), old i s ∈ U ∧ u = (i.val,s)}
  have legal : Legal L.g.Adj := legal_of_nice L.d.nice (fun _ _ => Iff.rfl)
  apply legal.nice A
  · obtain ⟨w,m⟩ := k.1
    obtain ⟨i,s,rfl⟩ := all w m
    exact ⟨_,i,s,m,rfl⟩
  · rintro _ ⟨i,s,m,rfl⟩
    exact ⟨i,!s,c _ m,rfl⟩
  rintro _ ⟨i,s,m,rfl⟩
  obtain ⟨v,⟨f,g⟩,u⟩ := h _ m
  obtain ⟨j,t,rfl⟩ := all _ f
  refine ⟨(j.val,t),⟨⟨j,t,f,rfl⟩,g⟩,?_⟩
  rintro _ ⟨⟨l,r,p,rfl⟩,e⟩
  have a := u _ ⟨p,e⟩
  simpa only [proj_old,Sum.inl.injEq] using congrArg (proj L R) a

end PWS.LKStar.Atomic
