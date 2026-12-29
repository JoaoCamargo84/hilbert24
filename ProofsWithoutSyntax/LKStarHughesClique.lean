import ProofsWithoutSyntax.LKStarG6Address

/-!
# Maximal cliques of nicely coloured cographs

A clause is a maximal stable set, so a maximal clique of G is a clause of
the complement. These facts carry Hughes's Lemma 6.1.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

variable {V W ι : Type} {G C : SimpleGraph V} {P : SimpleGraph W} {S D Q I : Set V}

/-- The graph pulled back along a function. -/
def along (G : SimpleGraph W) (f : V → W) : SimpleGraph V where
  Adj a b := G.Adj (f a) (f b)
  symm := ⟨fun _ _ e => e.symm⟩
  loopless := ⟨fun _ => G.irrefl⟩

lemma along_p4 {G : SimpleGraph W} (h : P4Free G) (f : V → W) : P4Free (along G f) :=
  fun a b c d m => h (f a) (f b) (f c) (f d) m

/-! ## Every set contains a maximal clique, or its complement contains a clause -/

/-- One of the two holds on the subset S. -/
def Settles (G : SimpleGraph V) (D S : Set V) : Prop :=
  (∃ Q ⊆ D, IsClauseIn Gᶜ S Q) ∨ ∃ I ⊆ Dᶜ, IsClauseIn G S I

lemma clauseIn_nonempty (h : IsClauseIn G S I) (n : S.Nonempty) : I.Nonempty := by
  obtain ⟨x,m⟩ := n
  by_contra e
  obtain ⟨y,k,_⟩ := (isClauseIn_iff.mp h).2.2 x m (fun z => e ⟨x,z⟩)
  exact e ⟨y,k⟩

lemma Settles.compl (h : Settles Gᶜ Dᶜ S) : Settles G D S := by
  rcases h with ⟨Q,a,b⟩|⟨I,a,b⟩
  · exact .inr ⟨Q,a,by rwa [compl_compl] at b⟩
  · exact .inl ⟨I,by rwa [compl_compl] at a,b⟩

/-- Without edges between two parts, a maximal clique of one part is
maximal, and two clauses form a clause. -/
lemma settles_union {A B : Set V} (na : A.Nonempty) (nb : B.Nonempty)
    (no : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) (ha : Settles G D A) (hb : Settles G D B) :
    Settles G D (A ∪ B) := by
  have grow {X Y : Set V} (nx : X.Nonempty) (no : ∀ a ∈ X, ∀ b ∈ Y, ¬ G.Adj a b)
      (hS : X ∪ Y = A ∪ B) {Q : Set V} (q : Q ⊆ D) (h : IsClauseIn Gᶜ X Q) :
      Settles G D (A ∪ B) := by
    obtain ⟨u,m⟩ := clauseIn_nonempty h nx
    obtain ⟨s,t,d⟩ := isClauseIn_iff.mp h
    refine .inl ⟨Q,q,isClauseIn_iff.mpr ⟨s.trans (hS ▸ Set.subset_union_left),t,?_⟩⟩
    intro x hx nx
    rw [← hS] at hx
    rcases hx with hx|hx
    · exact d x hx nx
    refine ⟨u,m,(SimpleGraph.compl_adj _ _ _).mpr ⟨?_,fun e => no u (s m) x hx e.symm⟩⟩
    rintro rfl
    exact nx m
  rcases ha with ⟨Q,q,h⟩|⟨I,i,h⟩
  · exact grow na no rfl q h
  rcases hb with ⟨Q,q,k⟩|⟨J,j,k⟩
  · exact grow nb (fun a m b n e => no b n a m e.symm) (Set.union_comm _ _) q k
  obtain ⟨s,t,d⟩ := isClauseIn_iff.mp h
  obtain ⟨s',t',d'⟩ := isClauseIn_iff.mp k
  refine .inr ⟨I ∪ J,Set.union_subset i j,isClauseIn_iff.mpr
    ⟨Set.union_subset_union s s',?_,?_⟩⟩
  · rintro x (a|a) y (b|b)
    · exact t a b
    · exact no x (s a) y (s' b)
    · exact fun e => no y (s b) x (s' a) e.symm
    · exact t' a b
  · rintro x (a|a) n
    · obtain ⟨y,m,e⟩ := d x a (fun z => n (.inl z))
      exact ⟨y,.inl m,e⟩
    · obtain ⟨y,m,e⟩ := d' x a (fun z => n (.inr z))
      exact ⟨y,.inr m,e⟩

theorem settles [Finite V] : ∀ (n : ℕ) (G : SimpleGraph V), P4Free G → ∀ (D S : Set V),
    S.ncard = n → S.Nonempty → Settles G D S := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G hP D S card ne
  have pos : 0 < S.ncard := (Set.ncard_pos).mpr ne
  by_cases one : S.ncard = 1
  · obtain ⟨v,rfl⟩ := Set.ncard_eq_one.mp one
    have st (H : SimpleGraph V) : IsClauseIn H {v} {v} := isClauseIn_self_of_stable (by
      rintro _ rfl _ rfl
      exact H.irrefl)
    by_cases m : v ∈ D
    · exact .inl ⟨{v},Set.singleton_subset_iff.mpr m,st _⟩
    · exact .inr ⟨{v},Set.singleton_subset_iff.mpr m,st _⟩
  have two : 2 ≤ S.ncard := by omega
  have go (H : SimpleGraph V) (hH : P4Free H) (E : Set V) (s : Split H S) : Settles H E S := by
    obtain ⟨A,B,rfl,dj,na,nb,no⟩ := s
    have sum := Set.ncard_union_eq dj
    have pa := (Set.ncard_pos (s:=A)).mpr na
    have pb := (Set.ncard_pos (s:=B)).mpr nb
    exact settles_union na nb no (ih _ (by omega) H hH E A rfl na)
      (ih _ (by omega) H hH E B rfl nb)
  rcases split_or_split_compl hP _ S rfl two with s|s
  · exact go G hP D s
  · exact (go Gᶜ hP.compl Dᶜ s).compl

/-! ## A maximal clique meets every clause -/

theorem clique_meets [Finite V] [Nonempty V] (hP : P4Free G) (hQ : IsClause Gᶜ Q)
    (hI : IsClause G I) : ∃ x ∈ Q, x ∈ I := by
  by_contra no
  push Not at no
  obtain ⟨si,di⟩ := isClause_iff.mp hI
  obtain ⟨sq,dq⟩ := isClause_iff.mp hQ
  have far {a b : V} (e : Gᶜ.Adj a b) : ¬ G.Adj a b := ((SimpleGraph.compl_adj _ _ _).mp e).2
  have near {a b : V} (ha : a ∈ Q) (hb : b ∈ Q) (n : a ≠ b) : G.Adj a b := by
    by_contra k
    exact sq ha hb ((SimpleGraph.compl_adj _ _ _).mpr ⟨n,k⟩)
  let N (i : V) : Set V := {q | q ∈ Q ∧ G.Adj i q}
  obtain ⟨i,hi,top⟩ := Set.exists_max_image I (fun i => (N i).ncard) (Set.toFinite _) hI.nonempty
  obtain ⟨q,hq,e⟩ := dq i (fun m => no i m hi)
  obtain ⟨j,hj,a⟩ := di q (no q hq)
  obtain ⟨p,⟨hp,b⟩,c⟩ : ∃ p ∈ N i, p ∉ N j := by
    by_contra k
    push Not at k
    exact absurd (top j hj) (not_le.mpr
      (ncard_lt_ncard_of_mem_diff k (⟨hq,a.symm⟩ : q ∈ N j) (fun m => far e m.2)))
  have pq : p ≠ q := by rintro rfl; exact far e b
  exact hP i p q j ⟨b,near hp hq pq,a,far e,si hi hj,fun m => c ⟨hp,m.symm⟩⟩

/-- A stable set of a finite graph extends to a clause. -/
lemma extend_clause [Finite V] (h : IsStable G S) : ∃ I, S ⊆ I ∧ IsClause G I := by
  obtain ⟨I,⟨a,b⟩,top⟩ := Set.exists_max_image {T : Set V | S ⊆ T ∧ IsStable G T} Set.ncard
    (Set.toFinite _) ⟨S,subset_rfl,h⟩
  refine ⟨I,a,b,fun T t le => ?_⟩
  exact (Set.eq_of_subset_of_ncard_le le (top T ⟨a.trans le,t⟩)).symm.subset

/-- The image of a maximal clique under a skew fibration is not contained
in the neighbourhood of any vertex. -/
theorem clique_escapes [Finite V] [Nonempty V] (hC : P4Free C) (hP : P4Free P) {h : V → W}
    (hh : IsSkewFibration C P h) (hQ : IsClause Cᶜ Q) (y : W) :
    ∃ q ∈ Q, ¬ P.Adj (h q) y := by
  let T : Set W := insert y (Set.range h)
  have : Finite T := ((Set.image_univ ▸ Set.toFinite (h '' Set.univ)).insert y).to_subtype
  let R : SimpleGraph T := along P Subtype.val
  let k (v : V) : T := ⟨h v,.inr ⟨v,rfl⟩⟩
  have hR : P4Free R := along_p4 hP _
  have hk : IsSkewFibration C R k :=
    ⟨fun _ _ e => hh.1 e,fun v w e => hh.2 v w e⟩
  have one : IsStable R {(⟨y,.inl rfl⟩ : T)} := by
    rintro _ rfl _ rfl
    exact R.irrefl
  obtain ⟨I,a,b⟩ := extend_clause one
  obtain ⟨q,m,n⟩ := clique_meets hC hQ
    (isClause_preimage hC hR (isSkewOn_univ_iff.mpr hk) (isClause_iff_isClauseIn_univ.mp b))
  exact ⟨q,m,fun e => b.1 n (a rfl) e⟩

/-! ## A choice of one token per couple contains a maximal clique -/

theorem choice_clique [Finite ι] [Nonempty ι] {C : SimpleGraph (Token ι)} (hC : P4Free C)
    (col : IsColouring C (wireColour ι)) (nice : IsNice C (wireColour ι)) (d : ι → Bool) :
    ∃ Q, IsClause Cᶜ Q ∧ ∀ u ∈ Q, u.2 = d u.1 := by
  let D : Set (Token ι) := {u | u.2 = d u.1}
  rcases settles _ C hC D Set.univ rfl Set.univ_nonempty with ⟨Q,a,b⟩|⟨I,a,b⟩
  · exact ⟨Q,isClause_iff_isClauseIn_univ.mpr b,a⟩
  have c := isClause_iff_isClauseIn_univ.mpr b
  obtain ⟨v,_,sub⟩ := exists_colourClass_subset_of_isClause hC col nice c c.nonempty
  exact (a (sub (show (wireColour ι).r v (v.1,d v.1) from rfl)) rfl).elim

end PWS.LKStar.Hughes
