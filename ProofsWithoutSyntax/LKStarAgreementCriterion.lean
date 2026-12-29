import ProofsWithoutSyntax.LKStarAgreementFuse
import ProofsWithoutSyntax.LKStarHughesRounds
import ProofsWithoutSyntax.LKStarHughesEvery
import ProofsWithoutSyntax.LKStarHughesDelay

/-!
# Clean cuts agree with G8b

For Mix-free inputs that use every leaf of the cut formula once, `clean_agrees` shows that
early collection has exactly the results of G8b if no link is shared.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Image (Annals)
open Perm (Addr ASeq)
open Atomic (StrongAt)
open Linking

variable {Γ Δ Ω Θ : ASeq} {i j c : Addr} {A : Formula} {P : Annals Γ} {Q : Annals Δ}

/-! ## The coupling without the cut is unique -/

lemma spot_flip {A : Formula} {p : Path} {a} (h : Spot A p a) : ∃ b, Spot A.dual p b := by
  induction A generalizing p with
  | lit x s =>
    cases p with
    | nil => exact ⟨_,rfl⟩
    | cons => exact h.elim
  | conj A B i j | disj A B i j =>
    cases p with
    | nil => exact h.elim
    | cons b p =>
      cases b
      · exact i h
      · exact j h

/-- The links k and l meet at a leaf of the cut. -/
def Touch (E : Linking Θ) (c : Addr) (k l : E.ι) : Prop := ∃ u v b p, u.1 = k ∧ v.1 = l ∧
  E.loc u = (c,b :: p) ∧ E.loc v = (c,(!b) :: p)

lemma Joined.chain {E : Linking Θ} {Z : Linking Ω} {ν g} (J : Joined E c Z ν g) {k l : E.ι}
    (h : Relation.EqvGen (Touch E c) k l) : ν k = ν l := by
  induction h with
  | rel k l h => obtain ⟨u,v,b,p,rfl,rfl,a,b⟩ := h; exact J.meet a b
  | refl => rfl
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h k => exact h.trans k

/-- An end outside the cut leads to another one along links that meet at the cut. -/
lemma other_end {E : Linking Θ} (lone : E.Lone c (conj A A.dual)) (root : Θ c = some (conj A A.dual))
    (u : Token E.ι) (n : (E.loc u).1 ≠ c) : ∃ v, v ≠ u ∧ (E.loc v).1 ≠ c ∧
      Relation.EqvGen (Touch E c) u.1 v.1 := by
  -- the partner of an end at the cut
  have partner (v : Token E.ι) (h : (E.loc v).1 = c) : ∃ w b p, E.loc v = (c,b :: p) ∧
      E.loc w = (c,(!b) :: p) := by
    obtain ⟨p,l,t⟩ := (E.leaf v).at_root root h
    obtain ⟨b,p,rfl,t⟩ := spot_conj.mp t
    obtain ⟨a,t'⟩ : ∃ a, Spot (conj A A.dual) ((!b) :: p) a := by
      cases b
      · exact spot_flip (A:=A) t
      · obtain ⟨a,t⟩ := spot_flip (A:=A.dual) t
        rw [Formula.dual_dual] at t
        exact ⟨a,t⟩
    obtain ⟨w,h⟩ := lone.all t'
    exact ⟨w,b,p,l,h⟩
  by_contra no
  push Not at no
  let F : Finset (Token E.ι) := Finset.univ.filter fun v => Relation.EqvGen (Touch E c) u.1 v.1
  have mF {v} : v ∈ F ↔ Relation.EqvGen (Touch E c) u.1 v.1 := by simp [F]
  have uF : u ∈ F := mF.mpr (.refl _)
  have at_ {v} (h : v ∈ F.erase u) : (E.loc v).1 = c := by
    obtain ⟨a,b⟩ := Finset.mem_erase.mp h
    by_contra d
    exact no v a d (mF.mp b)
  have one : ∑ _v ∈ F, (1 : ZMod 2) = 0 :=
    Finset.sum_involution (fun v _ => (v.1,!v.2)) (fun _ _ => by decide)
      (fun v _ _ e => by have := congrArg Prod.snd e; cases h : v.2 <;> simp [h] at this)
      (fun v h => mF.mpr (mF.mp h :)) fun v _ => by simp
  have two : ∑ _v ∈ F.erase u, (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun v h => (partner v (at_ h)).choose) (fun _ _ => by decide)
      (fun v h _ e => ?_) (fun v h => ?_) fun v h => ?_
    · obtain ⟨b,p,x,y⟩ := (partner v (at_ h)).choose_spec
      rw [e,x] at y
      have := (List.cons.inj (congrArg Prod.snd y)).1
      cases b <;> cases this
    · obtain ⟨b,p,x,y⟩ := (partner v (at_ h)).choose_spec
      refine Finset.mem_erase.mpr ⟨fun e => n (by rw [← e,y]),mF.mpr ?_⟩
      exact .trans _ _ _ (mF.mp (Finset.mem_erase.mp h).2) (.rel _ _ ⟨_,_,b,p,rfl,rfl,x,y⟩)
    · obtain ⟨b,p,x,y⟩ := (partner v (at_ h)).choose_spec
      generalize_proofs a b'
      obtain ⟨b₂,p₂,x₂,y₂⟩ := b'.choose_spec
      refine lone.one (y₂.trans ?_) x
      cases y.symm.trans x₂
      simp
  rw [← Finset.add_sum_erase _ _ uF,two] at one
  exact absurd one (by decide)

theorem Joined.unique {E : Linking Θ} {Z Z' : Linking Ω} {ν ν' g g'}
    (lone : E.Lone c (conj A A.dual)) (root : Θ c = some (conj A A.dual))
    (J : Joined E c Z ν g) (J' : Joined E c Z' ν' g') : Z.Iso Z' := by
  -- the same ends make a link
  have half {Z Z' : Linking Ω} {ν ν' g g'} (J : Joined E c Z ν g) (J' : Joined E c Z' ν' g')
      {u v} (a : (E.loc u).1 ≠ c) (b : (E.loc v).1 ≠ c) (h : (g u).1 = (g v).1) :
      (g' u).1 = (g' v).1 := by
    by_cases e : u = v
    · rw [e]
    · obtain ⟨w,d,n,r⟩ := other_end lone root u a
      have k : (g u).1 = (g w).1 := (J.link u w a n).mpr (J.chain r)
      have uv : (g u).2 ≠ (g v).2 := fun f => e (J.inj u v a b (Prod.ext h f))
      have uw : (g u).2 ≠ (g w).2 := fun f => d (J.inj u w a n (Prod.ext k f)).symm
      have : g v = g w := Prod.ext (h.symm.trans k) (by
        cases x : (g u).2 <;> cases y : (g v).2 <;> cases z : (g w).2 <;> simp_all)
      rw [J.inj v w b n this]
      exact (J'.link u w a n).mpr (J'.chain r)
  have sign {u} (a : (E.loc u).1 ≠ c) : (g u).2 = (g' u).2 := by
    have x := Z.leaf (g u)
    have y := Z'.leaf (g' u)
    rw [J.loc u a] at x
    rw [J'.loc u a] at y
    have := leaf_unique x y
    unfold Graph.litLabel at this
    cases e : (g u).2 <;> cases f : (g' u).2 <;> simp_all
  choose p hp using J.all
  let f (z : Z.ι) : Z'.ι := (g' (p (z,false))).1
  have key {u} (a : (E.loc u).1 ≠ c) : g' u = (f (g u).1,(g u).2) := by
    refine Prod.ext ?_ (sign a).symm
    exact half J J' a (hp _).1 (by rw [(hp _).2])
  have bij : Function.Bijective f := by
    constructor
    · intro z z' e
      have := half J' J (hp (z,false)).1 (hp (z',false)).1 e
      rwa [(hp _).2,(hp _).2] at this
    · intro z
      obtain ⟨u,a,e⟩ := J'.all (z,false)
      exact ⟨(g u).1,(congrArg Prod.fst ((key a).symm.trans e) :)⟩
  refine ⟨Equiv.ofBijective f bij,fun u v => ?_,fun u => ?_⟩
  · obtain ⟨u,a,rfl⟩ := J.all u
    obtain ⟨v,b,rfl⟩ := J.all v
    refine (J.adj u v a b).trans ((J'.adj u v a b).symm.trans (iff_of_eq ?_))
    rw [key a,key b]; rfl
  · obtain ⟨u,a,rfl⟩ := J.all u
    refine Eq.trans ?_ ((J'.loc u a).trans (J.loc u a).symm)
    rw [key a]; rfl

/-! ## Good states up to isomorphism -/

section Iso

variable {K : Finset Addr} {X Y : Linking Γ}

lemma Good.iso (g : Good ⟨Γ,K,X⟩) (i : X.Iso Y) : Good ⟨Γ,K,Y⟩ := by
  have i' := i.symm
  obtain ⟨e,adj,loc⟩ := i.symm
  have near {c w k l} (h : Conn ⟨Γ,K,Y⟩ c w k l) : Conn ⟨Γ,K,X⟩ c w (e k) (e l) := by
    induction h with
    | rel k l h =>
      refine .rel _ _ ?_
      cases h with
      | @edge u v h n =>
        exact .edge (S:=⟨Γ,K,X⟩) (u:=(e u.1,u.2)) (v:=(e v.1,v.2)) ((adj u v).mp h)
          (by change (X.loc _).1 ∉ K; rw [loc]; exact n)
      | @cut u v f m n =>
        refine .cut (S:=⟨Γ,K,X⟩) (u:=(e u.1,u.2)) (v:=(e v.1,v.2)) ?_ ?_ ?_
        · change (X.loc _).1 = (X.loc _).1; rw [loc,loc]; exact f
        · change (X.loc _).1 ∈ K; rw [loc]; exact m
        · change (X.loc _).1 ≠ c; rw [loc]; exact n
      | @port u v s t p q h k b =>
        exact .port (S:=⟨Γ,K,X⟩) (u:=(e u.1,u.2)) (v:=(e v.1,v.2)) ((loc u).trans h)
          ((loc v).trans k) b
    | refl => exact .refl _
    | symm _ _ _ h => exact .symm _ _ h
    | trans _ _ _ _ _ h k => exact .trans _ _ _ h k
  refine ⟨⟨⟨g.ok.cut,g.ok.clear⟩,i.lifts.mp g.lift,fun L n lk => ?_,
    fun c m A k => (g.lone c m A k).iso i⟩,?_⟩
  · have := g.whole (e '' L) (n.image _) ((lifts_equiv adj loc).mp lk)
    exact Set.eq_univ_iff_forall.mpr fun x => by
      obtain ⟨y,a,b⟩ := (this ▸ Set.mem_univ (e x) : e x ∈ e '' L)
      rwa [← e.injective b]
  · intro c m w u v s t p q hu hv r
    have := g.clean c m w (u:=(e u.1,u.2)) (v:=(e v.1,v.2)) ((loc u).trans hu) ((loc v).trans hv)
      (near r)
    change _ ∧ ∀ ⦃a b p' q'⦄, _ → _ → _ ∨ ¬ (raw Γ).Adj (X.loc _) (X.loc _) at this
    rwa [loc,loc] at this

lemma Threads.iso {Z : Linking Ω} {ν : Y.ι → ℕ} {f} (h : Threads ⟨Γ,K,Y⟩ Z ν f) (i : X.Iso Y) :
    ∃ ν f, Threads ⟨Γ,K,X⟩ Z ν f := by
  obtain ⟨e,adj,loc⟩ := i
  have at_ (u : Token X.ι) : Y.loc (e u.1,u.2) = X.loc u := loc u
  have out {u : Token X.ι} (n : (X.loc u).1 ∉ K) : (Y.loc (e u.1,u.2)).1 ∉ K := by rwa [at_]
  refine ⟨fun k => ν (e k),fun u => f (e u.1,u.2),⟨fun {u v d b p} m a b' => ?_,fun u n => ?_,
    fun u v n n' => ?_,fun u v n n' => ?_,fun u v n n' x => ?_,fun w => ?_⟩⟩
  · exact h.meet (u:=(e u.1,u.2)) (v:=(e v.1,v.2)) m ((at_ u).trans a) ((at_ v).trans b')
  · exact (h.loc _ (out n)).trans (at_ u)
  · exact h.link _ _ (out n) (out n')
  · exact (h.adj _ _ (out n) (out n')).trans (adj u v).symm
  · have := h.inj _ _ (out n) (out n') x
    exact Prod.ext (e.injective (congrArg Prod.fst this)) (congrArg Prod.snd this :)
  · obtain ⟨u,n,x⟩ := h.all w
    have eq : ((e (e.symm u.1),u.2) : Token Y.ι) = u := Prod.ext (e.apply_symm_apply _) rfl
    refine ⟨(e.symm u.1,u.2),?_,?_⟩
    · change (X.loc _).1 ∉ K
      rw [← at_]
      change (Y.loc (e (e.symm u.1),u.2)).1 ∉ K
      rw [eq]; exact n
    · change f (e (e.symm u.1),u.2) = w
      rw [eq]; exact x

end Iso

/-! ## Runs from a good state -/

theorem good_early {S : State} (g : Good S) {Z : Annals Ω} (h : Early S Z) :
    ∃ ν f, Threads S (ofAnnals Z) ν f := by
  obtain ⟨t,r,n,i⟩ := h.rounds
  have go : (∀ Y : Linking S.Γ, S.X.core.Iso Y → Good ⟨S.Γ,S.cuts,Y⟩) →
      ∃ Y : Linking S.Γ, S.X.core.Iso Y ∧ ∃ ν f, Threads ⟨S.Γ,S.cuts,Y⟩ (ofAnnals Z) ν f := by
    clear g h
    induction r using Relation.ReflTransGen.head_induction_on with
    | refl => exact fun _ => ⟨_,.refl _,threads_done n i⟩
    | @head S u st _ ih =>
      intro g
      obtain ⟨Y₁,e₁,c,m,r⟩ := st
      obtain ⟨Y₂,e₂,_,_,k⟩ := ih fun Y e => (good_step (g Y₁ e₁) m r e).1
      obtain ⟨_,D,θ,f,k'⟩ := good_step (g Y₁ e₁) m r e₂
      exact ⟨Y₁,e₁,_,_,k'.threads k⟩
  have back := (core_self g.lift).symm
  obtain ⟨Y,e,_,_,k⟩ := go fun Y e => g.iso (back.trans e)
  exact k.iso (back.trans e)

/-! ## The inputs -/

/-- No link is shared when the cut on A at c is reduced. This is a condition on the inputs with
the cut formula in place, for every connective of A. -/
def Clean (f : Compound.Frame Γ Δ Ω i j A) (P : Annals Γ) (Q : Annals Δ) : Prop :=
  ∀ c (h : Clear Ω c) w, CleanAt (start f h (ofAnnals P) (ofAnnals Q)) c w

/-- Both inputs use every leaf of the cut formula exactly once. -/
def OnceEach (P : Annals Γ) (Q : Annals Δ) (i j : Addr) (A : Formula) : Prop :=
  (ofAnnals P).Lone i A ∧ (ofAnnals Q).Lone j A.dual

lemma encode_lone (f : Compound.Frame Γ Δ Ω i j A) (h : Clear Ω c) (o : OnceEach P Q i j A) :
    ((ofAnnals P).encode (ofAnnals Q) f h).Lone c (conj A A.dual) := by
  obtain ⟨a,b⟩ := o
  let E := (ofAnnals P).encode (ofAnnals Q) f h
  have locL (n : Token (ofAnnals P).ι) :
      E.loc (.inl n.1,n.2) = plant i c false ((ofAnnals P).loc n) := rfl
  have locR (n : Token (ofAnnals Q).ι) :
      E.loc (.inr n.1,n.2) = plant j c true ((ofAnnals Q).loc n) := rfl
  -- the ends at the cut
  have place {u p} (e : E.loc u = (c,p)) :
      (∃ n q, u = (.inl n.1,n.2) ∧ p = false :: q ∧ (ofAnnals P).loc n = (i,q)) ∨
        ∃ n q, u = (.inr n.1,n.2) ∧ p = true :: q ∧ (ofAnnals Q).loc n = (j,q) := by
    obtain ⟨n|n,s⟩ := u
    · left
      have e : plant i c false ((ofAnnals P).loc (n,s)) = (c,p) := e
      by_cases r : ((ofAnnals P).loc (n,s)).1 = i
      · have : (ofAnnals P).loc (n,s) = (i,((ofAnnals P).loc (n,s)).2) := Prod.ext r rfl
        rw [this,plant_at] at e
        exact ⟨(n,s),_,rfl,(congrArg Prod.snd e).symm,this⟩
      · rw [plant_off r] at e
        exact ((plant_first f h).off r ((ofAnnals P).leaf (n,s)).live (congrArg Prod.fst e)).elim
    · right
      have e : plant j c true ((ofAnnals Q).loc (n,s)) = (c,p) := e
      by_cases r : ((ofAnnals Q).loc (n,s)).1 = j
      · have : (ofAnnals Q).loc (n,s) = (j,((ofAnnals Q).loc (n,s)).2) := Prod.ext r rfl
        rw [this,plant_at] at e
        exact ⟨(n,s),_,rfl,(congrArg Prod.snd e).symm,this⟩
      · rw [plant_off r] at e
        exact ((plant_second f h).off r ((ofAnnals Q).leaf (n,s)).live (congrArg Prod.fst e)).elim
  constructor
  · intro p l s
    obtain ⟨_|_,q,rfl,s⟩ := spot_conj.mp s
    · obtain ⟨n,e⟩ := a.all s
      exact ⟨(.inl n.1,n.2),(locL n).trans (by rw [e,plant_at])⟩
    · obtain ⟨n,e⟩ := b.all s
      exact ⟨(.inr n.1,n.2),(locR n).trans (by rw [e,plant_at])⟩
  · intro u v p x y
    rcases place x with ⟨n,q,rfl,rfl,e⟩|⟨n,q,rfl,rfl,e⟩ <;>
      rcases place y with ⟨n',q',rfl,z,e'⟩|⟨n',q',rfl,z,e'⟩ <;> cases z
    · rw [a.one e e']
    · rw [b.one e e']
  · intro u v p p' x y k
    rcases place x with ⟨n,q,rfl,rfl,e⟩|⟨n,q,rfl,rfl,e⟩ <;>
      rcases place y with ⟨n',q',rfl,rfl,e'⟩|⟨n',q',rfl,rfl,e'⟩
    · exact a.adj e e' k
    · exact ⟨congrArg Prod.fst e,congrArg Prod.fst e'⟩
    · exact ⟨congrArg Prod.fst e',congrArg Prod.fst e⟩
    · exact b.adj e e' k

/-- The start is firm. -/
theorem start_firm (f : Compound.Frame Γ Δ Ω i j A) (h : Clear Ω c) (hP : StrongAt P 0)
    (hQ : StrongAt Q 0) (o : OnceEach P Q i j A) :
    Firm (start f h (ofAnnals P) (ofAnnals Q)) := by
  have meetP : (ofAnnals P).Reaches Set.univ i := (ofAnnals_reaches P i).mpr
    (strongAt_meets hP (by rw [f.first]; exact Option.some_ne_none _))
  have meetQ : (ofAnnals Q).Reaches Set.univ j := (ofAnnals_reaches Q j).mpr
    (strongAt_meets hQ (by rw [f.second]; exact Option.some_ne_none _))
  refine ⟨start_ok h,?_,fun K n l => ?_,?_⟩
  · change ((ofAnnals P).encode (ofAnnals Q) f h).Lifts Set.univ
    have e : (Set.univ : Set ((ofAnnals P).ι ⊕ (ofAnnals Q).ι)) = both Set.univ Set.univ := by
      ext (k|k) <;> exact Iff.rfl
    refine (congrArg _ e).mpr (encode_lifts.mpr ?_)
    exact ⟨ofAnnals_lifts P,ofAnnals_lifts Q,iff_of_true meetP meetQ⟩
  · have l : ((ofAnnals P).encode (ofAnnals Q) f h).Lifts
        (both (Sum.inl ⁻¹' K) (Sum.inr ⁻¹' K)) := by
      have e : both (Sum.inl ⁻¹' K) (Sum.inr ⁻¹' K) = K := by ext (k|k) <;> exact Iff.rfl
      exact (congrArg _ e).mpr l
    obtain ⟨a,b,r⟩ := encode_lifts.mp l
    have some_ {X : Linking Γ} {K : Set X.ι} {i} : X.Reaches K i → K.Nonempty :=
      fun ⟨u,m,_⟩ => ⟨_,m⟩
    have some' {X : Linking Δ} {K : Set X.ι} {i} : X.Reaches K i → K.Nonempty :=
      fun ⟨u,m,_⟩ => ⟨_,m⟩
    have key : Sum.inl ⁻¹' K = (Set.univ : Set (ofAnnals P).ι) ∧
        Sum.inr ⁻¹' K = (Set.univ : Set (ofAnnals Q).ι) := by
      obtain ⟨x|x,m⟩ := n
      · have e := mixfree_whole hP a ⟨x,m⟩
        exact ⟨e,mixfree_whole hQ b (some' (r.mp (e ▸ meetP)))⟩
      · have e := mixfree_whole hQ b ⟨x,m⟩
        exact ⟨mixfree_whole hP a (some_ (r.mpr (e ▸ meetQ))),e⟩
    refine Set.eq_univ_iff_forall.mpr ?_
    rintro (x|x)
    · exact (key.1 ▸ Set.mem_univ x : x ∈ Sum.inl ⁻¹' K)
    · exact (key.2 ▸ Set.mem_univ x : x ∈ Sum.inr ⁻¹' K)
  · intro d m B e
    obtain rfl := Finset.mem_singleton.mp m
    cases Option.some.inj (cut_at.symm.trans e)
    exact encode_lone f h o

/-- The start of a clean cut is good. -/
theorem start_good (f : Compound.Frame Γ Δ Ω i j A) (h : Clear Ω c) (hP : StrongAt P 0)
    (hQ : StrongAt Q 0) (o : OnceEach P Q i j A)
    (k : ∀ w, CleanAt (start f h (ofAnnals P) (ofAnnals Q)) c w) :
    Good (start f h (ofAnnals P) (ofAnnals Q)) where
  toFirm := start_firm f h hP hQ o
  clean := by
    intro d m
    obtain rfl := Finset.mem_singleton.mp m
    exact k

/-- The threads of the start are the threads of the encoding. -/
lemma joined_of {f : Compound.Frame Γ Δ Ω i j A} {h : Clear Ω c} {Z : Linking Ω} {ν g}
    (t : Threads (start f h (ofAnnals P) (ofAnnals Q)) Z ν g) :
    Joined ((ofAnnals P).encode (ofAnnals Q) f h) c Z ν g := by
  have out {z : Addr} : z ∉ ({c} : Finset Addr) ↔ z ≠ c := not_congr Finset.mem_singleton
  exact ⟨fun a b => t.meet (Finset.mem_singleton_self c) a b,fun u n => t.loc u (out.mpr n),
    fun u v n n' => t.link u v (out.mpr n) (out.mpr n'),
    fun u v n n' => t.adj u v (out.mpr n) (out.mpr n'),
    fun u v n n' => t.inj u v (out.mpr n) (out.mpr n'),
    fun w => let ⟨u,n,e⟩ := t.all w; ⟨u,out.mp n,e⟩⟩

/-- Every early result of a clean cut is the input without the cut. -/
theorem clean_joined (f : Compound.Frame Γ Δ Ω i j A) (h : Clear Ω c) (hP : StrongAt P 0)
    (hQ : StrongAt Q 0) (o : OnceEach P Q i j A)
    (k : ∀ w, CleanAt (start f h (ofAnnals P) (ofAnnals Q)) c w) {Z : Annals Ω}
    (e : Early (start f h (ofAnnals P) (ofAnnals Q)) Z) :
    ∃ ν g, Joined ((ofAnnals P).encode (ofAnnals Q) f h) c (ofAnnals Z) ν g := by
  obtain ⟨ν,g,t⟩ := good_early (start_good f h hP hQ o k) e
  exact ⟨ν,g,joined_of t⟩

lemma EliminateEarly.iso {f : Compound.Frame Γ Δ Ω i j A} {Z Z' : Annals Ω}
    (h : EliminateEarly f P Q Z) (e : (ofAnnals Z).Iso (ofAnnals Z')) : EliminateEarly f P Q Z' :=
  let ⟨c,k,r⟩ := h
  ⟨c,k,r.iso e⟩

/-- If the inputs are Mix-free, use every leaf of the cut formula once and share no link, then
early collection has exactly the results of G8b. -/
theorem clean_agrees (f : Compound.Frame Γ Δ Ω i j A) (tP : Compound.Target Γ)
    (tQ : Compound.Target Δ) (inc : Perm.Incomp Ω) (hP : StrongAt P 0) (hQ : StrongAt Q 0)
    (o : OnceEach P Q i j A) (k : Clean f P Q) (Z : Annals Ω) :
    EliminateEarly f P Q Z ↔ Compound.Reduce f P Q Z := by
  obtain ⟨c,h⟩ := exists_clear (f.finite tP tQ)
  by_cases l : ∃ x s, A = lit x s
  · obtain ⟨x,s,rfl⟩ := l
    rw [early_literal hP hQ h Z,mixfree_agreement hP hQ h Z]
  have big {Z} : Compound.Reduce f P Q Z ↔ Compound.Large Compound.graphs i j P Q Z := by
    cases A with
    | lit x s => exact (l ⟨x,s,rfl⟩).elim
    | conj | disj => exact Iff.rfl
  have same {Z Z'} (e : EliminateEarly f P Q Z) (r : Compound.Reduce f P Q Z') :
      (ofAnnals Z).Iso (ofAnnals Z') := by
    obtain ⟨d,h',e⟩ := e
    obtain ⟨_,_,J⟩ := clean_joined f h' hP hQ o (k d h') e
    obtain ⟨_,_,J'⟩ := large_joined f h' (single_of_lone f.first o.1) (single_of_lone f.second o.2)
      (big.mp r)
    exact J.unique (encode_lone f h' o) cut_at J'
  constructor
  · intro e
    obtain ⟨Z',r⟩ := Compound.reduce_total f tP tQ inc
      ((Examples.strong_links tP.inc P 0).mp hP).2.1 ((Examples.strong_links tQ.inc Q 0).mp hQ).2.1
    exact (Compound.reduce_congr (Image.iso_refl _) (Image.iso_refl _)
      (ofAnnals_iso.mp (same e r))).mpr r
  · intro r
    obtain ⟨Z',e⟩ := eliminateEarly_total f (f.finite tP tQ) P Q
    exact e.iso (same e r)

end PWS.LKStar.Hughes
