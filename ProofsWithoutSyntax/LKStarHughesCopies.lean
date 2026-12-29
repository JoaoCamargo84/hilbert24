import ProofsWithoutSyntax.LKStarHughesRename

/-!
# Copies of the couples that avoid the cut

An insertion splits. Couples of the first coupling that avoid the cut
literal and have no edge to the others stay as they are. Those of the second
coupling are copied once for every couple of the first through the cut.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Perm (Addr ASeq)
open Ports (flip flip_flip flip_ne)
open Atomic (Matched)

variable {Γ Γ' Δ Δ' Ω Ω' : ASeq} {i j c c' : Addr} {x : ℕ} {s : Bool} {κ μ : Type}

/-- Γ without the root i is part of Ω. -/
abbrev Within (Γ Ω : ASeq) (i : Addr) : Prop := ∀ {z}, z ≠ i → Γ z ≠ none → Ω z = Γ z

lemma within_carry (h : Within Γ Ω i) : Carry Γ Ω {l | l.1 ≠ i} id where
  leaf := fun n k => (leaf_congr (h n k.live)).mpr k
  adj := fun n _ k _ => raw_congr (h n k.live)
  back := fun {_ y _} n k r => by
    have w := (raw_congr (h n k.live)).mp r
    exact ⟨y,fun e => n (w.1.trans e),w,rfl⟩

namespace Linking

variable {X X' : Linking Γ} {Y Y' : Linking Δ} {U V : Linking Ω}

/-- The couples that avoid the root i, over a target with the other roots. -/
def rest (X : Linking Γ) (i : Addr) (h : Within Γ Ω i) : Linking Ω :=
  X.carry {k | ∀ b, (X.loc (k,b)).1 ≠ i} (within_carry h) (fun u m => m u.2)

theorem rest_congr (e : X.Iso X') (h : Within Γ Ω i) : (X.rest i h).Iso (X'.rest i h) := by
  obtain ⟨m,d⟩ := renames_id.mpr e
  refine renames_id.mp (carry_renames m (fun k => ?_) fun u _ => d u)
  exact forall_congr' fun b => not_congr (by
    change _ ↔ (X'.loc (m.tok (k,b))).1 = i
    rw [d]; rfl)

/-- Passing through an intermediate target does not matter. -/
theorem rest_rest {Θ : ASeq} (h : Within Γ Θ i) (k : Within Θ Ω c) (l : Within Γ Ω i)
    (n : ∀ u : Token X.ι, (X.loc u).1 ≠ i → (X.loc u).1 ≠ c) :
    ((X.rest i h).rest c k).Iso (X.rest i l) :=
  ⟨⟨fun a => a.val,fun a => ⟨a,fun b => n _ (a.property b)⟩,fun _ => rfl,fun _ => rfl⟩,
    fun _ _ => Iff.rfl,fun _ => rfl⟩

/-! ## Copies -/

/-- Disjoint copies of a coupling. -/
def copies (κ : Type) [Fintype κ] (X : Linking Γ) : Linking Γ where
  ι := κ × X.ι
  C := along (layers κ X.C) fun u => (u.1.1,(u.1.2,u.2))
  loc := fun u => X.loc (u.1.2,u.2)
  name := fun k => X.name k.2
  leaf := fun u => X.leaf (u.1.2,u.2)
  hom := fun e => X.hom e.2
  p4 := along_p4 (layers_p4 X.p4) _
  col := fun u v h e => X.col (v:=(u.1.2,u.2)) (w:=(v.1.2,v.2)) (congrArg Prod.snd h) e.2
  nice := by
    refine ⟨fun u => ?_,?_⟩
    · rw [wire_class,Set.ncard_pair (by simp)]
    rintro U cl ⟨⟨⟨⟨k,a⟩,b⟩,m⟩,all⟩
    refine no_matching X.nice (U:={u | ((k,u.1),u.2) ∈ U}) ⟨(a,b),m⟩ ?_ ?_
    · intro u n
      exact (cl _ n).2 (show ((k,u.1) : κ × X.ι) = (k,(flip u).1) from rfl)
    · intro u n
      obtain ⟨⟨⟨l,v⟩,t⟩,⟨p,e⟩,q⟩ := all _ n
      obtain ⟨rfl,e⟩ : k = l ∧ X.C.Adj u (v,t) := e
      refine ⟨(v,t),⟨p,e⟩,?_⟩
      rintro ⟨w,r⟩ ⟨n',e'⟩
      have := q ((k,w),r) ⟨n',rfl,e'⟩
      cases this
      rfl

variable [Fintype κ] [Fintype μ]

lemma copies_congr (e : κ ≃ μ) (h : U.Iso V) : (copies κ U).Iso (copies μ V) := by
  obtain ⟨f,a,b⟩ := h
  refine ⟨e.prodCongr f,fun u v => ?_,fun u => b (u.1.2,u.2)⟩
  exact and_congr e.injective.eq_iff.symm (a (u.1.2,u.2) (v.1.2,v.2))

lemma copies_one [Unique κ] (U : Linking Ω) : (copies κ U).Iso U :=
  ⟨Equiv.uniqueProd _ _,fun _ _ => and_iff_right (Subsingleton.elim _ _),fun _ => rfl⟩

/-- One copy more. -/
lemma copies_option (U : Linking Ω) : (copies (Option κ) U).Iso (U.mix (copies κ U)) := by
  refine ⟨⟨fun k => match k with
      | (none,i) => .inl i
      | (some k,i) => .inr (k,i),
    fun k => match k with
      | .inl i => (none,i)
      | .inr (k,i) => (some k,i),?_,?_⟩,?_,?_⟩
  · rintro ⟨_|k,i⟩ <;> rfl
  · rintro (i|⟨k,i⟩) <;> rfl
  · rintro ⟨⟨_|k,i⟩,s⟩ ⟨⟨_|l,j⟩,t⟩
    · exact and_iff_right rfl
    · exact iff_of_false (fun h => by cases h.1) (fun h => h.1)
    · exact iff_of_false (fun h => by cases h.1) (fun h => h.1)
    · exact and_congr (Option.some_injective κ).eq_iff Iff.rfl
  · rintro ⟨⟨_|k,i⟩,s⟩ <;> rfl

lemma copies_mix (U V : Linking Ω) :
    (copies κ (U.mix V)).Iso ((copies κ U).mix (copies κ V)) := by
  refine ⟨Equiv.prodSumDistrib _ _ _,?_,?_⟩
  · rintro ⟨⟨k,i|i⟩,s⟩ ⟨⟨l,j|j⟩,t⟩
    · exact Iff.rfl
    · exact iff_of_false (fun h => h.2.1) (fun h => h.1)
    · exact iff_of_false (fun h => h.2.1) (fun h => h.1)
    · exact Iff.rfl
  · rintro ⟨⟨k,i|i⟩,s⟩ <;> rfl

lemma copies_lifts {L : Set (κ × U.ι)} :
    (copies κ U).Lifts L ↔ ∀ k, U.Lifts {i | (k,i) ∈ L} := by
  constructor
  · intro h k u m y a
    obtain ⟨⟨⟨l,v⟩,t⟩,n,⟨rfl,e⟩,o⟩ := h (u:=((k,u.1),u.2)) m a
    exact ⟨(v,t),n,e,o⟩
  · rintro h ⟨⟨k,i⟩,s⟩ m y a
    obtain ⟨v,n,e,o⟩ := h k (u:=(i,s)) m a
    exact ⟨((k,v.1),v.2),n,⟨rfl,e⟩,o⟩

lemma copies_hub (k : κ) (i : U.ι) : (k,i) ∈ (copies κ U).hub ↔ i ∈ U.hub := by
  constructor
  · rintro ⟨L,h,m⟩
    exact ⟨_,copies_lifts.mp h k,m⟩
  · rintro ⟨K,h,m⟩
    exact ⟨{p | p.2 ∈ K},copies_lifts.mpr fun _ => h,m⟩

/-- The hub of disjoint copies is copied. -/
theorem copies_core (U : Linking Ω) : (copies κ U).core.Iso (copies κ U.core) :=
  ⟨⟨fun a => (a.val.1,⟨a.val.2,(copies_hub _ _).mp a.property⟩),
    fun a => ⟨(a.1,a.2.val),(copies_hub _ _).mpr a.2.property⟩,fun _ => rfl,fun _ => rfl⟩,
    fun _ _ => Iff.rfl,fun _ => rfl⟩

/-! ## Couplings with two parts -/

/-- P consists of X, with its root i at c, and of U, with no edges between. -/
structure Halves (P : Linking Γ') (c : Addr) (X : Linking Γ) (i : Addr) (U : Linking Ω) where
  e : X.ι ⊕ U.ι ≃ P.ι
  left : ∀ u v : Token X.ι, P.C.Adj (e (.inl u.1),u.2) (e (.inl v.1),v.2) ↔ X.C.Adj u v
  right : ∀ u v : Token U.ι, P.C.Adj (e (.inr u.1),u.2) (e (.inr v.1),v.2) ↔ U.C.Adj u v
  cross : ∀ (u : Token X.ι) (v : Token U.ι), ¬ P.C.Adj (e (.inl u.1),u.2) (e (.inr v.1),v.2)
  port : ∀ u : Token X.ι, (P.loc (e (.inl u.1),u.2)).1 = c ↔ (X.loc u).1 = i
  over : ∀ u : Token X.ι, (X.loc u).1 ≠ i → P.loc (e (.inl u.1),u.2) = X.loc u
  free : ∀ u : Token U.ι, (P.loc (e (.inr u.1),u.2)).1 ≠ c
  keeps : ∀ u : Token U.ι, P.loc (e (.inr u.1),u.2) = U.loc u

/-- The empty coupling. -/
def void (Γ : ASeq) : Linking Γ where
  ι := Empty
  C := ⊥
  loc := fun u => u.1.elim
  name := Empty.elim
  leaf := fun u => u.1.elim
  hom := fun {u} => u.1.elim
  p4 := fun u => u.1.elim
  col := fun u => u.1.elim
  nice := ⟨fun u => u.1.elim,fun _ _ m => m.1.some.1.elim⟩

instance : IsEmpty (void Γ).ι := inferInstanceAs (IsEmpty Empty)

/-- A coupling is its own first half. -/
def Halves.whole (X : Linking Γ) (i : Addr) : Halves X i X i (void Ω) where
  e := Equiv.sumEmpty _ _
  left := fun _ _ => Iff.rfl
  right := fun u => u.1.elim
  cross := fun _ v => v.1.elim
  port := fun _ => Iff.rfl
  over := fun _ _ => rfl
  free := fun u => u.1.elim
  keeps := fun u => u.1.elim

/-- Insertion into two parts, from two parts. The second part of the first
coupling stays, that of the second one is copied at every hit. -/
theorem insert_halves {P : Linking Γ'} {Q : Linking Δ'} (p : Halves P c X i U)
    (q : Halves Q c' Y j V) (f' : Facing Γ' Δ' Ω' c c' x s) (f : Facing Γ Δ Ω i j x s) :
    (P.insert Q f').Iso ((X.insert Y f).mix ((copies (X.hits i s) V).mix U)) := by
  let top (k : X.hits i s) : P.hits c s := ⟨p.e (.inl k.val),(p.port (k.val,s)).mpr k.property⟩
  have low {k : X.ι} (n : k ∉ X.hits i s) : p.e (.inl k) ∉ P.hits c s :=
    fun m => n ((p.port (k,s)).mp m)
  have aside (u : U.ι) : p.e (.inr u) ∉ P.hits c s := p.free (u,s)
  -- where the origins of the two parts go
  let τ : (Token X.ι ⊕ X.hits i s × Token Y.ι) ⊕ ((X.hits i s × Token V.ι) ⊕ Token U.ι) →
      Token P.ι ⊕ P.hits c s × Token Q.ι := Sum.elim
    (Sum.elim (fun u => .inl (p.e (.inl u.1),u.2)) fun a => .inr (top a.1,(q.e (.inl a.2.1),a.2.2)))
    (Sum.elim (fun a => .inr (top a.1,(q.e (.inr a.2.1),a.2.2))) fun u => .inl (p.e (.inr u.1),u.2))
  let src : Token ((X.insert Y f).mix ((copies (X.hits i s) V).mix U)).ι →
      (Token X.ι ⊕ X.hits i s × Token Y.ι) ⊕ ((X.hits i s × Token V.ι) ⊕ Token U.ι)
    | (.inl w,b) => .inl (origin Y (X.hits i s) j (w,b))
    | (.inr (.inl (k,v)),b) => .inr (.inl (k,(v,b)))
    | (.inr (.inr u),b) => .inr (.inr (u,b))
  let g : ((X.insert Y f).mix ((copies (X.hits i s) V).mix U)).ι → Slots P Q (P.hits c s)
    | .inl (.inl k) => .inl ⟨p.e (.inl k.val),low k.property⟩
    | .inl (.inr (k,v)) => .inr (top k,q.e (.inl v))
    | .inr (.inl (k,v)) => .inr (top k,q.e (.inr v))
    | .inr (.inr u) => .inl ⟨p.e (.inr u),aside u⟩
  have topInj : Function.Injective top := fun k l h =>
    Subtype.ext (Sum.inl_injective (p.e.injective (congrArg Subtype.val h)))
  have key (w) : origin Q (P.hits c s) c' (g w.1,w.2) = τ (src w) := by
    rcases w with ⟨(k|⟨k,v⟩)|(⟨k,v⟩|u),b⟩
    · rfl
    · by_cases h : (Y.loc (v,b)).1 = j
      · have o : origin Y (X.hits i s) j (.inr (k,v),b) = .inl (k.val,b) :=
          origin_moved (v:=(v,b)) k h
        change _ = τ (.inl (origin Y (X.hits i s) j (.inr (k,v),b)))
        rw [o]
        exact origin_moved (v:=(q.e (.inl v),b)) (top k) ((q.port (v,b)).mpr h)
      · have o : origin Y (X.hits i s) j (.inr (k,v),b) = .inr (k,(v,b)) :=
          origin_kept (v:=(v,b)) k h
        change _ = τ (.inl (origin Y (X.hits i s) j (.inr (k,v),b)))
        rw [o]
        exact origin_kept (v:=(q.e (.inl v),b)) (top k) (mt (q.port (v,b)).mp h)
    · exact origin_kept (v:=(q.e (.inr v),b)) (top k) (q.free (v,b))
    · rfl
  have inj : Function.Injective g := by
    rintro ((k|⟨k,v⟩)|(⟨k,v⟩|u)) ((l|⟨l,w⟩)|(⟨l,w⟩|t)) h <;> try cases h
    · have e := p.e.injective (congrArg Subtype.val (Sum.inl_injective h))
      exact congrArg _ (congrArg _ (Subtype.ext (Sum.inl_injective e)))
    · have e := p.e.injective (congrArg Subtype.val (Sum.inl_injective h))
      cases e
    · have e := Prod.ext_iff.mp (Sum.inr_injective h)
      exact congrArg _ (congrArg _ (Prod.ext (topInj e.1) (Sum.inl_injective (q.e.injective e.2))))
    · have e := q.e.injective (Prod.ext_iff.mp (Sum.inr_injective h)).2
      cases e
    · have e := q.e.injective (Prod.ext_iff.mp (Sum.inr_injective h)).2
      cases e
    · have e := Prod.ext_iff.mp (Sum.inr_injective h)
      exact congrArg _ (congrArg _ (Prod.ext (topInj e.1) (Sum.inr_injective (q.e.injective e.2))))
    · have e := p.e.injective (congrArg Subtype.val (Sum.inl_injective h))
      cases e
    · have e := p.e.injective (congrArg Subtype.val (Sum.inl_injective h))
      exact congrArg _ (congrArg _ (Sum.inr_injective e))
  have sur : Function.Surjective g := by
    rintro (⟨w,n⟩|⟨⟨w,n⟩,v⟩)
    · obtain ⟨k|u,rfl⟩ := p.e.surjective w
      · exact ⟨.inl (.inl ⟨k,fun m => n ((p.port (k,s)).mpr m)⟩),rfl⟩
      · exact ⟨.inr (.inr u),rfl⟩
    · obtain ⟨k|u,rfl⟩ := p.e.surjective w
      · obtain ⟨v|v,rfl⟩ := q.e.surjective v
        · exact ⟨.inl (.inr (⟨k,(p.port (k,s)).mp n⟩,v)),rfl⟩
        · exact ⟨.inr (.inl (⟨k,(p.port (k,s)).mp n⟩,v)),rfl⟩
      · exact (aside u n).elim
  refine Iso.symm ⟨Equiv.ofBijective g ⟨inj,sur⟩,fun a b => ?_,fun a => ?_⟩
  · change _ ↔ (sheet P Q (P.hits c s)).Adj (origin Q (P.hits c s) c' (g a.1,a.2))
      (origin Q (P.hits c s) c' (g b.1,b.2))
    rw [key,key]
    have same (k l : X.hits i s) : top k = top l ↔ k = l := topInj.eq_iff
    rcases a with ⟨a|(⟨k,v⟩|u),b'⟩ <;> rcases b with ⟨b|(⟨l,w⟩|t),d⟩
    · change (sheet X Y (X.hits i s)).Adj (origin Y (X.hits i s) j (a,b'))
        (origin Y (X.hits i s) j (b,d)) ↔ (sheet P Q (P.hits c s)).Adj
          (τ (.inl (origin Y (X.hits i s) j (a,b')))) (τ (.inl (origin Y (X.hits i s) j (b,d))))
      rcases origin Y (X.hits i s) j (a,b') with m|⟨k,m⟩ <;>
        rcases origin Y (X.hits i s) j (b,d) with n|⟨l,n⟩
      · exact (p.left m n).symm
      · exact Iff.rfl
      · exact Iff.rfl
      · exact (and_congr (same k l) (q.left m n)).symm
    · refine iff_of_false (fun h => h.1) ?_
      change ¬ (sheet P Q (P.hits c s)).Adj (τ (.inl (origin Y (X.hits i s) j (a,b')))) _
      rcases origin Y (X.hits i s) j (a,b') with m|⟨k,m⟩
      · exact id
      · exact fun h => q.cross m (w,d) h.2
    · refine iff_of_false (fun h => h.1) ?_
      change ¬ (sheet P Q (P.hits c s)).Adj (τ (.inl (origin Y (X.hits i s) j (a,b')))) _
      rcases origin Y (X.hits i s) j (a,b') with m|⟨k,m⟩
      · exact p.cross m (t,d)
      · exact id
    · refine iff_of_false (fun h => h.1) ?_
      change ¬ (sheet P Q (P.hits c s)).Adj _ (τ (.inl (origin Y (X.hits i s) j (b,d))))
      rcases origin Y (X.hits i s) j (b,d) with m|⟨l,m⟩
      · exact id
      · exact fun h => q.cross m (v,b') h.2.symm
    · exact (and_congr (same k l) (q.right (v,b') (w,d))).symm
    · exact iff_of_false (fun h => h.1) id
    · refine iff_of_false (fun h => h.1) ?_
      change ¬ (sheet P Q (P.hits c s)).Adj _ (τ (.inl (origin Y (X.hits i s) j (b,d))))
      rcases origin Y (X.hits i s) j (b,d) with m|⟨l,m⟩
      · exact fun h => p.cross m (u,b') h.symm
      · exact id
    · exact iff_of_false (fun h => h.1) id
    · exact (p.right (u,b') (t,d)).symm
  · change Sum.elim P.loc (fun q' => Q.loc q'.2) (origin Q (P.hits c s) c' (g a.1,a.2)) = _
    rw [key]
    rcases a with ⟨a|(⟨k,v⟩|u),b⟩
    · change Sum.elim P.loc (fun q' => Q.loc q'.2) (τ (.inl (origin Y (X.hits i s) j (a,b)))) =
        Sum.elim X.loc (fun q' => Y.loc q'.2) (origin Y (X.hits i s) j (a,b))
      cases h : origin Y (X.hits i s) j (a,b) with
      | inl m =>
        refine p.over m fun r => ?_
        exact (f.graft X).origin_left h (X.hits_complete f.first m r) (X.over_literal f.first r).2
      | inr m => exact q.over m.2 (origin_right h).1
    · exact q.keeps (v,b)
    · exact p.keeps (u,b)

end Linking

end PWS.LKStar.Hughes
